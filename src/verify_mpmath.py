import json
import math
import sys
import time
from pathlib import Path
import mpmath as mp
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
mp.mp.dps = 100

def qe_mpmath_from_edges(n, edges):
    M = mp.zeros(n, n)
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        M[u, v] = mp.mpf(1)
        M[v, u] = mp.mpf(1)
    for i in range(n):
        M[i, i] = mp.mpf(deg[i])
    evals = mp.eigsy(M, eigvals_only=True)
    m = len(edges)
    dbar = mp.mpf(2 * m) / mp.mpf(n)
    qe = mp.fsum(abs(ev - dbar) for ev in evals)
    k_strict = sum(1 for ev in evals if ev > dbar + mp.mpf('1e-50'))
    return qe, evals, k_strict

def qe_cs_exact_mp(n, alpha):
    c = n - alpha
    m = c * (c - 1) // 2 + c * alpha
    dbar = mp.mpf(2 * m) / mp.mpf(n)
    n_mp = mp.mpf(n)
    c_mp = mp.mpf(c)
    disc = (n_mp + 2 * c_mp - 2) ** 2 - 8 * c_mp * (c_mp - 1)
    sq = mp.sqrt(disc)
    qp = (n_mp + 2 * c_mp - 2 + sq) / 2
    qm = (n_mp + 2 * c_mp - 2 - sq) / 2
    qe = abs(qp - dbar) + abs(qm - dbar)
    if c >= 2:
        qe += (c - 1) * abs(mp.mpf(n - 2) - dbar)
    if alpha >= 2:
        qe += (alpha - 1) * abs(c_mp - dbar)
    return qe

def assert_verified_match(saved, computed, path="root", float_tol=1e-11):
    if isinstance(saved, dict) and isinstance(computed, dict):
        assert saved.keys() == computed.keys(), f"Key mismatch at {path}: {saved.keys()} vs {computed.keys()}"
        for k in saved:
            assert_verified_match(saved[k], computed[k], f"{path}.{k}", float_tol)
    elif isinstance(saved, list) and isinstance(computed, list):
        assert len(saved) == len(computed), f"Length mismatch at {path}: {len(saved)} vs {len(computed)}"
        for i, (a, b) in enumerate(zip(saved, computed)):
            assert_verified_match(a, b, f"{path}[{i}]", float_tol)
    elif isinstance(saved, bool) or isinstance(computed, bool):
        assert type(saved) is type(computed) and saved == computed, f"Bool mismatch at {path}: {saved!r} vs {computed!r}"
    elif isinstance(saved, float) and isinstance(computed, float):
        assert math.isfinite(saved) and math.isfinite(computed) and abs(saved - computed) <= float_tol, (
            f"Float mismatch at {path}: {saved!r} vs {computed!r} (diff={abs(saved - computed):.3e})"
        )
    else:
        assert type(saved) is type(computed) and saved == computed, f"Value mismatch at {path}: {saved!r} vs {computed!r}"

def main():
    t0 = time.time()
    with open(ROOT / "results" / "phase1_search.json", "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Exact 100-digit CS(n, alpha*) for n = 4..60
    cs_table = []
    for n in range(4, 61):
        best_qe = mp.mpf(-1)
        best_a = 1
        for a in range(1, n):
            v = qe_cs_exact_mp(n, a)
            if v > best_qe:
                best_qe = v
                best_a = a
        formula_a = 1 if n <= 5 else (2 * n + 1) // 3
        cs_table.append({
            "n": n,
            "optimal_alpha": best_a,
            "formula_alpha": formula_a,
            "formula_matches": (best_a == formula_a),
            "qe_100digits": mp.nstr(best_qe, 100),
            "qe_float": float(best_qe),
        })

    # Verify closed-form CS formula against full mpmath.eigsy on n=4..12
    closed_form_err = mp.mpf(0)
    for n in range(4, 13):
        a = cs_table[n - 4]["optimal_alpha"]
        c = n - a
        edges = [(i, j) for i in range(c) for j in range(i + 1, n)]
        qe_mat, _, _ = qe_mpmath_from_edges(n, edges)
        qe_cf = qe_cs_exact_mp(n, a)
        closed_form_err = max(closed_form_err, abs(qe_mat - qe_cf))

    # 2. Cross-check 20+ graphs from C++ output via 100-digit mpmath.eigsy
    checks = []
    def add_check(tag, g):
        if g is None or g.get("n", 0) == 0:
            return
        n = g["n"]
        edges = g["edges"]
        cpp_qe = mp.mpf(repr(g["qe"]))
        qe_100, evals_100, k_100 = qe_mpmath_from_edges(n, edges)
        err = abs(qe_100 - cpp_qe)
        # numpy cross-check
        A = np.zeros((n, n))
        for u, v in edges:
            A[u, v] = A[v, u] = 1.0
        d = A.sum(axis=1)
        ev_np = np.linalg.eigvalsh(np.diag(d) + A)
        qe_np = float(np.sum(np.abs(ev_np - d.mean())))
        cs_a = cs_table[n - 4]["optimal_alpha"] if 4 <= n <= 60 else -1
        cs_100 = mp.mpf(cs_table[n - 4]["qe_100digits"]) if 4 <= n <= 60 else mp.mpf(0)
        checks.append({
            "tag": tag,
            "n": n,
            "m": len(edges),
            "is_cs": g["is_cs"],
            "k_cpp": g["k_strict"],
            "k_mpmath": k_100,
            "qe_cpp": float(cpp_qe),
            "qe_numpy": qe_np,
            "qe_mpmath_40d": mp.nstr(qe_100, 40),
            "abs_err_cpp_vs_mpmath": float(err),
            "diff_vs_cs_mpmath": float(qe_100 - cs_100) if 4 <= n <= 60 else None,
            "strictly_beats_cs": bool(qe_100 > cs_100 + mp.mpf('1e-80')) if 4 <= n <= 60 else False,
        })

    # Exp 1 best and best non-CS (n=4..7)
    for row in data["exp1_exhaustive_all"]:
        add_check(f"exp1_best_n{row['n']}", row["best_graph"])
        add_check(f"exp1_noncs_n{row['n']}", row["best_non_cs"])

    # Exp 2 best non-CS threshold for selected n (incl n=20)
    for row in data["exp2_exhaustive_threshold"]:
        if row["n"] in [6, 9, 10, 12, 15, 18, 20]:
            add_check(f"exp2_thr_noncs_n{row['n']}", row["best_non_cs"])

    # Exp 3a unrestricted best and best non-CS (check any potential counterexample + n up to 24)
    for row in data["exp3a_sa_unrestricted"]:
        if row["diff_max_minus_cs"] > -1e-6 or row["n"] in [8, 9, 12, 15, 18, 21, 24]:
            if row["n"] <= 24 or row["diff_max_minus_cs"] > 1e-9:
                add_check(f"exp3a_best_n{row['n']}", row["best_graph"])
                add_check(f"exp3a_noncs_n{row['n']}", row["best_non_cs"])

    # Exp 3b k >= ceil(n/2) best for n <= 24
    for row in data["exp3b_sa_k_ge_half"]:
        if row["n"] in [6, 9, 12, 15, 18, 21, 24]:
            add_check(f"exp3b_kge_n{row['n']}", row["best_kge_graph"])

    max_jacobi_err = max(c["abs_err_cpp_vs_mpmath"] for c in checks)
    any_counterexample = any(c["strictly_beats_cs"] for c in checks)
    all_formula_match = all(r["formula_matches"] for r in cs_table)

    out = {
        "mp_dps": 100,
        "closed_form_max_err_n4_to_12": float(closed_form_err),
        "all_alpha_formula_match_n4_to_60": all_formula_match,
        "alpha_formula_mismatches": [r for r in cs_table if not r["formula_matches"]],
        "num_graphs_checked_mpmath": len(checks),
        "max_jacobi_err_vs_mpmath": max_jacobi_err,
        "any_counterexample_verified": any_counterexample,
        "checks": checks,
        "cs_table_sample": [r for r in cs_table if r["n"] in [4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 20, 21, 24, 27, 30, 36, 40, 48, 60]],
    }

    elapsed = round(time.time() - t0, 3)
    assert out["all_alpha_formula_match_n4_to_60"] is True
    assert out["any_counterexample_verified"] is False
    assert out["closed_form_max_err_n4_to_12"] < 1e-95
    assert out["max_jacobi_err_vs_mpmath"] < 1e-11

    out_path = ROOT / "results" / "mpmath_verification.json"
    serialized = json.dumps(out, indent=2) + "\n"
    if "--check" in sys.argv[1:]:
        saved = json.loads(out_path.read_text(encoding="utf-8"))
        assert_verified_match(saved, json.loads(serialized))
        print(f"Verified match with {out_path}")
    else:
        out_path.write_text(serialized, encoding="utf-8")

    print(f"Verified {len(checks)} graphs at 100 digits in {elapsed}s")
    print(f"Closed-form max error (n=4..12): {out['closed_form_max_err_n4_to_12']:.3e}")
    print(f"Max C++ Jacobi err vs mpmath:    {max_jacobi_err:.3e}")
    print(f"Alpha formula match (n=4..60):   {all_formula_match}")
    if not all_formula_match:
        print("Mismatches:", out["alpha_formula_mismatches"][:10])
    print(f"Any counterexample verified:     {any_counterexample}")

if __name__ == "__main__":
    main()
