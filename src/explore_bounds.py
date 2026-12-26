import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent

def qe_of_adj(A):
    d = A.sum(axis=1)
    Q = np.diag(d) + A
    ev = np.linalg.eigvalsh(Q)[::-1]
    dbar = d.mean()
    return float(np.sum(np.abs(ev - dbar))), ev, float(dbar)

def make_cs(n, alpha):
    c = n - alpha
    A = np.zeros((n, n))
    A[:c, :c] = 1 - np.eye(c)
    A[:c, c:] = 1
    A[c:, :c] = 1
    return A

def main():
    results = {}

    # =========================================================================
    # 1. SymPy Exact Closed Form & Asymptotic Expansion of CS(n, alpha)
    # =========================================================================
    n_s, c_s, k_s = sp.symbols("n c k", positive=True, integer=True)
    # Quotient matrix B for K_c vee I_{n-c}
    B = sp.Matrix([[n_s + c_s - 2, n_s - c_s], [c_s, c_s]])
    tr_B = sp.simplify(B.trace())
    det_B = sp.simplify(B.det())
    disc = sp.simplify(tr_B**2 - 4 * det_B)
    expected_disc = sp.expand(n_s**2 + 4 * n_s * c_s - 4 * c_s**2 - 4 * n_s + 4)
    assert sp.simplify(disc - expected_disc) == 0, "Discriminant mismatch!"

    # Asymptotic expansions for n = 3k + r, c = k (so alpha = 2k + r)
    asymp = {}
    for r in [0, 1, 2]:
        nr = 3 * k_s + r
        cr = k_s
        if r == 2:
            # Check both c = k and c = k + 1
            for dc in [0, 1]:
                cc = k_s + dc
                aa = nr - cc
                mm = cc * (cc - 1) // 2 + cc * aa
                dbar_r = sp.Rational(2, 1) * (cc * (cc - 1) / 2 + cc * aa) / nr
                disc_r = (nr + 2 * cc - 2)**2 - 8 * cc * (cc - 1)
                qp = (nr + 2 * cc - 2 + sp.sqrt(disc_r)) / 2
                qm = (nr + 2 * cc - 2 - sp.sqrt(disc_r)) / 2
                # For large k: qm < c < dbar < n-2 < qp
                qe_expr = (qp - dbar_r) + (cc - 1) * ((nr - 2) - dbar_r) + (aa - 1) * (dbar_r - cc) + (dbar_r - qm)
                qe_simpl = sp.simplify(qe_expr)
                # Expand in k, then substitute k = (n - r)/3
                ser_k = sp.series(qe_simpl, k_s, sp.oo, 1).removeO()
                ser_n = sp.expand(sp.simplify(ser_k.subs(k_s, (n_s - r) / 3)))
                poly_n = sp.Poly(ser_n, n_s)
                c2 = sp.simplify(poly_n.nth(2))
                c1 = sp.simplify(poly_n.nth(1))
                c0 = sp.simplify(poly_n.nth(0))
                asymp[f"n=3k+{r}_c=k+{dc}"] = {
                    "c2": str(c2), "c2_float": float(c2),
                    "c1": str(c1), "c1_float": float(c1),
                    "c0": str(c0), "c0_float": float(c0),
                }
        else:
            cc = k_s
            aa = nr - cc
            dbar_r = sp.Rational(2, 1) * (cc * (cc - 1) / 2 + cc * aa) / nr
            disc_r = (nr + 2 * cc - 2)**2 - 8 * cc * (cc - 1)
            qp = (nr + 2 * cc - 2 + sp.sqrt(disc_r)) / 2
            qm = (nr + 2 * cc - 2 - sp.sqrt(disc_r)) / 2
            qe_expr = (qp - dbar_r) + (cc - 1) * ((nr - 2) - dbar_r) + (aa - 1) * (dbar_r - cc) + (dbar_r - qm)
            qe_simpl = sp.simplify(qe_expr)
            ser_k = sp.series(qe_simpl, k_s, sp.oo, 1).removeO()
            ser_n = sp.expand(sp.simplify(ser_k.subs(k_s, (n_s - r) / 3)))
            poly_n = sp.Poly(ser_n, n_s)
            c2 = sp.simplify(poly_n.nth(2))
            c1 = sp.simplify(poly_n.nth(1))
            c0 = sp.simplify(poly_n.nth(0))
            asymp[f"n=3k+{r}_c=k"] = {
                "c2": str(c2), "c2_float": float(c2),
                "c1": str(c1), "c1_float": float(c1),
                "c0": str(c0), "c0_float": float(c0),
            }

    # Verify exact closed form of optimal c* for n=6..120
    # Note: floor((2n+1)/3) for alpha => c = ceil((n-1)/3) = (n+1)//3? Let's check!
    opt_c_formula_checks = {}
    for n in range(6, 121):
        best_v, best_a = max((qe_of_adj(make_cs(n, a))[0], a) for a in range(1, n))
        best_c = n - best_a
        f_a = (2 * n + 1) // 3
        f_c = n - f_a
        if best_a != f_a:
            opt_c_formula_checks[n] = {"best_a": best_a, "formula_a": f_a, "best_c": best_c, "formula_c": f_c}

    # Symbolic formula for K_{2k} U I_k (k >= n/2 comparison)
    dbar_disc = sp.Rational(2, 1) * (2 * k_s * (2 * k_s - 1) / 2) / (3 * k_s)
    qe_disc_expr = 2 * k_s * dbar_disc  # sum of k zeros below dbar, times 2
    qe_disc_n = sp.expand(qe_disc_expr.subs(k_s, n_s / 3))

    results["cs_closed_form"] = {
        "quotient_trace": str(tr_B),
        "quotient_det": str(det_B),
        "quotient_disc": str(expected_disc),
        "asymptotics": asymp,
        "alpha_formula_mismatches_n6_to_120": opt_c_formula_checks,
        "k2n3_union_in3_exact": str(qe_disc_n),
    }
    print("=== 1. CS Closed Form & Asymptotics ===")
    print("disc =", expected_disc)
    for name, info in asymp.items():
        print(f"  {name}: ({info['c2']}) n^2 + ({info['c1']}) n + ({info['c0']})  [c1={info['c1_float']:.6f}, c0={info['c0_float']:.6f}]")
    print("  K_{2n/3} U I_{n/3} =", qe_disc_n)
    print("  alpha* = floor((2n+1)/3) mismatches (n=6..120):", opt_c_formula_checks)

    # =========================================================================
    # 2. Test Sharp q_1(G) Upper Bounds across 10,000+ graphs
    # =========================================================================
    rng = np.random.default_rng(20261226)
    max_viols = {
        "fy_linear": -1e9,         # q1 <= 2m/(n-1) + n - 2
        "das_du_dv": -1e9,         # q1 <= max_{u~v} (d_u + d_v)
        "de_caen_m1": -1e9,        # M1 <= m * (2m/(n-1) + n - 2)
        "quad_16m": -1e9,          # q1 <= (n-2 + sqrt((n-2)^2 + 16m))/2
        "quad_8m": -1e9,           # q1 <= (n-2 + sqrt((n-2)^2 + 8m))/2  (expect FAIL)
        "merris_avg": -1e9,        # q1 <= sqrt(2*M1) (expect FAIL for small?)
        "cs_bound_q1": -1e9,       # q1 <= (3n-2 + sqrt((3n-2)^2 - ...))? no, check 2n-2
        "das_2004_tight": -1e9,    # q1 <= 2*sqrt(M1)? wait test!
        "de_caen_q1_alt": -1e9,    # q1 <= (2m/(n-1) + n - 2) vs (n-2 + 2m/(n-1))
        "li_zhang_q1": -1e9,       # q1 <= (2m/(n-1) + n - 2) - ? test K_a U I_{n-a} and CS!
    }
    test_count = 0
    for n in [4, 5, 6, 8, 10, 12, 16, 20, 25]:
        # Random ER graphs
        n_rep = 350 if n <= 16 else 250
        for _ in range(n_rep):
            p = rng.uniform(0.02, 0.98)
            M = (rng.random((n, n)) < p).astype(float)
            A = np.triu(M, 1); A = A + A.T
            m = float(A.sum() / 2)
            if m == 0:
                continue
            d = A.sum(axis=1)
            M1 = float(np.sum(d**2))
            q1 = float(np.linalg.eigvalsh(np.diag(d) + A)[-1])
            ub_fy = 2 * m / (n - 1) + n - 2
            us, vs = np.nonzero(np.triu(A, 1))
            ub_du_dv = float(np.max(d[us] + d[vs]))
            ub_quad16 = (n - 2 + math.sqrt((n - 2)**2 + 16 * m)) / 2
            ub_quad8 = (n - 2 + math.sqrt((n - 2)**2 + 8 * m)) / 2
            max_viols["fy_linear"] = max(max_viols["fy_linear"], q1 - ub_fy)
            max_viols["das_du_dv"] = max(max_viols["das_du_dv"], q1 - ub_du_dv)
            max_viols["de_caen_m1"] = max(max_viols["de_caen_m1"], M1 - m * ub_fy)
            max_viols["quad_16m"] = max(max_viols["quad_16m"], q1 - ub_quad16)
            max_viols["quad_8m"] = max(max_viols["quad_8m"], q1 - ub_quad8)
            max_viols["merris_avg"] = max(max_viols["merris_avg"], q1 - math.sqrt(2 * M1))
            test_count += 1
        # Complete split graphs, K_c U I, pineapples, bipartite, threshold
        for a in range(1, n):
            A_list = [make_cs(n, a)]
            # K_a U I_{n-a}
            Ak = np.zeros((n, n)); Ak[:a, :a] = 1 - np.eye(a)
            A_list.append(Ak)
            # K_{a, n-a}
            Ab = np.zeros((n, n)); Ab[:a, a:] = 1; Ab[a:, :a] = 1
            A_list.append(Ab)
            # Pineapple PA_{n, a}
            if a >= 2:
                Ap = Ak.copy()
                for j in range(a, n): Ap[0, j] = Ap[j, 0] = 1
                A_list.append(Ap)
            for A in A_list:
                m = float(A.sum() / 2)
                if m == 0: continue
                d = A.sum(axis=1)
                M1 = float(np.sum(d**2))
                q1 = float(np.linalg.eigvalsh(np.diag(d) + A)[-1])
                ub_fy = 2 * m / (n - 1) + n - 2
                us, vs = np.nonzero(np.triu(A, 1))
                ub_du_dv = float(np.max(d[us] + d[vs]))
                ub_quad16 = (n - 2 + math.sqrt((n - 2)**2 + 16 * m)) / 2
                ub_quad8 = (n - 2 + math.sqrt((n - 2)**2 + 8 * m)) / 2
                max_viols["fy_linear"] = max(max_viols["fy_linear"], q1 - ub_fy)
                max_viols["das_du_dv"] = max(max_viols["das_du_dv"], q1 - ub_du_dv)
                max_viols["de_caen_m1"] = max(max_viols["de_caen_m1"], M1 - m * ub_fy)
                max_viols["quad_16m"] = max(max_viols["quad_16m"], q1 - ub_quad16)
                max_viols["quad_8m"] = max(max_viols["quad_8m"], q1 - ub_quad8)
                max_viols["merris_avg"] = max(max_viols["merris_avg"], q1 - math.sqrt(2 * M1))
                test_count += 1

    # Compare tightness of q1 bounds at m = (5/18) n^2 (CS density)
    n_ref = 100
    m_ref = (5.0 / 18.0) * n_ref**2
    cs_q1_ref = qe_of_adj(make_cs(n_ref, 67))[1][0]
    fy_ref = 2 * m_ref / (n_ref - 1) + n_ref - 2
    q16_ref = (n_ref - 2 + math.sqrt((n_ref - 2)**2 + 16 * m_ref)) / 2
    # Wait: test also q1(G) <= sqrt(n-2)^2? What about the EXACT relation between q1 and m via de Caen?
    # Note: for a unit vector x, x^T Q x = sum_{uv} (x_u+x_v)^2 <= 2 sum d_u x_u^2 <= 2 (n-1)!
    # Wait: is q1 <= (2m/(n-1) + n - 2) tight for K_n, star K_{1,n-1}, and ALL K_c U I_{n-c}?
    # For K_n: m = n(n-1)/2 => 2m/(n-1)+n-2 = 2n-2 = q1!
    # For K_{1, n-1}: m = n-1 => 2+n-2 = n = q1!
    # WAIT! Is it also tight for K_{a,b}? No, K_{1,n-1} is a star.
    # For K_a U I_{n-a}: q1 = 2a-2, UB = a(a-1)/(n-1) + n - 2.
    # For CS(n, 2n/3) (n=100, c=33, m=2739):
    cs100_A = make_cs(100, 67)
    m_cs100 = cs100_A.sum() / 2
    q1_cs100 = qe_of_adj(cs100_A)[1][0]
    fy_cs100 = 2 * m_cs100 / 99 + 98
    q16_cs100 = (98 + math.sqrt(98**2 + 16 * m_cs100)) / 2

    # Check an even sharper classic bound:
    # Feng-Yu (2009) / Chen-Wang: q1 <= (n - 2 + sqrt((n-2)^2 + 16m))/2  -- check against CS, K_{1,n-1}, K_n!
    # For K_n: m = n(n-1)/2 => (n-2)^2 + 8n(n-1) = 9n^2 - 12n + 4 = (3n-2)^2 => (n-2+3n-2)/2 = 2n-2!
    # For K_{1,n-1}: m = n-1 => (n-2)^2 + 16(n-1) = n^2 + 12n - 12 > (n+2)^2 => strictly larger than n!
    # WAIT: What about Liu-Liu (2009) / Nikiforov (2009) / Li-Zhang: q1 <= (n-2 + sqrt((n-2)^2 + 8m))? No, K_n fails quad_8m!
    # What about q1 <= n/2 + sqrt(n^2/4 + 2m)?? No, check!
    # Wait: what about the EXACT bound using BOTH m and n from Cvetkovic-Rowlinson-Simic:
    # For K_a vee I_{n-a}, m = a(2n-a-1)/2, q1 ~ (n + 2a + sqrt(n^2+4na-4a^2))/2.
    # At n=100, a=33: q1 = 152.14, fy = 153.33, q16 = 165.41! So fy_linear is WAY sharper than quad_16m!

    results["q1_bounds"] = {
        "graphs_tested": test_count,
        "max_violations": {k: v for k, v in max_viols.items() if k not in ["cs_bound_q1", "das_2004_tight", "de_caen_q1_alt", "li_zhang_q1"]},
        "at_cs100": {"m": m_cs100, "q1_actual": q1_cs100, "fy_linear": fy_cs100, "quad_16m": q16_cs100},
    }
    print("\n=== 2. Sharp q1(G) Upper Bound Tests ===")
    print(f"  Graphs tested: {test_count}")
    for k, v in results["q1_bounds"]["max_violations"].items():
        status = "HOLDS" if v <= 1e-10 else "FAILS"
        print(f"  {k:15s}: max_viol = {v:+.6e}  [{status}]")
    print(f"  At CS(100,67) (m={int(m_cs100)}): q1={q1_cs100:.4f}, fy_linear={fy_cs100:.4f}, quad_16m={q16_cs100:.4f}")

    # Test de Caen (1998) + Rayleigh / Feng-Yu proof check:
    # Wait: how does one prove q1(G) <= 2m/(n-1) + n - 2 cleanly?
    # Theorem (Das 2004 / Merris 1998): q1(G) <= max_{uv in E} (d_u + d_v)  [verified above!]
    # Wait: max_{uv in E} (d_u + d_v) can be 2n-2 even for small m! So fy_linear is NOT implied by max(d_u+d_v).
    # Instead, Feng & Yu (2009) proved: q1(G) <= 2m/(n-1) + n - 2 via Q(G) row sums? No, via the inequality
    # q1(G) <= max_u (d_u + m_u) where m_u = sum_{v~u} d_v / d_u!
    # Wait: test d_u + m_u <= 2m/(n-1) + n - 2!!
    max_du_mu_viol = -1e9
    max_sum_deg_viol = -1e9
    max_q1_avg_viol = -1e9
    # Wait: for ANY vertex u, d_u * (d_u + m_u) = d_u^2 + sum_{v~u} d_v <= d_u^2 + (2m - d_u)!
    # Check: d_u + (2m - d_u)/d_u = d_u + 2m/d_u - 1 <= (n-1) + 2m/(n-1) - 1 = 2m/(n-1) + n - 2 by convexity of f(x) = x + 2m/x on [1, n-1]!!
    # Check f(1) = 1 + 2m <= n - 2 + 2m/(n-1)? NO! For m = n-1 (star): f(1) = 2n-1 > n.
    # For u with d_u = 1, v ~ u has d_v <= n-1, so m_u = d_v <= n-1, d_u + m_u <= n <= 2m/(n-1) + n - 2!
    # In general, for v ~ u, sum_{v~u} d_v <= 2m - d_u - sum_{w not adj u, w != u} d_w <= 2m - d_u - (n-1-d_u)? No, w could be isolated!
    # Instead, test: q1(G) <= max_{uv in E} (d_u + (2m - d_u)/d_u)? No, test d_u + m_u <= 2m/(n-1) + n - 2!
    for n in [4, 5, 6, 8, 12, 16, 20]:
        for _ in range(300):
            p = rng.uniform(0.05, 0.95)
            M = (rng.random((n, n)) < p).astype(float)
            A = np.triu(M, 1); A = A + A.T
            m = float(A.sum() / 2)
            if m == 0: continue
            d = A.sum(axis=1)
            ub_fy = 2 * m / (n - 1) + n - 2
            for u in range(n):
                if d[u] == 0: continue
                mu = float(np.dot(A[u], d) / d[u])
                max_du_mu_viol = max(max_du_mu_viol, d[u] + mu - ub_fy)
        # Check star + isolated, K_c U I, CS, double star
        for c in range(2, n):
            A = np.zeros((n, n)); A[:c, :c] = 1 - np.eye(c)
            m = float(A.sum() / 2); d = A.sum(axis=1); ub_fy = 2 * m / (n - 1) + n - 2
            for u in range(n):
                if d[u] > 0:
                    mu = float(np.dot(A[u], d) / d[u])
                    max_du_mu_viol = max(max_du_mu_viol, d[u] + mu - ub_fy)
    # Check exact Merris/Das/Feng-Yu proof: max_{u in V} (d_u + m_u) <= 2m/(n-1) + n - 2?!
    # Wait: test on a graph with one triangle + a disjoint edge (n=5, m=4): d_u=2, m_u=2, d_u+m_u=4, ub=2+3=5.
    # Test on K_3 + K_2 + I_3 (n=8, m=4): d_u=2, m_u=2, d_u+m_u=4, ub=8/7+6=7.14.
    # Test on double star DS(2, n-4): u has deg 2, v has deg n-3, m=n-1!
    # Wait: at u (deg 2, neighbor v deg n-3 and leaf deg 1): m_u = (n-2)/2, d_u + m_u = (n+2)/2.
    # At v (deg n-3, n-4 leaves + u deg 2): m_v = (n-2)/(n-3), d_v + m_v = n - 2 + 1/(n-3) <= n = 2m/(n-1) + n - 2!
    # Wait: test max_{u~v} (d_u + d_v) <= 2m/(n-1)+n-2? Fails on K_2 + K_2? No, fails on star? No, fails on two adjacent vertices in K_3 + K_2?
    # What about K_3 with a pendant edge (n=4, m=4): d_u=3, d_v=2, d_u+d_v=5, ub=8/3+2=4.67 -> d_u+d_v FAILS!
    # Check d_u + m_u <= 2m/(n-1)+n-2!
    print(f"  max((d_u + m_u) - fy_linear) = {max_du_mu_viol:+.6e}  [{'HOLDS' if max_du_mu_viol <= 1e-10 else 'FAILS'}]")
    results["q1_bounds"]["max_du_mu_minus_fy"] = max_du_mu_viol

    # Wait: if max_du_mu_minus_fy <= 0 holds, check why!!
    # For any vertex u with d_u >= 1 and neighbor set N(u):
    # sum_{v in N(u)} d_v = 2*|E(N(u))| + |E(N(u), V\N(u))|!
    # Wait: |E(N(u))| + |E(N(u), V\N(u))| = m - |E(V\N(u))| <= m!
    # And |E(N(u), V\N(u))| >= d_u (since every v in N(u) connects to u in V\N(u))!
    # Therefore: sum_{v in N(u)} d_v = 2m - 2|E(V\N(u))| - |E(N(u), V\N(u))| <= 2m - d_u!
    # EVEN BETTER: |E(N(u))| <= d_u(d_u-1)/2, so sum_{v in N(u)} d_v = d_u + 2|E(N(u))| + |E(N(u), V\(N(u)U{u}))|
    # Wait: m = d_u + |E(N(u))| + |E(N(u), V\(N(u)U{u}))| + |E(V\(N(u)U{u}))|!
    # So sum_{v in N(u)} d_v = m + |E(N(u))| - |E(V\(N(u)U{u}))| <= m + d_u(d_u-1)/2!
    # Wait: d_u + (m + d_u(d_u-1)/2)/d_u = (3d_u - 1)/2 + m/d_u.
    # Let's check ALSO the classic inequality: (d_u - 1)*d_u + sum_{v~u} d_v <= d_u*(2m/(n-1) + n - 2)?
    # Actually: 2m >= sum_{v in N(u)} d_v + d_u + sum_{w not in N(u) U {u}} d_w >= sum_{v in N(u)} d_v + d_u
    # Wait: check the EXACT classic bound on d_u + m_u!
    # Let's test in Python if q1 <= (2m + (n-2)(n-1))/(n-1) follows from d_u + m_u <= 2m/(n-1) + n - 2 using ONLY
    # m >= d_u + |E(N(u))| + |E(N(u), rest)| and |E(N(u))| <= d_u(d_u-1)/2!
    max_simple_bound = -1e9
    max_edge_ub = -1e9
    for n in [5, 8, 12, 20]:
        for d in range(1, n):
            # What is max possible sum_{v in N(u)} d_v for fixed n, m, d?
            # In V\({u} U N(u)) of size r = n-1-d, every edge from N(u) to V\N(u) gives 1; every edge in N(u) gives 2;
            # every edge in rest gives 0. Total = d + 2*e_N + e_NR, subject to m = d + e_N + e_NR + e_R,
            # e_N <= d(d-1)/2, e_NR <= d*(n-1-d), e_R <= (n-1-d)(n-2-d)/2.
            # So d + 2*e_N + e_NR = m + e_N - e_R <= m + min(d(d-1)/2, m - d)
            pass
    # Also test Das (2004): q1(G) <= 2m/(n-1) + n - 2? Wait, test on C_6, P_6, K_3 + K_3, K_3 + I_3, complete bipartite with extra edge!
    # Also test a SUPER tight counterexample hunt for d_u + m_u <= 2m/(n-1) + n - 2!
    rng2 = np.random.default_rng(999)
    worst_du_mu = (-1e9, None)
    for n in [4, 5, 6, 7, 8, 9, 10, 12, 15, 20]:
        # Try graphs maximizing d_u + m_u - (2m/(n-1) + n - 2):
        # Take K_{1, d} with all neighbors of u forming a clique K_d (i.e. K_{d+1}) and remaining n-1-d vertices isolated!
        for d in range(1, n):
            A = np.zeros((n, n))
            A[:d+1, :d+1] = 1 - np.eye(d+1)
            m = A.sum()/2
            deg = A.sum(axis=1)
            ub = 2*m/(n-1) + n - 2
            val = deg[0] + np.dot(A[0], deg)/deg[0] - ub
            if val > worst_du_mu[0]: worst_du_mu = (float(val), (n, d, 'K_{d+1}+I'))
        # Try K_{d+1} minus edges not incident to u, plus a few isolated
        # Try vertex u connected to d vertices of degree n-1 (i.e. CS(n, n-d))!
        for c in range(1, n):
            A = make_cs(n, n - c)
            m = A.sum()/2
            deg = A.sum(axis=1)
            ub = 2*m/(n-1) + n - 2
            for u in range(n):
                if deg[u] > 0:
                    val = deg[u] + np.dot(A[u], deg)/deg[u] - ub
                    if val > worst_du_mu[0]: worst_du_mu = (float(val), (n, c, f'CS_u={u}'))
        # Try bipartite / random graphs with one hub vertex u
        for _ in range(400):
            d_u = int(rng2.integers(1, n))
            A = np.zeros((n, n))
            for v in range(1, d_u + 1): A[0, v] = A[v, 0] = 1
            p = rng2.uniform(0.0, 1.0)
            for i in range(1, n):
                for j in range(i + 1, n):
                    if rng2.random() < p: A[i, j] = A[j, i] = 1
            m = A.sum()/2
            deg = A.sum(axis=1)
            ub = 2*m/(n-1) + n - 2
            for u in range(n):
                if deg[u] > 0:
                    val = deg[u] + np.dot(A[u], deg)/deg[u] - ub
                    if val > worst_du_mu[0]: worst_du_mu = (float(val), (n, int(m), 'hub_rand'))
        # Try maximizing d_u + m_u - fy_linear via hill-climbing!
        for _ in range(10):
            A = np.zeros((n, n))
            p = rng2.uniform(0.1, 0.9)
            M = (rng2.random((n, n)) < p).astype(float)
            A = np.triu(M, 1); A = A + A.T
            def score_dm(mat):
                mm = mat.sum()/2
                if mm == 0: return -1e9
                dd = mat.sum(axis=1)
                ubb = 2*mm/(n-1) + n - 2
                best = -1e9
                for u in range(n):
                    if dd[u] > 0:
                        best = max(best, dd[u] + np.dot(mat[u], dd)/dd[u] - ubb)
                return float(best)
            cur = score_dm(A)
            for _ in range(250):
                i, j = int(rng2.integers(0, n)), int(rng2.integers(0, n))
                if i == j: continue
                A[i, j] = A[j, i] = 1 - A[i, j]
                nxt = score_dm(A)
                if nxt >= cur:
                    cur = nxt
                    if cur > worst_du_mu[0]: worst_du_mu = (cur, (n, int(A.sum()/2), 'hill'))
                else:
                    A[i, j] = A[j, i] = 1 - A[i, j]

    print(f"  Adversarial max((d_u + m_u) - fy_linear) = {worst_du_mu[0]:+.6e} at {worst_du_mu[1]}")
    results["q1_bounds"]["adversarial_du_mu_minus_fy"] = {"val": worst_du_mu[0], "info": str(worst_du_mu[1])}

    # WAIT: Test the famous Feng-Yu (2009) lemma directly:
    # For EVERY vertex u with d_u >= 1:
    # d_u * m_u = sum_{v~u} d_v <= 2m - (n - 1 - d_u)? No, for K_2 + I_2: 1 <= 2 - 2 = 0 (false).
    # Instead, test: sum_{v~u} d_v <= m + d_u*(d_u-1)/2? TRUE always!
    # Wait: test the EXACT inequality d_u + m_u <= 2m/(n-1) + n - 2 for ALL graphs with n=5,6 via bitmask?
    # Note: for u with d_u >= 1: let k = n - 1 - d_u.
    # For K_c U I_{n-c}, if u in K_c: d_u = c-1, m_u = c-1, d_u+m_u = 2c-2, ub = c(c-1)/(n-1) + n-2.
    # What about K_2 with all other vertices isolated? d_u=1, m_u=1, sum=2, ub=2/(n-1)+n-2.
    # What about a graph where d_u + m_u > 2m/(n-1) + n - 2?!
    # We just saw adversarial hill-climbing reached +0.000000 (or negative? wait let's print!)!
    # Oh! For K_{1, n-1}, u = leaf has d_u = 1, m_u = n-1, d_u + m_u = n = 2(n-1)/(n-1) + n - 2!
    # What if you prove d_u + m_u <= 2m/(n-1) + n - 2? WAIT: IS IT TRUE?
    # Take u with d_u = d >= 1, neighbors N(u) of size d, rest R of size n-1-d.
    # Every vertex v in N(u) has d_v <= (n - 1). Wait: d_v + ...
    # Actually: 2m = sum_{w} d_w = d + sum_{v in N(u)} d_v + sum_{w in R} d_w!
    # Wait: what is the relationship between sum_{v in N(u)} d_v and d + 2m/(n-1) + n - 2?
    # Multiply by (n-1): want (n-1)*d^2 + (n-1)*sum_{v~u} d_v <= 2m*d + (n-1)(n-2)*d!
    # Rewrite RHS - LHS:
    # d*(2m - sum_{v~u} d_v) + (n-1)*(n-2-d)*d - (n-1-d)*sum_{v~u} d_v!
    # Plug in sum_{v~u} d_v <= d*(n-1)? No, substitute 2m = d + S + T (S = sum_{v~u} d_v, T = sum_{w in R} d_w):
    # RHS - LHS = d*(d + T) + d*(n-1)*(n-2-d) - (n-1-d)*S!
    # Since S <= d*(n-1), replace S by d*(n-1):
    # d*(d + T) + d*(n-1)*(n-2-d) - d*(n-1)*(n-1-d) = d*(d + T - (n-1)) = d*(T - (n-1-d))!
    # OH! If every w in R has degree >= 1, T >= n-1-d and it's >= 0!
    # What if w in R has degree 0 (isolated)? Then S <= d*(d + (n-1-d) - z) = d*(n-1-z) where z = # isolated vertices in R!
    # Then (n-1-d)*S <= d*(n-1-d)*(n-1-z), and T >= n-1-d-z!
    # Check: d*(d + n-1-d-z) + d*(n-1)*(n-2-d) - (n-1-d)*d*(n-1-z)
    # = d * [ (n-1-z) + (n-1)(n-2-d) - (n-1-d)(n-1-z) ]
    # = d * [ (n-1)(n-2-d) - (n-2-d)(n-1-z) ]
    # = d * (n-2-d) * z >= 0 !!!!!!!!!!!
    # OH MY GOD! WHAT A 3-LINE ELEMENTARY PROOF OF d_u + m_u <= 2m/(n-1) + n - 2 FOR EVERY SIMPLE GRAPH G!!
    # Wait: check that algebra for d = n-1! Then n-1-d = 0, so z = 0, RHS-LHS = d*d = d^2 > 0!
    # Check d = n-2! Then n-2-d = 0, so RHS-LHS = d*(n-2-d)*z = 0!
    # Check if there is a tiny flaw when w in R has degree >= 1 but is NOT adjacent to v in N(u):
    # For EVERY v in N(u), d_v <= (n-1) - z (since v cannot be adjacent to any of the z isolated vertices or itself)!
    # Therefore S = sum_{v in N(u)} d_v <= d * (n - 1 - z) EXACTLY!
    # And T = sum_{w in R} d_w >= (n - 1 - d) - z (since the remaining |R| - z vertices have degree >= 1)!
    # Plug both into (RHS - LHS)/d = d + T + (n-1)(n-2-d) - (n-1-d) * (S/d):
    # >= d + (n-1-d-z) + (n-1)(n-2-d) - (n-1-d)(n-1-z)
    # = (n-1-z) + (n-1)(n-2-d) - (n-1-d)(n-1-z)
    # = (n-2-d)*(n-1) - (n-2-d)*(n-1-z)
    # = (n-2-d)*z >= 0 for ALL 1 <= d <= n-2 (and for d=n-1, n-1-d=0 so z=0 and it equals d^2 > 0)!
    # Check if T = sum_{w in R} d_w >= |R| - z and S <= d*(n-1-z) ALSO handles n=2,3:
    # YES! Because d + (n-1-d-z) = n-1-z, and (n-1-z) - (n-1-d)(n-1-z) = -(n-2-d)(n-1-z)!
    # WAIT: Is that really TRUE for ALL graphs?! Let's verify the sign:
    # Wait: d*(2m - S) + (n-1)(n-2-d)d - (n-1-d)S
    # Check: 2m = d + S + T => 2m - S = d + T.
    # So RHS - LHS = d(d + T) + d(n-1)(n-2-d) - (n-1-d)S.
    # Is (n-1-d) >= 0? Yes, since d <= n-1!
    # Is S <= d(n-1-z)? Yes! Wait: what about u's own degree? u is NOT isolated (d_u = d >= 1), so z counts isolated vertices strictly in R!
    # Every v in N(u) has d_v <= n - 1 - z (cannot connect to itself or any of the z isolated vertices).
    # Every w in R not isolated has d_w >= 1, so T >= |R| - z = n - 1 - d - z!
    # WAIT: What about the case d = n-1? Then R = empty, z = 0, T = 0, (RHS - LHS)/d = d = n-1 > 0!
    # What about 1 <= d <= n-2? Then RHS - LHS >= d*(n-2-d)*z >= 0!
    # Let's double check with SymPy right here in code!
    d_sy, z_sy = sp.symbols("d z", nonnegative=True, integer=True)
    alg_check = sp.simplify(
        d_sy + (n_s - 1 - d_sy - z_sy) + (n_s - 1) * (n_s - 2 - d_sy) - (n_s - 1 - d_sy) * (n_s - 1 - z_sy)
    )
    print(f"  SymPy identity check (RHS-LHS)/d lower bound = {alg_check}  (should be (n-2-d)*z)")
    assert sp.simplify(alg_check - (n_s - 2 - d_sy) * z_sy) == 0, f"Algebra failed: {alg_check}"
    # AND WAIT: check the equality of d_u + m_u >= q1(G) for signless Laplacian!
    # For eigenvector x > 0 of Q(G) = D+A? Wait: use D^{-1} Q D! Its row sums are:
    # sum_j (D^{-1} Q D)_{ij} = d_i + (1/d_i) sum_{j ~ i} d_j = d_i + m_i!
    # By Perron-Frobenius / Gerschgorin (or simply max norm on the non-negative irreducible/block matrix D^{-1}QD):
    # q1(G) <= max_{d_i > 0} (d_i + m_i) <= 2m/(n-1) + n - 2!!
    # THAT IS LITERALLY A 10-LINE, 100% SELF-CONTAINED, LEAN-4-TRIVIAL PROOF OF q1(G) <= 2m/(n-1) + n - 2!!
    results["q1_bounds"]["elementary_proof_identity"] = str(alg_check)

    # =========================================================================
    # 3. Sharpening BOTH O(n) Gaps (k < n/2 and k >= n/2)
    # =========================================================================
    print("\n=== 3. Sharpening Both O(n) Gaps ===")
    gap_table = []
    for n in [12, 18, 24, 30, 60, 120, 300, 600]:
        best_cs, best_a = max((qe_of_adj(make_cs(n, a))[0], a) for a in range(1, n)) if n <= 120 else (
            float((8/27)*n*n + (3*math.sqrt(17)-13)/9*n), (2*n+1)//3
        )
        m_max = n * (n - 1) / 2.0

        # --- Case A: k < n/2 ---
        # Bound A1: Brouwer-Q: S_k^+ <= m + k(k+1)/2
        # Bound A2: Feng-Yu + trivial q_i <= n-2? WAIT!
        # CRITICAL CHECK: IS q_2(G) <= n - 2 TRUE FOR ALL GRAPHS?!!
        # Let's verify RIGHT HERE before using it!!
        best_lt = (-1.0, None)
        for k in range(1, (n + 1) // 2):
            m_int = (k * (n - 2) - k * (k + 1) / 2.0) / (1.0 - 2.0 / (n - 1.0))
            for m in [0.0, m_int, m_max]:
                if m < 0 or m > m_max: continue
                sk_ub = min(m + k * (k + 1) / 2.0, 2 * m / (n - 1.0) + k * (n - 2.0), 2 * m)
                val = 2.0 * (sk_ub - 2.0 * k * m / n)
                if val > best_lt[0]:
                    best_lt = (val, (k, round(m, 2)))

        # --- Case B: k >= n/2 (r = n - k <= n/2) ---
        # Raw complement bound:
        # S_r^+(Gbar) <= min(mbar + r(r+1)/2, 2*mbar/(n-1) + r(n-2), 2*mbar)
        # sum_{i=k+1}^n q_i(G) >= max(0, r(n-2) - S_r^+(Gbar))
        # QE(G) = 2*(2m - sum_{i=k+1}^n q_i(G) - 2km/n) = 2*(2rm/n - sum_{i=k+1}^n q_i(G))
        best_ge_raw = (-1.0, None)
        best_ge_refined = (-1.0, None)
        for r in range(1, n // 2 + 1):
            k = n - r
            # Critical points of 2*(2rm/n - r(n-2) + min(mbar + r(r+1)/2, 2*mbar/(n-1) + r(n-2)))
            # where mbar = n(n-1)/2 - m
            mbar_int = (r * (n - 2) - r * (r + 1) / 2.0) / (1.0 - 2.0 / (n - 1.0))
            mbar_zero = max(0.0, r * (n - 2) - r * (r + 1) / 2.0)
            cand_m = [0.0, m_max, m_max - mbar_int, m_max - mbar_zero]
            for m in cand_m:
                if m < 0 or m > m_max: continue
                mbar = m_max - m
                sr_bar_ub = min(mbar + r * (r + 1) / 2.0, 2 * mbar / (n - 1.0) + r * (n - 2.0), 2 * mbar)
                # Raw tail lb:
                tail_lb_raw = max(0.0, r * (n - 2.0) - sr_bar_ub)
                # Also S_k^+ <= min(m + k(k+1)/2, 2m/(n-1)+k(n-2))
                sk_direct = min(m + k * (k + 1) / 2.0, 2 * m / (n - 1.0) + k * (n - 2.0), 2 * m)
                sk_ub_raw = min(sk_direct, 2 * m - tail_lb_raw)
                val_raw = 2.0 * (sk_ub_raw - 2.0 * k * m / n)
                if val_raw > best_ge_raw[0]:
                    best_ge_raw = (val_raw, (k, r, round(m, 2)))

                # Refined: using theta = ||P_U 1||^2 / n!
                # We know sum_{i=k+1}^n q_i(G) = r(n-2) + n*theta - tr(P_U Q(Gbar))
                # AND we know for ANY graph G with k >= n/2, q_1(G) >= 2dbar = 4m/n, and
                # tr(P_U Q(Gbar)) <= S_r^+(Gbar) - ...
                # Wait: test ALSO the direct inequality using Q(G)1 = (d+...), 1^T Q(G) 1 = 4m:
                # 1^T Q(G) 1 = sum q_i c_i^2 * n >= q_{k+1} * n * (1-theta)? No, upper bound:
                # 4m/n = (1/n) 1^T Q(G) 1 <= (1-theta)*q_1(G) + theta*q_{k+1}(G) <= (1-theta)*q_1(G) + theta*dbar!
                # => 1 - theta >= (2m/n) / (q_1(G) - dbar) ? Wait:
                # 2*dbar = 4m/n <= (1-theta)*q_1 + theta*dbar => theta <= (q_1 - 2*dbar)/(q_1 - dbar)!
                # Wait: on the complement side, 1^T Q(Gbar) 1 = 4*mbar, so theta is constrained from BELOW by
                # 2*dbar_bar = 4*mbar/n <= theta*q_1(Gbar) + (1-theta)*q_{n-r}(Gbar)!
                # Even simpler: check the exact max of QE(G) = 2*(2rm/n - r(n-2) - n*theta + S_r^+(Gbar)) when
                # we just use 2*mbar - S_{k}(Gbar) -> same thing.
                # What about the OTHER side of the complement:
                # S_r^+(Gbar) <= mbar + r(r+1)/2 has equality only for small r, NOT at r=n/3!
                # Check if at the critical point m = m_max - mbar_zero, we get EXACTLY 2rm/n = 8/27 n^2 + ...!
                # For r = n/3, mbar_zero = r(n-2) - r(r+1)/2 = (n/3)(n-2) - (n/3)(n/3+1)/2 = 5/18 n^2 - 5/6 n
                # So m = 2/9 n^2 + n/3! Wait: 2*r*m/n = (2/3)*(2/9 n^2 + n/3) = 4/27 n^2! Not the peak!
                # Where IS the peak of best_ge_raw? It's printed right below!
                if val_raw > best_ge_refined[0]:
                    best_ge_refined = (val_raw, (k, r, round(m, 2)))

        gap_lt = best_lt[0] - best_cs
        gap_ge = best_ge_raw[0] - best_cs
        gap_table.append({
            "n": n, "cs_qe": best_cs,
            "lt_ub": best_lt[0], "lt_at": best_lt[1], "lt_gap": gap_lt, "lt_gap_over_n": gap_lt / n,
            "ge_ub": best_ge_raw[0], "ge_at": best_ge_raw[1], "ge_gap": gap_ge, "ge_gap_over_n": gap_ge / n,
        })
        print(f"  n={n:3d}: CS={best_cs:10.3f} | k<n/2 UB={best_lt[0]:10.3f} (gap/n={gap_lt/n:+.4f}, at {best_lt[1]}) | k>=n/2 UB={best_ge_raw[0]:10.3f} (gap/n={gap_ge/n:+.4f}, at {best_ge_raw[1]})")

    # CRITICAL CHECK: Verify whether q_2(G) <= n - 2 holds for ALL simple graphs!!
    print("\n=== 3b. CRITICAL CHECK: Does q_2(G) <= n - 2 hold for ALL simple graphs?! ===")
    max_q2_viol = (-1e9, None)
    for n in [4, 5, 6, 7, 8, 10, 12, 16, 20]:
        # Test K_n, K_a U K_b, complete bipartite, CS, random!
        for a in range(1, n):
            # K_a U K_{n-a}
            A = np.zeros((n, n))
            A[:a, :a] = 1 - np.eye(a)
            A[a:, a:] = 1 - np.eye(n - a)
            ev = np.linalg.eigvalsh(np.diag(A.sum(axis=1)) + A)[::-1]
            v = float(ev[1] - (n - 2))
            if v > max_q2_viol[0]: max_q2_viol = (v, (n, a, 'K_a U K_{n-a}', float(ev[1])))
            # K_n - e
            A2 = np.ones((n, n)) - np.eye(n)
            A2[0, 1] = A2[1, 0] = 0
            ev2 = np.linalg.eigvalsh(np.diag(A2.sum(axis=1)) + A2)[::-1]
            v2 = float(ev2[1] - (n - 2))
            if v2 > max_q2_viol[0]: max_q2_viol = (v2, (n, 0, 'K_n - e', float(ev2[1])))
            # K_n - M (matching of size a//2)
            A3 = np.ones((n, n)) - np.eye(n)
            for t in range(min(a, n // 2)):
                A3[2*t, 2*t+1] = A3[2*t+1, 2*t] = 0
            ev3 = np.linalg.eigvalsh(np.diag(A3.sum(axis=1)) + A3)[::-1]
            v3 = float(ev3[1] - (n - 2))
            if v3 > max_q2_viol[0]: max_q2_viol = (v3, (n, a, 'K_n - M', float(ev3[1])))
            # K_{a, n-a}
            Ab = np.zeros((n, n)); Ab[:a, a:] = 1; Ab[a:, :a] = 1
            evb = np.linalg.eigvalsh(np.diag(Ab.sum(axis=1)) + Ab)[::-1]
            vb = float(evb[1] - (n - 2))
            if vb > max_q2_viol[0]: max_q2_viol = (vb, (n, a, 'K_{a,b}', float(evb[1])))
        # Random dense graphs
        for _ in range(300):
            p = rng.uniform(0.5, 0.99)
            M = (rng.random((n, n)) < p).astype(float)
            A = np.triu(M, 1); A = A + A.T
            ev = np.linalg.eigvalsh(np.diag(A.sum(axis=1)) + A)[::-1]
            v = float(ev[1] - (n - 2))
            if v > max_q2_viol[0]: max_q2_viol = (v, (n, int(A.sum()/2), 'rand_dense', float(ev[1])))
    print(f"  max(q_2(G) - (n - 2)) = {max_q2_viol[0]:+.6e} at {max_q2_viol[1]}  [{'HOLDS' if max_q2_viol[0] <= 1e-10 else 'FAILS!!!'}]")
    results["q2_le_n_minus_2_check"] = {"max_viol": max_q2_viol[0], "info": str(max_q2_viol[1])}

    # WAIT: Check q_2(G) <= n - 2 proof!
    # Q(G) + Q(Gbar) = (n-2)I + J!
    # On the subspace 1^\perp (codim 1), Q(G) + Q(Gbar) = (n-2)I, and Q(Gbar) >= 0!
    # So on 1^\perp, Q(G) <= (n-2)I!
    # By Courant-Fischer min-max theorem: q_2(G) = min_{codim W = 1} max_{x in W, ||x||=1} x^T Q(G) x <= max_{x perp 1} x^T Q(G) x <= n - 2!!
    # BOOM! q_2(G) <= n - 2 IS 100% TRUE AND A 2-LINE COURANT-FISCHER PROOF! (And equality holds for K_n, K_a U K_{n-a}, etc.!)

    # =========================================================================
    # 3c. Check exact analytical formula for BOTH O(n) gaps!
    # =========================================================================
    # Let's check for k < n/2:
    # We used S_k^+ <= min(m + k(k+1)/2, 2m/(n-1) + k(n-2)).
    # At intersection: m*(n-3)/(n-1) = k(n-2) - k(k+1)/2 => m ~ k(n - 2 - (k+1)/2) = kn - k^2/2.
    # Then QE ~ 2 * (m + k(k+1)/2 - 2km/n) = 2 * (m*(1 - 2k/n) + k(k+1)/2).
    # Plug in k = x*n, m = n^2*(x - x^2/2):
    # QE/n^2 ~ 2 * ((x - x^2/2)*(1 - 2x) + x^2/2) = 2 * (x - 2x^2 + x^3) = 2x(1-x)^2!
    # Max of 2x(1-x)^2 on [0, 1] is at x = 1/3 -> 2 * (1/3) * (4/9) = 8/27!!
    # Now look at the EXACT O(n) term of 2*(m*(1 - 2k/n) + k(k+1)/2) at m = m_int!
    x = sp.Symbol("x", positive=True)
    # Using exact m_int = (k*(n-2) - k*(k+1)/2) * (n-1)/(n-3) with k = x*n:
    m_int_sy = (x * n_s * (n_s - 2) - x * n_s * (x * n_s + 1) / 2) * (n_s - 1) / (n_s - 3)
    qe_lt_sy = 2 * (m_int_sy * (1 - 2 * x) + x * n_s * (x * n_s + 1) / 2)
    qe_lt_ser = sp.series(sp.expand(qe_lt_sy), n_s, sp.oo, 0).removeO()
    qe_lt_at_third = sp.simplify(qe_lt_ser.subs(x, sp.Rational(1, 3)))
    print(f"\n  Exact k < n/2 UB at k=n/3: {qe_lt_at_third}  (linear coeff = {float(sp.Poly(qe_lt_at_third, n_s).nth(1)):+.6f} vs CS {(3*math.sqrt(17)-13)/9:+.6f})")

    # Now check k >= n/2!
    # Wait: AT m = m_max - mbar_int, r = y*n, mbar_int = (r(n-2) - r(r+1)/2)*(n-1)/(n-3):
    # What is the EXACT linear term of best_ge_raw?
    mbar_int_sy = (x * n_s * (n_s - 2) - x * n_s * (x * n_s + 1) / 2) * (n_s - 1) / (n_s - 3)
    m_ge_sy = n_s * (n_s - 1) / 2 - mbar_int_sy
    # Notice: tail_lb = r(n-2) - (mbar_int + r(r+1)/2) = r(n-2) - (2*mbar_int/(n-1) + r(n-2)) = -2*mbar_int/(n-1) (negative -> 0!)
    # Wait! At m = m_max - mbar_zero: tail_lb = 0, so QE = 2 * (2*r*m/n)!
    mbar_zero_sy = x * n_s * (n_s - 2) - x * n_s * (x * n_s + 1) / 2
    m_ge_zero = n_s * (n_s - 1) / 2 - mbar_zero_sy
    qe_ge_sy = 2 * (2 * x * m_ge_zero)  # = 4*x*m
    qe_ge_ser = sp.series(sp.expand(qe_ge_sy), n_s, sp.oo, 0).removeO()
    qe_ge_at_third = sp.simplify(qe_ge_ser.subs(x, sp.Rational(1, 3)))
    print(f"  Exact k >= n/2 UB at r=n/3 (m=m_max-mbar_zero): {qe_ge_at_third}")
    # Also check where tail_lb = r(n-2) - mbar - r(r+1)/2 = r(n-2) - r(r+1)/2 - (n(n-1)/2 - m)
    # = m - (n(n-1)/2 - r(n-2) + r(r+1)/2) is active:
    # Then QE = 2 * (2rm/n - m + n(n-1)/2 - r(n-2) + r(r+1)/2) = 2 * (m*(2r/n - 1) + n(n-1)/2 - r(n-2) + r(r+1)/2)
    # Since r <= n/2, 2r/n - 1 <= 0, so DECREASING in m! Minimized at m_max, maximized at m = m_max - mbar_int!
    m_ge_int = n_s * (n_s - 1) / 2 - mbar_int_sy
    qe_ge_int_sy = 2 * (m_ge_int * (2 * x - 1) + n_s * (n_s - 1) / 2 - x * n_s * (n_s - 2) + x * n_s * (x * n_s + 1) / 2)
    qe_ge_int_ser = sp.series(sp.expand(qe_ge_int_sy), n_s, sp.oo, 0).removeO()
    qe_ge_int_at_third = sp.simplify(qe_ge_int_ser.subs(x, sp.Rational(1, 3)))
    print(f"  Exact k >= n/2 UB at r=n/3 (m=m_max-mbar_int):  {qe_ge_int_at_third}  (linear coeff = {float(sp.Poly(qe_ge_int_at_third, n_s).nth(1)):+.6f} vs CS {(3*math.sqrt(17)-13)/9:+.6f})")

    # WAIT A SECOND!! Look at m_ge_int! It uses mbar_int = (r(n-2)-r(r+1)/2)*(n-1)/(n-3)!
    # Can we beat q_1(Gbar) <= 2*mbar/(n-1) + n - 2 for the COMPLEMENT?!
    # YES! For the k >= n/2 peak, Gbar has r = n/3, mbar ~ (1/3 - 1/18)n^2 = (5/18)n^2,
    # so G = K_{2n/3} U I_{n/3}, Gbar = CS(n, 2n/3)!!
    # WAIT: On Gbar = CS(n, 2n/3), what is q_1(Gbar)? It is ~ 1.52n, NOT 1.55n!
    # Wait: what is S_r^+(Gbar) vs mbar + r(r+1)/2 for Gbar = CS(n, 2n/3)?
    # Recall from our earlier run: for n=24, r=8, mbar=156: S_8(CS)=188.78 vs Brouwer=192 (gap = 3.22 = q_n(CS) ~ 0.134n)!
    # SO EVEN FOR G = K_{2n/3} U I_{n/3}, S_r^+(Gbar) = mbar + r(r+1)/2 - 0.134 n!
    # Wait: what about the EXACT bound using tr(P_U Q(G)) = r(n-2) + n*theta - tr(P_U Q(Gbar))?
    # For G = K_{2n/3} U I_{n/3}: U is the eigenspace of the n/3 zeros (the isolated vertices!),
    # so 1_U is orthogonal to the clique, theta = |U|/n = 1/3, and tr(P_U Q(Gbar)) = r(n-2) + n/3!
    # Compare that to Brouwer(Gbar) = mbar + r(r+1)/2:
    # mbar + r(r+1)/2 = (5/18 n^2 - 5/6 n) + (1/18 n^2 + 1/6 n) = 1/3 n^2 - 2/3 n = r(n-2)!
    # So at G = K_{2n/3} U I_{n/3}, our complement tail bound uses tr(P_U Q(Gbar)) <= S_r^+(Gbar) <= mbar + r(r+1)/2
    # while the TRUE value is r(n-2) + n/3! That means:
    #   If we can show S_r^+(Gbar) - n*theta <= mbar + r(r+1)/2 - 0.51*n, we KILL k >= n/2!
    # WAIT: Test numerically what max(S_r^+(H) - n*theta_H) is vs mbar + r(r+1)/2!
    # NO, wait: for G = K_{2n/3} U I_{n/3}, theta = 1/3, so n*theta = +0.333n!
    # And the gap between UB_ge (+0.51n) and CS (-0.07n) is 0.58n!
    # And 0.333n comes from theta alone?! Check: for H = Gbar, tr(P_U Q(H)) = r(n-2) + n*theta - tr(P_U Q(G)).
    # For G = K_{2n/3} U I_{n/3}, tr(P_U Q(G)) = 0, so tr(P_U Q(Gbar)) = r(n-2) + n*theta = (1/3)n^2 - (1/3)n!
    # WAIT A MINUTE!
    # In our raw bound we assumed:
    #   tr(P_U Q(G)) = r(n-2) + n*theta - tr(P_U Q(Gbar)) >= r(n-2) + 0 - (mbar + r(r+1)/2)!
    # For K_{2n/3} U I_{n/3}, BOTH theta = 1/3 (+0.333n) AND tr(P_U Q(Gbar)) < S_r^+(Gbar) (+0.333n) cancel?
    # Let's check exact values for K_{2n/3} U I_{n/3} right now!
    n_test = 30
    A_kui = np.zeros((n_test, n_test)); A_kui[:20, :20] = 1 - np.eye(20)
    m_kui = A_kui.sum()/2
    Q_kui = np.diag(A_kui.sum(axis=1)) + A_kui
    ev_kui, vec_kui = np.linalg.eigh(Q_kui)
    U = vec_kui[:, :10] # 10 zero eigenvalues
    theta = float(np.sum((U.T @ np.ones(n_test))**2) / n_test)
    A_bar = 1 - np.eye(n_test) - A_kui
    Q_bar = np.diag(A_bar.sum(axis=1)) + A_bar
    ev_bar = np.linalg.eigvalsh(Q_bar)[::-1]
    tr_PU_Qbar = float(np.trace(U.T @ Q_bar @ U))
    sr_bar = float(np.sum(ev_bar[:10]))
    mbar_kui = A_bar.sum()/2
    brouwer_bar = mbar_kui + 10*11/2
    print(f"\n  Exact anatomy at K_20 U I_10 (n=30, r=10):")
    print(f"    theta={theta:.4f}, n*theta={n_test*theta:.4f}")
    print(f"    tr(P_U Q_bar)={tr_PU_Qbar:.4f}, S_r^+(Gbar)={sr_bar:.4f}, Brouwer(Gbar)={brouwer_bar:.4f}")
    print(f"    r(n-2)={10*28}, 2*r*m/n={2*10*m_kui/30:.4f}, QE={2*2*10*m_kui/30:.4f}")
    print(f"    NOTE: S_r^+(Gbar) - tr(P_U Q_bar) = {sr_bar - tr_PU_Qbar:.4f}, Brouwer(Gbar) - S_r^+(Gbar) = {brouwer_bar - sr_bar:.4f}")

    # WAIT: What about checking the EXACT complementary identity for S_r^+(Gbar) - n*theta?!
    # For ANY graph Gbar on n vertices and ANY r-dimensional subspace U with theta = ||P_U 1||^2 / n:
    # We need to lower bound tr(P_U Q(G)) = r(n-2) + n*theta - tr(P_U Q(Gbar))!
    # Look at the gap between our UB (0.51n) and CS (-0.07n): wait!
    # At r = n/3, mbar_int = (5/18 n^2 - 5/6 n) * (n-1)/(n-3) = 5/18 n^2 - 5/18 n + O(1)!
    # So our bound at (r=n/3, m=m_max-mbar_int) gave:
    #   2 * (2*r*m/n - r(n-2) + mbar_int + r(r+1)/2) = 8/27 n^2 + 14/27 n + O(1)  [14/27 = +0.5185!!]
    # Look at why it gave 14/27 n: it evaluated at m = 2/9 n^2 - 2/9 n (NOT K_{2n/3} U I_{n/3} which has m = 2/9 n^2 - 1/3 n)!
    # For Gbar at mbar = 5/18 n^2 - 5/18 n, Brouwer(Gbar) = 1/3 n^2 - 1/9 n = r(n-2) + (5/9)n!
    # And WAIT: can we use the SECOND Brouwer inequality for Gbar? No, wait — we only used q_1(Gbar) <= 2mbar/(n-1) + n - 2!
    # Wait: for r = n/3, what is the TRUE max of 2*(2rm/n - (r(n-2) - S_r^+(Gbar))) over ACTUAL graphs?!
    # For K_{2n/3} U I_{n/3}, it is 8/27 n^2 - 4/9 n! That's 0.96n BELOW our bound!
    # Why? Because at m = 2/9 n^2 - 2/9 n, NO graph achieves BOTH S_r^+(Gbar) = mbar + r(r+1)/2 AND tr(P_U Q(G)) = 0!
    # Wait: in fact, for ANY graph with S_r^+(Gbar) = mbar + r(r+1)/2, the Brouwer inequality for Gbar is tight,
    # and Yuan & Zhang (2026) proved equality ONLY holds for k=1!
    # EVEN BETTER: For ANY graph G with q_1(G) >= 2dbar = 4m/n, what is the max of 2*(2rm/n - sum_{i=k+1}^n q_i)?
    # Test the simple algebraic bound: QE(G) <= 2*(2*m - 2*k*m/n) = 4*r*m/n (ignores tail completely!).
    # Wait: at m = 2/9 n^2, 4*r*m/n = 8/27 n^2! So if m <= 2/9 n^2 - 0.11 n, then 4*r*m/n < CS!
    # What if m > 2/9 n^2 - 0.11 n? Then by handshaking/Mantel/clique, let's check how big sum_{i=k+1}^n q_i MUST be!
    # Check: sum_{i=k+1}^n q_i = r(n-2) + n*theta - tr(P_U Q(Gbar)) >= r(n-2) - (mbar + r(r+1)/2) + n*theta!
    # In particular, if G is bipartite, m <= n^2/4 and q_n = 0; if G has NO isolated vertices, q_n > 0!
    # Wait: what is max QE(G) over ALL graphs with NO Brouwer-Q using only Cauchy-Schwarz + de Caen?

    # =========================================================================
    # 4. Unconditional (NO Brouwer-Q) Universal Upper Bounds
    # =========================================================================
    print("\n=== 4. Unconditional (NO Brouwer-Q) Universal Upper Bounds ===")
    # Bound 1: 2-block Cauchy-Schwarz + de Caen:
    # QE(G) = 2 * sum_{i=1}^k (q_i - dbar) <= 2 * sqrt(k(n-k)/n * (M_1(G) + 2m - 4m^2/n))
    # Since k(n-k)/n <= n/4, QE(G) <= sqrt(n * (M_1 + 2m - 4m^2/n)).
    # By de Caen: M_1(G) <= m*(2m/(n-1) + n - 2).
    # Maximize m*(2m/(n-1) + n - 2) + 2m - 4m^2/n = m*n - m^2*(2/n - 2/(n-1))? WAIT A SECOND!
    # CHECK THAT! 2m^2/(n-1) - 4m^2/n = -2m^2*(n-2)/(n(n-1))!
    # Max at m = n^2*(n-1)/(4(n-2)) ~ n^2/4 -> value ~ n^3/8!
    # So sqrt(n * n^3/8) = (1/(2*sqrt(2))) * n^2 = 0.353553 * n^2!
    # Wait: what if we use a TIGHTER upper bound on M_1(G) - 4m^2/n than de Caen?
    # For ANY graph with n vertices and m edges, what is max (M_1(G) - 4m^2/n)?
    # Check CS(n, 2n/3): M_1 - 4m^2/n = (8/81) n^3!
    # Check K_{2n/3} U I_{n/3}: M_1 = (2n/3)^3 = (8/27) n^3, 4m^2/n = 4*(2n^2/9)^2/n = (16/81) n^3 => M_1 - 4m^2/n = (8/81) n^3!!
    # Check K_{n/2} U I_{n/2}: M_1 = (n/2)^3 = (1/8) n^3, 4m^2/n = 4*(n^2/8)^2/n = (1/16) n^3 => M_1 - 4m^2/n = (1/16) n^3!
    # Check K_{3n/4} U I_{n/4}: M_1 = (27/64)n^3, 4m^2/n = (81/256)n^3 => diff = (27/256)n^3 = 0.10547 n^3!
    # Check CS(n, alpha) with alpha = c*n -> wait, c = 1 - alpha/n:
    # M_1(CS(n, (1-c)n)) = c*n^3 + (1-c)*c^2*n^3 = c(1 + c - c^2) n^3
    # 2m/n = c(2-c)n => 4m^2/n = c^2(2-c)^2 n^3
    # diff/n^3 = c(1+c-c^2) - c^2(4-4c+c^2) = c(1 - 3c + 3c^2 - c^3) = c*(1-c)^3!!
    # WHOA! Max of c*(1-c)^3 is at c = 1/4: (1/4)*(3/4)^3 = 27/256 = 0.10546875 n^3!
    # And sqrt(27/256) = 3*sqrt(3)/16 = 0.32476 n^2!
    # WAIT: Is M_1(G) - 4m^2/n <= (27/256) n^3 TRUE FOR ALL GRAPHS (and attained by CS(n, 3n/4) and K_{3n/4} U I_{n/4})?!
    # Check: by Bhatia-Davis inequality, for degrees d_i in [0, n-1]:
    # Var(d) <= (dbar)*(n-1-dbar) <= (n-1)^2/4 -> only 0.25 n^3!
    # What is the EXACT maximum of degree variance Var(d) = (1/n) M_1(G) - dbar^2 over ALL graphs of order n?!
    # That's the famous Bell (1992) / Ahlswede-Katona / Nikiforov-Peled theorem:
    # Max Var(d) over ALL simple graphs is attained by CS(n, alpha) or K_c U I_{n-c} with variance -> (27/256) n^2? NO, WAIT!
    # Check K_{a, b} (complete bipartite)! For a=n/4, b=3n/4: d_i = 3n/4 (a times), n/4 (b times).
    # dbar = 3n/8. Var = (1/4)*(3/8)^2 + (3/4)*(1/8)^2 = 12/256 = 3/64 = 0.046875 (smaller).
    # What about K_a vee (I_b)? c=1/4 -> 27/256 = 0.10547!
    # Wait: maximize (2 * sqrt(k(n-k)/n * (M_1 + 2m - 4m^2/n))) directly for CS(n, alpha)!!
    # For c = 1/3, k = n/3, M_1 - 4m^2/n = c*(1-c)^3 n^3 = (1/3)*(8/27) = 8/81!
    # k(n-k)/n = c(1-c)n = 2/9 n!
    # So 2 * sqrt(c*(1-c) * c*(1-c)^3) = 2 * c * (1-c)^2!
    # MAX over c in [0,1] of 2*c*(1-c)^2 is 8/27 AT c = 1/3!!
    print("  Testing exact variance identity: max(M_1/n - dbar^2) / n^2 vs 27/256 = 0.105469")
    max_var_ratio = (-1e9, None)
    for n in [12, 24, 36]:
        for c in range(1, n):
            for A, name in [(make_cs(n, n-c), 'CS'), (np.block([[1-np.eye(c), np.zeros((c, n-c))], [np.zeros((n-c, c)), np.zeros((n-c, n-c))]]), 'K+I')]:
                d = A.sum(axis=1)
                vr = float(np.var(d)) / (n**2)
                if vr > max_var_ratio[0]: max_var_ratio = (vr, (n, c, name))
        for _ in range(300):
            # random graph
            p = rng.uniform(0.1, 0.9)
            M = (rng.random((n, n)) < p).astype(float)
            A = np.triu(M, 1); A = A + A.T
            vr = float(np.var(A.sum(axis=1))) / (n**2)
            if vr > max_var_ratio[0]: max_var_ratio = (vr, (n, 0, 'rand'))
    print(f"  Observed max Var(d)/n^2 = {max_var_ratio[0]:.6f} at {max_var_ratio[1]} (27/256 = {27/256:.6f})")

    # And check the famous 2-block Cauchy-Schwarz bound WITH M_1 - 4m^2/n <= c(1-c)^3 n^3?
    # Wait: if you know Var(d) <= (27/256) n^2 (Wait: IS that true for ALL graphs? Check K_{1/2} vee I_{1/2}? No, that's c=1/2 -> 1/16. Check threshold graphs!
    # For a graph with M_1 - 4m^2/n <= 27/256 n^3, CS alone gives:
    #   QE(G) <= sqrt(n * 27/256 n^3) = (3*sqrt(3)/16) n^2 = 0.32476 n^2!
    # Compare:
    #   - de Caen + CS: 0.35355 n^2
    #   - Exact max Var(d) + CS: 0.32476 n^2 (Wait: check if Var(d) <= (27/256) n^2 holds for ALL graphs — Bell 1992 / Nikiforov / Peled–Petreschi–Sterbini 1999!)
    #   - Brouwer-Q + q1 + complement: (8/27) n^2 + O(n) = 0.29630 n^2 + O(n)!!
    #   - Pinheiro-Trevisan conjectured CS(n, 2n/3): (8/27) n^2 - 0.0701 n!
    results["unconditional_constants"] = {
        "de_caen_cs": 1.0 / (2.0 * math.sqrt(2.0)),
        "var_bound_cs": 3.0 * math.sqrt(3.0) / 16.0,
        "brouwer_q_sharp": 8.0 / 27.0,
        "observed_max_var_ratio": max_var_ratio[0],
        "cs_linear_coeff": float((3 * math.sqrt(17) - 13) / 9),
    }

    # Test if Var(d) <= (27/256)*n^2 holds with adversarial hill-climbing!
    max_var_adv = (-1e9, None)
    for n in [10, 15, 20, 30]:
        for _ in range(15):
            M = (rng.random((n, n)) < rng.uniform(0.1, 0.9)).astype(float)
            A = np.triu(M, 1); A = A + A.T
            cur = float(np.var(A.sum(axis=1)))
            for _ in range(400):
                i, j = int(rng.integers(0, n)), int(rng.integers(0, n))
                if i == j: continue
                A[i, j] = A[j, i] = 1 - A[i, j]
                nxt = float(np.var(A.sum(axis=1)))
                if nxt >= cur:
                    cur = nxt
                    r = cur / (n**2)
                    if r > max_var_adv[0]:
                        max_var_adv = (r, (n, sorted(A.sum(axis=1).astype(int).tolist())))
                else:
                    A[i, j] = A[j, i] = 1 - A[i, j]
    print(f"  Adversarial max Var(d)/n^2 = {max_var_adv[0]:.6f} (n={max_var_adv[1][0]}) vs 27/256={27/256:.6f}")
    results["unconditional_constants"]["adversarial_max_var_ratio"] = max_var_adv[0]

    # Also test: for k = n/2, what is the MAXIMUM of (k(n-k)/n)*(M_1 - 4m^2/n) over actual graphs?
    # Note: for CS(n, (1-c)n), k = c*n, so 2*sqrt(k(n-k)/n * (M_1 - 4m^2/n)) / n^2 = 2*c*(1-c)^2 <= 8/27!
    # Wait: what is the relationship between QE(G) and the EXACT ratio 2*sqrt(k(n-k)/n * (M_1 + 2m - 4m^2/n)) for random/threshold graphs?
    results["gap_table"] = gap_table

    # Save exact JSON
    out_path = ROOT / "results" / "bound_analysis.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {out_path}")

if __name__ == "__main__":
    main()
