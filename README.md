# Signless Laplacian Energy Asymptotics & Lean 4 Verification

Standalone research, computation, and Lean 4.36.0 formalization repository addressing the **Maximum Signless Laplacian Energy Conjecture** of **Pinheiro & Trevisan (2018)** (*Discrete Mathematics* 341(1): 33–41, DOI `10.1016/j.disc.2017.06.021`).

- **Author:** Wangchaohong Ke (`kewangchaohong@gmail.com`, ORCID [`0009-0005-2875-719X`](https://orcid.org/0009-0005-2875-719X))
- **Affiliation:** School of Chemistry and Molecular Engineering, East China University of Science and Technology, 130 Meilong Road, Shanghai 200237, China
- **License:** Apache-2.0 (code & formalization); CC BY 4.0 (companion manuscript)

## Main Results

1. **Unified degree–neighbor inequality (`SpectralRadius.lean`):** For every simple graph of order $`n \ge 2`$ and vertex $`u`$,
   $`(n-1)(d_u^2 + \sum_{v \sim u} d_v) \le d_u(2m + (n-1)(n-2))`$, yielding self-contained proofs of the Feng–Yu/Das spectral radius bound and de Caen's inequality.
2. **Asymptotically sharp upper bound at constant $`8/27`$ (`MainBounds.lean`):** For every graph of order $`n \ge 4`$ satisfying the Brouwer-type $`Q`$-inequality $`S_k^+(G) \le m + \binom{k+1}{2}`$ (without invoking it on $`\overline{G}`$),
   $`\mathrm{QE}(G) \le \frac{(2n+1)^3}{27n} = \frac{8}{27}n^2 + \frac{4}{9}n + \frac{2}{9} + \frac{1}{27n}`$,
   with the sharper lower-spectrum bound $`\frac{8}{27}n^2 + \frac{4}{27}n + 1`$ for $`2 \le k < n/2`$.
3. **Complete split eigenvectors & matching asymptotics (`CompleteSplit.lean`):** Verifies all three eigenvector families and quotient discriminant of $`\mathrm{CS}(n, n-c)`$, and proves $`\mathrm{QE}_{\mathrm{CS}}(3t, t) \ge \frac{8}{27}n^2 + \frac{3\sqrt{17}-13}{9}n`$ (spectral multiplicity completeness and eigenvalue ordering are proved analytically in Theorem 4.1 and certified to 100 digits in `mpmath`).
4. **Unconditional bound (`MainBounds.lean`):** Without any Brouwer-type assumption, $`\mathrm{QE}(G)^2 \le \frac{n^4(n-1)}{8(n-2)}`$ for all $`n \ge 3`$.

## Scope Transparency

- **Unconditional:** Theorems 2.1, 2.2, 3.3, and 4.1, plus Theorem 3.1 as a conditional theorem taking `SatisfiesBrouwerQ G` (hence unconditional for regular, threshold, split, bipartite, unicyclic, bicyclic, and cograph families).
- **Preprint-conditional universal corollary:** Applying Theorem 3.1 to all simple graphs explicitly cites Yuan & Zhang (`arXiv:2609.31355`, Sept 2026).

## Directory Structure

- `docs/OPEN_STATUS_AUDIT.md` — Literature status audit (2025–2026 resolved red list + locked target)
- `src/qe_search.cpp` — 24-core OpenMP C++17 cyclic Jacobi search suite (optional CLI output path, default `results/phase1_search.json`)
- `src/verify_mpmath.py` — Deterministic 100-digit `mpmath` certification (`--check` supported)
- `src/verify_exact_bounds.py` — Deterministic SymPy finite-$`n`$ algebraic identity checks (`--check` supported)
- `src/explore_bounds.py` — SymPy closed-form asymptotics and linear-gap analysis
- `results/` — Deterministic JSON verification logs
- `lean/` — Standalone Lean 4.36.0 project (`SignlessLaplacian`: 35/35 theorems, standard axioms only)
- `paper/` — LaTeX manuscript (`Ke_2026_Asymptotic_Max_Signless_Laplacian_Energy.tex`, `refs.bib`, PDF)
- `verify.sh` — Non-mutating end-to-end verification script (preserves `SHA256SUMS.txt`)
- `SHA256SUMS.txt` — Integrity checksums for all archived files

## Independent Reproduction

```bash
bash verify.sh
```
