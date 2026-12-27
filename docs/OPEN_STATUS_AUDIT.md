# Phase 0 Open Status Audit — Track 5 (Spectral Graph Theory Conjectures)

**Audit Date:** 2026-12-26  
**Repository:** `signless-laplacian-energy-asymptotic-lean`  
**Purpose:** Verify literature status up to December 2026, enforce the peer-reviewed-journal-only rule (lesson from *LAA-D-26-02579*), and lock a genuinely open classical conjecture.

---

## 1. Strategic Rule

> Only target **classical unsolved conjectures or open problems published in peer-reviewed journals** (*Discrete Mathematics*, *Linear Algebra and its Applications*, *Linear and Multilinear Algebra*, *Discrete Applied Mathematics*, *MATCH*, etc.). Never frame a paper around unpublished arXiv preprints or AI-generated conjecture lists.

---

## 2. Verified 2025–2026 Red List (Already Resolved — Do NOT Open)

| Conjecture / Problem | Status as of Dec 2026 | Primary Resolution Reference | Decision |
| :--- | :--- | :--- | :--- |
| **Brouwer's Laplacian Eigenvalue-Sum Conjecture** ($`\sum_{i=1}^k \mu_i(G) \le m + \binom{k+1}{2}`$) | **Resolved (June 2026)** | Kothari & Tudose, `arXiv:2606.12197` (establishes equivalence with Grone–Merris–Bai theorem for split graphs) | **DO NOT OPEN** |
| **Elphick–Farber–Goldberg–Wocjan Square-Energy Conjecture** ($`\min\{s^+(G), s^-(G)\} \ge n-1`$ for connected $`G`$) | **Resolved (July 2026)** | Liu, Tang & Zhang, *"The positive and negative square-energy conjecture"*, `arXiv:2607.18031` (DNN relaxation); extremal graphs characterized by Hu et al., `arXiv:2608.17329` (Aug 2026) | **DO NOT OPEN** |
| **Maximum Laplacian Energy Conjecture (Connected / Pineapple)** | **Resolved (Sept 2026)** | Mojallal, *"A proof of the maximum Laplacian energy conjecture for connected graphs via a sharp eigenvalue-sum bound"*, `arXiv:2609.06442` | **DO NOT OPEN** |
| **Brouwer-type Signless Laplacian Conjecture** (Ashraf–Omidi–Tayfeh-Rezaie 2013, $`S_k^+(G) \le m + \binom{k+1}{2}`$) | **Resolved (Sept 2026)** | Yuan & Zhang, *"On the Brouwer-type Conjecture for Signless Laplacian Eigenvalues of Graphs"*, `arXiv:2609.31355` (incl. equality characterization: $`k=1`$ and star/triangle + isolated vertices) | **DO NOT OPEN** (usable as cited theorem/conditional input) |
| **Bollobás–Nikiforov Conjecture** ($`\lambda_1^2 + \lambda_2^2 \le 2m(1 - 1/\omega)`$) | **Resolved (Oct 2026)** | Coutinho et al.; equality characterization in edge-localized version by Zhang et al., `arXiv:2610.36912` (Oct 2026); random graphs by Liu & Bu, `arXiv:2501.07137` | **DO NOT OPEN** |
| **Nikiforov $`p`$-Energy Extremal Conjecture** ($`1<p<2`$ star; $`p\ge 2`$ path) | **Resolved (2025–2026)** | Tang–Liu–Wang (2025); Liu–Tang (May 2026) | **DO NOT OPEN** |
| **Fan–Yu–Wang Spectral Chromatic Conjecture** ($`3 \le \chi \le n-1`$) | **Resolved (Nov 2025)** | Tang & Elphick (Nov 2025) | **DO NOT OPEN** |

*(Note: Elphick–Wocjan 2018 clique number lower bound $`\frac{n}{n-\sqrt{s^+}} \le \omega(G)`$ has partial progress in Jadav et al., `arXiv:2610.21388`, and Hu's deterministic counterexamples to Elphick–Linz–Wocjan variants, so it is deprioritized relative to our clean published conjecture below.)*

---

## 3. Locked Primary Target (Track 5C): Maximum Signless Laplacian Energy Conjecture

### Original Peer-Reviewed Source
- **Authors:** Lucélia Kowalski Pinheiro and Vilmar Trevisan
- **Title:** *Maximality of the signless Laplacian energy*
- **Journal:** *Discrete Mathematics*, Vol. 341, Issue 1 (January 2018), pp. 33–41
- **DOI:** `10.1016/j.disc.2017.06.021`

### Exact Statement
For a simple graph $`G = (V, E)`$ on $`n`$ vertices and $`m = |E|`$ edges, let $`Q(G) = D(G) + A(G)`$ be its signless Laplacian matrix with eigenvalues $`q_1(G) \ge q_2(G) \ge \dots \ge q_n(G) \ge 0`$, and average degree $`\bar{d} = \frac{2m}{n}`$. The **signless Laplacian energy** is

$$
QE(G) = \sum_{i=1}^{n} \left| q_i(G) - \frac{2m}{n} \right|.
$$

The complete split graph $`CS(n, \alpha) = K_{n-\alpha} \vee \overline{K}_\alpha`$ joins a clique of order $`n-\alpha`$ to an independent set of order $`\alpha`$.

**Conjecture (Pinheiro & Trevisan, 2018):** Among all simple graphs of order $`n`$ ($`n \ge 6`$), the maximum signless Laplacian energy is attained by the complete split graph $`CS(n, \alpha^*)`$ with independent set size $`\alpha^* \approx \frac{2n}{3}`$ (specifically $`\alpha^* = \lfloor (2n+1)/3 \rfloor`$ for $`n \ge 6`$; for $`n = 4, 5`$, the complete graph $`K_n = CS(n, 1)`$ is maximal).

### Open Status Confirmation (as of Dec 2026)
- Targeted searches across arXiv, Crossref/DOI, Semantic Scholar, and ResearchGate confirm **no general proof and no counterexample** have appeared through December 2026.
- Known proved subclasses in Pinheiro & Trevisan (2018) (*Discrete Math.* 341(1): 33–41):
  - All complete split graphs of order $`n`$;
  - Trees, unicyclic graphs, and bicyclic graphs;
  - General graphs satisfying specific edge, cycle, and small-eigenvalue conditions.

### Related Peer-Reviewed Literature
- Abreu, Cardoso, Gutman, Martins & Robbiano (2011), *Bounds for the signless Laplacian energy*, *Linear Algebra Appl.* **435**(10): 2365–2374.
- Ashraf, Omidi & Tayfeh-Rezaie (2013), *On the sum of signless Laplacian eigenvalues of a graph*, *Linear Algebra Appl.* **438**(11): 4539–4546. (Brouwer-type $`Q`$-conjecture, subsequently announced proved by Yuan & Zhang, `arXiv:2609.31355`, Sept 2026.)
- Helmberg, Porto, Torres & Trevisan, *An Interlacing Property of the Signless Laplacian of Threshold Graphs* (interlacing structure for threshold graphs).
- Chen, Liu & Wang (2026), *Signless Laplacian energy and spectral radius of a graph*, *Discrete Appl. Math.* **1** (Jan 2026), DOI `10.1016/j.dam.2025.07.015`.
- Mojallal (Sept 2026), `arXiv:2609.06442` (analogous Laplacian pineapple conjecture proved via sharp $`S_k(G)`$ bounds).

### Exact Gap & Research Attack Plan
1. **High-throughput search & verification (Phase 1):**
   - Exhaustive all labeled graphs for $`n = 4, 5, 6, 7`$;
   - Exhaustive all threshold graphs for $`n = 4..20`$;
   - 24-core multi-start SA (single-edge flips + fixed-$`m`$ swaps) on general graphs up to $`n = 60`$ across three objectives: unrestricted $`\max QE(G)`$, restricted $`k \ge \lceil n/2 \rceil`$ regime, and fixed-$`m`$ $`\max S_k^+(G)`$ near $`m(CS(n, \alpha^*))`$;
   - Structured families sweep ($`n = 6..60`$): complete multipartite, split graphs $`K_c \vee H`$, complements of trees/unicyclic/pineapple graphs.
   - All key candidates and runner-ups independently verified to 100 decimal digits via `mpmath`.
2. **Exact algebraic & spectral bound sharpening (Phase 2):**
   - Closed-form $`QE(CS(n, \alpha)) = \frac{8}{27} n^2 + \frac{3\sqrt{17} - 13}{9} n + O(1)`$ and proof of optimality of $`\alpha^* = \lfloor (2n+1)/3 \rfloor`$ among complete split graphs;
   - Universal asymptotically sharp upper bound $`\frac{8}{27} n^2 + O(n)`$ combining the $`Q`$-eigenvalue-sum bound $`S_k^+(G) \le m + \binom{k+1}{2}`$, sharp $`q_1(G) \le \frac{2m}{n-1} + n - 2`$ (Feng–Yu / Das), and the complement identity $`Q(G) + Q(\overline{G}) = (n-2)I + J`$;
   - Sharpen both $`k < n/2`$ and $`k \ge n/2`$ $`O(n)`$ gaps (testing whether $`k \ge n/2`$ can be closed strictly below $`QE(CS(n, \alpha^*))`$!);
   - Also analyze unconditional (no Brouwer-$`Q`$) bounds via Cauchy–Schwarz / de Caen / Frobenius norm / threshold interlacing.
3. **Formal verification (Phase 3, planned after planner review):**
   - Lean 4.36.0 formalization of core algebraic bounds, exact $`CS`$ closed form, and verified inequalities (zero `sorry`, zero `native_decide`, standard axioms only).

---

## 4. Secondary Backup (Not Started)

- **Track 5B:** Variable Euler–Sombor matrix $`A_{\mathrm{EU}}^\lambda`$ (spectral radius $`\rho_{\mathrm{EU}}^\lambda`$ and energy $`\mathcal{E}_{\mathrm{EU}}^\lambda`$ on chemical trees, unicyclic, and bicyclic graphs for $`\lambda \in [-2, 2]`$). Retained solely as a backup if needed.
