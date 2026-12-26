/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
import SignlessLaplacian.SpectralRadius
import SignlessLaplacian.CompleteSplit

/-!
# Main Asymptotically Sharp and Unconditional Signless Laplacian Energy Bounds

This module proves:
* `qe_universal_asymptotic_sharp_bound`: for any graph on `n ≥ 4` vertices satisfying the
  Brouwer-type signless Laplacian eigenvalue-sum bound `S_k⁺(G) ≤ m + k(k+1)/2`,
  `QE(G) ≤ (2n + 1)³ / (27n) = (8/27) n² + (4/9) n + 2/9 + 1/(27n)`, with the tighter linear
  term `(8/27) n² + (4/27) n + 1` in the lower-spectrum regime `2 ≤ k < n/2`.
* `qe_unconditional_de_caen_bound`: unconditionally for every simple graph on `n ≥ 3` vertices,
  `QE(G)² ≤ n⁴ (n - 1) / (8 (n - 2))`.
-/

open Matrix BigOperators Finset SimpleGraph

namespace SignlessLaplacian

variable {n : ℕ}

/-- Signless Laplacian energy `QE(G) = ∑ i, |q_i(G) - 2m / n|`. -/
noncomputable def signlessLaplacianEnergy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card (Fin n)),
    |(qMatrix_isHermitian G).eigenvalues₀ i - 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)|

/-- The prefix sum `S_k⁺(G) = ∑_{i < k} q_i(G)` of the `k` largest signless Laplacian
    eigenvalues. -/
noncomputable def skPlus (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
    (qMatrix_isHermitian G).eigenvalues₀ i

/-- Exact trace-balance prefix representation:
    for any sequence `q` with `∑ q_i = n * d̄` and any index set `S` separating `q_i ≥ d̄` from
    `q_i < d̄`, we have `∑ |q_i - d̄| = 2 * (∑_{i ∈ S} q_i - |S| * d̄)`. -/
theorem qe_eq_two_mul_prefix {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (dbar : ℝ) (hsum : ∑ i : ι, q i = (Fintype.card ι : ℝ) * dbar)
    (S : Finset ι)
    (hpos : ∀ i ∈ S, dbar ≤ q i)
    (hneg : ∀ i ∉ S, q i ≤ dbar) :
    ∑ i : ι, |q i - dbar| = 2 * ((∑ i ∈ S, q i) - (S.card : ℝ) * dbar) := by
  classical
  have hsplit : ∑ i : ι, |q i - dbar| =
      (∑ i ∈ S, |q i - dbar|) + ∑ i ∈ Sᶜ, |q i - dbar| := by
    rw [Finset.sum_add_sum_compl]
  have hsum_pos : ∑ i ∈ S, |q i - dbar| = (∑ i ∈ S, q i) - (S.card : ℝ) * dbar := by
    calc ∑ i ∈ S, |q i - dbar|
        = ∑ i ∈ S, (q i - dbar) :=
            Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (hpos i hi))
      _ = (∑ i ∈ S, q i) - (S.card : ℝ) * dbar := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_neg : ∑ i ∈ Sᶜ, |q i - dbar| = (Sᶜ.card : ℝ) * dbar - ∑ i ∈ Sᶜ, q i := by
    calc ∑ i ∈ Sᶜ, |q i - dbar|
        = ∑ i ∈ Sᶜ, (dbar - q i) :=
            Finset.sum_congr rfl fun i hi => by
              have hni : i ∉ S := by simpa using hi
              rw [abs_of_nonpos (sub_nonpos.mpr (hneg i hni))]; ring
      _ = (Sᶜ.card : ℝ) * dbar - ∑ i ∈ Sᶜ, q i := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hq_split : (∑ i ∈ S, q i) + ∑ i ∈ Sᶜ, q i = (Fintype.card ι : ℝ) * dbar := by
    rw [Finset.sum_add_sum_compl, hsum]
  have hcard_split : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl S
  have hcard_mul : (S.card : ℝ) * dbar + (Sᶜ.card : ℝ) * dbar = (Fintype.card ι : ℝ) * dbar := by
    rw [← add_mul, hcard_split]
  linarith

/-- For every graph `G` on `Fin n` (`n ≥ 1`), there exists a prefix cutoff `k ∈ {0, ..., n}`
    such that `QE(G) = 2 * (S_k⁺(G) - k * 2m / n)`. -/
theorem exists_cutoff_qe_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧
      signlessLaplacianEnergy G =
        2 * (skPlus G k - (k : ℝ) * (2 * (G.edgeFinset.card : ℝ) / (n : ℝ))) := by
  let hQ := qMatrix_isHermitian G
  set dbar : ℝ := 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)
  let S : Finset (Fin (Fintype.card (Fin n))) :=
    Finset.univ.filter (fun i => dbar ≤ hQ.eigenvalues₀ i)
  refine ⟨S.card, ?_, ?_⟩
  · calc S.card ≤ (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).card := Finset.card_le_univ S
      _ = n := by simp
  · have hS_eq : S = Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < S.card) := by
      have hdown : ∀ i j : Fin (Fintype.card (Fin n)), i.val ≤ j.val → j ∈ S → i ∈ S := by
        intro i j hij hj
        have hdj : dbar ≤ hQ.eigenvalues₀ j := (mem_filter.mp hj).2
        have hle : hQ.eigenvalues₀ j ≤ hQ.eigenvalues₀ i := hQ.eigenvalues₀_antitone hij
        exact mem_filter.mpr ⟨mem_univ i, le_trans hdj hle⟩
      have hsub : S ⊆ Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin n)) => i.val < S.card) := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ i, ?_⟩
        by_contra hge
        push Not at hge
        have hle_sub :
            Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val ≤ i.val) ⊆ S :=
          fun j hj => hdown j i (mem_filter.mp hj).2 hi
        have hc := Finset.card_le_card hle_sub
        have hcf : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val ≤ i.val)).card =
            i.val + 1 := by
          have : Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => j.val ≤ i.val) =
              (Finset.univ : Finset (Fin (i.val + 1))).map
                (Fin.castLEEmb (by omega : i.val + 1 ≤ Fintype.card (Fin n))) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
            exact ⟨fun h => ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩,
              fun ⟨r, hr⟩ => by rw [← hr]; exact Nat.le_of_lt_succ r.isLt⟩
          rw [this, Finset.card_map, Finset.card_fin]
        omega
      have hcard_eq : (Finset.univ.filter
          (fun i : Fin (Fintype.card (Fin n)) => i.val < S.card)).card = S.card := by
        have hS_le : S.card ≤ Fintype.card (Fin n) := by simpa using Finset.card_le_univ S
        have : Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < S.card) =
            (Finset.univ : Finset (Fin S.card)).map (Fin.castLEEmb hS_le) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
          exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
        rw [this, Finset.card_map, Finset.card_fin]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
    have hsum : ∑ i : Fin (Fintype.card (Fin n)), hQ.eigenvalues₀ i =
        (Fintype.card (Fin (Fintype.card (Fin n))) : ℝ) * dbar := by
      rw [sum_eigenvalues₀_eq_two_mul_edges]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [Fintype.card_fin, dbar]
      field_simp [hn_ne]
    have hqe := qe_eq_two_mul_prefix hQ.eigenvalues₀ dbar hsum S
      (fun i hi => (mem_filter.mp hi).2)
      (fun i hi => le_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)))
    change ∑ i, |hQ.eigenvalues₀ i - dbar| =
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < S.card),
        hQ.eigenvalues₀ i - (S.card : ℝ) * dbar)
    rw [hqe]
    congr 2
    exact congrArg (fun T => ∑ i ∈ T, hQ.eigenvalues₀ i) hS_eq

/-- Three-variable AM–GM in cubic form via exact SOS identity:
    `27 a b c ≤ (a + b + c)³` for all `a, b, c ≥ 0`. -/
theorem amgm3_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hident : (a + b + c) ^ 3 - 27 * a * b * c =
      (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have h1 : 0 ≤ (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    positivity
  have h2 : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    positivity
  linarith

/-- Brouwer-type signless Laplacian eigenvalue-sum hypothesis (Ashraf–Omidi–Tayfeh-Rezaie 2013;
    proved for regular, threshold, split, bipartite, unicyclic, bicyclic, cograph families, and
    announced for all graphs by Yuan & Zhang, `arXiv:2609.31355`). -/
def SatisfiesBrouwerQ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ k : ℕ, k ≤ n → skPlus G k ≤ (G.edgeFinset.card : ℝ) + (k : ℝ) * ((k : ℝ) + 1) / 2

/-- Upper-spectrum regime bound (`n/2 ≤ k ≤ n`):
    intersecting `S_k⁺(G) ≤ 2m` with Brouwer-`Q` gives
    `2 * (S_k⁺(G) - 2km/n) ≤ 2(n-k)k(k+1)/n ≤ (2n+1)³/(27n)`. -/
theorem qe_upper_regime_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hb : SatisfiesBrouwerQ G)
    (k : ℕ) (hk_lo : (n : ℝ) / 2 ≤ (k : ℝ)) (hk_hi : k ≤ n) :
    2 * (skPlus G k - (k : ℝ) * (2 * (G.edgeFinset.card : ℝ) / (n : ℝ))) ≤
      (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have htr : skPlus G k ≤ 2 * m := by
    have h1 : skPlus G k ≤ ∑ i : Fin (Fintype.card (Fin n)),
        (qMatrix_isHermitian G).eigenvalues₀ i :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => qMatrix_eigenvalues₀_nonneg G i)
    rw [sum_eigenvalues₀_eq_two_mul_edges] at h1
    exact h1
  have hbr : skPlus G k ≤ m + (k : ℝ) * ((k : ℝ) + 1) / 2 := hb k hk_hi
  have hstep1 : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
      2 * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((k : ℝ) + 1) / (n : ℝ) := by
    by_cases hm : m ≤ (k : ℝ) * ((k : ℝ) + 1) / 2
    · have hcoef : 0 ≤ (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_hi
        linarith
      have hmid : 2 * (2 * m - (k : ℝ) * (2 * m / (n : ℝ))) =
          4 * m * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
      have hle1 : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
          4 * m * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by linarith
      have hle2 : 4 * m * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ≤
          2 * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((k : ℝ) + 1) / (n : ℝ) := by
        rw [div_le_div_iff_of_pos_right hn_pos]
        nlinarith
      linarith
    · push Not at hm
      have hmid : 2 * (m + (k : ℝ) * ((k : ℝ) + 1) / 2 - (k : ℝ) * (2 * m / (n : ℝ))) =
          (2 * m * ((n : ℝ) - 2 * (k : ℝ)) + (n : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      have hle1 : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
          (2 * m * ((n : ℝ) - 2 * (k : ℝ)) + (n : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) / (n : ℝ) := by
        linarith
      have hle2 :
          (2 * m * ((n : ℝ) - 2 * (k : ℝ)) + (n : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) / (n : ℝ) ≤
            2 * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((k : ℝ) + 1) / (n : ℝ) := by
        rw [div_le_div_iff_of_pos_right hn_pos]
        nlinarith
      linarith
  have hamgm : 2 * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((k : ℝ) + 1) / (n : ℝ) ≤
      (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
    have ha : 0 ≤ 2 * ((n : ℝ) - (k : ℝ)) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_hi
      linarith
    have hb' : 0 ≤ (k : ℝ) := by positivity
    have hc : 0 ≤ (k : ℝ) + 1 := by positivity
    have hcube := amgm3_cube ha hb' hc
    have hsum_eq : 2 * ((n : ℝ) - (k : ℝ)) + (k : ℝ) + ((k : ℝ) + 1) = 2 * (n : ℝ) + 1 := by ring
    rw [hsum_eq] at hcube
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith
  linarith

/-- Exact finite-`n` polynomial inequality for the lower-spectrum regime (`2 ≤ k < n/2`, `n ≥ 4`):
    `P_<(n, k) ≤ (8/27) n² + (4/27) n + 1`. -/
theorem lower_regime_poly_le (nr kr : ℝ) (hn : 4 ≤ nr) (hk2 : 2 ≤ kr) (hkn : 2 * kr < nr) :
    kr * ((nr - 1) * (nr - 2 * kr) * (2 * nr - kr - 5) + nr * (nr - 3) * (kr + 1)) /
        (nr * (nr - 3)) ≤
      (8 / 27 : ℝ) * nr ^ 2 + (4 / 27 : ℝ) * nr + 1 := by
  have hden : 0 < nr * (nr - 3) := by nlinarith
  rw [div_le_iff₀ hden]
  set u := nr - 3 * kr
  have hu_lo : -nr / 2 < u := by dsimp [u]; linarith
  have hk_eq : kr = (nr - u) / 3 := by dsimp [u]; ring
  rw [hk_eq]
  have hclear : 0 ≤ 27 * (((8 / 27 : ℝ) * nr ^ 2 + (4 / 27 : ℝ) * nr + 1) * (nr * (nr - 3)) -
      (nr - u) / 3 * ((nr - 1) * (nr - 2 * ((nr - u) / 3)) * (2 * nr - (nr - u) / 3 - 5) +
        nr * (nr - 3) * ((nr - u) / 3 + 1))) := by
    have hpoly : 27 * (((8 / 27 : ℝ) * nr ^ 2 + (4 / 27 : ℝ) * nr + 1) * (nr * (nr - 3)) -
        (nr - u) / 3 * ((nr - 1) * (nr - 2 * ((nr - u) / 3)) * (2 * nr - (nr - u) / 3 - 5) +
          nr * (nr - 3) * ((nr - u) / 3 + 1))) =
        2 * (nr - 1) * u ^ 3 + (6 * nr ^ 2 - 30 * nr + 30) * u ^ 2 +
          6 * nr * (2 * nr - 7) * u + 27 * nr * (nr - 3) := by ring
    rw [hpoly]
    by_cases hn6 : 6 ≤ nr
    · by_cases hu0 : 0 ≤ u
      · have h1 : 0 ≤ 2 * (nr - 1) * u ^ 3 := mul_nonneg (by linarith) (pow_nonneg hu0 3)
        have h2 : 0 ≤ (6 * nr ^ 2 - 30 * nr + 30) * u ^ 2 :=
          mul_nonneg (by nlinarith) (sq_nonneg u)
        have h3 : 0 ≤ 6 * nr * (2 * nr - 7) * u :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu0
        have h4 : 0 ≤ 27 * nr * (nr - 3) := by nlinarith
        linarith
      · push Not at hu0
        set t := -u
        have ht_pos : 0 < t := by dsimp [t]; linarith
        have ht_le : t ≤ nr / 2 := by dsimp [t]; linarith
        have hrew : 2 * (nr - 1) * u ^ 3 + (6 * nr ^ 2 - 30 * nr + 30) * u ^ 2 +
            6 * nr * (2 * nr - 7) * u + 27 * nr * (nr - 3) =
            t ^ 2 * ((6 * nr ^ 2 - 30 * nr + 30) - 2 * (nr - 1) * t) +
              (27 * nr * (nr - 3) - 6 * nr * (2 * nr - 7) * t) := by
          have : u = -t := by dsimp [t]; ring
          rw [this]; ring
        rw [hrew]
        have hc2 : 5 * nr ^ 2 - 29 * nr + 30 ≤
            (6 * nr ^ 2 - 30 * nr + 30) - 2 * (nr - 1) * t := by nlinarith
        have hq : 0 ≤ (5 * nr ^ 2 - 29 * nr + 30) * t ^ 2 -
            6 * nr * (2 * nr - 7) * t + 27 * nr * (nr - 3) := by
          have hA : 0 < 5 * nr ^ 2 - 29 * nr + 30 := by nlinarith
          have hdisc : 0 ≤ 4 * (5 * nr ^ 2 - 29 * nr + 30) * (27 * nr * (nr - 3)) -
              (6 * nr * (2 * nr - 7)) ^ 2 := by
            have : 4 * (5 * nr ^ 2 - 29 * nr + 30) * (27 * nr * (nr - 3)) -
                (6 * nr * (2 * nr - 7)) ^ 2 =
                36 * nr * (11 * nr ^ 3 - 104 * nr ^ 2 + 302 * nr - 270) := by ring
            rw [this]
            have hcub : 0 ≤ 11 * nr ^ 3 - 104 * nr ^ 2 + 302 * nr - 270 := by
              set s := nr - 6
              have hs : 0 ≤ s := by dsimp [s]; linarith
              have hnr_s : nr = 6 + s := by dsimp [s]; ring
              rw [hnr_s]
              have : 11 * (6 + s) ^ 3 - 104 * (6 + s) ^ 2 + 302 * (6 + s) - 270 =
                  11 * s ^ 3 + 94 * s ^ 2 + 242 * s + 174 := by ring
              rw [this]; positivity
            positivity
          nlinarith [sq_nonneg (2 * (5 * nr ^ 2 - 29 * nr + 30) * t - 6 * nr * (2 * nr - 7))]
        nlinarith [sq_nonneg t]
    · push Not at hn6
      set w := kr - 2
      set d := nr - 2 * kr
      have hw : 0 ≤ w := by dsimp [w]; linarith
      have hd : 0 < d := by dsimp [d]; linarith
      have hw1 : w < 1 := by dsimp [w]; linarith
      have hd2 : d < 2 := by dsimp [d]; linarith
      have hnr_eq : nr = 4 + 2 * w + d := by dsimp [w, d]; ring
      have hu_eq : u = d - w - 2 := by dsimp [u, w, d]; ring
      have hdw :
          2 * (nr - 1) * u ^ 3 + (6 * nr ^ 2 - 30 * nr + 30) * u ^ 2 +
            6 * nr * (2 * nr - 7) * u + 27 * nr * (nr - 3) =
          8 * d ^ 4 + 10 * d ^ 3 * w + 3 * d ^ 2 + 155 * d +
            20 * w ^ 4 + 54 * w ^ 3 + 66 * w ^ 2 + 94 * w + 36 +
            (174 * d * w - 24 * d ^ 2 * w ^ 2 - 54 * d ^ 2 * w - 14 * d * w ^ 3) := by
        rw [hnr_eq, hu_eq]; ring
      rw [hdw]
      have hneg1 : 24 * d ^ 2 * w ^ 2 ≤ 48 * d * w := by
        have hdw_le : d * w ≤ 2 := by nlinarith
        have hdw_nn : 0 ≤ d * w := by positivity
        nlinarith
      have hneg2 : 54 * d ^ 2 * w ≤ 108 * d * w := by
        have hdw_nn : 0 ≤ d * w := by positivity
        nlinarith
      have hneg3 : 14 * d * w ^ 3 ≤ 14 * d * w := by
        have hdw_nn : 0 ≤ d * w := by positivity
        have hw2 : w ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hrem : 0 ≤ 8 * d ^ 4 + 10 * d ^ 3 * w + 3 * d ^ 2 + 155 * d +
          20 * w ^ 4 + 54 * w ^ 3 + 66 * w ^ 2 + 94 * w + 36 := by positivity
      have hdw_nn : 0 ≤ d * w := by positivity
      linarith
  linarith

/-- Lower-spectrum regime bound (`1 ≤ k < n/2`, `n ≥ 4`):
    intersecting Brouwer-`Q` with `S_k⁺(G) ≤ 2m/(n-1) + k(n-2)` yields
    `2 * (S_k⁺(G) - 2km/n) ≤ (2n+1)³/(27n)` (and for `k ≥ 2`, `≤ (8/27) n² + (4/27) n + 1`). -/
theorem qe_lower_regime_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (hb : SatisfiesBrouwerQ G)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_hi : (k : ℝ) < (n : ℝ) / 2) :
    2 * (skPlus G k - (k : ℝ) * (2 * (G.edgeFinset.card : ℝ) / (n : ℝ))) ≤
      (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_le_n : k ≤ n := by
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  set m : ℝ := (G.edgeFinset.card : ℝ)
  have hbr : skPlus G k ≤ m + (k : ℝ) * ((k : ℝ) + 1) / 2 := hb k hk_le_n
  have hfy : skPlus G k ≤ 2 * m / ((n : ℝ) - 1) + (k : ℝ) * ((n : ℝ) - 2) :=
    sk_plus_le_feng_yu G (by omega) k hk1 hk_le_n
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hm_le : m ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hcard := G.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin] at hcard
      have hc : (G.edgeFinset.card : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hch : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hnat : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hcast := congrArg (fun x : ℕ => (x : ℝ)) hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
        exact hcast
      linarith
    have h1 : 2 * (skPlus G 1 - (1 : ℝ) * (2 * m / (n : ℝ))) ≤ 2 * ((n : ℝ) - 1) := by
      have hdiff : 2 * m / ((n : ℝ) - 1) - 2 * m / (n : ℝ) ≤ 1 := by
        rw [div_sub_div _ _ (ne_of_gt hn1_pos) (ne_of_gt hn_pos), div_le_one (by positivity)]
        nlinarith
      push_cast at hfy ⊢
      linarith
    have h2 : 2 * ((n : ℝ) - 1) ≤ (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [sq_nonneg ((n : ℝ) - 4)]
    linarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    set m_int : ℝ := (k : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - (k : ℝ) - 5) / (2 * ((n : ℝ) - 3))
    have hP_le : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
        (k : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * (k : ℝ)) * (2 * (n : ℝ) - (k : ℝ) - 5) +
          (n : ℝ) * ((n : ℝ) - 3) * ((k : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 3)) := by
      by_cases hm : m ≤ m_int
      · have hsl : 0 ≤ 1 - 2 * (k : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; linarith
        have hstep : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
            2 * (m * (1 - 2 * (k : ℝ) / (n : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) := by
          have : m + (k : ℝ) * ((k : ℝ) + 1) / 2 - (k : ℝ) * (2 * m / (n : ℝ)) =
              m * (1 - 2 * (k : ℝ) / (n : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2 := by
            field_simp [ne_of_gt hn_pos]; ring
          linarith
        have hmono : 2 * (m * (1 - 2 * (k : ℝ) / (n : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) ≤
            2 * (m_int * (1 - 2 * (k : ℝ) / (n : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) := by
          nlinarith
        have heq_P : 2 * (m_int * (1 - 2 * (k : ℝ) / (n : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) =
            (k : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * (k : ℝ)) * (2 * (n : ℝ) - (k : ℝ) - 5) +
              (n : ℝ) * ((n : ℝ) - 3) * ((k : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 3)) := by
          simp only [m_int]
          field_simp [ne_of_gt hn_pos, ne_of_gt hn3_pos]
        linarith
      · push Not at hm
        have hsl : 2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ) ≤ 0 := by
          rw [sub_nonpos, div_le_div_iff₀ hn1_pos hn_pos]
          have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have hstep : 2 * (skPlus G k - (k : ℝ) * (2 * m / (n : ℝ))) ≤
            2 * (m * (2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ)) +
              (k : ℝ) * ((n : ℝ) - 2)) := by
          have : 2 * m / ((n : ℝ) - 1) + (k : ℝ) * ((n : ℝ) - 2) -
                (k : ℝ) * (2 * m / (n : ℝ)) =
              m * (2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ)) +
                (k : ℝ) * ((n : ℝ) - 2) := by
            field_simp [ne_of_gt hn1_pos, ne_of_gt hn_pos]; ring
          linarith
        have hmono : 2 * (m * (2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ)) +
              (k : ℝ) * ((n : ℝ) - 2)) ≤
            2 * (m_int * (2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ)) +
              (k : ℝ) * ((n : ℝ) - 2)) := by
          nlinarith
        have heq_P : 2 * (m_int * (2 / ((n : ℝ) - 1) - 2 * (k : ℝ) / (n : ℝ)) +
              (k : ℝ) * ((n : ℝ) - 2)) =
            (k : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2 * (k : ℝ)) * (2 * (n : ℝ) - (k : ℝ) - 5) +
              (n : ℝ) * ((n : ℝ) - 3) * ((k : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) - 3)) := by
          simp only [m_int]
          field_simp [ne_of_gt hn1_pos, ne_of_gt hn_pos, ne_of_gt hn3_pos]
          ring
        linarith
    have hpoly := lower_regime_poly_le (n : ℝ) (k : ℝ)
      (by exact_mod_cast hn) hk2 (by linarith)
    have hdom : (8 / 27 : ℝ) * (n : ℝ) ^ 2 + (4 / 27 : ℝ) * (n : ℝ) + 1 ≤
        (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith

/-- **Main Theorem (Asymptotically Sharp Universal Upper Bound):**
    For every simple graph `G` on `n ≥ 4` vertices satisfying the Brouwer-type signless
    Laplacian inequality `S_k⁺(G) ≤ m + k(k+1)/2` (proved for regular, threshold, split,
    bipartite, unicyclic, bicyclic, and cograph families, and announced in general by
    Yuan & Zhang, `arXiv:2609.31355`),
    `QE(G) ≤ (2n + 1)³ / (27n) = (8/27) n² + (4/9) n + 2/9 + 1/(27n)`. -/
theorem qe_universal_asymptotic_sharp_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (hb : SatisfiesBrouwerQ G) :
    signlessLaplacianEnergy G ≤ (2 * (n : ℝ) + 1) ^ 3 / (27 * (n : ℝ)) := by
  obtain ⟨k, hkn, hqe⟩ := exists_cutoff_qe_eq G (by omega)
  rw [hqe]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [skPlus, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Nat.cast_zero,
      zero_mul, sub_zero, mul_zero]
    positivity
  · by_cases hhalf : (k : ℝ) < (n : ℝ) / 2
    · exact qe_lower_regime_bound G hn hb k (Nat.one_le_iff_ne_zero.mpr hk0) hhalf
    · exact qe_upper_regime_bound G (by omega) hb k (not_lt.mp hhalf) hkn

/-- **Unconditional Theorem (de Caen + Cauchy–Schwarz):**
    For every simple graph `G` on `n ≥ 3` vertices (with NO Brouwer-`Q` hypothesis),
    `QE(G)² ≤ n⁴ (n - 1) / (8 (n - 2))`. -/
theorem qe_unconditional_de_caen_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) :
    (signlessLaplacianEnergy G) ^ 2 ≤
      (n : ℝ) ^ 4 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2)) := by
  let hQ := qMatrix_isHermitian G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set dbar : ℝ := 2 * m / (n : ℝ)
  have hcs : (signlessLaplacianEnergy G) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin (Fintype.card (Fin n)), (hQ.eigenvalues₀ i - dbar) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin (Fintype.card (Fin n)))))
      (f := fun i => |hQ.eigenvalues₀ i - dbar|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
    exact h
  have hvar : ∑ i : Fin (Fintype.card (Fin n)), (hQ.eigenvalues₀ i - dbar) ^ 2 =
      (zagreb1 G : ℝ) + 2 * m - 4 * m ^ 2 / (n : ℝ) := by
    have hexp : ∀ i : Fin (Fintype.card (Fin n)),
        (hQ.eigenvalues₀ i - dbar) ^ 2 =
          (hQ.eigenvalues₀ i) ^ 2 - 2 * dbar * hQ.eigenvalues₀ i + dbar ^ 2 := by
      intro i; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_eigenvalues₀_sq_eq, sum_eigenvalues₀_eq_two_mul_edges]
    simp only [dbar, m]
    field_simp [ne_of_gt hn_pos]
    ring
  rw [hvar] at hcs
  have hdc := de_caen_m1_bound G (by omega)
  have hF_le : (zagreb1 G : ℝ) + 2 * m - 4 * m ^ 2 / (n : ℝ) ≤
      (n : ℝ) ^ 3 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2)) := by
    have h1 : (zagreb1 G : ℝ) + 2 * m - 4 * m ^ 2 / (n : ℝ) ≤
        m * (2 * m / ((n : ℝ) - 1) + ((n : ℝ) - 2)) + 2 * m - 4 * m ^ 2 / (n : ℝ) := by linarith
    have h2 : m * (2 * m / ((n : ℝ) - 1) + ((n : ℝ) - 2)) + 2 * m - 4 * m ^ 2 / (n : ℝ) =
        m * (n : ℝ) - 2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) * m ^ 2 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]; ring
    set m_star : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) - 1) / (4 * ((n : ℝ) - 2))
    have hsq : (n : ℝ) ^ 3 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2)) -
        (m * (n : ℝ) - 2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) * m ^ 2) =
        2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) * (m - m_star) ^ 2 := by
      simp only [m_star]
      field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hn2_pos]
      ring
    have hnn : 0 ≤ 2 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) * (m - m_star) ^ 2 := by
      positivity
    linarith
  have hmul : (n : ℝ) * ((zagreb1 G : ℝ) + 2 * m - 4 * m ^ 2 / (n : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) ^ 3 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2))) :=
    mul_le_mul_of_nonneg_left hF_le (le_of_lt hn_pos)
  have hfinal : (n : ℝ) * ((n : ℝ) ^ 3 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2))) =
      (n : ℝ) ^ 4 * ((n : ℝ) - 1) / (8 * ((n : ℝ) - 2)) := by ring
  linarith

end SignlessLaplacian
