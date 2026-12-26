/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
import SignlessLaplacian.Basic

/-!
# Unified Degree–Neighbor Inequality, Spectral Radius, and de Caen Bounds

This module proves the elementary degree–neighbor inequality
`(n - 1) * (d(u)² + ∑_{v ~ u} d(v)) ≤ d(u) * (2m + (n - 1)(n - 2))` and derives both
de Caen's inequality `M₁(G) ≤ m * (2m / (n - 1) + n - 2)` and the Feng–Yu/Das spectral
radius bound `q₁(G) ≤ 2m / (n - 1) + n - 2`, together with the prefix bound
`S_k⁺(G) ≤ 2m / (n - 1) + k (n - 2)`.
-/

open Matrix BigOperators Finset SimpleGraph

namespace SignlessLaplacian

variable {n : ℕ}

/-- Key elementary inequality underlying both Feng–Yu's `q₁` bound and de Caen's `M₁` bound:
    for every `n ≥ 2` and every vertex `u`,
    `(n - 1) * (d(u)² + ∑_{v ~ u} d(v)) ≤ d(u) * (2m + (n - 1)(n - 2))`. -/
theorem degree_sq_add_neighbor_sum_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (u : Fin n) :
    (n - 1) * (G.degree u ^ 2 + ∑ v ∈ G.neighborFinset u, G.degree v) ≤
      G.degree u * (2 * G.edgeFinset.card + (n - 1) * (n - 2)) := by
  set d := G.degree u
  by_cases hd0 : d = 0
  · have hNempty : G.neighborFinset u = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree]
      exact hd0
    rw [hd0, hNempty]
    simp
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  set N := G.neighborFinset u
  have hN_card : N.card = d := G.card_neighborFinset_eq_degree u
  have hu_not_N : u ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  set R := (Finset.univ.erase u) \ N
  have hR_card : R.card = n - 1 - d := by
    have hsub : N ⊆ Finset.univ.erase u := fun v hv =>
      mem_erase.mpr ⟨(G.ne_of_adj (by simpa [N] using hv)).symm, mem_univ v⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (mem_univ u),
      Finset.card_fin, hN_card]
  have hpart : (Finset.univ : Finset (Fin n)) = insert u (N ∪ R) := by
    ext v
    simp only [mem_univ, mem_insert, mem_union, mem_sdiff, mem_erase, true_iff, R]
    by_cases hv : v = u
    · left; exact hv
    · right
      by_cases hvn : v ∈ N
      · left; exact hvn
      · right; exact ⟨⟨hv, trivial⟩, hvn⟩
  have hd_disj : Disjoint N R := disjoint_sdiff_self_right
  have hu_not_UR : u ∉ N ∪ R := by
    simp only [mem_union, not_or, hu_not_N, not_false_eq_true, true_and, R, mem_sdiff,
      mem_erase, not_and]
    intro h; exact absurd rfl h.1
  set S := ∑ v ∈ N, G.degree v
  set T := ∑ w ∈ R, G.degree w
  have h2m : 2 * G.edgeFinset.card = d + S + T := by
    rw [← G.sum_degrees_eq_twice_card_edges, hpart, Finset.sum_insert hu_not_UR,
      Finset.sum_union hd_disj]
    simp [d, S, T, add_assoc]
  set Z := R.filter (fun w => G.degree w = 0)
  set z := Z.card
  have hz_le : z ≤ R.card := Finset.card_filter_le R _
  -- Every neighbor v of u cannot be adjacent to itself or any vertex in Z.
  have hS_le : S ≤ d * (n - 1 - z) := by
    have hdeg_v : ∀ v ∈ N, G.degree v ≤ n - 1 - z := by
      intro v hv
      have hv_not_Z : v ∉ Z := by
        intro hmem
        have : G.degree v = 0 := (Finset.mem_filter.mp hmem).2
        have hpos_v : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, by
            simp only [SimpleGraph.mem_neighborFinset]
            exact (G.adj_comm u v).mp (by simpa [N] using hv)⟩
        omega
      have hsub : G.neighborFinset v ⊆ (Finset.univ.erase v) \ Z := by
        intro w hw
        have hadj : G.Adj v w := by simpa [SimpleGraph.mem_neighborFinset] using hw
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ w⟩, ?_⟩
        intro hwZ
        have hw0 : G.degree w = 0 := (Finset.mem_filter.mp hwZ).2
        have hw_pos : 0 < G.degree w := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, by
            rw [SimpleGraph.mem_neighborFinset]
            exact (G.adj_comm v w).mp hadj⟩
        omega
      have hZ_sub : Z ⊆ Finset.univ.erase v := fun w hw =>
        mem_erase.mpr ⟨fun heq => hv_not_Z (heq ▸ hw), mem_univ w⟩
      have hc := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset hZ_sub,
        Finset.card_erase_of_mem (mem_univ v), Finset.card_fin] at hc
      exact hc
    calc S = ∑ v ∈ N, G.degree v := rfl
      _ ≤ ∑ _v ∈ N, (n - 1 - z) := Finset.sum_le_sum hdeg_v
      _ = N.card * (n - 1 - z) := by rw [Finset.sum_const, smul_eq_mul]
      _ = d * (n - 1 - z) := by rw [hN_card]
  -- Every non-isolated vertex in R has degree ≥ 1, so T ≥ |R| - z = n - 1 - d - z.
  have hT_ge : n - 1 - d - z ≤ T := by
    have hcard_pos : (R \ Z).card = n - 1 - d - z := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ R), hR_card]
    have hsub_R : R \ Z ⊆ R := sdiff_subset
    calc n - 1 - d - z = ∑ _w ∈ R \ Z, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_pos]
      _ ≤ ∑ w ∈ R \ Z, G.degree w := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hne : G.degree w ≠ 0 := by
              have h1 := mem_sdiff.mp hw
              intro h0
              exact h1.2 (mem_filter.mpr ⟨h1.1, h0⟩)
            omega
      _ ≤ ∑ w ∈ R, G.degree w := Finset.sum_le_sum_of_subset hsub_R
  -- Degree bound d ≤ n - 1.
  have hd_le : d ≤ n - 1 := by
    have := G.degree_lt_card_verts u
    simp only [Fintype.card_fin] at this
    omega
  -- Case split: d = n - 1 vs d ≤ n - 2.
  rw [h2m]
  by_cases hdn : d = n - 1
  · have hR_empty : R.card = 0 := by omega
    have hz0 : z = 0 := by omega
    have hT0 : T = 0 := by
      have : R = ∅ := Finset.card_eq_zero.mp hR_empty
      simp [T, this]
    rw [hT0]
    have hS_le' : S ≤ d * (n - 1) := by simpa [hz0] using hS_le
    rw [hdn] at hS_le' ⊢
    zify [hn, show 2 ≤ n by omega] at hS_le' ⊢
    rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hS_le' ⊢
    nlinarith
  · have hd_le2 : d ≤ n - 2 := by omega
    have hz_le_r : z ≤ n - 1 - d := by omega
    have hz_le_n1 : z ≤ n - 1 := by omega
    have hS_le_z : (S : ℤ) ≤ (d : ℤ) * ((n : ℤ) - 1 - (z : ℤ)) := by
      have := Int.ofNat_le.mpr hS_le
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hz_le_n1] at this
      exact this
    have hT_ge_z : (n : ℤ) - 1 - (d : ℤ) - (z : ℤ) ≤ (T : ℤ) := by
      have := Int.ofNat_le.mpr hT_ge
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hd_le, Nat.cast_sub hz_le_r] at this
      exact this
    have hcast : ((n - 1) * (d ^ 2 + S) : ℤ) ≤
        (d : ℤ) * ((d + S + T : ℤ) + ((n : ℤ) - 1) * ((n : ℤ) - 2)) := by
      have hn1_d : (0 : ℤ) ≤ (n : ℤ) - 1 - (d : ℤ) := by omega
      have hkey : ((n : ℤ) - 1 - (d : ℤ)) * (S : ℤ) ≤
          ((n : ℤ) - 1 - (d : ℤ)) * ((d : ℤ) * ((n : ℤ) - 1 - (z : ℤ))) :=
        mul_le_mul_of_nonneg_left hS_le_z hn1_d
      have hident :
          (d : ℤ) * ((d : ℤ) + ((n : ℤ) - 1 - (d : ℤ) - (z : ℤ)) +
              ((n : ℤ) - 1) * ((n : ℤ) - 2 - (d : ℤ)))
            - (d : ℤ) * (((n : ℤ) - 1 - (d : ℤ)) * ((n : ℤ) - 1 - (z : ℤ)))
            = (d : ℤ) * ((n : ℤ) - 2 - (d : ℤ)) * (z : ℤ) := by ring
      have hnonneg : (0 : ℤ) ≤ (d : ℤ) * ((n : ℤ) - 2 - (d : ℤ)) * (z : ℤ) := by
        have h1 : (0 : ℤ) ≤ (d : ℤ) := by omega
        have h2 : (0 : ℤ) ≤ (n : ℤ) - 2 - (d : ℤ) := by omega
        have h3 : (0 : ℤ) ≤ (z : ℤ) := by omega
        exact mul_nonneg (mul_nonneg h1 h2) h3
      nlinarith
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
    exact hcast

/-- Real-valued form of `degree_sq_add_neighbor_sum_le`:
    `d(u)² + ∑_{v ~ u} d(v) ≤ d(u) * (2m / (n - 1) + n - 2)`. -/
theorem degree_sq_add_neighbor_sum_le_real (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (u : Fin n) :
    (G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) ≤
      (G.degree u : ℝ) * (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h := degree_sq_add_neighbor_sum_le G hn u
  have hR : ((n : ℝ) - 1) * ((G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) ≤
      (G.degree u : ℝ) * (2 * (G.edgeFinset.card : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have hcast : (((n - 1) * (G.degree u ^ 2 + ∑ v ∈ G.neighborFinset u, G.degree v) : ℕ) : ℝ) ≤
        ((G.degree u * (2 * G.edgeFinset.card + (n - 1) * (n - 2)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    exact hcast
  rw [← le_div_iff₀' hn1] at hR
  have hdiv : (G.degree u : ℝ) * (2 * (G.edgeFinset.card : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 2)) /
      ((n : ℝ) - 1) =
      (G.degree u : ℝ) * (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2)) := by
    field_simp [ne_of_gt hn1]
  linarith

/-- Self-contained proof of de Caen's inequality (1998):
    `M₁(G) ≤ m * (2m / (n - 1) + n - 2)` for all `n ≥ 2`.
    Obtained immediately by summing `degree_sq_add_neighbor_sum_le_real` over all vertices! -/
theorem de_caen_m1_bound (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    (zagreb1 G : ℝ) ≤
      (G.edgeFinset.card : ℝ) * (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2)) := by
  have hsum_le : ∑ u : Fin n, ((G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) ≤
      ∑ u : Fin n, (G.degree u : ℝ) *
        (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2)) :=
    Finset.sum_le_sum fun u _ => degree_sq_add_neighbor_sum_le_real G hn u
  have hdouble : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) = (zagreb1 G : ℝ) := by
    have h1 : ∀ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) =
        ∑ v : Fin n, if G.Adj u v then (G.degree v : ℝ) else 0 := by
      intro u
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ v : Fin n, ∑ u : Fin n, (if G.Adj u v then (G.degree v : ℝ) else 0) =
        (G.degree v : ℝ) ^ 2 := by
      intro v
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun u => G.Adj u v)).card = G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hc, sq]
    simp_rw [h2, zagreb1]
    push_cast; rfl
  rw [Finset.sum_add_distrib, hdouble, ← Finset.sum_mul] at hsum_le
  have hdeg_sum : ∑ u : Fin n, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hM1 : ∑ u : Fin n, (G.degree u : ℝ) ^ 2 = (zagreb1 G : ℝ) := by
    simp [zagreb1]
  rw [hM1, hdeg_sum] at hsum_le
  linarith

/-- Elementary proof of the Feng–Yu / Das spectral radius bound (via `D⁻¹ Q D` row sums):
    every eigenvalue `λ` of `Q(G)` satisfies `λ ≤ 2m / (n - 1) + n - 2` for `n ≥ 2`. -/
theorem qMatrix_eigenvalue_le_feng_yu (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : x ≠ 0) (lam : ℝ) (he : qMatrix G *ᵥ x = lam • x) :
    lam ≤ 2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrow : ∀ u : Fin n, (G.degree u : ℝ) * x u +
      ∑ v ∈ G.neighborFinset u, x v = lam * x u := by
    intro u
    have hu := congrFun he u
    simp only [mulVec, dotProduct, qMatrix_apply, Pi.smul_apply, smul_eq_mul] at hu
    have hsplit : ∑ v : Fin n, ((if u = v then (G.degree u : ℝ) else 0) +
          (if G.Adj u v then (1 : ℝ) else 0)) * x v =
        (G.degree u : ℝ) * x u + ∑ v ∈ G.neighborFinset u, x v := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp [ite_mul]
      · rw [show (∑ v : Fin n, (if G.Adj u v then (1 : ℝ) else 0) * x v) =
            ∑ v : Fin n, if G.Adj u v then x v else 0 by
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [SimpleGraph.mem_neighborFinset]
    linarith
  by_cases hlam0 : lam ≤ 0
  · have : 0 ≤ 2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2) := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      positivity
    linarith
  push Not at hlam0
  -- Any vertex u with d(u) = 0 has x u = 0 since lam > 0.
  have hzero_deg : ∀ u : Fin n, G.degree u = 0 → x u = 0 := by
    intro u hdu
    have hNempty : G.neighborFinset u = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hdu]
    have hr := hrow u
    rw [hdu, hNempty] at hr
    simp only [Nat.cast_zero, zero_mul, Finset.sum_empty, add_zero] at hr
    have : lam * x u = 0 := hr.symm
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hlam0)
  -- Pick u maximizing |x u| / d(u) among vertices with d(u) > 0.
  let posV : Finset (Fin n) := Finset.univ.filter (fun u => 0 < G.degree u)
  have hposV_ne : posV.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx; ext u
    have hdu : G.degree u = 0 := by
      by_contra hne
      have : u ∈ posV := mem_filter.mpr ⟨mem_univ u, Nat.pos_of_ne_zero hne⟩
      rw [hemp] at this; exact absurd this (notMem_empty u)
    exact hzero_deg u hdu
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image posV
    (fun v => |x v| / (G.degree v : ℝ)) hposV_ne
  have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := by
    exact_mod_cast (mem_filter.mp hu_mem).2
  set M := |x u| / (G.degree u : ℝ)
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (div_nonneg (abs_nonneg _) (le_of_lt hdu_pos))
    apply hx; ext v
    by_cases hdv : G.degree v = 0
    · exact hzero_deg v hdv
    · have hv_mem : v ∈ posV := mem_filter.mpr ⟨mem_univ v, Nat.pos_of_ne_zero hdv⟩
      have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast (mem_filter.mp hv_mem).2
      have hle_v : |x v| / (G.degree v : ℝ) ≤ M := hu_max v hv_mem
      rw [hM0, div_le_iff₀ hdv_pos, zero_mul] at hle_v
      exact abs_nonpos_iff.mp hle_v
  have hbound_v : ∀ v ∈ G.neighborFinset u, |x v| ≤ M * (G.degree v : ℝ) := by
    intro v hv
    have hadj : G.Adj u v := by simpa [SimpleGraph.mem_neighborFinset] using hv
    have hdv_pos_nat : 0 < G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, by
        rw [SimpleGraph.mem_neighborFinset]
        exact (G.adj_comm u v).mp hadj⟩
    have hv_mem : v ∈ posV := mem_filter.mpr ⟨mem_univ v, hdv_pos_nat⟩
    have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hdv_pos_nat
    have hle_v := hu_max v hv_mem
    exact (div_le_iff₀ hdv_pos).mp hle_v
  have hrow_abs : lam * |x u| ≤ (G.degree u : ℝ) * |x u| +
      ∑ v ∈ G.neighborFinset u, |x v| := by
    have hr := hrow u
    have h1 : |lam * x u| = lam * |x u| := by rw [abs_mul, abs_of_pos hlam0]
    rw [← h1, ← hr]
    calc |(G.degree u : ℝ) * x u + ∑ v ∈ G.neighborFinset u, x v|
        ≤ |(G.degree u : ℝ) * x u| + |∑ v ∈ G.neighborFinset u, x v| := abs_add_le _ _
      _ ≤ (G.degree u : ℝ) * |x u| + ∑ v ∈ G.neighborFinset u, |x v| := by
            gcongr
            · rw [abs_mul, abs_of_pos hdu_pos]
            · exact Finset.abs_sum_le_sum_abs _ _
  have hsum_abs : ∑ v ∈ G.neighborFinset u, |x v| ≤
      M * ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hbound_v
  have hxu_eq : |x u| = M * (G.degree u : ℝ) := by
    change |x u| = |x u| / (G.degree u : ℝ) * (G.degree u : ℝ)
    field_simp [ne_of_gt hdu_pos]
  have hlam_M : lam * (M * (G.degree u : ℝ)) ≤
      M * ((G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) := by
    rw [← hxu_eq]
    calc lam * |x u|
        ≤ (G.degree u : ℝ) * |x u| + ∑ v ∈ G.neighborFinset u, |x v| := hrow_abs
      _ ≤ (G.degree u : ℝ) * (M * (G.degree u : ℝ)) +
            M * ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by rw [← hxu_eq]; linarith
      _ = M * ((G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) := by ring
  have hdu_bound := degree_sq_add_neighbor_sum_le_real G hn u
  have hmul_M : M * ((G.degree u : ℝ) ^ 2 + ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) ≤
      M * ((G.degree u : ℝ) * (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2))) :=
    mul_le_mul_of_nonneg_left hdu_bound (le_of_lt hM_pos)
  have hcomb : lam * (M * (G.degree u : ℝ)) ≤
      (2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2)) * (M * (G.degree u : ℝ)) := by
    linarith
  have hpos_Md : 0 < M * (G.degree u : ℝ) := mul_pos hM_pos hdu_pos
  exact le_of_mul_le_mul_right hcomb hpos_Md

/-- The largest sorted eigenvalue satisfies `q₁(G) ≤ 2m / (n - 1) + n - 2` for `n ≥ 2`. -/
theorem qMatrix_eigenvalues₀_zero_le_feng_yu (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) :
    (qMatrix_isHermitian G).eigenvalues₀ ⟨0, by simp; omega⟩ ≤
      2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + ((n : ℝ) - 2) := by
  let hQ := qMatrix_isHermitian G
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let j₀ : Fin n := finCardEquiv n i₀
  have hne : ⇑(hQ.eigenvectorBasis j₀) ≠ (0 : Fin n → ℝ) :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hQ.eigenvectorBasis.orthonormal.ne_zero j₀)
  have he : qMatrix G *ᵥ ⇑(hQ.eigenvectorBasis j₀) =
      hQ.eigenvalues₀ i₀ • ⇑(hQ.eigenvectorBasis j₀) := by
    have := hQ.mulVec_eigenvectorBasis j₀
    simpa [Matrix.IsHermitian.eigenvalues, j₀, finCardEquiv] using this
  exact qMatrix_eigenvalue_le_feng_yu G hn _ hne _ he

/-- Prefix sum bound: for `n ≥ 2` and `1 ≤ k ≤ n`,
    `S_k⁺(G) = ∑_{i < k} q_i(G) ≤ 2m / (n - 1) + k (n - 2)`. -/
theorem sk_plus_le_feng_yu (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
        (qMatrix_isHermitian G).eigenvalues₀ i ≤
      2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + (k : ℝ) * ((n : ℝ) - 2) := by
  let hQ := qMatrix_isHermitian G
  let S : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.filter (fun i => i.val < k)
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  have hi₀_mem : i₀ ∈ S := mem_filter.mpr ⟨mem_univ i₀, by change 0 < k; omega⟩
  have hcard_S : S.card = k := by
    have : S = (Finset.univ : Finset (Fin k)).map
        (Fin.castLEEmb (by simp; omega : k ≤ Fintype.card (Fin n))) := by
      ext i
      simp only [S, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
    rw [this, Finset.card_map, Finset.card_fin]
  have hsplit : ∑ i ∈ S, hQ.eigenvalues₀ i =
      hQ.eigenvalues₀ i₀ + ∑ i ∈ S.erase i₀, hQ.eigenvalues₀ i := by
    rw [Finset.add_sum_erase S _ hi₀_mem]
  have hrest : ∑ i ∈ S.erase i₀, hQ.eigenvalues₀ i ≤ ((k : ℝ) - 1) * ((n : ℝ) - 2) := by
    calc ∑ i ∈ S.erase i₀, hQ.eigenvalues₀ i
        ≤ ∑ _i ∈ S.erase i₀, ((n : ℝ) - 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne : i ≠ i₀ := (mem_erase.mp hi).1
            have hi1 : 1 ≤ i.val := by
              by_contra hlt
              apply hne; apply Fin.ext; simp [i₀]; omega
            exact qMatrix_eigenvalues₀_le_n_sub_two G i hi1
      _ = ((S.erase i₀).card : ℝ) * ((n : ℝ) - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((k : ℝ) - 1) * ((n : ℝ) - 2) := by
            rw [Finset.card_erase_of_mem hi₀_mem, hcard_S]
            push_cast [Nat.cast_sub hk1]; rfl
  have h0 := qMatrix_eigenvalues₀_zero_le_feng_yu G hn
  linarith

end SignlessLaplacian
