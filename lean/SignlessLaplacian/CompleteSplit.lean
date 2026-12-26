/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
import SignlessLaplacian.Basic

/-!
# Exact Signless Laplacian Spectrum and Asymptotics of Complete Split Graphs

This module defines `CS(n, α) = K_{n-α} ∨ K̄_α`, proves its degree and edge counts, verifies
all eigenvectors (clique differences, independent-set differences, and lifted quotient
eigenvectors), and establishes the exact closed form and asymptotic lower bound for `CS(3t, 2t)`.
-/

open Matrix BigOperators Finset SimpleGraph

namespace SignlessLaplacian

/-- The complete split graph `CS(n, α) = K_{n - α} ∨ K̄_α` on `Fin n`:
    clique vertices are `0, ..., c - 1` (`c = n - α`) and independent-set vertices
    are `c, ..., n - 1`. -/
def completeSplit (n α : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < n - α ∨ v.val < n - α)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n α : ℕ) : DecidableRel (completeSplit n α).Adj := fun u v => by
  unfold completeSplit
  infer_instance

/-- Cardinality of `{v : Fin n | v.val < c}` is `c` when `c ≤ n`. -/
private lemma card_lt_fin (n c : ℕ) (hc : c ≤ n) :
    (Finset.univ.filter (fun v : Fin n => v.val < c)).card = c := by
  have : Finset.univ.filter (fun v : Fin n => v.val < c) =
      (Finset.univ : Finset (Fin c)).map (Fin.castLEEmb hc) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨v.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
  rw [this, Finset.card_map, Finset.card_fin]

/-- Degrees in `CS(n, α)`: clique vertices have degree `n - 1`; independent-set vertices
    have degree `n - α`. -/
theorem completeSplit_degree (n α : ℕ) (u : Fin n) :
    (completeSplit n α).degree u = if u.val < n - α then n - 1 else n - α := by
  rw [← (completeSplit n α).card_neighborFinset_eq_degree]
  by_cases hu : u.val < n - α
  · simp only [hu, ite_true]
    have heq : (completeSplit n α).neighborFinset u = Finset.univ.erase u := by
      ext v
      have hmem : v ∈ (completeSplit n α).neighborFinset u ↔ (completeSplit n α).Adj u v :=
        SimpleGraph.mem_neighborFinset _ _ _
      rw [hmem]
      simp only [completeSplit, mem_erase, mem_univ, and_true, hu, true_or]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [heq, Finset.card_erase_of_mem (mem_univ u), Finset.card_fin]
  · simp only [hu, ite_false]
    have heq : (completeSplit n α).neighborFinset u =
        Finset.univ.filter (fun v : Fin n => v.val < n - α) := by
      ext v
      have hmem : v ∈ (completeSplit n α).neighborFinset u ↔ (completeSplit n α).Adj u v :=
        SimpleGraph.mem_neighborFinset _ _ _
      rw [hmem]
      simp only [completeSplit, mem_filter, mem_univ, true_and, hu, false_or]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => hu (heq ▸ h), h⟩⟩
    rw [heq, card_lt_fin n (n - α) (Nat.sub_le n α)]

/-- Number of edges in `CS(n, α)`: `2m = c (2n - c - 1)` where `c = n - α`. -/
theorem completeSplit_two_mul_edges (n α : ℕ) (hα : α ≤ n) :
    2 * (completeSplit n α).edgeFinset.card = (n - α) * (2 * n - (n - α) - 1) := by
  set c := n - α
  have hc : c ≤ n := Nat.sub_le n α
  rw [← (completeSplit n α).sum_degrees_eq_twice_card_edges]
  simp_rw [completeSplit_degree]
  have hC_card : (Finset.univ.filter (fun v : Fin n => v.val < c)).card = c :=
    card_lt_fin n c hc
  have hI_card : (Finset.univ.filter (fun v : Fin n => ¬ v.val < c)).card = α := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n => v.val < c)
    rw [Finset.card_fin, hC_card] at hsum
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    hC_card, hI_card]
  by_cases hc0 : c = 0
  · change c * (n - 1) + α * c = c * (2 * n - c - 1)
    simp [hc0]
  · have hn1 : 1 ≤ n := by omega
    have hα_eq : α = n - c := by omega
    change c * (n - 1) + α * c = c * (2 * n - c - 1)
    rw [hα_eq]
    zify [hn1, hc, show c ≤ 2 * n by omega, show 1 ≤ 2 * n - c by omega]
    ring

/-- Quotient matrix `B = [[n + c - 2, n - c], [c, c]]` of `CS(n, n - c)`. -/
def csQuotient (n c : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(n : ℝ) + c - 2, (n : ℝ) - c; (c : ℝ), (c : ℝ)]

/-- Characteristic polynomial discriminant of the quotient matrix of `CS(n, n - c)`. -/
theorem csQuotient_disc (n c : ℕ) :
    ((csQuotient n c).trace) ^ 2 - 4 * (csQuotient n c).det =
      (n : ℝ) ^ 2 + 4 * n * c - 4 * (c : ℝ) ^ 2 - 4 * n + 4 := by
  simp only [csQuotient, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Clique-difference eigenvector: for two distinct clique vertices `i, j < c`,
    `e_i - e_j` is an eigenvector of `Q(CS(n, α))` with eigenvalue `n - 2`. -/
theorem completeSplit_clique_eigvec (n α : ℕ) (i j : Fin n)
    (hi : i.val < n - α) (hj : j.val < n - α) (hne : i ≠ j) :
    qMatrix (completeSplit n α) *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) =
      ((n : ℝ) - 2) • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) := by
  ext u
  have hn : 1 ≤ n := Fin.pos i
  simp only [mulVec, dotProduct, qMatrix_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [completeSplit_degree]
  by_cases hui : u = i
  · subst hui
    have hadj : (completeSplit n α).Adj u j := ⟨hne, Or.inl hi⟩
    simp only [hi, hne, hadj, ite_true, ite_false, SimpleGraph.irrefl, add_zero, zero_add]
    push_cast [Nat.cast_sub hn]; ring
  · by_cases huj : u = j
    · subst huj
      have hadj : (completeSplit n α).Adj u i := ⟨hne.symm, Or.inl hj⟩
      simp only [hj, hui, hadj, ite_true, ite_false, SimpleGraph.irrefl, add_zero, zero_add]
      push_cast [Nat.cast_sub hn]; ring
    · have hai : (completeSplit n α).Adj u i := ⟨hui, Or.inr hi⟩
      have haj : (completeSplit n α).Adj u j := ⟨huj, Or.inr hj⟩
      simp [hui, huj, hai, haj]

/-- Independent-set difference eigenvector: for two distinct independent-set vertices `i, j ≥ c`,
    `e_i - e_j` is an eigenvector of `Q(CS(n, α))` with eigenvalue `c = n - α`. -/
theorem completeSplit_indep_eigvec (n α : ℕ) (i j : Fin n)
    (hi : ¬ i.val < n - α) (hj : ¬ j.val < n - α) (hne : i ≠ j) :
    qMatrix (completeSplit n α) *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) =
      ((n - α : ℕ) : ℝ) • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) := by
  ext u
  simp only [mulVec, dotProduct, qMatrix_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true]
  by_cases hui : u = i
  · subst hui
    have hna : ¬ (completeSplit n α).Adj u j := fun h => by
      rcases h.2 with h1 | h2 <;> contradiction
    simp [completeSplit_degree, hi, hne, hna]
  · by_cases huj : u = j
    · subst huj
      have hna : ¬ (completeSplit n α).Adj u i := fun h => by
        rcases h.2 with h1 | h2 <;> contradiction
      simp [completeSplit_degree, hj, hui, hna]
    · by_cases hu : u.val < n - α
      · have hai : (completeSplit n α).Adj u i := ⟨hui, Or.inl hu⟩
        have haj : (completeSplit n α).Adj u j := ⟨huj, Or.inl hu⟩
        simp [hui, huj, hai, haj]
      · have hnai : ¬ (completeSplit n α).Adj u i := fun h => by
          rcases h.2 with h1 | h2 <;> contradiction
        have hnaj : ¬ (completeSplit n α).Adj u j := fun h => by
          rcases h.2 with h1 | h2 <;> contradiction
        simp [hui, huj, hnai, hnaj]

/-- Lifting any eigenvector `(a, b)` of the quotient matrix `B` to a vector constant `a` on
    the clique and `b` on the independent set yields an eigenvector of `Q(CS(n, α))`. -/
theorem completeSplit_quotient_eigvec (n α : ℕ) (hα : α ≤ n) (a b lam : ℝ)
    (heq : csQuotient n (n - α) *ᵥ ![a, b] = lam • ![a, b]) :
    qMatrix (completeSplit n α) *ᵥ (fun u : Fin n => if u.val < n - α then a else b) =
      lam • (fun u : Fin n => if u.val < n - α then a else b) := by
  set c := n - α
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [csQuotient, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  let C : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val < c)
  have hC_card : C.card = c := card_lt_fin n c (Nat.sub_le n α)
  have hI_card : (Finset.univ.filter (fun v : Fin n => ¬ v.val < c)).card = α := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n => v.val < c)
    rw [Finset.card_fin] at hs
    change C.card + _ = n at hs
    omega
  ext u
  have hn : 1 ≤ n := Fin.pos u
  simp only [mulVec, dotProduct, qMatrix_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ,
    ite_true, one_mul]
  rw [completeSplit_degree]
  by_cases hu : u.val < c
  · have hsum_adj : ∑ v : Fin n, (if (completeSplit n α).Adj u v then
        (if v.val < c then a else b) else 0) = ((c : ℝ) - 1) * a + (α : ℝ) * b := by
      have hsub_eq : ∑ v : Fin n, (if (completeSplit n α).Adj u v then
            (if v.val < c then a else b) else 0) =
          (∑ v ∈ C.erase u, a) + ∑ v ∈ Finset.univ.filter (fun v : Fin n => ¬ v.val < c), b := by
        have h1' : ∑ v : Fin n, (if (completeSplit n α).Adj u v then
              (if v.val < c then a else b) else 0) =
            ∑ v ∈ Finset.univ.erase u, (if v.val < c then a else b) := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ u)]
          simp only [SimpleGraph.irrefl, ite_false, zero_add]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hne : u ≠ v := (mem_erase.mp hv).1.symm
          have hadj : (completeSplit n α).Adj u v := ⟨hne, Or.inl hu⟩
          simp [hadj]
        rw [h1']
        have hdisj : Disjoint (C.erase u) (Finset.univ.filter (fun v : Fin n => ¬ v.val < c)) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact (mem_filter.mp hv2).2 (mem_filter.mp (mem_erase.mp hv1).2).2
        have hunion : Finset.univ.erase u =
            C.erase u ∪ Finset.univ.filter (fun v : Fin n => ¬ v.val < c) := by
          ext v
          simp only [mem_erase, mem_univ, and_true, mem_union, C, mem_filter, true_and]
          constructor
          · intro hne
            by_cases hvc : v.val < c
            · exact Or.inl ⟨hne, hvc⟩
            · exact Or.inr hvc
          · rintro (⟨hne, _⟩ | hvc)
            · exact hne
            · intro heq; subst heq; exact hvc hu
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun v hv => ?_
          simp [(mem_filter.mp (mem_erase.mp hv).2).2]
        · refine Finset.sum_congr rfl fun v hv => ?_
          simp [(mem_filter.mp hv).2]
      rw [hsub_eq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hce : (C.erase u).card = c - 1 := by
        rw [Finset.card_erase_of_mem (mem_filter.mpr ⟨mem_univ u, hu⟩), hC_card]
      rw [hce, hI_card]
      have hc1 : 1 ≤ c := by omega
      push_cast [Nat.cast_sub hc1]; rfl
    rw [hsum_adj]
    have hu' : u.val < n - α := hu
    simp only [hu, hu', ite_true]
    have hα_eq : (α : ℝ) = (n : ℝ) - (c : ℝ) := by
      have : α + c = n := by omega
      have := congrArg (fun x : ℕ => (x : ℝ)) this
      push_cast at this; linarith
    have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn]; rfl
    rw [hn1_eq, hα_eq]
    linarith
  · have hsum_adj : ∑ v : Fin n, (if (completeSplit n α).Adj u v then
        (if v.val < c then a else b) else 0) = (c : ℝ) * a := by
      have h1' : ∑ v : Fin n, (if (completeSplit n α).Adj u v then
            (if v.val < c then a else b) else 0) = ∑ v ∈ C, a := by
        rw [show (∑ v ∈ C, a) = ∑ v : Fin n, if v.val < c then a else 0 by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvc : v.val < c
        · have hadj : (completeSplit n α).Adj u v := ⟨fun heq => hu (heq ▸ hvc), Or.inr hvc⟩
          simp [hadj, hvc]
        · have hna : ¬ (completeSplit n α).Adj u v := fun h => by
            rcases h.2 with h1 | h2 <;> contradiction
          simp [hna, hvc]
      rw [h1', Finset.sum_const, nsmul_eq_mul, hC_card]
    rw [hsum_adj]
    have hu' : ¬ u.val < n - α := hu
    simp only [hu, hu', ite_false]
    linarith

/-- Closed-form signless Laplacian energy of `CS(n, n - c)` when `1 ≤ c ≤ n - 1` and
    `q_- ≤ c ≤ d̄ ≤ n - 2 ≤ q_+`. -/
noncomputable def qeCSFormula (n c : ℝ) : ℝ :=
  let dbar := c * (2 * n - c - 1) / n
  let disc := n ^ 2 + 4 * n * c - 4 * c ^ 2 - 4 * n + 4
  let qp := (n + 2 * c - 2 + Real.sqrt disc) / 2
  let qm := (n + 2 * c - 2 - Real.sqrt disc) / 2
  (qp - dbar) + (c - 1) * (n - 2 - dbar) + (n - c - 1) * (dbar - c) + (dbar - qm)

/-- Algebraic simplification of `qeCSFormula`: exact polynomial plus `√Δ`. -/
theorem qeCSFormula_eq (n c : ℝ) (hn : n ≠ 0) :
    qeCSFormula n c =
      Real.sqrt (n ^ 2 + 4 * n * c - 4 * c ^ 2 - 4 * n + 4) +
        (n - 2 * c) * c * (2 * n - c - 1) / n + (c - 1) * (n - 2) - (n - c - 1) * c := by
  unfold qeCSFormula
  field_simp [hn]
  ring

/-- Exact closed form for `CS(3t, 2t)` (`n = 3t, c = t`):
    `QE_CS(3t, t) = (8/27) n² - (13/9) n + 2 + √(17 t² - 12 t + 4)`. -/
theorem qeCSFormula_3t (t : ℝ) (ht : 0 < t) :
    qeCSFormula (3 * t) t =
      (8 / 27 : ℝ) * (3 * t) ^ 2 - (13 / 9 : ℝ) * (3 * t) + 2 +
        Real.sqrt (17 * t ^ 2 - 12 * t + 4) := by
  have hn : 3 * t ≠ 0 := by linarith
  rw [qeCSFormula_eq (3 * t) t hn]
  have hdisc : (3 * t) ^ 2 + 4 * (3 * t) * t - 4 * t ^ 2 - 4 * (3 * t) + 4 =
      17 * t ^ 2 - 12 * t + 4 := by ring
  rw [hdisc]
  field_simp [ht.ne']
  ring

/-- Tight explicit lower bound on `QE_CS(3t, t)` matching the exact leading two terms:
    for all `t ≥ 1`, `QE_CS(3t, t) ≥ (8/27) n² + ((3√17 - 13)/9) n` where `n = 3t`. -/
theorem qeCSFormula_3t_ge_asymp (t : ℝ) (ht : 1 ≤ t) :
    (8 / 27 : ℝ) * (3 * t) ^ 2 + ((3 * Real.sqrt 17 - 13) / 9) * (3 * t) ≤
      qeCSFormula (3 * t) t := by
  rw [qeCSFormula_3t t (by linarith)]
  have hsq_le : Real.sqrt 17 * t - 2 ≤ Real.sqrt (17 * t ^ 2 - 12 * t + 4) := by
    by_cases hneg : Real.sqrt 17 * t - 2 ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [Real.le_sqrt (le_of_lt hneg) (by nlinarith)]
      have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      have hsq17_gt : 3 < Real.sqrt 17 := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
  linarith

end SignlessLaplacian
