/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
import Mathlib

/-!
# Basic Signless Laplacian Definitions and Spectral Properties

This module defines the signless Laplacian matrix `Q(G) = D(G) + A(G)` of a finite simple graph
`G` on `Fin n`, proves its symmetry, the complement identity `Q(G) + Q(Gᶜ) = (n - 2) I + J`,
positive semidefiniteness, the second-eigenvalue bound `qᵢ(G) ≤ n - 2` for `i ≥ 1`, and the
trace identities `tr(Q(G)) = 2m` and `tr(Q(G)²) = M₁(G) + 2m`.
-/

open Matrix BigOperators Finset SimpleGraph

namespace SignlessLaplacian

variable {n : ℕ}

/-- The signless Laplacian matrix `Q(G) = D(G) + A(G)` of a simple graph on `Fin n`. -/
def qMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ

/-- Entrywise expansion of the signless Laplacian matrix. -/
@[simp]
theorem qMatrix_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    qMatrix G i j =
      (if i = j then (G.degree i : ℝ) else 0) + (if G.Adj i j then (1 : ℝ) else 0) := by
  change (Matrix.diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ) i j = _
  rw [Matrix.add_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]

/-- The `n × n` all-ones matrix `J`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => (1 : ℝ)

/-- Entrywise expansion of the all-ones matrix. -/
@[simp]
theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := rfl

/-- Index equivalence between `Fin (Fintype.card (Fin n))` and `Fin n`. -/
noncomputable def finCardEquiv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simp)

/-- The signless Laplacian matrix is real symmetric (Hermitian). -/
theorem qMatrix_isHermitian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (qMatrix G).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, qMatrix_apply, qMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', G.adj_comm]

/-- Edge count helper: `∑ v, G.degree v = 2 * G.edgeFinset.card`. -/
theorem sum_degree_eq_two_mul_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- Complement identity: `Q(G) + Q(Gᶜ) = (n - 2) I + J`. -/
theorem qMatrix_add_compl (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    qMatrix G + qMatrix Gᶜ =
      ((n : ℝ) - 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + allOnesMatrix n := by
  ext i j
  rw [Matrix.add_apply, qMatrix_apply, qMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    have hdeg : G.degree i + Gᶜ.degree i = n - 1 := by
      have h1 : G.degree i = (Finset.univ.filter (fun v => G.Adj i v)).card := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      have h2 : Gᶜ.degree i = (Finset.univ.filter (fun v => Gᶜ.Adj i v)).card := by
        rw [← Gᶜ.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [h1, h2]
      have hdisj : Disjoint (Finset.univ.filter (fun v => G.Adj i v))
          (Finset.univ.filter (fun v => Gᶜ.Adj i v)) := by
        rw [Finset.disjoint_filter]
        intro v _ ha hb
        exact hb.2 ha
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : Finset.univ.filter (fun v => G.Adj i v) ∪
          Finset.univ.filter (fun v => Gᶜ.Adj i v) = Finset.univ.erase i := by
        ext v
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, compl_adj]
        constructor
        · rintro (ha | ⟨hne, _⟩)
          · exact ⟨(G.ne_of_adj ha).symm, trivial⟩
          · exact ⟨hne.symm, trivial⟩
        · rintro ⟨hne, _⟩
          by_cases ha : G.Adj i v
          · exact Or.inl ha
          · exact Or.inr ⟨hne.symm, ha⟩
      rw [hunion, Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
    have hn : 1 ≤ n := Fin.pos i
    have hdegR : (G.degree i : ℝ) + (Gᶜ.degree i : ℝ) = (n : ℝ) - 1 := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hdeg
      push_cast [Nat.cast_sub hn] at this
      exact this
    simp only [↓reduceIte, SimpleGraph.irrefl, add_zero, mul_one]
    linarith
  · simp only [h, ↓reduceIte, zero_add, mul_zero, compl_adj]
    by_cases ha : G.Adj i j
    · simp [ha]
    · simp [ha, h]

/-- Quadratic form identity: `xᵀ Q(G) x = (1/2) ∑ u, ∑ v, if G.Adj u v then (x u + x v)² else 0`. -/
theorem qMatrix_quadForm_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) :
    dotProduct x (qMatrix G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u + x v) ^ 2 else 0 := by
  have hL : dotProduct x (qMatrix G *ᵥ x) =
      (∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2) +
        ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0 := by
    simp only [dotProduct, mulVec, qMatrix_apply]
    have h1 : ∀ u : Fin n,
        x u * (∑ v : Fin n, ((if u = v then (G.degree u : ℝ) else 0) +
            (if G.Adj u v then (1 : ℝ) else 0)) * x v) =
          (G.degree u : ℝ) * (x u) ^ 2 +
            ∑ v : Fin n, if G.Adj u v then x u * x v else 0 := by
      intro u
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
      congr 1
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
  have hdeg_sum : ∑ u : Fin n, (G.degree u : ℝ) * (x u) ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset] :
      G.degree u = (Finset.univ.filter (fun v => G.Adj u v)).card)
  have hswap : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x v) ^ 2 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  have hexp : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u + x v) ^ 2 else 0) =
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u) ^ 2 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x v) ^ 2 else 0) +
      2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hL, hdeg_sum, hexp, hswap]
  ring

/-- `Q(G)` is positive semidefinite: `0 ≤ xᵀ Q(G) x` for all `x`. -/
theorem qMatrix_quadForm_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) :
    0 ≤ dotProduct x (qMatrix G *ᵥ x) := by
  rw [qMatrix_quadForm_eq]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  split_ifs <;> positivity

/-- On `1⊥`, `xᵀ Q(G) x ≤ (n - 2) ‖x‖²`. -/
theorem qMatrix_quadForm_le_on_orth (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (horth : ∑ i : Fin n, x i = 0) :
    dotProduct x (qMatrix G *ᵥ x) ≤ ((n : ℝ) - 2) * dotProduct x x := by
  have hsum : dotProduct x (qMatrix G *ᵥ x) + dotProduct x (qMatrix Gᶜ *ᵥ x) =
      ((n : ℝ) - 2) * dotProduct x x := by
    have h1 : dotProduct x ((qMatrix G + qMatrix Gᶜ) *ᵥ x) =
        dotProduct x (qMatrix G *ᵥ x) + dotProduct x (qMatrix Gᶜ *ᵥ x) := by
      rw [add_mulVec, dotProduct_add]
    rw [← h1, qMatrix_add_compl, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hJ : dotProduct x (allOnesMatrix n *ᵥ x) = 0 := by
      have : allOnesMatrix n *ᵥ x = fun _ => ∑ j : Fin n, x j := by
        ext i; simp [mulVec, dotProduct]
      rw [this, horth]
      simp [dotProduct]
    rw [hJ, add_zero]
  have hnn : 0 ≤ dotProduct x (qMatrix Gᶜ *ᵥ x) := qMatrix_quadForm_nonneg Gᶜ x
  linarith

/-- For any two orthonormal eigenvectors `v₁, v₂` of `Q(G)` with eigenvalues `λ₁ ≥ λ₂`,
    we have `λ₂ ≤ n - 2`. -/
theorem qMatrix_second_eig_le_of_orthonormal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₁ v₂ : Fin n → ℝ) (lam₁ lam₂ : ℝ)
    (he₁ : qMatrix G *ᵥ v₁ = lam₁ • v₁)
    (he₂ : qMatrix G *ᵥ v₂ = lam₂ • v₂)
    (hn₁ : dotProduct v₁ v₁ = 1)
    (hn₂ : dotProduct v₂ v₂ = 1)
    (ho : dotProduct v₁ v₂ = 0)
    (hle : lam₂ ≤ lam₁) :
    lam₂ ≤ (n : ℝ) - 2 := by
  set s₁ : ℝ := ∑ i : Fin n, v₁ i
  set s₂ : ℝ := ∑ i : Fin n, v₂ i
  by_cases hs : s₁ = 0 ∧ s₂ = 0
  · have hq := qMatrix_quadForm_le_on_orth G v₂ hs.2
    rw [he₂, dotProduct_smul, smul_eq_mul, hn₂, mul_one, mul_one] at hq
    exact hq
  · let x : Fin n → ℝ := fun i => s₂ * v₁ i - s₁ * v₂ i
    have horth : ∑ i : Fin n, x i = 0 := by
      change ∑ i : Fin n, (s₂ * v₁ i - s₁ * v₂ i) = 0
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change s₂ * s₁ - s₁ * s₂ = 0; ring
    have hq := qMatrix_quadForm_le_on_orth G x horth
    have hxx : dotProduct x x = s₂ ^ 2 + s₁ ^ 2 := by
      have hx_eq : x = s₂ • v₁ - s₁ • v₂ := by ext i; simp [x]
      rw [hx_eq, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        hn₁, hn₂, ho, dotProduct_comm v₂ v₁, ho]
      simp only [smul_eq_mul]; ring
    have hxq : dotProduct x (qMatrix G *ᵥ x) = lam₁ * s₂ ^ 2 + lam₂ * s₁ ^ 2 := by
      have hx_eq : x = s₂ • v₁ - s₁ • v₂ := by ext i; simp [x]
      rw [hx_eq, mulVec_sub, mulVec_smul, mulVec_smul, he₁, he₂,
        sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hn₁, hn₂, ho, dotProduct_comm v₂ v₁, ho]
      simp only [smul_eq_mul]; ring
    rw [hxx, hxq] at hq
    have hpos : 0 < s₂ ^ 2 + s₁ ^ 2 := by
      by_cases h1 : s₁ = 0
      · have h2 : s₂ ≠ 0 := fun h2 => hs ⟨h1, h2⟩
        positivity
      · positivity
    have hlow : lam₂ * (s₂ ^ 2 + s₁ ^ 2) ≤ lam₁ * s₂ ^ 2 + lam₂ * s₁ ^ 2 := by
      nlinarith [sq_nonneg s₂]
    nlinarith

/-- For the sorted descending eigenvalues `eigenvalues₀` of `Q(G)`, every eigenvalue
    at index `i ≥ 1` satisfies `q_i(G) ≤ n - 2`. -/
theorem qMatrix_eigenvalues₀_le_n_sub_two (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin n))) (hi : 1 ≤ i.val) :
    (qMatrix_isHermitian G).eigenvalues₀ i ≤ (n : ℝ) - 2 := by
  let hQ := qMatrix_isHermitian G
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by omega⟩
  let eFin : Fin (Fintype.card (Fin n)) ≃ Fin n := finCardEquiv n
  let j₀ : Fin n := eFin i₀
  let ji : Fin n := eFin i
  have hne : j₀ ≠ ji := by
    intro h
    have : i₀ = i := eFin.injective h
    have hval : i₀.val = i.val := congrArg Fin.val this
    dsimp [i₀] at hval
    omega
  let v₁ : Fin n → ℝ := ⇑(hQ.eigenvectorBasis j₀)
  let v₂ : Fin n → ℝ := ⇑(hQ.eigenvectorBasis ji)
  have he₁ : qMatrix G *ᵥ v₁ = hQ.eigenvalues₀ i₀ • v₁ := by
    have := hQ.mulVec_eigenvectorBasis j₀
    simpa [hQ, Matrix.IsHermitian.eigenvalues, j₀, v₁, eFin, finCardEquiv] using this
  have he₂ : qMatrix G *ᵥ v₂ = hQ.eigenvalues₀ i • v₂ := by
    have := hQ.mulVec_eigenvectorBasis ji
    simpa [hQ, Matrix.IsHermitian.eigenvalues, ji, v₂, eFin, finCardEquiv] using this
  have hn₁ : dotProduct v₁ v₁ = 1 := by
    have h := hQ.eigenvectorBasis.orthonormal.1 j₀
    have hsq : ‖hQ.eigenvectorBasis j₀‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simpa [dotProduct_comm, v₁] using hsq
  have hn₂ : dotProduct v₂ v₂ = 1 := by
    have h := hQ.eigenvectorBasis.orthonormal.1 ji
    have hsq : ‖hQ.eigenvectorBasis ji‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simpa [dotProduct_comm, v₂] using hsq
  have ho : dotProduct v₁ v₂ = 0 := by
    have h : inner ℝ (hQ.eigenvectorBasis j₀) (hQ.eigenvectorBasis ji) = 0 :=
      hQ.eigenvectorBasis.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm, v₁, v₂] using h
  have hle : hQ.eigenvalues₀ i ≤ hQ.eigenvalues₀ i₀ :=
    hQ.eigenvalues₀_antitone (by change 0 ≤ i.val; omega)
  exact qMatrix_second_eig_le_of_orthonormal G v₁ v₂ _ _ he₁ he₂ hn₁ hn₂ ho hle

/-- Every eigenvalue of `Q(G)` is nonnegative. -/
theorem qMatrix_eigenvalues₀_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin (Fintype.card (Fin n))) :
    0 ≤ (qMatrix_isHermitian G).eigenvalues₀ i := by
  let hQ := qMatrix_isHermitian G
  let j : Fin n := finCardEquiv n i
  have h := hQ.eigenvalues_eq j
  have hq : 0 ≤ dotProduct (star ⇑(hQ.eigenvectorBasis j))
      (qMatrix G *ᵥ ⇑(hQ.eigenvectorBasis j)) := by
    simpa using qMatrix_quadForm_nonneg G ⇑(hQ.eigenvectorBasis j)
  have heq : hQ.eigenvalues j = hQ.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, j, finCardEquiv]
  rw [← heq, h]
  simpa using hq

/-- Trace of `Q(G)` equals `2m`. -/
theorem qMatrix_trace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (qMatrix G).trace = (2 * G.edgeFinset.card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, qMatrix_apply, ↓reduceIte, SimpleGraph.irrefl, add_zero]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Sum of sorted descending eigenvalues equals `2m`. -/
theorem sum_eigenvalues₀_eq_two_mul_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card (Fin n)), (qMatrix_isHermitian G).eigenvalues₀ i =
      (2 * G.edgeFinset.card : ℝ) := by
  let hQ := qMatrix_isHermitian G
  have ht := hQ.trace_eq_sum_eigenvalues
  rw [qMatrix_trace] at ht
  rw [ht]
  symm
  simpa [Matrix.IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id, finCardEquiv] using
    (Fintype.sum_equiv (finCardEquiv n).symm (fun j => hQ.eigenvalues j)
      (fun i => hQ.eigenvalues₀ i)
      (fun j => by simp [Matrix.IsHermitian.eigenvalues, finCardEquiv]))

/-- First Zagreb index `M₁(G) = ∑ v, d(v)²`. -/
def zagreb1 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v : Fin n, G.degree v ^ 2

/-- Trace of `Q(G)²` equals `M₁(G) + 2m`. -/
theorem qMatrix_sq_trace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((qMatrix G) * (qMatrix G)).trace = (zagreb1 G : ℝ) + (2 * G.edgeFinset.card : ℝ) := by
  have hsymm : ∀ i j : Fin n, qMatrix G j i = qMatrix G i j := by
    intro i j
    have := congrFun (congrFun (qMatrix_isHermitian G).eq i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  have hdiag : ∀ i : Fin n, ((qMatrix G) * (qMatrix G)) i i =
      (G.degree i : ℝ) ^ 2 + (G.degree i : ℝ) := by
    intro i
    rw [Matrix.mul_apply]
    have hterm : ∀ j : Fin n, qMatrix G i j * qMatrix G j i =
        (if i = j then (G.degree i : ℝ) ^ 2 else 0) + (if G.Adj i j then (1 : ℝ) else 0) := by
      intro j
      rw [hsymm i j, qMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp [SimpleGraph.irrefl, sq]
      · simp only [hij, ↓reduceIte, zero_add]
        by_cases ha : G.Adj i j <;> simp [ha]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext j; simp [SimpleGraph.mem_neighborFinset] :
      (Finset.univ.filter (fun j => G.Adj i j)).card = G.degree i)
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_add_distrib, zagreb1]
  congr 1
  · push_cast; rfl
  · exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Sum of squared sorted eigenvalues equals `M₁(G) + 2m`. -/
theorem sum_eigenvalues₀_sq_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card (Fin n)), ((qMatrix_isHermitian G).eigenvalues₀ i) ^ 2 =
      (zagreb1 G : ℝ) + (2 * G.edgeFinset.card : ℝ) := by
  let hQ := qMatrix_isHermitian G
  have htr : ((qMatrix G) * (qMatrix G)).trace =
      ∑ j : Fin n, (hQ.eigenvalues j) ^ 2 := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hQ.eigenvalues
    have hspec : qMatrix G = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hQ.spectral_theorem
    have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
    have hsq : qMatrix G * qMatrix G = U * (D * D) * star U := by
      calc qMatrix G * qMatrix G
          = (U * D * star U) * (U * D * star U) := by rw [hspec]
        _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * D * 1 * D * star U := by rw [hUsU]
        _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hDD : D * D = Matrix.diagonal (fun j => (hQ.eigenvalues j) ^ 2) := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; ring
    rw [hsq, hDD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUsU, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [← qMatrix_sq_trace, htr]
  symm
  simpa [Matrix.IsHermitian.eigenvalues, finCardEquiv] using
    (Fintype.sum_equiv (finCardEquiv n).symm (fun j => (hQ.eigenvalues j) ^ 2)
      (fun i => (hQ.eigenvalues₀ i) ^ 2)
      (fun j => by simp [Matrix.IsHermitian.eigenvalues, finCardEquiv]))

end SignlessLaplacian
