/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.LinearCombination

/-!
# Upstream candidate: alternating matrices

Mathlib has alternating bilinear forms (`LinearMap.BilinForm.IsAlt`) and skew-adjoint matrices, but
not the alternating matrices: those with `Aᵀ = -A` and zeros on the diagonal. In characteristic two
the second condition does not follow from the first. This file defines their submodule
`Matrix.alternating` and proves what the rigidity project uses of it.

The Lean namespace is the upstream one (`Matrix`), so promotion to mathlib is a copy-paste. See
`DESIGN.md` "Mirror directory".

## Contents (target file: `Mathlib/LinearAlgebra/Matrix/Alternating.lean`, new)

* `Matrix.alternating n R`: the submodule of alternating matrices.
* `Matrix.mem_alternating_iff_forall_dotProduct`: `A` is alternating iff `x ⬝ᵥ A *ᵥ x = 0` for all
  `x`; `Matrix.mem_alternating_iff_isAlt`: iff its bilinear form `Matrix.toBilin' A` is alternating.
* `Matrix.finrank_alternating_fin`: the alternating matrices of order `m` have dimension
  `m.choose 2`.
* `Matrix.existsUnique_mem_alternating`: if the vectors `x i` span and `w i ⬝ᵥ x j` is alternating
  in `i` and `j`, then `w i = A *ᵥ x i` for exactly one alternating matrix `A`.
* `Matrix.eq_zero_of_mem_alternating`: an alternating matrix that is zero on a hyperplane is zero.
-/

@[expose] public section

open Module

namespace Matrix

section CommRing

variable {n R : Type*} [CommRing R]

/-- The submodule of **alternating matrices**: `Aᵀ = -A`, with zeros on the diagonal. -/
def alternating (n R : Type*) [CommRing R] : Submodule R (Matrix n n R) where
  carrier := {A | Aᵀ = -A ∧ ∀ i, A i i = 0}
  zero_mem' := by simp
  add_mem' := fun hA hB => ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i => by
    rw [add_apply, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun c _ hA => ⟨by rw [transpose_smul, hA.1, smul_neg], fun i => by
    rw [smul_apply, hA.2, smul_zero]⟩

theorem mem_alternating {A : Matrix n n R} :
    A ∈ alternating n R ↔ Aᵀ = -A ∧ ∀ i, A i i = 0 := Iff.rfl

theorem apply_eq_neg_of_mem_alternating {A : Matrix n n R} (hA : A ∈ alternating n R) (i j : n) :
    A i j = -A j i := congrFun (congrFun hA.1 j) i

variable [Fintype n]

theorem dotProduct_mulVec_comm_of_mem_alternating {A : Matrix n n R} (hA : A ∈ alternating n R)
    (x y : n → R) : x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.1, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem dotProduct_mulVec_self_of_mem_alternating {A : Matrix n n R} (hA : A ∈ alternating n R)
    (x : n → R) : x ⬝ᵥ A *ᵥ x = 0 := by
  classical
  -- the terms of `(i, j)` and `(j, i)` cancel
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i, j⟩ -
    simp only [Prod.swap]
    rw [apply_eq_neg_of_mem_alternating hA i j]
    ring
  · rintro ⟨i, j⟩ - h h'
    obtain rfl : j = i := congrArg Prod.fst h'
    exact h (by simp [hA.2])

/-- A matrix `A` is alternating iff `x ⬝ᵥ A *ᵥ x = 0` for all `x`. -/
theorem mem_alternating_iff_forall_dotProduct {A : Matrix n n R} :
    A ∈ alternating n R ↔ ∀ x, x ⬝ᵥ A *ᵥ x = 0 := by
  classical
  refine ⟨dotProduct_mulVec_self_of_mem_alternating, fun h => ?_⟩
  have hd : ∀ i, A i i = 0 := fun i => by simpa using h (Pi.single i 1)
  refine ⟨ext fun i j => ?_, hd⟩
  have := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one,
    col_apply, one_mul, hd] at this
  rw [transpose_apply, neg_apply]
  linear_combination this

/-- A matrix is alternating iff its bilinear form is. -/
theorem mem_alternating_iff_isAlt [DecidableEq n] {A : Matrix n n R} :
    A ∈ alternating n R ↔ (toBilin' A).IsAlt := by
  rw [mem_alternating_iff_forall_dotProduct]
  exact forall_congr' fun x => by rw [toBilin'_apply']

end CommRing

section Field

variable {K : Type*} [Field K]

/-- An alternating matrix is given by its entries above the diagonal. -/
def alternatingFinEquiv (K : Type*) [Field K] (m : ℕ) :
    alternating (Fin m) K ≃ₗ[K] ({p : Fin m × Fin m // p.1 < p.2} → K) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
    if h : j < i then -f ⟨(j, i), h⟩ else 0, by
      refine ⟨ext fun i j => ?_, fun i => by simp⟩
      rcases lt_trichotomy i j with h | rfl | h <;> simp [*, not_lt_of_gt]⟩
  left_inv A := by
    refine Subtype.ext (ext fun i j => ?_)
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [A.2.2 i]
    · simp [h, h.not_gt, apply_eq_neg_of_mem_alternating A.2 i j]
  right_inv f := by
    ext ⟨p, hp⟩
    simp [hp]

instance (m : ℕ) : FiniteDimensional K (alternating (Fin m) K) :=
  Module.Finite.equiv (alternatingFinEquiv K m).symm

/-- The alternating matrices of order `m` have dimension `m.choose 2`. -/
theorem finrank_alternating_fin (m : ℕ) : finrank K (alternating (Fin m) K) = m.choose 2 := by
  have e : {p : Fin m × Fin m // p.1 < p.2} ≃ Σ j : Fin m, Fin j :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s => ⟨(⟨s.2, s.2.2.trans s.1.2⟩, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [(alternatingFinEquiv K m).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_congr e,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

variable {n : Type*} [Fintype n]

/-- If the vectors `x i` span and `w i ⬝ᵥ x j` is alternating in `i` and `j`, then `w i = A *ᵥ x i`
for exactly one alternating matrix `A`. On a basis among the `x i` this defines `A`, and the other
equations follow, as `A` is alternating. -/
theorem existsUnique_mem_alternating {ι : Type*} {x w : ι → n → K}
    (hx : Submodule.span K (Set.range x) = ⊤) (h1 : ∀ i, w i ⬝ᵥ x i = 0)
    (h2 : ∀ i j, w i ⬝ᵥ x j + w j ⬝ᵥ x i = 0) :
    ∃! A : Matrix n n K, A ∈ alternating n K ∧ ∀ i, w i = A *ᵥ x i := by
  classical
  let b := Basis.ofSpan hx.ge
  have hb : ∀ j, ∃ i, x i = b j := fun j => Basis.ofSpan_subset hx.ge ⟨j, rfl⟩
  choose f hf using hb
  have hfin : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  set A : Matrix n n K := LinearMap.toMatrix' (b.constr K fun j => w (f j)) with hA
  have hAb : ∀ j, A *ᵥ x (f j) = w (f j) := fun j => by
    rw [hA, LinearMap.toMatrix'_mulVec, hf, b.constr_basis]
  have hdual : ∀ {u v : n → K}, (∀ j, x (f j) ⬝ᵥ u = x (f j) ⬝ᵥ v) → u = v := fun {u v} h => by
    refine dotProduct_eq _ _ fun z => ?_
    rw [dotProduct_comm u, dotProduct_comm v, ← b.sum_repr z]
    simp only [sum_dotProduct, smul_dotProduct, ← hf, h]
  have halt : A ∈ alternating n K := by
    -- the matrix of the form of `A` in the basis is alternating
    have hB : (toBilin' A).toMatrix b ∈ alternating _ K := by
      have h : ∀ i j, (toBilin' A).toMatrix b i j = w (f j) ⬝ᵥ x (f i) := fun i j => by
        rw [LinearMap.BilinForm.toMatrix_apply, toBilin'_apply', ← hf, ← hf, hAb, dotProduct_comm]
      refine ⟨ext fun i j => ?_, fun i => by rw [h, h1]⟩
      rw [transpose_apply, neg_apply, h, h]
      linear_combination h2 (f i) (f j)
    refine mem_alternating_iff_isAlt.2 fun y => ?_
    have := dotProduct_mulVec_self_of_mem_alternating hB (b.equivFun y)
    rwa [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, LinearEquiv.symm_apply_apply] at this
  refine ⟨A, ⟨halt, fun i => hdual fun j => ?_⟩, fun B hB => ?_⟩
  · rw [dotProduct_mulVec_comm_of_mem_alternating halt, hAb, dotProduct_comm, dotProduct_comm (x i)]
    linear_combination h2 i (f j)
  · refine toLin'.injective (b.ext fun j => ?_)
    rw [toLin'_apply, toLin'_apply, ← hf, hAb, ← hB.2]

/-- An alternating matrix that is zero on a hyperplane is zero. -/
theorem eq_zero_of_mem_alternating {A : Matrix n n K} (hA : A ∈ alternating n K)
    {W : Submodule K (n → K)} (hW : Fintype.card n ≤ finrank K W + 1)
    (h : ∀ x ∈ W, A *ᵥ x = 0) : A = 0 := by
  classical
  refine ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  generalize (Pi.single i 1 : n → K) = y
  by_cases hy : y ∈ W
  · exact h y hy
  have h1 : W ⊔ Submodule.span K {y} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have h2 : W < W ⊔ Submodule.span K {y} := lt_of_le_of_ne le_sup_left fun h3 =>
      hy (h3 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    have := Submodule.finrank_lt_finrank_of_lt h2
    rw [finrank_fintype_fun_eq_card]
    omega
  refine dotProduct_eq_zero_iff.1 fun z => ?_
  have hz : z ∈ W ⊔ Submodule.span K {y} := h1 ▸ Submodule.mem_top
  obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
  rw [dotProduct_comm, add_dotProduct, smul_dotProduct,
    dotProduct_mulVec_self_of_mem_alternating hA, dotProduct_mulVec_comm_of_mem_alternating hA,
    h w hw]
  simp

end Field

end Matrix
