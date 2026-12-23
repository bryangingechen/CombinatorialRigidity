/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.LinearAlgebra.Matrix.Alternating
public import CombinatorialRigidity.Molecular.Homogenize

/-!
# Rigid fields of `K^d` (`sec:space-forms-rigid-fields`)

A rigid motion of the whole space `K^d` gives each point `x` a velocity `v x`, such that no distance
changes to first order: `(x - y) ⬝ᵥ (v x - v y) = 0` for all points `x` and `y`. We call such a `v`
a *rigid field*. It is not assumed to be linear or continuous. The file proves, over any field `K`:

* `mem_rigidFields_iff` (`thm:rigid-field-iff`): the rigid fields are the maps `x ↦ Ω x + t` with
  `Ω` alternating;
* `rigidFieldEquiv` (`lem:rigid-field-equiv`): they are given by the alternating matrices `A` of
  order `d + 1`, as the first `d` coordinates of `A (x, 1)`;
* `finrank_rigidFields` (`cor:rigid-field-finrank`): they have dimension `(d + 1).choose 2`.

These facts are classical. For the real numbers and one framework, `TrivialMotions.lean` has the
translations and the infinitesimal rotations.
-/

@[expose] public section

open Module Matrix

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {d : ℕ}

/-- **Rigid fields** (`def:rigid-field`): the maps `v : K^d → K^d` that change no distance to first
order. -/
def rigidFields (K : Type*) [Field K] (d : ℕ) : Submodule K ((Fin d → K) → Fin d → K) where
  carrier := {v | ∀ x y, (x - y) ⬝ᵥ (v x - v y) = 0}
  zero_mem' := by simp
  add_mem' := fun hv hw x y => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, dotProduct_add, hv, hw, add_zero]
  smul_mem' := fun c v hv x y => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, dotProduct_smul, hv, smul_zero]

theorem mem_rigidFields {v : (Fin d → K) → Fin d → K} :
    v ∈ rigidFields K d ↔ ∀ x y, (x - y) ⬝ᵥ (v x - v y) = 0 := Iff.rfl

/-- **The rigid fields are the maps `x ↦ Ω x + t` with `Ω` alternating** (`thm:rigid-field-iff`).
For `t = v 0` and `u x = v x - t` the condition says that `x ⬝ᵥ u y = -(y ⬝ᵥ u x)`; at `x = e i`
this gives the coordinates of `u y`. -/
theorem mem_rigidFields_iff {v : (Fin d → K) → Fin d → K} :
    v ∈ rigidFields K d ↔ ∃ Ω ∈ alternating (Fin d) K, ∃ t, ∀ x, v x = Ω *ᵥ x + t := by
  constructor
  · intro h
    have h1 : ∀ x, x ⬝ᵥ (v x - v 0) = 0 := fun x => by simpa using h x 0
    have h2 : ∀ x y, x ⬝ᵥ (v y - v 0) = -(y ⬝ᵥ (v x - v 0)) := fun x y => by
      have h3 := h x y
      have hx := h1 x
      have hy := h1 y
      simp only [dotProduct_sub, sub_dotProduct] at h3 hx hy ⊢
      linear_combination hx + hy - h3
    have h4 : ∀ x, v x = of (fun i => -(v (Pi.single i 1) - v 0)) *ᵥ x + v 0 := fun x => by
      ext i
      have := h2 (Pi.single i 1) x
      rw [single_one_dotProduct, dotProduct_comm, ← neg_dotProduct] at this
      exact sub_eq_iff_eq_add.1 this
    refine ⟨_, mem_alternating_iff_forall_dotProduct.2 fun x => ?_, v 0, h4⟩
    rw [eq_sub_of_add_eq (h4 x).symm, h1]
  · rintro ⟨Ω, hΩ, t, h⟩ x y
    rw [h, h, add_sub_add_right_eq_sub, ← mulVec_sub,
      dotProduct_mulVec_self_of_mem_alternating hΩ]

/-- The first `d` coordinates of `A (x, 1)`. -/
theorem mulVec_homogenize_castSucc (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (x : Fin d → K)
    (i : Fin d) : (A *ᵥ homogenize x) i.castSucc
      = (A.submatrix Fin.castSucc Fin.castSucc *ᵥ x) i + A i.castSucc (Fin.last d) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The rigid field of an alternating matrix `A` of order `d + 1`: `x ↦` the first `d` coordinates
of `A (x, 1)`. It is `Ω x + t` for the blocks `Ω` and `t` of `A`. -/
def rigidFieldMap (K : Type*) [Field K] (d : ℕ) :
    alternating (Fin (d + 1)) K →ₗ[K] rigidFields K d where
  toFun A := ⟨fun x i => (A.1 *ᵥ homogenize x) (Fin.castSucc i), mem_rigidFields_iff.2
    ⟨A.1.submatrix Fin.castSucc Fin.castSucc,
      ⟨by rw [transpose_submatrix, A.2.1, submatrix_neg]; rfl, fun i => A.2.2 _⟩,
      fun i => A.1 i.castSucc (Fin.last d),
      fun x => funext fun i => mulVec_homogenize_castSucc A.1 x i⟩⟩
  map_add' A B := by ext x i; simp [add_mulVec]
  map_smul' c A := by ext x i; simp [smul_mulVec]

/-- **The alternating matrices of order `d + 1` are the rigid fields of `K^d`**
(`lem:rigid-field-equiv`): `A` goes to `x ↦` the first `d` coordinates of `A (x, 1)`. -/
noncomputable def rigidFieldEquiv (K : Type*) [Field K] (d : ℕ) :
    alternating (Fin (d + 1)) K ≃ₗ[K] rigidFields K d :=
  LinearEquiv.ofBijective (rigidFieldMap K d) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun A hA => ?_
      have h : ∀ x i, (A.1 *ᵥ homogenize x) (Fin.castSucc i) = 0 := fun x i =>
        congrFun (congrFun (congrArg Subtype.val hA) x) i
      have h0 : ∀ i : Fin d, A.1 i.castSucc (Fin.last d) = 0 := fun i => by
        simpa [mulVec_homogenize_castSucc] using h 0 i
      have h1 : ∀ i j : Fin d, A.1 i.castSucc j.castSucc = 0 := fun i j => by
        simpa [mulVec_homogenize_castSucc, h0] using h (Pi.single j 1) i
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact A.2.2 _
        | cast j =>
          exact (apply_eq_neg_of_mem_alternating A.2 _ _).trans (by rw [h0]; exact neg_zero)
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact h0 i
        | cast j => exact h1 i j
    · rintro ⟨v, hv⟩
      obtain ⟨Ω, hΩ, t, h⟩ := mem_rigidFields_iff.1 hv
      -- the matrix with the blocks `Ω`, `t`, `-t`, `0`
      let A : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
        of (Fin.snoc (fun i => Fin.snoc (Ω i) (t i)) (Fin.snoc (-t) 0))
      have hA : A ∈ alternating (Fin (d + 1)) K := by
        refine ⟨Matrix.ext fun i j => ?_, fun i => ?_⟩
        · cases i using Fin.lastCases with
          | last => cases j using Fin.lastCases <;> simp [A]
          | cast i =>
            cases j using Fin.lastCases with
            | last => simp [A]
            | cast j => simpa [A] using apply_eq_neg_of_mem_alternating hΩ j i
        · cases i using Fin.lastCases <;> simp [A, hΩ.2]
      refine ⟨⟨A, hA⟩, Subtype.ext (funext fun x => funext fun i => ?_)⟩
      refine (mulVec_homogenize_castSucc A x i).trans (Eq.trans ?_ (congrFun (h x) i).symm)
      simp [A, mulVec, dotProduct]

@[simp]
theorem rigidFieldEquiv_apply (A : alternating (Fin (d + 1)) K) (x : Fin d → K) (i : Fin d) :
    (rigidFieldEquiv K d A).1 x i = (A.1 *ᵥ homogenize x) i.castSucc := rfl

instance : FiniteDimensional K (rigidFields K d) := Module.Finite.equiv (rigidFieldEquiv K d)

/-- **The rigid fields of `K^d` have dimension `(d + 1).choose 2`** (`cor:rigid-field-finrank`). -/
theorem finrank_rigidFields (d : ℕ) : finrank K (rigidFields K d) = (d + 1).choose 2 := by
  rw [← (rigidFieldEquiv K d).finrank_eq, finrank_alternating_fin]

end CombinatorialRigidity.SpaceForms
