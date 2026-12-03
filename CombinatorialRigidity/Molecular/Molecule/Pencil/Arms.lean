/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.Algebra.Module.Submodule.Union
public import CombinatorialRigidity.Molecular.MeetHyperplanes
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Statement
public import CombinatorialRigidity.Molecular.GenericLift.HingeGeneric

/-!
# The inverse transpose of a linear automorphism

Every linear automorphism `g` of `Kⁿ` has a contragredient `h`, its inverse transpose, with
`g x ⬝ᵥ h y = x ⬝ᵥ y` (`exists_contragredient_linearEquiv`). The cut-edge cases in every
dimension move one side of a cut by `g` and its hinges by the screw map of `h`
(`Grade/Arms.lean`, `Grade/LiftCutEdge.lean`). The choice of `g` is `exists_reposition_planes`
(`lem:pencil-d-cut-reposition`, `Grade/TwoPencil.lean`).

## Main results

* `exists_contragredient_linearEquiv`: every linear automorphism of `Kⁿ` has a contragredient.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The contragredient -/

/-- **Every linear automorphism of `Kⁿ` has a contragredient** (used with
`lem:pencil-d-projective-transport` at a cut edge): for
`g : Kⁿ ≃ₗ Kⁿ` there is a linear automorphism `h` with `g x ⬝ᵥ h y = x ⬝ᵥ y` for all `x, y`, the
inverse transpose of `g`: with `A = LinearMap.toMatrix' g`, `h` is `Matrix.toLinearEquiv'` of
`(A⁻¹)ᵀ`. `contragredient` (`MeetHyperplanes.lean`) gives the same map as a linear map; the moves
of a pencil realization in every dimension
(`hasPencilPlaneRealization_mapExtensor_screwEquivOfLinearEquiv`) take `h` as a linear equivalence,
which keeps the hinges nonzero. -/
theorem exists_contragredient_linearEquiv {n : ℕ} (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    ∃ h : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ x y : Fin n → K, g x ⬝ᵥ h y = x ⬝ᵥ y := by
  set A : Matrix (Fin n) (Fin n) K :=
    LinearMap.toMatrix' (g : (Fin n → K) →ₗ[K] (Fin n → K)) with hA
  have hrinv : A * LinearMap.toMatrix' (g.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
    rw [hA, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hAu : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hrinv
  have : Invertible ((A⁻¹)ᵀ) :=
    ((A⁻¹)ᵀ).invertibleOfIsUnitDet (by
      rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero (isUnit_iff_ne_zero.mp hAu))
  refine ⟨Matrix.toLinearEquiv' ((A⁻¹)ᵀ) inferInstance, fun x y => ?_⟩
  have hgx : g x = A *ᵥ x := (LinearMap.toMatrix'_mulVec _ x).symm
  have hhy : Matrix.toLinearEquiv' ((A⁻¹)ᵀ) inferInstance y = (A⁻¹)ᵀ *ᵥ y := rfl
  rw [hgx, hhy, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hAu, Matrix.one_mulVec]

end CombinatorialRigidity.Molecular
