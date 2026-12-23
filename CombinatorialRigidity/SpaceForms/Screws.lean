/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.LinearAlgebra.Matrix.Alternating
public import CombinatorialRigidity.Molecular.RigidityMatrix.Basic

/-!
# Screws are alternating matrices (`sec:space-bodies-screws`)

In the library the motion of a body in dimension `d = k + 1` is a screw, an element `S` of
`⋀^k K^(k+2)`, and a hinge is an extensor. In `SpaceForms/` the rigid motions of a geometry are
given by alternating matrices of order `d + 1 = k + 2`. This file compares the two, over any field:

* `screwMatrix K k S` (`def:screw-matrix`) is the alternating matrix with
  `x ⬝ᵥ screwMatrix K k S *ᵥ y = vol (x ∨ y ∨ S)`. For the extensor `S` of vectors `z i` this is the
  determinant of `x, y, z 0, …, z (k - 1)` (`dotProduct_screwMatrix_extensorScrew`);
* `ker_screwMatrix_extensorScrew`, `exists_eq_smul_screwMatrix` (`lem:screw-matrix-kernel`): if the
  `z i` are independent, their span is the kernel of the matrix of their extensor, and the
  alternating matrices that are zero on this span are the multiples of this matrix;
* `screwMatrixEquiv` (`thm:screw-matrix-equiv`): the screws are the alternating matrices of order
  `k + 2`.

That the motions of a body are the elements of an exterior power, and that the motions about a hinge
form a line there, is classical (H. Crapo and W. Whiteley, *Statics of frameworks and motions of
panel structures: a projective geometric introduction*, Structural Topology **6** (1982), 43–82).
-/

@[expose] public section

open Module Matrix

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {k : ℕ}

/-! ## The definition -/

/-- The determinant of the rows `x, y, z 0, …, z (k - 1)`, linear in `x` and `y` and alternating in
`z`. -/
noncomputable def detForm (K : Type*) [Field K] (k : ℕ) :
    (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K) [⋀^Fin k]→ₗ[K] K :=
  AlternatingMap.curryLeftLinearMap.comp (detRowAlternating (R := K) (n := Fin (k + 2))).curryLeft

theorem detForm_apply (x y : Fin (k + 2) → K) (z : Fin k → Fin (k + 2) → K) :
    detForm K k x y z = det (of (vecCons x (vecCons y z))) := rfl

/-- The bilinear form `(x, y) ↦ vol (x ∨ y ∨ S)` of a screw `S`, linear in `S`. -/
noncomputable def screwForm (K : Type*) [Field K] (k : ℕ) :
    ScrewSpace K k →ₗ[K] (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K) →ₗ[K] K where
  toFun S := (detForm K k).compr₂ ((LinearMap.applyₗ (ScrewSpace.equivExteriorPower K k S)).comp
    exteriorPower.alternatingMapLinearEquiv.toLinearMap)
  map_add' _ _ := LinearMap.ext₂ fun x y =>
    map_add (exteriorPower.alternatingMapLinearEquiv (detForm K k x y)) _ _
  map_smul' c _ := LinearMap.ext₂ fun x y =>
    map_smul (exteriorPower.alternatingMapLinearEquiv (detForm K k x y)) c _

theorem screwForm_self (S : ScrewSpace K k) (x : Fin (k + 2) → K) : screwForm K k S x x = 0 := by
  have h : detForm K k x x = 0 := AlternatingMap.curryLeft_same _ x
  change exteriorPower.alternatingMapLinearEquiv (detForm K k x x) _ = 0
  rw [h, map_zero, LinearMap.zero_apply]

/-- **The matrix of a screw** `S` (`def:screw-matrix`): the alternating matrix `A` with
`x ⬝ᵥ A *ᵥ y = vol (x ∨ y ∨ S)`. -/
noncomputable def screwMatrix (K : Type*) [Field K] (k : ℕ) :
    ScrewSpace K k →ₗ[K] alternating (Fin (k + 2)) K :=
  ((LinearMap.toMatrix₂' K).toLinearMap.comp (screwForm K k)).codRestrict _ fun S =>
    mem_alternating_iff_forall_dotProduct.2 fun x => by
      rw [← toLinearMap₂'_apply']
      simp [screwForm_self]

theorem dotProduct_screwMatrix (S : ScrewSpace K k) (x y : Fin (k + 2) → K) :
    x ⬝ᵥ (screwMatrix K k S).1 *ᵥ y = screwForm K k S x y := by
  rw [← toLinearMap₂'_apply']
  simp [screwMatrix]

/-! ## The matrix of a hinge -/

/-- The screw that is the extensor of `k` vectors. -/
noncomputable def extensorScrew (z : Fin k → Fin (k + 2) → K) : ScrewSpace K k :=
  ScrewSpace.mk (extensor z) (extensor_mem_exteriorPower z)

/-- The matrix of the extensor of the vectors `z i` gives the determinants of `x`, `y` and the
`z i`. -/
theorem dotProduct_screwMatrix_extensorScrew (z : Fin k → Fin (k + 2) → K) (x y : Fin (k + 2) → K) :
    x ⬝ᵥ (screwMatrix K k (extensorScrew z)).1 *ᵥ y = det (of (vecCons x (vecCons y z))) := by
  rw [dotProduct_screwMatrix]
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (detForm K k x y) z

/-- If `x, y, z 0, …, z (k - 1)` are independent, their determinant is not zero. -/
private theorem dotProduct_screwMatrix_ne_zero {z : Fin k → Fin (k + 2) → K} {x y : Fin (k + 2) → K}
    (h : LinearIndependent K (vecCons x (vecCons y z))) :
    x ⬝ᵥ (screwMatrix K k (extensorScrew z)).1 *ᵥ y ≠ 0 := by
  rw [dotProduct_screwMatrix_extensorScrew]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 h)).ne_zero

theorem screwMatrix_extensorScrew_mulVec (z : Fin k → Fin (k + 2) → K) (i : Fin k) :
    (screwMatrix K k (extensorScrew z)).1 *ᵥ z i = 0 := by
  refine dotProduct_eq_zero_iff.1 fun x => ?_
  rw [dotProduct_comm, dotProduct_screwMatrix_extensorScrew]
  exact det_zero_of_row_eq (i := 1) (j := i.succ.succ)
    ((Fin.succ_injective _).ne (Fin.succ_ne_zero i).symm) rfl

/-- **The kernel of the matrix of a hinge is the hinge** (`lem:screw-matrix-kernel`). -/
theorem ker_screwMatrix_extensorScrew {z : Fin k → Fin (k + 2) → K} (hz : LinearIndependent K z) :
    LinearMap.ker (screwMatrix K k (extensorScrew z)).1.mulVecLin
      = Submodule.span K (Set.range z) := by
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · by_contra h
    obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank
      (hz.finCons h) (by simp)
    exact dotProduct_screwMatrix_ne_zero hx (by
      rw [show _ *ᵥ y = 0 from hy, dotProduct_zero])
  · rintro _ ⟨i, rfl⟩
    exact screwMatrix_extensorScrew_mulVec z i

/-- **The alternating matrices that are zero on a hinge form a line** (`lem:screw-matrix-kernel`),
spanned by the matrix of the extensor. -/
theorem exists_eq_smul_screwMatrix {z : Fin k → Fin (k + 2) → K} (hz : LinearIndependent K z)
    {A : Matrix (Fin (k + 2)) (Fin (k + 2)) K} (hA : A ∈ alternating (Fin (k + 2)) K)
    (h : ∀ i, A *ᵥ z i = 0) : ∃ c : K, A = c • (screwMatrix K k (extensorScrew z)).1 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hz (by simp)
  obtain ⟨x, hx⟩ := exists_linearIndependent_cons_of_lt_finrank hy (by simp)
  set B := (screwMatrix K k (extensorScrew z)).1 with hB
  have hd : x ⬝ᵥ B *ᵥ y ≠ 0 := dotProduct_screwMatrix_ne_zero hx
  set c := (x ⬝ᵥ A *ᵥ y) / (x ⬝ᵥ B *ᵥ y) with hc
  refine ⟨c, sub_eq_zero.1 ?_⟩
  have hC : A - c • B ∈ alternating (Fin (k + 2)) K :=
    sub_mem hA (Submodule.smul_mem _ c (screwMatrix K k (extensorScrew z)).2)
  have hCz : ∀ i, (A - c • B) *ᵥ z i = 0 := fun i => by
    rw [sub_mulVec, h, smul_mulVec, hB, screwMatrix_extensorScrew_mulVec, smul_zero, sub_zero]
  -- `C *ᵥ y` is orthogonal to the basis `x, y, z i`
  have hCy : (A - c • B) *ᵥ y = 0 := by
    have hspan : Submodule.span K (Set.range (vecCons x (vecCons y z))) = ⊤ :=
      hx.span_eq_top_of_card_eq_finrank' (by simp)
    have h1 : Submodule.span K (Set.range (vecCons x (vecCons y z)))
        ≤ LinearMap.ker (dotProductBilin K K ((A - c • B) *ᵥ y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (A - c • B) *ᵥ y ⬝ᵥ _ = 0
      rw [dotProduct_comm]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
      · rw [cons_val_zero, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          hc, div_mul_cancel₀ _ hd, sub_self]
      · exact dotProduct_mulVec_self_of_mem_alternating hC y
      · change z i ⬝ᵥ _ = 0
        rw [dotProduct_mulVec_comm_of_mem_alternating hC, hCz, dotProduct_zero, neg_zero]
    exact dotProduct_eq_zero_iff.1 fun w => h1 (hspan ▸ Submodule.mem_top)
  refine eq_zero_of_mem_alternating hC (W := Submodule.span K (Set.range (vecCons y z))) ?_
    fun w hw => ?_
  · exact (by simp : _ ≤ _).trans_eq (congrArg (· + 1) (finrank_span_eq_card hy).symm)
  · refine (Submodule.span_le (p := LinearMap.ker (A - c • B).mulVecLin)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    exact Fin.cases hCy hCz i

/-! ## The isomorphism -/

theorem screwMatrix_surjective : Function.Surjective (screwMatrix K k) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← ((Pi.basisFun K _).map (alternatingFinEquiv K (k + 2)).symm).span_eq, Submodule.span_le]
  -- the matrix `E` with entries `1` at `(i, j)` and `-1` at `(j, i)` is zero on `k` unit vectors
  rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
  have hcard : ({i, j}ᶜ : Finset (Fin (k + 2))).card = k := by
    rw [Finset.card_compl, Finset.card_pair hij.ne, Fintype.card_fin, Nat.add_sub_cancel]
  let e := ({i, j}ᶜ : Finset (Fin (k + 2))).orderEmbOfFin hcard
  have he : ∀ l, e l ≠ i ∧ e l ≠ j := fun l => by
    simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using
      Finset.orderEmbOfFin_mem _ hcard l
  obtain ⟨c, hc⟩ := exists_eq_smul_screwMatrix
    ((Pi.linearIndependent_single_one (Fin (k + 2)) K).comp e e.injective)
    ((alternatingFinEquiv K (k + 2)).symm (Pi.single ⟨(i, j), hij⟩ 1)).2 fun l => by
      ext a
      simp [alternatingFinEquiv, Pi.single_apply, he l]
  refine ⟨c • extensorScrew fun l => Pi.single (e l) 1, Subtype.ext ?_⟩
  rw [map_smul, Basis.map_apply, Pi.basisFun_apply]
  exact hc.symm

/-- **Screws are alternating matrices** (`thm:screw-matrix-equiv`), in every dimension `k + 1`. -/
noncomputable def screwMatrixEquiv (K : Type*) [Field K] (k : ℕ) :
    ScrewSpace K k ≃ₗ[K] alternating (Fin (k + 2)) K :=
  LinearEquiv.ofBijective (screwMatrix K k)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [screwSpace_finrank, finrank_alternating_fin])).2 screwMatrix_surjective,
      screwMatrix_surjective⟩

@[simp]
theorem screwMatrixEquiv_apply (S : ScrewSpace K k) :
    screwMatrixEquiv K k S = screwMatrix K k S := rfl

/-- The matrix of a screw `S` is zero on a hinge iff `S` is a multiple of the extensor of the hinge
(a step of `thm:screw-motions-equiv`). -/
theorem screwMatrix_mulVec_eq_zero_iff {z : Fin k → Fin (k + 2) → K} (hz : LinearIndependent K z)
    (S : ScrewSpace K k) : (∀ x ∈ Submodule.span K (Set.range z), (screwMatrix K k S).1 *ᵥ x = 0) ↔
      S ∈ Submodule.span K {extensorScrew z} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_eq_smul_screwMatrix hz (screwMatrix K k S).2 fun i =>
      h _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨c, (screwMatrixEquiv K k).injective (Subtype.ext (by simpa using hc.symm))⟩
  · rintro ⟨c, rfl⟩ x hx
    rw [← ker_screwMatrix_extensorScrew hz] at hx
    rw [map_smul]
    exact (smul_mulVec c _ x).trans (by rw [show _ *ᵥ x = 0 from hx, smul_zero])

end CombinatorialRigidity.SpaceForms
