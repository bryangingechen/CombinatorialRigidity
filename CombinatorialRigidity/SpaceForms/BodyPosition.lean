/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.SpaceForms.BodyVelocities
public import CombinatorialRigidity.SpaceForms.Framework
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Flats, panels and pencils, and moving a framework (`sec:space-bodies-position`)

**Flats.** The hinges, panels and centres of a framework are flats. In `K^d` they are affine
subspaces (`IsFlat`, `def:flat`); in a geometry with the points `X` they are given by subspaces of
`K^(d+1)` with a point in `X` (`IsFlatIn`, `def:flat-in`). A framework *has panels* if the hinges of
each body lie in one hyperplane (`HasPanels`, `HasPanelsIn`), and it *has pencils* if moreover they
contain one flat of codimension three (`HasPencils`, `HasPencilsIn`; `def:body-panels`).

**Moving.** An invertible matrix takes a framework to one with isomorphic projective motions
(`projectiveBodyMotionsMapEquiv`, `lem:projective-body-motions-map`). Finitely many nonzero vectors
can be moved so that their lines have points in the given geometry: in `K^d` by
`isMovable_range_homogenize` (`lem:move-vectors`), where the points of `K^d` are the vectors
`(x, 1)`, on the sphere and in hyperbolic space by `isMovable_unitSphere` and
`isMovable_hyperboloid` (`lem:move-vectors-form`). A subspace with a point in the geometry is
spanned by its points (`span_unitSphere_inter`, `span_hyperboloid_inter`, `lem:span-points`). The
flats of `K^d` are the subspaces of `K^(d+1)` that are not at infinity (`finrank_homogenizeSpan`,
`IsFlatIn.isFlat_affinePart`, `homogenizeSpan_affinePart`, `lem:affine-part`).
-/

@[expose] public section

open Module Matrix
open scoped Graph

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {α β : Type*} {d k : ℕ} {G : Graph α β}

/-! ## Flats, panels and pencils -/

/-- **A flat of codimension `k` of `K^d`** (`def:flat`): a nonempty affine subspace of dimension
`d - k`. -/
def IsFlat (k : ℕ) (ℓ : AffineSubspace K (Fin d → K)) : Prop :=
  (ℓ : Set (Fin d → K)).Nonempty ∧ finrank K ℓ.direction + k = d

/-- **A flat of codimension `k` of the geometry with the points `X`** (`def:flat-in`): a subspace of
`K^(d+1)` of dimension `d + 1 - k` that contains a point of `X`. -/
def IsFlatIn (X : Set (Fin (d + 1) → K)) (k : ℕ) (H : Submodule K (Fin (d + 1) → K)) : Prop :=
  (X ∩ H).Nonempty ∧ finrank K H + k = d + 1

/-- **A framework in `K^d` with panels** (`def:body-panels`): each body `a` has a hyperplane `P a`
that contains the hinge of every edge at `a`. -/
def HasPanels (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) : Prop :=
  ∃ P : α → AffineSubspace K (Fin d → K),
    (∀ a, IsFlat 1 (P a)) ∧ ∀ e a b, G.IsLink e a b → ℓ e ≤ P a

/-- **A framework in `K^d` with pencils** (`def:body-panels`): each body `a` has a hyperplane `P a`
and a flat `Q a` of codimension three in it, such that the hinge of every edge at `a` lies in `P a`
and contains `Q a`. In space, `P a` is a plane and `Q a` one of its points. -/
def HasPencils (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) : Prop :=
  ∃ P Q : α → AffineSubspace K (Fin d → K),
    (∀ a, IsFlat 1 (P a) ∧ IsFlat 3 (Q a) ∧ Q a ≤ P a) ∧
      ∀ e a b, G.IsLink e a b → Q a ≤ ℓ e ∧ ℓ e ≤ P a

/-- **A framework with panels in the geometry with the points `X`** (`def:body-panels`), as
`HasPanels` in `K^d`. -/
def HasPanelsIn (X : Set (Fin (d + 1) → K)) (G : Graph α β)
    (H : β → Submodule K (Fin (d + 1) → K)) : Prop :=
  ∃ P : α → Submodule K (Fin (d + 1) → K),
    (∀ a, IsFlatIn X 1 (P a)) ∧ ∀ e a b, G.IsLink e a b → H e ≤ P a

/-- **A framework with pencils in the geometry with the points `X`** (`def:body-panels`), as
`HasPencils` in `K^d`. All flats have points in `X`. -/
def HasPencilsIn (X : Set (Fin (d + 1) → K)) (G : Graph α β)
    (H : β → Submodule K (Fin (d + 1) → K)) : Prop :=
  ∃ P Q : α → Submodule K (Fin (d + 1) → K),
    (∀ a, IsFlatIn X 1 (P a) ∧ IsFlatIn X 3 (Q a) ∧ Q a ≤ P a) ∧
      ∀ e a b, G.IsLink e a b → Q a ≤ H e ∧ H e ≤ P a

theorem HasPencils.hasPanels {ℓ : β → AffineSubspace K (Fin d → K)} (h : HasPencils G ℓ) :
    HasPanels G ℓ :=
  let ⟨P, _, h1, h2⟩ := h
  ⟨P, fun a => (h1 a).1, fun e a b hab => (h2 e a b hab).2⟩

theorem HasPencilsIn.hasPanelsIn {X : Set (Fin (d + 1) → K)}
    {H : β → Submodule K (Fin (d + 1) → K)} (h : HasPencilsIn X G H) : HasPanelsIn X G H :=
  let ⟨P, _, h1, h2⟩ := h
  ⟨P, fun a => (h1 a).1, fun e a b hab => (h2 e a b hab).2⟩

/-! ## Linear maps -/

section Linear

variable {n : Type*} [Fintype n] [DecidableEq n] {g : Matrix n n K}

/-- The matrix `(g⁻¹)ᵀ * A * g⁻¹` of an alternating matrix `A`, as an isomorphism. -/
noncomputable def alternatingCongr (hg : IsUnit g) : alternating n K ≃ₗ[K] alternating n K :=
  have hg' := (isUnit_iff_isUnit_det g).1 hg
  have hmem : ∀ (h : Matrix n n K) (A : alternating n K), hᵀ * A.1 * h ∈ alternating n K :=
    fun h A => mem_alternating_iff_forall_dotProduct.2 fun x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
        dotProduct_comm, dotProduct_mulVec_self_of_mem_alternating A.2]
  { toFun := fun A => ⟨(g⁻¹)ᵀ * A.1 * g⁻¹, hmem _ A⟩
    invFun := fun A => ⟨gᵀ * A.1 * g, hmem _ A⟩
    map_add' := fun A B => Subtype.ext (by simp [mul_add, add_mul])
    map_smul' := fun c A => Subtype.ext (by simp)
    left_inv := fun A => Subtype.ext (by
      change gᵀ * ((g⁻¹)ᵀ * A.1 * g⁻¹) * g = A.1
      rw [Matrix.mul_assoc _ A.1, ← Matrix.mul_assoc gᵀ, ← transpose_mul, nonsing_inv_mul _ hg',
        transpose_one, one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hg', mul_one])
    right_inv := fun A => Subtype.ext (by
      change (g⁻¹)ᵀ * (gᵀ * A.1 * g) * g⁻¹ = A.1
      rw [Matrix.mul_assoc _ A.1, ← Matrix.mul_assoc (g⁻¹)ᵀ, ← transpose_mul, mul_nonsing_inv _ hg',
        transpose_one, one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hg', mul_one]) }

/-- `(g⁻¹)ᵀ * A * g⁻¹` takes `g *ᵥ x` to `(g⁻¹)ᵀ *ᵥ A *ᵥ x`. -/
theorem alternatingCongr_mulVec (hg : IsUnit g) (A : alternating n K) (x : n → K) :
    (alternatingCongr hg A).1 *ᵥ g *ᵥ x = (g⁻¹)ᵀ *ᵥ A.1 *ᵥ x := by
  change ((g⁻¹)ᵀ * A.1 * g⁻¹) *ᵥ g *ᵥ x = _
  rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det g).1 hg), mul_one,
    ← mulVec_mulVec]

/-- **An invertible matrix `g` does not change the projective motions**, up to isomorphism
(`lem:projective-body-motions-map`): those for the hinges `g (H e)` are `(g⁻¹)ᵀ * A a * g⁻¹`. -/
noncomputable def projectiveBodyMotionsMapEquiv (hg : IsUnit g) (G : Graph α β)
    (H : β → Submodule K (n → K)) :
    projectiveBodyMotions G H ≃ₗ[K] projectiveBodyMotions G fun e => (H e).map g.mulVecLin :=
  (LinearEquiv.piCongrRight fun _ => alternatingCongr hg).ofMemIff fun A => by
    refine forall₃_congr fun e a b => forall_congr' fun _ => ?_
    simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ => ?_
    change (alternatingCongr hg (A a)).1 *ᵥ g *ᵥ x = (alternatingCongr hg (A b)).1 *ᵥ g *ᵥ x ↔ _
    rw [alternatingCongr_mulVec, alternatingCongr_mulVec]
    exact (mulVec_injective_of_isUnit (isUnit_transpose_inv hg)).eq_iff

theorem finrank_map_mulVecLin (hg : IsUnit g) (H : Submodule K (n → K)) :
    finrank K (H.map g.mulVecLin) = finrank K H :=
  (Submodule.equivMapOfInjective _ (mulVec_injective_of_isUnit hg) H).finrank_eq.symm

end Linear

/-! ## Points of subspaces, on the sphere and in hyperbolic space -/

/-- **Vectors can be moved into `X`**: for finitely many nonzero vectors there is an invertible
matrix that takes each of them to a vector with a multiple in `X`. -/
def IsMovable (X : Set (Fin (d + 1) → K)) : Prop :=
  ∀ S : Set (Fin (d + 1) → K), S.Finite → 0 ∉ S →
    ∃ g : Matrix (Fin (d + 1)) (Fin (d + 1)) K, IsUnit g ∧ ∀ z ∈ S, ∃ c : K, c • g *ᵥ z ∈ X

/-- **Vectors can be moved to finite points of `K^d`**, for an infinite field `K`
(`lem:move-vectors`). -/
theorem isMovable_range_homogenize [Infinite K] :
    IsMovable (Set.range (homogenize : (Fin d → K) → Fin (d + 1) → K)) := fun S hS h0 => by
  have := hS.to_subtype
  obtain ⟨g, hg, h1⟩ := exists_isUnit_mulVec_last_ne_zero (y := fun z : S => z.1) fun z h =>
    h0 (by rw [← h]; exact z.2)
  refine ⟨g, hg, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_smul_homogenize (h1 ⟨z, hz⟩)
  exact ⟨((g *ᵥ z) (Fin.last d))⁻¹, x, (eq_inv_smul_iff₀ (h1 ⟨z, hz⟩)).2 hx.symm⟩

/-- Every nonzero vector has a multiple on the sphere. -/
theorem exists_smul_mem_unitSphere {z : Fin (d + 1) → ℝ} (hz : z ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ c • z ∈ unitSphere d := by
  have h0 : 0 < z ⬝ᵥ z :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h =>
      hz (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨(√(z ⬝ᵥ z))⁻¹, inv_ne_zero (Real.sqrt_pos.2 h0).ne', ?_⟩
  change _ ⬝ᵥ _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- Every vector `z` with `z ⬝ᵥ lorentz d *ᵥ z < 0` has a multiple in hyperbolic space. -/
theorem exists_smul_mem_hyperboloid {z : Fin (d + 1) → ℝ} (hz : z ⬝ᵥ lorentz d *ᵥ z < 0) :
    ∃ c : ℝ, c ≠ 0 ∧ c • z ∈ hyperboloid d := by
  have h1 : z (Fin.last d) ≠ 0 := fun h => by
    rw [dotProduct_lorentz, h, mul_zero, sub_zero] at hz
    exact hz.not_ge (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  obtain ⟨x, hx⟩ := exists_eq_smul_homogenize h1
  have h2 : x ⬝ᵥ x < 1 := by
    rw [hx, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      dotProduct_lorentz] at hz
    simpa [dotProduct] using neg_of_mul_neg_right hz (mul_self_nonneg _)
  obtain ⟨c, hc, h3⟩ := exists_smul_homogenize_mem_hyperboloid h2
  refine ⟨c * (z (Fin.last d))⁻¹, mul_ne_zero hc (inv_ne_zero h1), ?_⟩
  rwa [mul_smul, ← (eq_inv_smul_iff₀ h1).2 hx.symm]

/-- A subspace that contains a point of the sphere is spanned by its points on the sphere. In fact
it suffices that it is not zero (`lem:span-points`). -/
theorem span_unitSphere_inter (H : Submodule ℝ (Fin (d + 1) → ℝ)) :
    Submodule.span ℝ (unitSphere d ∩ H) = H := by
  refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) fun z hz => ?_
  rcases eq_or_ne z 0 with rfl | h0
  · exact zero_mem _
  obtain ⟨c, hc, h⟩ := exists_smul_mem_unitSphere h0
  exact (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span ⟨h, H.smul_mem c hz⟩)

/-- **A subspace that contains a point of hyperbolic space is spanned by such points**
(`lem:span-points`): if `x` is one and `z` is any vector of the subspace, then `x + ε • z` is a
multiple of one for small `ε`. -/
theorem span_hyperboloid_inter {H : Submodule ℝ (Fin (d + 1) → ℝ)}
    (hH : (hyperboloid d ∩ H).Nonempty) : Submodule.span ℝ (hyperboloid d ∩ H) = H := by
  refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) fun z hz => ?_
  obtain ⟨x, hx, hxH⟩ := hH
  -- `x + ε • z` is on the negative side of the cone for small `ε`
  have hcont : Continuous fun ε : ℝ => (x + ε • z) ⬝ᵥ lorentz d *ᵥ (x + ε • z) := by
    simp only [dotProduct_lorentz]
    fun_prop
  have h1 : ∀ᶠ ε in nhds (0 : ℝ), (x + ε • z) ⬝ᵥ lorentz d *ᵥ (x + ε • z) < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simp [hx.1])
  obtain ⟨ε, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  obtain ⟨c, hc, h4⟩ := exists_smul_mem_hyperboloid h2
  have h5 : x + ε • z ∈ Submodule.span ℝ (hyperboloid d ∩ H) := (Submodule.smul_mem_iff _ hc).1
    (Submodule.subset_span ⟨h4, H.smul_mem c (H.add_mem hxH (H.smul_mem ε hz))⟩)
  have h6 := Submodule.sub_mem _ h5 (Submodule.subset_span ⟨hx, hxH⟩)
  rw [add_sub_cancel_left] at h6
  exact (Submodule.smul_mem_iff _ h3).1 h6

/-- Every line has a point on the sphere (`lem:move-vectors-form`). -/
theorem isMovable_unitSphere : IsMovable (unitSphere d) := fun S _ h0 =>
  ⟨1, isUnit_one, fun z hz => by
    obtain ⟨c, -, h⟩ := exists_smul_mem_unitSphere (z := z) fun h => h0 (h ▸ hz)
    exact ⟨c, by rwa [one_mulVec]⟩⟩

/-- **Finitely many lines can be moved to lines with a point in hyperbolic space**
(`lem:move-vectors-form`): move them off the hyperplane at infinity, and multiply the last
coordinate by a large number. -/
theorem isMovable_hyperboloid : IsMovable (hyperboloid d) := fun S hS h0 => by
  obtain ⟨g, hg, h1⟩ := isMovable_range_homogenize S hS h0
  choose! c x hx using h1
  have := hS.to_subtype
  obtain ⟨t, ht, h2⟩ := exists_smul_dotProduct_lt_one fun z : S => x z
  -- the matrix `s` multiplies the first `d` coordinates by `t`
  set s : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (Fin.snoc (fun _ => t) 1)
  have hs : IsUnit s := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    intro i
    cases i using Fin.lastCases <;> simp [ht]
  have hsx : ∀ y : Fin d → ℝ, s *ᵥ homogenize y = homogenize (t • y) := fun y => by
    ext j
    cases j using Fin.lastCases <;> simp [s, mulVec_diagonal]
  refine ⟨s * g, hs.mul hg, fun z hz => ?_⟩
  obtain ⟨c', -, h3⟩ := exists_smul_homogenize_mem_hyperboloid (h2 ⟨z, hz⟩)
  refine ⟨c' * c z, ?_⟩
  rwa [mul_smul, ← mulVec_mulVec, ← mulVec_smul, ← hx z hz, hsx]

/-! ## Flats of `K^d` and subspaces of `K^(d+1)` -/

/-- **The flat of `K^d` of a subspace** `H` of `K^(d+1)`: the points `x` with `(x, 1) ∈ H`
(`lem:affine-part`). It is empty if `H` is at infinity. -/
def affinePart (H : Submodule K (Fin (d + 1) → K)) : AffineSubspace K (Fin d → K) where
  carrier := {x | homogenize x ∈ H}
  smul_vsub_vadd_mem' := fun c x y z hx hy hz => by
    have h : homogenize (c • (x -ᵥ y) +ᵥ z) = c • (homogenize x - homogenize y) + homogenize z := by
      ext i
      cases i using Fin.lastCases <;> simp
    change homogenize _ ∈ H
    rw [h]
    exact H.add_mem (H.smul_mem c (H.sub_mem hx hy)) hz

theorem mem_affinePart {H : Submodule K (Fin (d + 1) → K)} {x : Fin d → K} :
    x ∈ affinePart H ↔ homogenize x ∈ H := Iff.rfl

theorem affinePart_mono {H H' : Submodule K (Fin (d + 1) → K)} (h : H ≤ H') :
    affinePart H ≤ affinePart H' := fun _ hx => h hx

/-- **The vectors `(x, 1)` of a flat `ℓ` span a subspace of dimension one more**
(`lem:affine-part`): its vectors are `(u, 0) + t • (x₀, 1)`, with `u` in the direction of `ℓ`. -/
theorem finrank_homogenizeSpan {ℓ : AffineSubspace K (Fin d → K)}
    (hℓ : (ℓ : Set (Fin d → K)).Nonempty) :
    finrank K (homogenizeSpan ℓ) = finrank K ℓ.direction + 1 := by
  obtain ⟨x₀, h0⟩ := hℓ
  let f : (ℓ.direction × K) →ₗ[K] Fin (d + 1) → K :=
    { toFun := fun u => Fin.snoc (u.1.1 + u.2 • x₀) u.2
      map_add' := fun u v => by
        ext i
        cases i using Fin.lastCases <;> simp [add_mul, add_add_add_comm]
      map_smul' := fun c u => by
        ext i
        cases i using Fin.lastCases <;> simp [mul_add, mul_assoc] }
  have hinj : Function.Injective f := fun u v h => by
    obtain ⟨h1, h2⟩ := Fin.snoc_injective2 (α := fun _ => K) h
    rw [h2] at h1
    exact Prod.ext (Subtype.ext (add_right_cancel h1)) h2
  have hrange : LinearMap.range f = homogenizeSpan ℓ := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨u, hu⟩, t⟩, rfl⟩
      have h1 : u + x₀ ∈ ℓ := AffineSubspace.vadd_mem_of_mem_direction hu h0
      have h2 : f (⟨u, hu⟩, t) = homogenize (u + x₀) + (t - 1) • homogenize x₀ := by
        ext i
        cases i using Fin.lastCases <;> simp [f]
        ring
      rw [h2]
      exact add_mem (Submodule.subset_span ⟨_, h1, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h0, rfl⟩))
    · rw [homogenizeSpan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(⟨x - x₀, AffineSubspace.vsub_mem_direction hx h0⟩, 1), ?_⟩
      simp [f, homogenize]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_self]

/-- **A subspace that is not at infinity is spanned by the vectors `(x, 1)` in it**
(`lem:affine-part`). -/
theorem homogenizeSpan_affinePart {H : Submodule K (Fin (d + 1) → K)}
    (hH : (Set.range homogenize ∩ (H : Set (Fin (d + 1) → K))).Nonempty) :
    homogenizeSpan (affinePart H) = H := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hH
  have hx' : homogenize x ∈ homogenizeSpan (affinePart H) := Submodule.subset_span ⟨x, hx, rfl⟩
  have h1 : ∀ y ∈ H, y (Fin.last d) ≠ 0 → y ∈ homogenizeSpan (affinePart H) := fun y hy h0 => by
    obtain ⟨x, hx⟩ := exists_eq_smul_homogenize h0
    rw [hx] at hy ⊢
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x, (Submodule.smul_mem_iff _ h0).1 hy, rfl⟩)
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · by_cases h0 : y (Fin.last d) = 0
    · simpa using sub_mem (h1 (y + homogenize x) (add_mem hy hx) (by simp [h0])) hx'
    · exact h1 y hy h0

/-- **The points of a subspace that is not at infinity form a flat of the same codimension**
(`lem:affine-part`). -/
theorem IsFlatIn.isFlat_affinePart {H : Submodule K (Fin (d + 1) → K)}
    (hH : IsFlatIn (Set.range homogenize) k H) : IsFlat k (affinePart H) := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hH.1
  have h1 : (affinePart H : Set (Fin d → K)).Nonempty := ⟨x, hx⟩
  have h2 := finrank_homogenizeSpan h1
  rw [homogenizeSpan_affinePart hH.1] at h2
  have h3 := hH.2
  exact ⟨h1, by omega⟩

end CombinatorialRigidity.SpaceForms
