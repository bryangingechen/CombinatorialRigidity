/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.SpaceForms.Bodies
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Motions of bodies and hinges, by velocities (`sec:space-bodies-definitions`)

A framework of bodies and hinges on a multigraph `G` has a body at each vertex and a hinge at each
edge. Each body moves by a rigid motion of the whole space, and the two bodies of a hinge give the
same velocity to each point of the hinge:

* `bodyMotions G ℓ` (`def:body-motions`), in `K^d`: the hinge of `e` is an affine subspace `ℓ e`,
  and a motion is a family of rigid fields `v a` of `K^d`, one for each body, with `v a x = v b x`
  for each edge `e` with ends `a` and `b` and each point `x` of `ℓ e`;
* `bodyMotionsIn p X G H` (`def:body-motions-form`), in the geometry of a matrix `p`, with the
  points `X` (`Distance.lean`): the hinge of `e` consists of the points of `X` in a subspace `H e`,
  and the fields `v a` on `X` preserve `p` to first order. The sphere is `p = 1`,
  `X = unitSphere d`, and hyperbolic space is `p = lorentz d`, `X = hyperboloid d`.

A framework is rigid (`BodyRigid`, `BodyRigidIn`, `def:body-rigid`) if in every motion all bodies
move by the same field. This holds iff the space of motions has dimension at most `(d + 1).choose 2`
(`bodyRigid_iff_finrank_le`, `bodyRigidIn_iff_finrank_le`, `lem:body-rigid-finrank`).

**The reason for the theorems of this chapter** is that both spaces of motions are isomorphic to one
whose definition has no metric, `projectiveBodyMotions`:

* `bodyMotionsInEquiv` (`thm:body-motions-form`), if each `H e` is spanned by its points in `X`;
* `bodyMotionsEquiv` (`thm:body-motions-euclidean`), with `H e` the span of the vectors `(x, 1)` for
  `x` in `ℓ e` (`homogenizeSpan`).

At each body they are the isomorphisms of `Distance.lean` and `RigidFields.lean`, so they take the
constant families to the constant families.
-/

@[expose] public section

open Module Matrix
open scoped Graph

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {α β : Type*} {n : Type*} [Fintype n] {d m : ℕ} {G : Graph α β}

/-! ## The definitions -/

/-- **The motions of bodies and hinges in `K^d`** (`def:body-motions`). Each body `a` moves by a
rigid field `v a` of `K^d`. For each edge `e` of `G`, with ends `a` and `b`, the fields `v a` and
`v b` agree at the points of the hinge `ℓ e`. -/
def bodyMotions (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) :
    Submodule K (α → rigidFields K d) where
  carrier := {v | ∀ e a b, G.IsLink e a b → ∀ x ∈ ℓ e, (v a).1 x = (v b).1 x}
  zero_mem' := by simp
  add_mem' := fun hv hw e a b h x hx => congrArg₂ (· + ·) (hv e a b h x hx) (hw e a b h x hx)
  smul_mem' := fun c _ hv e a b h x hx => congrArg (c • ·) (hv e a b h x hx)

/-- **The motions of bodies and hinges in the geometry of `p`**, with the points `X`
(`def:body-motions-form`). Each body `a` moves by a field `v a` on `X` that preserves `p` to first
order. For each edge `e` of `G`, with ends `a` and `b`, the fields `v a` and `v b` agree at the
points of `X` in the subspace `H e`. -/
def bodyMotionsIn (p : Matrix n n K) (X : Set (n → K)) (G : Graph α β)
    (H : β → Submodule K (n → K)) : Submodule K (α → formFields p X) where
  carrier := {v | ∀ e a b, G.IsLink e a b → ∀ x : X, x.1 ∈ H e → (v a).1 x = (v b).1 x}
  zero_mem' := by simp
  add_mem' := fun hv hw e a b h x hx => congrArg₂ (· + ·) (hv e a b h x hx) (hw e a b h x hx)
  smul_mem' := fun c _ hv e a b h x hx => congrArg (c • ·) (hv e a b h x hx)

theorem mem_bodyMotions {ℓ : β → AffineSubspace K (Fin d → K)} {v : α → rigidFields K d} :
    v ∈ bodyMotions G ℓ ↔
      ∀ e a b, G.IsLink e a b → ∀ x ∈ ℓ e, (v a).1 x = (v b).1 x := Iff.rfl

theorem mem_bodyMotionsIn {p : Matrix n n K} {X : Set (n → K)} {H : β → Submodule K (n → K)}
    {v : α → formFields p X} : v ∈ bodyMotionsIn p X G H ↔
      ∀ e a b, G.IsLink e a b → ∀ x : X, x.1 ∈ H e → (v a).1 x = (v b).1 x := Iff.rfl

/-- **Rigid in `K^d`** (`def:body-rigid`): in every motion all bodies move by the same field. -/
def BodyRigid (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) : Prop :=
  ∀ v ∈ bodyMotions G ℓ, ∀ a b, v a = v b

/-- **Rigid in the geometry of `p`** (`def:body-rigid`): in every motion all bodies move by the same
field. -/
def BodyRigidIn (p : Matrix n n K) (X : Set (n → K)) (G : Graph α β)
    (H : β → Submodule K (n → K)) : Prop :=
  ∀ v ∈ bodyMotionsIn p X G H, ∀ a b, v a = v b

/-! ## Motions and projective motions -/

/-- **From projective motions to the geometry of `p`** (`thm:body-motions-form`): the
field of the body `a` is `x ↦ p⁻¹ *ᵥ A a *ᵥ x`. It is assumed that the points of `X` span, and that
each hinge is spanned by its points in `X`. -/
noncomputable def bodyMotionsInEquiv [DecidableEq n] {p : Matrix n n K} (hs : pᵀ = p)
    (hp : IsUnit p) {X : Set (n → K)} (hX : Submodule.span K X = ⊤) {H : β → Submodule K (n → K)}
    (hH : ∀ e ∈ E(G), Submodule.span K (X ∩ H e) = H e) :
    projectiveBodyMotions G H ≃ₗ[K] bodyMotionsIn p X G H :=
  (LinearEquiv.piCongrRight fun _ => formFieldsEquiv hs hp hX).ofMemIff fun A => by
    have hinj : Function.Injective (p⁻¹ *ᵥ ·) :=
      mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff).2 hp)
    have hv : ∀ a (x : X), (formFieldsEquiv hs hp hX (A a)).1 x = p⁻¹ *ᵥ (A a).1 *ᵥ x.1 :=
      fun a x => (mulVec_mulVec _ _ _).symm
    refine forall₃_congr fun e a b => forall_congr' fun hab => ?_
    constructor
    · intro h x hx
      rw [← hH e hab.edge_mem] at hx
      refine LinearMap.eqOn_span (f := (A a).1.mulVecLin) (g := (A b).1.mulVecLin) ?_ hx
      rintro y ⟨hy, hy'⟩
      exact hinj ((hv a ⟨y, hy⟩).symm.trans ((h ⟨y, hy⟩ hy').trans (hv b ⟨y, hy⟩)))
    · intro h x hx
      exact (hv a x).trans ((congrArg (p⁻¹ *ᵥ ·) (h _ hx)).trans (hv b x).symm)

/-- The span of the vectors `(x, 1)` for the points `x` of an affine subspace of `K^d`. -/
def homogenizeSpan (ℓ : AffineSubspace K (Fin d → K)) : Submodule K (Fin (d + 1) → K) :=
  Submodule.span K (homogenize '' (ℓ : Set (Fin d → K)))

/-- **From projective motions to `K^d`** (`thm:body-motions-euclidean`): `v a x` has the first `d`
coordinates of `A a *ᵥ (x, 1)`. If `v a x = v b x`, then `(A a - A b) *ᵥ (x, 1)` has only its last
coordinate, and this is its scalar product with `(x, 1)`, which is zero. -/
noncomputable def bodyMotionsEquiv (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) :
    projectiveBodyMotions G (fun e => homogenizeSpan (ℓ e)) ≃ₗ[K] bodyMotions G ℓ :=
  (LinearEquiv.piCongrRight fun _ => rigidFieldEquiv K d).ofMemIff fun A => by
    refine forall₃_congr fun e a b => forall_congr' fun _ => ?_
    constructor
    · intro h x hx
      refine LinearMap.eqOn_span (f := (A a).1.mulVecLin) (g := (A b).1.mulVecLin) ?_ hx
      rintro _ ⟨y, hy, rfl⟩
      have h1 : (rigidFieldEquiv K d (A a)).1 y = (rigidFieldEquiv K d (A b)).1 y := h y hy
      rw [mulVecLin_apply, mulVecLin_apply, ← snoc_rigidFieldEquiv, ← snoc_rigidFieldEquiv, h1]
    · intro h x hx
      exact funext fun i => congrFun (h _ (Submodule.subset_span ⟨x, hx, rfl⟩)) i.castSucc

theorem bodyMotionsInEquiv_apply [DecidableEq n] {p : Matrix n n K} (hs : pᵀ = p) (hp : IsUnit p)
    {X : Set (n → K)} (hX : Submodule.span K X = ⊤) {H : β → Submodule K (n → K)}
    (hH : ∀ e ∈ E(G), Submodule.span K (X ∩ H e) = H e) (A : projectiveBodyMotions G H) (a : α) :
    (bodyMotionsInEquiv hs hp hX hH A).1 a = formFieldsEquiv hs hp hX (A.1 a) := rfl

theorem bodyMotionsEquiv_apply (ℓ : β → AffineSubspace K (Fin d → K))
    (A : projectiveBodyMotions G fun e => homogenizeSpan (ℓ e)) (a : α) :
    (bodyMotionsEquiv G ℓ A).1 a = rigidFieldEquiv K d (A.1 a) := rfl

/-- The constant families correspond (`thm:body-motions-form`). -/
theorem bodyMotionsInEquiv_apply_eq_iff [DecidableEq n] {p : Matrix n n K} (hs : pᵀ = p)
    (hp : IsUnit p) {X : Set (n → K)} (hX : Submodule.span K X = ⊤) {H : β → Submodule K (n → K)}
    (hH : ∀ e ∈ E(G), Submodule.span K (X ∩ H e) = H e) (A : projectiveBodyMotions G H) (a b : α) :
    (bodyMotionsInEquiv hs hp hX hH A).1 a = (bodyMotionsInEquiv hs hp hX hH A).1 b ↔
      A.1 a = A.1 b := by
  simp only [bodyMotionsInEquiv_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The constant families correspond (`thm:body-motions-euclidean`). -/
theorem bodyMotionsEquiv_apply_eq_iff (ℓ : β → AffineSubspace K (Fin d → K))
    (A : projectiveBodyMotions G fun e => homogenizeSpan (ℓ e)) (a b : α) :
    (bodyMotionsEquiv G ℓ A).1 a = (bodyMotionsEquiv G ℓ A).1 b ↔ A.1 a = A.1 b := by
  simp only [bodyMotionsEquiv_apply, EmbeddingLike.apply_eq_iff_eq]

/-! ## Rigidity and the dimension -/

section Rigid

variable [Nonempty α] [Finite α]

/-- Let `S` be a space of families of vectors of `M` that contains the constant families. Its
dimension is at least that of `M`, with equality iff all families in `S` are constant. -/
private theorem finrank_le_and_forall_eq_iff {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {S : Submodule K (α → M)} (hS : ∀ x : M, (fun _ => x) ∈ S) :
    finrank K M ≤ finrank K S ∧
      ((∀ v ∈ S, ∀ a b, v a = v b) ↔ finrank K S ≤ finrank K M) := by
  let f : M →ₗ[K] S := (LinearMap.pi fun _ => LinearMap.id).codRestrict S hS
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hf : Function.Injective f := fun x y h => congrFun (congrArg Subtype.val h) a₀
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  refine ⟨h1, fun h => LinearMap.finrank_le_finrank_of_surjective (f := f) ?_, fun h v hv a b => ?_⟩
  · rintro ⟨v, hv⟩
    exact ⟨v a₀, Subtype.ext (funext fun a => h v hv a₀ a)⟩
  · obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm h1 h)).1 hf ⟨v, hv⟩
    have h2 : ∀ a, x = v a := congrFun (congrArg Subtype.val hx)
    rw [← h2, ← h2]

/-- **A framework in `K^d` is rigid iff its motions have dimension at most `(d + 1).choose 2`**
(`lem:body-rigid-finrank`). -/
theorem bodyRigid_iff_finrank_le (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) :
    BodyRigid G ℓ ↔ finrank K (bodyMotions G ℓ) ≤ (d + 1).choose 2 := by
  rw [← finrank_rigidFields (K := K)]
  exact (finrank_le_and_forall_eq_iff fun _ _ _ _ _ _ _ => rfl).2

/-- The motions of a framework in `K^d` have dimension at least `(d + 1).choose 2`
(`lem:body-rigid-finrank`). -/
theorem choose_two_le_finrank_bodyMotions (G : Graph α β) (ℓ : β → AffineSubspace K (Fin d → K)) :
    (d + 1).choose 2 ≤ finrank K (bodyMotions G ℓ) := by
  rw [← finrank_rigidFields (K := K)]
  exact (finrank_le_and_forall_eq_iff fun _ _ _ _ _ _ _ => rfl).1

variable {p : Matrix (Fin m) (Fin m) K} {X : Set (Fin m → K)}

/-- **A framework in the geometry of `p` is rigid iff its motions have dimension at most
`m.choose 2`** (`lem:body-rigid-finrank`, for `m = d + 1`). -/
theorem bodyRigidIn_iff_finrank_le (hs : pᵀ = p) (hp : IsUnit p) (hX : Submodule.span K X = ⊤)
    (G : Graph α β) (H : β → Submodule K (Fin m → K)) :
    BodyRigidIn p X G H ↔ finrank K (bodyMotionsIn p X G H) ≤ m.choose 2 := by
  have := Module.Finite.equiv (formFieldsEquiv hs hp hX)
  rw [← finrank_formFields hs hp hX]
  exact (finrank_le_and_forall_eq_iff fun _ _ _ _ _ _ _ => rfl).2

/-- The motions of a framework in the geometry of `p` have dimension at least `m.choose 2`
(`lem:body-rigid-finrank`, for `m = d + 1`). -/
theorem choose_two_le_finrank_bodyMotionsIn (hs : pᵀ = p) (hp : IsUnit p)
    (hX : Submodule.span K X = ⊤) (G : Graph α β) (H : β → Submodule K (Fin m → K)) :
    m.choose 2 ≤ finrank K (bodyMotionsIn p X G H) := by
  have := Module.Finite.equiv (formFieldsEquiv hs hp hX)
  rw [← finrank_formFields hs hp hX]
  exact (finrank_le_and_forall_eq_iff fun _ _ _ _ _ _ _ => rfl).1

end Rigid

end CombinatorialRigidity.SpaceForms
