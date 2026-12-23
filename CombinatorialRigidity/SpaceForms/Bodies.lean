/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.SpaceForms.Joints
public import CombinatorialRigidity.SpaceForms.Screws

/-!
# Motions of bodies without a metric (`sec:space-bodies-projective`)

A framework of bodies and hinges on a multigraph `G` has a body at each vertex and a hinge at each
edge `e`, here a subspace `H e` of `K^n`. Its *projective motions* (`projectiveBodyMotions`,
`def:projective-body-motions`) are the families of alternating matrices `A a`, one for each body,
that agree on the hinges: `A a *ᵥ x = A b *ᵥ x` for each edge `e` with ends `a` and `b` and all
`x ∈ H e`. No metric occurs. `BodyVelocities.lean` shows that the motions in every geometry are
isomorphic to these.

Here we compare them with the library's frameworks, whose motions are families of screws:
`screwMotionsEquiv` (`thm:screw-motions-equiv`) is an isomorphism from the infinitesimal motions of
a `BodyHingeFramework` with nonzero extensors `C e` to the projective motions for the hinges `H e`
that are the kernels of the matrices of the `C e` (`hingeSpace`).
-/

@[expose] public section

open Module Matrix
open scoped Graph

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {α β : Type*} {n : Type*} [Fintype n] {k : ℕ}

/-- **The projective motions** of bodies and hinges (`def:projective-body-motions`): alternating
matrices `A a`, one for each body `a`, such that `A a` and `A b` agree on the subspace `H e` for
each edge `e` with ends `a` and `b`. No metric occurs. -/
def projectiveBodyMotions (G : Graph α β) (H : β → Submodule K (n → K)) :
    Submodule K (α → alternating n K) where
  carrier := {A | ∀ e a b, G.IsLink e a b → ∀ x ∈ H e, (A a).1 *ᵥ x = (A b).1 *ᵥ x}
  zero_mem' := by simp
  add_mem' := fun hA hB e a b h x hx => by
    simp only [Pi.add_apply, Submodule.coe_add, add_mulVec, hA e a b h x hx, hB e a b h x hx]
  smul_mem' := fun c A hA e a b h x hx => by
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_mulVec, hA e a b h x hx]

theorem mem_projectiveBodyMotions {G : Graph α β} {H : β → Submodule K (n → K)}
    {A : α → alternating n K} : A ∈ projectiveBodyMotions G H ↔
      ∀ e a b, G.IsLink e a b → ∀ x ∈ H e, (A a).1 *ᵥ x = (A b).1 *ᵥ x := Iff.rfl

/-- The projective motions depend on the hinges at the edges of `G` only. -/
theorem projectiveBodyMotions_congr {G : Graph α β} {H H' : β → Submodule K (n → K)}
    (h : ∀ e ∈ E(G), H e = H' e) : projectiveBodyMotions G H = projectiveBodyMotions G H' := by
  ext A
  refine forall₃_congr fun e a b => forall_congr' fun hab => ?_
  rw [h e hab.edge_mem]

/-- **The hinge of an extensor** `C`: the kernel of its matrix. For the extensor of independent
vectors it is their span (`hingeSpace_extensorScrew`). -/
noncomputable def hingeSpace (C : ScrewSpace K k) : Submodule K (Fin (k + 2) → K) :=
  LinearMap.ker (screwMatrix K k C).1.mulVecLin

theorem hingeSpace_extensorScrew {z : Fin k → Fin (k + 2) → K} (hz : LinearIndependent K z) :
    hingeSpace (extensorScrew z) = Submodule.span K (Set.range z) :=
  ker_screwMatrix_extensorScrew hz

/-- A nonzero screw that is the extensor of the vectors `z i` comes from independent vectors. -/
theorem linearIndependent_of_val_eq_extensor {C : ScrewSpace K k} (hC : C ≠ 0)
    {z : Fin k → Fin (k + 2) → K} (h : C.val = extensor z) :
    LinearIndependent K z ∧ C = extensorScrew z := by
  have h1 : C = extensorScrew z := ScrewSpace.ext h
  refine ⟨(extensor_ne_zero_iff_linearIndependent z).1 fun h0 => hC (ScrewSpace.ext ?_), h1⟩
  rw [h, h0, ScrewSpace.val_zero]

/-- The hinge of a nonzero extensor `C = z 0 ∨ ⋯ ∨ z (k - 1)` is the span of the `z i`. -/
theorem hingeSpace_eq_span {C : ScrewSpace K k} (hC : C ≠ 0) {z : Fin k → Fin (k + 2) → K}
    (h : C.val = extensor z) : hingeSpace C = Submodule.span K (Set.range z) := by
  obtain ⟨hz, rfl⟩ := linearIndependent_of_val_eq_extensor hC h
  exact hingeSpace_extensorScrew hz

/-- **The motions of the library's body-hinge frameworks** (`thm:screw-motions-equiv`): if the
extensor `C e` of each edge is not zero, the matrices of the screws of the bodies give an
isomorphism from the infinitesimal motions to the projective motions for the hinges
`hingeSpace (C e)`. -/
noncomputable def screwMotionsEquiv (F : BodyHingeFramework K k α β)
    (hF : ∀ e ∈ E(F.graph), F.supportExtensor e ≠ 0 ∧
      ∃ z : Fin k → _, (F.supportExtensor e).val = extensor z) :
    F.infinitesimalMotions ≃ₗ[K]
      projectiveBodyMotions F.graph fun e => hingeSpace (F.supportExtensor e) :=
  (LinearEquiv.piCongrRight fun _ => screwMatrixEquiv K k).ofMemIff fun S => by
    refine forall₃_congr fun e a b => forall_congr' fun hab => ?_
    obtain ⟨h0, z, h⟩ := hF e hab.edge_mem
    obtain ⟨hz, h1⟩ := linearIndependent_of_val_eq_extensor h0 h
    have h2 := screwMatrix_mulVec_eq_zero_iff hz (S a - S b)
    rw [← hingeSpace_extensorScrew hz, ← h1] at h2
    refine Iff.trans (forall₂_congr fun x _ => ?_) h2
    rw [map_sub, ← sub_eq_zero, ← sub_mulVec]
    rfl

@[simp]
theorem screwMotionsEquiv_apply (F : BodyHingeFramework K k α β)
    (hF : ∀ e ∈ E(F.graph), F.supportExtensor e ≠ 0 ∧
      ∃ z : Fin k → _, (F.supportExtensor e).val = extensor z)
    (S : F.infinitesimalMotions) (a : α) :
    (screwMotionsEquiv F hF S).1 a = screwMatrix K k (S.1 a) := rfl

end CombinatorialRigidity.SpaceForms
