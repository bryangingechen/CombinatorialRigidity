/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.GenericLift.HingeGeneric
public import CombinatorialRigidity.Molecular.MeetHyperplanes

/-!
# An invertible linear map of the normals keeps the rank, at every grade

`lem:pencil-rank-collineation` (`blueprint/src/chapter/pencil-lifting.tex`,
`sec:pencil-lifted-linear-maps`), at the grade `k` of the screw space `ScrewSpace K k`, in dimension
`d = k + 1`, as the directory `Pencil/EveryDimension/` states its results.
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv`
(`Lifted/Configuration.lean`) states the lemma at `k = 2`, as this file's lemma.

The hinge `panelSupportExtensor x y` is the complement isomorphism `*` of the join `x ∨ y`, and
`⋀² g` takes `x ∨ y` to `g x ∨ g y`. So for an invertible linear map `g` of `K^(k+2)`, the one
automorphism `* ∘ ⋀² g ∘ *⁻¹` of the screw space carries every hinge of a panel-hinge framework to
the hinge at the images of its normals, and it keeps the rank
(`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`).

## Main results

* `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv_grade`:
  `lem:pencil-rank-collineation`.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {k : ℕ}
variable {α β : Type*}

/-- **An invertible linear map of the normals preserves the rank, at every grade**
(`lem:pencil-rank-collineation`): if the panel normals `p'` are the images of `p` under one
invertible linear map `g` of `K^(k+2)` at every body of `G`, the panel-hinge frameworks with normals
`p` and with normals `p'` have the same row rank. The automorphism `M = * ∘ ⋀² g ∘ *⁻¹` of the screw
space takes the hinge at the normals `x` and `y` to the hinge at `g x` and `g y`
(`exteriorPower_map_normalsJoin`), so it takes the hinge at every link of the first framework to
that of the second, and an automorphism keeps the rank
(`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`). The form at `k = 2` is
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv`. -/
theorem PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv_grade
    {G : Graph α β} {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends)
    (g : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K)) {p p' : α → Fin (k + 2) → K}
    (hp : ∀ w ∈ V(G), p' w = g (p w)) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := k) G ends
        (fun x => p' x.1 x.2)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := k) G ends
        (fun x => p x.1 x.2)).toBodyHinge.rigidityRows) := by
  let star := complementIso (K := K) (k := k) (j := 2) (by omega)
  let M : ScrewSpace K k ≃ₗ[K] ScrewSpace K k := star.symm ≪≫ₗ
    LinearEquiv.ofInjectiveEndo (exteriorPower.map 2 g.toLinearMap)
      (exteriorPower.map_injective_field g.injective) ≪≫ₗ star
  have hM (x y : Fin (k + 2) → K) :
      M (panelSupportExtensor x y) = panelSupportExtensor (g x) (g y) := by
    change star (exteriorPower.map 2 g.toLinearMap (star.symm (star (normalsJoin x y)))) = _
    rw [LinearEquiv.symm_apply_apply, exteriorPower_map_normalsJoin]
    rfl
  have hspan : Submodule.span K (PanelHingeFramework.ofNormals (k := k) G ends
        (fun x => p' x.1 x.2)).toBodyHinge.rigidityRows
      = Submodule.span K ((PanelHingeFramework.ofNormals (k := k) G ends
        (fun x => p x.1 x.2)).toBodyHinge.mapExtensor M).rigidityRows :=
    span_rigidityRows_eq_of_supportExtensor_agree _ _ rfl fun e u v he => by
      have h0 := hends.isLink he
      simp only [BodyHingeFramework.mapExtensor_supportExtensor,
        PanelHingeFramework.toBodyHinge_supportExtensor, PanelHingeFramework.ofNormals_normal,
        PanelHingeFramework.ofNormals_ends, hp _ h0.left_mem, hp _ h0.right_mem, hM]
  rw [hspan, BodyHingeFramework.finrank_span_rigidityRows_mapExtensor]

end CombinatorialRigidity.Molecular
