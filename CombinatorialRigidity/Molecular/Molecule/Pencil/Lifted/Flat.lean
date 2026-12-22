/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.Configuration
public import CombinatorialRigidity.Molecular.AlgebraicInduction.DeficiencyBound

/-!
# The lifting planes and the flat coordinates

The lemmas of `blueprint/src/chapter/pencil-lifting.tex` on the lifting planes, in its subsection
on the flat lifted picture, and the joins of two points in flat coordinates that the open-ear steps
at one and two interior bodies use (`lem:pencil-join-coordinates`, `sec:pencil-chain-one-two`). The
lifting planes `F(q)` (`Graph.liftingPlanes`) are the families of affine functions `h_v` on `K²`
such that across every link `h_u − h_v` vanishes at the picture points of both ends, and evaluating
`h_w` at `q_w` maps them onto the lifting space `L(q)` (`lem:pencil-lifting-planes-dim`). `F(q)` is
also the motion space of the panel-hinge framework in the plane with normals `(x_v, y_v, 1)`
(`lem:pencil-lifting-planes-motions`), whose rank is therefore `3|V(G)| − dim L(q)`, and whose
partition bound gives `dim L(q) ≥ 3 + def₂(G)` (`lem:pencil-lifting-space-deficiency`).

The flat rank reads the rank of a flat configuration `(q, 0)`, with all heights zero, off this
plane framework: in every dimension in `EveryDimension/Flat.lean` (`thm:pencil-flat-rank`), and in
dimension three, with its corollaries, in `Lifted/FlatRank.lean` (pinned there too).
The flat split (`lem:pencil-flat-split`, `EveryDimension/GluedEnds.lean`) reads the motions of a
flat configuration as lifting planes. Families range over all of `α`, unconstrained off `V(G)`: each
body off `V(G)` adds `3` to `dim F(q)` and to the dimension of the motions of the plane framework,
and these terms cancel in its rank (`fmlnote:pencil-lifting-space`).

The flat coordinates (`flatScrewEquiv`) are a linear isomorphism `S ↦ (σ S, π S)` of the screw
space of `K⁴` onto `K³ × K³` (`lem:pencil-join-coordinates`), which reads the components of `S` in
the splitting `Λ²K⁴ = W′ ⊕ W_Π`, where `W_Π` is spanned by the lines of the plane `z = 0` and `W′`
by the products `e_i ∧ e_z`. The coordinates `σ` and `π` are alternating forms on `K⁴`, lifted to
the screw space along `exteriorPower.alternatingMapLinearEquiv` as in `Molecule/ScrewVelocity.lean`,
over every field, so no basis of the screw space is chosen; `flatScrewEquiv` is surjective by an
explicit right inverse, and both sides have dimension `6`.

The second part of the file writes the join `p ∧ p'` of two points of `K⁴` in flat coordinates, as
`(p_z p̄′ − p′_z p̄, p̄ × p̄′)` with `p̄ = (p_x, p_y, p_w)` (`lem:pencil-join-coordinates`), gives
the algebra of the join (it is alternating and bilinear), and gives the flat coordinates of a join
as one vector on `Fin 3 ⊕ Fin 3`. The explicit closed polygons (`lem:pencil-four-polygons`)
and the open-ear steps (`sec:pencil-chain-one-two`) use them. The extensions across a one-body ear
and a pendant triangle, and the triangle on three bodies (`sec:pencil-smaller-graphs`,
`sec:pencil-degree-two-body`), use the incidences of a join: at independent points it is nonzero, it
lies in every panel that holds both points, and it passes through both.

## Main definitions

* `Graph.liftingPlanes`: the lifting planes `F(q)` (`def:pencil-lifting-planes`).
* `screwOneEquiv`: the screw space of the plane, `ScrewSpace K 1 ≃ K³`.
* `flatSigma`, `flatPi` and `flatScrewEquiv`: the coordinates `σ` and `π`, and the flat
  coordinates `ScrewSpace K 2 ≃ K³ × K³`, `S ↦ (σ S, π S)`.
* `pointJoin`: the join `p ∧ p'` of two points of `K⁴`, as a screw.
* `flatCoords`: the flat coordinates as one vector on `Fin 3 ⊕ Fin 3`.

## Main results

* `Graph.finrank_liftingPlanes`: `lem:pencil-lifting-planes-dim`, with the bodies off `V(G)`:
  `dim F(q) = 3|V(G)ᶜ| + dim L(q)` at an admissible picture.
* `Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint` and
  `Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint`:
  `lem:pencil-lifting-planes-motions`.
* `Graph.three_add_deficiency_le_finrank_liftingSpace`: `lem:pencil-lifting-space-deficiency`.
* `flatScrewEquiv`, `pointJoin`, `flatScrewEquiv_pointJoin` and
  `linearIndependent_pointJoin_of_flat`: `lem:pencil-join-coordinates`.
* `pointJoin_swap`, `pointJoin_self`, `pointJoin_add_smul_left`, `pointJoin_zero_left`,
  `pointJoin_add_left`, `pointJoin_smul_left`, `pointJoin_sub_left`, `pointJoin_add_right`,
  `pointJoin_smul_right` and `pointJoin_sub_right`: the join is alternating and bilinear.
* `linearIndependent_pencilConfigPoint_triple`: three configuration points over independent picture
  points are independent, at every height.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The lifting planes `F(q)` -/

/-- **A vector lies on the line spanned by `a ×₃ b` exactly when it is orthogonal to `a` and `b`**
(a step of `lem:pencil-flat-split` and `lem:pencil-lifting-planes-motions`), for independent
`a, b ∈ K³`. The forward direction is `a ⬝ (a ×₃ b) = b ⬝ (a ×₃ b) = 0`. For the reverse,
`(a ×₃ b) ×₃ x = (a ⬝ x) b − (b ⬝ x) a = 0` with `a ×₃ b ≠ 0`, so `x` is a multiple of `a ×₃ b`. -/
theorem mem_span_crossProduct_iff {a b x : Fin 3 → K} (hab : LinearIndependent K ![a, b]) :
    x ∈ Submodule.span K {crossProduct a b} ↔ x ⬝ᵥ a = 0 ∧ x ⬝ᵥ b = 0 := by
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_dotProduct, smul_dotProduct, dotProduct_comm, dot_self_cross, dotProduct_comm,
      dot_cross_self, smul_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    have hc : crossProduct a b ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hab
    have hdep : ¬ LinearIndependent K ![crossProduct a b, x] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not, cross_cross_eq_smul_sub_smul,
        dotProduct_comm a x, dotProduct_comm b x, ha, hb, zero_smul, zero_smul, sub_zero]
    rw [LinearIndependent.pair_iff' hc] at hdep
    push Not at hdep
    obtain ⟨t, ht⟩ := hdep
    exact Submodule.mem_span_singleton.mpr ⟨t, ht⟩

/-- **The lifting planes `F(q)`** (`def:pencil-lifting-planes`): the families `h : α → K³`, each
`h_v` read as the affine function `(x, y) ↦ h_v ⬝ (x, y, 1)` on `K²`, such that across every link
the difference `h_u − h_v` vanishes at the picture points of both ends. The families are
unconstrained off `V(G)`, like every motion space, so each body off `V(G)` adds `3` to the dimension
(`Graph.finrank_liftingPlanes`, `fmlnote:pencil-lifting-space`). Up to the sign of the plane
coefficients `F(q)` is the space of the planes of the scenes of `S_G` over `q`, the motions of the
plane framework `P_q`, Whiteley's reduced plate framework of `S_G` (Whiteley 1984, §4.1 and
Proposition 4.1; `lem:pencil-lifting-planes-motions`). -/
def _root_.Graph.liftingPlanes (G : Graph α β) (q : α × Fin 2 → K) :
    Submodule K (α → Fin 3 → K) where
  carrier := {h | ∀ e u v, G.IsLink e u v →
    (h u - h v) ⬝ᵥ pencilPicturePoint q u = 0 ∧ (h u - h v) ⬝ᵥ pencilPicturePoint q v = 0}
  zero_mem' := fun _ _ _ _ => by simp
  add_mem' := by
    rintro h₁ h₂ hh₁ hh₂ e u v he
    obtain ⟨a₁, b₁⟩ := hh₁ e u v he
    obtain ⟨a₂, b₂⟩ := hh₂ e u v he
    simp only [Pi.add_apply, add_sub_add_comm, add_dotProduct, a₁, a₂, b₁, b₂, add_zero, and_self]
  smul_mem' := by
    rintro c h hh e u v he
    obtain ⟨a, b⟩ := hh e u v he
    simp only [Pi.smul_apply, ← smul_sub, smul_dotProduct, a, b, smul_zero, and_self]

open Classical in
/-- **The evaluation `Φ`** (a step of `lem:pencil-lifting-planes-dim`, the map of its proof): a
family `h` goes to the height `w ↦ h_w(q_w)` on `V(G)`, zero off `V(G)`. -/
noncomputable def _root_.Graph.liftingPlanesEval (G : Graph α β) (q : α × Fin 2 → K) :
    (α → Fin 3 → K) →ₗ[K] (α → K) where
  toFun h w := if w ∈ V(G) then h w ⬝ᵥ pencilPicturePoint q w else 0
  map_add' h₁ h₂ := by funext w; by_cases hw : w ∈ V(G) <;> simp [hw, add_dotProduct]
  map_smul' c h := by funext w; by_cases hw : w ∈ V(G) <;> simp [hw, smul_dotProduct]

/-- **`Φ` maps the lifting planes into the lifting space** (a step of
`lem:pencil-lifting-planes-dim`): `Φ h` vanishes off `V(G)`, and for a neighbour `w` of `v`,
`h_w(q_w) = h_v(q_w)`, so on the closed neighbourhood of `v` the height `Φ h` agrees with the affine
function `h_v`. -/
theorem _root_.Graph.liftingPlanesEval_mem_liftingSpace {G : Graph α β} {q : α × Fin 2 → K}
    {h : α → Fin 3 → K} (hh : h ∈ G.liftingPlanes q) :
    G.liftingPlanesEval q h ∈ G.liftingSpace q := by
  refine ⟨fun w hw => by simp [Graph.liftingPlanesEval, hw], fun v hv => ⟨h v, fun w hw => ?_⟩⟩
  rcases hw with rfl | ⟨e, he⟩
  · simp [Graph.liftingPlanesEval, hv]
  · have := (hh e w v he.symm).1
    rw [sub_dotProduct, sub_eq_zero] at this
    simpa [Graph.liftingPlanesEval, he.right_mem] using this

/-- **`dim F(q) = 3|V(G)ᶜ| + dim L(q)` at an admissible picture** (`lem:pencil-lifting-planes-dim`,
with the bodies off `V(G)` counted, `fmlnote:pencil-lifting-space`). `Φ` maps `F(q)` onto `L(q)`:
for `z ∈ L(q)`, the affine functions that agree with `z` on the closed neighbourhoods form a family
in `F(q)`, since both ends of a link lie in both closed neighbourhoods. Its kernel is the families
that vanish on `V(G)`: at a body `v`, `h_v` vanishes at the three non-collinear picture points that
admissibility gives in the closed neighbourhood of `v`. Rank–nullity finishes. -/
theorem _root_.Graph.finrank_liftingPlanes [Finite α] {G : Graph α β} {q : α × Fin 2 → K}
    (hq : G.IsAdmissiblePicture q) :
    Module.finrank K (G.liftingPlanes q) =
      3 * V(G)ᶜ.ncard + Module.finrank K (G.liftingSpace q) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  set T := (G.liftingPlanesEval q).domRestrict (G.liftingPlanes q) with hT
  -- the range of `Φ` on `F(q)` is `L(q)`
  have hrange : LinearMap.range T = G.liftingSpace q := by
    refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨h, hh⟩, rfl⟩
      exact G.liftingPlanesEval_mem_liftingSpace hh
    obtain ⟨hs, ha⟩ := hz
    choose! c hc using ha
    refine ⟨⟨fun v => if v ∈ V(G) then c v else 0, fun e u v he => ?_⟩, ?_⟩
    · simp only [he.left_mem, he.right_mem, ↓reduceIte, sub_dotProduct]
      rw [← hc u he.left_mem u (Or.inl rfl), ← hc v he.right_mem u (Or.inr ⟨e, he.symm⟩),
        ← hc u he.left_mem v (Or.inr ⟨e, he⟩), ← hc v he.right_mem v (Or.inl rfl), sub_self,
        sub_self]
      exact ⟨rfl, rfl⟩
    · funext w
      by_cases hw : w ∈ V(G)
      · simp [hT, Graph.liftingPlanesEval, hw, ← hc w hw w (Or.inl rfl)]
      · simp [hT, Graph.liftingPlanesEval, hw, hs w hw]
  -- the kernel is the families vanishing on `V(G)`, of dimension `3|V(G)ᶜ|`
  set W : Submodule K (α → Fin 3 → K) :=
    LinearMap.ker (LinearMap.funLeft K (Fin 3 → K) (Subtype.val : V(G) → α)) with hW
  have hker : (LinearMap.ker T).map (G.liftingPlanes q).subtype = W := by
    ext h
    simp only [Submodule.mem_map, LinearMap.mem_ker, hW, Submodule.subtype_apply]
    constructor
    · rintro ⟨⟨h, hh⟩, hT0, rfl⟩
      funext ⟨v, hv⟩
      obtain ⟨t, ht, hli⟩ := hq.2 v hv
      -- `h_v` vanishes at the three picture points of the admissible triple at `v`
      refine hli.eq_zero_of_forall_dotProduct_eq_zero fun i => ?_
      have htV : t i ∈ V(G) := by
        rcases ht i with h' | ⟨e, he⟩
        · exact h' ▸ hv
        · exact he.right_mem
      have h0 : h (t i) ⬝ᵥ pencilPicturePoint q (t i) = 0 := by
        simpa [hT, Graph.liftingPlanesEval, htV] using congr_fun hT0 (t i)
      rcases ht i with h' | ⟨e, he⟩
      · rw [h'] at h0 ⊢; assumption
      · have := (hh e v (t i) he).2
        rwa [sub_dotProduct, h0, sub_zero] at this
    · intro h0
      have hvan : ∀ v ∈ V(G), h v = 0 := fun v hv => congr_fun h0 ⟨v, hv⟩
      refine ⟨⟨h, fun e u v he => ?_⟩, ?_, rfl⟩
      · simp [hvan u he.left_mem, hvan v he.right_mem]
      · funext w
        by_cases hw : w ∈ V(G)
        · simp [hT, Graph.liftingPlanesEval, hw, hvan w hw]
        · simp [hT, Graph.liftingPlanesEval, hw]
  have hkerdim : Module.finrank K (LinearMap.ker T) = 3 * V(G)ᶜ.ncard := by
    rw [← Submodule.finrank_map_subtype_eq, hker]
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.funLeft K (Fin 3 → K) (Subtype.val : V(G) → α))
    rw [LinearMap.range_eq_top.mpr (LinearMap.funLeft_surjective_of_injective K (Fin 3 → K)
      (Subtype.val : V(G) → α) Subtype.val_injective), finrank_top] at hrn
    have h1 : Module.finrank K (↥V(G) → Fin 3 → K) = V(G).ncard * 3 := by
      rw [Module.finrank_pi_fintype]; simp [Set.ncard_eq_toFinset_card']
    have h2 : Module.finrank K (α → Fin 3 → K) = Fintype.card α * 3 := by
      rw [Module.finrank_pi_fintype]; simp
    rw [h1, h2, ← Nat.card_eq_fintype_card,
      ← Set.ncard_add_ncard_compl V(G) (Set.toFinite _) (Set.toFinite _)] at hrn
    linarith
  have := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, hkerdim] at this
  omega

/-! ## In the plane: the lifting planes are the motions of a panel-hinge framework -/

/-- **The screw space of the plane is `K³`** (a step of `lem:pencil-lifting-planes-motions`):
`ScrewSpace K 1 = ⋀¹K³ ≃ K³`, by `ScrewSpace.equivExteriorPower` and `exteriorPower.oneEquiv`. -/
noncomputable def screwOneEquiv : ScrewSpace K 1 ≃ₗ[K] (Fin 3 → K) :=
  (ScrewSpace.equivExteriorPower K 1).trans (exteriorPower.oneEquiv K (Fin 3 → K))

/-- `screwOneEquiv` reads a one-point extensor as its point. -/
theorem screwOneEquiv_mk_extensor (p : Fin 1 → Fin 3 → K) :
    screwOneEquiv (ScrewSpace.mk (extensor p) (extensor_mem_exteriorPower p)) = p 0 := by
  have h : ScrewSpace.equivExteriorPower K 1 (ScrewSpace.mk (extensor p)
      (extensor_mem_exteriorPower p)) = exteriorPower.ιMulti K 1 p := by
    apply Subtype.ext
    simp only [ScrewSpace.mk, ScrewSpace_def]
    rfl
  rw [screwOneEquiv, LinearEquiv.trans_apply, h, exteriorPower.oneEquiv_ιMulti]

/-- **The hinge condition in the plane, in `K³` coordinates** (a step of
`lem:pencil-lifting-planes-motions`): for independent normals `n₁, n₂`, a screw lies on the span of
their meet exactly when its coordinate vector is orthogonal to both. The meet is the extensor of one
vector orthogonal to both normals (`exists_extensor_eq_panelSupportExtensor_gen`), nonzero, hence a
nonzero multiple of `n₁ ×₃ n₂` (`mem_span_crossProduct_iff`). -/
theorem mem_span_panelSupportExtensor_one_iff {n₁ n₂ : Fin 3 → K}
    (hn : LinearIndependent K ![n₁, n₂]) (D : ScrewSpace K 1) :
    D ∈ Submodule.span K {panelSupportExtensor (k := 1) n₁ n₂} ↔
      screwOneEquiv D ⬝ᵥ n₁ = 0 ∧ screwOneEquiv D ⬝ᵥ n₂ = 0 := by
  obtain ⟨p, hp, hperp⟩ := exists_extensor_eq_panelSupportExtensor_gen (k := 1) hn
  have hτC : screwOneEquiv (panelSupportExtensor (k := 1) n₁ n₂) = p 0 := by
    rw [show panelSupportExtensor (k := 1) n₁ n₂ =
        ScrewSpace.mk (extensor p) (extensor_mem_exteriorPower p) from ScrewSpace.ext hp,
      screwOneEquiv_mk_extensor]
  have hne : p 0 ≠ 0 := by
    rw [← hτC]
    exact (LinearEquiv.map_ne_zero_iff _).mpr ((panelSupportExtensor_ne_zero_iff _ _).mpr hn)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ((mem_span_crossProduct_iff hn).mpr (hperp 0))
  have hs0 : s ≠ 0 := by rintro rfl; rw [zero_smul] at hs; exact hne hs.symm
  rw [← mem_span_crossProduct_iff hn]
  constructor
  · intro hD
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hD
    rw [map_smul, hτC, ← hs, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hD
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hD
    refine Submodule.mem_span_singleton.mpr ⟨t * s⁻¹, screwOneEquiv.injective ?_⟩
    rw [map_smul, hτC, ← hs, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one, ht]

/-- **The lifting planes are the motions of the plane framework with normals `(x_v, y_v, 1)`**
(`lem:pencil-lifting-planes-motions`): over an admissible picture, `screwOneEquiv` at every body is
a linear equivalence from the motion space of the panel-hinge framework in the plane with normals
`(x_v, y_v, 1)` onto `F(q)`, by `mem_span_panelSupportExtensor_one_iff` at each link, as adjacent
picture points are independent (`linearIndependent_pencilPicturePoint_pair`). -/
theorem _root_.Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends) :
    Module.finrank K (PanelHingeFramework.ofNormals (k := 1) G ends
      (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge.infinitesimalMotions
      = Module.finrank K (G.liftingPlanes q) := by
  set F := (PanelHingeFramework.ofNormals (k := 1) G ends
      (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge
  have hlink : ∀ (S : α → ScrewSpace K 1) e u v, G.IsLink e u v →
      (S u - S v ∈ Submodule.span K {F.supportExtensor e} ↔
        (screwOneEquiv (S u) - screwOneEquiv (S v)) ⬝ᵥ pencilPicturePoint q u = 0 ∧
        (screwOneEquiv (S u) - screwOneEquiv (S v)) ⬝ᵥ pencilPicturePoint q v = 0) := by
    intro S e u v he
    simp only [F, PanelHingeFramework.toBodyHinge_supportExtensor,
      PanelHingeFramework.ofNormals_normal, PanelHingeFramework.ofNormals_ends]
    rcases hends.eq_or_swap he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, mem_span_panelSupportExtensor_one_iff
        (linearIndependent_pencilPicturePoint_pair (hq.1 e u v he)), map_sub]
    · rw [h1, h2, mem_span_panelSupportExtensor_one_iff
        (linearIndependent_pencilPicturePoint_pair (hq.1 e v u he.symm)), map_sub]
      exact and_comm
  let Φ : F.infinitesimalMotions →ₗ[K] G.liftingPlanes q :=
    { toFun := fun S => ⟨fun w => screwOneEquiv (S.1 w), fun e u v he =>
        (hlink S.1 e u v he).mp (S.2 e u v he)⟩
      map_add' := fun S T => by ext w i; simp
      map_smul' := fun c S => by ext w i; simp }
  refine (LinearEquiv.ofBijective Φ ⟨fun S T hST => Subtype.ext (funext fun w =>
    screwOneEquiv.injective (congr_arg (fun x : G.liftingPlanes q => x.1 w) hST)),
    fun h => ⟨⟨fun w => screwOneEquiv.symm (h.1 w), fun e u v he =>
      (hlink (fun w => screwOneEquiv.symm (h.1 w)) e u v he).mpr
        (by simpa using h.2 e u v he)⟩, ?_⟩⟩).finrank_eq
  ext w i; simp [Φ]

/-- **The rank of the plane framework with normals `(x_v, y_v, 1)` is `3|V(G)| − dim L(q)`**
(`lem:pencil-lifting-planes-motions`, its second claim), over an admissible picture: the motion
space is `F(q)` (`Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint`), of dimension
`3|V(G)ᶜ| + dim L(q)` (`Graph.finrank_liftingPlanes`), inside the `3|α|`-dimensional space of screw
assignments, and rank–nullity finishes. -/
theorem _root_.Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint [Finite α]
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends) :
    (Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 1) G ends
        (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)
      = 3 * (V(G).ncard : ℤ) - Module.finrank K (G.liftingSpace q) := by
  have hc := BodyHingeFramework.finrank_span_rigidityRows_add_finrank_infinitesimalMotions
    (PanelHingeFramework.ofNormals (k := 1) G ends
      (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge
  rw [Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint hq hends,
    Graph.finrank_liftingPlanes hq, screwDim_one,
    ← Set.ncard_add_ncard_compl V(G) (Set.toFinite _) (Set.toFinite _)] at hc
  have hz := congrArg (Nat.cast : ℕ → ℤ) hc
  push_cast at hz
  linarith

/-- **The flat lower bound `dim L(q) ≥ 3 + def₂(G)`** (`lem:pencil-lifting-space-deficiency`), over
an admissible picture of a graph with a body. The relative deficiency bound
(`BodyHingeFramework.screwDim_mul_compl_add_deficiency_le_finrank_infinitesimalMotions`,
`lem:relative-deficiency-rank-bound`), in the plane, at `bodyBarDim 2 = screwDim 1 = 3`, every hinge
nonzero since adjacent picture points differ, bounds the motions of the plane framework with normals
`(x_v, y_v, 1)` below by `3(|V(G)ᶜ| + 1) + def₂(G)`; that motion space is `F(q)`, of dimension
`3|V(G)ᶜ| + dim L(q)`. -/
theorem _root_.Graph.three_add_deficiency_le_finrank_liftingSpace [Finite α] [Finite β]
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) (hV : V(G).Nonempty) :
    3 + G.deficiency 2 ≤ (Module.finrank K (G.liftingSpace q) : ℤ) := by
  have : Inhabited α := ⟨hV.some⟩
  have hends : Graph.RecordsLinks G G.endsOf := Graph.recordsLinks_endsOf G
  have hhub := (PanelHingeFramework.ofNormals (k := 1) G G.endsOf
      (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge
    |>.screwDim_mul_compl_add_deficiency_le_finrank_infinitesimalMotions (n := 2) rfl hV
      fun e u v he _ => by
        rw [PanelHingeFramework.toBodyHinge_supportExtensor_ne_zero_iff]
        exact linearIndependent_pencilPicturePoint_pair (hq.1 e _ _ (hends.isLink he))
  rw [Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint hq hends,
    Graph.finrank_liftingPlanes hq] at hhub
  simp only [PanelHingeFramework.toBodyHinge_graph, PanelHingeFramework.ofNormals_graph,
    screwDim_one] at hhub
  push_cast at hhub
  linarith

/-! ## The flat coordinates: the splitting `Λ²K⁴ = W′ ⊕ W_Π` -/

/-- Drop the height coordinate: `(x, y, z, w) ↦ (x, y, w)`. It is `gradePlanarProj` at `m = 1`
(`EveryDimension/GluedEnds.lean`), the same map in every dimension. -/
def planarProj : (Fin 4 → K) →ₗ[K] (Fin 3 → K) := LinearMap.funLeft K K ![0, 1, 3]

theorem planarProj_apply (v : Fin 4 → K) : planarProj v = ![v 0, v 1, v 3] := by
  funext i; fin_cases i <;> rfl

theorem planarProj_pencilConfigPoint (q : α × Fin 2 → K) (z : α → K) (w : α) :
    planarProj (pencilConfigPoint q z w) = pencilPicturePoint q w := by
  funext i; fin_cases i <;> rfl

/-- The `W′` coordinate as an alternating form: `σ(v, w) = v_z ŵ − w_z v̂`. -/
def flatSigmaForm : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (Fin 3 → K) where
  toFun v := (v 0 2) • planarProj (v 1) - (v 1 2) • planarProj (v 0)
  map_update_add' := by
    intro _ m i x y; fin_cases i <;> simp [Function.update, add_smul, map_add] <;> module
  map_update_smul' := by
    intro _ m i c x; fin_cases i <;> simp [Function.update, map_smul] <;> module
  map_eq_zero_of_eq' v i j hij hne := by fin_cases i <;> fin_cases j <;> simp_all

/-- The `W_Π` coordinate as an alternating form: `π(v, w) = v̂ ×₃ ŵ`. It is `gradePiForm` at
`m = 1` (`EveryDimension/GluedEnds.lean`). -/
def flatPiForm : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (Fin 3 → K) where
  toFun v := crossProduct (planarProj (v 0)) (planarProj (v 1))
  map_update_add' := by intro _ m i x y; fin_cases i <;> simp [Function.update, map_add]
  map_update_smul' := by intro _ m i c x; fin_cases i <;> simp [Function.update, map_smul]
  map_eq_zero_of_eq' v i j hij hne := by fin_cases i <;> fin_cases j <;> simp_all

/-- **The `W′` coordinate of a screw** (the first factor of the isomorphism of
`lem:pencil-join-coordinates`): the lift of `flatSigmaForm` to the screw space. -/
noncomputable def flatSigma : ScrewSpace K 2 →ₗ[K] (Fin 3 → K) :=
  (exteriorPower.alternatingMapLinearEquiv flatSigmaForm) ∘ₗ
    (ScrewSpace.equivExteriorPower K 2).toLinearMap

/-- **The `W_Π` coordinate of a screw** (the second factor of the isomorphism of
`lem:pencil-join-coordinates`): the lift of `flatPiForm` to the screw space. It is `gradePi` at
`m = 1` (`EveryDimension/GluedEnds.lean`), read through `ScrewSpace.equivExteriorPower K 2`. -/
noncomputable def flatPi : ScrewSpace K 2 →ₗ[K] (Fin 3 → K) :=
  (exteriorPower.alternatingMapLinearEquiv flatPiForm) ∘ₗ
    (ScrewSpace.equivExteriorPower K 2).toLinearMap

theorem flatSigma_mk_extensor (a b : Fin 4 → K) :
    flatSigma (ScrewSpace.mk (extensor ![a, b]) (extensor_mem_exteriorPower _))
      = a 2 • planarProj b - b 2 • planarProj a := by
  rw [flatSigma, LinearMap.comp_apply, LinearEquiv.coe_coe, equivExteriorPower_mk_extensor,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem flatPi_mk_extensor (a b : Fin 4 → K) :
    flatPi (ScrewSpace.mk (extensor ![a, b]) (extensor_mem_exteriorPower _))
      = crossProduct (planarProj a) (planarProj b) := by
  rw [flatPi, LinearMap.comp_apply, LinearEquiv.coe_coe, equivExteriorPower_mk_extensor,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The standard basis bivector `e_i ∧ e_j`. -/
noncomputable def flatStdBiv (i j : Fin 4) : ScrewSpace K 2 :=
  ScrewSpace.mk (extensor ![(Pi.single i 1 : Fin 4 → K), Pi.single j 1])
    (extensor_mem_exteriorPower _)

/-- A preimage of `p` under `(σ, π)`, a combination of the standard basis bivectors. -/
noncomputable def flatRebuild (p : (Fin 3 → K) × (Fin 3 → K)) : ScrewSpace K 2 :=
  p.1 0 • flatStdBiv 2 0 + p.1 1 • flatStdBiv 2 1 + p.1 2 • flatStdBiv 2 3
    + p.2 0 • flatStdBiv 1 3 - p.2 1 • flatStdBiv 0 3 + p.2 2 • flatStdBiv 0 1

theorem flatSigma_flatRebuild (p : (Fin 3 → K) × (Fin 3 → K)) :
    flatSigma (flatRebuild p) = p.1 := by
  simp only [flatRebuild, flatStdBiv, map_add, map_sub, map_smul, flatSigma_mk_extensor,
    planarProj_apply]
  funext k; fin_cases k <;> simp

theorem flatPi_flatRebuild (p : (Fin 3 → K) × (Fin 3 → K)) :
    flatPi (flatRebuild p) = p.2 := by
  simp only [flatRebuild, flatStdBiv, map_add, map_sub, map_smul, flatPi_mk_extensor,
    planarProj_apply]
  funext k; fin_cases k <;> simp [cross_apply]

/-- **The flat coordinates of a screw** (`lem:pencil-join-coordinates`): `S ↦ (σ S, π S)` is a
linear equivalence `ScrewSpace K 2 ≃ K³ × K³`, the splitting `Λ²K⁴ = W′ ⊕ W_Π` in coordinates, where
`W_Π` is spanned by the lines of the plane `z = 0`. It is surjective by an explicit right inverse,
and both sides have dimension `6`. -/
noncomputable def flatScrewEquiv : ScrewSpace K 2 ≃ₗ[K] (Fin 3 → K) × (Fin 3 → K) := by
  refine LinearEquiv.ofBijective (flatSigma.prod flatPi) ?_
  have hsurj : Function.Surjective (flatSigma.prod flatPi : ScrewSpace K 2 →ₗ[K] _) :=
    fun p => ⟨flatRebuild p, Prod.ext (flatSigma_flatRebuild p) (flatPi_flatRebuild p)⟩
  refine ⟨?_, hsurj⟩
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact hsurj
  · rw [screwSpace_finrank, Module.finrank_prod, Module.finrank_fin_fun]; rfl

@[simp] theorem flatScrewEquiv_apply (S : ScrewSpace K 2) :
    flatScrewEquiv S = (flatSigma S, flatPi S) := rfl

/-! ## Joins of two points in flat coordinates

The hinge of `pointJoinFramework` at a label is the join of two configuration points, and the flat
coordinates `flatScrewEquiv` read it as `(p_z p̄′ − p′_z p̄, p̄ × p̄′)`, `p̄` the planar part
(`lem:pencil-join-coordinates`). So the independence of a family of joins of points with integer
coordinates is that of a family of integer vectors (the certificates of
`lem:pencil-four-polygons`, `Lifted/Ear.lean`). -/

/-- **The join `p ∧ p'` of two points of `K⁴`, as a screw** (a step of
`lem:pencil-join-coordinates`): the hinge of `pointJoinFramework` at a label whose two ends have the
points `p` and `p'`. -/
def pointJoin (p p' : Fin 4 → K) : ScrewSpace K 2 :=
  ScrewSpace.mk (extensor ![p, p']) (extensor_mem_exteriorPower _)

/-- **A join in flat coordinates** (`lem:pencil-join-coordinates`): `p ∧ p'` is sent to
`(p_z p̄′ − p′_z p̄, p̄ × p̄′)`, where `p̄ = planarProj p`. -/
theorem flatScrewEquiv_pointJoin (p p' : Fin 4 → K) :
    flatScrewEquiv (pointJoin p p')
      = (p 2 • planarProj p' - p' 2 • planarProj p,
        crossProduct (planarProj p) (planarProj p')) := by
  rw [flatScrewEquiv_apply, pointJoin, flatSigma_mk_extensor, flatPi_mk_extensor]

/-- The `W′` coordinate of a join: `σ(p ∧ p') = p_z p̄′ − p′_z p̄`. -/
theorem flatSigma_pointJoin (p p' : Fin 4 → K) :
    flatSigma (pointJoin p p') = p 2 • planarProj p' - p' 2 • planarProj p :=
  flatSigma_mk_extensor p p'

/-- The `W_Π` coordinate of a join: `π(p ∧ p') = p̄ ×₃ p̄′`. -/
theorem flatPi_pointJoin (p p' : Fin 4 → K) :
    flatPi (pointJoin p p') = crossProduct (planarProj p) (planarProj p') :=
  flatPi_mk_extensor p p'

/-- The join is antisymmetric: `p′ ∧ p = −(p ∧ p′)`. -/
theorem pointJoin_swap (p p' : Fin 4 → K) : pointJoin p' p = -pointJoin p p' := by
  refine (flatScrewEquiv (K := K)).injective ?_
  rw [map_neg, flatScrewEquiv_pointJoin, flatScrewEquiv_pointJoin, Prod.neg_mk, neg_sub,
    ← cross_anticomm]

/-- The join of a point with itself vanishes: `p ∧ p = 0`. -/
theorem pointJoin_self (p : Fin 4 → K) : pointJoin p p = 0 :=
  (flatScrewEquiv (K := K)).injective <| by
    rw [flatScrewEquiv_pointJoin, sub_self, cross_self, map_zero, Prod.mk_zero_zero]

/-- The join is linear in its first point along a line: `(p + t r) ∧ p′ = p ∧ p′ + t (r ∧ p′)`. -/
theorem pointJoin_add_smul_left (p r p' : Fin 4 → K) (t : K) :
    pointJoin (p + t • r) p' = pointJoin p p' + t • pointJoin r p' := by
  refine (flatScrewEquiv (K := K)).injective ?_
  simp only [map_add, map_smul, flatScrewEquiv_pointJoin, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_mk, Prod.mk_add_mk]
  congr 1
  module

/-- The join vanishes when its first point is the origin: `0 ∧ p' = 0`. -/
theorem pointJoin_zero_left (p' : Fin 4 → K) : pointJoin 0 p' = 0 := by
  have := pointJoin_add_smul_left 0 0 p' 1
  simp only [add_zero, smul_zero, one_smul] at this
  exact left_eq_add.mp this

/-- The join is additive in its first point: `(p + r) ∧ p′ = p ∧ p′ + r ∧ p′`. -/
theorem pointJoin_add_left (p r p' : Fin 4 → K) :
    pointJoin (p + r) p' = pointJoin p p' + pointJoin r p' := by
  simpa using pointJoin_add_smul_left p r p' 1

/-- The join is homogeneous in its first point: `(c • p) ∧ p′ = c • (p ∧ p′)`. -/
theorem pointJoin_smul_left (c : K) (p p' : Fin 4 → K) :
    pointJoin (c • p) p' = c • pointJoin p p' := by
  have := pointJoin_add_smul_left 0 p p' c
  rwa [zero_add, pointJoin_zero_left, zero_add] at this

/-- The join is subtractive in its first point: `(p − r) ∧ p′ = p ∧ p′ − r ∧ p′`. -/
theorem pointJoin_sub_left (p r p' : Fin 4 → K) :
    pointJoin (p - r) p' = pointJoin p p' - pointJoin r p' := by
  rw [sub_eq_add_neg, pointJoin_add_left, ← neg_one_smul K r, pointJoin_smul_left]
  module

/-- The join is additive in its second point: `p′ ∧ (p + r) = p′ ∧ p + p′ ∧ r`. -/
theorem pointJoin_add_right (p r p' : Fin 4 → K) :
    pointJoin p' (p + r) = pointJoin p' p + pointJoin p' r := by
  rw [pointJoin_swap, pointJoin_add_left, pointJoin_swap p p', pointJoin_swap r p']
  abel

/-- The join is homogeneous in its second point: `p′ ∧ (c • p) = c • (p′ ∧ p)`. -/
theorem pointJoin_smul_right (c : K) (p p' : Fin 4 → K) :
    pointJoin p' (c • p) = c • pointJoin p' p := by
  rw [pointJoin_swap, pointJoin_smul_left, pointJoin_swap p p', smul_neg]

/-- The join is subtractive in its second point: `p′ ∧ (p − r) = p′ ∧ p − p′ ∧ r`. -/
theorem pointJoin_sub_right (p r p' : Fin 4 → K) :
    pointJoin p' (p - r) = pointJoin p' p - pointJoin p' r := by
  rw [pointJoin_swap, pointJoin_sub_left, pointJoin_swap p p', pointJoin_swap r p']
  abel

/-- **Independence of joins is read in flat coordinates** (`lem:pencil-join-coordinates`): a family
of joins is linearly independent when the family of its flat coordinates is. -/
theorem linearIndependent_pointJoin_of_flat {ι : Type*} {p p' : ι → Fin 4 → K}
    {w : ι → (Fin 3 → K) × (Fin 3 → K)} (hw : LinearIndependent K w)
    (hpw : ∀ i, (p i 2 • planarProj (p' i) - p' i 2 • planarProj (p i),
      crossProduct (planarProj (p i)) (planarProj (p' i))) = w i) :
    LinearIndependent K (fun i => pointJoin (p i) (p' i)) := by
  have hcomp : ((flatScrewEquiv (K := K)).toLinearMap) ∘
      (fun i => pointJoin (p i) (p' i)) = w := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.coe_coe]
    rw [flatScrewEquiv_pointJoin, hpw]
  exact LinearIndependent.of_comp (flatScrewEquiv (K := K)).toLinearMap (hcomp ▸ hw)

/-- **Three configuration points over independent picture points are independent** (a step of
`thm:pencil-chain-one`), at every height: the planar projection sends them to the picture
points. -/
theorem linearIndependent_pencilConfigPoint_triple {q : α × Fin 2 → K} (z : α → K) {u v w : α}
    (h : LinearIndependent K ![pencilPicturePoint q u, pencilPicturePoint q v,
      pencilPicturePoint q w]) :
    LinearIndependent K ![pencilConfigPoint q z u, pencilConfigPoint q z v,
      pencilConfigPoint q z w] := by
  refine LinearIndependent.of_comp (planarProj (K := K)) ?_
  convert h using 1
  funext i
  fin_cases i <;> simp [planarProj_pencilConfigPoint]

/-! ## The flat coordinates of a join -/

/-- **The flat coordinates of a screw**, as one function on `Fin 3 ⊕ Fin 3`: `flatScrewEquiv`
followed by the sum-product split. -/
noncomputable def flatCoords : ScrewSpace K 2 ≃ₗ[K] (Fin 3 ⊕ Fin 3 → K) :=
  (flatScrewEquiv (K := K)).trans (LinearEquiv.sumArrowLequivProdArrow (Fin 3) (Fin 3) K K).symm

/-- The first three flat coordinates of a join: `p_z p̄′ − p′_z p̄`. -/
theorem flatCoords_pointJoin_inl (p p' : Fin 4 → K) (j : Fin 3) :
    flatCoords (pointJoin p p') (Sum.inl j) = (p 2 • planarProj p' - p' 2 • planarProj p) j := by
  rw [flatCoords, LinearEquiv.trans_apply, flatScrewEquiv_pointJoin]
  rfl

/-- The last three flat coordinates of a join: `p̄ × p̄′`. -/
theorem flatCoords_pointJoin_inr (p p' : Fin 4 → K) (j : Fin 3) :
    flatCoords (pointJoin p p') (Sum.inr j) = crossProduct (planarProj p) (planarProj p') j := by
  rw [flatCoords, LinearEquiv.trans_apply, flatScrewEquiv_pointJoin]
  rfl

/-- The screw space of `K⁴` has dimension `3 + 3`, the split `flatCoords` indexes. -/
theorem finrank_screwSpace_two : Module.finrank K (ScrewSpace K 2) = 3 + 3 := by
  rw [screwSpace_finrank]; rfl

/-- Evaluating a cross product of polynomial vectors is the cross product of the evaluations. -/
theorem eval_crossProduct {σ : Type*} (x : σ → K) (A B : Fin 3 → MvPolynomial σ K) (j : Fin 3) :
    MvPolynomial.eval x (crossProduct A B j)
      = crossProduct (fun t => MvPolynomial.eval x (A t))
        (fun t => MvPolynomial.eval x (B t)) j := by
  fin_cases j <;> simp [cross_apply]

end CombinatorialRigidity.Molecular
