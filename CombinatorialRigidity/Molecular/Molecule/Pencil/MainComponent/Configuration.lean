/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Carrier

/-!
# The configuration as a pencil realization, and coplanarity

The lemmas of `sec:main-component-carrier` that read a configuration as a pencil realization, over
the definitions of `Carrier.lean`, and the configuration form of
`lem:pencil-lifted-two-hubs-obstruction` (`sec:main-component-statements`). The plane normal of a
body
(`pencilNormalOfPicture`) is nonzero when its three bodies have independent configuration points,
which they have at every height when their picture points are independent; at a height in `L(q)`,
when its three bodies lie in the closed neighbourhood, it is orthogonal to the configuration points
of the whole closed neighbourhood (`lem:pencil-selector-plane-contains-nbhd`).

The point-join framework (`pointJoinFramework`) has at each edge the join `p_u ∧ p_v` of the points
of its ends; with a fixed nonzero hinge off `E(G)`, it is the framework `F_p` of
`lem:pencil-config-point-join-rank` (`pencilConfigFramework`), whose rank is the rank of the
configuration. Over an admissible picture and a height in `L(q)`, `F_p` with the plane normals and
the configuration points is a pencil realization with adjacent points independent
(`lem:pencil-config-distinct-realization`). An invertible linear map of `K⁴` applied to the points
keeps the rank (`lem:pencil-rank-collineation`), and so do scaling the heights and adding a
globally affine height (`lem:pencil-rank-scale-shift`). Over an admissible picture, a height lies in
`L(q)` exactly when the points of every closed neighbourhood lie in a plane, and if the heights
there are `a x + b y + c`, every nonzero vector orthogonal to these points is a multiple of
`(a, b, -1, c)` (`lem:pencil-condition-linear`). Conversely, a pencil realization with independent
points at adjacent bodies and three independent points in every closed neighbourhood is taken by an
invertible linear map of `K⁴` to such a configuration, of the same rank
(`lem:pencil-lifted-lose-nothing`).

The rank of a configuration is taken at `PanelHingeFramework.ofNormals G ends` of its points, not of
its plane normals. Each body's point `p_v` is then the normal of the polar plane `p_v^⊥`, and the
hinge `panelSupportExtensor p_u p_v` is the polar of the line `p_u ∧ p_v`, so the rank is that of
the point-join framework (the polarity is an invertible map of the screw space;
`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`;
`finrank_span_rigidityRows_pencilConfigFramework`), and the hinge is nonzero at every link as soon
as the picture points differ. `ofNormals` at the plane normals would give the wrong rank: at a
general picture, adjacent planes coincide on the whole fibre whenever the two bodies lie in a common
planar-rigid set (`thm:pencil-jj-equality` there), as at every edge of a triangle, and at a flat
configuration they coincide at every edge; `panelSupportExtensor n n = 0` there, and a zero hinge
welds its bodies (its hinge-row block is every functional).

## Main definitions

* `pointJoinFramework`: the body-hinge framework whose hinge at each label is the join of the points
  of its two ends.
* `pencilConfigFramework`: the point-join framework of a configuration, with a fixed nonzero hinge
  off `E(G)`; the framework `F_p` of `lem:pencil-config-point-join-rank`.

## Main results

* `pencilNormalOfPicture_ne_zero_iff`: the plane normal is nonzero exactly when its three
  configuration points are independent.
* `linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint`: independent picture
  points give independent configuration points, at every height.
* `dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd`:
  `lem:pencil-selector-plane-contains-nbhd`.
* `finrank_span_rigidityRows_pencilConfigFramework` and
  `Graph.IsAdmissiblePicture.pencilConfigFramework_supportExtensor_ne_zero`:
  `lem:pencil-config-point-join-rank`.
* `Graph.IsAdmissiblePicture.hasPencilPanelRealization_pencilConfigFramework`:
  `lem:pencil-config-distinct-realization`.
* `not_isNondeg_pencilConfigPoint_of_two_hubs_three_common`: the configuration form of
  `lem:pencil-lifted-two-hubs-obstruction`.
* `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv`:
  `lem:pencil-rank-collineation`.
* `Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts`: `lem:pencil-rank-scale-shift`.
* `Graph.IsAdmissiblePicture.mem_liftingSpace_iff_coplanar` and
  `Graph.IsAdmissiblePicture.exists_smul_eq_interpolant`: `lem:pencil-condition-linear`.
* `HasPencilPanelRealization.exists_liftedPicture`, with
  `BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework` and
  `exists_linearEquiv_last_ne_zero_of_dotProduct`: `lem:pencil-lifted-lose-nothing`.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The plane normals -/

/-- **The plane normal is nonzero exactly when its three configuration points are independent**
(`def:pencil-configuration`): `pencilNormalOfPicture` is the `cross₃` of the three configuration
points, and `cross₃_ne_zero_iff_linearIndependent` applies. -/
theorem pencilNormalOfPicture_ne_zero_iff (q : α × Fin 2 → K) (z : α → K) (sel : α → Fin 3 → α)
    (v : α) :
    pencilNormalOfPicture q z sel v ≠ 0 ↔
      LinearIndependent K (fun i => pencilConfigPoint q z (sel v i)) := by
  have heq : (fun i => pencilConfigPoint q z (sel v i)) =
      ![pencilConfigPoint q z (sel v 0), pencilConfigPoint q z (sel v 1),
        pencilConfigPoint q z (sel v 2)] := by
    funext i; fin_cases i <;> rfl
  rw [heq]
  exact cross₃_ne_zero_iff_linearIndependent _ _ _

/-- **Independent picture points give independent configuration points, at every height** (a step of
`lem:pencil-config-distinct-realization`, `lem:pencil-condition-linear`,
`lem:pencil-lifted-two-hubs-obstruction` and `lem:pencil-lifted-conjunct-three`): the linear map
`f : K⁴ →ₗ[K] K³` that drops the height coordinate (keeping the coordinates `0`, `1` and `3`) takes
each configuration point `pencilConfigPoint q z w` to the picture point `pencilPicturePoint q w`, so
a family of configuration points whose images are independent is independent
(`LinearIndependent.of_comp`, which asks no injectivity of `f`). -/
theorem linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint
    {q : α × Fin 2 → K} (z : α → K) {ι : Type*} {t : ι → α}
    (ht : LinearIndependent K (fun i => pencilPicturePoint q (t i))) :
    LinearIndependent K (fun i => pencilConfigPoint q z (t i)) := by
  set f : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun a => ![a 0, a 1, a 3]
      map_add' := fun a b => by funext i; fin_cases i <;> rfl
      map_smul' := fun c a => by funext i; fin_cases i <;> rfl } with hfdef
  refine LinearIndependent.of_comp f ?_
  have heq : f ∘ (fun i => pencilConfigPoint q z (t i)) = fun i => pencilPicturePoint q (t i) := by
    funext i
    simp only [Function.comp_apply]
    funext j
    fin_cases j <;> rfl
  rwa [heq]

/-- **The plane of a selector at `v` contains the whole closed neighbourhood**
(`lem:pencil-selector-plane-contains-nbhd`): at a height `z ∈ L(q)` and a body `v` of `G` whose
selector `sel v` names three members of `G.closedNbhd v`, the normal
`N = pencilNormalOfPicture q z sel v` is orthogonal to the configuration point of every member of
the closed neighbourhood, not only to the three it is computed from. By `dotProduct_cross₃`,
`N ⬝ᵥ p_w` is `det[p_{sel v 0}, p_{sel v 1}, p_{sel v 2}, p_w]`. As `z ∈ L(q)`, some `h : Fin 3 → K`
makes the point of every member of the closed neighbourhood the image of its picture point under the
linear map `a ↦ (a 0, a 1, h ⬝ᵥ a, a 2)` of `K³` to `K⁴`. So the four rows are the images of four
vectors of `K³`, which are dependent (`LinearIndependent.fintype_card_le_finrank`); a dependence
among vectors is one among their images, so the four rows are dependent and the determinant vanishes
(`Matrix.linearIndependent_rows_iff_det_ne_zero`).

It asks no independence of the three chosen points: when they are dependent, the normal is zero. -/
theorem dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd {G : Graph α β}
    {q : α × Fin 2 → K} {z : α → K} (hz : z ∈ G.liftingSpace q) {v : α} (hv : v ∈ V(G))
    {sel : α → Fin 3 → α} (hsel : ∀ i, sel v i ∈ G.closedNbhd v)
    {w : α} (hw : w ∈ G.closedNbhd v) :
    pencilNormalOfPicture q z sel v ⬝ᵥ pencilConfigPoint q z w = 0 := by
  obtain ⟨h, hh⟩ := (Graph.mem_liftingSpace.mp hz).2 v hv
  set L : (Fin 3 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun a => ![a 0, a 1, h ⬝ᵥ a, a 2]
      map_add' := fun a b => by funext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c a => by funext i; fin_cases i <;> simp [dotProduct_smul] } with hLdef
  have hLapply : ∀ a, L a = ![a 0, a 1, h ⬝ᵥ a, a 2] := fun _ => rfl
  have hLp : ∀ x ∈ G.closedNbhd v, pencilConfigPoint q z x = L (pencilPicturePoint q x) := by
    intro x hx
    rw [hLapply]
    funext i
    fin_cases i <;> simp [pencilConfigPoint, pencilPicturePoint, hh x hx]
  have hdep : ¬ LinearIndependent K
      ![pencilPicturePoint q (sel v 0), pencilPicturePoint q (sel v 1),
        pencilPicturePoint q (sel v 2), pencilPicturePoint q w] := by
    intro hli
    have hc := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at hc
    simp at hc
  have hnotLI : ¬ LinearIndependent K
      ![pencilConfigPoint q z (sel v 0), pencilConfigPoint q z (sel v 1),
        pencilConfigPoint q z (sel v 2), pencilConfigPoint q z w] := by
    intro hLI4
    apply hdep
    have heq : (![pencilConfigPoint q z (sel v 0), pencilConfigPoint q z (sel v 1),
          pencilConfigPoint q z (sel v 2), pencilConfigPoint q z w] : Fin 4 → Fin 4 → K) =
        L ∘ ![pencilPicturePoint q (sel v 0), pencilPicturePoint q (sel v 1),
          pencilPicturePoint q (sel v 2), pencilPicturePoint q w] := by
      funext i
      fin_cases i
      · exact hLp _ (hsel 0)
      · exact hLp _ (hsel 1)
      · exact hLp _ (hsel 2)
      · exact hLp _ hw
    rw [heq] at hLI4
    exact hLI4.of_comp L
  have hdetzero : Matrix.det (Matrix.of ![pencilConfigPoint q z (sel v 0),
      pencilConfigPoint q z (sel v 1), pencilConfigPoint q z (sel v 2),
      pencilConfigPoint q z w]) = 0 := by
    by_contra hne
    exact hnotLI (Matrix.linearIndependent_rows_iff_det_ne_zero (K := K)
      (A := Matrix.of ![pencilConfigPoint q z (sel v 0), pencilConfigPoint q z (sel v 1),
        pencilConfigPoint q z (sel v 2), pencilConfigPoint q z w]) |>.mpr hne)
  rw [pencilNormalOfPicture, dotProduct_cross₃]
  exact hdetzero

/-! ## The configuration as a pencil realization -/

/-- **The point-join framework** (the framework of `lem:pencil-config-point-join-rank`, before its
patch): the body-hinge framework on `G` whose supporting extensor at every label `e` is the join
`p_u ∧ p_v` of the points at `(u, v) = ends e`, the hinge of a pencil realization with the points
`p` as concurrency points. At a label off `E(G)` it is the join at whatever `ends` names, possibly
zero; `pencilConfigFramework` patches it there. -/
def pointJoinFramework (G : Graph α β) (ends : β → α × α) (p : α → Fin 4 → K) :
    BodyHingeFramework K 2 α β where
  graph := G
  supportExtensor e := ScrewSpace.mk (extensor ![p (ends e).1, p (ends e).2])
    (extensor_mem_exteriorPower _)

/-- **`ofNormals` at the points is the polarity image of the point-join framework** (a step of
`lem:pencil-config-point-join-rank`, `lem:pencil-rank-collineation` and `thm:pencil-flat-rank`): the
panel-hinge framework whose panel normal at each body is its point `p_v` has, at every label, the
meet `panelSupportExtensor p_u p_v` of the two polar planes, which the polarity `screwComplementIso`
takes the join `p_u ∧ p_v` to (`screwComplementIso_mk_extensor`, over every field). -/
theorem ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework (G : Graph α β)
    (ends : β → α × α) (p : α → Fin 4 → K)
    {hlinks : Graph.RecordsLinks G ends} :
    (PanelHingeFramework.ofNormals (k := 2) G ends (fun x => p x.1 x.2)).toBodyHinge
      = (pointJoinFramework G ends p).mapExtensor screwComplementIso := by
  have hsupp : (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun x => p x.1 x.2)).toBodyHinge.supportExtensor
      = ((pointJoinFramework G ends p).mapExtensor screwComplementIso).supportExtensor := by
    funext e
    simp only [BodyHingeFramework.mapExtensor_supportExtensor, pointJoinFramework,
      screwComplementIso_mk_extensor, PanelHingeFramework.toBodyHinge_supportExtensor,
      PanelHingeFramework.ofNormals_ends, PanelHingeFramework.ofNormals_normal]
    rfl
  exact congrArg (BodyHingeFramework.mk (k := 2) G) hsupp

open Classical in
/-- **The configuration as a pencil framework** (`lem:pencil-config-point-join-rank`): the framework
`F_p` of the configuration points `p_w = pencilConfigPoint q z w`, the point-join framework patched
off `E(G)`. At a label `e ∈ E(G)` the supporting extensor is the join `p_u ∧ p_v` at
`(u, v) = ends e`; off `E(G)` it is the fixed nonzero join of two standard basis vectors, as in
`pencilChartFramework` (`Molecule/Pencil/Chart.lean`), since `HasCoplanarPanelRealization` asks for
a nonzero supporting extensor at every label of `β` (`fmlnote:pencil-config-point-join-rank`). The
ends are read from `ends`, not `Graph.endsOf`, so no `[Inhabited α]` is needed. -/
noncomputable def pencilConfigFramework (G : Graph α β) (ends : β → α × α) (q : α × Fin 2 → K)
    (z : α → K) : BodyHingeFramework K 2 α β where
  graph := G
  supportExtensor e :=
    if e ∈ E(G) then
      ScrewSpace.mk (extensor ![pencilConfigPoint q z (ends e).1, pencilConfigPoint q z (ends e).2])
        (extensor_mem_exteriorPower _)
    else
      ScrewSpace.mk (extensor ![(![1, 0, 0, 0] : Fin 4 → K), (![0, 1, 0, 0] : Fin 4 → K)])
        (extensor_mem_exteriorPower _)

@[simp]
theorem pencilConfigFramework_graph (G : Graph α β) (ends : β → α × α) (q : α × Fin 2 → K)
    (z : α → K) : (pencilConfigFramework G ends q z).graph = G := rfl

/-- The supporting extensor of `pencilConfigFramework` at a label of `E(G)`: the point join. -/
theorem pencilConfigFramework_supportExtensor_of_mem_edgeSet {G : Graph α β} (ends : β → α × α)
    (q : α × Fin 2 → K) (z : α → K) {e : β} (he : e ∈ E(G)) :
    (pencilConfigFramework G ends q z).supportExtensor e =
      ScrewSpace.mk (extensor ![pencilConfigPoint q z (ends e).1, pencilConfigPoint q z (ends e).2])
        (extensor_mem_exteriorPower _) :=
  ite_eq_left he

/-- The supporting extensor of `pencilConfigFramework` off `E(G)`: the standard-basis patch. -/
theorem pencilConfigFramework_supportExtensor_of_not_mem_edgeSet {G : Graph α β}
    (ends : β → α × α) (q : α × Fin 2 → K) (z : α → K) {e : β} (he : e ∉ E(G)) :
    (pencilConfigFramework G ends q z).supportExtensor e =
      ScrewSpace.mk (extensor ![(![1, 0, 0, 0] : Fin 4 → K), (![0, 1, 0, 0] : Fin 4 → K)])
        (extensor_mem_exteriorPower _) :=
  ite_eq_right he

/-- **The configuration framework has the rank of `ofNormals` at the configuration points**
(`lem:pencil-config-point-join-rank`): the patch agrees with the point-join framework on every link,
so the two have the same span of rigidity rows (`span_rigidityRows_eq_of_supportExtensor_agree`);
the polarity, an invertible map of the screw space, takes the point-join framework to `ofNormals`
(`ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework`) and keeps the rank
(`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`). Of `ends` it asks only that it record
the links of `G` (`hlinks`), as `ofNormals` does, and the rank comparison does not use it: the label
of a link lies in `E(G)`, where the patch is the join at whatever `ends` names, as in the point-join
framework. -/
theorem finrank_span_rigidityRows_pencilConfigFramework (G : Graph α β) (ends : β → α × α)
    (q : α × Fin 2 → K) (z : α → K)
    {hlinks : Graph.RecordsLinks G ends} :
    Module.finrank K (Submodule.span K (pencilConfigFramework G ends q z).rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
          (fun p => pencilConfigPoint q z p.1 p.2)).toBodyHinge.rigidityRows) := by
  have hspan : Submodule.span K (pencilConfigFramework G ends q z).rigidityRows
      = Submodule.span K (pointJoinFramework G ends (pencilConfigPoint q z)).rigidityRows :=
    span_rigidityRows_eq_of_supportExtensor_agree _ _ rfl fun _ _ _ he =>
      pencilConfigFramework_supportExtensor_of_mem_edgeSet ends q z he.edge_mem
  rw [hspan, ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework G ends (pencilConfigPoint q z),
    BodyHingeFramework.finrank_span_rigidityRows_mapExtensor]

/-- **The hinges of the configuration framework are nonzero over an admissible picture**
(`lem:pencil-config-point-join-rank`): at a label of `E(G)`, `ends` names the two ends of a link,
whose picture points differ, so their configuration points are independent at every height
(`linearIndependent_pencilConfigPoint_pair`) and their join is nonzero; off `E(G)` the patch is
nonzero (`extensor_stdBasis_pair_ne_zero`). -/
theorem _root_.Graph.IsAdmissiblePicture.pencilConfigFramework_supportExtensor_ne_zero
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends) (z : α → K) (e : β) :
    (pencilConfigFramework G ends q z).supportExtensor e ≠ 0 := by
  intro h0
  have hval := congrArg ScrewSpace.val h0
  by_cases he : e ∈ E(G)
  · rw [pencilConfigFramework_supportExtensor_of_mem_edgeSet ends q z he, ScrewSpace.val_mk,
      ScrewSpace.val_zero] at hval
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact (extensor_ne_zero_iff_linearIndependent _).mpr
      (linearIndependent_pencilConfigPoint_pair z (hq.1 _ _ _ (hends.isLink hxy))) hval
  · rw [pencilConfigFramework_supportExtensor_of_not_mem_edgeSet ends q z he, ScrewSpace.val_mk,
      ScrewSpace.val_zero] at hval
    exact extensor_stdBasis_pair_ne_zero hval

/-- **A configuration over an admissible picture is a pencil realization**
(`lem:pencil-config-distinct-realization`): over an admissible picture `q` and a height `z ∈ L(q)`,
with a selector `sel` that names at every body of `G` three members of its closed neighbourhood with
independent picture points, the configuration framework `pencilConfigFramework G ends q z`, the
plane normals `pencilNormalOfPicture q z sel` and the configuration points `pencilConfigPoint q z`
form a pencil realization of `G`. The normals are nonzero (`pencilNormalOfPicture_ne_zero_iff` and
`linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint`); each normal is
orthogonal to the points of the whole closed neighbourhood
(`dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd`), which contains the body itself and
both ends of every link at it, so each hinge lies in the panels of its ends and each point lies in
its panel; each point has last coordinate `1`; and the join at a link passes through the points of
both its ends by construction. -/
theorem _root_.Graph.IsAdmissiblePicture.hasPencilPanelRealization_pencilConfigFramework
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends)
    {z : α → K} (hz : z ∈ G.liftingSpace q) {sel : α → Fin 3 → α}
    (hsel : ∀ v ∈ V(G), (∀ i, sel v i ∈ G.closedNbhd v) ∧
      LinearIndependent K (fun i => pencilPicturePoint q (sel v i))) :
    HasPencilPanelRealization G (pencilConfigFramework G ends q z)
      (pencilNormalOfPicture q z sel) (pencilConfigPoint q z) := by
  have hperp : ∀ v ∈ V(G), ∀ w ∈ G.closedNbhd v,
      pencilConfigPoint q z w ⬝ᵥ pencilNormalOfPicture q z sel v = 0 := fun v hv w hw => by
    rw [dotProduct_comm]
    exact dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd hz hv (hsel v hv).1 hw
  -- A link's supporting extensor is the join of its two ends, in one order or the other.
  have hjoin : ∀ e u v, G.IsLink e u v →
      (pencilConfigFramework G ends q z).supportExtensor e =
        ScrewSpace.mk (extensor ![pencilConfigPoint q z u, pencilConfigPoint q z v])
          (extensor_mem_exteriorPower _) ∨
      (pencilConfigFramework G ends q z).supportExtensor e =
        ScrewSpace.mk (extensor ![pencilConfigPoint q z v, pencilConfigPoint q z u])
          (extensor_mem_exteriorPower _) := by
    intro e u v he
    rw [pencilConfigFramework_supportExtensor_of_mem_edgeSet ends q z he.edge_mem]
    rcases hends.eq_or_swap he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]
    · right; rw [h1, h2]
  -- The join of the two ends of a link, in either order, lies in both panels and passes through
  -- both points.
  have hkey : ∀ e a b, G.IsLink e a b →
      ExtensorInPanel (ScrewSpace.mk (extensor ![pencilConfigPoint q z a, pencilConfigPoint q z b])
          (extensor_mem_exteriorPower _)) (pencilNormalOfPicture q z sel a) ∧
      ExtensorInPanel (ScrewSpace.mk (extensor ![pencilConfigPoint q z a, pencilConfigPoint q z b])
          (extensor_mem_exteriorPower _)) (pencilNormalOfPicture q z sel b) ∧
      ExtensorThroughPoint (ScrewSpace.mk (extensor ![pencilConfigPoint q z a,
          pencilConfigPoint q z b]) (extensor_mem_exteriorPower _)) (pencilConfigPoint q z a) ∧
      ExtensorThroughPoint (ScrewSpace.mk (extensor ![pencilConfigPoint q z a,
          pencilConfigPoint q z b]) (extensor_mem_exteriorPower _)) (pencilConfigPoint q z b) := by
    intro e a b he
    have ha : a ∈ V(G) := he.left_mem
    have hb : b ∈ V(G) := he.right_mem
    refine ⟨⟨_, ScrewSpace.val_mk _ _, Fin.forall_fin_two.mpr
        ⟨hperp a ha a (Or.inl rfl), hperp a ha b (Or.inr ⟨e, he⟩)⟩⟩,
      ⟨_, ScrewSpace.val_mk _ _, Fin.forall_fin_two.mpr
        ⟨hperp b hb a (Or.inr ⟨e, he.symm⟩), hperp b hb b (Or.inl rfl)⟩⟩,
      ⟨_, ScrewSpace.val_mk _ _, Submodule.subset_span ⟨0, rfl⟩⟩,
      ⟨_, ScrewSpace.val_mk _ _, Submodule.subset_span ⟨1, rfl⟩⟩⟩
  refine ⟨⟨rfl, fun v hv => ?_, hq.pencilConfigFramework_supportExtensor_ne_zero hends z,
    fun e u v he => ?_⟩, fun v _ h0 => ?_, fun v hv => hperp v hv v (Or.inl rfl),
    fun e u v he => ?_⟩
  · exact (pencilNormalOfPicture_ne_zero_iff q z sel v).mpr
      (linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint z (hsel v hv).2)
  · rcases hjoin e u v he with h | h <;> rw [h]
    · exact ⟨(hkey e u v he).1, (hkey e u v he).2.1⟩
    · exact ⟨(hkey e v u he.symm).2.1, (hkey e v u he.symm).1⟩
  · simpa [pencilConfigPoint] using congr_fun h0 3
  · rcases hjoin e u v he with h | h <;> rw [h]
    · exact ⟨(hkey e u v he).2.2.1, (hkey e u v he).2.2.2⟩
    · exact ⟨(hkey e v u he.symm).2.2.2, (hkey e v u he.symm).2.2.1⟩

/-- **The configuration form of the two-hubs obstruction**
(`lem:pencil-lifted-two-hubs-obstruction`):
let `a ≠ b` be pencil hubs of `G` with common neighbours `x`, `y` and `z`. Over a picture at which
the picture points of `x`, `y` and `z` are not collinear, no height `h` gives a nondegenerate
realization with the configuration points as concurrency points, whatever the framework and the
normals: the configuration points of `x`, `y` and `z` are independent at every height
(`linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint`), and
`not_isNondegPencilRealization_of_two_hubs_three_common` applies. -/
theorem not_isNondeg_pencilConfigPoint_of_two_hubs_three_common
    {G : Graph α β} {a b x y z : α} {ea eb fa fb ga gb : β} (hab : a ≠ b)
    (ha : G.PencilHub a) (hb : G.PencilHub b)
    (hxa : G.IsLink ea x a) (hxb : G.IsLink eb x b) (hya : G.IsLink fa y a)
    (hyb : G.IsLink fb y b) (hza : G.IsLink ga z a) (hzb : G.IsLink gb z b)
    {q : α × Fin 2 → K}
    (hq : LinearIndependent K ![pencilPicturePoint q x, pencilPicturePoint q y,
      pencilPicturePoint q z])
    (h : α → K) (F : BodyHingeFramework K 2 α β) (normal : α → Fin 4 → K) :
    ¬ IsNondegPencilRealization G F normal (pencilConfigPoint q h) := by
  have hq' : LinearIndependent K (fun i => pencilPicturePoint q (![x, y, z] i)) := by
    convert hq using 1
    funext i; fin_cases i <;> rfl
  have hLI := linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint h hq'
  refine not_isNondegPencilRealization_of_two_hubs_three_common hab ha hb hxa hxb hya hyb hza hzb
    ?_
  convert hLI using 1
  funext i; fin_cases i <;> rfl

/-! ## Collineations, and scaling and affine shifts of the heights, keep the rank -/

/-- **A collineation of the points is a change of screw coordinates of the point-join framework** (a
step of `lem:pencil-rank-collineation`): applying an invertible linear map `g` of `K⁴` to every
point replaces each join `p_u ∧ p_v` by `g p_u ∧ g p_v`, its image under the induced automorphism of
the screw space (`BodyHingeFramework.screwEquivOfLinearEquiv_mk_extensor`). -/
theorem pointJoinFramework_comp_eq_mapExtensor (G : Graph α β) (ends : β → α × α)
    (p : α → Fin 4 → K) (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) :
    pointJoinFramework G ends (fun v => g (p v))
      = (pointJoinFramework G ends p).mapExtensor
          (BodyHingeFramework.screwEquivOfLinearEquiv g) := by
  have hsupp : (pointJoinFramework G ends (fun v => g (p v))).supportExtensor
      = ((pointJoinFramework G ends p).mapExtensor
          (BodyHingeFramework.screwEquivOfLinearEquiv g)).supportExtensor := by
    funext e
    simp only [BodyHingeFramework.mapExtensor_supportExtensor, pointJoinFramework,
      BodyHingeFramework.screwEquivOfLinearEquiv_mk_extensor]
    congr 2
    funext i; fin_cases i <;> rfl
  exact congrArg (BodyHingeFramework.mk (k := 2) G) hsupp

/-- **A collineation of the normals preserves the rank** (`lem:pencil-rank-collineation`): if the
panel normals `p'` are the images of `p` under one invertible linear map `g` of `K⁴` at every body
of `G`, the panel-hinge frameworks with normals `p` and with normals `p'` have the same row rank.
Both are `ofNormals` frameworks, whose hinge at a link is the polarity image of the join of its two
ends' normals (`ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework`); `g` takes one join to the
image of the other under an automorphism of the screw space
(`pointJoinFramework_comp_eq_mapExtensor`), and an automorphism keeps the rank
(`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`). Scaling the heights and adding a
globally affine height is the case of
`Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts` below. -/
theorem PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv {G : Graph α β}
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends)
    (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) {p p' : α → Fin 4 → K}
    (hp : ∀ w ∈ V(G), p' w = g (p w)) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun x => p' x.1 x.2)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun x => p x.1 x.2)).toBodyHinge.rigidityRows) := by
  have hspan : Submodule.span K (pointJoinFramework G ends p').rigidityRows
      = Submodule.span K (pointJoinFramework G ends (fun w => g (p w))).rigidityRows :=
    span_rigidityRows_eq_of_supportExtensor_agree _ _ rfl fun e u v he => by
      have h0 := hends.isLink he
      simp only [pointJoinFramework, hp _ h0.left_mem, hp _ h0.right_mem]
  rw [ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework G ends p',
    BodyHingeFramework.finrank_span_rigidityRows_mapExtensor, hspan,
    pointJoinFramework_comp_eq_mapExtensor,
    BodyHingeFramework.finrank_span_rigidityRows_mapExtensor,
    ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework G ends p,
    BodyHingeFramework.finrank_span_rigidityRows_mapExtensor]

/-- **Scaling the heights and adding a globally affine height keep the rank**
(`lem:pencil-rank-scale-shift`): for `t ≠ 0` and `a ∈ Aff(q)` (`Graph.affineLifts`), the
configurations `(q, z)` and `(q, t • z + a)` have the same row rank at `ofNormals` of their points.
With `a_w = h ⬝ᵥ (x_w, y_w, 1)` on `V(G)`, the invertible linear map
`(ξ, η, ζ, ω) ↦ (ξ, η, t ζ + h ⬝ᵥ (ξ, η, ω), ω)` of `K⁴` takes `p_w` to the point of
`(q, t • z + a)` at every body `w` of `G`, and
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv` applies. -/
theorem _root_.Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts {G : Graph α β}
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends)
    (q : α × Fin 2 → K) (z : α → K) {t : K} (ht : t ≠ 0) {a : α → K}
    (ha : a ∈ G.affineLifts q) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun p => pencilConfigPoint q (t • z + a) p.1 p.2)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun p => pencilConfigPoint q z p.1 p.2)).toBodyHinge.rigidityRows) := by
  obtain ⟨h, rfl⟩ := ha
  let f : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun b => ![b 0, b 1, t * b 2 + (h 0 * b 0 + h 1 * b 1 + h 2 * b 3), b 3]
      map_add' := fun b c => by funext i; fin_cases i <;> simp; ring
      map_smul' := fun c b => by funext i; fin_cases i <;> simp; ring }
  let f' : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun b => ![b 0, b 1, t⁻¹ * (b 2 - (h 0 * b 0 + h 1 * b 1 + h 2 * b 3)), b 3]
      map_add' := fun b c => by funext i; fin_cases i <;> simp; ring
      map_smul' := fun c b => by funext i; fin_cases i <;> simp; ring }
  let g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := LinearEquiv.ofLinearMap f f'
    (LinearMap.ext fun b => funext fun i => by fin_cases i <;> simp [f, f']; field_simp; ring)
    (LinearMap.ext fun b => funext fun i => by fin_cases i <;> simp [f, f']; field_simp)
  have hg : ∀ w ∈ V(G),
      g (pencilConfigPoint q z w) = pencilConfigPoint q (t • z + G.affineLiftMap q h) w := by
    intro w hw
    funext i
    fin_cases i <;> simp [g, f, pencilConfigPoint, pencilPicturePoint, hw, dotProduct,
      Fin.sum_univ_three]
  exact PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv hends g
    (fun w hw => (hg w hw).symm)

/-! ## Coplanarity is linear in the heights (`lem:pencil-condition-linear`) -/

/-- **Coplanar closed neighbourhoods force `z ∈ L(q)` over an admissible picture** (the converse
half of `lem:pencil-condition-linear`): if a height `z` vanishes off `V(G)` and, at every body `v`
of `G`, some nonzero `n : K⁴` is orthogonal to the configuration point of every member of the closed
neighbourhood of `v`, then `z ∈ L(q)`.

Write `n ⬝ᵥ p_w` as `(n₀, n₁, n₃) ⬝ᵥ (x_w, y_w, 1) + n₂ z_w`. Admissibility gives, at `v`, three
members of the closed neighbourhood with independent picture points. If `n₂ = 0`, the relation at
each of them makes `(n₀, n₁, n₃)` orthogonal to its picture point, so it vanishes
(`LinearIndependent.eq_zero_of_forall_dotProduct_eq_zero`), and so does `n`, a contradiction. So
`n₂ ≠ 0`, and solving the relation for `z_w` gives the affine coefficients
`h = -(n₂)⁻¹ • (n₀, n₁, n₃)` of `L(q)` at `v`. -/
theorem _root_.Graph.IsAdmissiblePicture.mem_liftingSpace_of_coplanar {G : Graph α β}
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {z : α → K}
    (hs : ∀ w ∉ V(G), z w = 0)
    (hcop : ∀ v ∈ V(G), ∃ n : Fin 4 → K, n ≠ 0 ∧
      ∀ w ∈ G.closedNbhd v, n ⬝ᵥ pencilConfigPoint q z w = 0) :
    z ∈ G.liftingSpace q := by
  refine ⟨hs, fun v hv => ?_⟩
  obtain ⟨n, hn, hnw⟩ := hcop v hv
  obtain ⟨t, ht, hli⟩ := hq.2 v hv
  have hexp : ∀ w, n ⬝ᵥ pencilConfigPoint q z w =
      ![n 0, n 1, n 3] ⬝ᵥ pencilPicturePoint q w + n 2 * z w := by
    intro w
    simp [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, pencilConfigPoint,
      pencilPicturePoint]
    ring
  have hn2 : n 2 ≠ 0 := by
    intro h2
    have h3 : ![n 0, n 1, n 3] = 0 := hli.eq_zero_of_forall_dotProduct_eq_zero fun i => by
      have := hnw (t i) (ht i)
      rwa [hexp, h2, zero_mul, add_zero] at this
    apply hn
    funext i
    fin_cases i
    · simpa using congr_fun h3 0
    · simpa using congr_fun h3 1
    · exact h2
    · simpa using congr_fun h3 2
  refine ⟨-(n 2)⁻¹ • ![n 0, n 1, n 3], fun w hw => ?_⟩
  have := hnw w hw
  rw [hexp] at this
  rw [smul_dotProduct, smul_eq_mul]
  field_simp
  linear_combination this

/-- **`z ∈ L(q)` exactly when every closed neighbourhood is coplanar, over an admissible picture**
(`lem:pencil-condition-linear`, its first claim): a height `z` that vanishes off `V(G)` lies in
`L(q)` exactly when, at every body of `G`, the configuration points of the closed neighbourhood are
orthogonal to a nonzero vector. The converse is
`Graph.IsAdmissiblePicture.mem_liftingSpace_of_coplanar`; the direct implication takes at `v` the
plane normal (`pencilNormalOfPicture`) of the three members that admissibility gives, nonzero by
`linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint` and orthogonal to the
whole closed neighbourhood by `dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd`. -/
theorem _root_.Graph.IsAdmissiblePicture.mem_liftingSpace_iff_coplanar {G : Graph α β}
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {z : α → K}
    (hs : ∀ w ∉ V(G), z w = 0) :
    z ∈ G.liftingSpace q ↔ ∀ v ∈ V(G), ∃ n : Fin 4 → K, n ≠ 0 ∧
      ∀ w ∈ G.closedNbhd v, n ⬝ᵥ pencilConfigPoint q z w = 0 := by
  refine ⟨fun hz v hv => ?_, hq.mem_liftingSpace_of_coplanar hs⟩
  obtain ⟨t, ht, hli⟩ := hq.2 v hv
  refine ⟨pencilNormalOfPicture q z (fun _ => t) v, ?_, fun w hw => ?_⟩
  · exact (pencilNormalOfPicture_ne_zero_iff q z _ v).mpr
      (linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint z hli)
  · exact dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd hz hv (sel := fun _ => t)
      ht hw

/-- **Every nonzero normal of a closed neighbourhood is a multiple of the interpolant**
(`lem:pencil-condition-linear`, its second claim): over an admissible picture, at a body `v` where
`z` agrees on the closed neighbourhood with the affine function `h`, every nonzero `n : K⁴`
orthogonal to the points of the whole closed neighbourhood is a nonzero multiple of
`(h₀, h₁, -1, h₂)`. So its height coordinate is nonzero (the plane is not vertical), and `h`
determines it up to a scalar (the plane is unique).

Both `n` and the interpolant `m = (h₀, h₁, -1, h₂)` lie in the space `W` of vectors orthogonal to
the three independent configuration points that admissibility gives at `v` (`n` by hypothesis, `m`
from `hh`). `W` is one-dimensional (`finrank_toDualPerp_triple_eq`), so the nonzero `m` spans it
(`Submodule.eq_of_le_of_finrank_eq`), and `n` is a multiple of `m`. -/
theorem _root_.Graph.IsAdmissiblePicture.exists_smul_eq_interpolant {G : Graph α β}
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {z : α → K} {v : α} (hv : v ∈ V(G))
    {h : Fin 3 → K} (hh : ∀ w ∈ G.closedNbhd v, z w = h ⬝ᵥ pencilPicturePoint q w)
    {n : Fin 4 → K} (hn : n ≠ 0)
    (hnw : ∀ w ∈ G.closedNbhd v, n ⬝ᵥ pencilConfigPoint q z w = 0) :
    ∃ c : K, c ≠ 0 ∧ n = c • ![h 0, h 1, -1, h 2] := by
  obtain ⟨t, ht, hli⟩ := hq.2 v hv
  set m : Fin 4 → K := ![h 0, h 1, -1, h 2] with hmdef
  have hLIc : LinearIndependent K (fun i => pencilConfigPoint q z (t i)) :=
    linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint z hli
  have hm : m ≠ 0 := fun h0 => by simpa [hmdef] using congr_fun h0 2
  set W : Submodule K (Fin 4 → K) := ⨅ j : Fin 3, LinearMap.ker
      ((Pi.basisFun K (Fin 4)).toDual.flip ((fun i => pencilConfigPoint q z (t i)) j))
    with hWdef
  have hWdim : Module.finrank K W = 1 := finrank_toDualPerp_triple_eq hLIc
  have hmemW : ∀ x : Fin 4 → K, x ∈ W ↔ ∀ j, x ⬝ᵥ pencilConfigPoint q z (t j) = 0 := by
    intro x
    simp only [hWdef, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
      piBasisFun_toDual_eq_dotProduct]
  have hnmem : n ∈ W := (hmemW n).mpr fun j => hnw _ (ht j)
  have hmmem : m ∈ W := by
    rw [hmemW]
    intro j
    have := hh _ (ht j)
    simp only [hmdef, pencilConfigPoint, pencilPicturePoint, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three] at this ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this ⊢
    rw [this]; ring
  have hspan : Submodule.span K ({m} : Set (Fin 4 → K)) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; simpa using hmmem
    · rw [hWdim, finrank_span_singleton hm]
  rw [← hspan] at hnmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hnmem
  exact ⟨c, fun hc0 => hn (by rw [← hc, hc0, zero_smul]), hc.symm⟩

/-! ## Lifted pictures lose nothing (`lem:pencil-lifted-lose-nothing`)

A pencil realization with independent points at adjacent bodies and three independent points in
every closed neighbourhood is, up to an invertible linear map of `K⁴` and a scalar at each body, the
pencil realization of a configuration over an admissible picture with its height in `L(q)`, and it
has that configuration's rank. -/

/-- **A framework whose hinges pass through independent points has the rank of their joins** (a
step of `lem:pencil-lifted-lose-nothing`): if every hinge of `F` is nonzero and, at every link
`e = uv` of `G`, passes through the points `p u` and `p v` (`ExtensorThroughPoint`), which are
linearly independent, then `F` has the row rank of the point-join framework of `p`
(`pointJoinFramework`). The hinge at `e` is the extensor of two vectors whose span contains both
points, so the join of the two points is a multiple of it
(`exists_smul_extensor_eq_of_mem_span_range_grade`), nonzero as the points are independent. The
motions read only the span of each hinge
(`BodyHingeFramework.infinitesimalMotions_eq_of_isLink_span_supportExtensor`), and the row space is
the annihilator of the motions
(`BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq`).
It is asked of the pair `ends e` only, whatever the order in which `ends` records the two ends. -/
theorem BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework [Finite α]
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} (hgraph : F.graph = G)
    (hne : ∀ e, F.supportExtensor e ≠ 0) {p : α → Fin 4 → K}
    (hthrough : ∀ e u v, G.IsLink e u v →
      ExtensorThroughPoint (F.supportExtensor e) (p u) ∧
      ExtensorThroughPoint (F.supportExtensor e) (p v))
    (hadj : ∀ e u v, G.IsLink e u v → LinearIndependent K ![p u, p v])
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends) :
    Module.finrank K (Submodule.span K F.rigidityRows)
      = Module.finrank K (Submodule.span K (pointJoinFramework G ends p).rigidityRows) := by
  rw [BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq F
    (pointJoinFramework G ends p)
    (BodyHingeFramework.infinitesimalMotions_eq_of_isLink_span_supportExtensor F _ hgraph.symm
      fun e u v he => ?_)]
  have he' : G.IsLink e (ends e).1 (ends e).2 := hends.isLink (hgraph ▸ he)
  obtain ⟨⟨r, hr, hr1⟩, ⟨r', hr', hr2⟩⟩ := hthrough e _ _ he'
  have hrne : extensor r ≠ 0 := fun h0 => hne e (ScrewSpace.ext (by rw [hr, h0]; rfl))
  have hrLI : LinearIndependent K r := (extensor_ne_zero_iff_linearIndependent r).mp hrne
  have hspan : Submodule.span K (Set.range r') = Submodule.span K (Set.range r) :=
    span_range_eq_of_extensor_eq hrne (hr.symm.trans hr')
  obtain ⟨c, hc⟩ := exists_smul_extensor_eq_of_mem_span_range_grade
    ![p (ends e).1, p (ends e).2] r hrLI
    (Fin.forall_fin_two.mpr ⟨hr1, hspan ▸ hr2⟩)
  have hjne : extensor ![p (ends e).1, p (ends e).2] ≠ 0 :=
    (extensor_ne_zero_iff_linearIndependent _).mpr (hadj e _ _ he')
  have hc0 : c ≠ 0 := fun h0 => hjne (by rw [← hc, h0, zero_smul])
  have heq : (pointJoinFramework G ends p).supportExtensor e = c • F.supportExtensor e := by
    apply ScrewSpace.ext
    rw [ScrewSpace.val_smul, hr, hc]
    rfl
  rw [heq]
  exact Submodule.span_singleton_smul_eq hc0.isUnit _

/-- **A vertical direction and a plane at infinity** (a step of `lem:pencil-lifted-lose-nothing`,
the choice of the point `o` and the plane `H` of its proof): given finitely many nonzero points
`p i` and nonzero normals `n i` of `K⁴` with `p i` in the plane `(n i)^⊥`, over an infinite field,
there are a vector `o` in none of these planes and an invertible linear map `g` of `K⁴` such that
every `g (p i)` has a nonzero last coordinate and `g x` has only its height coordinate nonzero
(`g x 0 = g x 1 = g x 3 = 0`) only if `x` is a multiple of `o`.

The vector `o` is a non-root of the product of the linear forms of the `n i` and of the height
coordinate (`MvPolynomial.exists_eval_ne_zero`), so `o 2 ≠ 0`. The shear `f₀` subtracts from `x`
the multiple `(x 2 / o 2) • o` and records `x 2 / o 2` as the height; its other three coordinates
vanish only on the multiples of `o`. At a point `p i` they do not all vanish: `p i` would be a
multiple of `o` and lie in `(n i)^⊥`, so it would be zero. So an invertible map `B` of `K³` gives
all these triples a nonzero last coordinate
(`BodyHingeFramework.exists_linearEquiv_forall_last_ne_zero`, `lem:simultaneous-affine-position`),
and `g` applies `B` to the three coordinates and keeps the height. -/
theorem exists_linearEquiv_last_ne_zero_of_dotProduct [Infinite K] {ι : Type*} [Finite ι]
    (p n : ι → Fin 4 → K) (hp : ∀ i, p i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (hpn : ∀ i, p i ⬝ᵥ n i = 0) :
    ∃ (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (o : Fin 4 → K),
      (∀ i, g (p i) 3 ≠ 0) ∧ (∀ i, o ⬝ᵥ n i ≠ 0) ∧
      ∀ x, g x 0 = 0 → g x 1 = 0 → g x 3 = 0 → ∃ s : K, x = s • o := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- The direction `o`: a non-root of the product of the linear forms of the normals and of `e₂`.
  set w : Option ι → Fin 4 → K := fun i => i.elim (Pi.single 2 1) n with hwdef
  have hw : ∀ i, w i ≠ 0 := by
    rintro (_ | i)
    exacts [fun h0 => by simpa [hwdef] using congr_fun h0 2, hn i]
  have hPne : (∏ i, BodyHingeFramework.linForm (k := 2) (w i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => BodyHingeFramework.linForm_ne_zero (hw i)
  obtain ⟨o, ho⟩ := MvPolynomial.exists_eval_ne_zero hPne
  have hoe : ∀ i, w i ⬝ᵥ o ≠ 0 := by
    intro i h0
    apply ho
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [BodyHingeFramework.linForm_eval]
    exact h0
  have ho2 : o 2 ≠ 0 := by simpa [hwdef] using hoe none
  have hon : ∀ i, o ⬝ᵥ n i ≠ 0 := fun i => by
    rw [dotProduct_comm]
    exact hoe (some i)
  -- The shear `g₀` that takes `o` to `e₂` and keeps the other coordinates modulo `o`.
  let f₀ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![x 0 - x 2 * (o 2)⁻¹ * o 0, x 1 - x 2 * (o 2)⁻¹ * o 1, x 2 * (o 2)⁻¹,
        x 3 - x 2 * (o 2)⁻¹ * o 3]
      map_add' := fun b c => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c b => by funext i; fin_cases i <;> simp <;> ring }
  have hker₀ : ∀ x, f₀ x 0 = 0 → f₀ x 1 = 0 → f₀ x 3 = 0 → x = (x 2 * (o 2)⁻¹) • o := by
    intro x h0 h1 h3
    simp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h3
    funext i
    fin_cases i
    · simpa using sub_eq_zero.mp h0
    · simpa using sub_eq_zero.mp h1
    · simp; field_simp
    · simpa using sub_eq_zero.mp h3
  -- The picture points before the change of the plane at infinity are nonzero.
  let drop : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun a => ![a 0, a 1, a 3]
      map_add' := fun a b => by funext i; fin_cases i <;> rfl
      map_smul' := fun c a => by funext i; fin_cases i <;> rfl }
  have hdrop : ∀ i, drop (f₀ (p i)) ≠ 0 := by
    intro i h0
    have hx := hker₀ (p i) (by simpa [drop] using congr_fun h0 0)
      (by simpa [drop] using congr_fun h0 1) (by simpa [drop] using congr_fun h0 2)
    have hs : p i 2 * (o 2)⁻¹ = 0 := by
      have h := hpn i
      rw [hx, smul_dotProduct, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (hon i)
    exact hp i (by rw [hx, hs, zero_smul])
  obtain ⟨B, hB⟩ := BodyHingeFramework.exists_linearEquiv_forall_last_ne_zero (k := 1)
    (fun i => drop (f₀ (p i))) hdrop
  let f : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![B (drop (f₀ x)) 0, B (drop (f₀ x)) 1, f₀ x 2, B (drop (f₀ x)) 2]
      map_add' := fun b c => by funext i; fin_cases i <;> simp
      map_smul' := fun c b => by funext i; fin_cases i <;> simp }
  have hfapply : ∀ x, f x = ![B (drop (f₀ x)) 0, B (drop (f₀ x)) 1, f₀ x 2, B (drop (f₀ x)) 2] :=
    fun _ => rfl
  have hfker : ∀ x, f x 0 = 0 → f x 1 = 0 → f x 3 = 0 → ∃ s : K, x = s • o := by
    intro x h0 h1 h3
    rw [hfapply] at h0 h1 h3
    have hBz : B (drop (f₀ x)) = 0 := by
      funext i
      fin_cases i
      exacts [by simpa using h0, by simpa using h1, by simpa using h3]
    have hdz : drop (f₀ x) = 0 := by simpa using hBz
    exact ⟨_, hker₀ x (by simpa [drop] using congr_fun hdz 0)
      (by simpa [drop] using congr_fun hdz 1) (by simpa [drop] using congr_fun hdz 2)⟩
  have hfinj : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨s, rfl⟩ := hfker x (by rw [hx]; rfl) (by rw [hx]; rfl) (by rw [hx]; rfl)
    have h2 : f (s • o) 2 = 0 := by rw [hx]; rfl
    rw [hfapply] at h2
    rw [show s = 0 by simpa [f₀, ho2] using h2, zero_smul]
  refine ⟨LinearEquiv.ofInjectiveEndo f (LinearMap.ker_eq_bot.mp hfinj), o, fun i => ?_, hon, ?_⟩
  · rw [LinearEquiv.coe_ofInjectiveEndo, hfapply]
    exact hB i
  · intro x
    rw [LinearEquiv.coe_ofInjectiveEndo]
    exact hfker x

/-- **Lifted pictures lose nothing** (`lem:pencil-lifted-lose-nothing`): over an infinite field
and with finitely many bodies, let a pencil realization of `G` have linearly independent points at
the two ends of every link, and at every body three members of the closed neighbourhood with
linearly independent points. Then an invertible linear map `g` of `K⁴` takes each point, up to a
nonzero scalar `c v`, to the configuration point of a configuration `(q, z)` over an admissible
picture `q` with `z ∈ L(q)`, and the realization has the row rank of the configuration framework
`pencilConfigFramework G ends q z`, the pencil realization of the lifted picture `(q, z)`
(`Graph.IsAdmissiblePicture.hasPencilPanelRealization_pencilConfigFramework`). The hypotheses hold
at every such configuration framework, so they characterize the pencil realizations that a
collineation takes to a lifted picture. They exclude loops; `G` need not be simple.

`exists_linearEquiv_last_ne_zero_of_dotProduct` gives `g` and a vector `o` in no panel. The picture
and the height are read off `g (point v)`, divided by its last coordinate `c v`. The points of a
closed neighbourhood lie in the panel of its body (`dotProduct_normal_eq_zero_of_mem_closedNbhd`),
on which forgetting the height of `g x` is injective, as it vanishes only on the multiples of `o`;
so independent points of a closed neighbourhood have independent picture points
(`LinearIndependent.map`), which gives both conditions of admissibility. The vector `n` with
`n ⬝ᵥ y = normal v ⬝ᵥ g.symm y` is nonzero and orthogonal to the configuration points of the closed
neighbourhood of `v`, so `z ∈ L(q)` (`Graph.IsAdmissiblePicture.mem_liftingSpace_of_coplanar`).
Both frameworks have the rank of the joins of their points
(`BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework`; the hinges of the
configuration framework pass through the vectors `g (point v)`, multiples of its points), and `g`
takes one point-join framework to the other by an automorphism of the screw space
(`pointJoinFramework_comp_eq_mapExtensor`,
`BodyHingeFramework.finrank_span_rigidityRows_mapExtensor`). -/
theorem HasPencilPanelRealization.exists_liftedPicture [Infinite K] [Finite α]
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point)
    (hadj : ∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v])
    (hnbhd : ∀ v ∈ V(G), ∃ t : Fin 3 → α, (∀ i, t i ∈ G.closedNbhd v) ∧
      LinearIndependent K (fun i => point (t i)))
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends) :
    ∃ (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (c : α → K) (q : α × Fin 2 → K) (z : α → K),
      G.IsAdmissiblePicture q ∧ z ∈ G.liftingSpace q ∧
      (∀ v ∈ V(G), c v ≠ 0 ∧ g (point v) = c v • pencilConfigPoint q z v) ∧
      Module.finrank K (Submodule.span K F.rigidityRows)
        = Module.finrank K (Submodule.span K (pencilConfigFramework G ends q z).rigidityRows) := by
  classical
  obtain ⟨⟨hgraph, hnne, hCne, -⟩, hpne, hpn, hthrough⟩ := id h
  obtain ⟨g, o, hg3, hon, hker⟩ := exists_linearEquiv_last_ne_zero_of_dotProduct
    (fun i : V(G) => point i) (fun i : V(G) => normal i) (fun i => hpne i i.2)
    (fun i => hnne i i.2) (fun i => hpn i i.2)
  set c : α → K := fun v => g (point v) 3 with hcdef
  set q : α × Fin 2 → K := fun x => (c x.1)⁻¹ * g (point x.1) (![0, 1] x.2) with hqdef
  set z : α → K := fun v => if v ∈ V(G) then (c v)⁻¹ * g (point v) 2 else 0 with hzdef
  have hc : ∀ v ∈ V(G), c v ≠ 0 := fun v hv => hg3 ⟨v, hv⟩
  have hgp : ∀ v ∈ V(G), g (point v) = c v • pencilConfigPoint q z v := by
    intro v hv
    have h3 : g (point v) 3 ≠ 0 := hc v hv
    funext i
    fin_cases i <;> simp [pencilConfigPoint, hqdef, hzdef, hv, hcdef] <;> field_simp
  -- Independent points of a closed neighbourhood have independent picture points.
  let drop : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun a => ![a 0, a 1, a 3]
      map_add' := fun a b => by funext i; fin_cases i <;> rfl
      map_smul' := fun c a => by funext i; fin_cases i <;> rfl }
  have hpic : ∀ w ∈ V(G), pencilPicturePoint q w = (drop ∘ₗ g.toLinearMap) ((c w)⁻¹ • point w) := by
    intro w hw
    have := hc w hw
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, hgp w hw, map_smul, map_smul,
      smul_smul, inv_mul_cancel₀ this, one_smul]
    funext i
    fin_cases i <;> rfl
  have hLI : ∀ v ∈ V(G), ∀ {m : ℕ} (t : Fin m → α), (∀ i, t i ∈ G.closedNbhd v) →
      LinearIndependent K (fun i => point (t i)) →
      LinearIndependent K (fun i => pencilPicturePoint q (t i)) := by
    intro v hv m t ht hli
    have htV : ∀ i, t i ∈ V(G) := fun i => Graph.closedNbhd_subset_vertexSet hv (ht i)
    have hu : LinearIndependent K (fun i => (c (t i))⁻¹ • point (t i)) :=
      hli.units_smul (fun i => (Units.mk0 (c (t i)) (hc _ (htV i)))⁻¹)
    have hdisj : Disjoint (Submodule.span K (Set.range fun i => (c (t i))⁻¹ • point (t i)))
        (LinearMap.ker (drop ∘ₗ g.toLinearMap)) := by
      rw [Submodule.disjoint_def]
      intro x hx hxk
      have hxn : x ⬝ᵥ normal v = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          rw [smul_dotProduct, dotProduct_normal_eq_zero_of_mem_closedNbhd h hv (ht i), smul_zero]
        · exact zero_dotProduct _
        · intro a b _ _ ha hb
          rw [add_dotProduct, ha, hb, add_zero]
        · intro a b _ hb
          rw [smul_dotProduct, hb, smul_zero]
      have hxk' : drop (g x) = 0 := hxk
      obtain ⟨s, rfl⟩ := hker x (by simpa [drop] using congr_fun hxk' 0)
        (by simpa [drop] using congr_fun hxk' 1) (by simpa [drop] using congr_fun hxk' 2)
      rw [smul_dotProduct, smul_eq_mul] at hxn
      rw [(mul_eq_zero.mp hxn).resolve_right (hon ⟨v, hv⟩), zero_smul]
    have := hu.map hdisj
    convert this using 1
    funext i
    exact hpic _ (htV i)
  have hq : G.IsAdmissiblePicture q := by
    refine ⟨fun e u v he huv => ?_, fun v hv => ?_⟩
    · have hli : LinearIndependent K (fun i => point (![u, v] i)) := by
        convert hadj e u v he using 1
        funext i; fin_cases i <;> rfl
      have := (hLI v he.right_mem ![u, v]
        (Fin.forall_fin_two.mpr ⟨Or.inr ⟨e, he.symm⟩, Or.inl rfl⟩) hli).injective
      exact absurd (this (a₁ := 0) (a₂ := 1) huv) (by decide)
    · obtain ⟨t, ht, hli⟩ := hnbhd v hv
      exact ⟨t, ht, hLI v hv t ht hli⟩
  have hz : z ∈ G.liftingSpace q := by
    refine hq.mem_liftingSpace_of_coplanar (fun w hw => by simp [hzdef, hw]) fun v hv => ?_
    set ψ : (Fin 4 → K) →ₗ[K] K := (dotProductBilin K K (normal v)) ∘ₗ g.symm.toLinearMap
      with hψdef
    have hψ : ∀ y, ψ y = normal v ⬝ᵥ g.symm y := fun _ => rfl
    set n : Fin 4 → K := fun i => ψ (fun j => if i = j then 1 else 0) with hndef
    have hny : ∀ y, n ⬝ᵥ y = ψ y := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ ψ y]
      simp only [dotProduct, hndef, smul_eq_mul, mul_comm]
    refine ⟨n, fun h0 => hnne v hv ?_, fun w hw => ?_⟩
    · funext i
      have := hny (g (Pi.single i 1))
      rw [h0, zero_dotProduct, hψ, LinearEquiv.symm_apply_apply] at this
      simpa using this.symm
    · have hwV := Graph.closedNbhd_subset_vertexSet hv hw
      have hcw := hc w hwV
      have hP : pencilConfigPoint q z w = (c w)⁻¹ • g (point w) := by
        rw [hgp w hwV, smul_smul, inv_mul_cancel₀ hcw, one_smul]
      rw [hny, hP, map_smul, hψ, LinearEquiv.symm_apply_apply, dotProduct_comm,
        dotProduct_normal_eq_zero_of_mem_closedNbhd h hv hw, smul_zero]
  refine ⟨g, c, q, z, hq, hz, fun v hv => ⟨hc v hv, hgp v hv⟩, ?_⟩
  -- The rank: both frameworks have the rank of the joins of their points, and `g` takes one family
  -- of points to the other up to scalars.
  have hsel : ∀ v ∈ V(G), ∃ t : Fin 3 → α, (∀ i, t i ∈ G.closedNbhd v) ∧
      LinearIndependent K (fun i => pencilPicturePoint q (t i)) := hq.2
  choose! sel hsel' using hsel
  have hreal := hq.hasPencilPanelRealization_pencilConfigFramework hends hz (sel := sel) hsel'
  have hthrough' : ∀ e u v, G.IsLink e u v →
      ExtensorThroughPoint ((pencilConfigFramework G ends q z).supportExtensor e) (g (point u)) ∧
      ExtensorThroughPoint ((pencilConfigFramework G ends q z).supportExtensor e)
        (g (point v)) := by
    intro e u v he
    obtain ⟨⟨r, hr, hr1⟩, ⟨r', hr', hr2⟩⟩ := hreal.2.2.2 e u v he
    rw [hgp u he.left_mem, hgp v he.right_mem]
    exact ⟨⟨r, hr, Submodule.smul_mem _ _ hr1⟩, ⟨r', hr', Submodule.smul_mem _ _ hr2⟩⟩
  have hadj' : ∀ e u v, G.IsLink e u v →
      LinearIndependent K ![g (point u), g (point v)] := by
    intro e u v he
    have := (hadj e u v he).map' g.toLinearMap g.ker
    convert this using 1
    funext i; fin_cases i <;> rfl
  rw [BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework hgraph hCne hthrough hadj
      hends,
    BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework
      (pencilConfigFramework_graph G ends q z) hreal.1.2.2.1 hthrough' hadj' hends,
    pointJoinFramework_comp_eq_mapExtensor,
    BodyHingeFramework.finrank_span_rigidityRows_mapExtensor]

end CombinatorialRigidity.Molecular
