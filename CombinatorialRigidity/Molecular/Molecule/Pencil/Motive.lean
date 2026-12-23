/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.Combinatorics.Graph.Delete
public import CombinatorialRigidity.Molecular.MeetHyperplanes
public import CombinatorialRigidity.Mathlib.Algebra.Module.Submodule.Union
public import CombinatorialRigidity.Molecular.GenericLift.HingeGeneric
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Statement

/-!
# Nondegenerate pencil realizations and the conditioned pair

The closed neighbourhoods (`def:pencil-closed-nbhd`, in `sec:pencil-hinge-of-edge`) and the
definition of a nondegenerate pencil realization by points (`def:pencil-nondegenerate`, in
`sec:pencil-realization-three`), and the facts about them that the induction of the conditioned pair
uses. A pencil hub is a body of degree at least three, and a pencil realization is nondegenerate
when the points at the two ends of every link are independent, the normals of the hubs
among each body and its neighbours are independent, and, at each body that is not a hub, the points
of the body and its neighbours are independent (`def:pencil-nondegenerate`). The conditioned pair
asks of a multigraph a pencil realization at the deficiency rank, an adjacent-distinct one when it
is simple, and, of a simple graph, a nondegenerate one at the deficiency rank exactly when it
satisfies the two hub conditions (`def:pencil-nondegenerate`, `thm:pencil-realization-theorem`).

The file also proves that a nondegenerate realization restricts to a subgraph, except at a hub of
the graph that is not one of the subgraph; that the point of a body is orthogonal to the normals of
its closed neighbourhood, so that a feasible graph has at most three members in each closed
hub-neighbourhood and no triangle with two hubs (`lem:pencil-nondegenerate-necessary`); and that two
hubs with three common neighbours whose points are independent have no nondegenerate realization
(`lem:pencil-three-common-neighbours`). The last sections compare the degrees and neighbourhoods
of a graph with those of the sides of a cut crossed by at most one edge, for the cut cases of the
lift in every dimension (`lem:pencil-lift-two-sides`, `lem:pencil-lift-cut-edge`): a side with
the far end of the crossing edge, and a side that no edge leaves.

## Main definitions

* `Graph.closedNbhd` and `Graph.closedHubNbhd`: the closed neighbourhood `N[v]` and its bodies of
  degree at least three `N_{≥3}[v]` (`def:pencil-closed-nbhd`), with `Graph.PencilHub`, a body of
  degree at least three.
* `Graph.PencilHubConditions`: the two conditions on the hubs of claim (c) of
  `thm:pencil-realization-theorem`.
* `IsNondegPencilRealization` and `PencilNondegFeasible`: nondegenerate pencil realizations and
  nondegeneracy-feasibility (`def:pencil-nondegenerate`).
* `HasNondegPencilRealization`: a generic pencil realization, a nondegenerate one at the
  deficiency rank (`def:pencil-nondegenerate`).
* `PencilClaims`: the conditioned pair, the three claims of `thm:pencil-realization-theorem`.

## Main results

* `Graph.three_le_ncard_closedNbhd`: in a simple graph, a body of degree at least two has at least
  three members in its closed neighbourhood (`def:pencil-induction-graphs`).
* `dotProduct_point_eq_zero_of_mem_closedNbhd` and `dotProduct_point_eq_zero_of_isLink`: the point
  of a body is orthogonal to the normals of its closed neighbourhood, so the two ends of a link are
  mutually incident (`lem:pencil-mutually-incident`, part (1)).
* `PencilNondegFeasible.hub_conditions`: a feasible graph satisfies `Graph.PencilHubConditions`
  (`lem:pencil-nondegenerate-necessary`).
* `not_isNondegPencilRealization_of_two_hubs_three_common`: two hubs with three common neighbours
  whose points are independent have no nondegenerate realization
  (`lem:pencil-three-common-neighbours`).
* `Graph.deficiency_induce_union_singleton`: the deficiency of a side of a cut crossed by one edge,
  with the far end of that edge, is that of the side plus one (`lem:cut-edge-decomposition`, (3)).
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## Nondegenerate realizations and the conditioned pair

The definitions of `def:pencil-closed-nbhd` and `def:pencil-nondegenerate`, the statement of
`thm:pencil-realization-theorem`, and the bound on closed neighbourhoods behind the hypotheses on
the graphs of the induction (`def:pencil-induction-graphs`). -/

/-- **A pencil hub** (the degree condition of `N_{≥3}[v]` in `def:pencil-closed-nbhd`): a body of
`G` of degree at least three. The pencil condition constrains the hinges at a body only at a hub:
two nonzero hinges in one panel pass through a common nonzero point of it
(`exists_concurrency_point_of_extensorInPanel_pair`). -/
def _root_.Graph.PencilHub (G : Graph α β) (v : α) : Prop :=
  v ∈ V(G) ∧ 3 ≤ G.degree v

/-- **The closed hub-neighbourhood of `v`** (`def:pencil-closed-nbhd`, `N_{≥3}[v]`): the pencil hubs
among `v` and the bodies linked to it. At a pencil realization the point of a body `v` is orthogonal
to the normal of each of them, as to that of every member of the closed neighbourhood
`G.closedNbhd v` (`dotProduct_point_eq_zero_of_mem_closedNbhd`), so that at a nondegenerate one each
closed hub-neighbourhood has at most three members
(`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`). -/
def _root_.Graph.closedHubNbhd (G : Graph α β) (v : α) : Set α :=
  {w | G.PencilHub w ∧ (w = v ∨ ∃ e, G.IsLink e v w)}

/-- **The closed neighbourhood of `v`** (`def:pencil-closed-nbhd`, `N[v]`): `v` and the bodies
linked to it, hubs or not (`G.closedHubNbhd v` keeps the hubs among them).
`IsNondegPencilRealization` asks for independent points on it at each body that is not a hub, where
it has at most three members (`ncard_closedNbhd_le_three_of_not_pencilHub`). -/
def _root_.Graph.closedNbhd (G : Graph α β) (v : α) : Set α :=
  {w | w = v ∨ ∃ e, G.IsLink e v w}

/-- **The two conditions on the hubs** (claim (c) of `thm:pencil-realization-theorem`): (A) every
body of degree at least three has at most two neighbours of degree at least three; and (B) no
triangle contains two bodies of degree at least three. In (B) the triangle is `x, y, z`, three
different bodies with an edge between every two, and `y` and `z` are its two hubs. For a finite
multigraph without loops, (A) says that every closed hub-neighbourhood (`Graph.closedHubNbhd`) has
at most three members, the form that the proofs use
(`Graph.PencilHubConditions.ncard_closedHubNbhd_le_three`, `Graph.ncard_pencilHub_adj_le_two`). A
multigraph with a nondegenerate pencil realization satisfies them
(`PencilNondegFeasible.hub_conditions`, and `GradedPencilNondegFeasible.hub_conditions` in every
dimension). Over an infinite field they are sufficient for a finite multigraph without loops
(`pencilNondegFeasible_iff`). The degree is a natural number, zero where infinitely many edges meet,
so for an infinite multigraph (A) and (B) say less. -/
def _root_.Graph.PencilHubConditions (G : Graph α β) : Prop :=
  (∀ v, G.PencilHub v → {w | G.PencilHub w ∧ G.Adj v w}.ncard ≤ 2) ∧
  (∀ e₁ e₂ e₃ x y z, x ≠ y → y ≠ z → x ≠ z → G.IsLink e₁ x y → G.IsLink e₂ y z →
    G.IsLink e₃ z x → G.PencilHub y → G.PencilHub z → False)

/-- **The closed neighbourhood is the body and its neighbours.** -/
theorem _root_.Graph.closedNbhd_eq_insert (G : Graph α β) (v : α) :
    G.closedNbhd v = insert v (N(G, v)) := rfl

/-- **The closed neighbourhood of a body of `G` lies in `V(G)`** (a step of
`thm:pencil-lifting-space-dim` and of many lemmas of `sec:pencil-claim-c`). -/
theorem _root_.Graph.closedNbhd_subset_vertexSet {G : Graph α β} {v : α} (hv : v ∈ V(G)) :
    G.closedNbhd v ⊆ V(G) := by
  rintro w (rfl | ⟨e, he⟩)
  · exact hv
  · exact he.right_mem

/-- A member of a closed neighbourhood has it in its own: `w ∈ N[v] → v ∈ N[w]`. -/
theorem _root_.Graph.mem_closedNbhd_comm {G : Graph α β} {v w : α} (h : w ∈ G.closedNbhd v) :
    v ∈ G.closedNbhd w := by
  rcases h with rfl | ⟨e, he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, he.symm⟩

/-- **In a simple graph, a body of degree at least two has at least three members in its closed
neighbourhood** (`def:pencil-induction-graphs`): its neighbours, which in a simple graph are as
many as
its degree, and itself, which is none of them, as `G` has no loops. From it
`Graph.SimpleConnectedTwoLeDegree.three_le_ncard_closedNbhd` (`Lifted/Cut.lean`) gives the
bound of the standing hypotheses. -/
theorem _root_.Graph.three_le_ncard_closedNbhd [Finite α] {G : Graph α β} (hS : G.Simple)
    {v : α} (hdeg : 2 ≤ G.degree v) : 3 ≤ (G.closedNbhd v).ncard := by
  have hnot : v ∉ N(G, v) := fun h => by
    obtain ⟨e, he⟩ := h
    exact hS.toLoopless.not_isLoopAt e v he
  have heq : G.closedNbhd v = insert v (N(G, v)) := rfl
  rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _), ← Graph.degree_eq_ncard_adj]
  omega

/-- **A nondegenerate pencil realization** (`def:pencil-nondegenerate`): a pencil realization
(`HasPencilPanelRealization`) of `G` whose points at the two ends of every link are linearly
independent, whose normals are linearly independent on the closed hub-neighbourhood
(`Graph.closedHubNbhd`) of every body, and whose points are linearly independent on the closed
neighbourhood (`Graph.closedNbhd`) of every body that is not a pencil hub. It is the pencil analogue
of the nonparallel realization that Katoh and Tanigawa ask of a simple graph (KT 2011, Theorem 5.5,
p. 670).

The last condition is not asked at a hub: there the points lie in the panel of the body
(`dotProduct_normal_eq_zero_of_mem_closedNbhd`), of dimension `3`, and a hub of a simple graph has
at least four members in its closed neighbourhood. At a body that is not a hub, it follows from the
independence of adjacent points and from the nonzero point of the body, unless the body has two
distinct neighbours. There it asks that the two hinges at the body be distinct lines, which the
first two conditions do not imply: the path on three bodies has a pencil realization whose three
points are distinct and collinear, and both of its hinges are then the line through them. -/
def IsNondegPencilRealization (G : Graph α β) (F : BodyHingeFramework K 2 α β)
    (normal point : α → Fin 4 → K) : Prop :=
  HasPencilPanelRealization G F normal point ∧
  (∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v]) ∧
  (∀ v ∈ V(G), LinearIndepOn K normal (G.closedHubNbhd v)) ∧
  (∀ v ∈ V(G), ¬ G.PencilHub v → LinearIndepOn K point (G.closedNbhd v))

/-- **Nondegeneracy-feasibility** (the existence form of `def:pencil-nondegenerate`, the hypothesis
of `lem:pencil-nondegenerate-necessary`): `G` has a nondegenerate pencil realization
(`IsNondegPencilRealization`) over `K`. Over an infinite field a simple feasible graph has a generic
realization (`pencilClaims_of_nonempty`), and neither condition can be dropped. `K₄` is simple and
not feasible, as each of its closed hub-neighbourhoods has four members
(`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`). Two bodies joined by two edges are
feasible (`exists_isNondegPencilRealization_parallel_pair`, `Pair.lean`) and not simple, and no
nondegenerate realization of them attains the deficiency rank: their points are independent, so both
hinges are the line through them, and the rank is `5`, not `6`. -/
def PencilNondegFeasible (K : Type*) [Field K] (G : Graph α β) : Prop :=
  ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
    IsNondegPencilRealization G F normal point

/-- **A generic pencil realization** (`def:pencil-nondegenerate`, at the deficiency rank of
`def:pencil-deficiency-rank`): a nondegenerate pencil
realization (`IsNondegPencilRealization`) of `G` whose rigidity rows span a space of dimension
`screwDim 2 * (|V(G)| - 1) - G.deficiency n`, in `ℤ`, as in `HasPencilRealization`; the pencil form
of `HasGenericFullRankRealization`. Generic names the property, not an algebraic independence of the
coordinates. -/
def HasNondegPencilRealization (K : Type*) [Field K] (n : ℕ) (G : Graph α β) : Prop :=
  ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
    IsNondegPencilRealization G F normal point ∧
    (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency n

/-- **The conditioned pair** (the statement of `thm:pencil-realization-theorem`): `G` has a pencil
realization at the
deficiency rank (`HasPencilRealization`); if `G` is simple, an adjacent-distinct one
(`HasDistinctPencilRealization`); and if `G` is simple, a generic one (`HasNondegPencilRealization`)
exactly when it satisfies the two hub conditions (`Graph.PencilHubConditions`). So a simple graph
with a nondegenerate realization has a generic one (`PencilNondegFeasible.hub_conditions`). It has
the form of the statement of the induction of KT Theorem 5.5 in `Theorem55.lean`,
`(G.Simple → HasGenericFullRankRealization K k n G) ∧ HasPanelRealization K k n G`, with the hub
conditions in the generic conjunct, and with the adjacent-distinct conjunct.

The adjacent-distinct conjunct asks only that `G` be simple. Two bodies joined by two edges, which
are not simple, have no adjacent-distinct realization at the deficiency rank: both hinges would be
the line through the two points (`HasDistinctPencilRealization`). -/
def PencilClaims (K : Type*) [Field K] (n : ℕ) (G : Graph α β) : Prop :=
  (G.Simple → (G.PencilHubConditions ↔ HasNondegPencilRealization K n G)) ∧
    (G.Simple → HasDistinctPencilRealization K n G) ∧
    HasPencilRealization K n G

/-! ## Restriction to a subgraph

A nondegenerate pencil realization of `G` restricts to a subgraph `H ≤ G`, with the same hinges,
normals and points. The hubs of `H` are hubs of `G`, and its closed hub-neighbourhoods and closed
neighbourhoods lie in those of `G`, so each condition at `H` follows from one at `G`, except the
independence of the points of the closed neighbourhood of a body that is a hub of `G` and not of
`H`, which the realization of `G` does not ask. `IsNondegPencilRealization.mono` takes it as a
hypothesis; `PencilNondegFeasible.mono` gives it at such a body of degree at most one in `H`, and
`exists_isNondegPencilRealization_forall_restrict` (`lem:pencil-nondegenerate-restrict`,
`EveryDimension/Characterization.lean`) chooses a realization of `G` at which it holds for every
subgraph. -/

/-- **A pencil hub of a subgraph is one of the graph**: for `H ≤ G`, a body of `H` is one of `G`
(`Graph.vertexSet_mono`), and its degree in `G` is at least that in `H` (`Graph.degree_mono`, for a
locally finite `G`). -/
theorem _root_.Graph.PencilHub.of_le {G H : Graph α β} [G.LocallyFinite] {v : α}
    (h : H.PencilHub v) (hle : H ≤ G) : G.PencilHub v :=
  ⟨Graph.vertexSet_mono hle h.1, h.2.trans (Graph.degree_mono hle v)⟩

/-- **The closed hub-neighbourhood grows with the graph**: for `H ≤ G`, a hub of `H` is one of `G`
(`Graph.PencilHub.of_le`), and a link of `H` is one of `G` (`Graph.IsLink.of_le`). -/
theorem _root_.Graph.closedHubNbhd_mono {G H : Graph α β} [G.LocallyFinite]
    (hle : H ≤ G) (v : α) : H.closedHubNbhd v ⊆ G.closedHubNbhd v := by
  rintro w ⟨hhub, rfl | ⟨e, hlink⟩⟩
  · exact ⟨hhub.of_le hle, Or.inl rfl⟩
  · exact ⟨hhub.of_le hle, Or.inr ⟨e, hlink.of_le hle⟩⟩

/-- **The closed neighbourhood grows with the graph**: for `H ≤ G`, a link of `H` is one of `G`. -/
theorem _root_.Graph.closedNbhd_mono {G H : Graph α β}
    (hle : H ≤ G) (v : α) : H.closedNbhd v ⊆ G.closedNbhd v := by
  rintro w (rfl | ⟨e, hlink⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hlink.of_le hle⟩

/-- **A nondegenerate pencil realization restricts to a subgraph** (a step of
`lem:pencil-nondegenerate-restrict`): for `H ≤ G`, the framework on `H` with the same supporting
extensors, normals and points is a nondegenerate realization of `H`,
given the independence of the points of the closed neighbourhood in `H` of each body of `H` that is
a hub of `G` and not of `H` (`hdemote`). Each other condition at `H` is one at `G` on a smaller set
(`Graph.closedHubNbhd_mono`, `Graph.closedNbhd_mono`); the realization of `G` asks nothing of the
points at a hub of `G`. -/
theorem IsNondegPencilRealization.mono {G H : Graph α β} [G.LocallyFinite]
    {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (hnd : IsNondegPencilRealization G F normal point) (hle : H ≤ G)
    (hdemote : ∀ v ∈ V(H), G.PencilHub v → ¬ H.PencilHub v →
      LinearIndepOn K point (H.closedNbhd v)) :
    IsNondegPencilRealization H ⟨H, F.supportExtensor⟩ normal point := by
  obtain ⟨⟨⟨-, hnnz, hSnz, hpanel⟩, hpnz, hpinc, hthrough⟩, hadj, hhubLI, hnbhdLI⟩ := hnd
  have hV : V(H) ⊆ V(G) := Graph.vertexSet_mono hle
  refine ⟨⟨⟨rfl, fun v hv => hnnz v (hV hv), hSnz,
      fun e u v hl => hpanel e u v (hl.of_le hle)⟩,
    fun v hv => hpnz v (hV hv), fun v hv => hpinc v (hV hv),
    fun e u v hl => hthrough e u v (hl.of_le hle)⟩,
    fun e u v hl => hadj e u v (hl.of_le hle),
    fun v hv => (hhubLI v (hV hv)).mono (Graph.closedHubNbhd_mono hle v), ?_⟩
  intro v hv hvnothub
  by_cases hGhub : G.PencilHub v
  · exact hdemote v hv hGhub hvnothub
  · exact (hnbhdLI v (hV hv) hGhub).mono (Graph.closedNbhd_mono hle v)

/-- **Feasibility restricts to a subgraph whose demoted hubs have degree at most one** (a step of
`lem:pencil-lift-two-sides` and of `lem:pencil-lift-cut-edge`): if each body of `H ≤ G` that
is a hub of `G` is a hub of `H` or has degree at most one in `H`, and `G` is nondegeneracy-feasible,
so is `H`. The realization
restricts (`IsNondegPencilRealization.mono`). At a body `v` of degree at most one in `H` that is not
a hub of `H`, the closed neighbourhood lies in `{v, w}` for its one neighbour `w`
(`Graph.Inc.isPendant_of_degree_le_one`), whose points are independent as `v` and `w` are linked, or
in `{v}`, whose point is nonzero. -/
theorem PencilNondegFeasible.mono {G H : Graph α β} [G.LocallyFinite]
    (hfeas : PencilNondegFeasible K G) (hle : H ≤ G)
    (hhub : ∀ v ∈ V(H), G.PencilHub v → H.PencilHub v ∨ H.degree v ≤ 1) :
    PencilNondegFeasible K H := by
  have : H.LocallyFinite := ‹G.LocallyFinite›.mono hle
  obtain ⟨F, normal, point, hnd⟩ := hfeas
  have hadj := hnd.2.1
  have hpnz := hnd.1.2.1
  refine ⟨⟨H, F.supportExtensor⟩, normal, point, hnd.mono hle ?_⟩
  intro v hv hGhub hvnothub
  rcases hhub v hv hGhub with hHhub | hdeg
  · exact absurd hHhub hvnothub
  by_cases hinc : ∃ e w, H.IsLink e v w
  · obtain ⟨e, w, hl⟩ := hinc
    have hpend : H.IsPendant e v := hl.inc_left.isPendant_of_degree_le_one hdeg
    have hvw : v ≠ w := by rintro rfl; exact hpend.not_isLoopAt e hl
    have hsub : H.closedNbhd v ⊆ {v, w} := by
      rintro u (rfl | ⟨e', hl'⟩)
      · exact Set.mem_insert _ _
      · obtain rfl := hpend.edge_unique hl'.inc_left
        obtain rfl := hl.right_unique hl'
        exact Set.mem_insert_of_mem _ rfl
    have hLI : LinearIndepOn K point {v, w} := by
      rw [LinearIndepOn.pair_iff_linearIndependent hvw]
      exact hadj e v w (hl.of_le hle)
    exact hLI.mono hsub
  · have hsub : H.closedNbhd v ⊆ {v} := by
      rintro u (rfl | ⟨e', hl'⟩)
      · rfl
      · exact absurd ⟨e', u, hl'⟩ hinc
    exact (LinearIndepOn.singleton (i := v)
      (hpnz v (Graph.vertexSet_mono hle hv))).mono hsub

/-! ## Incidences and counts at a nondegenerate realization

The point of a body is orthogonal to the normal of every member of its closed neighbourhood, by the
incidences of a pencil realization
(`dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`), and the two ends of a link are
mutually incident (`lem:pencil-mutually-incident`, part (1)). So the normals of a
closed hub-neighbourhood lie in a space of dimension `3`, and a nondegenerate realization has at
most three members in each, as the chapter notes after `def:pencil-nondegenerate`. A body that is
not a hub has at most three members in its closed neighbourhood. -/

/-- **The point of a body is orthogonal to the normals of its closed neighbourhood**
(`lem:pencil-mutually-incident`, part (1)): at a pencil realization
(`HasPencilPanelRealization`), for `v ∈ V(G)` and `w ∈ G.closedNbhd v`,
`point v ⬝ᵥ normal w = 0`. At `w = v` it is the incidence of the point of `v` in its panel. For a
link `e` from `v` to `w`, the nonzero hinge of `e` lies in the panel of `w` and passes through the
point of `v` (`dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`). -/
theorem dotProduct_point_eq_zero_of_mem_closedNbhd
    {G : Graph α β} {F : BodyHingeFramework K 2 α β}
    {normal point : α → Fin 4 → K} (h : HasPencilPanelRealization G F normal point)
    {v w : α} (hv : v ∈ V(G)) (hw : w ∈ G.closedNbhd v) :
    point v ⬝ᵥ normal w = 0 := by
  obtain ⟨hcop, _, hself, hthru⟩ := h
  obtain ⟨_, _, hCne, hpanel⟩ := hcop
  rcases hw with rfl | ⟨e, hlink⟩
  · exact hself w hv
  · exact dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint (hCne e)
      (hpanel e v w hlink).2 (hthru e v w hlink).1

/-- **The ends of a link are mutually incident** (`lem:pencil-mutually-incident`, part (1), at an
edge): at a pencil realization (`HasPencilPanelRealization`), for a link `e` from `v` to `w`,
`point v ⬝ᵥ normal w = 0`, the point of `v` lies in the panel of `w`. With the link reversed
(`Graph.IsLink.symm`) it gives `point w ⬝ᵥ normal v = 0`, and the two together are the part's last
sentence. It is `dotProduct_point_eq_zero_of_mem_closedNbhd` at the neighbour `w` of `v`. -/
theorem dotProduct_point_eq_zero_of_isLink
    {G : Graph α β} {F : BodyHingeFramework K 2 α β}
    {normal point : α → Fin 4 → K} (h : HasPencilPanelRealization G F normal point)
    {e : β} {v w : α} (hlink : G.IsLink e v w) :
    point v ⬝ᵥ normal w = 0 :=
  dotProduct_point_eq_zero_of_mem_closedNbhd h hlink.left_mem (Or.inr ⟨e, hlink⟩)

/-- **The point of a body is orthogonal to the normals of its closed hub-neighbourhood**:
`dotProduct_point_eq_zero_of_mem_closedNbhd`, as the closed hub-neighbourhood lies in the closed
neighbourhood. -/
theorem dotProduct_point_eq_zero_of_mem_closedHubNbhd
    {G : Graph α β} {F : BodyHingeFramework K 2 α β}
    {normal point : α → Fin 4 → K} (h : HasPencilPanelRealization G F normal point)
    {v w : α} (hv : v ∈ V(G)) (hw : w ∈ G.closedHubNbhd v) :
    point v ⬝ᵥ normal w = 0 :=
  dotProduct_point_eq_zero_of_mem_closedNbhd h hv hw.2

/-- **The normal of a body is orthogonal to the points of its closed neighbourhood**: for `v ∈ V(G)`
and `w ∈ G.closedNbhd v`, `point w ⬝ᵥ normal v = 0`, by `dotProduct_point_eq_zero_of_mem_closedNbhd`
at `w = v`, or by `dotProduct_point_eq_zero_of_isLink` along the reversed link. -/
theorem dotProduct_normal_eq_zero_of_mem_closedNbhd
    {G : Graph α β} {F : BodyHingeFramework K 2 α β}
    {normal point : α → Fin 4 → K} (h : HasPencilPanelRealization G F normal point)
    {v w : α} (hv : v ∈ V(G)) (hw : w ∈ G.closedNbhd v) :
    point w ⬝ᵥ normal v = 0 := by
  rcases hw with rfl | ⟨e, hlink⟩
  · exact dotProduct_point_eq_zero_of_mem_closedNbhd h hv (Or.inl rfl)
  · exact dotProduct_point_eq_zero_of_isLink h hlink.symm

/-- **A nondegenerate realization has at most three members in each closed hub-neighbourhood** (a
step of `lem:pencil-nondegenerate-necessary`, its first part): for `v ∈ V(G)`, the normals of
`G.closedHubNbhd v` are orthogonal to the nonzero point of `v`
(`dotProduct_point_eq_zero_of_mem_closedHubNbhd`), so they span a subspace of the vectors orthogonal
to it, of dimension `3` (`finrank_toDualPerp_single_eq`); being independent, they span one of
dimension `(G.closedHubNbhd v).ncard` (`finrank_span_eq_card`). So `K₄`, where each closed
hub-neighbourhood has four members, has no nondegenerate realization. -/
theorem ncard_closedHubNbhd_le_three_of_isNondegPencilRealization
    [Finite α] {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : IsNondegPencilRealization G F normal point) {v : α} (hv : v ∈ V(G)) :
    (G.closedHubNbhd v).ncard ≤ 3 := by
  have hpt_ne : point v ≠ 0 := h.1.2.1 v hv
  have hLI : LinearIndepOn K normal (G.closedHubNbhd v) := h.2.2.1 v hv
  set Vperp : Submodule K (Fin 4 → K) :=
    LinearMap.ker ((Pi.basisFun K (Fin 4)).toDual.flip (point v)) with hVperp
  have hVdim : Module.finrank K Vperp = 3 := finrank_toDualPerp_single_eq hpt_ne
  have hsub : Submodule.span K (normal '' G.closedHubNbhd v) ≤ Vperp := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simp only [SetLike.mem_coe, hVperp, LinearMap.mem_ker, LinearMap.flip_apply,
      piBasisFun_toDual_eq_dotProduct]
    rw [dotProduct_comm]
    exact dotProduct_point_eq_zero_of_mem_closedHubNbhd h.1 hv hw
  have hspan_le : Module.finrank K (Submodule.span K (normal '' G.closedHubNbhd v)) ≤ 3 := by
    have hmono := Submodule.finrank_mono hsub
    rwa [hVdim] at hmono
  have : Fintype (G.closedHubNbhd v) := Fintype.ofFinite _
  have hspan_eq : Module.finrank K
      (Submodule.span K (Set.range (fun x : G.closedHubNbhd v => normal x)))
      = Fintype.card (G.closedHubNbhd v) := finrank_span_eq_card hLI
  have himg : Set.range (fun x : G.closedHubNbhd v => normal x) = normal '' G.closedHubNbhd v :=
    (Set.image_eq_range normal (G.closedHubNbhd v)).symm
  rw [himg] at hspan_eq
  have hcard : (G.closedHubNbhd v).ncard = Fintype.card (G.closedHubNbhd v) :=
    (Set.fintypeCard_eq_ncard _).symm
  rw [hcard, ← hspan_eq]
  exact hspan_le

/-- **A body that is not a pencil hub has at most three members in its closed neighbourhood**: its
degree is at most `2` (a body outside `V(G)` has degree `0`); its neighbours are at most as many as
the edges at it (`Graph.encard_adj_le_encard_inc`, `Graph.encard_inc_le_eDegree`, and
`Graph.natCast_degree_eq` with `[Finite β]`); and `G.closedNbhd v = insert v N(G, v)`. -/
theorem ncard_closedNbhd_le_three_of_not_pencilHub [Finite β] {G : Graph α β} {v : α}
    (hv : ¬ G.PencilHub v) :
    (G.closedNbhd v).ncard ≤ 3 := by
  have hdeg : G.degree v ≤ 2 := by
    by_contra hcon
    push Not at hcon
    by_cases hvV : v ∈ V(G)
    · exact hv ⟨hvV, by omega⟩
    · have h0 := Graph.degree_eq_zero_of_notMem (G := G) hvV
      omega
  have hNle : (N(G, v)).encard ≤ G.eDegree v :=
    (Graph.encard_adj_le_encard_inc).trans (Graph.encard_inc_le_eDegree)
  have heDeg : (G.degree v : ℕ∞) = G.eDegree v := Graph.natCast_degree_eq G v
  rw [← heDeg] at hNle
  have hcast : (G.degree v : ℕ∞) ≤ (2 : ℕ∞) := by exact_mod_cast hdeg
  have hNle2 : (N(G, v)).encard ≤ (2 : ℕ∞) := hNle.trans hcast
  obtain ⟨hNfin, hNcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hNle2
  have heq : G.closedNbhd v = insert v (N(G, v)) := rfl
  rw [heq]
  calc (insert v (N(G, v))).ncard ≤ (N(G, v)).ncard + 1 := Set.ncard_insert_le v (N(G, v))
    _ ≤ 2 + 1 := Nat.add_le_add_right hNcard 1
    _ = 3 := by norm_num

/-- **The closed hub-neighbourhood of a hub** is the hub and its neighbours that are hubs. -/
theorem _root_.Graph.closedHubNbhd_eq_insert {G : Graph α β} {v : α} (hv : G.PencilHub v) :
    G.closedHubNbhd v = insert v {w | G.PencilHub w ∧ G.Adj v w} := by
  ext w
  constructor
  · rintro ⟨hw, rfl | h⟩
    exacts [Or.inl rfl, Or.inr ⟨hw, h⟩]
  · rintro (rfl | ⟨hw, h⟩)
    exacts [⟨hv, Or.inl rfl⟩, ⟨hw, Or.inr h⟩]

/-- **A closed hub-neighbourhood of three members leaves a hub two neighbours that are hubs**: in a
multigraph without loops the hub is not its own neighbour. With this,
`PencilNondegFeasible.hub_conditions` gives the first of the two hub conditions. -/
theorem _root_.Graph.ncard_pencilHub_adj_le_two {G : Graph α β} [G.Loopless] {v : α}
    (hv : G.PencilHub v) (h : (G.closedHubNbhd v).ncard ≤ 3) :
    {w | G.PencilHub w ∧ G.Adj v w}.ncard ≤ 2 := by
  have hnot : v ∉ {w | G.PencilHub w ∧ G.Adj v w} := by
    rintro ⟨-, e, he⟩
    exact he.ne rfl
  rcases Set.finite_or_infinite {w | G.PencilHub w ∧ G.Adj v w} with hfin | hinf
  · rw [Graph.closedHubNbhd_eq_insert hv, Set.ncard_insert_of_notMem hnot hfin] at h
    omega
  · rw [hinf.ncard]
    omega

/-- **The first hub condition, at every body** (`Graph.PencilHubConditions`): every closed
hub-neighbourhood has at most three members. At a hub these are the hub and at most two neighbours,
and a body that is not a hub has at most two neighbours
(`ncard_closedNbhd_le_three_of_not_pencilHub`). -/
theorem _root_.Graph.PencilHubConditions.ncard_closedHubNbhd_le_three [Finite α] [Finite β]
    {G : Graph α β} (h : G.PencilHubConditions) (v : α) : (G.closedHubNbhd v).ncard ≤ 3 := by
  by_cases hv : G.PencilHub v
  · have h2 := h.1 v hv
    have h3 := Set.ncard_insert_le v {w | G.PencilHub w ∧ G.Adj v w}
    rw [Graph.closedHubNbhd_eq_insert hv]
    omega
  · have hsub : G.closedHubNbhd v ⊆ G.closedNbhd v := fun _ hw => hw.2
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_closedNbhd_le_three_of_not_pencilHub hv)

/-! ## Three independent vectors of `K⁴`

Independence on a set `{x, y, z}` of three distinct bodies, read as that of the family
`![f x, f y, f z]`, and the dimension `1` of the vectors orthogonal to three independent vectors.
The triangle's obstruction below uses both. -/

/-- **Independence on three distinct bodies is that of their family**: for distinct `x, y, z`,
`LinearIndepOn K f {x, y, z}` gives `LinearIndependent K ![f x, f y, f z]`, by mathlib's
`linearIndepOn_range_iff` at the injective `![x, y, z]`, whose range is `{x, y, z}`. -/
theorem linearIndependent_triple_of_linearIndepOn (f : α → Fin 4 → K) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hLI : LinearIndepOn K f {x, y, z}) :
    LinearIndependent K ![f x, f y, f z] := by
  have hinj : Function.Injective ![x, y, z] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hr : Set.range ![x, y, z] = {x, y, z} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [← hr, linearIndepOn_range_iff hinj] at hLI
  convert hLI using 1
  funext i; fin_cases i <;> rfl

/-- **Independence of `![f x, f y, f z]` gives independence on `{x, y, z}`**:
`LinearIndependent K ![f x, f y, f z]` gives `LinearIndepOn K f {x, y, z}`, by mathlib's
`linearIndepOn_range_iff` at `![x, y, z]`, whose range is `{x, y, z}`. It is injective, as
`![f x, f y, f z]` is (`LinearIndependent.injective`), so `x`, `y`, `z` are distinct. The converse
of `linearIndependent_triple_of_linearIndepOn`. -/
theorem linearIndepOn_triple_of_linearIndependent {V : Type*} [AddCommGroup V] [Module K V]
    (f : α → V) {x y z : α} (hLI : LinearIndependent K ![f x, f y, f z]) :
    LinearIndepOn K f {x, y, z} := by
  have hinj : Function.Injective ![x, y, z] := by
    refine Function.Injective.of_comp (f := f) ?_
    convert hLI.injective using 1
    funext i; fin_cases i <;> rfl
  have hr : Set.range ![x, y, z] = {x, y, z} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [← hr, linearIndepOn_range_iff hinj]
  convert hLI using 1
  funext i; fin_cases i <;> rfl

/-- **The vectors of `K⁴` orthogonal to three independent vectors form a space of dimension `1`**:
its dimension and that of the span of the three, which is `3` (`finrank_span_eq_card`), add up to
`4` (`finrank_toDualPerp_add_finrank_span`). The form for three vectors of
`finrank_toDualPerp_single_eq` (`Statement.lean`) and `finrank_toDualPerp_pair_eq`
(`MeetHyperplanes.lean`). -/
theorem finrank_toDualPerp_triple_eq {n : Fin 3 → Fin 4 → K} (hn : LinearIndependent K n) :
    Module.finrank K
        (⨅ j : Fin 3, LinearMap.ker ((Pi.basisFun K (Fin 4)).toDual.flip (n j))
          : Submodule K (Fin 4 → K)) = 1 := by
  have := finrank_toDualPerp_add_finrank_span n
  rw [finrank_span_eq_card hn, Fintype.card_fin] at this
  omega

/-! ## Two obstructions to nondegeneracy

A triangle with two pencil hubs is not nondegeneracy-feasible, and two hubs with three common
neighbours whose points are independent have no nondegenerate realization with those points
(`lem:pencil-nondegenerate-necessary`, `lem:pencil-three-common-neighbours`). In each, the
normals
of the two hubs are independent, and the vectors orthogonal to both form a space of dimension `2`
(`finrank_toDualPerp_pair_eq`), which holds no three independent vectors
(`not_linearIndependent_of_dotProduct_eq_zero_pair`). -/

/-- **Three vectors orthogonal to two independent vectors are dependent** (a step of
`lem:pencil-nondegenerate-necessary` and `lem:pencil-three-common-neighbours`): they lie in
`n_a^⊥ ∩ n_b^⊥`, of dimension two (`finrank_toDualPerp_pair_eq`). -/
theorem not_linearIndependent_of_dotProduct_eq_zero_pair {na nb : Fin 4 → K}
    (hab : LinearIndependent K ![na, nb]) (p : Fin 3 → Fin 4 → K)
    (h : ∀ i, p i ⬝ᵥ na = 0 ∧ p i ⬝ᵥ nb = 0) : ¬ LinearIndependent K p := by
  intro hp
  set m : Submodule K (Fin 4 → K) :=
    ⨅ j : Fin 2, LinearMap.ker ((Pi.basisFun K (Fin 4)).toDual.flip (![na, nb] j)) with hm
  have hmdim : Module.finrank K m = 2 := finrank_toDualPerp_pair_eq hab
  have hmem : ∀ i, p i ∈ m := by
    intro i
    simp only [hm, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
      piBasisFun_toDual_eq_dotProduct, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact h i
  set p' : Fin 3 → m := fun i => ⟨p i, hmem i⟩
  have hp' : LinearIndependent K p' := LinearIndependent.of_comp m.subtype (by exact hp)
  have := hp'.fintype_card_le_finrank
  rw [Fintype.card_fin, hmdim] at this
  omega

/-- **A triangle with two pencil hubs is not nondegeneracy-feasible** (a step of
`lem:pencil-nondegenerate-necessary`, its second part): let `x, y, z` be the triangle, with `y` and
`z` hubs. At a nondegenerate realization the normals of `y` and `z` are independent, both lying in
the closed hub-neighbourhood of `y`, and the three points of the triangle are orthogonal to both
(`dotProduct_point_eq_zero_of_isLink`, along its edges). If `x` is not a hub, the points of
its closed neighbourhood, which contains `x, y, z`, are independent: three independent vectors
orthogonal to two independent ones (`not_linearIndependent_of_dotProduct_eq_zero_pair`). If `x` is
a hub, the normals of `x, y, z` are independent, so the points of `x` and `y` lie in a space of
dimension `1` (`finrank_toDualPerp_triple_eq`), while the points at the two ends of the link `xy`
are independent. -/
theorem not_pencilNondegFeasible_of_triangle_two_hubs {G : Graph α β}
    {e₁ e₂ e₃ : β} {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h₁ : G.IsLink e₁ x y) (h₂ : G.IsLink e₂ y z) (h₃ : G.IsLink e₃ z x)
    (hy : G.PencilHub y) (hz : G.PencilHub z) :
    ¬ PencilNondegFeasible K G := by
  rintro ⟨F, normal, point, hnd⟩
  -- `normal y, normal z` are independent: both are in the closed hub-neighbourhood of `y`.
  have hsubyz : ({y, z} : Set α) ⊆ G.closedHubNbhd y := by
    rintro w (rfl | rfl)
    · exact ⟨hy, Or.inl rfl⟩
    · exact ⟨hz, Or.inr ⟨e₂, h₂⟩⟩
  have hLIyz : LinearIndependent K ![normal y, normal z] :=
    (LinearIndepOn.pair_iff_linearIndependent hyz).1 ((hnd.2.2.1 y hy.1).mono hsubyz)
  -- Every point of the triangle is orthogonal to `normal y` and `normal z` (the incidences along
  -- its three edges).
  have hxV : point x ⬝ᵥ normal y = 0 ∧ point x ⬝ᵥ normal z = 0 :=
    ⟨dotProduct_point_eq_zero_of_isLink hnd.1 h₁, dotProduct_point_eq_zero_of_isLink hnd.1 h₃.symm⟩
  have hyV : point y ⬝ᵥ normal y = 0 ∧ point y ⬝ᵥ normal z = 0 :=
    ⟨dotProduct_point_eq_zero_of_mem_closedNbhd hnd.1 h₁.right_mem (Or.inl rfl),
      dotProduct_point_eq_zero_of_isLink hnd.1 h₂⟩
  have hzV : point z ⬝ᵥ normal y = 0 ∧ point z ⬝ᵥ normal z = 0 :=
    ⟨dotProduct_point_eq_zero_of_isLink hnd.1 h₂.symm,
      dotProduct_point_eq_zero_of_mem_closedNbhd hnd.1 h₂.right_mem (Or.inl rfl)⟩
  by_cases hx : G.PencilHub x
  · -- `x` is a hub too: `normal x, normal y, normal z` are independent (the closed
    -- hub-neighbourhood of `x`), so `point x, point y` lie in `Vxyz`, of dimension `1`, while the
    -- link `e₁` makes them independent.
    have hsubxyz : ({x, y, z} : Set α) ⊆ G.closedHubNbhd x := by
      rintro w (rfl | rfl | rfl)
      · exact ⟨hx, Or.inl rfl⟩
      · exact ⟨hy, Or.inr ⟨e₁, h₁⟩⟩
      · exact ⟨hz, Or.inr ⟨e₃, h₃.symm⟩⟩
    have hLI3n : LinearIndepOn K normal {x, y, z} := (hnd.2.2.1 x h₁.left_mem).mono hsubxyz
    have hLItriple : LinearIndependent K ![normal x, normal y, normal z] :=
      linearIndependent_triple_of_linearIndepOn normal hxy hxz hyz hLI3n
    set Vxyz : Submodule K (Fin 4 → K) :=
      ⨅ j : Fin 3, LinearMap.ker
        ((Pi.basisFun K (Fin 4)).toDual.flip (![normal x, normal y, normal z] j))
      with hVxyz
    have hVxyzdim : Module.finrank K Vxyz = 1 := finrank_toDualPerp_triple_eq hLItriple
    have hmemxyz : ∀ w : Fin 4 → K, w ∈ Vxyz ↔
        ∀ j, w ⬝ᵥ (![normal x, normal y, normal z] j) = 0 := by
      intro w
      simp only [hVxyz, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
        piBasisFun_toDual_eq_dotProduct]
    have hxV3 : point x ∈ Vxyz := by
      rw [hmemxyz]; intro j; fin_cases j
      · simpa using dotProduct_point_eq_zero_of_mem_closedNbhd hnd.1 h₁.left_mem (Or.inl rfl)
      · simpa using dotProduct_point_eq_zero_of_isLink hnd.1 h₁
      · simpa using dotProduct_point_eq_zero_of_isLink hnd.1 h₃.symm
    have hyV3 : point y ∈ Vxyz := by
      rw [hmemxyz]; intro j; fin_cases j
      · simpa using dotProduct_point_eq_zero_of_isLink hnd.1 h₁.symm
      · simpa using dotProduct_point_eq_zero_of_mem_closedNbhd hnd.1 h₁.right_mem (Or.inl rfl)
      · simpa using dotProduct_point_eq_zero_of_isLink hnd.1 h₂
    have hLIxy : LinearIndependent K ![point x, point y] := hnd.2.1 e₁ x y h₁
    have hsub2 : Submodule.span K (Set.range ![point x, point y]) ≤ Vxyz := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hxV3
      · exact hyV3
    have hdim2 : Module.finrank K (Submodule.span K (Set.range ![point x, point y])) = 2 := by
      rw [finrank_span_eq_card hLIxy]; simp
    have hmono := Submodule.finrank_mono hsub2
    rw [hdim2, hVxyzdim] at hmono
    omega
  · -- `x` is not a hub: `point x, point y, point z` are independent (the closed neighbourhood of
    -- `x`), three vectors orthogonal to `normal y` and `normal z`.
    have hsubpts : ({x, y, z} : Set α) ⊆ G.closedNbhd x := by
      rintro w (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨e₁, h₁⟩
      · exact Or.inr ⟨e₃, h₃.symm⟩
    have hLI3p : LinearIndepOn K point {x, y, z} := (hnd.2.2.2 x h₁.left_mem hx).mono hsubpts
    refine not_linearIndependent_of_dotProduct_eq_zero_pair hLIyz _ (fun i => ?_)
      (linearIndependent_triple_of_linearIndepOn point hxy hxz hyz hLI3p)
    fin_cases i
    exacts [hxV, hyV, hzV]

/-- **Feasibility bounds the hub neighbourhoods** (a step of `lem:pencil-nondegenerate-necessary`):
if `G` is nondegeneracy-feasible, every closed hub-neighbourhood has at most three members
(`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`; it is empty at a body outside
`V(G)`). -/
theorem PencilNondegFeasible.ncard_closedHubNbhd_le_three [Finite α] {G : Graph α β}
    (hfeas : PencilNondegFeasible K G) (w : α) : (G.closedHubNbhd w).ncard ≤ 3 := by
  obtain ⟨F, normal, point, hnd⟩ := hfeas
  by_cases hw : w ∈ V(G)
  · exact ncard_closedHubNbhd_le_three_of_isNondegPencilRealization hnd hw
  · have hempty : G.closedHubNbhd w = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxhub, rfl | ⟨e, hlink⟩⟩
      · exact hw hxhub.1
      · exact hw hlink.left_mem
    rw [hempty]; simp

/-- **A feasible graph satisfies the two hub conditions** (`lem:pencil-nondegenerate-necessary`): if
`G` is nondegeneracy-feasible, a hub has at most two neighbours that are hubs, as its closed
hub-neighbourhood has at most three members (`PencilNondegFeasible.ncard_closedHubNbhd_le_three`)
and `G` has no loops, and no triangle contains two pencil hubs
(`not_pencilNondegFeasible_of_triangle_two_hubs`). -/
theorem PencilNondegFeasible.hub_conditions [Finite α] {G : Graph α β}
    (hfeas : PencilNondegFeasible K G) : G.PencilHubConditions := by
  have : G.Loopless := by
    obtain ⟨F, normal, point, hnd⟩ := hfeas
    exact ⟨fun e v he => zero_ne_one ((hnd.2.1 e v v he).injective (a₁ := 0) (a₂ := 1) rfl)⟩
  exact ⟨fun v hv => Graph.ncard_pencilHub_adj_le_two hv (hfeas.ncard_closedHubNbhd_le_three v),
    fun e₁ e₂ e₃ x y z hxy hyz hxz h₁ h₂ h₃ hy hz =>
      not_pencilNondegFeasible_of_triangle_two_hubs hxy hyz hxz h₁ h₂ h₃ hy hz hfeas⟩

/-- **Two hubs with three common neighbours** (`lem:pencil-three-common-neighbours`, its first
part): if `a ≠ b` are pencil hubs of `G` with common neighbours `x, y, z` whose points are linearly
independent, the realization is not nondegenerate. Its normals at `a` and `b` would be independent,
both lying in the closed hub-neighbourhood of `x`, and the three independent points would each be
orthogonal to both normals, along its links to `a` and `b`
(`dotProduct_point_eq_zero_of_isLink`), which three independent vectors cannot be
(`not_linearIndependent_of_dotProduct_eq_zero_pair`). -/
theorem not_isNondegPencilRealization_of_two_hubs_three_common
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    {a b x y z : α} {ea eb fa fb ga gb : β} (hab : a ≠ b)
    (ha : G.PencilHub a) (hb : G.PencilHub b)
    (hxa : G.IsLink ea x a) (hxb : G.IsLink eb x b) (hya : G.IsLink fa y a)
    (hyb : G.IsLink fb y b) (hza : G.IsLink ga z a) (hzb : G.IsLink gb z b)
    (hLI : LinearIndependent K ![point x, point y, point z]) :
    ¬ IsNondegPencilRealization G F normal point := by
  intro hnd
  have hsub : ({a, b} : Set α) ⊆ G.closedHubNbhd x := by
    rintro w (rfl | rfl)
    · exact ⟨ha, Or.inr ⟨ea, hxa⟩⟩
    · exact ⟨hb, Or.inr ⟨eb, hxb⟩⟩
  have hLIab : LinearIndependent K ![normal a, normal b] :=
    (LinearIndepOn.pair_iff_linearIndependent hab).1 ((hnd.2.2.1 x hxa.left_mem).mono hsub)
  have hin : ∀ {w : α} {e f : β}, G.IsLink e w a → G.IsLink f w b →
      point w ⬝ᵥ normal a = 0 ∧ point w ⬝ᵥ normal b = 0 := fun he hf =>
    ⟨dotProduct_point_eq_zero_of_isLink hnd.1 he, dotProduct_point_eq_zero_of_isLink hnd.1 hf⟩
  refine not_linearIndependent_of_dotProduct_eq_zero_pair hLIab _ (fun i => ?_) hLI
  fin_cases i
  exacts [hin hxa hxb, hin hya hyb, hin hza hzb]

/-! ## Degrees in an induced graph

The cut cases of the lift (`lem:pencil-lift-two-sides` and `lem:pencil-lift-cut-edge`)
compare the degree of a body in a side, an induced graph `G[S]`, with its degree in `G`. A body of
`S` keeps its degree when every link of `G` from it ends in `S`; the sections below apply this to
each kind of side. -/

/-- **A body whose links all end in `S` keeps its degree in `G[S]`** (a step of
`lem:pencil-lift-two-sides` and `lem:pencil-lift-cut-edge`): for `v ∈ S` such that every link of
`G` from `v` ends in `S`, `v` has the same degree in `G.induce S` as in `G`, as its loops and its
other edges are those of `G` (`Graph.degree_eq_ncard_add_ncard`). -/
theorem _root_.Graph.degree_induce_eq_of_isLink_mem [Finite β] {G : Graph α β} {S : Set α} {v : α}
    (hv : v ∈ S) (hS : ∀ e y, G.IsLink e v y → y ∈ S) :
    (G.induce S).degree v = G.degree v := by
  have hloops : {e | (G.induce S).IsLoopAt e v} = {e | G.IsLoopAt e v} := by
    ext e
    exact ⟨fun h => ((Graph.induce_isLink G S e v v).mp h).1,
      fun h => (Graph.induce_isLink G S e v v).mpr ⟨h, hv, hv⟩⟩
  have hnonloops : {e | (G.induce S).IsNonloopAt e v} = {e | G.IsNonloopAt e v} := by
    ext e
    constructor
    · rintro ⟨y, hyv, hl⟩
      exact ⟨y, hyv, ((Graph.induce_isLink G S e v y).mp hl).1⟩
    · rintro ⟨y, hyv, hl⟩
      exact ⟨y, hyv, (Graph.induce_isLink G S e v y).mpr ⟨hl, hv, hS e y hl⟩⟩
  rw [Graph.degree_eq_ncard_add_ncard, Graph.degree_eq_ncard_add_ncard, hloops, hnonloops]

/-! ## The side of a cut with the far end of the crossing edge

In the cut-edge case of the lift (`lem:pencil-lift-cut-edge`, `EveryDimension/LiftCutEdge.lean`),
let one edge `e₀` join `u₀ ∈ V₁` to `w₀ ∉ V₁`, the only edge crossing `V₁`. When both sides have at
least two bodies, the case uses each side with the far end of `e₀`, `G[V₁ ∪ {w₀}]`, rather than
`G[V₁]`: each body of `V₁` keeps its degree there, so that no hub of `G` in `V₁` stops being one,
and `w₀` has degree `1` when `G` is loopless, which `PencilNondegFeasible.mono` allows. Its links
are those of `G[V₁]` and `e₀` (`Graph.isLink_induce_union_singleton_of_isLink`), so that removing
`e₀` lowers its rank by at most `D - 1`
(`BodyHingeFramework.finrank_span_rigidityRows_le_add_of_links_subset`,
`RigidityMatrix/Bricks.lean`), and its deficiency is that of `G[V₁]` plus one
(`Graph.deficiency_induce_union_singleton`). A link of `G` crossing `V₁` is `e₀` by
`Graph.eq_cutEdge_of_isLink_crossing` (`Molecular/Deficiency/Cut.lean`). -/

/-- **The closed neighbourhood of a body of `V₁` lies in `V₁ ∪ {w₀}`**: if `e₀` joins `u₀ ∈ V₁` to
`w₀ ∉ V₁` and no other edge crosses `V₁`, a link from `v ∈ V₁` that leaves `V₁` crosses it, so it is
`e₀` (`Graph.eq_cutEdge_of_isLink_crossing`), whose other end is `w₀`. -/
theorem _root_.Graph.closedNbhd_subset_of_mem [Finite β] {G : Graph α β}
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) {v : α} (hv : v ∈ V₁) :
    G.closedNbhd v ⊆ V₁ ∪ {w₀} := by
  rintro w (rfl | ⟨e, hl⟩)
  · exact Set.mem_union_left _ hv
  · by_cases hw : w ∈ V₁
    · exact Set.mem_union_left _ hw
    · obtain rfl := Graph.eq_cutEdge_of_isLink_crossing hl₀ hu₀ hw₀ hcut hl hv hw
      rcases hl.eq_and_eq_or_eq_and_eq hl₀ with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact Set.mem_union_right _ rfl
      · exact absurd hv hw₀

/-- **A body of `V₁` keeps its degree in `G[V₁ ∪ {w₀}]`**: with `e₀`, `u₀`, `w₀` and `V₁` as in
`Graph.closedNbhd_subset_of_mem`, each `v ∈ V₁` has the same degree in `G.induce (V₁ ∪ {w₀})` as in
`G`, as every link of `G` from `v` ends in `V₁ ∪ {w₀}` (`Graph.closedNbhd_subset_of_mem`,
`Graph.degree_induce_eq_of_isLink_mem`). So no pencil hub of `G` in `V₁` stops being one there. -/
theorem _root_.Graph.degree_induce_union_singleton_of_mem [Finite β] {G : Graph α β}
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) {v : α} (hv : v ∈ V₁) :
    (G.induce (V₁ ∪ {w₀})).degree v = G.degree v :=
  Graph.degree_induce_eq_of_isLink_mem (Set.mem_union_left _ hv) fun _ _ hl =>
    Graph.closedNbhd_subset_of_mem hl₀ hu₀ hw₀ hcut hv (Or.inr ⟨_, hl⟩)

/-- **The far end `w₀` has degree `1` in `G[V₁ ∪ {w₀}]`**: with `e₀`, `u₀`, `w₀` and `V₁` as in
`Graph.degree_induce_union_singleton_of_mem`, and `G` loopless, `e₀` is the only edge of the induced
graph at `w₀`: another would join `w₀` to a body of `V₁` and cross `V₁`. So a hub `w₀` of `G` has
degree `1` there, which `PencilNondegFeasible.mono` allows. -/
theorem _root_.Graph.degree_induce_union_singleton_far [Finite β] {G : Graph α β} [G.Loopless]
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) :
    (G.induce (V₁ ∪ {w₀})).degree w₀ = 1 := by
  have huw : u₀ ≠ w₀ := fun h => hw₀ (h ▸ hu₀)
  have hloops : {e | (G.induce (V₁ ∪ {w₀})).IsLoopAt e w₀} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h =>
      G.not_isLoopAt e w₀ ((Graph.induce_isLink G (V₁ ∪ {w₀}) e w₀ w₀).mp h).1
  have hnonloops : {e | (G.induce (V₁ ∪ {w₀})).IsNonloopAt e w₀} = {e₀} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hyw, hl⟩
      obtain ⟨hlG, -, hy⟩ := (Graph.induce_isLink G (V₁ ∪ {w₀}) e w₀ y).mp hl
      have hy₁ : y ∈ V₁ := hy.resolve_right hyw
      exact Graph.eq_cutEdge_of_isLink_crossing hl₀ hu₀ hw₀ hcut hlG.symm hy₁ hw₀
    · rintro he
      rw [he]
      exact ⟨u₀, huw, (Graph.induce_isLink G (V₁ ∪ {w₀}) e₀ w₀ u₀).mpr
        ⟨hl₀.symm, Set.mem_union_right _ rfl, Set.mem_union_left _ hu₀⟩⟩
  rw [Graph.degree_eq_ncard_add_ncard, hloops, hnonloops, Set.ncard_empty, Set.ncard_singleton]

/-- **A link of `G[V₁ ∪ {w₀}]` is one of `G[V₁]` or is `e₀`** (the hypothesis `hlinks` of
`BodyHingeFramework.finrank_span_rigidityRows_le_add_of_links_subset` at `G[V₁ ∪ {w₀}]` and
`G[V₁]`): a link with both ends in `V₁` is one of `G[V₁]`; one with an end `w₀` and the other in
`V₁` crosses `V₁`, so it is `e₀` (`Graph.eq_cutEdge_of_isLink_crossing`); and one with both ends
`w₀` is a loop, which the loopless `G` does not have. -/
theorem _root_.Graph.isLink_induce_union_singleton_of_isLink [Finite β] {G : Graph α β}
    [G.Loopless] {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) {e : β} {u v : α}
    (hl : (G.induce (V₁ ∪ {w₀})).IsLink e u v) :
    (G.induce V₁).IsLink e u v ∨ e = e₀ := by
  obtain ⟨hlG, hu, hv⟩ := (Graph.induce_isLink G (V₁ ∪ {w₀}) e u v).mp hl
  by_cases hu₁ : u ∈ V₁
  · by_cases hv₁ : v ∈ V₁
    · exact Or.inl ((Graph.induce_isLink G V₁ e u v).mpr ⟨hlG, hu₁, hv₁⟩)
    · have hvw : v = w₀ := hv.resolve_left hv₁
      subst hvw
      exact Or.inr (Graph.eq_cutEdge_of_isLink_crossing hl₀ hu₀ hw₀ hcut hlG hu₁ hw₀)
  · have huw : u = w₀ := hu.resolve_left hu₁
    by_cases hv₁ : v ∈ V₁
    · exact Or.inr (Graph.eq_cutEdge_of_isLink_crossing hl₀ hu₀ hw₀ hcut hlG.symm hv₁ hu₁)
    · have hvw : v = w₀ := hv.resolve_left hv₁
      have huv : u = v := huw.trans hvw.symm
      exact absurd (huv ▸ hlG) (G.not_isLoopAt e v)

/-- **Feasibility passes to `G[V₁ ∪ {w₀}]`** (a step of `lem:pencil-lift-cut-edge`):
for a loopless `G`, `V₁ ⊆ V(G)`, and `e₀`, `u₀`, `w₀` as in
`Graph.degree_induce_union_singleton_of_mem`, if `G` is nondegeneracy-feasible, so is
`G.induce (V₁ ∪ {w₀})`, by `PencilNondegFeasible.mono`: a hub of `G` in `V₁` keeps its degree, and
`w₀` has degree `1` (`Graph.degree_induce_union_singleton_far`). -/
theorem PencilNondegFeasible.induce_union_singleton [Finite β] {G : Graph α β} [G.Loopless]
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hfeas : PencilNondegFeasible K G)
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hV₁ : V₁ ⊆ V(G)) (hcut : (G.cutEdges V₁).ncard ≤ 1) :
    PencilNondegFeasible K (G.induce (V₁ ∪ {w₀})) := by
  have hle : G.induce (V₁ ∪ {w₀}) ≤ G := Graph.induce_le (by
    rintro x (hx | rfl)
    · exact hV₁ hx
    · exact hl₀.right_mem)
  refine hfeas.mono hle ?_
  rintro v (hv₁ | rfl) hGhub
  · exact Or.inl ⟨Set.mem_union_left _ hv₁, by
      rw [Graph.degree_induce_union_singleton_of_mem hl₀ hu₀ hw₀ hcut hv₁]
      exact hGhub.2⟩
  · exact Or.inr (Graph.degree_induce_union_singleton_far hl₀ hu₀ hw₀ hcut).le

/-- **The deficiency of a side with the far end of the crossing edge**
(`lem:cut-edge-decomposition`, (3)): for a loopless `G`, and `e₀`, `u₀`, `w₀` and `V₁` as in
`Graph.degree_induce_union_singleton_of_mem`, `def(G[V₁ ∪ {w₀}]) = def(G[V₁]) + 1`. Apply (1)
(`Graph.deficiency_eq_of_cutEdges_ncard_le_one`, KT Lemma 3.6) to `G[V₁ ∪ {w₀}]` and `{w₀}`: `e₀` is
the only edge crossing `{w₀}` there; `G[{w₀}]` has no edge, as `G` is loopless, so its deficiency is
`0` (`Graph.deficiency_of_edgeSet_empty`); the other side is `G[V₁]`
(`Graph.induce_induce_of_subset`); and the cut adds `D - (D - 1) = 1`. -/
theorem _root_.Graph.deficiency_induce_union_singleton [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] {n : ℕ} {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) :
    (G.induce (V₁ ∪ {w₀})).deficiency n = (G.induce V₁).deficiency n + 1 := by
  set Gp := G.induce (V₁ ∪ {w₀}) with hGpdef
  have hssub : ({w₀} : Set α) ⊂ V(Gp) :=
    (Set.ssubset_iff_of_subset (fun x hx => Set.mem_union_right _ hx)).mpr
      ⟨u₀, Set.mem_union_left _ hu₀, fun h => hw₀ (h ▸ hu₀)⟩
  have hcut' : Gp.cutEdges {w₀} = {e₀} := by
    ext e
    simp only [Graph.cutEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, x, y, hl, hx, hy⟩
      obtain ⟨hlG, -, hyV⟩ := (Graph.induce_isLink G (V₁ ∪ {w₀}) e x y).mp hl
      rw [hx] at hlG
      have hy₁ : y ∈ V₁ := hyV.resolve_right hy
      exact Graph.eq_cutEdge_of_isLink_crossing hl₀ hu₀ hw₀ hcut hlG.symm hy₁ hw₀
    · rintro he
      rw [he]
      have hl' : Gp.IsLink e₀ w₀ u₀ := (Graph.induce_isLink G (V₁ ∪ {w₀}) e₀ w₀ u₀).mpr
        ⟨hl₀.symm, Set.mem_union_right _ rfl, Set.mem_union_left _ hu₀⟩
      exact ⟨hl'.edge_mem, w₀, u₀, hl', rfl, fun h => hw₀ (h ▸ hu₀)⟩
  have hsplit := Graph.deficiency_eq_of_cutEdges_ncard_le_one (G := Gp) (n := n) hssub
    (by rw [hcut', Set.ncard_singleton])
  have hdiff : V(Gp) \ {w₀} = V₁ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hxw⟩ => (hx.resolve_right hxw : x ∈ V₁),
      fun hx => ⟨Set.mem_union_left _ hx, fun h => hw₀ (h ▸ hx)⟩⟩
  have hE : E(Gp.induce {w₀}) = ∅ := by
    ext e
    simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, y, hl, hx, hy⟩
    rw [hx, hy] at hl
    exact G.not_isLoopAt e w₀ ((Graph.induce_isLink G (V₁ ∪ {w₀}) e w₀ w₀).mp hl).1
  have hdef₀ : (Gp.induce {w₀}).deficiency n = 0 := by
    rw [Graph.deficiency_of_edgeSet_empty hE]
    simp [Set.ncard_singleton]
  have hind : Gp.induce V₁ = G.induce V₁ :=
    Graph.induce_induce_of_subset G Set.subset_union_left
  rw [hcut', Set.ncard_singleton, hdiff, hind, hdef₀] at hsplit
  rw [hsplit]
  push_cast
  ring

/-! ## Neighbourhoods in `G[V₁ ∪ {w₀}]`

The cut-edge case reads the closed neighbourhood and the closed hub-neighbourhood of a body of `V₁`
in `G[V₁ ∪ {w₀}]`. The first is that in `G`: every neighbour in `G` of a body of `V₁` lies in
`V₁ ∪ {w₀}`, as any other would end a second edge crossing `V₁`. The second is that in `G` without
`w₀`, which is not a hub of `G[V₁ ∪ {w₀}]`; as `u₀` is the only body of `V₁` linked to `w₀`,
removing it changes only the closed hub-neighbourhood of `u₀`. -/

/-- **A body of `V₁` has the same closed neighbourhood in `G[V₁ ∪ {w₀}]` as in `G`**: a link of the
induced graph is one of `G`, and a link of `G` at `v ∈ V₁` has its other end in `V₁ ∪ {w₀}`
(`Graph.closedNbhd_subset_of_mem`), so it is a link of the induced graph. -/
theorem _root_.Graph.closedNbhd_induce_union_singleton [Finite β] {G : Graph α β}
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α}
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) {v : α} (hv : v ∈ V₁) :
    (G.induce (V₁ ∪ {w₀})).closedNbhd v = G.closedNbhd v := by
  apply Set.Subset.antisymm
  · rintro w (rfl | ⟨e, hl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, ((Graph.induce_isLink G (V₁ ∪ {w₀}) e v w).mp hl).1⟩
  · rintro w hw
    have hwmem : w ∈ V₁ ∪ ({w₀} : Set α) :=
      Graph.closedNbhd_subset_of_mem hl₀ hu₀ hw₀ hcut hv hw
    rcases hw with rfl | ⟨e, hl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, (Graph.induce_isLink G (V₁ ∪ {w₀}) e v w).mpr
        ⟨hl, Set.mem_union_left _ hv, hwmem⟩⟩

/-- **A body of `V₁` has in `G[V₁ ∪ {w₀}]` the closed hub-neighbourhood it has in `G`, without
`w₀`**: for a loopless `G` and `V₁ ⊆ V(G)`, a body of `V₁` is a hub of the induced graph exactly
when it is one of `G` (`Graph.degree_induce_union_singleton_of_mem`), `w₀` is not a hub there
(`Graph.degree_induce_union_singleton_far`), and the closed neighbourhoods agree
(`Graph.closedNbhd_induce_union_singleton`). -/
theorem _root_.Graph.closedHubNbhd_induce_union_singleton [Finite β] {G : Graph α β} [G.Loopless]
    {V₁ : Set α} {e₀ : β} {u₀ w₀ : α} (hV₁ : V₁ ⊆ V(G))
    (hl₀ : G.IsLink e₀ u₀ w₀) (hu₀ : u₀ ∈ V₁) (hw₀ : w₀ ∉ V₁)
    (hcut : (G.cutEdges V₁).ncard ≤ 1) {v : α} (hv : v ∈ V₁) :
    (G.induce (V₁ ∪ {w₀})).closedHubNbhd v = G.closedHubNbhd v \ {w₀} := by
  have hNeq := Graph.closedNbhd_induce_union_singleton hl₀ hu₀ hw₀ hcut hv
  ext w
  constructor
  · intro hmem
    have hhub := hmem.1
    have hcase : w ∈ (G.induce (V₁ ∪ {w₀})).closedNbhd v := hmem.2
    have hwmem : w ∈ V₁ ∪ ({w₀} : Set α) := hhub.1
    have hwG : w ∈ G.closedNbhd v := hNeq ▸ hcase
    rcases hwmem with hw₁ | hweq
    · have hdeg3 : 3 ≤ (G.induce (V₁ ∪ {w₀})).degree w := hhub.2
      rw [Graph.degree_induce_union_singleton_of_mem hl₀ hu₀ hw₀ hcut hw₁] at hdeg3
      exact ⟨⟨⟨hV₁ hw₁, hdeg3⟩, hwG⟩, fun h => hw₀ (h ▸ hw₁)⟩
    · exfalso
      have hweq' : w = w₀ := hweq
      have hdeg3 : 3 ≤ (G.induce (V₁ ∪ {w₀})).degree w := hhub.2
      rw [hweq', Graph.degree_induce_union_singleton_far hl₀ hu₀ hw₀ hcut] at hdeg3
      omega
  · intro hmem
    have hmemG : w ∈ G.closedHubNbhd v := hmem.1
    have hwne : w ∉ ({w₀} : Set α) := hmem.2
    have hwG : G.PencilHub w := hmemG.1
    have hwcase : w ∈ G.closedNbhd v := hmemG.2
    have hwmem : w ∈ V₁ ∪ ({w₀} : Set α) :=
      Graph.closedNbhd_subset_of_mem hl₀ hu₀ hw₀ hcut hv hwcase
    have hw₁ : w ∈ V₁ := hwmem.resolve_right hwne
    have hcase' : w ∈ (G.induce (V₁ ∪ {w₀})).closedNbhd v := hNeq.symm ▸ hwcase
    refine ⟨⟨Or.inl hw₁, ?_⟩, hcase'⟩
    rw [Graph.degree_induce_union_singleton_of_mem hl₀ hu₀ hw₀ hcut hw₁]
    exact hwG.2

/-! ## A side that no edge leaves

When no edge crosses `V₁` (`lem:pencil-lift-two-sides`), nondegenerate realizations of `G[V₁]`
and of `G[V(G) \ V₁]` together form one of `G` (`hasNondegLiftRank_of_cutEdges_eq_empty`,
`EveryDimension/LiftSmall.lean`). For a set `S` such that every
link of `G` from a body of `S` ends in `S`, the degree, the closed hub-neighbourhood and the closed
neighbourhood of a body of `S` are the same in `G[S]` as in `G`; the case applies this to both
sides. -/

/-- **A body of a set closed under links keeps its degree in the induced graph**: if every link of
`G` from a body of `S` ends in `S`, each `v ∈ S` has the same degree in `G.induce S` as in `G`
(`Graph.degree_induce_eq_of_isLink_mem`). -/
theorem _root_.Graph.degree_induce_of_forall_isLink_mem [Finite β] {G : Graph α β} {S : Set α}
    (hS : ∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) {v : α} (hv : v ∈ S) :
    (G.induce S).degree v = G.degree v :=
  Graph.degree_induce_eq_of_isLink_mem hv fun e y hl => hS e v y hl hv

/-- **A body of a set closed under links keeps its closed hub-neighbourhood in the induced graph**:
with `S` as in `Graph.degree_induce_of_forall_isLink_mem` and `S ⊆ V(G)`, every member of either
closed hub-neighbourhood of `v ∈ S` lies in `S`, where degrees, and so hubs, agree. -/
theorem _root_.Graph.closedHubNbhd_induce_of_forall_isLink_mem [Finite β] {G : Graph α β}
    {S : Set α} (hSVG : S ⊆ V(G)) (hS : ∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) {v : α}
    (hv : v ∈ S) :
    (G.induce S).closedHubNbhd v = G.closedHubNbhd v := by
  ext w
  constructor
  · rintro ⟨⟨hwS, hdeg⟩, hw⟩
    rw [Graph.degree_induce_of_forall_isLink_mem hS hwS] at hdeg
    refine ⟨⟨hSVG hwS, hdeg⟩, ?_⟩
    rcases hw with rfl | ⟨e, hl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, ((Graph.induce_isLink G S e v w).mp hl).1⟩
  · rintro ⟨⟨hwG, hdeg⟩, hw⟩
    have hwS : w ∈ S := by
      rcases hw with rfl | ⟨e, hl⟩
      · exact hv
      · exact hS e v w hl hv
    refine ⟨⟨hwS, ?_⟩, ?_⟩
    · rwa [Graph.degree_induce_of_forall_isLink_mem hS hwS]
    · rcases hw with rfl | ⟨e, hl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, (Graph.induce_isLink G S e v w).mpr ⟨hl, hv, hwS⟩⟩

/-- **A body of a set closed under links keeps its closed neighbourhood in the induced graph**: the
form of `Graph.closedHubNbhd_induce_of_forall_isLink_mem` without hubs, and without `S ⊆ V(G)`. -/
theorem _root_.Graph.closedNbhd_induce_of_forall_isLink_mem {G : Graph α β}
    {S : Set α} (hS : ∀ e x y, G.IsLink e x y → x ∈ S → y ∈ S) {v : α} (hv : v ∈ S) :
    (G.induce S).closedNbhd v = G.closedNbhd v := by
  ext w
  constructor
  · rintro (rfl | ⟨e, hl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, ((Graph.induce_isLink G S e v w).mp hl).1⟩
  · rintro (rfl | ⟨e, hl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, (Graph.induce_isLink G S e v w).mpr ⟨hl, hv, hS e v w hl hv⟩⟩

end CombinatorialRigidity.Molecular
