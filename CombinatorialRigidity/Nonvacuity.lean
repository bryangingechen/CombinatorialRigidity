/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.BodyBar.GenericLift
public import CombinatorialRigidity.JacobsDegreeOne
public import CombinatorialRigidity.JacobsTheorem
public import CombinatorialRigidity.LamanTheorem
public import CombinatorialRigidity.Molecular.GenericLift.HingeGeneric
public import CombinatorialRigidity.Molecular.GenericLift.PanelGeneric
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.NondegenerateRank
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.RealizationTheorem
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Pair
public import CombinatorialRigidity.PebbleGame.Correctness
public import CombinatorialRigidity.SpaceForms.Laman
public import CombinatorialRigidity.SpaceForms.MolecularCurved
public import Mathlib.Combinatorics.SimpleGraph.Star
public import CombinatorialRigidity.Molecular.AlgebraicInduction.DeficiencyBound

/-!
# Non-vacuity witnesses for the main results

A main result can be free of `sorry` and use only the three standard axioms while no input
satisfies its hypotheses: `#print axioms` does not see that, and the theorem then says nothing.
Each theorem here applies one main result of `formalization.yaml` at a small input of its
intended class, with every hypothesis discharged, and states what the conclusion says at that
input (for an `iff`, the side the theorem derives there). Each is the closed declaration that
`PHASE-BOUNDARIES.md`'s close checklist asks of a main result, named after its row with
`_witness` (`tay_witness`'s, whose name already ends so, is `tay_witness_nonvacuous`).
`molecular_conjecture_witness` (`Molecular/AlgebraicInduction/Nonvacuity.lean`) is the one for
`molecular_conjecture`. One theorem, `holdsGenerally_earFree_witness`, applies instead a lemma of
a main result's induction, named after it in the same way. Two more,
`exists_hasPencilPanelRealization_distinct_witness` and `exists_liftedPicture_witness`, apply a
consequence of that induction and a lemma beside it.

## The witnesses

* `isGenericallyRigid_two_iff_exists_isLaman_le_witness`: Laman's theorem (Pollaczek-Geiringer,
  Laman) at `K₂`, the smallest graph its hypothesis `2 ≤ |V|` admits. `K₂` is Laman, so it is
  generically rigid in the plane.
* `jointRigidIn_homogenize_iff_witness`: the transfer of rigid frameworks from the plane to the
  hyperbolic form, at `K₂`: some two points of the plane, taken as vectors `(x, 1)`, are the joints
  of a framework that is rigid in the geometry of `diag(1, 1, -1)`.
* `laman_unitSphere_witness`, `laman_hyperboloid_witness`: Laman's theorem on the sphere and in the
  hyperbolic plane, at `K₂`, which has a rigid framework there.
* `exists_hasPanels_finrank_bodyMotions_eq_witness`,
  `exists_hasPencils_finrank_bodyMotions_eq_witness`: the molecular theorem and the pencil theorem
  by velocities, at the triangle, in the plane and in 3-space. Three bodies, each two of them joined
  by a hinge, have deficiency zero, so the frameworks that the theorems give are rigid.
* `exists_hasPanels_unitSphere_witness`, `exists_hasPencils_unitSphere_witness`,
  `exists_hasPanels_hyperboloid_witness`, `exists_hasPencils_hyperboloid_witness`: the same on the
  sphere and in hyperbolic space, in dimensions two and three.
* `linearRigidityMatroid_eq_rigidityMatroid_witness`: on two vertices, a placement at which the
  linear rigidity matroid equals the planar count matroid, and at which the row of `K₂`'s one
  edge is independent.
* `countMatroid_indep_iff_runPebbleGame_witness`: Lee and Streinu's pebble game, at the planar
  parameters `(k, ℓ) = (2, 3)`, accepts `K₂`, whose edge set is independent in the count matroid.
* `tutte_nash_williams_witness`: the double edge (two parallel edges between two vertices) is
  `(2, 2)`-sparse, so by Tutte and Nash-Williams it is the union of two edge-disjoint forests. It
  is the smallest multigraph that needs two.
* `kFrameMatroid_eq_unionPow_cycleMatroid_witness`: at the double edge and `k = 2`, Whiteley's
  identification of the generic `2`-frame matroid with the two-fold union of the cycle matroid,
  and what it gives there: the two parallel bars, a cycle of the graph, are independent in the
  `2`-frame matroid.
* `tay_witness_nonvacuous`: Tay's body-bar theorem at the triple edge (two bodies, three bars). It
  is `(3, 3)`-tight, the least such multigraph with a bar (a `(3, 3)`-tight one has `3|V| - 3`
  bars), so it carries an isostatic body-bar framework in the plane.
* `body_hinge_tay_witness`: Tay and Whiteley's body-hinge theorem at the triangle `K₃` (three
  bodies, pairwise hinged), whose 2-fold edge multiplication is `(3, 3)`-tight; on two bodies none
  is (`2|E| + 3 = 6` has no solution). So `K₃` carries an isostatic framework with two bars at
  each hinge.
* `isIndependent_and_isInfinitesimallyRigid_ofEndpoints_iff_witness`: Tay's theorem at a generic
  endpoint assignment, at the triple edge: an orientation and an endpoint assignment generic for
  row independence (a non-root of the abundance polynomial), at which the realization placing each
  bar between its endpoints is isostatic.
* `isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_witness`: Tay and
  Whiteley's body-hinge theorem at every generic hinge-point assignment, in Katoh and Tanigawa's
  sense of maximum rank (Jackson and Jordán 2010 Cor 6.3), at the triangle `K₃`, a minimal
  `0`-dof-graph. Some hinge-point assignment has maximum rank, and at every one the framework is
  infinitesimally rigid, as `2·K₃` packs three spanning trees.
* `isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_banana_witness`: the
  same theorem at the double edge (two bodies, two parallel hinges), a multigraph that is not
  simple (`banana_not_simple`): some hinge-point assignment has maximum rank, and at every one the
  framework is infinitesimally rigid, as `2·G` packs three spanning trees.
* `isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_loop_witness`: the
  same theorem at the double edge with a loop at one body, which is not loopless
  (`banana_addEdge_not_loopless`): the loop's hinge constrains nothing, and at every maximum-rank
  assignment, whose hinge at the loop may be degenerate, the framework is still infinitesimally
  rigid.
* `theorem_55_minimalKDof_gen_witness`: Katoh and Tanigawa's Theorem 5.5 at the single edge, a
  minimal `1`-dof-graph, with one edge label, which the edge uses. The single edge is simple, so
  it has a panel realization with nonparallel panels and one with a nondegenerate hinge, at rank
  `3 · (2 - 1) - 1 = 2`.
* `rankHypothesis_of_theorem_55_gen_witness`: Katoh and Tanigawa's Theorem 5.6 at the same single
  edge with its one label, a simple graph of deficiency `1`. It has a panel-hinge realization whose
  two panels are nonparallel, so that its hinge is nondegenerate, with infinitesimal motions of
  dimension `3 + 1 = 4`.
* `finrank_span_rigidityRows_of_isGenericNormals_witness`: the rank formula at generic panel
  normals (Jackson and Jordán 2010 §7) at the same single edge. Some panel-hinge framework on it has
  generic normals, and every such framework has rigidity matrix of rank `3 · (2 - 1) - 1 = 2`.
* `molecular_conjecture_multigraph_witness`: Tay and Whiteley's molecular conjecture, proved by
  Katoh and Tanigawa, for multigraphs, at the double edge, which is `0`-dof. The multigraph
  Theorem 5.6 gives it a rigid hinge-coplanar panel realization, so by the equivalence it has a
  rigid body-hinge realization with nondegenerate hinges.
* `pencil_realization_theorem_witness`: the pencil realization theorem at the star `K₁,₃`, the
  least simple graph with a body of degree three, the least degree at which the pencil condition
  (a body's hinges pass through one point) is not automatic. The star is simple, so it has a pencil
  realization at the deficiency rank whose adjacent bodies have distinct points.
* `pencilClaims_of_nonempty_witness`: the pencil realization theorem's general form at the same star
  on four of five bodies, a graph that is not spanning, with the same conclusion.
* `graded_pencil_claims_witness`: the pencil realization theorem in every dimension at
  the same star in dimension four, the least dimension the two pencil rows above do not reach.
  There a body's hinges are planes of its panel, a hyperplane, and the pencil condition asks them
  to contain a common line; two planes of a projective 3-space always share a line, so, as in
  dimension three, the condition first binds at the centre, of degree three. The star is simple,
  so it has a pencil realization at the deficiency rank whose adjacent bodies have linearly
  independent normals.
* `graded_pencil_claims_generic_witness`: the same theorem's generic conjunct at `K₂` in
  dimension four, the least simple graph with an edge. It is simple, and it satisfies the two hub
  conditions, as it has a nondegenerate pencil realization: that of the double edge restricts to its
  subgraph `K₂`, as no body of the double edge is a pencil hub.
* `holdsGenerally_earFree_witness`: an inner arm of the same generic conjunct, not a main
  result's hypothesis. The conjunct's induction removes a body of degree two at a good ear, whose
  condition `holdsGenerally_earFree` gives at a simple, nondegeneracy-feasible graph. The complete
  bipartite graph `K_{2,3}`, two bodies of degree three each linked to the three of degree two, is
  such a graph, and it has a good ear, at which the ear's condition holds.
* `exists_hasPencilPanelRealization_distinct_witness`: distinct points and distinct panels at the
  deficiency rank, also at `K_{2,3}` and also not a main result. `K_{2,3}` has no triangle and only
  two bodies of degree three, so it has a pencil realization of its deficiency rank, `24`, in which
  adjacent bodies have both distinct points and distinct panels.
* `exists_liftedPicture_witness`: the lemma that lifted pictures lose nothing
  (`HasPencilPanelRealization.exists_liftedPicture`), also at `K_{2,3}` and also not a main
  result. The flat configuration over an admissible picture of `K_{2,3}` is a pencil realization
  with independent points at adjacent bodies and three independent points in every closed
  neighbourhood, the lemma's two hypotheses on the points.
* `pencilNondegFeasible_iff_witness`: the characterization of the multigraphs with a nondegenerate
  pencil realization, at `K_{2,3}`, the least simple graph with two bodies of degree three that are
  not adjacent. No hub is adjacent to another, so both conditions hold, and `K_{2,3}` has a
  nondegenerate pencil realization, whose two bodies of degree three have different panels.
* `molecule_rank_formula_witness`: Jackson and Jordán's molecule rank formula (Katoh and
  Tanigawa's Corollary 5.7) at the triangle `K₃`, the least simple graph of minimum degree two.
  Its multigraph is a triangle, `0`-dof, so the square `K₃² = K₃` has generic rank `3 · 3 - 6 = 3`.
* `jacobs_witness`: Jacobs' conjecture (Jackson and Jordán's Theorem 5.4) at the path `P₃`, the
  least graph whose square has an edge it lacks. Its square, the triangle, meets the
  three-dimensional Laman count, so its edges are independent in the generic rigidity matroid.
* `degree_one_rank_witness`: Jackson and Jordán's degree-one rank formula at the paw (a triangle
  with a pendant edge), the least connected non-tree whose core is not the whole graph. Its core
  is the triangle, so the pendant vertex adds `2 + 1 = 3` to the rank of the square.
* `molecule_generic_square_packing_witness`: Jackson and Jordán's generic rigidity of squares from
  six spanning trees at `K₃`, the least simple graph on more than one vertex whose multiplied graph
  `5·G` has six edge-disjoint spanning trees. The six trees are paths of length two, exhibited, and
  so is a generic placement, at which the triangle is infinitesimally rigid in 3-space.

The body-bar and body-hinge rows are taken in the plane, `n = 2`, where `d = bodyBarDim 2 = 3` and
each hinge is two bars (`bodyHingeMult 2 = 2`): at `n = 1` a hinge carries no bar
(`bodyHingeMult 1 = 0`) and a body's one motion is a translation (`bodyBarDim 1 = 1`). So are
Theorems 5.5 and 5.6, the rank formula at generic panel normals and the molecular conjecture for
multigraphs, whose least dimension is `n = 2` (a panel is a line and a hinge a point); the pencil
rows are stated at `n = 3`, the pencil row in every dimension at `d = 4` (Lean's `m = d - 2 = 2`,
grade `3`), its good-ear arm in dimension three, and the molecule and Jacobs rows, about the square
of a graph, in 3-space.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity

open SimpleGraph

/-! ### The planar rows, at `K₂` -/

/-- **Laman's theorem (Pollaczek-Geiringer, Laman) at `K₂`**:
`SimpleGraph.isGenericallyRigid_two_iff_exists_isLaman_le` at the complete graph on two vertices,
its hypothesis `2 ≤ |V|` met with equality. `K₂` is its own Laman spanning subgraph
(`SimpleGraph.top_fin_two_isLaman`), so it is generically rigid in the plane. -/
theorem isGenericallyRigid_two_iff_exists_isLaman_le_witness :
    (⊤ : SimpleGraph (Fin 2)).IsGenericallyRigid 2 :=
  (isGenericallyRigid_two_iff_exists_isLaman_le (by simp)).mpr ⟨⊤, le_rfl, top_fin_two_isLaman⟩

open SpaceForms Molecular in
/-- **Rigid frameworks in the plane and in the geometry of a form, at `K₂`**:
`SpaceForms.jointRigidIn_homogenize_iff` for `p = diag(1, 1, -1)`. `K₂` has a rigid framework in the
plane, and the vectors `(x a, 1)` of its joints give one that is rigid in the geometry of `p`. -/
theorem jointRigidIn_homogenize_iff_witness : ∃ x : Fin 2 → Fin 2 → ℝ,
    JointRigidIn (lorentz 2) (⊤ : SimpleGraph (Fin 2)).Adj fun a => homogenize (x a) :=
  ((isGenericallyRigid_two_iff_exists_jointRigid _).1
    isGenericallyRigid_two_iff_exists_isLaman_le_witness).imp fun x hx =>
      (jointRigidIn_homogenize_iff (transpose_lorentz 2) (isUnit_lorentz 2) x).2 hx

open SpaceForms in
/-- **Laman's theorem on the sphere, at `K₂`**: `SpaceForms.laman_unitSphere` at the complete graph
on two vertices, its hypothesis `2 ≤ |V|` met with equality. -/
theorem laman_unitSphere_witness : ∃ y : Fin 2 → Fin 3 → ℝ, (∀ a, y a ∈ unitSphere 2) ∧
    JointRigidIn 1 (⊤ : SimpleGraph (Fin 2)).Adj y :=
  (laman_unitSphere _ (by simp)).2 ⟨⊤, le_rfl, top_fin_two_isLaman⟩

open SpaceForms in
/-- **Laman's theorem in the hyperbolic plane, at `K₂`**: `SpaceForms.laman_hyperboloid` at the
complete graph on two vertices, its hypothesis `2 ≤ |V|` met with equality. -/
theorem laman_hyperboloid_witness : ∃ y : Fin 2 → Fin 3 → ℝ, (∀ a, y a ∈ hyperboloid 2) ∧
    JointRigidIn (lorentz 2) (⊤ : SimpleGraph (Fin 2)).Adj y :=
  (laman_hyperboloid _ (by simp)).2 ⟨⊤, le_rfl, top_fin_two_isLaman⟩

/-- **The planar rigidity matroid as a linear matroid, on two vertices**:
`SimpleGraph.linearRigidityMatroid_eq_rigidityMatroid` at `V = Fin 2`. Its placement `p` makes
the linear rigidity matroid the planar count matroid, so the row of `K₂`'s one edge, a
`(2, 3)`-sparse edge set, is independent at `p`. -/
theorem linearRigidityMatroid_eq_rigidityMatroid_witness :
    ∃ p : Framework (Fin 2) 2,
      linearRigidityMatroid (Fin 2) 2 p = rigidityMatroid (Fin 2) ∧
        (linearRigidityMatroid (Fin 2) 2 p).Indep (⊤ : SimpleGraph (Fin 2)).edgeSet := by
  obtain ⟨p, hp⟩ := linearRigidityMatroid_eq_rigidityMatroid (V := Fin 2)
  refine ⟨p, hp, ?_⟩
  rw [hp, rigidityMatroid, countMatroid_indep_iff, fromEdgeSet_edgeSet]
  exact ⟨subset_rfl, top_fin_two_isLaman.isSparse⟩

/-- **The pebble game accepts `K₂`**: `SimpleGraph.countMatroid_indep_iff_runPebbleGame` at `K₂`
and `(k, ℓ) = (2, 3)`, its hypothesis `ℓ < 2k` met. `K₂`'s edge set is independent in the
`(2, 3)`-count matroid, as `K₂` is `(2, 3)`-sparse, so the game's verdict accepts. -/
theorem countMatroid_indep_iff_runPebbleGame_witness :
    (PebbleGame.PartialOrientation.runPebbleGame (⊤ : SimpleGraph (Fin 2)) 2 3
      (by norm_num)).isAccept := by
  rw [← countMatroid_indep_iff_runPebbleGame, countMatroid_indep_iff, fromEdgeSet_edgeSet]
  exact ⟨subset_rfl, top_fin_two_isLaman.isSparse⟩

/-! ### The matroid rows, at the double edge and `k = 2` -/

/-- The `m`-fold edge, `Graph.banana 0 1 univ` on two vertices and `m` parallel edges, is
`(k, ℓ)`-sparse when `m + ℓ ≤ 2k`: a nonempty set of its edges spans both vertices and has at most
`m` edges. So the double edge is `(2, 2)`-sparse, and the triple edge `(3, 3)`-sparse. -/
private theorem banana_isSparse {m k ℓ : ℕ} (h : m + ℓ ≤ 2 * k) :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin m))).IsSparse k ℓ := by
  intro E' _ hne
  have hV : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin m))).spanningVerts E' = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨hne.some, hne.some_mem, by fin_cases x <;> simp⟩
  have hE : E'.ncard ≤ m := (Set.ncard_le_card E').trans_eq (Nat.card_fin m)
  rw [hV, Set.ncard_univ, Nat.card_fin]
  omega

/-- **Tutte–Nash-Williams at the double edge**: `Graph.tutte_nash_williams` at the double edge and
`k = 2`. The double edge is `(2, 2)`-sparse, so it is the union of two edge-disjoint forests. -/
theorem tutte_nash_williams_witness :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsForestPacking 2 :=
  Graph.tutte_nash_williams.mpr (banana_isSparse (by norm_num))

open Matroid in
/-- **Whiteley's identification at the double edge**:
`Graph.kFrameMatroid_eq_unionPow_cycleMatroid` at the double edge and `k = 2`, and what it gives
there. By the identification, the two parallel bars are independent in the generic `2`-frame
matroid, as they are in the two-fold union of the cycle matroid: the double edge is
`(2, 2)`-sparse. -/
theorem kFrameMatroid_eq_unionPow_cycleMatroid_witness :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).kFrameMatroid 2 =
        (Matroid.Union fun _ : Fin 2 ↦
          (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).cycleMatroid) ↾
          E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) ∧
      ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).kFrameMatroid 2).Indep
        E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) := by
  refine ⟨Graph.kFrameMatroid_eq_unionPow_cycleMatroid, ?_⟩
  rw [Graph.kFrameMatroid_eq_unionPow_cycleMatroid, Matroid.restrict_indep_iff,
    Graph.unionPow_cycleMatroid_indep_iff_isSparse_restrict subset_rfl, Graph.restrict_self]
  exact ⟨banana_isSparse (by norm_num), subset_rfl⟩

/-! ### The body-bar and body-hinge rows, in the plane -/

/-- The triple edge, `Graph.banana 0 1 univ` on two vertices and three edges, is `(3, 3)`-tight:
it is `(3, 3)`-sparse, and `3 + 3 = 3 · 2`. -/
private theorem banana_isTight_three_three :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).IsTight 3 3 :=
  ⟨banana_isSparse (by norm_num), by simp⟩

/-- **Tay's theorem at the triple edge**: `Graph.BodyBarFramework.tay_witness` in the plane
(`n = 2`, `d = 3`) at the triple edge, from its `(3, 3)`-tightness. Two bodies joined by three bars
carry an isostatic body-bar framework: independent and infinitesimally rigid. -/
theorem tay_witness_nonvacuous :
    ∃ (F : Graph.BodyBarFramework 2 (Fin 2) (Fin 3))
      (_ : F.graph = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3)))
      (D : Graph.orientation F.graph), F.IsIndependent D ∧ F.IsInfinitesimallyRigid D :=
  (Graph.BodyBarFramework.tay_witness _).2.mpr banana_isTight_three_three

/-- The triangle `K₃`, as a multigraph, has a `(3, 3)`-tight 2-fold edge multiplication: six bars
on three vertices, `6 + 3 = 3 · 3`, and a nonempty set of bars missing a vertex spans the other two
and holds at most the two copies of the edge between them, `2 + 3 ≤ 3 · 2`. -/
private theorem ofSimpleGraph_top_edgeMultiply_isTight :
    ((Graph.OfSimpleGraph (⊤ : SimpleGraph (Fin 3))).edgeMultiply 2).IsTight 3 3 := by
  have hK : E(Graph.OfSimpleGraph (⊤ : SimpleGraph (Fin 3))).ncard = 3 := by
    rw [Graph.edgeSet_OfSimpleGraph, Set.ncard_eq_toFinset_card']
    decide
  refine ⟨fun E' hE' hne ↦ ?_, ?_⟩
  · by_cases hS : ∀ x, x ∈ ((Graph.OfSimpleGraph ⊤).edgeMultiply 2).spanningVerts E'
    · have hE : E'.ncard ≤ 6 := (Set.ncard_le_ncard hE').trans
        (by rw [Graph.edgeMultiply_edgeSet_ncard, hK])
      rw [Set.eq_univ_of_forall hS, Set.ncard_univ, Nat.card_fin]
      omega
    · -- `E'` misses a vertex `w`: its bars are copies of the one edge avoiding `w`.
      obtain ⟨w, hw⟩ := not_forall.mp hS
      have hsub : E' ⊆ {p : Sym2 (Fin 3) × Fin 2 | ¬p.1.IsDiag ∧ w ∉ p.1} := by
        intro p hp
        obtain ⟨x, y, hxy, hp1⟩ := hE' hp
        refine ⟨hp1 ▸ Sym2.mk_isDiag_iff.not.mpr hxy, fun hwp ↦ hw ⟨p, hp, ?_⟩⟩
        rw [← hp1, Sym2.mem_iff] at hwp
        rcases hwp with rfl | rfl
        · exact ⟨y, hxy, hp1⟩
        · exact ⟨x, Ne.symm hxy, Sym2.eq_swap.trans hp1⟩
      have hE : E'.ncard ≤ 2 := (Set.ncard_le_ncard hsub).trans
        (by fin_cases w <;> (rw [Set.ncard_eq_toFinset_card']; decide))
      -- A bar of `E'` spans its two ends.
      obtain ⟨p, hp⟩ := hne
      obtain ⟨x, y, hxy, hp1⟩ := hE' hp
      have hV : ({x, y} : Set (Fin 3)) ⊆
          ((Graph.OfSimpleGraph ⊤).edgeMultiply 2).spanningVerts E' := by
        rintro z (rfl | rfl)
        · exact ⟨p, hp, y, hxy, hp1⟩
        · exact ⟨p, hp, x, Ne.symm hxy, Sym2.eq_swap.trans hp1⟩
      have := (Set.ncard_pair hxy).symm.trans_le (Set.ncard_le_ncard hV)
      omega
  · rw [Graph.edgeMultiply_edgeSet_ncard, hK]
    simp

/-- **Tay and Whiteley's body-hinge theorem at the triangle**:
`Graph.BodyHingeFramework.body_hinge_tay` in the plane (`n = 2`, two bars at each hinge) at `K₃`,
from the `(3, 3)`-tightness of its 2-fold edge multiplication. Three bodies, each two joined by a
hinge of two bars, carry an isostatic framework: independent and infinitesimally rigid. -/
theorem body_hinge_tay_witness :
    ∃ (F : Graph.BodyHingeFramework 2 (Fin 3) (Sym2 (Fin 3)))
      (_ : F.graph = Graph.OfSimpleGraph (⊤ : SimpleGraph (Fin 3)))
      (D : Graph.orientation (F.graph.edgeMultiply (Graph.bodyHingeMult 2))),
        F.IsIndependent D ∧ F.IsInfinitesimallyRigid D :=
  (Graph.BodyHingeFramework.body_hinge_tay _).2.mpr ofSimpleGraph_top_edgeMultiply_isTight

open Graph.BodyBarFramework in
/-- **Tay's theorem at a generic endpoint assignment, at the triple edge**:
`Graph.BodyBarFramework.isIndependent_and_isInfinitesimallyRigid_ofEndpoints_iff` in the plane at
the triple edge. It has an orientation `D` (`Graph.orientation_nonempty`) and an endpoint
assignment `q` generic for `D` (`exists_isGenericEndpoints`, a non-root of the polynomial of
`exists_isGenericEndpoints_abundance`); as the triple edge is `(3, 3)`-tight, the realization
placing each bar between its endpoints under `q` is isostatic. -/
theorem isIndependent_and_isInfinitesimallyRigid_ofEndpoints_iff_witness :
    ∃ (D : Graph.orientation (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))))
      (q : Fin 3 × Bool × Fin 2 → ℝ), IsGenericEndpoints _ D q ∧
        (ofEndpoints _ q).IsIndependent D ∧ (ofEndpoints _ q).IsInfinitesimallyRigid D := by
  obtain ⟨D⟩ := Graph.orientation_nonempty
    (G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3)))
  obtain ⟨q, hq⟩ := exists_isGenericEndpoints (n := 2) _ D
  exact ⟨D, q, hq,
    (isIndependent_and_isInfinitesimallyRigid_ofEndpoints_iff hq).mpr banana_isTight_three_three⟩

/-- The edges of the multigraph `K̃₃ = K₃.shadowGraph` of the triangle: its three edges, each with
its `Sym2` label. -/
private theorem top_fin_three_shadowGraph_edgeSet :
    E((⊤ : SimpleGraph (Fin 3)).shadowGraph)
      = {s(0, 1), s(1, 2), s(0, 2)} := by
  ext e
  rw [Graph.edgeSet_eq_setOfPred_exists_isLink]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, _, by decide, rfl⟩

/-- The multigraph `K̃₃ = K₃.shadowGraph` of the triangle is a triangle, so it is `0`-dof whenever
`bodyBarDim n ≥ 3` (`Graph.isKDof_zero_of_triangle`): in the plane (`bodyBarDim 2 = 3`) and in
3-space (`bodyBarDim 3 = 6`). -/
private theorem top_fin_three_shadowGraph_isKDof_zero {n : ℕ} (hD : 3 ≤ Graph.bodyBarDim n) :
    (⊤ : SimpleGraph (Fin 3)).shadowGraph.IsKDof n 0 := by
  refine Graph.isKDof_zero_of_triangle hD (x := 0) (y := 1) (z := 2)
    (exy := s(0, 1)) (eyz := s(1, 2)) (exz := s(0, 2))
    (by decide) (by decide) (by decide) ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ?_
    top_fin_three_shadowGraph_edgeSet
  rw [shadowGraph_vertexSet]
  ext x
  fin_cases x <;> simp

/-- The triangle is a *minimal* `0`-dof-graph in the plane. A base of `M(2·K₃)` has
`3 · (3 - 1) - 0 = 6` elements (`Graph.isBase_ncard_add_deficiency_eq`), and the copies of two
edges are only four, so every base meets the copies of each edge. -/
private theorem top_fin_three_shadowGraph_isMinimalKDof_zero_two :
    (⊤ : SimpleGraph (Fin 3)).shadowGraph.IsMinimalKDof 2 0 := by
  classical
  have hK := top_fin_three_shadowGraph_isKDof_zero (n := 2) (by decide)
  refine ⟨hK, fun B hB e he ↦ ?_⟩
  have hcard := Graph.isBase_ncard_add_deficiency_eq _ 2 (by decide) ⟨0, by simp⟩ hB
  rw [hK.deficiency_eq, shadowGraph_vertexSet, Set.ncard_univ,
    show Graph.bodyBarDim 2 = 3 from rfl] at hcard
  have h3 : Nat.card (Fin 3) = 3 := Nat.card_fin 3
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  -- Otherwise the base lies in the copies of the two other edges.
  have hsub : B ⊆ (E((⊤ : SimpleGraph (Fin 3)).shadowGraph) \ {e}) ×ˢ Set.univ := by
    intro p hp
    have hpE : p.1 ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph) := hB.subset_ground hp
    refine ⟨⟨hpE, fun hpe ↦ ?_⟩, Set.mem_univ _⟩
    have : p ∈ B ∩ Graph.edgeFiber e 2 := ⟨hp, hpe⟩
    rw [hempty] at this
    exact this
  have hE3 : (E((⊤ : SimpleGraph (Fin 3)).shadowGraph)).ncard = 3 := by
    rw [top_fin_three_shadowGraph_edgeSet, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by simp)]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_prod, Set.ncard_sdiff_singleton_of_mem he, hE3, Set.ncard_univ] at hle
  have h2 : Nat.card (Fin (Graph.bodyHingeMult 2)) = 2 := by rw [Nat.card_fin]; decide
  rw [h2] at hle
  omega

open Molecular.BodyHingeFramework in
/-- **Tay and Whiteley's body-hinge theorem at every generic hinge-point assignment, at the
triangle**: `isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees`
(`Molecular.BodyHingeFramework`; Jackson and Jordán 2010 Cor 6.3), at Katoh and Tanigawa's
genericity, maximum rank, in the plane (`n = 2`, grade `k = 1`, so a hinge is one point of the
plane) at `K₃`, with the labels of `SimpleGraph.shadowGraph`. `K₃` is simple, has its three bodies
as vertices, and is a minimal `0`-dof-graph. Some hinge-point assignment has maximum rank over it
(`exists_isMaxRankHingePoints`), and, as `2·K₃` packs three edge-disjoint spanning trees, the
framework at every such assignment is infinitesimally rigid. -/
theorem isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_witness :
    (∃ q, IsMaxRankHingePoints (K := ℝ) (k := 1) (⊤ : SimpleGraph (Fin 3)).shadowGraph q) ∧
      ∀ q, IsMaxRankHingePoints (K := ℝ) (k := 1) (⊤ : SimpleGraph (Fin 3)).shadowGraph q →
        (ofHinge (⊤ : SimpleGraph (Fin 3)).shadowGraph
          fun e a b ↦ q (e, a, b)).IsInfinitesimallyRigidOn Set.univ := by
  have hne : V((⊤ : SimpleGraph (Fin 3)).shadowGraph).Nonempty := ⟨0, by simp⟩
  have : NeZero (Graph.bodyHingeMult 2) := ⟨by decide⟩
  refine ⟨exists_isMaxRankHingePoints le_rfl _, ?_⟩
  have h := (isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees (K := ℝ)
    (k := 1) (n := 2) le_rfl rfl _ hne (shadowGraph_vertexSet _)).mpr
    ((Graph.deficiency_eq_zero_iff_exists_spanningTrees _ 2 hne).mp
      top_fin_three_shadowGraph_isMinimalKDof_zero_two.1.deficiency_eq)
  simpa using h

open Molecular.BodyHingeFramework in
/-- **The generic body-hinge theorem at the double edge, in the plane**: two bodies joined by two
parallel hinges (each a point of the plane, `k = 1`), with three labels, which do not exceed
`3 · (2 - 1)`: the theorem assumes nothing of the labels. Some hinge-point assignment has maximum
rank over it, and at every such assignment the framework is infinitesimally rigid,
as `2·G` packs three edge-disjoint spanning trees. The double edge is a multigraph with parallel
edges, not a simple graph. -/
theorem isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_banana_witness :
    (∃ q, IsMaxRankHingePoints (K := ℝ) (k := 1)
        (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))) q) ∧
      ∀ q, IsMaxRankHingePoints (K := ℝ) (k := 1)
          (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))) q →
        (ofHinge (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3)))
          fun e a b ↦ q (e, a, b)).IsInfinitesimallyRigidOn Set.univ := by
  have hspan : V(Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> simp
  have hne : V(Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).Nonempty := by
    rw [hspan]; exact Set.univ_nonempty
  have hdef : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).deficiency 2 = 0 :=
    Graph.isKDof_zero_of_parallel_pair (by decide) (x := 0) (y := 1) (e₁ := 0) (e₂ := 1)
      (by decide) (by simp) (by simp) (by decide) (by simp) (by simp)
  have : NeZero (Graph.bodyHingeMult 2) := ⟨by decide⟩
  refine ⟨exists_isMaxRankHingePoints le_rfl _, ?_⟩
  have h := (isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees (K := ℝ)
    (k := 1) (n := 2) le_rfl rfl _ hne hspan).mpr
    ((Graph.deficiency_eq_zero_iff_exists_spanningTrees _ 2 hne).mp hdef)
  rwa [hspan] at h

open Molecular.BodyHingeFramework in
/-- **The generic body-hinge theorem at the double edge with a loop, in the plane**: the double
edge with a third hinge, a loop at body `0`. A loop's hinge constrains no motion and crosses no
partition, so the deficiency is still `0` (`deficiency_le_deficiency_of_le_vertexSet_eq`), and at
every maximum-rank hinge-point assignment the framework is infinitesimally rigid, though maximum
rank asks nothing of the loop's hinge, which may be degenerate. -/
theorem isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees_loop_witness :
    (∃ q, IsMaxRankHingePoints (K := ℝ) (k := 1)
        ((Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).addEdge 2 0 0) q) ∧
      ∀ q, IsMaxRankHingePoints (K := ℝ) (k := 1)
          ((Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).addEdge 2 0 0) q →
        (ofHinge ((Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).addEdge 2 0 0)
          fun e a b ↦ q (e, a, b)).IsInfinitesimallyRigidOn Set.univ := by
  set H := Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3)) with hH
  set G := H.addEdge 2 0 0 with hG
  have hspanH : V(H) = Set.univ := Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> simp [hH]
  have hspan : V(G) = Set.univ := by
    rw [hG, Graph.vertexSet_addEdge, hspanH]; exact Set.union_univ _
  have hne : V(G).Nonempty := by rw [hspan]; exact Set.univ_nonempty
  have hdefH : H.deficiency 2 = 0 :=
    Graph.isKDof_zero_of_parallel_pair (by decide) (x := 0) (y := 1) (e₁ := 0) (e₂ := 1)
      (by decide) (by simp [hH]) (by simp [hH]) (by decide) (by simp [hH]) (by simp [hH])
  have hle : H ≤ G := Graph.le_addEdge (by simp [hH])
  have hdef : G.deficiency 2 = 0 := by
    refine le_antisymm ?_ (G.deficiency_nonneg 2 hne)
    rw [← hdefH]
    exact Graph.deficiency_le_deficiency_of_le_vertexSet_eq (by decide) hle
      (by rw [hspan, hspanH])
  have hloop : G.IsLink 2 0 0 := Graph.addEdge_isLink H 2 0 0
  have : NeZero (Graph.bodyHingeMult 2) := ⟨by decide⟩
  refine ⟨exists_isMaxRankHingePoints le_rfl _, ?_⟩
  have h := (isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees (K := ℝ)
    (k := 1) (n := 2) le_rfl rfl G hne hspan).mpr
    ((Graph.deficiency_eq_zero_iff_exists_spanningTrees _ 2 hne).mp hdef)
  rwa [hspan] at h

/-- The double edge is not simple: it has two parallel edges. -/
theorem banana_not_simple : ¬ (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).Simple := by
  intro h
  have := h.eq_of_isLink (e := 0) (f := 1) (x := 0) (y := 1) (by simp) (by simp)
  exact absurd this (by decide)

/-- The double edge with a loop is not loopless. -/
theorem banana_addEdge_not_loopless :
    ¬ ((Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).addEdge 2 0 0).Loopless := by
  intro h
  exact h.not_isLoopAt 2 0 (Graph.addEdge_isLink _ 2 0 0)


/-! ### The molecular rows -/

section

open Molecular

/-- The single edge on two bodies is a minimal `1`-dof-graph when `D = bodyBarDim n ≥ 2`. A
partition separating its two bodies has `D`-deficiency `D · 1 - (D - 1) · 1 = 1` and the one-part
partition `0`, so `def(G̃) = 1`. A base of `M(G̃)` then has `D(2 - 1) - 1 = D - 1 ≥ 1` elements
(`Graph.isBase_ncard_add_deficiency_eq`), each a copy of the one edge, so it meets that edge's
copies. -/
private theorem singleEdge_isMinimalKDof_one {β : Type*} [Finite β] [DecidableEq β] {n : ℕ}
    (hD : 2 ≤ Graph.bodyBarDim n) (e : β) :
    (Graph.singleEdge (0 : Fin 2) 1 e).IsMinimalKDof n 1 := by
  classical
  have hpd : ∀ f : Fin 2 → Fin 2,
      (Graph.singleEdge (0 : Fin 2) 1 e).partitionDef n f = if f 0 = f 1 then 0 else 1 := by
    intro f
    have hcross : (Graph.singleEdge (0 : Fin 2) 1 e).crossingEdges f =
        if f 0 = f 1 then ∅ else {e} := by
      ext e'
      simp only [Graph.crossingEdges, Graph.edgeSet_singleEdge, Graph.singleEdge_isLink]
      split_ifs with h <;> simp [h, eq_comm]
    have hparts : (Graph.singleEdge (0 : Fin 2) 1 e).numParts f = if f 0 = f 1 then 1 else 2 := by
      rw [Graph.numParts, Graph.vertexSet_singleEdge, Set.image_pair]
      split_ifs with h
      · simp [h]
      · exact Set.ncard_pair h
    rw [Graph.partitionDef, hcross, hparts]
    split_ifs <;> simp
  have hdef : (Graph.singleEdge (0 : Fin 2) 1 e).IsKDof n 1 := by
    have : Nonempty (Fin 2 → Fin 2) := ⟨id⟩
    refine le_antisymm (ciSup_le fun f ↦ ?_) ?_
    · rw [hpd]
      split_ifs <;> simp
    · simpa [hpd] using (Graph.singleEdge (0 : Fin 2) 1 e).partitionDef_le_deficiency n id
  refine ⟨hdef, fun B hB e' he' ↦ ?_⟩
  have hcard := (Graph.singleEdge (0 : Fin 2) 1 e).isBase_ncard_add_deficiency_eq n (by omega)
    ⟨0, by simp⟩ hB
  rw [hdef.deficiency_eq, Graph.vertexSet_singleEdge, Set.ncard_pair (by decide)] at hcard
  obtain ⟨p, hp⟩ : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hpE : p.1 ∈ E(Graph.singleEdge (0 : Fin 2) 1 e) := hB.subset_ground hp
  rw [Graph.edgeSet_singleEdge, Set.mem_singleton_iff] at hpE he'
  exact ⟨p, hp, hpE.trans he'.symm⟩

/-- **Katoh and Tanigawa's Theorem 5.5 at the single edge, in the plane**:
`Molecular.PanelHingeFramework.theorem_55_minimalKDof_gen` at `n = 2` and grade `k = 1`
(`bodyBarDim 2 = screwDim 1 = 3`), at the single edge on two bodies, a minimal `1`-dof-graph, with
one edge label, which the edge uses: the theorem assumes nothing of the labels.
The single edge is simple, so both sides of the conditioned pair hold: a panel-hinge realization
whose two panels are nonparallel, and a panel realization whose hinge is nondegenerate and lies in
both panels, each with rigidity matrix of rank `3 · (2 - 1) - 1 = 2`. -/
theorem theorem_55_minimalKDof_gen_witness :
    PanelHingeFramework.HasNonparallelFullRankRealization ℝ 1 2
        (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1)) ∧
      HasPanelRealization ℝ 1 2 (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1)) := by
  obtain ⟨hgen, hpanel⟩ := PanelHingeFramework.theorem_55_minimalKDof_gen (K := ℝ) (k := 1)
    (n := 2) le_rfl
    (Graph.bodyBarDim_eq_screwDim_sub_one (by norm_num))
    (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1)) (singleEdge_isMinimalKDof_one (by decide) 0)
    (by rw [Graph.vertexSet_singleEdge]; exact (Set.ncard_pair (by decide)).ge)
  exact ⟨hgen (Graph.singleEdge_simple (by decide) 0), hpanel⟩

/-- **Katoh and Tanigawa's Theorem 5.6 at the single edge, in the plane**:
`Molecular.PanelHingeFramework.rankHypothesis_of_theorem_55_gen` at `n = 2` (grade `k = 1`, so a
panel is a line and a hinge a point), at the single edge on two bodies, which is simple and has both
bodies as vertices, with one edge label, which the edge uses. Its deficiency is `1`, as it is a
minimal `1`-dof-graph. So it has a panel-hinge realization whose two lines are nonparallel, and so
meet in the hinge point of the edge, which is nondegenerate, with a space of infinitesimal motions
of dimension `3 + 1 = 4`: the three trivial motions and the rotation of one body about the hinge. -/
theorem rankHypothesis_of_theorem_55_gen_witness :
    ∃ Q : PanelHingeFramework ℝ 1 (Fin 2) (Fin 1),
      Q.graph = Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1) ∧ Q.IsNonparallel ∧
        Q.toBodyHinge.supportExtensor 0 ≠ 0 ∧
        Module.finrank ℝ Q.toBodyHinge.infinitesimalMotions = 4 := by
  obtain ⟨Q, hQg, hQnp, hrank⟩ := PanelHingeFramework.rankHypothesis_of_theorem_55_gen (K := ℝ)
    (n := 2) le_rfl (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1)) ⟨0, by simp⟩
    (Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> simp) (Graph.singleEdge_simple (by decide) 0)
  have hdef : (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1)).deficiency 2 = 1 :=
    (singleEdge_isMinimalKDof_one (by decide) 0).1.deficiency_eq
  -- The selector gives the edge its two ends, which are distinct.
  have hlink : Q.graph.IsLink 0 (Q.ends 0).1 (Q.ends 0).2 :=
    Q.isLink_ends.isLink (e := 0) (u := 0) (v := 1) (by rw [hQg]; simp)
  refine ⟨Q, hQg, hQnp, Q.supportExtensor_ne_zero_of_isGeneralPosition hQnp.isGeneralPosition ?_,
    ?_⟩
  · rw [hQg, Graph.singleEdge_isLink] at hlink
    omega
  · -- `dim Z = screwDim 1 + def(G̃) = 3 + 1`.
    rw [hdef] at hrank
    exact Int.ofNat_inj.mp hrank

/-- **The rank formula at generic panel normals (Jackson and Jordán 2010 §7) at the single edge, in
the plane**: `Molecular.PanelHingeFramework.finrank_span_rigidityRows_of_isGenericNormals` at
`n = 2` (grade `k = 1`, so a panel is a line and a hinge a point), at the single edge on two bodies,
a minimal `1`-dof-graph, which is simple and has both bodies as vertices, with one edge label,
which the edge uses: the theorem assumes nothing of the labels. Some panel-hinge framework on it has
generic normals (`exists_isGenericNormals`), and every such framework has rigidity matrix of rank
`3 · (2 - 1) - 1 = 2`: the hinge's two independent constraints. -/
theorem finrank_span_rigidityRows_of_isGenericNormals_witness :
    (∃ Q : PanelHingeFramework ℝ 1 (Fin 2) (Fin 1),
        Q.graph = Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1) ∧ Q.IsGenericNormals) ∧
      ∀ Q : PanelHingeFramework ℝ 1 (Fin 2) (Fin 1),
        Q.graph = Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1) → Q.IsGenericNormals →
          Module.finrank ℝ (Submodule.span ℝ Q.toBodyHinge.rigidityRows) = 2 := by
  refine ⟨PanelHingeFramework.exists_isGenericNormals _, fun Q hQ hq ↦ ?_⟩
  have h := PanelHingeFramework.finrank_span_rigidityRows_of_isGenericNormals (K := ℝ) (n := 2)
    le_rfl (Graph.singleEdge (0 : Fin 2) 1 (0 : Fin 1))
    ⟨0, by simp⟩ (Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> simp)
    (Graph.singleEdge_simple (by decide) 0) Q hQ hq
  rw [(singleEdge_isMinimalKDof_one (n := 2) (by decide) 0).1.deficiency_eq,
    Graph.vertexSet_singleEdge, Set.ncard_pair (by decide)] at h
  norm_num [screwDim] at h
  exact_mod_cast h

/-- **The molecular conjecture for multigraphs at the double edge, in the plane**:
`Molecular.molecular_conjecture_multigraph` at `n = 2` (a panel is a line and a hinge a point) at
the double edge, two bodies joined by two parallel hinges, which the simple-graph form
`molecular_conjecture` excludes, with three labels, which do not exceed `3 · (2 - 1)`: the
equivalence assumes nothing of the labels. The double edge
is `0`-dof (`Graph.isKDof_zero_of_parallel_pair`), so the multigraph Theorem 5.6
(`theorem_55_6_multigraph_gen`) gives it a hinge-coplanar panel realization at full rank, which is
infinitesimally rigid (`BodyHingeFramework.rankHypothesis_zero_iff`). By the equivalence, the
double edge has an infinitesimally rigid body-hinge realization with every hinge nondegenerate
(at its edges). -/
theorem molecular_conjecture_multigraph_witness :
    ∃ F : BodyHingeFramework ℝ 1 (Fin 2) (Fin 3),
      F.graph = Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3)) ∧
        (∀ e ∈ E(Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))), F.supportExtensor e ≠ 0) ∧
          F.IsInfinitesimallyRigid := by
  have hspan : V(Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by fin_cases x <;> simp
  have hdef : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 3))).deficiency 2 = 0 :=
    Graph.isKDof_zero_of_parallel_pair (by decide) (x := 0) (y := 1) (e₁ := 0) (e₂ := 1)
      (by decide) (by simp) (by simp) (by decide) (by simp) (by simp)
  obtain ⟨F, normal, hF, hrank⟩ := theorem_55_6_multigraph_gen (K := ℝ) le_rfl _ hspan
  rw [hdef] at hrank
  exact (molecular_conjecture_multigraph le_rfl _ hspan).mpr
    ⟨F, normal, hF, (BodyHingeFramework.rankHypothesis_zero_iff F).mp hrank⟩

/-- The dependency's graph of a simple graph, `Graph.OfSimpleGraph H`, is simple: a link is an
adjacency of `H`, which is irreflexive, and its edge is the pair of its ends. -/
private theorem ofSimpleGraph_simple {V : Type*} (H : SimpleGraph V) :
    (Graph.OfSimpleGraph H).Simple where
  not_isLoopAt _ _ h := H.irrefl h.1
  eq_of_isLink _ _ _ _ he hf := he.2.symm.trans hf.2

/-- **The pencil realization theorem at the star `K₁,₃`**: `Molecular.pencil_realization_theorem`
at the star on four bodies centred at `0`, which is spanning. At a body of degree at most two the
pencil condition (the body's hinges pass through one point of its panel) is automatic, two
coplanar hinges always meeting (`exists_concurrency_point_of_extensorInPanel_pair`); the centre has
degree three, and `K₁,₃` is the least simple graph with such a body. The star is simple, so the
conditioned pair gives it a pencil realization at the deficiency rank whose adjacent bodies have
distinct points. -/
theorem pencil_realization_theorem_witness :
    HasDistinctPencilRealization ℝ 3 (Graph.OfSimpleGraph (SimpleGraph.starGraph (0 : Fin 4))) :=
  (pencil_realization_theorem _ (Graph.vertexSet_OfSimpleGraph _)).2.1 (ofSimpleGraph_simple _)

/-- **The pencil realization theorem's general form at a graph that is not spanning**:
`Molecular.pencilClaims_of_nonempty` at the star `K₁,₃` on four of five bodies (the star centred at
`0` on five bodies, the fifth deleted). The general form asks only for a body, and its rank target
counts the graph's own four bodies. As in `pencil_realization_theorem_witness`, the star gives a
pencil realization at the deficiency rank whose adjacent bodies have distinct points. -/
theorem pencilClaims_of_nonempty_witness :
    HasDistinctPencilRealization ℝ 3
      (Graph.OfSimpleGraph (SimpleGraph.starGraph (0 : Fin 5)) - {4}) :=
  have := ofSimpleGraph_simple (SimpleGraph.starGraph (0 : Fin 5))
  (pencilClaims_of_nonempty _ ⟨0, by simp⟩).2.1 inferInstance

/-- **The pencil realization theorem in every dimension, at the star `K₁,₃` in dimension four**:
`Graph.graded_pencil_claims` at `m = 2`, so in dimension `d = m + 2 = 4` (grade `3`,
coordinates in `ℝ⁵`), at the star on four bodies centred at `0`, which has a body. In dimension four
a body's hinges are planes of its panel, a hyperplane of projective 4-space, and the pencil
condition asks them to contain a common line; two planes of a projective 3-space always share a
line, so, as in `pencil_realization_theorem_witness`, the condition first binds at the centre, of
degree three. The star is simple, so the theorem's second conjunct gives it a pencil realization at
the deficiency rank whose normals at the two ends of each edge are linearly independent. -/
theorem graded_pencil_claims_witness :
    HasGradedDistinctPencilRealization ℝ 3 4
      (Graph.OfSimpleGraph (SimpleGraph.starGraph (0 : Fin 4))) :=
  (Graph.graded_pencil_claims (K := ℝ) (m := 2) (by norm_num) ⟨0, by simp⟩).2.1
    (ofSimpleGraph_simple _)

/-- The double edge has no pencil hub: each body has degree two. -/
private theorem banana_pair_not_pencilHub (v : Fin 2) :
    ¬ (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).PencilHub v := by
  rintro ⟨-, h3⟩
  have h0 : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).degree 0 = 2 := by
    rw [Graph.banana_degree_left (a := (0 : Fin 2)) (b := 1) (by decide),
      Set.ncard_pair (by decide)]
  have h1 : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).degree 1 = 2 := by
    rw [Graph.banana_degree_right (a := (0 : Fin 2)) (b := 1) (by decide),
      Set.ncard_pair (by decide)]
  obtain rfl | rfl : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  · omega
  · omega

/-- `K₂` is simple. -/
private theorem banana_single_simple : (Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))).Simple where
  not_isLoopAt e x h := by
    simp only [Graph.IsLoopAt, Graph.banana_isLink] at h
    rcases h with ⟨-, h⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  eq_of_isLink e f x y he hf := by
    simp only [Graph.banana_isLink, Set.mem_singleton_iff] at he hf
    rw [he.1, hf.1]

/-- `K₂` is nondegeneracy-feasible. -/
private theorem banana_single_pencilNondegFeasible :
    PencilNondegFeasible ℝ (Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))) := by
  have h2 : PencilNondegFeasible ℝ (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))) :=
    exists_isNondegPencilRealization_parallel_pair (x := 0) (y := 1) (e := 0) (f := 1)
      (by decide) (by decide) (by simp) (by simp) (by simp) (by simp)
  have hle : Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2)) ≤
      Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2)) := by
    simp
  exact h2.mono hle fun v _ hhub => absurd hhub (banana_pair_not_pencilHub v)

/-- **The generic conjunct of the pencil realization theorem in every dimension, at `K₂` in
dimension four**: `Graph.graded_pencil_claims` at `m = 2`, third conjunct, at the single
edge on two bodies, with its simplicity hypothesis and the two hub conditions discharged. -/
theorem graded_pencil_claims_generic_witness :
    HasGradedNondegPencilRealization ℝ 3 4 (Graph.banana (0 : Fin 2) 1 ({0} : Set (Fin 2))) :=
  ((Graph.graded_pencil_claims (K := ℝ) (m := 2) (by norm_num) ⟨0, by simp⟩).2.2
    banana_single_simple).1 banana_single_pencilNondegFeasible.hub_conditions

end

/-! ### Nondegenerate realizations and the good-ear arm of the generic conjunct, at `K_{2,3}`

The complete bipartite graph `K_{2,3}`, two bodies of degree three each linked to the three of
degree two, satisfies the two hub conditions, so by the characterization it has a nondegenerate
pencil realization (`pencilNondegFeasible_iff_witness`). It is also the instance here of an arm of
an induction, not of a main result's hypothesis. The generic conjunct of
`Graph.graded_pencil_claims` gives a simple graph with the two hub conditions a nondegenerate
realization at the deficiency rank; `K₂` above meets both hypotheses. Its induction
(`hasNondegLiftRank_of_simple`) has an arm at a good ear (`Graph.IsPencilGoodEar`), whose condition
comes from `holdsGenerally_earFree`, at a simple, nondegeneracy-feasible graph with a good ear.
`K_{2,3}` is simple (`ofSimpleGraph_simple`), and it has a good ear, at which the ear's condition
holds (`holdsGenerally_earFree_witness`). The section ends with the lemma that lifted pictures lose
nothing, at the same graph (`exists_liftedPicture_witness`). In this section `K₂₃` is local notation
for the graph `Graph.OfSimpleGraph (completeBipartiteGraph (Fin 2) (Fin 3))`. -/

section

open scoped Matrix
open Molecular

local notation "K₂₃" => Graph.OfSimpleGraph (completeBipartiteGraph (Fin 2) (Fin 3))

/-- In `K_{2,3}` the two bodies `Sum.inl i` have degree three and the three bodies `Sum.inr j` have
degree two. The graph is simple, so the degree of a body is its number of neighbours
(`Graph.degree_eq_ncard_adj`), the bodies of the other side. -/
private theorem k23_degree (v : Fin 2 ⊕ Fin 3) :
    (K₂₃).degree v = Sum.elim (fun _ => 3) (fun _ => 2) v := by
  have := ofSimpleGraph_simple (completeBipartiteGraph (Fin 2) (Fin 3))
  have hN : N(K₂₃, v) = {w | (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v w} := by
    ext w; simp [Graph.Neighbor, Graph.Adj]
  rw [Graph.degree_eq_ncard_adj, hN]
  rcases v with i | j
  · rw [show {w | _} = Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3) by ext (k | k) <;> simp,
      Set.ncard_range_of_injective Sum.inr_injective]
    simp
  · rw [show {w | _} = Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3) by ext (k | k) <;> simp,
      Set.ncard_range_of_injective Sum.inl_injective]
    simp

/-- **`K_{2,3}` satisfies the two hub conditions** (`Graph.PencilHubConditions`): its hubs are the
two bodies of degree three (`k23_degree`), which are not adjacent, so no hub has a neighbour that is
a hub, and no triangle contains two. -/
private theorem k23_pencilHubConditions : (K₂₃).PencilHubConditions := by
  have hnadj : ∀ v w, (K₂₃).PencilHub v → (K₂₃).PencilHub w → ¬ (K₂₃).Adj v w := by
    rintro (i | i) (j | j) ⟨-, hv⟩ ⟨-, hw⟩ ⟨e, he⟩ <;> simp [k23_degree] at hv hw he
  refine ⟨fun v hv => ?_, fun _ e₂ _ _ y z _ _ _ _ h₂ _ hy hz => hnadj y z hy hz ⟨e₂, h₂⟩⟩
  have hempty : {w | (K₂₃).PencilHub w ∧ (K₂₃).Adj v w} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun w hw => hnadj v w hv hw.1 hw.2
  simp [hempty]

/-- **The multigraphs with a nondegenerate pencil realization, at `K_{2,3}`**:
`Molecular.pencilNondegFeasible_iff` (`thm:pencil-nondegenerate-characterization`) over `ℝ` at the
complete bipartite graph `K_{2,3}`. It satisfies the two hub conditions
(`k23_pencilHubConditions`), so the theorem gives it a nondegenerate pencil realization: the points
at the two ends of an edge are different, the panels of the two bodies of degree three are
different, and the point of a body of degree two is not on a line with those two bodies' points. -/
theorem pencilNondegFeasible_iff_witness : PencilNondegFeasible ℝ (K₂₃) :=
  have := (ofSimpleGraph_simple (completeBipartiteGraph (Fin 2) (Fin 3))).toLoopless
  pencilNondegFeasible_iff.2 k23_pencilHubConditions

/-- **`K_{2,3}[Z]` has at most `i · j` edges**, with `i` and `j` the numbers of bodies of `Z` of
degree three and of degree two: each edge is a pair `s(Sum.inl i, Sum.inr j)` of a body of each
kind in `Z`. -/
private theorem k23_ncard_edgeSet_induce_le (Z : Set (Fin 2 ⊕ Fin 3)) :
    E((K₂₃).induce Z).ncard ≤ (Sum.inl ⁻¹' Z).ncard * (Sum.inr ⁻¹' Z).ncard := by
  rw [← Set.ncard_prod]
  refine (Set.ncard_le_ncard (t := (fun p : Fin 2 × Fin 3 => s(Sum.inl p.1, Sum.inr p.2)) ''
    ((Sum.inl ⁻¹' Z) ×ˢ (Sum.inr ⁻¹' Z))) ?_ (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))
  intro e he
  obtain ⟨x, y, ⟨hxy, rfl⟩, hx, hy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  rcases x with i | i <;> rcases y with j | j <;> simp at hxy
  · exact ⟨(i, j), ⟨hx, hy⟩, rfl⟩
  · exact ⟨(j, i), ⟨hy, hx⟩, Sym2.eq_swap⟩

/-- **No nonempty set of bodies of `K_{2,3}` has a negative singleton value**: `s(Z) ≥ 0`, where
at `D = bodyBarDim 2 = 3` the value of the singleton partition of `K_{2,3}[Z]` is
`s(Z) = 3(|Z| - 1) - 2c`, with `c` its number of crossing edges. If `Z` has `i ≤ 2` bodies of degree
three and `j ≤ 3` of degree two, then `c ≤ i · j` (`k23_ncard_edgeSet_induce_le`), and
`3(i + j - 1) - 2ij ≥ 0` whenever `i + j ≥ 1`, case by case. -/
private theorem k23_partitionDef_nonneg :
    ∀ Z ⊆ V(K₂₃), Z.Nonempty → 0 ≤ ((K₂₃).induce Z).partitionDef 2 id := by
  rintro Z - hne
  have hc : (((K₂₃).induce Z).crossingEdges id).ncard ≤ E((K₂₃).induce Z).ncard :=
    Set.ncard_le_ncard (fun e he => he.1) (Set.toFinite _)
  have hE := k23_ncard_edgeSet_induce_le Z
  have hZ := Set.ncard_eq_ncard_preimage_inl_add_ncard_preimage_inr Z
  have hpos := (Set.ncard_pos (Set.toFinite Z)).mpr hne
  have hi : (Sum.inl ⁻¹' Z).ncard ≤ 2 := by simpa using Set.ncard_le_card (Sum.inl ⁻¹' Z)
  have hj : (Sum.inr ⁻¹' Z).ncard ≤ 3 := by simpa using Set.ncard_le_card (Sum.inr ⁻¹' Z)
  simp only [Graph.partitionDef, Graph.numParts, Graph.bodyBarDim_two, Set.image_id,
    Graph.vertexSet_induce]
  generalize (Sum.inl ⁻¹' Z).ncard = i at *
  generalize (Sum.inr ⁻¹' Z).ncard = j at *
  interval_cases i <;> interval_cases j <;> omega

/-- **The singleton value of all of `K_{2,3}` is zero**: `s(V) = 3 · (5 - 1) - 2 · 6 = 0`, as each
of its six edges, the pairs `s(Sum.inl i, Sum.inr j)`, crosses the singleton partition. -/
private theorem k23_partitionDef_id : (K₂₃).partitionDef 2 id = 0 := by
  have hE : (K₂₃).crossingEdges id =
      Set.range (fun p : Fin 2 × Fin 3 => s(Sum.inl p.1, Sum.inr p.2)) := by
    ext e
    constructor
    · rintro ⟨-, x, y, ⟨hxy, rfl⟩, -⟩
      rcases x with i | i <;> rcases y with j | j <;> simp at hxy
      · exact ⟨(i, j), rfl⟩
      · exact ⟨(j, i), Sym2.eq_swap⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨⟨_, _, by simp, rfl⟩, _, _, ⟨by simp, rfl⟩, by simp⟩
  have hinj : Function.Injective (fun p : Fin 2 × Fin 3 => s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  simp only [Graph.partitionDef, Graph.numParts, Graph.bodyBarDim_two, Set.image_id, hE,
    Set.ncard_range_of_injective hinj, Graph.vertexSet_OfSimpleGraph, Set.ncard_univ]
  norm_num

/-- **`K_{2,3}` has planar deficiency zero**: `def₂(K_{2,3}) = 0`. No singleton value is negative
(`k23_partitionDef_nonneg`), so the singleton partition has the largest value
(`lem:deficiency-singleton-bound`, `Graph.partitionDef_le_partitionDef_id`), which is zero
(`k23_partitionDef_id`). -/
private theorem k23_deficiency_two : (K₂₃).deficiency 2 = 0 := by
  refine le_antisymm (ciSup_le fun f => ?_) ?_
  · rw [← k23_partitionDef_id]
    exact Graph.partitionDef_le_partitionDef_id k23_partitionDef_nonneg f
  · exact Graph.deficiency_nonneg _ 2 ⟨Sum.inl 0, by simp⟩

/-- **`K_{2,3}` satisfies the standing hypotheses** (`Graph.SimpleConnectedTwoLeDegree`,
`def:pencil-induction-graphs`): it is simple, connected as a `0`-dof-graph with a body
(`Graph.connected_of_isKDof_zero`), and each body has degree three or two (`k23_degree`). -/
private theorem k23_simpleConnectedTwoLeDegree : (K₂₃).SimpleConnectedTwoLeDegree where
  simple := ofSimpleGraph_simple _
  connected := Graph.connected_of_isKDof_zero (n := 2) (by decide) k23_deficiency_two
    ⟨Sum.inl 0, by simp⟩
  two_le_degree v _ := by rw [k23_degree]; rcases v with i | j <;> simp

/-- **No two bodies of degree two of `K_{2,3}` are adjacent**: they are the three bodies
`Sum.inr j` (`k23_degree`), all on one side. -/
private theorem k23_not_adj_of_degree_two {x₁ x₂ : Fin 2 ⊕ Fin 3} (h₁ : (K₂₃).degree x₁ = 2)
    (h₂ : (K₂₃).degree x₂ = 2) : ¬ (K₂₃).Adj x₁ x₂ := by
  rw [k23_degree] at h₁ h₂
  rcases x₁ with i | i <;> rcases x₂ with j | j <;> simp at h₁ h₂
  rintro ⟨e, he, -⟩
  simp at he

/-- **`K_{2,3}` has a good ear** (`Graph.IsPencilGoodEar`, by
`Graph.SimpleConnectedTwoLeDegree.exists_goodEar_or_pendantTriangle`,
`lem:pencil-triangle-or-degree-two`): it satisfies the standing hypotheses
(`k23_simpleConnectedTwoLeDegree`), it is two-edge-connected as a `0`-dof-graph
(`Graph.twoEdgeConnected_of_isKDof_zero`), it has five bodies, it satisfies the two hub conditions
(`k23_pencilHubConditions`), and its own body set is planar-rigid (`k23_deficiency_two`). The other
outcome, a pendant triangle, asks two adjacent bodies of degree two, which `K_{2,3}` lacks
(`k23_not_adj_of_degree_two`). -/
private theorem k23_exists_goodEar : ∃ W₀ x a b, (K₂₃).IsPencilGoodEar W₀ x a b := by
  rcases k23_simpleConnectedTwoLeDegree.exists_goodEar_or_pendantTriangle
    (Graph.twoEdgeConnected_of_isKDof_zero (n := 2) (by decide) k23_deficiency_two) (by simp)
    k23_pencilHubConditions
    ⟨_, subset_rfl, by simp, by rw [Graph.induce_vertexSet]; exact k23_deficiency_two⟩ with
    ⟨x₁, x₂, c, h₁, h₂, h₁₂, -⟩ | h
  · exact absurd h₁₂ (k23_not_adj_of_degree_two h₁ h₂)
  · exact h

/-- **The good-ear arm of the generic conjunct, at `K_{2,3}`**: `holdsGenerally_earFree`
(`lem:pencil-rest-lifts-trivial`) over `ℝ` at the complete bipartite graph `K_{2,3}`, with every
hypothesis discharged. `K_{2,3}` is simple (`ofSimpleGraph_simple`) and nondegeneracy-feasible
(`pencilNondegFeasible_iff_witness`). It has a good ear `W₀`, `x`, `a`, `b`
(`Graph.IsPencilGoodEar`), as it satisfies the standing hypotheses, has planar deficiency zero and
has no two adjacent bodies of degree two; and feasibility gives selectors of its closed
hub-neighbourhoods and closed neighbourhoods (`exists_steer_selectors`). At those selectors the
ear's condition `EarLiftCondition` holds at `x`, `a`, `b`. This is an instance of an arm of the
generic conjunct's induction (`hasNondegLiftRank_of_simple`), not of a main result's hypothesis. -/
theorem holdsGenerally_earFree_witness : ∃ W₀ x a b, (K₂₃).IsPencilGoodEar W₀ x a b ∧
    ∃ hubSel nbrSel : (Fin 2 ⊕ Fin 3) → Fin 3 → Option (Fin 2 ⊕ Fin 3),
      EarLiftCondition (K := ℝ) (K₂₃) hubSel nbrSel x a b := by
  obtain ⟨W₀, x, a, b, hW⟩ := k23_exists_goodEar
  obtain ⟨hubSel, nbrSel, hH, hN⟩ :=
    exists_steer_selectors (K := ℝ) pencilNondegFeasible_iff_witness
  exact ⟨W₀, x, a, b, hW, hubSel, nbrSel,
    (holdsGenerally_earFree (ofSimpleGraph_simple _) pencilNondegFeasible_iff_witness hW hH hN).2⟩

/-- **Distinct points and distinct panels at the deficiency rank, at `K_{2,3}`**:
`exists_hasPencilPanelRealization_distinct` (`thm:pencil-distinct-points-panels`) over `ℝ` at the
complete bipartite graph `K_{2,3}`, with every hypothesis discharged. `K_{2,3}` is simple
(`ofSimpleGraph_simple`), its hubs have at most two neighbours that are hubs
(`k23_pencilHubConditions`), and it is bipartite, so it has no triangle. Its deficiency is zero, as
its planar deficiency is (`k23_deficiency_two`), so the rank is `6 · (5 - 1) = 24`. Its five bodies
form a planar-rigid set. -/
theorem exists_hasPencilPanelRealization_distinct_witness :
    ∃ (F : BodyHingeFramework ℝ 2 (Fin 2 ⊕ Fin 3) _) (normal point : Fin 2 ⊕ Fin 3 → Fin 4 → ℝ),
      HasPencilPanelRealization (K₂₃) F normal point ∧
      (∀ e u v, (K₂₃).IsLink e u v → LinearIndependent ℝ ![point u, point v] ∧
        LinearIndependent ℝ ![normal u, normal v]) ∧
      Module.finrank ℝ (Submodule.span ℝ F.rigidityRows) = 24 := by
  obtain ⟨F, normal, point, hF, hdist, hrank⟩ := exists_hasPencilPanelRealization_distinct
    (K := ℝ) (ofSimpleGraph_simple _) ⟨Sum.inl 0, by simp⟩
    k23_pencilHubConditions.1 (by
      rintro (i | i) (j | j) (l | l) ⟨_, h₁, -⟩ ⟨_, h₂, -⟩ ⟨_, h₃, -⟩ <;> simp at h₁ h₂ h₃)
  refine ⟨F, normal, point, hF, hdist, ?_⟩
  have h3 : (K₂₃).deficiency 3 = 0 :=
    le_antisymm (k23_deficiency_two ▸ (k23_simpleConnectedTwoLeDegree.connected
      ).deficiency_three_le_deficiency_two) (Graph.deficiency_nonneg _ _ ⟨Sum.inl 0, by simp⟩)
  have hV : V(K₂₃).ncard = 5 := by simp [Set.ncard_univ]
  rw [h3, hV] at hrank
  norm_num [screwDim, Nat.choose] at hrank
  exact_mod_cast hrank

/-- **Lifted pictures lose nothing, at `K_{2,3}`**:
`HasPencilPanelRealization.exists_liftedPicture` (`lem:pencil-lifted-lose-nothing`) over `ℝ` at the
complete bipartite graph `K_{2,3}`, with every hypothesis discharged. `K_{2,3}` satisfies the
standing hypotheses (`k23_simpleConnectedTwoLeDegree`), so it has an admissible picture
(`Graph.exists_isAdmissiblePicture`), whose flat configuration is a pencil realization
(`Graph.IsAdmissiblePicture.hasPencilPanelRealization_pencilConfigFramework`). Its points are
independent at adjacent bodies (`linearIndependent_pencilConfigPoint_pair`), and three of them are
independent in every closed neighbourhood
(`linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint`): these two
hypotheses of the lemma hold at the pencil realization of every configuration over an admissible
picture. Like `holdsGenerally_earFree_witness`, this is an instance of a lemma, not of a main
result's hypothesis. -/
theorem exists_liftedPicture_witness :
    ∃ (F : BodyHingeFramework ℝ 2 (Fin 2 ⊕ Fin 3) _) (normal point : Fin 2 ⊕ Fin 3 → Fin 4 → ℝ)
      (ends : _ → (Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 3)),
      HasPencilPanelRealization (K₂₃) F normal point ∧
      ∃ (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (c : Fin 2 ⊕ Fin 3 → ℝ)
        (q : (Fin 2 ⊕ Fin 3) × Fin 2 → ℝ) (z : Fin 2 ⊕ Fin 3 → ℝ),
        (K₂₃).IsAdmissiblePicture q ∧ z ∈ (K₂₃).liftingSpace q ∧
        (∀ v ∈ V(K₂₃), c v ≠ 0 ∧ g (point v) = c v • pencilConfigPoint q z v) ∧
        Module.finrank ℝ (Submodule.span ℝ F.rigidityRows)
          = Module.finrank ℝ
            (Submodule.span ℝ (pencilConfigFramework (K₂₃) ends q z).rigidityRows) := by
  obtain ⟨q₀, hq₀⟩ := (K₂₃).exists_isAdmissiblePicture (K := ℝ)
    k23_simpleConnectedTwoLeDegree.simple.toLoopless
    k23_simpleConnectedTwoLeDegree.three_le_ncard_closedNbhd
  have hends := Graph.recordsLinks_endsOf (K₂₃)
  choose! sel hsel using hq₀.2
  have hreal := hq₀.hasPencilPanelRealization_pencilConfigFramework hends
    (zero_mem ((K₂₃).liftingSpace q₀)) hsel
  exact ⟨_, _, _, _, hreal, hreal.exists_liftedPicture
    (fun e u v he => linearIndependent_pencilConfigPoint_pair 0 (hq₀.1 e u v he))
    (fun v hv => ⟨sel v, (hsel v hv).1,
      linearIndependent_pencilConfigPoint_of_linearIndependent_pencilPicturePoint 0 (hsel v hv).2⟩)
    hends⟩

end

/-! ### The rows on bodies and hinges by velocities, at the triangle

Three bodies, each two of them joined by a hinge, have deficiency zero in the plane and in 3-space
(`top_fin_three_shadowGraph_isKDof_zero`). So the frameworks that the theorems give are rigid. -/

open SpaceForms in
/-- **The molecular theorem by velocities, at the triangle in the plane**:
`SpaceForms.exists_hasPanels_finrank_bodyMotions_eq` at `K₃` and `d = 2`. Three bodies in the plane,
each two of them joined at a point, have a rigid framework in which the two hinges of each body lie
on a line. -/
theorem exists_hasPanels_finrank_bodyMotions_eq_witness :
    ∃ ℓ : Sym2 (Fin 3) → AffineSubspace ℝ (Fin 2 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlat 2 (ℓ e)) ∧
        HasPanels (⊤ : SimpleGraph (Fin 3)).shadowGraph ℓ ∧
          BodyRigid (⊤ : SimpleGraph (Fin 3)).shadowGraph ℓ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_hasPanels_finrank_bodyMotions_eq ℝ (d := 2) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨ℓ, h1, h2, (bodyRigid_iff_finrank_le _ ℓ).2 (by omega)⟩

open SpaceForms in
/-- **The pencil theorem by velocities, at the triangle in space**:
`SpaceForms.exists_hasPencils_finrank_bodyMotions_eq` at `K₃` and `d = 3`. Three bodies in space,
each two of them joined by a hinge, have a rigid framework in which the two hinges of each body are
lines of one plane through one point. -/
theorem exists_hasPencils_finrank_bodyMotions_eq_witness :
    ∃ ℓ : Sym2 (Fin 3) → AffineSubspace ℝ (Fin 3 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlat 2 (ℓ e)) ∧
        HasPencils (⊤ : SimpleGraph (Fin 3)).shadowGraph ℓ ∧
          BodyRigid (⊤ : SimpleGraph (Fin 3)).shadowGraph ℓ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_hasPencils_finrank_bodyMotions_eq ℝ (d := 3) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨ℓ, h1, h2, (bodyRigid_iff_finrank_le _ ℓ).2 (by omega)⟩

open SpaceForms in
/-- **The molecular theorem on the sphere, at the triangle**:
`SpaceForms.exists_hasPanels_unitSphere` at `K₃` and `d = 2`. The framework is rigid. -/
theorem exists_hasPanels_unitSphere_witness :
    ∃ H : Sym2 (Fin 3) → Submodule ℝ (Fin 3 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlatIn (unitSphere 2) 2 (H e)) ∧
        HasPanelsIn (unitSphere 2) (⊤ : SimpleGraph (Fin 3)).shadowGraph H ∧
          BodyRigidIn 1 (unitSphere 2) (⊤ : SimpleGraph (Fin 3)).shadowGraph H := by
  obtain ⟨H, h1, h2, h3⟩ := exists_hasPanels_unitSphere (d := 2) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  have h := isSpaceForm_unitSphere 2
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨H, h1, h2, (bodyRigidIn_iff_finrank_le h.transpose_eq h.isUnit h.span_eq_top _ H).2
    (by omega)⟩

open SpaceForms in
/-- **The pencil theorem on the sphere, at the triangle**:
`SpaceForms.exists_hasPencils_unitSphere` at `K₃` and `d = 3`. The framework is rigid. -/
theorem exists_hasPencils_unitSphere_witness :
    ∃ H : Sym2 (Fin 3) → Submodule ℝ (Fin 4 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlatIn (unitSphere 3) 2 (H e)) ∧
        HasPencilsIn (unitSphere 3) (⊤ : SimpleGraph (Fin 3)).shadowGraph H ∧
          BodyRigidIn 1 (unitSphere 3) (⊤ : SimpleGraph (Fin 3)).shadowGraph H := by
  obtain ⟨H, h1, h2, h3⟩ := exists_hasPencils_unitSphere (d := 3) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  have h := isSpaceForm_unitSphere 3
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨H, h1, h2, (bodyRigidIn_iff_finrank_le h.transpose_eq h.isUnit h.span_eq_top _ H).2
    (by omega)⟩

open SpaceForms in
/-- **The molecular theorem in the hyperbolic plane, at the triangle**:
`SpaceForms.exists_hasPanels_hyperboloid` at `K₃` and `d = 2`. The framework is rigid. -/
theorem exists_hasPanels_hyperboloid_witness :
    ∃ H : Sym2 (Fin 3) → Submodule ℝ (Fin 3 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlatIn (hyperboloid 2) 2 (H e)) ∧
        HasPanelsIn (hyperboloid 2) (⊤ : SimpleGraph (Fin 3)).shadowGraph H ∧
          BodyRigidIn (lorentz 2) (hyperboloid 2) (⊤ : SimpleGraph (Fin 3)).shadowGraph H := by
  obtain ⟨H, h1, h2, h3⟩ := exists_hasPanels_hyperboloid (d := 2) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  have h := isSpaceForm_hyperboloid 2
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨H, h1, h2, (bodyRigidIn_iff_finrank_le h.transpose_eq h.isUnit h.span_eq_top _ H).2
    (by omega)⟩

open SpaceForms in
/-- **The pencil theorem in hyperbolic space, at the triangle**:
`SpaceForms.exists_hasPencils_hyperboloid` at `K₃` and `d = 3`. The framework is rigid. -/
theorem exists_hasPencils_hyperboloid_witness :
    ∃ H : Sym2 (Fin 3) → Submodule ℝ (Fin 4 → ℝ),
      (∀ e ∈ E((⊤ : SimpleGraph (Fin 3)).shadowGraph), IsFlatIn (hyperboloid 3) 2 (H e)) ∧
        HasPencilsIn (hyperboloid 3) (⊤ : SimpleGraph (Fin 3)).shadowGraph H ∧
          BodyRigidIn (lorentz 3) (hyperboloid 3) (⊤ : SimpleGraph (Fin 3)).shadowGraph H := by
  obtain ⟨H, h1, h2, h3⟩ := exists_hasPencils_hyperboloid (d := 3) le_rfl
    (shadowGraph_vertexSet (⊤ : SimpleGraph (Fin 3)))
  have h := isSpaceForm_hyperboloid 3
  rw [(top_fin_three_shadowGraph_isKDof_zero (by decide)).deficiency_eq] at h3
  exact ⟨H, h1, h2, (bodyRigidIn_iff_finrank_le h.transpose_eq h.isUnit h.span_eq_top _ H).2
    (by omega)⟩

/-! ### The molecule and Jacobs rows, in 3-space -/

/-- **Jackson and Jordán's molecule rank formula (Katoh and Tanigawa's Corollary 5.7) at the
triangle**: `SimpleGraph.molecule_rank_formula` at `K₃`, the least simple graph of minimum degree
two, its hypothesis met with equality. `K₃` is its own square, and its multigraph `K̃₃` is a
triangle, which is `0`-dof, so the formula gives `r(K₃²) = 3 · 3 - 6 - 0 = 3`: the triangle is
generically rigid in 3-space. -/
theorem molecule_rank_formula_witness :
    (⊤ : SimpleGraph (Fin 3)).square.genericRank 3 = 3 := by
  have h := molecule_rank_formula (⊤ : SimpleGraph (Fin 3)) fun v ↦ by simp
  rw [(top_fin_three_shadowGraph_isKDof_zero (n := 3) (by decide)).deficiency_eq, Nat.card_fin] at h
  omega

/-- The square of the path on three vertices satisfies the three-dimensional Laman condition: a
set of at least three of its vertices is all three, and spans at most `3 = 3 · 3 - 6` edges. -/
private theorem pathGraph_three_square_isLaman3 : (pathGraph 3).square.IsLaman3 := by
  classical
  intro s hs
  have h1 : s.card ≤ 3 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin 3)
  have h2 : ((pathGraph 3).square.edgesIn ↑s).ncard ≤ 3 := by
    refine (Set.ncard_le_ncard (edgesIn_subset_edgeSet _) (Set.toFinite _)).trans ?_
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact (card_edgeFinset_le_card_choose_two).trans_eq (by simp)
  omega

/-- **Jacobs' conjecture (Jackson and Jordán's Theorem 5.4) at the path on three vertices**:
`SimpleGraph.jacobs` at `P₃`, the least graph whose square has an edge it lacks. Its square, the
triangle, meets the three-dimensional Laman count `|E(X)| + 6 ≤ 3|X|` (with equality at its three
vertices), so by the theorem's converse direction the square's edges are independent in the
3-dimensional generic rigidity matroid. -/
theorem jacobs_witness :
    (genericRigidityMatroid (Fin 3) 3).Indep (pathGraph 3).square.edgeSet :=
  (jacobs _).mpr pathGraph_three_square_isLaman3

/-- **Jackson and Jordán's degree-one rank formula (their Lemma 4.2) at the paw**:
`SimpleGraph.degree_one_rank` at the triangle `0 1 2` with the pendant edge `0 3`, the least
connected graph that is not a tree and whose core is not the whole graph (on three vertices the one
connected non-tree is `K₃`, its own core). Its core is the triangle (`notMem_support_twoCore` at
the pendant vertex `3`, `le_twoCore` for the triangle), whose support misses only `3`, the one
vertex of degree one. So the formula gives `r(G²) = r(K₃²) + 2 · 1 + 1`: the pendant vertex adds
three to the rank of the square. -/
theorem degree_one_rank_witness :
    (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} : SimpleGraph (Fin 4)).square.genericRank 3 =
      (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2)} : SimpleGraph (Fin 4)).square.genericRank 3 + 3 := by
  have hconn : (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
      SimpleGraph (Fin 4)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · rfl
    all_goals exact Adj.reachable (by decide)
  -- Not a tree: its degrees sum to `8`, so it has four edges on four vertices.
  have hnt : ¬ (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
      SimpleGraph (Fin 4)).IsTree := by
    intro h
    have h1 := h.card_edgeFinset
    have h2 := (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
      SimpleGraph (Fin 4)).sum_degrees_eq_twice_card_edges
    have h3 : ∑ v, (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
        SimpleGraph (Fin 4)).degree v = 8 := by
      decide
    simp only [Fintype.card_fin, ← Set.ncard_coe_finset, coe_edgeFinset] at h1 h2
    omega
  have hcore : (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} : SimpleGraph (Fin 4)).twoCore =
      fromEdgeSet {s(0, 1), s(0, 2), s(1, 2)} := by
    have h3 : (3 : Fin 4) ∉ (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
        SimpleGraph (Fin 4)).twoCore.support :=
      notMem_support_twoCore (by rw [Set.ncard_eq_toFinset_card']; decide)
    refine le_antisymm (fun a b hab ↦ ?_) (le_twoCore (fun a b ↦ ?_) fun v _ ↦ ?_)
    · have ha : a ≠ 3 := by rintro rfl; exact h3 ⟨b, hab⟩
      have hb : b ≠ 3 := by rintro rfl; exact h3 ⟨a, hab.symm⟩
      have key : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 →
          (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} : SimpleGraph (Fin 4)).Adj a b →
            (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2)} : SimpleGraph (Fin 4)).Adj a b := by
        decide
      exact key a b ha hb (twoCore_le _ hab)
    · revert a b
      decide
    · rw [Set.ncard_eq_toFinset_card']
      revert v
      decide
  have hsupp :
      (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2)} : SimpleGraph (Fin 4)).supportᶜ.ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  have hdeg : {w | (fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} :
      SimpleGraph (Fin 4)).degree w = 1}.ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  have h := degree_one_rank hconn hnt
  rw [hcore, hsupp, hdeg] at h
  omega

/-- The path `a - m - b` in `K₃.shadowGraph.mulTilde 3`, the multiplied graph `5·K₃`: the `c`-th
copy of the edge `s(a, m)`, then the `d`-th copy of `s(m, b)`. -/
private def path3 (a m b : Fin 3) (c d : Fin (Graph.bodyHingeMult 3)) :
    WList (Fin 3)
      (Sym2 (Fin 3) × Fin (Graph.bodyHingeMult 3)) :=
  .cons a (s(a, m), c) (.cons m (s(m, b), d) (.nil b))

/-- Six edge-disjoint spanning trees of `5·K₃`, two paths through each vertex `m`: the `k`-th
(`k = 0, 1`) takes, on its edge from `m` to `o`, copy `k` when `m < o` and copy `2 + k` when
`o < m`. So the four paths through an edge take its copies `0` to `3`. -/
private def treeWalk : Fin 6 → WList (Fin 3)
    (Sym2 (Fin 3) × Fin (Graph.bodyHingeMult 3)) :=
  ![path3 1 0 2 ⟨0, by decide⟩ ⟨0, by decide⟩, path3 1 0 2 ⟨1, by decide⟩ ⟨1, by decide⟩,
    path3 0 1 2 ⟨2, by decide⟩ ⟨0, by decide⟩, path3 0 1 2 ⟨3, by decide⟩ ⟨1, by decide⟩,
    path3 0 2 1 ⟨2, by decide⟩ ⟨2, by decide⟩, path3 0 2 1 ⟨3, by decide⟩ ⟨3, by decide⟩]

/-- **Jackson and Jordán's generic rigidity of squares from six spanning trees, at the
triangle**: `SimpleGraph.molecule_generic_square_packing` at `K₃`, with its six trees and a generic
placement exhibited. On one vertex the conclusion holds without the trees, and on two no simple
graph has six edge-disjoint spanning trees in `5·G` (it has at most five edges), so `K₃` is the
least input where the hypothesis bites. `5·K₃` has fifteen edges, five copies of each edge of the
triangle, and the six paths of length two of `treeWalk` use twelve of them; a placement generic for
row independence exists (`exists_isGenericPlacement`). So at that placement the triangle, its own
square, is infinitesimally rigid in 3-space. -/
theorem molecule_generic_square_packing_witness :
    ∃ p : Framework (Fin 3) 3, IsGenericPlacement p ∧
      (⊤ : SimpleGraph (Fin 3)).square.IsInfinitesimallyRigid p := by
  have hV : V((⊤ : SimpleGraph (Fin 3)).shadowGraph.mulTilde 3) = Set.univ := rfl
  have hP : ∀ i, ((⊤ : SimpleGraph (Fin 3)).shadowGraph.mulTilde 3).IsPath (treeWalk i) := by
    intro i
    fin_cases i <;> simp [treeWalk, path3, Graph.cons_isPath_iff]
  have hspan : ∀ i, (treeWalk i).toGraph ≤s (⊤ : SimpleGraph (Fin 3)).shadowGraph.mulTilde 3 := by
    refine fun i ↦ ⟨(hP i).isWalk.toGraph_le, ?_⟩
    rw [WList.toGraph_vertexSet, hV]
    fin_cases i <;> (ext x; fin_cases x <;> simp [treeWalk, path3])
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ E((treeWalk i).toGraph)) := by
    intro i j hij
    simp only [Function.onFun, WList.toGraph_edgeSet]
    fin_cases i <;> fin_cases j <;> simp_all [treeWalk, path3]
  obtain ⟨p, hp⟩ := exists_isGenericPlacement (V := Fin 3) 3
  exact ⟨p, hp, molecule_generic_square_packing _ hspan
    (fun i ↦ ⟨(hP i).toGraph_isForest, (hP i).isWalk.toGraph_connected⟩) hdisj hp⟩

end CombinatorialRigidity
