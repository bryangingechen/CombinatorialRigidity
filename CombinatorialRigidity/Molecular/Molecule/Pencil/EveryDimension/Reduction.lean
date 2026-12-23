/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.ReductionCases
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.LiftedRank

/-!
# The reduction over loopless multigraphs, in every dimension

The induction over loopless multigraphs (`Graph.pencil_reduction`, `thm:pencil-reduction`), on the
number of bodies, with two base cases and two steps: at most two vertices; simple and
two-edge-connected; not two-edge-connected; two-edge-connected and not simple. Then the theorem
that assembles it in every dimension (`sec:pencil-reduction`,
`blueprint/src/chapter/pencil-reduction.tex`): over an infinite field and in every dimension
`d = m + 2 ≥ 2`, every multigraph with a body has a pencil realization at the deficiency rank
(`HasGradedPencilRealization`), and an adjacent-distinct one (`HasGradedDistinctPencilRealization`)
when it is simple. The reduction realizes the loopless multigraph `G ＼ L`, for `L` the set of loops
of `G`, and the loops get their hinges once, at the end. The lemma on loops and the cases on at
most two bodies, at a cut edge and at parallel edges are from `EveryDimension/ReductionCases.lean`;
the case of a simple two-edge-connected multigraph is an adjacent-distinct realization of the whole
multigraph (`Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected`,
`EveryDimension/LiftedRank.lean`), which takes no induction hypothesis. At `d = 3` the theorem gives
the first two conjuncts of the conditioned pair, through `Graph.graded_pencil_claims`
(`pencilClaims_of_nonempty`, `Lifted/RealizationTheorem.lean`).

## Main results

* `Graph.pencil_reduction`: `thm:pencil-reduction`.
* `Graph.graded_pencil_realization_theorem`: `thm:pencil-d-realization-theorem`.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## The reduction over loopless multigraphs (`thm:pencil-reduction`) -/

/-- **Reduction over loopless multigraphs** (`thm:pencil-reduction`): let a property `P` of
multigraphs hold of a loopless multigraph `G` with a body in each of four cases:

* `hbase`: `G` has at most two vertices;
* `hcut`: `G` has at least three vertices and is not `2`-edge-connected, and `P` holds of every
  loopless multigraph with a body and fewer vertices than `G`;
* `hparallel`: `G` is `2`-edge-connected and not simple, with at least three vertices, and `P`
  holds of every loopless multigraph with a body and fewer vertices than `G`;
* `hsimple`: `G` is simple and `2`-edge-connected, with at least three vertices, and nothing is
  assumed of smaller multigraphs.

Then `P` holds of every loopless multigraph with a body. The proof is a strong induction on
`|V(G)|`. The cases are structural: none asks for a proper rigid subgraph or a vertex of degree
two. A multigraph with loops is reduced to its loopless part afterwards, once
(`Graph.graded_pencil_realization_theorem`). In the pencil realization theorem this induction plays
only the role of the outer cases of Katoh and Tanigawa's proof of their Theorem 5.5, an induction on
the number of vertices (2011, p. 671). The two operations of their combinatorial induction, the
contraction of a proper rigid subgraph and the splitting off at a vertex of degree two (their
Theorem 4.9, pp. 666–667), have their counterparts in the induction on lifted pictures
(`sec:pencil-cases`), which takes a simple two-edge-connected multigraph whole. -/
theorem _root_.Graph.pencil_reduction {P : Graph α β → Prop}
    (hbase : ∀ G : Graph α β, G.Loopless → V(G).Nonempty → V(G).ncard ≤ 2 → P G)
    (hcut : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard → ¬ G.TwoEdgeConnected →
      (∀ G' : Graph α β, G'.Loopless → V(G').Nonempty → V(G').ncard < V(G).ncard → P G') → P G)
    (hparallel : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard → G.TwoEdgeConnected →
      ¬ G.Simple →
      (∀ G' : Graph α β, G'.Loopless → V(G').Nonempty → V(G').ncard < V(G).ncard → P G') → P G)
    (hsimple : ∀ G : Graph α β, G.Simple → 3 ≤ V(G).ncard → G.TwoEdgeConnected → P G) :
    ∀ G : Graph α β, G.Loopless → V(G).Nonempty → P G := by
  classical
  suffices key : ∀ N : ℕ, ∀ G : Graph α β, V(G).ncard = N → G.Loopless → V(G).Nonempty → P G by
    intro G hlp hne
    exact key _ G rfl hlp hne
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro G hVG hlp hne
  have IH' : ∀ G' : Graph α β, G'.Loopless → V(G').Nonempty → V(G').ncard < V(G).ncard → P G' :=
    fun G' hlp' hne' hlt => IH _ (hVG ▸ hlt) G' rfl hlp' hne'
  by_cases hV2 : V(G).ncard ≤ 2
  · exact hbase G hlp hne hV2
  · have hV3 : 3 ≤ V(G).ncard := by omega
    by_cases htec : G.TwoEdgeConnected
    · by_cases hS : G.Simple
      · exact hsimple G hS hV3 htec
      · exact hparallel G hlp hV3 htec hS IH'
    · exact hcut G hlp hV3 htec IH'

/-! ## The theorem -/

/-- **Pencil realizations at the deficiency rank, in every dimension**
(`thm:pencil-d-realization-theorem`): over an infinite field and in dimension `d = m + 2 ≥ 2`,
every multigraph with at least one body has a pencil realization at the deficiency rank
(`HasGradedPencilRealization`), and an adjacent-distinct one
(`HasGradedDistinctPencilRealization`) when it is simple. `Graph.pencil_reduction` applies to the
conjunction over loopless multigraphs: on at most two bodies by
`hasGradedPencilRealization_of_ncard_le_two` and its distinct form; at a cut by
`hasGradedPencilRealization_of_cutEdges` and its distinct form, at the cut that
`¬ TwoEdgeConnected` gives, whose sides are loopless, and simple when `G` is; at parallel edges by
`hasGradedPencilRealization_of_parallel`, at two of them, which a loopless `G` that is not simple
has, and at the contraction of their two ends, which is loopless
(`Graph.Loopless.rigidContract_induce`); and at a simple two-edge-connected `G` by the distinct
statement (`Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected`), with no induction
hypothesis. For the set `L` of loops of `G`, `G ＼ L` is loopless with the bodies of `G`, and
`hasGradedPencilRealization_of_forall_isLoopAt` gives `G` the realization of `G ＼ L` with its
loops' hinges added. A simple `G` is loopless, so the reduction applies to `G` itself for the
adjacent-distinct conjunct. At `m = 0` a pencil realization is a hinge-coplanar panel realization in
the plane (`exists_hasPencilPlaneRealization_one_iff`), and the statement is Katoh and Tanigawa's
Theorem 5.6 there. -/
theorem _root_.Graph.graded_pencil_realization_theorem [Infinite K] [Finite α] [Finite β]
    {m : ℕ} {G : Graph α β} (hne : V(G).Nonempty) :
    HasGradedPencilRealization K (m + 1) (m + 2) G ∧
      (G.Simple → HasGradedDistinctPencilRealization K (m + 1) (m + 2) G) := by
  classical
  have hP := Graph.pencil_reduction (P := fun G : Graph α β =>
      HasGradedPencilRealization K (m + 1) (m + 2) G ∧
        (G.Simple → HasGradedDistinctPencilRealization K (m + 1) (m + 2) G)) ?_ ?_ ?_ ?_
  · -- the loops of `G`, given their hinges at the end
    set L : Set β := {e | ∃ x, G.IsLoopAt e x}
    have hGL : (G ＼ L).Loopless := ⟨fun e x h => by
      rw [Graph.IsLoopAt, Graph.deleteEdges_isLink] at h
      exact h.2 ⟨x, h.1⟩⟩
    exact ⟨hasGradedPencilRealization_of_forall_isLoopAt (fun _ he => he)
      (hP _ hGL (by rwa [Graph.vertexSet_deleteEdges])).1,
      fun hS => (hP G hS.toLoopless hne).2 hS⟩
  · -- at most two bodies
    intro G hloop hne hV2
    exact ⟨hasGradedPencilRealization_of_ncard_le_two hloop hne hV2,
      fun hS => hasGradedDistinctPencilRealization_of_ncard_le_two hS hne hV2⟩
  · -- a cut edge
    intro G hloop _ htec IH
    obtain ⟨V₁, hssub, hne₁, hcut', -, hlt₁, hne₂, hlt₂⟩ :=
      Graph.exists_cut_sides_of_not_twoEdgeConnected htec
    obtain ⟨h₁, hd₁⟩ := IH _ (hloop.mono (Graph.induce_le hssub.subset)) hne₁ hlt₁
    obtain ⟨h₂, hd₂⟩ := IH _ (hloop.mono (Graph.induce_le Set.sdiff_subset)) hne₂ hlt₂
    exact ⟨hasGradedPencilRealization_of_cutEdges hssub hne₁ hcut' h₁ h₂, fun hS =>
      hasGradedDistinctPencilRealization_of_cutEdges hssub hne₁ hcut'
        (hd₁ (hS.mono (Graph.induce_le hssub.subset)))
        (hd₂ (hS.mono (Graph.induce_le Set.sdiff_subset)))⟩
  · -- parallel edges: two of them, as `G` has no loop, and the contraction of their two ends
    intro G hloop hV _ hS IH
    obtain ⟨e, f, a, b, hle, hlf, hef⟩ : ∃ e f : β, ∃ a b : α,
        G.IsLink e a b ∧ G.IsLink f a b ∧ e ≠ f := by
      have hS' := hS
      simp only [Graph.simple_iff, not_and_or] at hS'
      rcases hS' with hloopFalse | hnotAll
      · exact absurd hloop hloopFalse
      · push Not at hnotAll
        obtain ⟨e, f, x, y, hlex, hlfy, hef⟩ := hnotAll
        exact ⟨e, f, x, y, hlex, hlfy, hef⟩
    have hab : a ≠ b := hle.ne
    have ha : a ∈ V(G.induce {a, b}) := Set.mem_insert a _
    have hsub : V(G.induce {a, b}) ⊆ V(G) :=
      Set.insert_subset_iff.mpr ⟨hle.left_mem, Set.singleton_subset_iff.mpr hle.right_mem⟩
    have hcard : V(G.induce {a, b}).ncard = 2 := Set.ncard_pair hab
    have hKne : V(G.rigidContract (G.induce {a, b}) a).Nonempty := by
      apply (Set.ncard_pos (Set.toFinite _)).mp
      rw [Graph.rigidContract_vertexSet_ncard ha hsub, hcard]; omega
    exact ⟨hasGradedPencilRealization_of_parallel hle hlf hef hab hV
      (IH _ (hloop.rigidContract_induce ha) hKne
        (Graph.rigidContract_vertexSet_ncard_lt hsub hcard.ge)).1, fun h => absurd h hS⟩
  · -- simple and two-edge-connected: an adjacent-distinct realization, with no induction hypothesis
    intro G hS hV htec
    have hd := Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected (K := K) (m := m)
      hS hV htec
    obtain ⟨F, normal, plane, h, -, hr⟩ := id hd
    exact ⟨⟨F, normal, plane, h, hr⟩, fun _ => hd⟩

end CombinatorialRigidity.Molecular
