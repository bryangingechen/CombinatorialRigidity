/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Characterization
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.TrivialLifts
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Reduction

/-!
# The generic conjunct and the headline, in every dimension

`thm:pencil-nondegenerate-rank` and `cor:pencil-claims` of
`blueprint/src/chapter/pencil-nondegenerate.tex`, `sec:pencil-claim-c-theorem`.

* `HasNondegLiftRank.hasGradedNondegPencilRealization` (the last step): a lift of full rank is
  a generic realization in dimension `r + 3` (`IsNondegPencilPlaneRealization.lift`).
* `hasNondegLiftRank_of_simple`: the nondegenerate realizations of a simple graph with a body lift
  to full rank, if it has any, by strong induction on the number of bodies; at `r = 0` it gives the
  generic conjunct of `thm:pencil-realization-theorem` (`pencilClaims_of_nonempty`). The arms: at
  most two bodies, a cut with no crossing edge, a cut edge or a pendant body
  (`EveryDimension/LiftCutEdge.lean`, `EveryDimension/LiftCases.lean`), a triangle, no rigid
  subgraph (`EveryDimension/LiftNoRigid.lean`), and the good ear or pendant triangle of
  `EveryDimension/DegreeTwoBody.lean`, whose ear arm gets its condition from
  `holdsGenerally_earFree` (`EveryDimension/TrivialLifts.lean`) at the selectors
  `hasNondegLiftRank_of_ear` is given.
* `hasGradedNondegPencilRealization_of_simple` (`thm:pencil-nondegenerate-rank`), and
  `Graph.graded_pencil_claims` (`cor:pencil-claims`): the three conjuncts, the first two being
  `Graph.graded_pencil_realization_theorem`'s (`EveryDimension/Reduction.lean`).
* `Graph.hasGradedDistinctPencilRealization_tfae` (`thm:pencil-parallel-edges`): which graphs
  without loops satisfy the conclusion of claim (b), parallel edges allowed; at `d = 3` with
  distinct points, `Graph.hasDistinctPencilRealization_tfae`.
* `exists_isNondegPencilRealization_normal_ne` (`thm:pencil-distinct-points-panels`): in dimension
  three, a nondegenerate realization at the deficiency rank with different panels at the ends of
  every edge in no triangle; without triangles, `exists_hasPencilPanelRealization_distinct`.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## From the lifts to a realization in dimension `d` -/

/-- **A lift of full rank gives a generic realization** (the last step of
`thm:pencil-nondegenerate-rank`, part (2)): a lift of rank `tgt_d(G)` at a realization with
`Q(b⁰) ≠ 0` is a nondegenerate realization in dimension `r + 3`
(`IsNondegPencilPlaneRealization.lift`), whose rows are those of the panel-hinge framework. -/
theorem HasNondegLiftRank.hasGradedNondegPencilRealization {r : ℕ} {G : Graph α β}
    (h : HasNondegLiftRank K r G) :
    HasGradedNondegPencilRealization K (r + 1 + 1) (r + 1 + 2) G := by
  obtain ⟨ends, hlinks, Q, -, -, ⟨F, b0, P0, hnd, hQ⟩, hmain⟩ := h
  obtain ⟨lam, hlam, hrank⟩ := hmain F b0 P0 hnd hQ
  refine ⟨_, _, _, hnd.lift hlam hlinks, ?_⟩
  rw [PanelHingeFramework.span_rigidityRows_toPatchedBodyHinge]
  exact hrank

/-! ## The theorem (`thm:pencil-nondegenerate-rank`) -/

/-- On three bodies a simple two-edge-connected graph is a triangle. -/
theorem adj_of_twoEdgeConnected_ncard_eq_three [Finite α] [Finite β] {G : Graph α β}
    (hS : G.Simple) (htec : G.TwoEdgeConnected) (h3 : V(G).ncard = 3) :
    ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.Adj u v := by
  have := hS
  intro u hu v hv huv
  by_contra hnot
  have hdeg := Graph.two_le_degree_of_twoEdgeConnected htec hu (by omega)
  rw [Graph.degree_eq_ncard_adj] at hdeg
  have hsub : N(G, u) ⊆ V(G) \ {u, v} := fun w hw => ⟨hw.right_mem, by
    rintro (rfl | rfl)
    · exact hw.ne rfl
    · exact hnot hw⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff (Set.pair_subset hu hv), Set.ncard_pair huv] at h1
  omega

/-- **The nondegenerate realizations of a simple graph with a body lift to full rank**, if it has
any (`thm:pencil-nondegenerate-rank`, the induction). -/
theorem hasNondegLiftRank_of_simple [Infinite K] [Finite α] [Finite β] (r : ℕ) {G : Graph α β}
    (hS : G.Simple) (hne : V(G).Nonempty) (hfeas : PencilNondegFeasible K G) :
    HasNondegLiftRank K r G := by
  induction h : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ N ih =>
  subst h
  have IH : ∀ G' : Graph α β, G'.Simple → V(G').Nonempty → PencilNondegFeasible K G' →
      V(G').ncard < V(G).ncard → HasNondegLiftRank K r G' :=
    fun G' hS' hne' hf' hlt => ih _ hlt hS' hne' hf' rfl
  have := hS.toLoopless
  have : Nonempty α := ⟨hne.some⟩
  -- at most two bodies
  by_cases h2 : V(G).ncard ≤ 2
  · exact hasNondegLiftRank_of_ncard_le_two r hS hfeas h2
  push Not at h2
  -- disconnected: a cut that no edge crosses
  by_cases hdisc : ∃ V₁ : Set α, V₁.Nonempty ∧ V₁ ⊂ V(G) ∧ G.cutEdges V₁ = ∅
  · obtain ⟨V₁, hne₁, hssub, hC0⟩ := hdisc
    obtain ⟨hf₁, hf₂, hstep⟩ := hasNondegLiftRank_of_cutEdges_eq_empty r hfeas hne₁ hssub hC0
    exact hstep (IH _ (hS.mono (Graph.induce_le hssub.subset)) hne₁ hf₁
        (Set.ncard_lt_ncard hssub (Set.toFinite _)))
      (IH _ (hS.mono (Graph.induce_le Set.sdiff_subset)) (Set.nonempty_of_ssubset hssub) hf₂
        (Set.ncard_lt_ncard (Set.sdiff_ssubset_left_iff.2 (by
          obtain ⟨x, hx⟩ := hne₁; exact ⟨x, hssub.subset hx, hx⟩)) (Set.toFinite _)))
  push Not at hdisc
  -- a cut edge
  by_cases htec : G.TwoEdgeConnected
  swap
  · obtain ⟨V₁, hssub, hne₁, hcut, -⟩ := Graph.exists_cut_sides_of_not_twoEdgeConnected htec
    obtain ⟨e, -, u, v, huv, hu, hv⟩ := hdisc V₁ hne₁ hssub
    -- a side of one body: a pendant body
    have hpend : ∀ {V₁ : Set α} {e : β} {u v : α}, G.IsLink e u v → u ∈ V₁ → v ∉ V₁ →
        (G.cutEdges V₁).ncard ≤ 1 → V(G) \ V₁ = {v} → HasNondegLiftRank K r G := by
      intro V₁ e u v huv hu hv hcut hV₂
      have hNv : ∀ y, G.Adj v y → y = u := by
        rintro y ⟨f, hf⟩
        have hyv : y ≠ v := Graph.Adj.ne (G := G) ⟨f, hf.symm⟩
        have hy : y ∈ V₁ := by
          by_contra hy
          have : y ∈ V(G) \ V₁ := ⟨hf.right_mem, hy⟩
          rw [hV₂] at this
          exact hyv this
        exact (Graph.eq_and_eq_of_isLink_crossing huv hu hv hcut hf.symm hy hv).2.1
      have hdeg : G.degree v = 1 := by
        rw [Graph.degree_eq_ncard_adj]
        convert Set.ncard_singleton u using 2
        ext y
        exact ⟨hNv y, fun h => h ▸ ⟨e, huv.symm⟩⟩
      obtain ⟨hfH, hstep⟩ := hasNondegLiftRank_of_pendant r hS hfeas hdeg ⟨e, huv.symm⟩
      refine hstep (IH _ (hS.mono (Graph.induce_le Set.sdiff_subset)) ⟨u, huv.left_mem, ?_⟩ hfH ?_)
      · exact fun h => Graph.Adj.ne (G := G) ⟨e, huv⟩ h
      · exact Set.ncard_lt_ncard (Set.sdiff_ssubset_left_iff.2 ⟨v, huv.right_mem, rfl⟩)
    set V₂ := V(G) \ V₁ with hV₂def
    have hv₂ : v ∈ V₂ := ⟨huv.right_mem, hv⟩
    have hu₂ : u ∉ V₂ := fun h => h.2 hu
    have hcut₂ : (G.cutEdges V₂).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard (Graph.cutEdges_diff_subset G V₁) (Set.toFinite _)) hcut
    have hVcard : V₁.ncard + V₂.ncard = V(G).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
        Set.union_sdiff_cancel hssub.subset]
    have hne₂ : V₂.Nonempty := Set.nonempty_of_ssubset hssub
    by_cases hV₂one : V₂.ncard = 1
    · exact hpend huv hu hv hcut
        ((Set.ncard_le_one_iff_subsingleton.mp hV₂one.le).eq_singleton_of_mem hv₂)
    by_cases hV₁one : V₁.ncard = 1
    · refine hpend huv.symm hv₂ hu₂ hcut₂ ?_
      rw [hV₂def, Set.sdiff_sdiff_cancel_left hssub.subset]
      exact (Set.ncard_le_one_iff_subsingleton.mp hV₁one.le).eq_singleton_of_mem hu
    have h₂ : 2 ≤ V₂.ncard := by have := hne₂.ncard_pos; omega
    have h₁ : 2 ≤ V₁.ncard := by have := hne₁.ncard_pos; omega
    obtain ⟨hf₁, hf₂, hstep⟩ :=
      hasNondegLiftRank_of_cutEdge r hS hfeas huv hu hv hssub.subset hcut
    have hsub₁ : V₁ ∪ {v} ⊆ V(G) := Set.union_subset hssub.subset
      (Set.singleton_subset_iff.2 huv.right_mem)
    have hsub₂ : V₂ ∪ {u} ⊆ V(G) := Set.union_subset Set.sdiff_subset
      (Set.singleton_subset_iff.2 huv.left_mem)
    refine hstep (IH _ (hS.mono (Graph.induce_le hsub₁)) ⟨u, Or.inl hu⟩ hf₁ ?_)
      (IH _ (hS.mono (Graph.induce_le hsub₂)) ⟨v, Or.inl hv₂⟩ hf₂ ?_)
    · change (V₁ ∪ {v}).ncard < _
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hv]; omega
    · change (V₂ ∪ {u}).ncard < _
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hu₂]; omega
  -- two-edge-connected: the standing hypotheses
  have hG : G.SimpleConnectedTwoLeDegree :=
    Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected hS htec (by omega)
  by_cases h3 : V(G).ncard = 3
  · exact hasNondegLiftRank_of_triangle r hS hfeas h3
      (adj_of_twoEdgeConnected_ncard_eq_three hS htec h3)
  have h4 : 4 ≤ V(G).ncard := by omega
  by_cases hrig : ∃ Y ⊆ V(G), 2 ≤ Y.ncard ∧ (G.induce Y).deficiency 2 = 0
  swap
  · push Not at hrig
    exact hasNondegLiftRank_of_forall_deficiency_two_ne_zero r hG hfeas hrig
      hG.hasLiftedRankGrade
  rcases hG.exists_goodEar_or_pendantTriangle htec h4 hfeas.hub_conditions hrig with
    ⟨x₁, x₂, c, h₁, h₂, h₁₂, h₁c, h₂c, hc⟩ | ⟨W₀, x, a, b, hW⟩
  · obtain ⟨hfH, hstep⟩ := hasNondegLiftRank_of_pendantTriangle r hS hfeas h₁ h₂ h₁₂ h₁c h₂c hc
    refine hstep (IH _ (hS.mono (Graph.induce_le Set.sdiff_subset)) ⟨c, ?_, ?_⟩ hfH ?_)
    · exact h₁c.symm.left_mem
    · rintro (h | h)
      · exact h₁c.ne h.symm
      · exact h₂c.ne h.symm
    · exact Set.ncard_lt_ncard (Set.sdiff_ssubset_left_iff.2 ⟨x₁, h₁c.left_mem, Or.inl rfl⟩)
  · obtain ⟨hfH, hstep⟩ := hasNondegLiftRank_of_ear r hS hfeas hW.degree_eq hW.adj_a hW.adj_b hW.ne
      hW.hub_a hW.hub_b (le_of_eq (hW.deficiency_delete _ (by omega)))
    obtain ⟨hubSel, nbrSel, hHubSel, hNbrSel⟩ := exists_steer_selectors hfeas
    refine hstep hHubSel hNbrSel (holdsGenerally_earFree hS hfeas hW hHubSel hNbrSel).2
      (IH _ (hS.mono (Graph.induce_le Set.sdiff_subset)) ⟨a, hW.adj_a.right_mem, ?_⟩ hfH ?_)
    · rintro (rfl : a = x)
      exact hW.adj_a.ne rfl
    · exact Set.ncard_lt_ncard (Set.sdiff_ssubset_left_iff.2 ⟨x, hW.adj_a.left_mem, rfl⟩)

/-- **The generic conjunct, in every dimension** (`thm:pencil-nondegenerate-rank`), in dimension
`d = m + 2 ≥ 3`. -/
theorem hasGradedNondegPencilRealization_of_simple [Infinite K] [Finite α] [Finite β] {m : ℕ}
    (hm : 1 ≤ m) {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty)
    (hfeas : GradedPencilNondegFeasible K (m + 1) G) :
    HasGradedNondegPencilRealization K (m + 1) (m + 2) G := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  exact (hasNondegLiftRank_of_simple r hS hne
    ((gradedPencilNondegFeasible_iff (by omega) G).1 hfeas)).hasGradedNondegPencilRealization

/-- **The conditioned pair, in every dimension** (`cor:pencil-claims`), in dimension
`d = m + 2 ≥ 3`. The first two conjuncts hold at `m = 0` too
(`Graph.graded_pencil_realization_theorem`). The hypothesis `1 ≤ m` is for the third. It is an
equivalence: a simple graph has a nondegenerate realization at the deficiency rank exactly when it
satisfies the two hub conditions (`Graph.PencilHubConditions`). They give a nondegenerate
realization (`gradedPencilNondegFeasible_iff_hub_conditions`), and then there is one at the
deficiency rank (`hasGradedNondegPencilRealization_of_simple`); conversely every nondegenerate
realization gives them (`GradedPencilNondegFeasible.hub_conditions`). -/
theorem _root_.Graph.graded_pencil_claims [Infinite K] [Finite α] [Finite β] {m : ℕ}
    (hm : 1 ≤ m) {G : Graph α β} (hne : V(G).Nonempty) :
    HasGradedPencilRealization K (m + 1) (m + 2) G ∧
      (G.Simple → HasGradedDistinctPencilRealization K (m + 1) (m + 2) G) ∧
      (G.Simple →
        (G.PencilHubConditions ↔ HasGradedNondegPencilRealization K (m + 1) (m + 2) G)) :=
  ⟨(Graph.graded_pencil_realization_theorem hne).1,
    (Graph.graded_pencil_realization_theorem hne).2,
    fun hS => ⟨fun h => hasGradedNondegPencilRealization_of_simple hm hS hne
        ((gradedPencilNondegFeasible_iff_hub_conditions (by omega)).2 h),
      fun ⟨F, b, plane, hnd, _⟩ => GradedPencilNondegFeasible.hub_conditions ⟨F, b, plane, hnd⟩⟩⟩

/-! ## Parallel edges (`thm:pencil-parallel-edges`)

Claim (b) of `cor:pencil-claims` is about simple graphs. A graph `G` without loops satisfies its
conclusion exactly when it has the deficiency of its simple graph. The simple graph is any `H` with
`H.IsSimpleficationOf G`, a maximal simple subgraph of `G`. A loop has no independent normals at its
ends, and the deficiency does not see it, so loops are excluded. -/

/-- **At independent normals, the deficiency is that of the simple graph**
(a step of `thm:pencil-parallel-edges`: (i) gives (ii)), over every field and at every `m`: parallel
edges have one hinge, up to a scalar
(`HasPencilPlaneRealization.supportExtensor_eq_smul_panelSupportExtensor`), so the restriction to
`H` has the same motions, and its rank is at most the deficiency rank of `H`
(`BodyHingeFramework.finrank_span_rigidityRows_add_deficiency_le`). -/
theorem HasGradedDistinctPencilRealization.deficiency_eq [Finite α] [Finite β] {m : ℕ}
    {G H : Graph α β} (hne : V(G).Nonempty) (hH : H.IsSimpleficationOf G)
    (h : HasGradedDistinctPencilRealization K (m + 1) (m + 2) G) :
    G.deficiency (m + 2) = H.deficiency (m + 2) := by
  obtain ⟨F, normal, plane, hreal, hind, hrank⟩ := h
  have hV : V(H) = V(G) := hH.isSpanningSubgraph.vertexSet_eq
  have hD := Graph.three_le_bodyBarDim_of_two_le (n := m + 2) (by omega)
  have hFG : F.graph = G := hreal.1.1
  refine le_antisymm
    (Graph.deficiency_le_deficiency_of_le_vertexSet_eq (by omega) hH.le hV) ?_
  have hmot : (F.withGraph H).infinitesimalMotions = F.infinitesimalMotions := by
    refine F.infinitesimalMotions_withGraph_eq (hFG ▸ hH.le) fun e u v he => ?_
    rw [hFG] at he
    obtain ⟨f, hf⟩ := (hH.adj_iff fun huv => by
      subst huv
      simpa using (hind e u u he).injective.ne (show (0 : Fin 2) ≠ 1 by decide)).2 ⟨e, he⟩
    obtain ⟨c, hc, hce⟩ := hreal.supportExtensor_eq_smul_panelSupportExtensor he (hind e u v he)
    obtain ⟨c', hc', hcf⟩ := hreal.supportExtensor_eq_smul_panelSupportExtensor
      (hf.mono hH.le) (hind e u v he)
    refine ⟨f, hf, ?_⟩
    rw [hce, hcf, Submodule.span_singleton_smul_eq hc.isUnit,
      Submodule.span_singleton_smul_eq hc'.isUnit]
  have hub := (F.withGraph H).finrank_span_rigidityRows_add_deficiency_le (n := m + 2)
    (Graph.bodyBarDim_add_one_eq_screwDim _) (by simpa [hV] using hne)
    fun e _ _ _ _ => hreal.1.2.2.1 e
  rw [BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq _ _ hmot, hrank,
    BodyHingeFramework.withGraph_graph, hV] at hub
  linarith

/-- **A realization of the simple graph extends to parallel edges** (a step of
`thm:pencil-parallel-edges`: (ii) gives (i)), over every field: if `G` has no loop and the
deficiency of its simplification `H`, an adjacent-distinct realization of `H` at the
deficiency rank gives one of `G`. Each edge of `G` gets the hinge of the edge of `H` with its ends,
so the motions do not change. -/
theorem HasGradedDistinctPencilRealization.of_isSimpleficationOf [Finite α] {k n : ℕ}
    {G H : Graph α β} [G.Loopless] (hH : H.IsSimpleficationOf G)
    (hdef : G.deficiency n = H.deficiency n)
    (h : HasGradedDistinctPencilRealization K k n H) :
    HasGradedDistinctPencilRealization K k n G := by
  obtain ⟨F, normal, plane, ⟨⟨hFH, hn, hC, hpan⟩, hpl, hmem, hthr⟩, hind, hrank⟩ := h
  have hV : V(H) = V(G) := hH.isSpanningSubgraph.vertexSet_eq
  have := hH.simple
  -- the edge of `H` with the ends of a given edge of `G`
  have hex : ∀ e, ∃ f, ∀ u v, G.IsLink e u v → H.IsLink f u v := by
    intro e
    by_cases he : e ∈ E(G)
    · obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet he
      obtain ⟨f, hf⟩ := (hH.adj_iff huv.ne).2 ⟨e, huv⟩
      refine ⟨f, fun x y hxy => ?_⟩
      rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hf, hf.symm]
    · exact ⟨e, fun u v h => absurd h.edge_mem he⟩
  choose φ hφ using hex
  have hφH : ∀ f u v, H.IsLink f u v → φ f = f := fun f u v hf =>
    (hφ f u v (hf.mono hH.le)).unique_edge hf
  set F' : BodyHingeFramework K k α β := ⟨G, fun e => F.supportExtensor (φ e)⟩ with hF'
  refine ⟨F', normal, plane, ⟨⟨rfl, hV ▸ hn, fun e => hC _, fun e u v he =>
      hpan _ u v (hφ e u v he)⟩,
    hV ▸ hpl, hV ▸ hmem, fun e u v he => hthr _ u v (hφ e u v he)⟩,
    fun e u v he => hind _ u v (hφ e u v he), ?_⟩
  have hmot : (F'.withGraph H).infinitesimalMotions = F'.infinitesimalMotions :=
    F'.infinitesimalMotions_withGraph_eq hH.le fun e u v he =>
      ⟨φ e, hφ e u v he, by simp only [hF', hφH _ u v (hφ e u v he)]⟩
  have hmot' : F.infinitesimalMotions = (F'.withGraph H).infinitesimalMotions :=
    BodyHingeFramework.infinitesimalMotions_eq_of_isLink_span_supportExtensor _ _ hFH.symm
      fun e u v he => by simp only [hF', BodyHingeFramework.withGraph, hφH e u v (hFH ▸ he)]
  rw [← BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq _ _
    (hmot'.trans hmot), hrank, hV, hdef]

/-- **Claim (b) for multigraphs** (`thm:pencil-parallel-edges`), in dimension `d = m + 2 ≥ 2`: for a
graph `G` without loops, with a body, and a simplification `H` of it, these are equivalent: `G` has
a pencil realization at the deficiency rank with independent normals at the ends of every link; `G`
and `H` have the same deficiency; the two ends of any two parallel edges of `G` lie in a set `X`
with `def(H̃[X]) = 0`. The field is infinite only for the realization of `H`
(`Graph.graded_pencil_realization_theorem`). The deficiency in the third is that of `H.induce X`:
two bodies joined by two edges have deficiency zero, and their simple graph has deficiency one. -/
theorem _root_.Graph.hasGradedDistinctPencilRealization_tfae [Infinite K] [Finite α] [Finite β]
    {m : ℕ} {G H : Graph α β} [G.Loopless] (hne : V(G).Nonempty) (hH : H.IsSimpleficationOf G) :
    List.TFAE [HasGradedDistinctPencilRealization K (m + 1) (m + 2) G,
      G.deficiency (m + 2) = H.deficiency (m + 2),
      ∀ e f u v, e ≠ f → G.IsLink e u v → G.IsLink f u v →
        ∃ X ⊆ V(G), u ∈ X ∧ v ∈ X ∧ (H.induce X).deficiency (m + 2) = 0] := by
  have hD := Graph.three_le_bodyBarDim_of_two_le (n := m + 2) (by omega)
  tfae_have 1 → 2 := fun h => h.deficiency_eq hne hH
  tfae_have 2 → 1 := fun h => .of_isSimpleficationOf hH h
    ((Graph.graded_pencil_realization_theorem
      (hH.isSpanningSubgraph.vertexSet_eq ▸ hne)).2 hH.simple)
  tfae_have 2 ↔ 3 := hH.deficiency_eq_iff (by omega)
  tfae_finish

/-- **Claim (b) for multigraphs in dimension three, with distinct points**
(`thm:pencil-parallel-edges`, the last sentence): `Graph.hasGradedDistinctPencilRealization_tfae` at
`m = 1`, through the polarity (`hasGradedDistinctPencilRealization_two_iff`). -/
theorem _root_.Graph.hasDistinctPencilRealization_tfae [Infinite K] [Finite α] [Finite β]
    {G H : Graph α β} [G.Loopless] (hne : V(G).Nonempty) (hH : H.IsSimpleficationOf G) :
    List.TFAE [HasDistinctPencilRealization K 3 G, G.deficiency 3 = H.deficiency 3,
      ∀ e f u v, e ≠ f → G.IsLink e u v → G.IsLink f u v →
        ∃ X ⊆ V(G), u ∈ X ∧ v ∈ X ∧ (H.induce X).deficiency 3 = 0] := by
  rw [← hasGradedDistinctPencilRealization_two_iff]
  exact Graph.hasGradedDistinctPencilRealization_tfae (m := 1) hne hH

/-! ## Distinct points and panels at the deficiency rank -/

/-- **The polynomial of the lifted rank at a general nondegenerate realization** (a step of
`thm:pencil-distinct-points-panels`): a polynomial in the normals `b⁰_v`, `v ∈ V(G)`, homogeneous in
each and nonzero at one nondegenerate realization, is nonzero at a general one, as every
nondegenerate realization is in the chart up to scalars (`exists_mem_steerSet_of_isNondeg`). -/
theorem holdsGenerally_eval_ne_zero {G : Graph α β} {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v))
    {Q : MvPolynomial (α × Fin 4) K} (hvars : ∀ p ∈ Q.vars, p.1 ∈ V(G)) {d : α →₀ ℕ}
    (hhom : MvPolynomial.IsWeightedHomogeneous (fun p : α × Fin 4 => Finsupp.single p.1 1) Q d)
    {F : BodyHingeFramework K 2 α β} {b : α → Fin 4 → K} {P : α → Submodule K (Fin 4 → K)}
    (hnd : IsNondegPencilPlaneRealization G F b P)
    (hQ : MvPolynomial.eval (fun p => b p.1 p.2) Q ≠ 0) :
    HoldsGenerally (K := K) G hubSel nbrSel fun b _ =>
      MvPolynomial.eval (fun p => b p.1 p.2) Q ≠ 0 := by
  classical
  obtain ⟨R, hR⟩ := IsPolyFun.comp Q (f := fun (s : α × Fin 7 × Fin 4 → K) (p : α × Fin 4) =>
    steerPoint hubSel s p.1 p.2) fun p => isPolyFun_steerPoint hubSel p.1 p.2
  obtain ⟨s, hs, hpt, -⟩ := exists_mem_steerSet_of_isNondeg hHubSel hNbrSel hnd
  choose! c hc hceq using hpt
  refine ⟨R, ⟨s, hs, ?_⟩, fun s _ hRs => (hR s).trans_ne hRs⟩
  have h := eval_smul_ne_zero_of_isWeightedHomogeneous (Prod.fst : α × Fin 4 → α) hhom hQ
    (c := fun v => if v ∈ V(G) then c v else 1) fun v => by
      by_cases hv : v ∈ V(G)
      · simpa only [ite_eq_left hv] using hc v hv
      · simp [hv]
  rw [← hR]
  dsimp only
  rw [show MvPolynomial.eval (fun p : α × Fin 4 => steerPoint hubSel s p.1 p.2) Q =
      MvPolynomial.eval (fun p => (if p.1 ∈ V(G) then c p.1 else 1) * b p.1 p.2) Q from
    eval_congr_vars fun p hp => by
      have hv := hvars p hp
      simp only [ite_eq_left hv, hceq p.1 hv, Pi.smul_apply, smul_eq_mul]]
  exact h

/-- **A nondegenerate realization at the deficiency rank with distinct panels**
(`thm:pencil-distinct-points-panels`, the first statement): over an infinite field, a finite simple
graph with a body that satisfies the two hub conditions (`Graph.PencilHubConditions`) has a
nondegenerate pencil realization in dimension three, of the deficiency rank, in which the panels of
the two ends of every edge in no triangle are different, that is, their normals are linearly
independent. The deficiency rank (`hasNondegLiftRank_of_simple` at `r = 0`) and the distinct panels
(`holdsGenerally_plane_ne`) each hold at a general nondegenerate realization. -/
theorem exists_isNondegPencilRealization_normal_ne [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty) (hG : G.PencilHubConditions) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      IsNondegPencilRealization G F normal point ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3 ∧
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → ¬ G.Adj v w) →
        LinearIndependent K ![normal u, normal v] := by
  have := hS.toLoopless
  have hfeas : PencilNondegFeasible K G := pencilNondegFeasible_iff.2 hG
  obtain ⟨hubSel, nbrSel, hHubSel, hNbrSel⟩ := exists_steer_selectors hfeas
  obtain ⟨ends, hlinks, Q, hvars, ⟨d, hhom⟩, ⟨F₀, b₀, P₀, hnd₀, hQ₀⟩, hmain⟩ :=
    hasNondegLiftRank_of_simple 0 hS hne hfeas
  obtain ⟨R, ⟨s, hs, hRs⟩, hR⟩ := HoldsGenerally.and hHubSel hNbrSel
    (holdsGenerally_eval_ne_zero hHubSel hNbrSel hvars hhom hnd₀ hQ₀)
    (holdsGenerally_plane_ne hfeas hHubSel hNbrSel)
  obtain ⟨hQs, hplane⟩ := hR s hs hRs
  obtain ⟨-, F, hF⟩ := hs
  obtain ⟨lam, hlam, hrank⟩ := hmain F _ _ hF hQs
  -- The realization at grade `2` with no added coordinate, and its normals.
  have hnd := hF.lift hlam hlinks
  obtain ⟨n, hn⟩ := hnd.1.exists_dotPerp
  have hreal := hnd.1.congr_plane hn
  have hnd' := (isNondegPencilPlaneRealization_two_iff hreal).1 ⟨hreal, hnd.2.congr_plane hn⟩
  refine ⟨_, n, _, hnd', ?_, fun u v huv hnt => ?_⟩
  · rw [BodyHingeFramework.finrank_span_rigidityRows_mapExtensor,
      PanelHingeFramework.span_rigidityRows_toPatchedBodyHinge]
    exact hrank
  · have hn0 : ∀ w ∈ V(G), n w ≠ 0 := hnd'.1.1.2.1
    refine (LinearIndependent.pair_iff' (hn0 u huv.left_mem)).2 fun a ha => hplane u v huv hnt ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hn0 v huv.right_mem (by rw [← ha, zero_smul])
    have h : liftSubspace lam u = liftSubspace lam v := by
      rw [hn u huv.left_mem, hn v huv.right_mem, ← ha, Submodule.span_singleton_smul_eq ha0.isUnit]
    exact (map_liftProj_liftSubspace lam u).symm.trans
      ((congrArg _ h).trans (map_liftProj_liftSubspace lam v))

/-- **Distinct points and distinct panels in a triangle-free graph**
(`thm:pencil-distinct-points-panels`, the second statement): over an infinite field, a finite simple
graph with a body and no triangle, in which every hub has at most two neighbours that are hubs, has
a pencil realization of the deficiency rank in dimension three in which adjacent bodies
have both distinct points and distinct panels: the points at the two ends of every link are linearly
independent, and so are the normals. Without triangles, the second hub condition is empty and
`exists_isNondegPencilRealization_normal_ne` applies to every edge. -/
theorem exists_hasPencilPanelRealization_distinct [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty)
    (hA : ∀ v, G.PencilHub v → {w | G.PencilHub w ∧ G.Adj v w}.ncard ≤ 2)
    (htri : ∀ u v w, G.Adj u v → G.Adj u w → ¬ G.Adj v w) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      HasPencilPanelRealization G F normal point ∧
      (∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v] ∧
        LinearIndependent K ![normal u, normal v]) ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3 := by
  obtain ⟨F, normal, point, hnd, hrank, hdist⟩ := exists_isNondegPencilRealization_normal_ne
    (K := K) hS hne ⟨hA, fun e₁ e₂ e₃ x y z _ _ _ h₁ h₂ h₃ _ _ =>
      htri x y z ⟨e₁, h₁⟩ ⟨e₃, h₃.symm⟩ ⟨e₂, h₂⟩⟩
  exact ⟨F, normal, point, hnd.1, fun e u v he => ⟨hnd.2.1 e u v he,
    hdist u v ⟨e, he⟩ fun w => htri u v w ⟨e, he⟩⟩, hrank⟩

end CombinatorialRigidity.Molecular
