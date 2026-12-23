/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.ThreeInteriorBodies
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Contraction
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.AdditiveSet
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.ChainEdgeCount

/-!
# The coverage in every dimension

The theorem of `sec:pencil-cases-higher` (`blueprint/src/chapter/pencil-cases.tex`), and the
adjacent-distinct realizations that it gives.

## Main results

* `Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade`: `thm:pencil-lifted-rank`, every graph
  satisfying the standing hypotheses attains the grade `m`. At `m = 0` it is the case of equal
  deficiencies, at `m = 1` the coverage in dimension three, and from `m = 2` on it is by strong
  induction on `V(G).ncard`, with the chapter's cases in its order (bridge path, cut vertex, cycle,
  flat, rigid core, embedding, then a chain or an additive core).
* `Graph.HasLiftedRankGrade.of_twoEdgeConnected`: its last claim, a simple 2-edge-connected graph on
  at least three bodies.
* `Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected`:
  `lem:pencil-reduction-simple`, an adjacent-distinct realization of a simple 2-edge-connected
  graph on at least three bodies.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-- `ℓ = 2` at `d = 4` and `ℓ = 3` from `d = 5` on satisfy `3(ℓ + 1) ≤ D`. -/
private theorem exists_chainBound {m : ℕ} (hm : 2 ≤ m) :
    ∃ ℓ, 3 * (ℓ + 1) ≤ Graph.bodyBarDim (m + 2) ∧ ((m = 2 ∧ ℓ = 2) ∨ ℓ = 3) := by
  obtain rfl | hm3 : m = 2 ∨ 3 ≤ m := by omega
  · exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨3, (by decide : 3 * (3 + 1) ≤ Graph.bodyBarDim 5).trans
      (Graph.bodyBarDim_mono (by omega)), Or.inr rfl⟩

/-! ## The coverage (`thm:pencil-lifted-rank`) -/

/-- **The coverage, in every dimension** (`thm:pencil-lifted-rank`), in dimension `d = m + 2 ≥ 2`.
At `m = 0` it is the corollary of equal deficiencies
(`Graph.hasLiftedRankGrade_of_deficiency_two_eq`), with `def₂(G) = def₂(G)`. -/
theorem _root_.Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade [Infinite K] [Finite α]
    [Finite β] {m : ℕ}
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) : G.HasLiftedRankGrade K m := by
  obtain rfl | rfl | hm2 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · exact Graph.hasLiftedRankGrade_of_deficiency_two_eq hG.connected hG.simple
      hG.three_le_ncard_closedNbhd rfl
  · exact Graph.hasLiftedRankGrade_one_iff.2 hG.hasLiftedRank
  induction h : V(G).ncard using Nat.strong_induction_on generalizing G with
  | _ N ih =>
  subst h
  have ih' : ∀ G' : Graph α β, G.FewerBodies G' → G'.HasLiftedRankGrade K m :=
    fun G' hG' => ih _ hG'.2 hG'.1 rfl
  -- the first five cases
  by_cases htec : G.TwoEdgeConnected
  swap
  · obtain ⟨V₁, V₂, k, x, a, b, e, hcover, hdisj, hxV₁, hxV₂, hinj, ha, hb, hpath, hsep, h₁, h₂⟩ :=
      hG.exists_bridgePath_of_not_twoEdgeConnected htec
    exact Graph.HasLiftedRankGrade.of_bridgePath hG hcover hdisj hxV₁ hxV₂ hinj ha hb hpath hsep
      (ih' _ h₁) (ih' _ h₂)
  by_cases h2c : ∀ v ∈ V(G), (G.induce (V(G) \ {v})).Connected
  swap
  · push Not at h2c
    obtain ⟨v, -, hdisc⟩ := h2c
    obtain ⟨V₁, V₂, hcover, hoverlap, hsep, h₁, h₂⟩ :=
      hG.exists_cutVertex_of_not_connected htec hdisc
    exact Graph.HasLiftedRankGrade.of_cutVertex hG hcover hoverlap hsep (ih' _ h₁) (ih' _ h₂)
  by_cases hcyc : ∀ v ∈ V(G), G.degree v = 2
  · obtain ⟨k, x, a, b, e, f, hk, hcover, hinj, hxa, hxb, hab, hf, hpath, honly⟩ :=
      hG.exists_cycle_of_forall_degree_eq_two hcyc
    exact Graph.HasLiftedRankGrade.of_cycle hk hcover hinj hxa hxb hab hf hpath honly
  push Not at hcyc
  by_cases hflat : G.deficiency 2 = G.deficiency (m + 2)
  · exact Graph.hasLiftedRankGrade_of_deficiency_two_eq hG.connected hG.simple
      hG.three_le_ncard_closedNbhd hflat
  have hpos : 0 < G.deficiency 2 := by
    have h1 := hG.connected.deficiency_le_deficiency_of_le (show 2 ≤ m + 2 by omega)
    have h0 := Graph.deficiency_nonneg G (m + 2) hG.connected.nonempty
    omega
  by_cases hrig : ∃ Y ⊆ V(G), 2 ≤ Y.ncard ∧ (G.induce Y).deficiency 2 = 0
  · obtain ⟨Y, hY, hY2, hYd⟩ := hrig
    obtain ⟨W, r, hr, hWss, hW2, hWd, hatt⟩ :=
      G.exists_rigidCore_of_deficiency_two_pos hpos hY hY2 hYd
    exact Graph.HasLiftedRankGrade.of_rigidContract hG.simple htec hr hWss hW2 hWd hatt
      (ih' _ ⟨Graph.simpleConnectedTwoLeDegree_rigidContract_induce hG htec hr hWss hatt,
        Graph.rigidContract_vertexSet_ncard_lt hWss.subset hW2⟩)
  push Not at hrig
  -- the embedding
  by_cases hemb : G.deficiency 3 = G.deficiency (m + 2)
  · exact Graph.HasLiftedRankGrade.of_le hG.connected (by omega) hemb
      (Graph.hasLiftedRankGrade_one_iff.2 hG.hasLiftedRank)
  -- a chain or a core
  obtain ⟨ℓ, hℓ, hℓm⟩ := exists_chainBound hm2
  rcases hG.exists_chain_or_core h2c hcyc hrig (by omega) hℓ with
    ⟨V₁, k, x, a, b, e, hC, hk⟩ | ⟨W, r, hr, hWss, hW2, hWd, hadd, hatt⟩ | ⟨-, h3, hn⟩
  · have h₁ : G.FewerBodies (G.induce V₁) :=
      ⟨hC.simpleConnectedTwoLeDegree_induce hG h2c, hC.toIsOpenEar.ncard_lt hC.one_le⟩
    by_cases hlong : screwDim (m + 1) - 1 ≤ k
    · exact Graph.HasLiftedRankGrade.of_openEar hG hlong hC.cover hC.inj hC.notMem hC.left_mem
        hC.right_mem hC.ne hC.isLink hC.sep (ih' _ h₁)
    by_cases h4 : 4 ≤ k
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
      have h₂ : G.FewerBodies (G.splitOff (x 1) (x 0) (x 2) (e 1)) :=
        ⟨hC.toIsOpenEar.simpleConnectedTwoLeDegree_splitOff_succ (n := n + 1) hG,
          Graph.splitOff_vertexSet_ncard_lt (hC.cover ▸ Or.inr ⟨1, rfl⟩)⟩
      exact Graph.HasLiftedRankGrade.of_openEar_four hG hC.cover hC.inj hC.notMem hC.left_mem
        hC.right_mem hC.ne hC.isLink hC.sep (ih' _ h₁) (ih' _ h₂)
    · obtain ⟨rfl, rfl⟩ : m = 2 ∧ k = 3 := by omega
      have h₂ : G.FewerBodies (G.splitOff (x 1) (x 0) (x 2) (e 1)) :=
        ⟨hC.toIsOpenEar.simpleConnectedTwoLeDegree_splitOff_succ (n := 0) hG,
          Graph.splitOff_vertexSet_ncard_lt (hC.cover ▸ Or.inr ⟨1, rfl⟩)⟩
      exact Graph.HasLiftedRankGrade.of_openEar_three hG (by norm_num) (by norm_num) hC.cover hC.inj
        hC.notMem hC.left_mem hC.right_mem hC.ne hC.isLink hC.sep (ih' _ h₁) (ih' _ h₂)
  · have hW : G.FewerBodies (G.induce W) :=
      ⟨Graph.simpleConnectedTwoLeDegree_induce_of_deficiency_eq_zero hG.simple hWss.subset hW2
        (by omega) hWd,
        Set.ncard_lt_ncard hWss⟩
    have hc : G.FewerBodies (G.rigidContract (G.induce W) r) :=
      ⟨Graph.simpleConnectedTwoLeDegree_rigidContract_induce hG htec hr hWss hatt,
        Graph.rigidContract_vertexSet_ncard_lt hWss.subset hW2⟩
    exact Graph.HasLiftedRankGrade.of_additiveContract hG.simple htec hr hWss hW2 hWd hadd hatt
      (ih' _ hW) (ih' _ hc)
  · exact absurd (h3.trans hn.symm) hemb

/-- **The coverage, its last claim** (`thm:pencil-lifted-rank`): a simple 2-edge-connected graph on
at least three bodies. -/
theorem _root_.Graph.HasLiftedRankGrade.of_twoEdgeConnected [Infinite K] [Finite α] [Finite β]
    {m : ℕ} {G : Graph α β} (hS : G.Simple) (hV : 3 ≤ V(G).ncard)
    (htec : G.TwoEdgeConnected) : G.HasLiftedRankGrade K m :=
  Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade
    (Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected hS htec (by omega))

/-! ## Adjacent-distinct realizations (`lem:pencil-reduction-simple`) -/

/-- **Simple 2-edge-connected graphs have adjacent-distinct realizations, in every dimension**
(`lem:pencil-reduction-simple`): over an infinite field, every simple 2-edge-connected graph on
at least three bodies has an adjacent-distinct pencil realization in dimension `m + 2 ≥ 2`. Its
general configuration attains (`Graph.HasLiftedRankGrade.of_twoEdgeConnected`), and an attaining
configuration gives one (`Graph.HasLiftedRankGrade.hasGradedDistinctPencilRealization`). -/
theorem _root_.Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected [Infinite K]
    [Finite α] [Finite β] {m : ℕ} {G : Graph α β} (hS : G.Simple) (hV : 3 ≤ V(G).ncard)
    (htec : G.TwoEdgeConnected) :
    HasGradedDistinctPencilRealization K (m + 1) (m + 2) G :=
  (Graph.HasLiftedRankGrade.of_twoEdgeConnected hS hV htec).hasGradedDistinctPencilRealization

end CombinatorialRigidity.Molecular
