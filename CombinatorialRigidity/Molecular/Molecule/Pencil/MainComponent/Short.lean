/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.EarGen

/-!
# Splitting off an interior body of an open ear

`G.splitOff v u w e₀` for an interior body `v` of an open ear `a − x 0 − ⋯ − x (k − 1) − b` on `V₁`
keeps `G[V₁]` (`induce_splitOff_ear`, a step of `thm:pencil-lifted-open-ear-two-orbit`,
`thm:pencil-d-open-ear-three` and `thm:pencil-d-open-ear-four`). The steps at three and at four
interior bodies themselves are `Graph.HasLiftedRank.of_openEar_three` (`Grade/ShortThree.lean`) and
`Graph.HasLiftedRank.of_openEar_four` (`Grade/Short.lean`), derived from the every-dimension forms.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-- **Splitting off an interior body keeps `G[V₁]`** (a step of
`thm:pencil-lifted-open-ear-two-orbit`,
`thm:pencil-d-open-ear-three` and `thm:pencil-d-open-ear-four`): if `v` is an
interior body
of the ear, `u ∉ V₁`, and `e₀` links no two bodies of `V₁` in `G`, then `G[V₁]` is a subgraph of
`G.splitOff v u w e₀`, and is its subgraph induced on `V₁`. -/
theorem induce_splitOff_ear {G : Graph α β} {V₁ : Set α} {k : ℕ} {x : Fin k → α}
    (hcover : V(G) = V₁ ∪ Set.range x) (hxV₁ : ∀ i, x i ∉ V₁)
    {v u w : α} {e₀ : β} (hv : v ∈ Set.range x) (hu : u ∉ V₁)
    (he₀ : ∀ y y', G.IsLink e₀ y y' → y ∉ V₁ ∨ y' ∉ V₁) :
    G.induce V₁ ≤ G.splitOff v u w e₀ ∧ (G.splitOff v u w e₀).induce V₁ = G.induce V₁ := by
  have hvV : v ∉ V₁ := by obtain ⟨i, rfl⟩ := hv; exact hxV₁ i
  refine ⟨⟨fun y hy => ⟨hcover ▸ Or.inl hy, fun h => hvV (h ▸ hy)⟩, ?_⟩, ?_⟩
  · rintro f y y' ⟨hf, hy, hy'⟩
    refine Or.inl ⟨?_, hf, fun h => hvV (h ▸ hy), fun h => hvV (h ▸ hy')⟩
    rintro rfl
    rcases he₀ y y' hf with h | h
    exacts [h hy, h hy']
  · refine Graph.ext rfl fun f y y' => ?_
    simp only [Graph.induce_isLink, Graph.splitOff_isLink]
    constructor
    · rintro ⟨⟨hne, hf, -, -⟩ | ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩, hy, hy'⟩
      · exact ⟨hf, hy, hy'⟩
      · exact absurd hy hu
      · exact absurd hy' hu
    · rintro ⟨hf, hy, hy'⟩
      refine ⟨Or.inl ⟨?_, hf, fun h => hvV (h ▸ hy), fun h => hvV (h ▸ hy')⟩, hy, hy'⟩
      rintro rfl
      rcases he₀ y y' hf with h | h
      exacts [h hy, h hy']

end CombinatorialRigidity.Molecular
