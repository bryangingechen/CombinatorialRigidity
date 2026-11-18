/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Ear

/-!
# The closed neighbourhoods of a cycle

On a cycle `a − x 0 − ⋯ − x (k − 1) − b − a` the closed neighbourhoods of the ends of the edge `ab`
have at most three members (`Graph.closedNbhd_cycle_subset`, a step of `thm:pencil-d-cycle`,
`sec:main-component-chain`); `Grade/Chain.lean` uses it. The cycle is given as an edge `f` from `a`
to `b` and the path `a − x 0 − ⋯ − x (k − 1) − b`, an open ear on `{a, b}` as in
`MainComponent/Ear.lean`: its interior bodies `x : Fin k → α`, the sequence `pathVertex a x b` of
its bodies, and its `k + 1` edges `e i`, linking consecutive members (`hpath`).

## Main results

* `Graph.closedNbhd_cycle_subset`: the closed neighbourhoods of the ends of the edge `ab` of a
  cycle.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## A cycle -/

/-- **The closed neighbourhoods of the ends of the edge `ab` of a cycle** (a step of
`thm:pencil-d-cycle`): on the cycle `a − x 0 − ⋯ − x (k − 1) − b − a`, `k ≥ 1`, the closed
neighbourhood of `a` lies in `{a, b, x 0}`, and that of `b` in `{b, a, x (k − 1)}`. -/
theorem _root_.Graph.closedNbhd_cycle_subset {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b : α}
    {e : Fin (k + 1) → β} {f : β} (hk : 1 ≤ k) (hinj : Function.Injective x)
    (hxa : ∀ i, x i ≠ a) (hxb : ∀ i, x i ≠ b) (hab : a ≠ b) (hf : G.IsLink f a b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (honly : ∀ g u w, G.IsLink g u w → (∀ i, g ≠ e i) → g = f) :
    G.closedNbhd a ⊆ {a, b, x ⟨0, (by omega)⟩} ∧
      G.closedNbhd b ⊆ {b, a, x ⟨k - 1, (by omega)⟩} := by
  have hpv := pathVertex_injective hinj hxa hxb hab
  constructor
  · rintro w (rfl | ⟨g, hg⟩)
    · exact Or.inl rfl
    by_cases hge : ∃ i, g = e i
    · obtain ⟨i, rfl⟩ := hge
      rcases hg.eq_and_eq_or_eq_and_eq (hpath i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : i.castSucc = 0 := hpv (by rw [← h1, pathVertex_zero])
        have hi : i = 0 := Fin.castSucc_eq_zero_iff.mp this
        subst hi
        right; right
        rw [h2]
        exact pathVertex_eq_of_val_eq_succ a x b (by simp)
      · have : i.succ = 0 := hpv (by rw [← h1, pathVertex_zero])
        exact absurd this (Fin.succ_ne_zero i)
    · have hgf := honly g _ _ hg (fun i h => hge ⟨i, h⟩)
      subst hgf
      rcases hg.eq_and_eq_or_eq_and_eq hf with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inl h2)
      · exact absurd h1 hab
  · rintro w (rfl | ⟨g, hg⟩)
    · exact Or.inl rfl
    by_cases hge : ∃ i, g = e i
    · obtain ⟨i, rfl⟩ := hge
      rcases hg.eq_and_eq_or_eq_and_eq (hpath i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : i.castSucc = Fin.last (k + 1) := hpv (by rw [← h1, pathVertex_last])
        exact absurd (congrArg Fin.val this) (by simp; omega)
      · have : i.succ = Fin.last (k + 1) := hpv (by rw [← h1, pathVertex_last])
        have hi : i.val = k := by
          have := congrArg Fin.val this
          simp only [Fin.val_succ, Fin.val_last] at this
          omega
        right; right
        rw [h2]
        exact pathVertex_eq_of_val_eq_succ a x b (by simp; omega)
    · have hgf := honly g _ _ hg (fun i h => hge ⟨i, h⟩)
      subst hgf
      rcases hg.eq_and_eq_or_eq_and_eq hf with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1.symm hab
      · exact Or.inr (Or.inl h2)

end CombinatorialRigidity.Molecular
