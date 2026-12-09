/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Upstream candidates: the cardinality of a disjoint union, and of a set by fibres

`Mathlib.Data.Set.Card.Arithmetic` proves `Set.ncard_iUnion_of_finite` (the `Finite ι` version,
right-hand side a `finsum`) and `Set.ncard_iUnion_le_of_fintype` (the unconditional inequality for
`Fintype ι`, right-hand side a `Finset.sum`), but not the equality member of the `Fintype ι` /
`Finset.sum` family. This project's disjoint-forest-packing counting arguments repeatedly chain
`Set.ncard_iUnion_of_finite` with `finsum_eq_sum_of_fintype` to get from a `finsum` back to a
`Finset.sum` over a concrete `Fin n` index — `Set.ncard_iUnion_of_fintype` below fuses the two into
one lemma.

It also proves `Set.Finite.ncard_biUnion`, but not its case at the fibres of a map,
`Set.Finite.ncard_eq_finsum_ncard_image` below: `|s|` is the sum of `|{a ∈ s | f a = b}|` over the
values `b` of `f` on `s`. `Finset.card_eq_sum_card_image` is the statement for a `Finset`, and
`Setoid.IsPartition.ncard_eq_finsum` the one for a partition given as a set of sets. The project
counts the vertices of a graph by the parts of a labeling with it (`Molecular/Induction/`).

Mirror path: `Mathlib/Data/Set/Card/Arithmetic.lean`. Promotion to mathlib is a copy-paste into the
upstream file, directly below `Set.ncard_iUnion_of_finite`.
-/

@[expose] public section

namespace Set

variable {α ι : Type*}

/-- **Disjoint-family cardinality fusion (`Fintype` index).** For a `Fintype`-indexed family `s` of
pairwise disjoint finite sets, the cardinality of the union is the `Finset.sum` of the individual
cardinalities. Companion to `Set.ncard_iUnion_of_finite` (the `Finite ι` version, `finsum` on the
right) and to `Set.ncard_iUnion_le_of_fintype` (the unconditional inequality); this is the missing
equality member of that family, collapsing the `Set.ncard_iUnion_of_finite` +
`finsum_eq_sum_of_fintype` two-step rewrite. -/
theorem ncard_iUnion_of_fintype [Fintype ι] {s : ι → Set α} (hs : ∀ i, (s i).Finite)
    (h : Pairwise (Function.onFun Disjoint s)) : (⋃ i, s i).ncard = ∑ i, (s i).ncard := by
  rw [ncard_iUnion_of_finite hs h, finsum_eq_sum_of_fintype]

/-- **A finite set counted by the fibres of a map.** For a finite set `s` and a map `f`, the
cardinality of `s` is the `finsum`, over the values `i` of `f` on `s`, of the cardinalities of the
fibres `{a ∈ s | f a = i}`. The `Set.ncard` companion of `Finset.card_eq_sum_card_image`: the fibres
are pairwise disjoint with union `s`, so it is `Set.Finite.ncard_biUnion` at them. -/
theorem Finite.ncard_eq_finsum_ncard_image {s : Set α} (hs : s.Finite) (f : α → ι) :
    s.ncard = ∑ᶠ i ∈ f '' s, {a ∈ s | f a = i}.ncard := by
  rw [← (hs.image f).ncard_biUnion (s := fun i => {a ∈ s | f a = i})
    (fun i _ => hs.subset fun a ha => ha.1)
    fun i _ j _ hij => disjoint_left.mpr fun a ha ha' => hij (ha.2.symm.trans ha'.2)]
  congr 1
  ext a
  simpa using fun ha => ⟨a, ha, rfl⟩

end Set
