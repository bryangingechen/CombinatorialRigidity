/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Lift
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Witness

/-!
# Which multigraphs have a nondegenerate pencil realization

`thm:pencil-nondegenerate-characterization` of `blueprint/src/chapter/pencil-nondegenerate.tex`:
over an infinite field, a finite multigraph without loops has a nondegenerate pencil realization
exactly when it satisfies the two hub conditions (`Graph.PencilHubConditions`, `Motive.lean`): every
closed hub-neighbourhood has at most three members, and no triangle contains two hubs. The same
conditions characterize it in every dimension `d ≥ 3` (`lem:pencil-nondegenerate-dimensions`).

By the chart of `EveryDimension/Lift.lean`, the nondegenerate realizations are the points of the
Zariski-open set `steerSet`, so it is enough to satisfy each of its conditions at some parameters.
There all vectors are standard basis vectors, up to scalars, and what remains is a choice of indices
in `Fin 4` (`Graph.IsPencilIndexing`).

By the same choices, the points at a body and at two of its neighbours are independent at a general
nondegenerate realization (`lem:pencil-path-independent`), so such a realization restricts to every
subgraph (`lem:pencil-nondegenerate-restrict`).

## Main results

* `Graph.exists_isPencilIndexing_pair`: the indices at the two ends of an edge.
* `Graph.exists_isPencilIndexing_triple`: the indices at a body that is not a hub and its two
  neighbours.
* `pencilNondegFeasible_iff`: the characterization in dimension three.
* `gradedPencilNondegFeasible_iff_hub_conditions`: the characterization in every dimension. The
  necessity is `GradedPencilNondegFeasible.hub_conditions` (`Nondegenerate.lean`), and the
  sufficiency embeds a realization in dimension three.
* `gradedPencilNondegFeasible_iff`: nondegeneracy-feasibility does not depend on the dimension.
* `holdsGenerally_linearIndepOn_path`: at a general nondegenerate realization the points of every
  path of two edges are independent. The indices are `Graph.exists_isPencilIndexing_path`.
* `exists_isNondegPencilRealization_forall_restrict`: some nondegenerate realization restricts to a
  nondegenerate one of every subgraph.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## The choice of indices -/

/-- **An index map for the points of `S`** (a step of `thm:pencil-nondegenerate-characterization`):
`f w` is the index of the normal of a hub `w`, and `t v` that of the point of `v`. The points of `S`
have different indices, and at each `v ∈ S` the hubs of `N_{≥3}[v]` have different indices, none of
them `t v`. -/
def _root_.Graph.IsPencilIndexing (G : Graph α β) (S : Set α) (f t : α → Fin 4) : Prop :=
  Set.InjOn t S ∧ ∀ v ∈ S, Set.InjOn f (G.closedHubNbhd v) ∧ ∀ w ∈ G.closedHubNbhd v, f w ≠ t v

/-- **A 2-colouring of a set of at most two members** (a step of
`thm:pencil-nondegenerate-characterization`): the one that gives a member `x` alone the colour `p`
is injective. -/
private theorem injOn_ite_of_ncard_le_two [Finite α] [DecidableEq α] {E : Set α} {x : α}
    (hE : E.ncard ≤ 2) (hx : x ∈ E) {p q : Fin 4} (hpq : p ≠ q) :
    Set.InjOn (fun w => if w = x then p else q) E := by
  intro y hy z hz hyz
  by_contra hne
  by_cases hyx : y = x
  · have hzx : z ≠ x := fun h => hne (hyx.trans h.symm)
    simp [hyx, hzx, hpq] at hyz
  by_cases hzx : z = x
  · simp [hyx, hzx, hpq.symm] at hyz
  have h3 : ({x, y, z} : Set α).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨x, y, z, Ne.symm hyx, Ne.symm hzx, hne, rfl⟩
  have := Set.ncard_le_ncard (show ({x, y, z} : Set α) ⊆ E by
    rintro w (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)
  omega

/-- **Two sets of at most two members have a common 2-colouring** (a step of
`thm:pencil-nondegenerate-characterization`): for `p ≠ q`, some `g` with values in `{p, q}` is
injective on both. If they share a member, it alone gets `p`. -/
private theorem exists_injOn_injOn_pair [Finite α] {C D : Set α} (hC : C.ncard ≤ 2)
    (hD : D.ncard ≤ 2) {p q : Fin 4} (hpq : p ≠ q) :
    ∃ g : α → Fin 4, (∀ w, g w = p ∨ g w = q) ∧ Set.InjOn g C ∧ Set.InjOn g D := by
  classical
  by_cases hCD : ∃ x, x ∈ C ∧ x ∈ D
  · obtain ⟨x, hxC, hxD⟩ := hCD
    exact ⟨_, fun w => by by_cases h : w = x <;> simp [h], injOn_ite_of_ncard_le_two hC hxC hpq,
      injOn_ite_of_ncard_le_two hD hxD hpq⟩
  push Not at hCD
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rcases D.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨fun _ => p, fun _ => Or.inl rfl, Set.injOn_empty _, Set.injOn_empty _⟩
    · exact ⟨_, fun w => by by_cases h : w = y <;> simp [h], Set.injOn_empty _,
        injOn_ite_of_ncard_le_two hD hy hpq⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨_, fun w => by by_cases h : w = x <;> simp [h], injOn_ite_of_ncard_le_two hC hx hpq,
      Set.injOn_empty _⟩
  refine ⟨fun w => if w = x ∨ w = y then p else q, fun w => by
    by_cases h : w = x ∨ w = y <;> simp [h],
    (injOn_ite_of_ncard_le_two hC hx hpq).congr fun w hw => ?_,
    (injOn_ite_of_ncard_le_two hD hy hpq).congr fun w hw => ?_⟩
  · have : w ≠ y := fun h => hCD w hw (h ▸ hy)
    simp [this]
  · have : w ≠ x := fun h => hCD x hx (h ▸ hw)
    simp [this]

/-- **The hubs among the neighbours of a body that is not a hub** (a step of
`thm:pencil-nondegenerate-characterization`): there are at most two, as the body is not among
them. -/
private theorem ncard_closedHubNbhd_le_two [Finite α] [Finite β] {G : Graph α β} {v : α}
    (hv : ¬ G.PencilHub v) : (G.closedHubNbhd v).ncard ≤ 2 := by
  have hss : G.closedHubNbhd v ⊂ G.closedNbhd v :=
    ⟨fun w hw => hw.2, fun h => hv (h (Or.inl rfl)).1⟩
  have := Set.ncard_lt_ncard hss (Set.toFinite _)
  have := ncard_closedNbhd_le_three_of_not_pencilHub hv
  omega

/-- **The indices at one body** (a step of `thm:pencil-nondegenerate-characterization`). -/
theorem _root_.Graph.exists_isPencilIndexing_singleton [Finite α] {G : Graph α β} {v : α}
    (hv : (G.closedHubNbhd v).ncard ≤ 3) : ∃ f t, G.IsPencilIndexing {v} f t := by
  obtain ⟨f, hf, hinj⟩ := (Set.toFinite (G.closedHubNbhd v)).exists_injOn_of_encard_le
    (t := ({0, 1, 2} : Set (Fin 4))) (by
      rw [← (Set.toFinite (G.closedHubNbhd v)).cast_ncard_eq,
        ← (Set.toFinite ({0, 1, 2} : Set (Fin 4))).cast_ncard_eq,
        show ({0, 1, 2} : Set (Fin 4)).ncard = 3 from
          Set.ncard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩]
      exact_mod_cast hv)
  refine ⟨f, fun _ => 3, Set.injOn_singleton _ _, ?_⟩
  rintro _ rfl
  refine ⟨hinj, fun w hw => ?_⟩
  have h : f w = 0 ∨ f w = 1 ∨ f w = 2 := by simpa using hf hw
  rcases h with h | h | h <;> simp [h]

/-- **The indices at the two ends of an edge** (a step of
`thm:pencil-nondegenerate-characterization`, condition (i)). The two closed hub-neighbourhoods have
at most four members together, which get different indices. If no two different indices are left for
the two points, both sets have three members and the same indices, so they are equal, and their
members form a triangle with two hubs. -/
theorem _root_.Graph.exists_isPencilIndexing_pair [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions)
    {e : β} {u v : α} (he : G.IsLink e u v) : ∃ f t, G.IsPencilIndexing {u, v} f t := by
  classical
  obtain ⟨hA, hB⟩ := hG
  have huv : u ≠ v := he.ne
  set A := G.closedHubNbhd u with hAdef
  set B := G.closedHubNbhd v with hBdef
  have hu3 : A.ncard ≤ 3 := hA u
  have hv3 : B.ncard ≤ 3 := hA v
  have hcard := Set.ncard_union_add_ncard_inter A B
  have hu2 : ¬ G.PencilHub u → A.ncard ≤ 2 := ncard_closedHubNbhd_le_two
  have hv2 : ¬ G.PencilHub v → B.ncard ≤ 2 := ncard_closedHubNbhd_le_two
  have huAB : G.PencilHub u → u ∈ A ∩ B :=
    fun h => ⟨⟨h, Or.inl rfl⟩, ⟨h, Or.inr ⟨e, he.symm⟩⟩⟩
  have hvAB : G.PencilHub v → v ∈ A ∩ B :=
    fun h => ⟨⟨h, Or.inr ⟨e, he⟩⟩, ⟨h, Or.inl rfl⟩⟩
  have h4 : (A ∪ B).ncard ≤ 4 := by
    by_cases hu : G.PencilHub u <;> by_cases hv : G.PencilHub v
    · have := Set.ncard_le_ncard (show ({u, v} : Set α) ⊆ A ∩ B by
        rintro w (rfl | rfl)
        exacts [huAB hu, hvAB hv]) (Set.toFinite _)
      rw [Set.ncard_pair huv] at this
      omega
    · have := (Set.ncard_pos (Set.toFinite _)).2 ⟨u, huAB hu⟩
      have := hv2 hv
      omega
    · have := (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hvAB hv⟩
      have := hu2 hu
      omega
    · have := hu2 hu
      have := hv2 hv
      omega
  obtain ⟨f, -, hinj⟩ := (Set.toFinite (A ∪ B)).exists_injOn_of_encard_le
    (t := (Set.univ : Set (Fin 4))) (by
      rw [← (Set.toFinite (A ∪ B)).cast_ncard_eq, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
      exact_mod_cast h4)
  have hfA : Set.InjOn f A := hinj.mono Set.subset_union_left
  have hfB : Set.InjOn f B := hinj.mono Set.subset_union_right
  -- Two different indices, one for each point.
  obtain ⟨j, k, hjk, hj, hk⟩ : ∃ j k : Fin 4, j ≠ k ∧ j ∉ f '' A ∧ k ∉ f '' B := by
    by_contra hcon
    push Not at hcon
    have hmiss : ∀ E : Set α, E.ncard ≤ 3 → ∃ j, j ∉ f '' E := by
      intro E hE
      by_contra h
      push Not at h
      have h1 := Set.ncard_image_le (f := f) (Set.toFinite E)
      rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] at h1
      omega
    obtain ⟨j, hj⟩ := hmiss A hu3
    obtain ⟨k, hk⟩ := hmiss B hv3
    have hjk : j = k := by
      by_contra h
      exact hk (hcon j k h hj)
    subst hjk
    have hAi : f '' A = {j}ᶜ := by
      ext i
      refine ⟨fun hi h => hj (h ▸ hi), fun hi => ?_⟩
      by_contra h
      exact hk (hcon i j hi h)
    have hBi : f '' B = {j}ᶜ := by
      ext i
      exact ⟨fun hi h => hk (h ▸ hi), fun hi => hcon j i (Ne.symm hi) hj⟩
    have hAB : A = B := (hinj.image_eq_image_iff Set.subset_union_left
      Set.subset_union_right).1 (hAi.trans hBi.symm)
    have hA3 : A.ncard = 3 := by
      rw [← hfA.ncard_image, hAi, Set.ncard_compl, Set.ncard_singleton,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hu : G.PencilHub u := by
      by_contra h
      have := hu2 h
      omega
    have hv : G.PencilHub v := by
      by_contra h
      have := hv2 h
      rw [← hAB] at this
      omega
    -- A third member of the common set, and the triangle.
    obtain ⟨x, hxA, hx⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show ({u, v} : Set α).ncard < A.ncard by rw [Set.ncard_pair huv, hA3]; omega)
    have hxu : x ≠ u := fun h => hx (Or.inl h)
    have hxv : x ≠ v := fun h => hx (Or.inr h)
    obtain ⟨e₁, h₁⟩ := hxA.2.resolve_left hxu
    obtain ⟨e₃, h₃⟩ := (hAB ▸ hxA : x ∈ B).2.resolve_left hxv
    exact hB e₁ e e₃ x u v hxu huv hxv h₁.symm he h₃ hu hv
  refine ⟨f, fun w => if w = u then j else k, ?_, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · simp [huv.symm, hjk] at hxy
    · simp [huv.symm, hjk.symm] at hxy
    · rfl
  · rintro x (rfl | rfl)
    · exact ⟨hfA, fun w hw h => hj ⟨w, hw, by simpa using h⟩⟩
    · exact ⟨hfB, fun w hw h => hk ⟨w, hw, by simpa [huv.symm] using h⟩⟩

/-- **A neighbour of a body that is not a hub, itself not a hub** (a step of
`thm:pencil-nondegenerate-characterization`): it has at most one hub among its neighbours, as it has
at most two neighbours. -/
private theorem ncard_closedHubNbhd_le_one [Finite α] [Finite β] {G : Graph α β} [G.Loopless]
    {v c : α} {e : β} (he : G.IsLink e v c) (hv : ¬ G.PencilHub v) (hc : ¬ G.PencilHub c) :
    (G.closedHubNbhd c).ncard ≤ 1 := by
  have hsub : G.closedHubNbhd c ⊆ G.closedNbhd c \ {v, c} := by
    rintro w hw
    refine ⟨hw.2, ?_⟩
    rintro (rfl | rfl)
    exacts [hv hw.1, hc hw.1]
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (show ({v, c} : Set α) ⊆ G.closedNbhd c by
    rintro w (rfl | rfl)
    exacts [Or.inr ⟨e, he.symm⟩, Or.inl rfl]) (Set.toFinite _)
  rw [Set.ncard_pair he.ne] at h2
  have := ncard_closedNbhd_le_three_of_not_pencilHub hc
  omega

/-- Three different values make a map injective on `{v, a, b}`. -/
private theorem injOn_triple {t : α → Fin 4} {v a b : α} (h1 : t v ≠ t a) (h2 : t v ≠ t b)
    (h3 : t a ≠ t b) : Set.InjOn t {v, a, b} := by
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
  exacts [rfl, absurd hxy h1, absurd hxy h2, absurd hxy.symm h1, rfl, absurd hxy h3,
    absurd hxy.symm h2, absurd hxy.symm h3, rfl]

/-- **The indices at a body that is not a hub, with one hub among its two neighbours** (a step of
`thm:pencil-nondegenerate-characterization`): the hub `c` has the index `0` and its point `1`, and
the points of `v` and of the other neighbour `d` share `2` and `3`, the one of `d` avoiding the only
hub that `d` can have near it. -/
private theorem exists_isPencilIndexing_triple_of_hub [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] {v c d : α} {ec ed : β} (hA : (G.closedHubNbhd c).ncard ≤ 3)
    (hv : ¬ G.PencilHub v) (hc : G.IsLink ec v c) (hd : G.IsLink ed v d) (hcd : c ≠ d)
    (hAv : ∀ w ∈ G.closedHubNbhd v, w = c ∨ w = d) (hhc : G.PencilHub c)
    (hhd : ¬ G.PencilHub d) : ∃ f t, G.IsPencilIndexing {v, c, d} f t := by
  classical
  have hcA : c ∈ G.closedHubNbhd c := ⟨hhc, Or.inl rfl⟩
  have h2 : (G.closedHubNbhd c \ {c}).ncard ≤ 2 := by
    have := Set.ncard_sdiff_singleton_add_one hcA (Set.toFinite _)
    have := hA
    omega
  obtain ⟨g, hg, hginj, -⟩ := exists_injOn_injOn_pair h2 h2 (p := 2) (q := 3) (by decide)
  set f : α → Fin 4 := fun w => if w = c then 0 else g w with hf
  obtain ⟨j, k, hjk, hj, hk, hjd⟩ : ∃ j k : Fin 4, j ≠ k ∧ (j = 2 ∨ j = 3) ∧ (k = 2 ∨ k = 3) ∧
      ∀ w ∈ G.closedHubNbhd d, f w ≠ j := by
    have hsub := (Set.ncard_le_one (Set.toFinite _)).1 (ncard_closedHubNbhd_le_one hd hv hhd)
    by_cases h : ∃ w ∈ G.closedHubNbhd d, f w = 2
    · obtain ⟨w, hw, hw2⟩ := h
      refine ⟨3, 2, by decide, Or.inr rfl, Or.inl rfl, fun x hx => ?_⟩
      rw [hsub x hx w hw, hw2]
      decide
    · push Not at h
      exact ⟨2, 3, by decide, Or.inl rfl, Or.inr rfl, h⟩
  refine ⟨f, fun w => if w = c then 1 else if w = d then j else k, ?_, ?_⟩
  · have h1 : (1 : Fin 4) ≠ j ∧ (1 : Fin 4) ≠ k := by
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> decide
    exact injOn_triple (by simpa [hc.ne, hd.ne] using h1.2.symm)
      (by simpa [hc.ne, hd.ne, hcd.symm] using hjk.symm) (by simpa [hcd.symm] using h1.1)
  · rintro x (rfl | rfl | rfl)
    · refine ⟨fun y hy z hz _ => ?_, fun w hw => ?_⟩
      · rw [(hAv y hy).resolve_right fun h => hhd (h ▸ hy.1),
          (hAv z hz).resolve_right fun h => hhd (h ▸ hz.1)]
      · rw [(hAv w hw).resolve_right fun h => hhd (h ▸ hw.1)]
        rcases hk with rfl | rfl <;> simp [hf, hc.ne, hd.ne]
    · refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · by_cases h1 : y = x <;> by_cases h2 : z = x
        · rw [h1, h2]
        · rcases hg z with h | h <;> simp [hf, h1, h2, h] at hyz
        · rcases hg y with h | h <;> simp [hf, h1, h2, h] at hyz
        · exact hginj ⟨hy, h1⟩ ⟨hz, h2⟩ (by simpa [hf, h1, h2] using hyz)
      · by_cases h1 : w = x
        · simp [hf, h1]
        · rcases hg w with h | h <;> simp [hf, h1, h]
    · refine ⟨fun y hy z hz _ => (Set.ncard_le_one (Set.toFinite _)).1
          (ncard_closedHubNbhd_le_one hd hv hhd) y hy z hz, fun w hw => ?_⟩
      simpa [hcd.symm] using hjd w hw

/-- **The indices at a body with two neighbours that is not a hub** (a step of
`thm:pencil-nondegenerate-characterization`, condition (iii)). If the neighbours `a` and `b` are
both hubs, they are not adjacent, as no triangle has two hubs; they get the indices `0` and `1`, and
the other members of their closed hub-neighbourhoods get `2` and `3`
(`exists_injOn_injOn_pair`). If one of them is no hub, its closed hub-neighbourhood has at most one
member. -/
theorem _root_.Graph.exists_isPencilIndexing_triple [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions)
    {v a b : α} {ea eb : β} (hv : ¬ G.PencilHub v) (ha : G.IsLink ea v a) (hb : G.IsLink eb v b)
    (hab : a ≠ b) (hN : G.closedNbhd v = {v, a, b}) :
    ∃ f t, G.IsPencilIndexing {v, a, b} f t := by
  classical
  obtain ⟨hA, hB⟩ := hG
  have hva : v ≠ a := ha.ne
  have hvb : v ≠ b := hb.ne
  have hAv : ∀ w ∈ G.closedHubNbhd v, w = a ∨ w = b := by
    intro w hw
    have : w ∈ ({v, a, b} : Set α) := hN ▸ hw.2
    rcases this with rfl | h
    · exact absurd hw.1 hv
    · exact h
  by_cases hha : G.PencilHub a <;> by_cases hhb : G.PencilHub b
  · -- Both are hubs, so they are not adjacent.
    have hnadj : ∀ e, ¬ G.IsLink e a b := fun e he =>
      hB ea e eb v a b hva hab hvb ha he hb.symm hha hhb
    have hbA : b ∉ G.closedHubNbhd a := fun h => by
      rcases h.2 with h | ⟨e, he⟩
      exacts [hab h.symm, hnadj e he]
    have haB : a ∉ G.closedHubNbhd b := fun h => by
      rcases h.2 with h | ⟨e, he⟩
      exacts [hab h, hnadj e he.symm]
    have h2 : ∀ {c}, G.PencilHub c → (G.closedHubNbhd c \ {c}).ncard ≤ 2 := by
      intro c hc
      have := Set.ncard_sdiff_singleton_add_one
        (show c ∈ G.closedHubNbhd c from ⟨hc, Or.inl rfl⟩) (Set.toFinite _)
      have := hA c
      omega
    obtain ⟨g, hg, hga, hgb⟩ :=
      exists_injOn_injOn_pair (h2 hha) (h2 hhb) (p := 2) (q := 3) (by decide)
    set f : α → Fin 4 := fun w => if w = a then 0 else if w = b then 1 else g w with hf
    have hfa : f a = 0 := by simp [hf]
    have hfb : f b = 1 := by simp [hf, hab.symm]
    have hfg : ∀ w, w ≠ a → w ≠ b → f w = g w := fun w h1 h2 => by simp [hf, h1, h2]
    refine ⟨f, fun w => if w = a then 1 else if w = b then 0 else 2,
      injOn_triple (by simp [hva, hvb]) (by simp [hva, hvb, hab.symm]) (by simp [hab.symm]), ?_⟩
    rintro x (rfl | rfl | rfl)
    · refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · rcases hAv y hy with rfl | rfl <;> rcases hAv z hz with rfl | rfl <;>
          simp_all
      · rcases hAv w hw with rfl | rfl <;> simp [hva, hvb, hfa, hfb]
    · have hb' : ∀ {w}, w ∈ G.closedHubNbhd x → w ≠ b := fun hw h => hbA (h ▸ hw)
      refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · by_cases h1 : y = x <;> by_cases h2 : z = x
        · rw [h1, h2]
        · rw [h1, hfa, hfg z h2 (hb' hz)] at hyz
          rcases hg z with h | h <;> simp [h] at hyz
        · rw [h2, hfa, hfg y h1 (hb' hy)] at hyz
          rcases hg y with h | h <;> simp [h] at hyz
        · rw [hfg y h1 (hb' hy), hfg z h2 (hb' hz)] at hyz
          exact hga ⟨hy, h1⟩ ⟨hz, h2⟩ hyz
      · by_cases h1 : w = x
        · simp [h1, hfa]
        · rw [hfg w h1 (hb' hw)]
          rcases hg w with h | h <;> simp [h]
    · have ha' : ∀ {w}, w ∈ G.closedHubNbhd x → w ≠ a := fun hw h => haB (h ▸ hw)
      refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · by_cases h1 : y = x <;> by_cases h2 : z = x
        · rw [h1, h2]
        · rw [h1, hfb, hfg z (ha' hz) h2] at hyz
          rcases hg z with h | h <;> simp [h] at hyz
        · rw [h2, hfb, hfg y (ha' hy) h1] at hyz
          rcases hg y with h | h <;> simp [h] at hyz
        · rw [hfg y (ha' hy) h1, hfg z (ha' hz) h2] at hyz
          exact hgb ⟨hy, h1⟩ ⟨hz, h2⟩ hyz
      · by_cases h1 : w = x
        · simp [h1, hfb, hab.symm]
        · rw [hfg w (ha' hw) h1]
          rcases hg w with h | h <;> simp [h, hab.symm]
  · exact exists_isPencilIndexing_triple_of_hub (hA a) hv ha hb hab hAv hha hhb
  · obtain ⟨f, t, h⟩ := exists_isPencilIndexing_triple_of_hub (hA b) hv hb ha hab.symm
      (fun w hw => (hAv w hw).symm) hhb hha
    rw [Set.pair_comm b a] at h
    exact ⟨f, t, h⟩
  · -- Neither is a hub: one index for every hub.
    refine ⟨fun _ => 0, fun w => if w = a then 1 else if w = b then 2 else 3,
      injOn_triple (by simp [hva, hvb]) (by simp [hva, hvb, hab.symm]) (by simp [hab.symm]), ?_⟩
    rintro x (rfl | rfl | rfl)
    · refine ⟨fun y hy _ _ _ => ?_, fun w hw => ?_⟩
      · rcases hAv y hy with rfl | rfl
        exacts [absurd hy.1 hha, absurd hy.1 hhb]
      · rcases hAv w hw with rfl | rfl
        exacts [absurd hw.1 hha, absurd hw.1 hhb]
    · exact ⟨fun y hy z hz _ => (Set.ncard_le_one (Set.toFinite _)).1
        (ncard_closedHubNbhd_le_one ha hv hha) y hy z hz, fun w _ => by simp⟩
    · exact ⟨fun y hy z hz _ => (Set.ncard_le_one (Set.toFinite _)).1
        (ncard_closedHubNbhd_le_one hb hv hhb) y hy z hz, fun w _ => by simp [hab.symm]⟩

/-- **The hubs near a neighbour of a hub** (a step of `lem:pencil-path-independent`): if the hub `v`
is adjacent to `c`, at most one hub of the closed neighbourhood of `c` is neither `v` nor `c`. If
`c` is a hub, it and `v` are two of at most three; otherwise `c` has at most two neighbours. -/
private theorem ncard_closedHubNbhd_sdiff_le_one [Finite α] [Finite β] {G : Graph α β} [G.Loopless]
    {v c : α} {e : β} (hc3 : (G.closedHubNbhd c).ncard ≤ 3) (he : G.IsLink e v c)
    (hv : G.PencilHub v) : (G.closedHubNbhd c \ {v, c}).ncard ≤ 1 := by
  by_cases hc : G.PencilHub c
  · have h := Set.ncard_sdiff_add_ncard_of_subset
      (show ({v, c} : Set α) ⊆ G.closedHubNbhd c by
        rintro w (rfl | rfl)
        exacts [⟨hv, Or.inr ⟨e, he.symm⟩⟩, ⟨hc, Or.inl rfl⟩]) (Set.toFinite _)
    rw [Set.ncard_pair he.ne] at h
    omega
  · have h := Set.ncard_sdiff_add_ncard_of_subset
      (show ({v, c} : Set α) ⊆ G.closedNbhd c by
        rintro w (rfl | rfl)
        exacts [Or.inr ⟨e, he.symm⟩, Or.inl rfl]) (Set.toFinite _)
    rw [Set.ncard_pair he.ne] at h
    have h1 := Set.ncard_le_ncard (show G.closedHubNbhd c \ {v, c} ⊆ G.closedNbhd c \ {v, c} from
      fun w hw => ⟨hw.1.2, hw.2⟩) (Set.toFinite _)
    have := ncard_closedNbhd_le_three_of_not_pencilHub hc
    omega

/-- **The indices at a hub and two of its neighbours** (a step of `lem:pencil-path-independent`):
the hub `v` has the index `0`. The at most two other hubs near `v` have `2` and `3`, with `3` at `a`
and `2` at `b` if these are hubs, and every other hub has `1`. A hub near `a`, other than `v` and
`a`, is not near `v`, as no triangle has two hubs, so its index is `1`, and there is at most one;
the same holds at `b`. This leaves `1` for the point of `v`, `2` for that of `a` and `3` for that of
`b`. -/
theorem _root_.Graph.exists_isPencilIndexing_path [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions)
    {v a b : α} {ea eb : β} (hv : G.PencilHub v) (ha : G.IsLink ea v a) (hb : G.IsLink eb v b)
    (hab : a ≠ b) : ∃ f t, G.IsPencilIndexing {v, a, b} f t := by
  classical
  obtain ⟨hA, hB⟩ := hG
  have hva : v ≠ a := ha.ne
  have hvb : v ≠ b := hb.ne
  have hAv2 : (G.closedHubNbhd v \ {v}).ncard ≤ 2 := by
    have := Set.ncard_sdiff_singleton_add_one
      (show v ∈ G.closedHubNbhd v from ⟨hv, Or.inl rfl⟩) (Set.toFinite _)
    have := hA v
    omega
  obtain ⟨g, hg, hginj, hga, hgb⟩ : ∃ g : α → Fin 4, (∀ w, g w = 2 ∨ g w = 3) ∧
      Set.InjOn g (G.closedHubNbhd v \ {v}) ∧ (G.PencilHub a → g a = 3) ∧
      (G.PencilHub b → g b = 2) := by
    by_cases hha : G.PencilHub a
    · exact ⟨fun w => if w = a then 3 else 2, fun w => by by_cases h : w = a <;> simp [h],
        injOn_ite_of_ncard_le_two hAv2 ⟨⟨hha, Or.inr ⟨ea, ha⟩⟩, hva.symm⟩ (by decide),
        fun _ => by simp, fun _ => by simp [hab.symm]⟩
    by_cases hhb : G.PencilHub b
    · exact ⟨fun w => if w = b then 2 else 3, fun w => by by_cases h : w = b <;> simp [h],
        injOn_ite_of_ncard_le_two hAv2 ⟨⟨hhb, Or.inr ⟨eb, hb⟩⟩, hvb.symm⟩ (by decide),
        fun h => absurd h hha, fun _ => by simp⟩
    · obtain ⟨g, hg, hginj, -⟩ :=
        exists_injOn_injOn_pair hAv2 hAv2 (p := 2) (q := 3) (by decide)
      exact ⟨g, hg, hginj, fun h => absurd h hha, fun h => absurd h hhb⟩
  set f : α → Fin 4 := fun w => if w = v then 0 else if w ∈ G.closedHubNbhd v then g w else 1
    with hf
  have hfv : f v = 0 := by simp [hf]
  have hfg : ∀ w ∈ G.closedHubNbhd v, w ≠ v → f w = g w := fun w hw h => by simp [hf, hw, h]
  -- The indices at a neighbour `c` of `v`: `0` at `v`, `p` at `c`, and `1` at the only other hub.
  have key : ∀ {c : α} {ec : β} {p : Fin 4}, G.IsLink ec v c → (G.PencilHub c → g c = p) →
      p ≠ 0 → p ≠ 1 → Set.InjOn f (G.closedHubNbhd c) ∧
        ∀ w ∈ G.closedHubNbhd c, f w = 0 ∨ f w = p ∨ f w = 1 := by
    intro c ec p hc hgc hp0 hp1
    have hval : ∀ w ∈ G.closedHubNbhd c, w = v ∨ (w = c ∧ f w = p) ∨ (w ∉ ({v, c} : Set α) ∧
        f w = 1) := by
      intro w hw
      by_cases hwv : w = v
      · exact Or.inl hwv
      by_cases hwc : w = c
      · subst hwc
        exact Or.inr (Or.inl ⟨rfl, by rw [hfg w ⟨hw.1, Or.inr ⟨ec, hc⟩⟩ hwv, hgc hw.1]⟩)
      -- a further hub near `c` is not adjacent to `v`
      have hnot : w ∉ G.closedHubNbhd v := fun h => by
        obtain ⟨e₁, h₁⟩ := hw.2.resolve_left hwc
        obtain ⟨e₂, h₂⟩ := h.2.resolve_left hwv
        exact hB ec e₂ e₁ c v w hc.ne.symm (Ne.symm hwv) (Ne.symm hwc) hc.symm h₂ h₁.symm hv hw.1
      exact Or.inr (Or.inr ⟨by simp [hwv, hwc], by simp [hf, hwv, hnot]⟩)
    have h1 := (Set.ncard_le_one (Set.toFinite _)).1 (ncard_closedHubNbhd_sdiff_le_one (hA c) hc hv)
    refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
    · rcases hval y hy with rfl | ⟨rfl, hy'⟩ | ⟨hyn, hy'⟩ <;>
        rcases hval z hz with rfl | ⟨rfl, hz'⟩ | ⟨hzn, hz'⟩
      · rfl
      · rw [hfv, hz'] at hyz; exact absurd hyz.symm hp0
      · rw [hfv, hz'] at hyz; exact absurd hyz (by decide)
      · rw [hfv, hy'] at hyz; exact absurd hyz hp0
      · rfl
      · rw [hy', hz'] at hyz; exact absurd hyz hp1
      · rw [hfv, hy'] at hyz; exact absurd hyz (by decide)
      · rw [hy', hz'] at hyz; exact absurd hyz.symm hp1
      · exact h1 y ⟨hy, hyn⟩ z ⟨hz, hzn⟩
    · rcases hval w hw with rfl | ⟨-, h⟩ | ⟨-, h⟩
      exacts [Or.inl hfv, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  obtain ⟨hia, hna⟩ := key ha hga (by decide) (by decide)
  obtain ⟨hib, hnb⟩ := key hb hgb (by decide) (by decide)
  refine ⟨f, fun w => if w = a then 2 else if w = b then 3 else 1, ?_, ?_⟩
  · exact injOn_triple (by simp [hva, hvb]) (by simp [hva, hvb, hab.symm]) (by simp [hab.symm])
  · rintro x (rfl | rfl | rfl)
    · refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · by_cases h1 : y = x <;> by_cases h2 : z = x
        · rw [h1, h2]
        · rw [h1, hfv, hfg z hz h2] at hyz
          rcases hg z with h | h <;> simp [h] at hyz
        · rw [h2, hfv, hfg y hy h1] at hyz
          rcases hg y with h | h <;> simp [h] at hyz
        · rw [hfg y hy h1, hfg z hz h2] at hyz
          exact hginj ⟨hy, h1⟩ ⟨hz, h2⟩ hyz
      · by_cases h1 : w = x
        · simp [h1, hfv, hva, hvb]
        · rw [hfg w hw h1]
          rcases hg w with h | h <;> simp [h, hva, hvb]
    · refine ⟨hia, fun w hw => ?_⟩
      rcases hna w hw with h | h | h <;> simp [h]
    · refine ⟨hib, fun w hw => ?_⟩
      rcases hnb w hw with h | h | h <;> simp [h, hab.symm]

/-! ## The parameters of an index map -/

/-- **The parameters of an index map** (a step of `thm:pencil-nondegenerate-characterization`): the
normal of a hub `w` is `e_{f w}`, and the auxiliary vectors are standard basis vectors chosen so
that at every `v ∈ S` the point is a nonzero multiple of `e_{t v}`. If moreover `S` is the closed
neighbourhood of a body `v₀` that is not a hub, the normal of `v₀` is nonzero. -/
theorem exists_steerPoint_eq_smul_pi_single {G : Graph α β}
    {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v))
    {S : Set α} {f t : α → Fin 4} (hft : G.IsPencilIndexing S f t) :
    ∃ s : α × Fin 7 × Fin 4 → K,
      (∀ w, G.PencilHub w → steerNormal hubSel nbrSel G s w = Pi.single (f w) 1) ∧
      (∀ v ∈ S, ∃ c : K, c ≠ 0 ∧ steerPoint hubSel s v = c • Pi.single (t v) 1) ∧
      ∀ v, ¬ G.PencilHub v → G.closedNbhd v = S → steerNormal hubSel nbrSel G s v ≠ 0 := by
  classical
  have hσ : ∀ v, ∃ σ : Fin 3 → Fin 4, v ∈ S → Function.Injective σ ∧ (∀ i, σ i ≠ t v) ∧
      ∀ i w, hubSel v i = some w → σ i = f w := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨σ, h⟩ := exists_injective_extension_of_isFin3SelectorOf (hHubSel v)
        (hft.2 v hv).2 (hft.2 v hv).1
      exact ⟨σ, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hv⟩
  choose σ hσ using hσ
  have hτ : ∀ v, ∃ τ : Fin 3 → Fin 4, ¬ G.PencilHub v → G.closedNbhd v = S →
      Function.Injective τ ∧ ∀ i w, nbrSel v i = some w → τ i = t w := by
    intro v
    by_cases hv : ¬ G.PencilHub v ∧ G.closedNbhd v = S
    · have hinj : Set.InjOn t (G.closedNbhd v) := hv.2 ▸ hft.1
      obtain ⟨d, hd⟩ : ∃ d, ∀ w ∈ G.closedNbhd v, t w ≠ d := by
        by_contra hcon
        push Not at hcon
        obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Fin 3, Function.Injective g := by
          choose x hx hxt using hcon
          choose i hi using fun d => (hNbrSel v hv.1).2.1 (x d) (hx d)
          refine ⟨i, fun d d' h => ?_⟩
          have h1 := hi d
          rw [h, hi d'] at h1
          rw [← hxt d, ← hxt d', Option.some_injective _ h1]
        simpa using Fintype.card_le_of_injective g hg
      obtain ⟨τ, h1, -, h3⟩ :=
        exists_injective_extension_of_isFin3SelectorOf (hNbrSel v hv.1) hd hinj
      exact ⟨τ, fun _ _ => ⟨h1, h3⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hv⟩
  choose τ hτ using hτ
  let seed : PencilSeed K α :=
    ⟨fun w => Pi.single (f w) 1, fun v i => Pi.single (σ v i) 1, fun v i => Pi.single (τ v i) 1⟩
  have hs : PencilSeed.ofGamma seed.toGamma = seed := seed.ofGamma_toGamma
  have hpt : ∀ v ∈ S, ∃ c : K, c ≠ 0 ∧
      pencilChartPoint seed hubSel v = c • Pi.single (t v) 1 := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := hσ v hv
    refine exists_smul_pencilChartPoint_of_hubSlotNormal_eq_pi_single h1 h2 fun i => ?_
    rcases h : hubSel v i with _ | w
    · simp [hubSlotNormal, h, seed]
    · simp [hubSlotNormal, h, seed, h3 i w h]
  refine ⟨seed.toGamma, fun w hw => ?_, fun v hv => ?_, fun v hv hvS => ?_⟩
  · rw [steerNormal, hs, pencilChartNormal_of_pencilHub _ _ _ hw]
  · rw [steerPoint, hs]
    exact hpt v hv
  · rw [steerNormal, hs]
    refine pencilChartNormal_ne_zero_of_not_pencilHub _ hv ?_
    rw [linearIndependent_nbrSlotPoint_iff]
    obtain ⟨h1, h3⟩ := hτ v hv hvS
    have hslot : ∀ i, ∃ c : Kˣ, nbrSlotPoint seed hubSel nbrSel v i =
        c • (Pi.single (τ v i) 1 : Fin 4 → K) := by
      intro i
      rcases h : nbrSel v i with _ | w
      · exact ⟨1, by simp [nbrSlotPoint, h, seed]⟩
      · obtain ⟨c, hc, hcw⟩ := hpt w (hvS ▸ (hNbrSel v hv).1 i w h)
        exact ⟨Units.mk0 c hc, by simp only [nbrSlotPoint, h, hcw, h3 i w h]; rfl⟩
    choose c hc using hslot
    rw [show nbrSlotPoint seed hubSel nbrSel v =
      c • fun i => (Pi.single (τ v i) 1 : Fin 4 → K) from funext hc]
    refine LinearIndependent.units_smul ?_ c
    simpa [Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun K (Fin 4)).linearIndependent.comp _ h1

/-- **The points of an index map are independent** (a step of
`thm:pencil-nondegenerate-characterization`): nonzero multiples of different standard basis
vectors. -/
private theorem linearIndepOn_of_eq_smul_pi_single {p : α → Fin 4 → K} {S : Set α}
    {t : α → Fin 4} (ht : Set.InjOn t S)
    (hp : ∀ v ∈ S, ∃ c : K, c ≠ 0 ∧ p v = c • Pi.single (t v) 1) : LinearIndepOn K p S := by
  choose c hc hpc using fun v : S => hp v v.2
  have h := (Pi.basisFun K (Fin 4)).linearIndependent.comp (fun v : S => t v) ht.injective
  have he : (fun v : S => p v) = (fun v => Units.mk0 (c v) (hc v)) •
      (Pi.basisFun K (Fin 4) ∘ fun v : S => t v) := by
    funext v
    simpa [Units.smul_def, Pi.basisFun_apply] using hpc v
  rw [LinearIndepOn, he]
  exact h.units_smul _

/-! ## The characterization -/

/-- **The closed neighbourhood of a body that is not a hub**: the body alone, or with one neighbour
or two. -/
private theorem closedNbhd_eq_of_not_pencilHub [Finite α] [Finite β] {G : Graph α β} {v : α}
    (hv : ¬ G.PencilHub v) :
    G.closedNbhd v = {v} ∨ (∃ a, G.Adj v a ∧ G.closedNbhd v = {v, a}) ∨
      ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ G.closedNbhd v = {v, a, b} := by
  have hins : G.closedNbhd v = insert v (G.closedNbhd v \ {v}) :=
    (Set.insert_sdiff_self_of_mem (Or.inl rfl)).symm
  have hlink : ∀ w ∈ G.closedNbhd v \ {v}, G.Adj v w := fun w hw => hw.1.resolve_left hw.2
  have h2 : (G.closedNbhd v \ {v}).ncard ≤ 2 := by
    have := Set.ncard_sdiff_singleton_add_one
      (show v ∈ G.closedNbhd v from Or.inl rfl) (Set.toFinite _)
    have := ncard_closedNbhd_le_three_of_not_pencilHub hv
    omega
  interval_cases h : (G.closedNbhd v \ {v}).ncard
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).1 h, insert_empty_eq] at hins
    exact Or.inl hins
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    rw [ha] at hins
    exact Or.inr (Or.inl ⟨a, hlink a (ha ▸ rfl), hins⟩)
  · obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.1 h
    rw [hS] at hins
    exact Or.inr (Or.inr ⟨a, b, hlink a (hS ▸ Or.inl rfl), hlink b (hS ▸ Or.inr rfl), hab, hins⟩)

/-- **The multigraphs with a nondegenerate pencil realization**
(`thm:pencil-nondegenerate-characterization`): over an infinite field, a finite multigraph without
loops is nondegeneracy-feasible exactly when every closed hub-neighbourhood has at most three
members and no triangle contains two hubs (`Graph.PencilHubConditions`). Necessity is
`PencilNondegFeasible.hub_conditions`. For the converse, `steerSet` is the intersection of finitely
many Zariski-open sets, one for each condition at a body or an edge, and each is nonempty by the
index maps above. -/
theorem pencilNondegFeasible_iff [Infinite K] [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] :
    PencilNondegFeasible K G ↔ G.PencilHubConditions := by
  refine ⟨PencilNondegFeasible.hub_conditions, fun hG => ?_⟩
  have hA := hG.1
  obtain ⟨hubSel, nbrSel, hHubSel, hNbrSel⟩ :=
    exists_selectors_of_ncard_closedHubNbhd_le_three hA
  refine (steerSet_nonempty_iff hHubSel hNbrSel).1 ?_
  -- The conditions at a body: its point and the normals of the hubs near it.
  let U₁ : α → Set (α × Fin 7 × Fin 4 → K) := fun v => {s | steerPoint hubSel s v ≠ 0 ∧
    LinearIndepOn K (steerNormal hubSel nbrSel G s) (G.closedHubNbhd v)}
  -- The conditions at a body that is not a hub: its normal and the points near it.
  let U₂ : α → Set (α × Fin 7 × Fin 4 → K) := fun v => {s | ¬ G.PencilHub v →
    steerNormal hubSel nbrSel G s v ≠ 0 ∧ LinearIndepOn K (steerPoint hubSel s) (G.closedNbhd v)}
  -- The condition at an edge.
  let U₃ : α × α → Set (α × Fin 7 × Fin 4 → K) := fun q => {s | G.Adj q.1 q.2 →
    LinearIndepOn K (steerPoint hubSel s) {q.1, q.2}}
  have hP := isPolyFun_steerPoint (K := K) hubSel
  have hN := isPolyFun_steerNormal (K := K) hubSel nbrSel G
  obtain ⟨s, hs⟩ := exists_forall_mem_of_isZariskiOpen (U := Sum.elim (Sum.elim U₁ U₂) U₃) (by
      rintro ((v | v) | ⟨u, v⟩)
      · exact (isZariskiOpen_ne_zero (K := K) _ (hP v)).and
          (isZariskiOpen_linearIndependent _ hN _)
      · exact isZariskiOpen_imp _ ((isZariskiOpen_ne_zero (K := K) _ (hN v)).and
          (isZariskiOpen_linearIndependent _ hP _))
      · exact isZariskiOpen_imp _ (isZariskiOpen_linearIndependent _ hP _)) (by
      rintro ((v | v) | ⟨u, v⟩)
      · obtain ⟨f, t, hft⟩ := Graph.exists_isPencilIndexing_singleton (hA v)
        obtain ⟨s, h1, h2, -⟩ := exists_steerPoint_eq_smul_pi_single (K := K) hHubSel hNbrSel hft
        refine ⟨s, ?_, linearIndepOn_of_eq_smul_pi_single (hft.2 v rfl).1 fun w hw =>
          ⟨1, one_ne_zero, by rw [h1 w hw.1, one_smul]⟩⟩
        obtain ⟨c, hc, h⟩ := h2 v rfl
        rw [h]
        simpa using hc
      · by_cases hv : G.PencilHub v
        · exact ⟨0, fun h => absurd hv h⟩
        obtain ⟨f, t, hft⟩ : ∃ f t, G.IsPencilIndexing (G.closedNbhd v) f t := by
          rcases closedNbhd_eq_of_not_pencilHub hv with
            h | ⟨a, ⟨e, he⟩, h⟩ | ⟨a, b, ⟨ea, hea⟩, ⟨eb, heb⟩, hab, h⟩
          · rw [h]
            exact Graph.exists_isPencilIndexing_singleton (hA v)
          · rw [h]
            exact Graph.exists_isPencilIndexing_pair hG he
          · rw [h]
            exact Graph.exists_isPencilIndexing_triple hG hv hea heb hab h
        obtain ⟨s, -, h2, h3⟩ := exists_steerPoint_eq_smul_pi_single (K := K) hHubSel hNbrSel hft
        exact ⟨s, fun _ => ⟨h3 v hv rfl, linearIndepOn_of_eq_smul_pi_single hft.1 h2⟩⟩
      · by_cases huv : G.Adj u v
        · obtain ⟨e, he⟩ := huv
          obtain ⟨f, t, hft⟩ := Graph.exists_isPencilIndexing_pair hG he
          obtain ⟨s, -, h2, -⟩ :=
            exists_steerPoint_eq_smul_pi_single (K := K) hHubSel hNbrSel hft
          exact ⟨s, fun _ => linearIndepOn_of_eq_smul_pi_single hft.1 h2⟩
        · exact ⟨0, fun h => absurd h huv⟩)
  have h1 : ∀ v, s ∈ U₁ v := fun v => hs (Sum.inl (Sum.inl v))
  have h2 : ∀ v, s ∈ U₂ v := fun v => hs (Sum.inl (Sum.inr v))
  have h3 : ∀ u v, s ∈ U₃ (u, v) := fun u v => hs (Sum.inr (u, v))
  refine ⟨s, (mem_steerSet_iff hHubSel hNbrSel).2 ⟨fun v _ => (h1 v).1, fun v _ => ?_,
    fun u v huv => ?_, fun v _ => (h1 v).2, fun v _ hv => (h2 v hv).2⟩⟩
  · by_cases hv : G.PencilHub v
    · exact (h1 v).2.ne_zero ⟨hv, Or.inl rfl⟩
    · exact (h2 v hv).1
  · obtain ⟨e, he⟩ := huv
    exact LinearIndependent.pair_iff.2 ((LinearIndepOn.pair_iff _ he.ne).1 (h3 u v ⟨e, he⟩))

/-- **The multigraphs with a nondegenerate pencil realization, in every dimension**
(`lem:pencil-nondegenerate-dimensions`): the conditions of `pencilNondegFeasible_iff` characterize
nondegeneracy-feasibility in every grade `k ≥ 2`, that is in dimension `d = k + 1 ≥ 3`. They are
necessary over any field (`GradedPencilNondegFeasible.hub_conditions`). Conversely they give a
nondegenerate realization in dimension three, whose embedding is nondegenerate
(`IsNondegPencilPlaneRealization.map_gradeEmbed`). -/
theorem gradedPencilNondegFeasible_iff_hub_conditions [Infinite K] [Finite α] [Finite β] {k : ℕ}
    (hk : 2 ≤ k) {G : Graph α β} [G.Loopless] :
    GradedPencilNondegFeasible K k G ↔ G.PencilHubConditions := by
  refine ⟨GradedPencilNondegFeasible.hub_conditions, fun h => ?_⟩
  obtain ⟨F, b, plane, hnd⟩ :=
    (gradedPencilNondegFeasible_two_iff (K := K) G).2 (pencilNondegFeasible_iff.2 h)
  exact ⟨_, _, _, hnd.map_gradeEmbed hk⟩

/-- **Nondegeneracy-feasibility does not depend on the dimension**
(`lem:pencil-nondegenerate-dimensions`), at grade `k ≥ 2`, that is `d = k + 1 ≥ 3`: both sides are
the conditions of `gradedPencilNondegFeasible_iff_hub_conditions`, and both are false if `G` has a
loop. -/
theorem gradedPencilNondegFeasible_iff [Infinite K] [Finite α] [Finite β] {k : ℕ} (hk : 2 ≤ k)
    (G : Graph α β) : GradedPencilNondegFeasible K k G ↔ PencilNondegFeasible K G := by
  constructor <;> intro h
  · have := h.loopless
    exact pencilNondegFeasible_iff.2 h.hub_conditions
  · have h' := (gradedPencilNondegFeasible_two_iff G).2 h
    have := h'.loopless
    exact (gradedPencilNondegFeasible_iff_hub_conditions hk).2 h'.hub_conditions

/-! ## Paths and subgraphs -/

/-- **Independent points on every path** (`lem:pencil-path-independent`): over an infinite field, at
a general nondegenerate realization of a finite multigraph, the points of a body `v` and of two
different neighbours `a` and `b` of `v` are linearly independent. For each path the condition is
Zariski-open. If `v` is not a hub, it holds on all of `steerSet`; otherwise it holds at the
parameters of an index map (`Graph.exists_isPencilIndexing_path`). -/
theorem holdsGenerally_linearIndepOn_path [Infinite K] [Finite α] [Finite β] {G : Graph α β}
    (hfeas : PencilNondegFeasible K G) {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v)) :
    HoldsGenerally (K := K) G hubSel nbrSel fun p _ =>
      ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → LinearIndepOn K p {v, a, b} := by
  have := ((gradedPencilNondegFeasible_two_iff G).2 hfeas).loopless
  obtain ⟨s₀, hs₀⟩ := (steerSet_nonempty_iff hHubSel hNbrSel).2 hfeas
  -- The condition at one path.
  let U : α × α × α → Set (α × Fin 7 × Fin 4 → K) := fun q => {s | G.Adj q.1 q.2.1 →
    G.Adj q.1 q.2.2 → q.2.1 ≠ q.2.2 → LinearIndepOn K (steerPoint hubSel s) {q.1, q.2.1, q.2.2}}
  have hU : ∀ q, IsZariskiOpen (U q) := fun q => isZariskiOpen_imp _ <| isZariskiOpen_imp _ <|
    isZariskiOpen_imp _ <| isZariskiOpen_linearIndependent _ (isPolyFun_steerPoint hubSel) _
  obtain ⟨s, hs⟩ := exists_forall_mem_of_isZariskiOpen
    (U := fun i : Option (α × α × α) => i.elim (steerSet G hubSel nbrSel) U) (by
      rintro (- | q)
      exacts [isZariskiOpen_steerSet hHubSel hNbrSel, hU q]) (by
      rintro (- | ⟨v, a, b⟩)
      · exact ⟨s₀, hs₀⟩
      by_cases h : G.Adj v a ∧ G.Adj v b ∧ a ≠ b
      · obtain ⟨ha, hb, hab⟩ := h
        by_cases hv : G.PencilHub v
        · obtain ⟨ea, hea⟩ := ha
          obtain ⟨eb, heb⟩ := hb
          obtain ⟨f, t, hft⟩ :=
            Graph.exists_isPencilIndexing_path hfeas.hub_conditions hv hea heb hab
          obtain ⟨s, -, h2, -⟩ :=
            exists_steerPoint_eq_smul_pi_single (K := K) hHubSel hNbrSel hft
          exact ⟨s, fun _ _ _ => linearIndepOn_of_eq_smul_pi_single hft.1 h2⟩
        · refine ⟨s₀, fun _ _ _ => (((mem_steerSet_iff hHubSel hNbrSel).1 hs₀).2.2.2.2 v
            ha.left_mem hv).mono ?_⟩
          rintro w (rfl | rfl | rfl)
          exacts [Or.inl rfl, Or.inr ha, Or.inr hb]
      · exact ⟨s₀, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩)
  obtain ⟨R, hR0, hR⟩ := isZariskiOpen_forall hU s fun q => hs (some q)
  exact ⟨R, ⟨s, hs none, hR0⟩, fun t _ hRt v a b => hR t hRt (v, a, b)⟩

/-- **Nondegenerate realizations of the subgraphs** (`lem:pencil-nondegenerate-restrict`): over an
infinite field, a finite multigraph with a nondegenerate realization has one whose restriction to
every subgraph `H`, with the same hinges, normals and points, is nondegenerate. At a realization
with independent points on every path (`holdsGenerally_linearIndepOn_path`), the points of the
closed neighbourhood in `H` of a body that is not a hub of `H` are independent, and every other
condition for `H` is one for `G` (`IsNondegPencilRealization.mono`). -/
theorem exists_isNondegPencilRealization_forall_restrict [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hfeas : PencilNondegFeasible K G) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      IsNondegPencilRealization G F normal point ∧
      ∀ H ≤ G, IsNondegPencilRealization H ⟨H, F.supportExtensor⟩ normal point := by
  obtain ⟨hubSel, nbrSel, hHubSel, hNbrSel⟩ :=
    exists_selectors_of_ncard_closedHubNbhd_le_three hfeas.hub_conditions.1
  obtain ⟨R, ⟨s, hs, hRs⟩, hR⟩ := holdsGenerally_linearIndepOn_path hfeas hHubSel hNbrSel
  have hpath := hR s hs hRs
  obtain ⟨-, F, hF⟩ := hs
  have hnd := (isNondegPencilPlaneRealization_two_iff hF.1).1 hF
  refine ⟨_, _, _, hnd, fun H hle => hnd.mono hle fun v hv _ hvH => ?_⟩
  rcases closedNbhd_eq_of_not_pencilHub hvH with h | ⟨a, ⟨e, he⟩, h⟩ | ⟨a, b, ha, hb, hab, h⟩ <;>
    rw [h]
  · exact LinearIndepOn.singleton (hnd.1.2.1 v (Graph.vertexSet_mono hle hv))
  · have := ((gradedPencilNondegFeasible_two_iff G).2 hfeas).loopless
    exact (LinearIndepOn.pair_iff_linearIndependent (he.of_le hle).ne).2
      (hnd.2.1 e v a (he.of_le hle))
  · exact hpath v a b (ha.of_le hle) (hb.of_le hle) hab

end CombinatorialRigidity.Molecular
