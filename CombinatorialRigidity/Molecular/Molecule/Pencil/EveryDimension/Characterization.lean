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
subgraph (`lem:pencil-nondegenerate-restrict`). The panels at the two ends of an edge in no triangle
are different at a general nondegenerate realization, and those of a triangle are equal at every
one (`lem:pencil-distinct-panels`).

## Main results

* `Graph.exists_isPencilIndexing_pair`: the indices at the two ends of an edge.
* `Graph.exists_isPencilIndexing_triple`: the indices at a body that is not a hub and its two
  neighbours.
* `pencilNondegFeasible_iff`: the characterization in dimension three.
* `gradedPencilNondegFeasible_iff_hub_conditions`: the characterization in every dimension. The
  necessity is `GradedPencilNondegFeasible.hub_conditions` (`Nondegenerate.lean`), and the
  sufficiency embeds a realization in dimension three.
* `gradedPencilNondegFeasible_iff`: nondegeneracy-feasibility does not depend on the dimension.
* `exists_pencilHubConditions_not_gradedPencilNondegFeasible`: over a finite field the two
  conditions are not sufficient, in any dimension; at `d = 3`,
  `exists_pencilHubConditions_not_pencilNondegFeasible`.
* `holdsGenerally_linearIndepOn_path`: at a general nondegenerate realization the points of every
  path of two edges are independent. The indices are `Graph.exists_isPencilIndexing_path`.
* `exists_isNondegPencilRealization_forall_restrict`: some nondegenerate realization restricts to a
  nondegenerate one of every subgraph.
* `holdsGenerally_plane_ne`: at a general nondegenerate realization the panels of the two ends of
  every edge in no triangle are different.
* `IsNondegPencilPlaneRealization.plane_eq_of_triangle`: the bodies of a triangle have one panel.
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

/-- **The indices at two bodies that are not adjacent** (a step of
`thm:pencil-nondegenerate-characterization` and of `lem:pencil-distinct-panels`): `a` and `b` get
the indices `0` and `1`, and all other bodies get `2` and `3`, so that the hubs near `a` have
different indices, none of them `1`, and those near `b` have different indices, none of them `0`
(`exists_injOn_injOn_pair`). -/
private theorem exists_index_of_not_adj [Finite α] [Finite β] {G : Graph α β}
    (hA : ∀ v, (G.closedHubNbhd v).ncard ≤ 3) {a b : α} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ f : α → Fin 4, f a = 0 ∧ f b = 1 ∧
      Set.InjOn f (G.closedHubNbhd a) ∧ (∀ w ∈ G.closedHubNbhd a, f w ≠ 1) ∧
      Set.InjOn f (G.closedHubNbhd b) ∧ ∀ w ∈ G.closedHubNbhd b, f w ≠ 0 := by
  classical
  have h2 : ∀ c, (G.closedHubNbhd c \ {c}).ncard ≤ 2 := by
    intro c
    by_cases hc : G.PencilHub c
    · have := Set.ncard_sdiff_singleton_add_one
        (show c ∈ G.closedHubNbhd c from ⟨hc, Or.inl rfl⟩) (Set.toFinite _)
      have := hA c
      omega
    · exact (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans
        (ncard_closedHubNbhd_le_two hc)
  obtain ⟨g, hg, hga, hgb⟩ := exists_injOn_injOn_pair (h2 a) (h2 b) (p := 2) (q := 3) (by decide)
  have hbA : ∀ w ∈ G.closedHubNbhd a, w ≠ b := by
    rintro w hw rfl
    exact hw.2.elim (fun h => hab h.symm) hnadj
  have haB : ∀ w ∈ G.closedHubNbhd b, w ≠ a := by
    rintro w hw rfl
    exact hw.2.elim hab fun ⟨e, he⟩ => hnadj ⟨e, he.symm⟩
  set f : α → Fin 4 := fun w => if w = a then 0 else if w = b then 1 else g w with hf
  have hfa : f a = 0 := by simp [hf]
  have hfb : f b = 1 := by simp [hf, hab.symm]
  have hfg : ∀ w, w ≠ a → w ≠ b → f w = g w := fun w h1 h2 => by simp [hf, h1, h2]
  refine ⟨f, hfa, hfb, fun y hy z hz hyz => ?_, fun w hw => ?_, fun y hy z hz hyz => ?_,
    fun w hw => ?_⟩
  · by_cases h1 : y = a <;> by_cases h2 : z = a
    · rw [h1, h2]
    · rw [h1, hfa, hfg z h2 (hbA z hz)] at hyz
      rcases hg z with h | h <;> simp [h] at hyz
    · rw [h2, hfa, hfg y h1 (hbA y hy)] at hyz
      rcases hg y with h | h <;> simp [h] at hyz
    · rw [hfg y h1 (hbA y hy), hfg z h2 (hbA z hz)] at hyz
      exact hga ⟨hy, h1⟩ ⟨hz, h2⟩ hyz
  · by_cases h1 : w = a
    · simp [h1, hfa]
    · rw [hfg w h1 (hbA w hw)]
      rcases hg w with h | h <;> simp [h]
  · by_cases h1 : y = b <;> by_cases h2 : z = b
    · rw [h1, h2]
    · rw [h1, hfb, hfg z (haB z hz) h2] at hyz
      rcases hg z with h | h <;> simp [h] at hyz
    · rw [h2, hfb, hfg y (haB y hy) h1] at hyz
      rcases hg y with h | h <;> simp [h] at hyz
    · rw [hfg y (haB y hy) h1, hfg z (haB z hz) h2] at hyz
      exact hgb ⟨hy, h1⟩ ⟨hz, h2⟩ hyz
  · by_cases h1 : w = b
    · simp [h1, hfb]
    · rw [hfg w (haB w hw) h1]
      rcases hg w with h | h <;> simp [h]

/-- **The indices at a body with two neighbours that is not a hub** (a step of
`thm:pencil-nondegenerate-characterization`, condition (iii)). If the neighbours `a` and `b` are
both hubs, they are not adjacent, as no triangle has two hubs; they get the indices `0` and `1`, and
the other members of their closed hub-neighbourhoods get `2` and `3`
(`exists_index_of_not_adj`). If one of them is no hub, its closed hub-neighbourhood has at most one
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
    obtain ⟨f, hfa, hfb, hia, hna, hib, hnb⟩ :=
      exists_index_of_not_adj hA hab fun ⟨e, he⟩ => hnadj e he
    refine ⟨f, fun w => if w = a then 1 else if w = b then 0 else 2,
      injOn_triple (by simp [hva, hvb]) (by simp [hva, hvb, hab.symm]) (by simp [hab.symm]), ?_⟩
    rintro x (rfl | rfl | rfl)
    · refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
      · rcases hAv y hy with rfl | rfl <;> rcases hAv z hz with rfl | rfl <;>
          simp_all
      · rcases hAv w hw with rfl | rfl <;> simp [hva, hvb, hfa, hfb]
    · exact ⟨hia, fun w hw => by simpa using hna w hw⟩
    · exact ⟨hib, fun w hw => by simpa [hab.symm] using hnb w hw⟩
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

/-- **A free index**: a map to `Fin 4` misses a value on a set of at most three members. -/
private theorem exists_forall_ne_of_ncard_le_three [Finite α] {S : Set α} (hS : S.ncard ≤ 3)
    (t : α → Fin 4) : ∃ d, ∀ w ∈ S, t w ≠ d := by
  by_contra! h
  have h1 := Set.ncard_image_le (f := t) (Set.toFinite S)
  rw [show t '' S = Set.univ from Set.eq_univ_of_forall h, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- **The parameters of an index map, with the normals** (a step of
`thm:pencil-nondegenerate-characterization` and of `lem:pencil-distinct-panels`): the normal of a
hub `w` is `e_{f w}`, and the auxiliary vectors are standard basis vectors chosen so that at every
`v ∈ S` the point is a nonzero multiple of `e_{t v}`, and at every body `v` that is not a hub, with
its closed neighbourhood in `S`, the normal is a nonzero multiple of `e_{n v}`, if `n v` is not the
index of a point of that neighbourhood. -/
theorem exists_steerNormal_eq_smul_pi_single {G : Graph α β}
    {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v))
    {S : Set α} {f t : α → Fin 4} (hft : G.IsPencilIndexing S f t) (n : α → Fin 4) :
    ∃ s : α × Fin 7 × Fin 4 → K,
      (∀ w, G.PencilHub w → steerNormal hubSel nbrSel G s w = Pi.single (f w) 1) ∧
      (∀ v ∈ S, ∃ c : K, c ≠ 0 ∧ steerPoint hubSel s v = c • Pi.single (t v) 1) ∧
      ∀ v, ¬ G.PencilHub v → G.closedNbhd v ⊆ S → (∀ w ∈ G.closedNbhd v, t w ≠ n v) →
        ∃ c : K, c ≠ 0 ∧ steerNormal hubSel nbrSel G s v = c • Pi.single (n v) 1 := by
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
  have hτ : ∀ v, ∃ τ : Fin 3 → Fin 4, ¬ G.PencilHub v → G.closedNbhd v ⊆ S →
      (∀ w ∈ G.closedNbhd v, t w ≠ n v) →
      Function.Injective τ ∧ (∀ i, τ i ≠ n v) ∧ ∀ i w, nbrSel v i = some w → τ i = t w := by
    intro v
    by_cases hv : ¬ G.PencilHub v ∧ G.closedNbhd v ⊆ S ∧ ∀ w ∈ G.closedNbhd v, t w ≠ n v
    · obtain ⟨τ, h⟩ := exists_injective_extension_of_isFin3SelectorOf (hNbrSel v hv.1) hv.2.2
        (hft.1.mono hv.2.1)
      exact ⟨τ, fun _ _ _ => h⟩
    · exact ⟨fun _ => 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hv⟩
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
  refine ⟨seed.toGamma, fun w hw => ?_, fun v hv => ?_, fun v hv hvS hvn => ?_⟩
  · rw [steerNormal, hs, pencilChartNormal_of_pencilHub _ _ _ hw]
  · rw [steerPoint, hs]
    exact hpt v hv
  · rw [steerNormal, hs, pencilChartNormal_of_not_pencilHub _ _ _ hv]
    obtain ⟨h1, h2, h3⟩ := hτ v hv hvS hvn
    have hslot : ∀ i, ∃ c : Kˣ, nbrSlotPoint seed hubSel nbrSel v i =
        c • (Pi.single (τ v i) 1 : Fin 4 → K) := by
      intro i
      rcases h : nbrSel v i with _ | w
      · exact ⟨1, by simp [nbrSlotPoint, h, seed]⟩
      · obtain ⟨c, hc, hcw⟩ := hpt w (hvS ((hNbrSel v hv).1 i w h))
        exact ⟨Units.mk0 c hc, by simp only [nbrSlotPoint, h, hcw, h3 i w h]; rfl⟩
    choose c hc using hslot
    have hind : LinearIndependent K (nbrSlotPoint seed hubSel nbrSel v) := by
      rw [show nbrSlotPoint seed hubSel nbrSel v =
        c • fun i => (Pi.single (τ v i) 1 : Fin 4 → K) from funext hc]
      refine LinearIndependent.units_smul ?_ c
      simpa [Function.comp_def, Pi.basisFun_apply] using
        (Pi.basisFun K (Fin 4)).linearIndependent.comp _ h1
    have horth : ∀ i, (Pi.single (n v) 1 : Fin 4 → K) ⬝ᵥ nbrSlotPoint seed hubSel nbrSel v i = 0 :=
      fun i => by
        rw [hc i, single_one_dotProduct]
        simp [(h2 i).symm]
    refine exists_smul_cross₃_eq_of_linearIndependent ?_ (by simp) (horth 0) (horth 1) (horth 2)
    convert hind using 1
    funext i
    fin_cases i <;> rfl

/-- **The parameters of an index map** (a step of `thm:pencil-nondegenerate-characterization`), as
in `exists_steerNormal_eq_smul_pi_single`: at every `v ∈ S` the point is a nonzero multiple of
`e_{t v}`, and if `S` is the closed neighbourhood of a body `v₀` that is not a hub, the normal of
`v₀` is nonzero. Such a neighbourhood has at most three members, so an index is free for the
normal. -/
theorem exists_steerPoint_eq_smul_pi_single [Finite α] [Finite β] {G : Graph α β}
    {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v))
    {S : Set α} {f t : α → Fin 4} (hft : G.IsPencilIndexing S f t) :
    ∃ s : α × Fin 7 × Fin 4 → K,
      (∀ w, G.PencilHub w → steerNormal hubSel nbrSel G s w = Pi.single (f w) 1) ∧
      (∀ v ∈ S, ∃ c : K, c ≠ 0 ∧ steerPoint hubSel s v = c • Pi.single (t v) 1) ∧
      ∀ v, ¬ G.PencilHub v → G.closedNbhd v = S → steerNormal hubSel nbrSel G s v ≠ 0 := by
  have hn : ∀ v, ∃ d, ¬ G.PencilHub v → ∀ w ∈ G.closedNbhd v, t w ≠ d := by
    intro v
    by_cases hv : G.PencilHub v
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨d, hd⟩ :=
        exists_forall_ne_of_ncard_le_three (ncard_closedNbhd_le_three_of_not_pencilHub hv) t
      exact ⟨d, fun _ => hd⟩
  choose n hn using hn
  obtain ⟨s, h1, h2, h3⟩ := exists_steerNormal_eq_smul_pi_single (K := K) hHubSel hNbrSel hft n
  refine ⟨s, h1, h2, fun v hv hvS => ?_⟩
  obtain ⟨c, hc, h⟩ := h3 v hv hvS.subset (hn v hv)
  rw [h]
  simpa using hc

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

/-- **The indices at the closed neighbourhood of a body that is not a hub** (a step of
`thm:pencil-nondegenerate-characterization`): the lemmas on one body, an edge, and a body with two
neighbours. -/
private theorem exists_isPencilIndexing_closedNbhd [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions) {v : α} (hv : ¬ G.PencilHub v) :
    ∃ f t, G.IsPencilIndexing (G.closedNbhd v) f t := by
  rcases closedNbhd_eq_of_not_pencilHub hv with
    h | ⟨a, ⟨e, he⟩, h⟩ | ⟨a, b, ⟨ea, hea⟩, ⟨eb, heb⟩, hab, h⟩
  · rw [h]
    exact Graph.exists_isPencilIndexing_singleton (hG.1 v)
  · rw [h]
    exact Graph.exists_isPencilIndexing_pair hG he
  · rw [h]
    exact Graph.exists_isPencilIndexing_triple hG hv hea heb hab h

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
        obtain ⟨f, t, hft⟩ := exists_isPencilIndexing_closedNbhd hG hv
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

/-! ## Finite fields -/

/-- **The two hub conditions are not sufficient over a finite field**
(`lem:pencil-finite-field`): over a finite field `K`, at every grade `k`, some finite simple graph
with a body satisfies the two hub conditions and has no pencil realization that is nondegenerate in
dimension `k + 1`. The graph is the complete graph on `N ≥ 4` bodies with every edge subdivided
once. Its hubs are the `N` old bodies, and no two of them are adjacent. Two of them, `a` and `b`,
have a common neighbour, where the condition on the subspaces gives `dim (Π_a ⊓ Π_b) ≤ 2`, so that
`Π_a ≠ Π_b`. So `N` is at most the number of subspaces of `K^{k+2}`. -/
theorem exists_pencilHubConditions_not_gradedPencilNondegFeasible (K : Type*) [Field K] [Finite K]
    (k : ℕ) : ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (G : Graph α β),
      G.Simple ∧ V(G).Nonempty ∧ G.PencilHubConditions ∧ ¬ GradedPencilNondegFeasible K k G := by
  classical
  have : Finite (Submodule K (Fin (k + 2) → K)) :=
    Finite.of_injective _ (SetLike.coe_injective (A := Submodule K (Fin (k + 2) → K)))
  obtain ⟨N, hN4, hN⟩ : ∃ N, 4 ≤ N ∧ Nat.card (Submodule K (Fin (k + 2) → K)) < N :=
    ⟨Nat.card (Submodule K (Fin (k + 2) → K)) + 4, by omega, by omega⟩
  -- The complete graph on `Fin N` with every edge subdivided once.
  let H : SimpleGraph (Fin N ⊕ {z : Sym2 (Fin N) // ¬ z.IsDiag}) :=
    { Adj := fun x y => Sum.elim (fun i => Sum.elim (fun _ => False) (fun z => i ∈ z.1) y)
        (fun z => Sum.elim (fun i => i ∈ z.1) (fun _ => False) y) x
      symm := ⟨by rintro (i | z) (j | w) h <;> exact h⟩
      loopless := ⟨by rintro (i | z) h <;> exact h⟩ }
  let G := Graph.OfSimpleGraph H
  have hS : G.Simple :=
    { not_isLoopAt := fun _ _ h => H.irrefl h.1
      eq_of_isLink := fun _ _ _ _ he hf => he.2.symm.trans hf.2 }
  have hadj : ∀ x y, G.Adj x y ↔ H.Adj x y := fun x y =>
    ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, h, rfl⟩⟩
  have hdeg : ∀ x, G.degree x = {y | H.Adj x y}.ncard := fun x => by
    rw [Graph.degree_eq_ncard_adj]
    exact congrArg Set.ncard (Set.ext fun y => hadj x y)
  -- The hubs are the old bodies.
  have hhub : ∀ i, G.PencilHub (Sum.inl i) := by
    intro i
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hdeg]
    have hsub : (fun j : {j : Fin N // j ≠ i} => (Sum.inr ⟨s(i, j.1), by simpa using j.2.symm⟩ :
        Fin N ⊕ {z : Sym2 (Fin N) // ¬ z.IsDiag})) '' Set.univ ⊆ {y | H.Adj (Sum.inl i) y} := by
      rintro _ ⟨j, -, rfl⟩
      exact Sym2.mem_mk_left i j.1
    refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [Set.ncard_image_of_injective _ fun j j' h =>
        Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val (Sum.inr_injective h))),
      Set.ncard_univ, Nat.card_eq_fintype_card]
    simp
    omega
  have hnot : ∀ z, ¬ G.PencilHub (Sum.inr z) := by
    rintro ⟨z, hz⟩ ⟨-, h⟩
    rw [hdeg] at h
    induction z using Sym2.ind with | h a b => ?_
    have hsub : {y | H.Adj (Sum.inr ⟨s(a, b), hz⟩) y} ⊆ {Sum.inl a, Sum.inl b} := by
      rintro (i | w) hy
      · rcases Sym2.mem_iff.1 (show i ∈ s(a, b) from hy) with rfl | rfl <;> simp
      · exact hy.elim
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_insert_le (Sum.inl a : Fin N ⊕ {z : Sym2 (Fin N) // ¬ z.IsDiag})
      {Sum.inl b}
    rw [Set.ncard_singleton] at h2
    omega
  refine ⟨_, _, inferInstance, inferInstance, G, hS, ⟨Sum.inl ⟨0, by omega⟩, Set.mem_univ _⟩,
    ⟨?_, ?_⟩, ?_⟩
  · rintro (i | ⟨z, hz⟩)
    · have hsub : G.closedHubNbhd (Sum.inl i) ⊆ {Sum.inl i} := by
        rintro (j | w) ⟨h1, h2⟩
        · rcases h2 with h2 | h2
          · exact h2
          · exact ((hadj _ _).1 h2).elim
        · exact absurd h1 (hnot w)
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at this
      omega
    · induction z using Sym2.ind with | h a b => ?_
      have hsub : G.closedHubNbhd (Sum.inr ⟨s(a, b), hz⟩) ⊆ {Sum.inl a, Sum.inl b} := by
        rintro (j | w) ⟨h1, h2⟩
        · rcases h2 with h2 | h2
          · cases h2
          · rcases Sym2.mem_iff.1 (show j ∈ s(a, b) from (hadj _ _).1 h2) with rfl | rfl <;> simp
        · exact absurd h1 (hnot w)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_insert_le (Sum.inl a : Fin N ⊕ {z : Sym2 (Fin N) // ¬ z.IsDiag})
        {Sum.inl b}
      rw [Set.ncard_singleton] at h2
      omega
  · rintro - e₂ - - (i | z) (j | w) - - - - h₂ - hy hz
    · exact ((hadj _ _).1 ⟨e₂, h₂⟩).elim
    · exact hnot w hz
    · exact hnot z hy
    · exact hnot z hy
  · -- The subspaces of the old bodies are different.
    rintro ⟨F, b, plane, hreal, hcond⟩
    have hinj : Function.Injective fun i : Fin N => plane (Sum.inl i) := by
      intro i j hij
      by_contra hne
      have hz : ¬ (s(i, j) : Sym2 (Fin N)).IsDiag := by simpa using hne
      have hx : ∀ l ∈ s(i, j), Sum.inl l ∈ G.closedHubNbhd (Sum.inr ⟨s(i, j), hz⟩) :=
        fun l hl => ⟨hhub l, Or.inr ((hadj _ _).2 hl)⟩
      have hcard : ({Sum.inl i, Sum.inl j} :
          Finset (Fin N ⊕ {z : Sym2 (Fin N) // ¬ z.IsDiag})).card = 2 :=
        Finset.card_pair fun h => hne (Sum.inl_injective h)
      have h := hcond.2.2 (Sum.inr ⟨s(i, j), hz⟩) (Set.mem_univ _) {Sum.inl i, Sum.inl j} (by
        intro w hw
        obtain rfl | rfl : w = Sum.inl i ∨ w = Sum.inl j := by simpa using hw
        exacts [hx i (Sym2.mem_mk_left i j), hx j (Sym2.mem_mk_right i j)]) hcard.ge
      have hij' : plane (Sum.inl i) = plane (Sum.inl j) := hij
      rw [hcard, Finset.iInf_insert, Finset.iInf_singleton, hij', inf_idem,
        hreal.2.1 _ (Set.mem_univ _)] at h
      omega
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega

/-- **The two hub conditions are not sufficient over a finite field, in dimension three**
(`lem:pencil-finite-field`, at `d = 3`), in the form of `pencilNondegFeasible_iff`: so there `K`
must be infinite. -/
theorem exists_pencilHubConditions_not_pencilNondegFeasible (K : Type*) [Field K] [Finite K] :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (G : Graph α β),
      G.Simple ∧ V(G).Nonempty ∧ G.PencilHubConditions ∧ ¬ PencilNondegFeasible K G := by
  obtain ⟨α, β, hα, hβ, G, hS, hne, hG, h⟩ :=
    exists_pencilHubConditions_not_gradedPencilNondegFeasible K 2
  exact ⟨α, β, hα, hβ, G, hS, hne, hG, fun hf => h ((gradedPencilNondegFeasible_two_iff G).2 hf)⟩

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

/-! ## Distinct panels -/

/-- **The closed neighbourhood of a neighbour that is not a hub** (a step of
`lem:pencil-distinct-panels`): the two bodies of the edge, and at most one more. -/
private theorem closedNbhd_eq_of_adj [Finite α] [Finite β] {G : Graph α β} {u v : α}
    (hu : ¬ G.PencilHub u) (huv : G.Adj u v) (hne : u ≠ v) :
    G.closedNbhd u = {u, v} ∨ ∃ t, G.Adj u t ∧ t ≠ v ∧ G.closedNbhd u = {u, v, t} := by
  have hv : v ∈ G.closedNbhd u := Or.inr huv
  rcases closedNbhd_eq_of_not_pencilHub hu with h | ⟨a, ha, h⟩ | ⟨a, b, ha, hb, hab, h⟩ <;>
    rw [h] at hv
  · exact absurd hv.symm hne
  · obtain rfl : v = a := hv.resolve_left hne.symm
    exact Or.inl h
  · rcases hv.resolve_left hne.symm with rfl | rfl
    · exact Or.inr ⟨b, hb, hab.symm, h⟩
    · exact Or.inr ⟨a, ha, hab, by rw [h, Set.pair_comm]⟩

/-- **The indices of the two normals at an edge** (a step of `lem:pencil-distinct-panels`): `i` is
an index of the normal of `x` for the index map `f`, `t` on `S`. At a hub it is `f x`. At another
body the closed neighbourhood lies in `S`, and `i` is not the index of a point in it. -/
private def IsNormalIndex (G : Graph α β) (S : Set α) (f t : α → Fin 4) (x : α) (i : Fin 4) :
    Prop :=
  (G.PencilHub x → i = f x) ∧
    (¬ G.PencilHub x → G.closedNbhd x ⊆ S ∧ ∀ w ∈ G.closedNbhd x, t w ≠ i)

/-- **The indices at an edge from a hub `v` to a body `u` that is not a hub** (a step of
`lem:pencil-distinct-panels`). If `u` has a further neighbour `t`, it is not adjacent to `v`, and
the points of `v`, `t` and `u` get the indices `1`, `0` and `2`, with `0` for the normal of `v`
(`exists_index_of_not_adj`); this leaves `3` for the normal of `u`. Otherwise the auxiliary vectors
of `u` leave a choice for its normal. -/
private theorem exists_isNormalIndex_of_hub [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions) {u v : α} (huv : G.Adj u v)
    (hnt : ∀ w, G.Adj u w → ¬ G.Adj v w) (hu : ¬ G.PencilHub u) (hv : G.PencilHub v) :
    ∃ S f t, G.IsPencilIndexing S f t ∧ ∃ i j, i ≠ j ∧ IsNormalIndex G S f t u i ∧
      IsNormalIndex G S f t v j := by
  classical
  have hne : u ≠ v := huv.ne
  rcases closedNbhd_eq_of_adj hu huv hne with hN | ⟨t, hut, htv, hN⟩
  · obtain ⟨e, he⟩ := huv
    obtain ⟨f, p, hfp⟩ := Graph.exists_isPencilIndexing_pair hG he
    obtain ⟨i, h1, h2, h3⟩ : ∃ i, i ≠ p u ∧ i ≠ p v ∧ i ≠ f v :=
      (by decide : ∀ a b c : Fin 4, ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c) _ _ _
    refine ⟨{u, v}, f, p, hfp, i, f v, h3, ⟨fun h => absurd h hu, fun _ => ⟨hN.subset, ?_⟩⟩,
      ⟨fun _ => rfl, fun h => absurd hv h⟩⟩
    rw [hN]
    rintro w (rfl | rfl)
    exacts [h1.symm, h2.symm]
  · have hvt : ¬ G.Adj v t := hnt t hut
    obtain ⟨f, hfv, hft, hiv, hnv, hit, hnt'⟩ := exists_index_of_not_adj hG.1 htv.symm hvt
    have hut' : u ≠ t := hut.ne
    have hAu : ∀ w ∈ G.closedHubNbhd u, w = v ∨ w = t := fun w hw => by
      have : w ∈ ({u, v, t} : Set α) := hN ▸ hw.2
      exact this.resolve_left fun h => hu (h ▸ hw.1)
    refine ⟨{u, v, t}, f, fun w => if w = v then 1 else if w = t then 0 else 2,
      ⟨injOn_triple (by simp [hne, hut']) (by simp [hne, hut', htv]) (by simp [htv]), ?_⟩, 3, 0,
      by decide, ⟨fun h => absurd h hu, fun _ => ⟨hN.subset, fun w _ => ?_⟩⟩,
      ⟨fun _ => hfv.symm, fun h => absurd hv h⟩⟩
    · rintro x (rfl | rfl | rfl)
      · refine ⟨fun y hy z hz hyz => ?_, fun w hw => ?_⟩
        · rcases hAu y hy with rfl | rfl <;> rcases hAu z hz with rfl | rfl <;> simp_all
        · rcases hAu w hw with rfl | rfl <;> simp [hne, hut', hfv, hft]
      · exact ⟨hiv, fun w hw => by simpa using hnv w hw⟩
      · exact ⟨hit, fun w hw => by simpa [htv] using hnt' w hw⟩
    · dsimp only
      split_ifs <;> decide

/-- **The indices at an edge from a body `u` of one neighbour to a body `v` that is not a hub** (a
step of `lem:pencil-distinct-panels`): the closed neighbourhood of `v` has at most three members,
and the auxiliary vectors of `u` leave two choices for its normal. -/
private theorem exists_isNormalIndex_of_pendant [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions) {u v : α} (huv : G.Adj u v)
    (hu : ¬ G.PencilHub u) (hv : ¬ G.PencilHub v) (hN : G.closedNbhd u = {u, v}) :
    ∃ S f t, G.IsPencilIndexing S f t ∧ ∃ i j, i ≠ j ∧ IsNormalIndex G S f t u i ∧
      IsNormalIndex G S f t v j := by
  obtain ⟨f, p, hfp⟩ := exists_isPencilIndexing_closedNbhd hG hv
  obtain ⟨j, hj⟩ : ∃ j, ∀ w ∈ G.closedNbhd v, p w ≠ j :=
    exists_forall_ne_of_ncard_le_three (ncard_closedNbhd_le_three_of_not_pencilHub hv) p
  obtain ⟨i, h1, h2, h3⟩ : ∃ i, i ≠ p u ∧ i ≠ p v ∧ i ≠ j :=
    (by decide : ∀ a b c : Fin 4, ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c) _ _ _
  refine ⟨_, f, p, hfp, i, j, h3, ⟨fun h => absurd h hu, fun _ => ⟨?_, ?_⟩⟩,
    ⟨fun h => absurd h hv, fun _ => ⟨subset_rfl, hj⟩⟩⟩ <;> rw [hN]
  · rintro w (rfl | rfl)
    exacts [Or.inr huv.symm, Or.inl rfl]
  · rintro w (rfl | rfl)
    exacts [h1.symm, h2.symm]

/-- **The indices at the middle edge of a path** (a step of `lem:pencil-distinct-panels`): let `u`
and `v` be adjacent bodies that are not hubs, with further neighbours `a` of `u` and `b` of `v`,
where `a ≠ b`. The four points get different indices, and the normals of `u` and `v` get those of
`b` and `a`. The indices at `a` and `b` are those of an edge or of two bodies that are not adjacent;
the only hub near `u` can be `a`, and the only one near `v` can be `b`. -/
private theorem exists_isNormalIndex_of_path [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions) {u v a b : α} (huv : G.Adj u v)
    (hu : ¬ G.PencilHub u) (hv : ¬ G.PencilHub v) (hua : G.Adj u a) (hvb : G.Adj v b)
    (hav : a ≠ v) (hbu : b ≠ u) (hab : a ≠ b) (hNu : G.closedNbhd u = {u, v, a})
    (hNv : G.closedNbhd v = {v, u, b}) :
    ∃ S f t, G.IsPencilIndexing S f t ∧ ∃ i j, i ≠ j ∧ IsNormalIndex G S f t u i ∧
      IsNormalIndex G S f t v j := by
  classical
  have hne : u ≠ v := huv.ne
  have hau : a ≠ u := hua.ne.symm
  have hbv : b ≠ v := hvb.ne.symm
  have hAu : ∀ w ∈ G.closedHubNbhd u, w = a := fun w hw => by
    have h : w ∈ ({u, v, a} : Set α) := hNu ▸ hw.2
    rcases h with rfl | rfl | h
    exacts [absurd hw.1 hu, absurd hw.1 hv, h]
  have hAv : ∀ w ∈ G.closedHubNbhd v, w = b := fun w hw => by
    have h : w ∈ ({v, u, b} : Set α) := hNv ▸ hw.2
    rcases h with rfl | rfl | h
    exacts [absurd hw.1 hv, absurd hw.1 hu, h]
  -- The indices at `a` and `b`, with those of their normals different.
  obtain ⟨f, p, hfp, i, j, hij, hi, hj, hfi, hfj⟩ : ∃ f p, G.IsPencilIndexing {a, b} f p ∧
      ∃ i j, i ≠ j ∧ i ≠ p a ∧ j ≠ p b ∧ (G.PencilHub a → f a = i) ∧
        (G.PencilHub b → f b = j) := by
    by_cases hadj : G.Adj a b
    · obtain ⟨e, he⟩ := hadj
      obtain ⟨f, p, hfp⟩ := Graph.exists_isPencilIndexing_pair hG he
      refine ⟨f, p, hfp, ?_⟩
      have h2 : ∀ x y : Fin 4, ∃ z, z ≠ x ∧ z ≠ y := by decide
      have ha := hfp.2 a (Or.inl rfl)
      have hb := hfp.2 b (Or.inr rfl)
      by_cases hha : G.PencilHub a
      · have hpa := ha.2 a ⟨hha, Or.inl rfl⟩
        by_cases hhb : G.PencilHub b
        · exact ⟨f a, f b, fun h => hab (ha.1 ⟨hha, Or.inl rfl⟩ ⟨hhb, Or.inr ⟨e, he⟩⟩ h), hpa,
            hb.2 b ⟨hhb, Or.inl rfl⟩, fun _ => rfl, fun _ => rfl⟩
        · obtain ⟨z, hz1, hz2⟩ := h2 (f a) (p b)
          exact ⟨f a, z, hz1.symm, hpa, hz2, fun _ => rfl, fun h => absurd h hhb⟩
      · obtain ⟨y, hy1, hy2⟩ : ∃ y, y ≠ p b ∧ (G.PencilHub b → f b = y) := by
          by_cases hhb : G.PencilHub b
          · exact ⟨f b, hb.2 b ⟨hhb, Or.inl rfl⟩, fun _ => rfl⟩
          · obtain ⟨y, hy, -⟩ := h2 (p b) (p b)
            exact ⟨y, hy, fun h => absurd h hhb⟩
        obtain ⟨z, hz1, hz2⟩ := h2 y (p a)
        exact ⟨z, y, hz1, hz2, hy1, fun h => absurd h hha, hy2⟩
    · obtain ⟨f, hfa, hfb, hia, hna, hib, hnb⟩ := exists_index_of_not_adj hG.1 hab hadj
      refine ⟨f, fun w => if w = a then 1 else 0, ⟨?_, ?_⟩, 0, 1, by decide, by simp,
        by simp [hab.symm], fun _ => hfa, fun _ => hfb⟩
      · rintro x (rfl | rfl) y (rfl | rfl) hxy
        · rfl
        · simp [hab.symm] at hxy
        · simp [hab.symm] at hxy
        · rfl
      · rintro x (rfl | rfl)
        exacts [⟨hia, fun w hw => by simpa using hna w hw⟩,
          ⟨hib, fun w hw => by simpa [hab.symm] using hnb w hw⟩]
  have hpab : p a ≠ p b := fun h => hab (hfp.1 (Or.inl rfl) (Or.inr rfl) h)
  -- The two other indices, for the points of `u` and `v`.
  obtain ⟨k, l, hkl, hka, hkb, hla, hlb, hki, hlj⟩ : ∃ k l, k ≠ l ∧ k ≠ p a ∧ k ≠ p b ∧ l ≠ p a ∧
      l ≠ p b ∧ k ≠ i ∧ l ≠ j :=
    (by decide : ∀ x y i j : Fin 4, x ≠ y → i ≠ j → i ≠ x → j ≠ y → ∃ k l, k ≠ l ∧ k ≠ x ∧ k ≠ y ∧
      l ≠ x ∧ l ≠ y ∧ k ≠ i ∧ l ≠ j) _ _ _ _ hpab hij hi hj
  set t : α → Fin 4 := fun w => if w = u then k else if w = v then l else p w with ht
  have htu : t u = k := by simp [ht]
  have htv : t v = l := by simp [ht, hne.symm]
  have hta : t a = p a := by simp [ht, hau, hav]
  have htb : t b = p b := by simp [ht, hbu, hbv]
  refine ⟨{u, v, a, b}, f, t, ⟨?_, ?_⟩, p b, p a, hpab.symm,
    ⟨fun h => absurd h hu, fun _ => ⟨?_, ?_⟩⟩, ⟨fun h => absurd h hv, fun _ => ⟨?_, ?_⟩⟩⟩
  · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy <;>
      simp only [htu, htv, hta, htb] at hxy <;>
      first
        | rfl
        | exact absurd hxy ‹_›
        | exact absurd hxy.symm ‹_›
  · rintro x (rfl | rfl | rfl | rfl)
    · refine ⟨fun y hy z hz _ => (hAu y hy).trans (hAu z hz).symm, fun w hw => ?_⟩
      have h := hAu w hw
      rw [h, hfi (h ▸ hw.1), htu]
      exact hki.symm
    · refine ⟨fun y hy z hz _ => (hAv y hy).trans (hAv z hz).symm, fun w hw => ?_⟩
      have h := hAv w hw
      rw [h, hfj (h ▸ hw.1), htv]
      exact hlj.symm
    · rw [hta]; exact hfp.2 x (Or.inl rfl)
    · rw [htb]; exact hfp.2 x (Or.inr rfl)
  · rw [hNu]
    rintro w (rfl | rfl | rfl) <;> simp
  · rw [hNu]
    rintro w (rfl | rfl | rfl)
    exacts [htu ▸ hkb, htv ▸ hlb, hta ▸ hpab]
  · rw [hNv]
    rintro w (rfl | rfl | rfl) <;> simp
  · rw [hNv]
    rintro w (rfl | rfl | rfl)
    exacts [htv ▸ hla, htu ▸ hka, htb ▸ hpab.symm]

/-- **Different indices for the normals at an edge in no triangle** (a step of
`lem:pencil-distinct-panels`), by the cases above. If both ends are hubs, they lie in one closed
hub-neighbourhood. -/
private theorem exists_isNormalIndex [Finite α] [Finite β] {G : Graph α β}
    [G.Loopless] (hG : G.PencilHubConditions) {u v : α} (huv : G.Adj u v)
    (hnt : ∀ w, G.Adj u w → ¬ G.Adj v w) :
    ∃ S f t, G.IsPencilIndexing S f t ∧ ∃ i j, i ≠ j ∧ IsNormalIndex G S f t u i ∧
      IsNormalIndex G S f t v j := by
  have hne : u ≠ v := huv.ne
  by_cases hu : G.PencilHub u <;> by_cases hv : G.PencilHub v
  · obtain ⟨f, t, hft⟩ := Graph.exists_isPencilIndexing_singleton (hG.1 u)
    exact ⟨_, f, t, hft, f u, f v,
      fun h => hne ((hft.2 u rfl).1 ⟨hu, Or.inl rfl⟩ ⟨hv, Or.inr huv⟩ h),
      ⟨fun _ => rfl, fun h => absurd hu h⟩, ⟨fun _ => rfl, fun h => absurd hv h⟩⟩
  · obtain ⟨S, f, t, h, i, j, hij, hi, hj⟩ :=
      exists_isNormalIndex_of_hub hG huv.symm (fun w h1 h2 => hnt w h2 h1) hv hu
    exact ⟨S, f, t, h, j, i, hij.symm, hj, hi⟩
  · exact exists_isNormalIndex_of_hub hG huv hnt hu hv
  · rcases closedNbhd_eq_of_adj hu huv hne with hNu | ⟨a, hua, hav, hNu⟩
    · exact exists_isNormalIndex_of_pendant hG huv hu hv hNu
    rcases closedNbhd_eq_of_adj hv huv.symm hne.symm with hNv | ⟨b, hvb, hbu, hNv⟩
    · obtain ⟨S, f, t, h, i, j, hij, hi, hj⟩ :=
        exists_isNormalIndex_of_pendant hG huv.symm hv hu hNv
      exact ⟨S, f, t, h, j, i, hij.symm, hj, hi⟩
    exact exists_isNormalIndex_of_path hG huv hu hv hua hvb hav hbu
      (fun h => hnt a hua (h ▸ hvb)) hNu hNv

/-- **Distinct panels at the edges in no triangle** (`lem:pencil-distinct-panels`): over an infinite
field, at a general nondegenerate realization of a finite multigraph, the panels of the two ends of
every edge in no triangle are different. For each edge the independence of the two normals is a
Zariski-open condition, and it holds at the parameters of an index map at which the normals are
multiples of different standard basis vectors (`exists_isNormalIndex`). In a triangle the panels are
equal (`IsNondegPencilPlaneRealization.plane_eq_of_triangle`). -/
theorem holdsGenerally_plane_ne [Infinite K] [Finite α] [Finite β] {G : Graph α β}
    (hfeas : PencilNondegFeasible K G) {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v)) :
    HoldsGenerally (K := K) G hubSel nbrSel fun _ P =>
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → ¬ G.Adj v w) → P u ≠ P v := by
  have := ((gradedPencilNondegFeasible_two_iff G).2 hfeas).loopless
  -- The condition at one edge.
  let U : α × α → Set (α × Fin 7 × Fin 4 → K) := fun q => {s | G.Adj q.1 q.2 →
    (∀ w, G.Adj q.1 w → ¬ G.Adj q.2 w) →
      LinearIndepOn K (steerNormal hubSel nbrSel G s) {q.1, q.2}}
  have hU : ∀ q, IsZariskiOpen (U q) := fun q => isZariskiOpen_imp _ <| isZariskiOpen_imp _ <|
    isZariskiOpen_linearIndependent _ (isPolyFun_steerNormal hubSel nbrSel G) _
  obtain ⟨s, hs⟩ := exists_forall_mem_of_isZariskiOpen
    (U := fun i : Option (α × α) => i.elim (steerSet G hubSel nbrSel) U) (by
      rintro (- | q)
      exacts [isZariskiOpen_steerSet hHubSel hNbrSel, hU q]) (by
      rintro (- | ⟨u, v⟩)
      · exact (steerSet_nonempty_iff hHubSel hNbrSel).2 hfeas
      by_cases h : G.Adj u v ∧ ∀ w, G.Adj u w → ¬ G.Adj v w
      · classical
        obtain ⟨S, f, t, hft, i, j, hij, hi, hj⟩ :=
          exists_isNormalIndex hfeas.hub_conditions h.1 h.2
        have hne : u ≠ v := h.1.ne
        set n : α → Fin 4 := fun x => if x = u then i else j with hn
        have hnu : n u = i := by simp [hn]
        have hnv : n v = j := by simp [hn, hne.symm]
        obtain ⟨s, h1, -, h3⟩ := exists_steerNormal_eq_smul_pi_single (K := K) hHubSel hNbrSel hft n
        have key : ∀ x, IsNormalIndex G S f t x (n x) →
            ∃ c : K, c ≠ 0 ∧ steerNormal hubSel nbrSel G s x = c • Pi.single (n x) 1 := by
          intro x hx
          by_cases hhx : G.PencilHub x
          · exact ⟨1, one_ne_zero, by rw [h1 x hhx, hx.1 hhx, one_smul]⟩
          · exact h3 x hhx (hx.2 hhx).1 (hx.2 hhx).2
        refine ⟨s, fun _ _ => linearIndepOn_of_eq_smul_pi_single (t := n) ?_ ?_⟩
        · rintro x (rfl | rfl) y (rfl | rfl) hxy
          · rfl
          · exact absurd (hnu ▸ hnv ▸ hxy) hij
          · exact absurd (hnu ▸ hnv ▸ hxy.symm) hij
          · rfl
        · rintro x (rfl | rfl)
          exacts [key x (hnu.symm ▸ hi), key x (hnv.symm ▸ hj)]
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩)
  obtain ⟨R, hR0, hR⟩ := isZariskiOpen_forall hU s fun q => hs (some q)
  refine ⟨R, ⟨s, hs none, hR0⟩, fun t _ hRt u v huv hnt heq => ?_⟩
  have hind := (LinearIndepOn.pair_iff _ huv.ne).1 (hR t hRt (u, v) huv hnt)
  have hspan := congrArg dotPerp heq
  simp only [dotPerp_dotPerp] at hspan
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (hspan ▸ Submodule.mem_span_singleton_self (steerNormal hubSel nbrSel G t u))
  exact one_ne_zero (hind 1 (-c) (by rw [hc.symm]; simp)).1

/-- **One panel at a triangle** (`lem:pencil-distinct-panels`, the last statement): at every
nondegenerate realization in dimension three, over any field, the bodies of a triangle have the
same panel. As no triangle has two hubs, one of its bodies is not a hub, so the three points are
independent. Each of the three panels contains them, and has dimension three. -/
theorem IsNondegPencilPlaneRealization.plane_eq_of_triangle {G : Graph α β}
    {F : BodyHingeFramework K 2 α β} {b : α → Fin 4 → K} {P : α → Submodule K (Fin 4 → K)}
    (hnd : IsNondegPencilPlaneRealization G F b P) {x y z : α} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : G.Adj x z) : P x = P y ∧ P y = P z := by
  have hfeas : GradedPencilNondegFeasible K 2 G := ⟨F, b, P, hnd⟩
  have := hfeas.loopless
  have hxy' : x ≠ y := hxy.ne
  have hyz' : y ≠ z := hyz.ne
  have hxz' : x ≠ z := hxz.ne
  have hB : ¬ G.PencilHub y ∨ ¬ G.PencilHub z := by
    by_contra! h
    obtain ⟨e₁, h₁⟩ := hxy
    obtain ⟨e₂, h₂⟩ := hyz
    obtain ⟨e₃, h₃⟩ := hxz
    exact hfeas.hub_conditions.2 e₁ e₂ e₃ x y z hxy' hyz' hxz' h₁ h₂ h₃.symm h.1 h.2
  have hind : LinearIndepOn K b {x, y, z} := by
    rcases hB with h | h
    · refine (hnd.2.2.1 y hyz.left_mem h).mono ?_
      rintro w (rfl | rfl | rfl)
      exacts [Or.inr hxy.symm, Or.inl rfl, Or.inr hyz]
    · refine (hnd.2.2.1 z hyz.right_mem h).mono ?_
      rintro w (rfl | rfl | rfl)
      exacts [Or.inr hxz.symm, Or.inr hyz.symm, Or.inl rfl]
  have hdim : Module.finrank K (Submodule.span K (b '' {x, y, z})) = 3 := by
    have h : Set.ncard ({x, y, z} : Set α) = 3 :=
      Set.ncard_eq_three.2 ⟨x, y, z, hxy', hxz', hyz', rfl⟩
    have := Fintype.ofFinite ({x, y, z} : Set α)
    rw [Set.image_eq_range, finrank_span_eq_card hind, ← Nat.card_eq_fintype_card, ← h]
    rfl
  -- Each of the three panels is the span of the three points.
  have key : ∀ v ∈ V(G), x ∈ G.closedNbhd v → y ∈ G.closedNbhd v → z ∈ G.closedNbhd v →
      Submodule.span K (b '' {x, y, z}) = P v := by
    intro v hv h1 h2 h3
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_)
      (hdim.trans (hnd.1.2.1 v hv).symm)
    rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
    exacts [hnd.1.normal_mem_plane_of_mem_closedNbhd hv h1,
      hnd.1.normal_mem_plane_of_mem_closedNbhd hv h2,
      hnd.1.normal_mem_plane_of_mem_closedNbhd hv h3]
  have hx := key x hxy.left_mem (Or.inl rfl) (Or.inr hxy) (Or.inr hxz)
  have hy := key y hyz.left_mem (Or.inr hxy.symm) (Or.inl rfl) (Or.inr hyz)
  have hz := key z hyz.right_mem (Or.inr hxz.symm) (Or.inr hyz.symm) (Or.inl rfl)
  exact ⟨hx.symm.trans hy, hy.symm.trans hz⟩

end CombinatorialRigidity.Molecular
