/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Ear

/-!
# Cycles and ears

The `d = 3` proofs of the induction step at a cycle (`thm:pencil-lifted-cycle`) and at an open ear
with at least five interior bodies (`thm:pencil-lifted-open-ear`), `sec:main-component-chain`, were
once here. The two theorems are now derived at the end of `Grade/Chain.lean` from their
every-dimension forms (`thm:pencil-d-cycle`, `thm:pencil-d-open-ear-long`) at one height. What is
left in this file is the closed neighbourhoods of the ends of a cycle, which `Grade/Chain.lean`
uses, and the cycle at any independent joins (`Graph.HasLiftedRank.of_cycle_of_certificate`), a
helper of the replaced proof that no theorem uses now. An ear is given as in
`MainComponent/Ear.lean`: its interior bodies `x : Fin k → α`, the sequence `pathVertex a x b` of
its bodies, and its `k + 1` edges `e i`, linking consecutive members (`hpath`).

A cycle is given as an edge `f` from `a` to `b` and the path `a − x 0 − ⋯ − x (k − 1) − b`, an open
ear on `{a, b}`, so the ear rank formula (`BodyHingeFramework.finrank_span_rigidityRows_ear_eq`,
`lem:block-rank-ear`) gives its rank. Each closed neighbourhood of a cycle has three members, so at
an admissible picture every height is a height of the cycle
(`Graph.IsAdmissiblePicture.exists_dotProduct_of_ncard_closedNbhd_le_three`).

## Main results

* `Graph.closedNbhd_cycle_subset`: the closed neighbourhoods of the ends of the edge `ab` of a
  cycle.
* `Graph.HasLiftedRank.of_cycle_of_certificate`: a cycle attains, given independent joins at one
  configuration.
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

/-- **A cycle attains, given independent joins at one configuration** (a step of the former proof of
`thm:pencil-lifted-cycle`): over an infinite field, the cycle
`a − x 0 − ⋯ − x (k − 1) − b − a` (`k ≥ 1`, so `k + 2 ≥ 3` bodies) attains if `min (k + 2) 6` of its
links have independent joins at one configuration `(q₀, zs)`.

Proof. Every closed neighbourhood has exactly three members, so at an admissible picture every
height on `V(G)` is a height of the cycle
(`Graph.IsAdmissiblePicture.exists_dotProduct_of_ncard_closedNbhd_le_three`). Take a picture `q` off
the zero sets of the main-picture polynomial of `G` and of a polynomial that keeps the joins
independent at the heights `zs` (`exists_mvPolynomial_linearIndependent_pointJoin_picture`), and the
restriction of `zs` to `V(G)`. The cycle is the edge `ab`, a path with no interior body, of rank `5`
and with its relative screws spanned by its hinge (`lem:block-rank-path`,
`lem:relative-screws-path`), and an open ear on `{a, b}`. So the ear rank formula
(`BodyHingeFramework.finrank_span_rigidityRows_ear_eq`) gives the rank `5 (k + 2) − 6 + λ`, where
`λ ≥ min (k + 2) 6` is the dimension of the span of all the hinges
(`card_le_finrank_of_linearIndependent_pointJoin`). The partition into single bodies gives
`def ≥ max 0 (k − 4)`, so the rank is at least the target (`Graph.hasLiftedRank_of_exists`). -/
theorem _root_.Graph.HasLiftedRank.of_cycle_of_certificate [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b : α} {e : Fin (k + 1) → β} {f : β}
    (hk : 1 ≤ k) (hcover : V(G) = {a, b} ∪ Set.range x) (hinj : Function.Injective x)
    (hxa : ∀ i, x i ≠ a) (hxb : ∀ i, x i ≠ b) (hab : a ≠ b) (hf : G.IsLink f a b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (honly : ∀ g u w, G.IsLink g u w → (∀ i, g ≠ e i) → g = f)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = min (k + 2) 6)
    (u w : ι → α) (g : ι → β) (hg : ∀ i, G.IsLink (g i) (u i) (w i))
    (q₀ : α × Fin 2 → K) (zs : α → K)
    (hli : LinearIndependent K
      (fun i => pointJoin (pencilConfigPoint q₀ zs (u i)) (pencilConfigPoint q₀ zs (w i)))) :
    G.HasLiftedRank K := by
  have : Fintype α := Fintype.ofFinite α
  have : Inhabited α := ⟨a⟩
  have hpv := pathVertex_injective hinj hxa hxb hab
  set V₁ : Set α := {a, b} with hV₁
  have hxV₁ : ∀ i, x i ∉ V₁ := by
    intro i h
    rcases h with h | h
    exacts [hxa i h, hxb i h]
  have hsep : ∀ g u w, G.IsLink g u w → (∀ i, g ≠ e i) → u ∈ V₁ ∧ w ∈ V₁ := by
    intro g' u' w' hg' hge
    have := honly g' u' w' hg' hge
    subst this
    rcases hg'.eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
  -- every closed neighbourhood has at most three members
  have hN3 : ∀ v ∈ V(G), (G.closedNbhd v).ncard ≤ 3 := by
    intro v hv
    rw [hcover] at hv
    obtain ⟨hNa, hNb⟩ := G.closedNbhd_cycle_subset hk hinj hxa hxb hab hf hpath honly
    rcases hv with (rfl | rfl) | ⟨i, rfl⟩
    · exact (Set.ncard_le_ncard hNa (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (Set.ncard_pair_le _ _)))
    · exact (Set.ncard_le_ncard hNb (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (Set.ncard_pair_le _ _)))
    · exact G.ncard_closedNbhd_ear_le_three hinj hxV₁ (Or.inl rfl) (Or.inr rfl) hpath hsep i
  -- loopless, and three members in every closed neighbourhood
  have hloop : G.Loopless := by
    refine ⟨fun g v hg => ?_⟩
    by_cases hge : ∃ i, g = e i
    · obtain ⟨i, rfl⟩ := hge
      rcases hg.eq_and_eq_or_eq_and_eq (hpath i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hpv (h1.symm.trans h2)
        exact absurd (congrArg Fin.val this) (by simp)
      · have := hpv (h1.symm.trans h2)
        exact absurd (congrArg Fin.val this) (by simp)
    · have := honly g v v hg (fun i h => hge ⟨i, h⟩)
      subst this
      rcases hg.eq_and_eq_or_eq_and_eq hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
  have h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard := by
    intro v hv
    rw [hcover] at hv
    have hmem : ∀ {y₁ y₂ y₃ : α}, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → y₁ ∈ G.closedNbhd v →
        y₂ ∈ G.closedNbhd v → y₃ ∈ G.closedNbhd v → 3 ≤ (G.closedNbhd v).ncard := by
      intro y₁ y₂ y₃ h12 h13 h23 m1 m2 m3
      have hsub : ({y₁, y₂, y₃} : Set α) ⊆ G.closedNbhd v := by
        rintro _ (rfl | rfl | rfl) <;> assumption
      calc 3 = ({y₁, y₂, y₃} : Set α).ncard := by
            rw [Set.ncard_eq_three.mpr ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩]
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    rcases hv with (rfl | rfl) | ⟨i, rfl⟩
    · exact hmem hab (fun h => hxa _ h.symm) (fun h => hxb _ h.symm) (Or.inl rfl) (Or.inr ⟨f, hf⟩)
        (Or.inr ⟨_, ear_isLink_first hpath hk⟩)
    · exact hmem hab.symm (fun h => hxb _ h.symm) (fun h => hxa _ h.symm) (Or.inl rfl)
        (Or.inr ⟨f, hf.symm⟩) (Or.inr ⟨_, (ear_isLink_last hpath hk).symm⟩)
    · have hl1 := hpath ⟨i.val + 1, (by omega)⟩
      have hl0 := hpath ⟨i.val, (by omega)⟩
      have hxi : pathVertex a x b (Fin.castSucc ⟨i.val + 1, (by omega)⟩) = x i :=
        pathVertex_eq_of_val_eq_succ a x b (by simp)
      have hxi' : pathVertex a x b (Fin.succ ⟨i.val, (by omega)⟩) = x i :=
        pathVertex_eq_of_val_eq_succ a x b (by simp)
      rw [hxi] at hl1
      rw [hxi'] at hl0
      refine hmem (y₁ := x i) (y₂ := pathVertex a x b (Fin.succ ⟨i.val + 1, (by omega)⟩))
        (y₃ := pathVertex a x b (Fin.castSucc ⟨i.val, (by omega)⟩)) ?_ ?_ ?_ (Or.inl rfl)
        (Or.inr ⟨_, hl1⟩) (Or.inr ⟨_, hl0.symm⟩)
      · rw [← hxi]; exact fun h => absurd (congrArg Fin.val (hpv h)) (by simp)
      · rw [← hxi]; exact fun h => absurd (congrArg Fin.val (hpv h)) (by simp)
      · exact fun h => absurd (congrArg Fin.val (hpv h))
          (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  obtain ⟨Pm, hPm, hmain⟩ := G.exists_mvPolynomial_isMinLiftingPicture (K := K) hloop h3
  obtain ⟨Plam, hPlam₀, hPlam⟩ := exists_mvPolynomial_linearIndependent_pointJoin_picture zs u w hli
  have hPlamne : Plam ≠ 0 := fun h => hPlam₀ (by rw [h, map_zero])
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero (mul_ne_zero hPm hPlamne)
  rw [map_mul] at hq
  have hqmain := hmain q (left_ne_zero_of_mul hq)
  have hliq := hPlam q (right_ne_zero_of_mul hq)
  set ends := G.endsOf with hendsdef
  have hends : Graph.RecordsLinks G ends := Graph.recordsLinks_endsOf G
  -- every height on `V(G)` is a lifting height of the cycle
  set z := Graph.liftingRestrict V(G) zs with hzdef
  have hz : z ∈ G.liftingSpace q := by
    refine ⟨fun w hw => by simp [hzdef, Graph.liftingRestrict_apply, hw], fun v hv => ?_⟩
    exact hqmain.1.exists_dotProduct_of_ncard_closedNbhd_le_three hv (hN3 v hv) z
  have hliz : LinearIndependent K
      (fun i => pointJoin (pencilConfigPoint q z (u i)) (pencilConfigPoint q z (w i))) := by
    have heq : ∀ y ∈ V(G), pencilConfigPoint q z y = pencilConfigPoint q zs y :=
      fun y hy => funext fun t => pencilConfigPoint_liftingRestrict V(G) q zs hy t
    have hfun : (fun i => pointJoin (pencilConfigPoint q z (u i)) (pencilConfigPoint q z (w i)))
        = fun i => pointJoin (pencilConfigPoint q zs (u i)) (pencilConfigPoint q zs (w i)) := by
      funext i
      rw [heq _ (hg i).left_mem, heq _ (hg i).right_mem]
    rw [hfun]; exact hliq
  -- the ear rank formula at `V₁ = {a, b}`
  set F := (PanelHingeFramework.ofNormals (k := 2) G ends
    (fun p => pencilConfigPoint q z p.1 p.2)).toBodyHinge with hFdef
  have hC : ∀ i, F.supportExtensor (e i) ≠ 0 :=
    fun i => hqmain.1.supportExtensor_ne_zero hends z (hpath i)
  have hear := BodyHingeFramework.finrank_span_rigidityRows_ear_eq F hinj hxV₁ (Or.inl rfl)
    (Or.inr rfl) hab hpath hsep hC
  -- the edge side: a one-hinge path
  set P := G.induce V₁ with hPdef
  have hpathP : ∀ i : Fin (0 + 1), P.IsLink ((fun _ => f) i)
      (pathVertex a (Fin.elim0 : Fin 0 → α) b i.castSucc)
      (pathVertex a (Fin.elim0 : Fin 0 → α) b i.succ) := by
    intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have h0 : pathVertex a (Fin.elim0 : Fin 0 → α) b (Fin.castSucc (0 : Fin (0 + 1))) = a :=
      pathVertex_zero _ _ _
    have h1 : pathVertex a (Fin.elim0 : Fin 0 → α) b (Fin.succ (0 : Fin (0 + 1))) = b :=
      pathVertex_last _ _ _
    rw [h0, h1]
    exact ⟨hf, Or.inl rfl, Or.inr rfl⟩
  have honlyP : ∀ g u w, P.IsLink g u w → ∃ i : Fin (0 + 1), g = (fun _ => f) i := by
    rintro g' u' w' ⟨hg', hu', hw'⟩
    refine ⟨0, honly g' u' w' hg' (fun i hi => ?_)⟩
    subst hi
    rcases hg'.eq_and_eq_or_eq_and_eq (hpath i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases pathVertex_cases a x b i.succ with ⟨h0, -⟩ | ⟨j, -, hj⟩ | ⟨h0, -⟩
      · simp only [Fin.val_succ] at h0; omega
      · rw [hj] at h2; exact hxV₁ j (h2 ▸ hw')
      · rcases pathVertex_cases a x b i.castSucc with ⟨h0', -⟩ | ⟨j, -, hj⟩ | ⟨h0', -⟩
        · simp only [Fin.val_succ, Fin.val_castSucc] at h0 h0'; omega
        · rw [hj] at h1; exact hxV₁ j (h1 ▸ hu')
        · simp only [Fin.val_castSucc] at h0'; omega
    · rcases pathVertex_cases a x b i.succ with ⟨h0, -⟩ | ⟨j, -, hj⟩ | ⟨h0, -⟩
      · simp only [Fin.val_succ] at h0; omega
      · rw [hj] at h1; exact hxV₁ j (h1 ▸ hu')
      · rcases pathVertex_cases a x b i.castSucc with ⟨h0', -⟩ | ⟨j, -, hj⟩ | ⟨h0', -⟩
        · simp only [Fin.val_succ, Fin.val_castSucc] at h0 h0'; omega
        · rw [hj] at h2; exact hxV₁ j (h2 ▸ hw')
        · simp only [Fin.val_castSucc] at h0'; omega
  have hCf : F.supportExtensor f ≠ 0 := hqmain.1.supportExtensor_ne_zero hends z hf
  have hFV₁ : F.graph.induce V₁ = P := by
    rw [hFdef, PanelHingeFramework.toBodyHinge_graph, PanelHingeFramework.ofNormals_graph, ← hPdef]
  have hrankP : Module.finrank K (Submodule.span K
      (⟨F.graph.induce V₁, F.supportExtensor⟩ : BodyHingeFramework K 2 α β).rigidityRows) = 5 := by
    rw [hFV₁]
    have h1 := BodyHingeFramework.finrank_span_rigidityRows_path_le P F.supportExtensor hpathP
      honlyP (fun _ => hCf)
    have h2 := BodyHingeFramework.le_finrank_span_rigidityRows_path P F.supportExtensor
      (x := (Fin.elim0 : Fin 0 → α)) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hab
      hpathP honlyP (fun _ => hCf)
    have hs : screwDim 2 = 6 := rfl
    rw [hs] at h1 h2
    exact le_antisymm h1 h2
  have hrelP : (⟨F.graph.induce V₁, F.supportExtensor⟩ : BodyHingeFramework K 2 α β).relScrews a b
      = Submodule.span K {F.supportExtensor f} := by
    rw [hFV₁]
    have hpvP := pathVertex_injective (x := (Fin.elim0 : Fin 0 → α)) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) hab
    rw [le_antisymm (BodyHingeFramework.relScrews_path_le_span_range P F.supportExtensor hpathP)
      (BodyHingeFramework.span_range_le_relScrews_path P F.supportExtensor hpvP hpathP honlyP)]
    congr 1
    ext y
    simp [eq_comm]
  rw [hrankP, hrelP] at hear
  -- the span of all hinges has dimension at least `min (k + 2) 6`
  have hdim := card_le_finrank_of_linearIndependent_pointJoin hends (pencilConfigPoint q z) u w g
    hg hliz (Submodule.span K {F.supportExtensor f}
      ⊔ Submodule.span K (Set.range (F.supportExtensor ∘ e))) (by
      intro i
      by_cases hge : ∃ j, g i = e j
      · obtain ⟨j, hj⟩ := hge
        rw [hj]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
      · rw [honly _ _ _ (hg i) (fun j h => hge ⟨j, h⟩)]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  rw [hcard] at hdim
  -- the deficiency: the partition into singletons
  have hVcard : V(G).ncard = k + 2 := by
    rw [hcover, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hab,
      Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    · ring
    · refine Set.disjoint_left.mpr ?_
      rintro _ (rfl | rfl) ⟨i, hi⟩
      exacts [hxa i hi, hxb i hi]
  have hE : E(G) ⊆ insert f (Set.range e) := by
    intro g' hg'
    obtain ⟨u', w', hl⟩ := G.exists_isLink_of_mem_edgeSet hg'
    by_cases hge : ∃ j, g' = e j
    · obtain ⟨j, rfl⟩ := hge; exact Or.inr ⟨j, rfl⟩
    · exact Or.inl (honly _ _ _ hl (fun j h => hge ⟨j, h⟩))
  have hre : (Set.range e).ncard ≤ k + 1 := (Set.ncard_range_le e).trans (by simp)
  have hEcard : E(G).ncard ≤ k + 2 :=
    (Set.ncard_le_ncard hE (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
      (by omega))
  have hdef0 : (0 : ℤ) ≤ G.deficiency 3 := G.deficiency_nonneg 3 ⟨a, hcover ▸ Or.inl (Or.inl rfl)⟩
  have hdef1 : (k : ℤ) - 4 ≤ G.deficiency 3 := by
    have hp := G.partitionDef_le_deficiency 3 id
    have hnp : G.numParts id = k + 2 := by rw [Graph.numParts, Set.image_id, hVcard]
    have hce : (G.crossingEdges id).ncard ≤ k + 2 :=
      (Set.ncard_le_ncard (fun g' (hg' : g' ∈ G.crossingEdges id) => hg'.1)
        (Set.toFinite _)).trans hEcard
    rw [Graph.partitionDef, hnp] at hp
    have hb3 : (Graph.bodyBarDim 3 : ℤ) = 6 := rfl
    rw [hb3] at hp
    have hce' : ((G.crossingEdges id).ncard : ℤ) ≤ k + 2 := by exact_mod_cast hce
    push_cast at hp
    linarith
  refine Graph.hasLiftedRank_of_exists ⟨a, hcover ▸ Or.inl (Or.inl rfl)⟩ ends hends hqmain hz ?_
  have hs : (screwDim 2 : ℤ) = 6 := rfl
  have e1 : (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = (5 : ℕ) + ((screwDim 2 : ℤ) - 1) * (k + 1)
        + (Module.finrank K ↥(Submodule.span K {F.supportExtensor f}
            ⊔ Submodule.span K (Set.range (F.supportExtensor ∘ e))) : ℤ) - (screwDim 2 : ℤ) := hear
  rw [e1, hs, hVcard]
  have hdim' : (min (k + 2) 6 : ℕ) ≤ Module.finrank K ↥(Submodule.span K {F.supportExtensor f}
      ⊔ Submodule.span K (Set.range (F.supportExtensor ∘ e))) := hdim
  rcases le_total (k + 2) 6 with hk6 | hk6
  · rw [min_eq_left hk6] at hdim'
    have : ((k + 2 : ℕ) : ℤ) ≤ (Module.finrank K ↥(Submodule.span K {F.supportExtensor f}
      ⊔ Submodule.span K (Set.range (F.supportExtensor ∘ e))) : ℤ) := by exact_mod_cast hdim'
    push_cast at this ⊢
    linarith
  · rw [min_eq_right hk6] at hdim'
    have : ((6 : ℕ) : ℤ) ≤ (Module.finrank K ↥(Submodule.span K {F.supportExtensor f}
      ⊔ Submodule.span K (Set.range (F.supportExtensor ∘ e))) : ℤ) := by exact_mod_cast hdim'
    push_cast at this ⊢
    linarith

end CombinatorialRigidity.Molecular
