/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Reduction
public import CombinatorialRigidity.SpaceForms.BodyPosition

/-!
# The molecular conjecture by velocities, in `K^d` (`sec:space-bodies-theorems`)

Let `G` be a finite multigraph with at least one body, `d ≥ 2` and `D = (d + 1).choose 2`. A
framework on `G` in `K^d` has at each edge `e` a hinge `ℓ e`, a flat of codimension two. Its motions
are the families of rigid fields of `K^d`, one for each body, that agree on the hinges
(`bodyMotions`). The main theorems (`thm:bodies-euclidean`):

* `add_deficiency_le_finrank_bodyMotions`: the motions of every framework have dimension at least
  `D + def(G̃)`, where `def(G̃)` is the largest value of `D (|P| - 1) - (D - 1) d_G(P)` over the
  partitions `P` of the bodies (`Graph.deficiency`);
* `exists_hasPanels_finrank_bodyMotions_eq`: over an infinite field, some framework with panels has
  exactly this dimension;
* `exists_hasPencils_finrank_bodyMotions_eq`: for `d ≥ 3`, some framework with pencils has;
* `exists_bodyRigid_hasPanels_and_hasPencils` (`cor:molecular-euclidean`), the molecular conjecture:
  if some framework on `G` is rigid, then one with panels is, and for `d ≥ 3` one with pencils.

No screw and no extensor occurs in these statements. They are proved from the library's theorems on
screws by way of the projective motions (`thm:projective-body-count`:
`add_deficiency_le_finrank_projectiveBodyMotions`, `exists_finrank_projectiveBodyMotions_eq`).

The theorem on general hinges is due to Tay (1989) and Whiteley (1988). Panels were conjectured by
Tay and Whiteley (1984); the conjecture was proved by Jackson and Jordán (2008) for `d = 2` and by
Katoh and Tanigawa (2011) for all `d`. Pencils are `Graph.graded_pencil_realization_theorem`.
-/

@[expose] public section

open Module Matrix
open scoped Graph

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {α β : Type*} [Finite α] [Finite β] {d : ℕ}

/-! ## The count without a metric -/

/-- **The lower bound without a metric** (`thm:projective-body-count`): for hinges of codimension
two, the projective motions have dimension at least `D + def(G̃)`. -/
theorem add_deficiency_le_finrank_projectiveBodyMotions [Nonempty α] (hd : 2 ≤ d) (G : Graph α β)
    {H : β → Submodule K (Fin (d + 1) → K)} (hH : ∀ e ∈ E(G), finrank K (H e) + 2 = d + 1) :
    ((d + 1).choose 2 : ℤ) + G.deficiency d ≤ finrank K (projectiveBodyMotions G H) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- the framework whose extensors are those of bases of the hinges
  have h : ∀ e, ∃ z : Fin k → Fin (k + 2) → K, e ∈ E(G) →
      LinearIndependent K z ∧ Submodule.span K (Set.range z) = H e := fun e => by
    by_cases he : e ∈ E(G)
    · let b := finBasisOfFinrankEq K (H e) (show finrank K (H e) = k by have := hH e he; omega)
      refine ⟨fun i => (b i).1, fun _ =>
        ⟨b.linearIndependent.map' (H e).subtype (H e).ker_subtype, ?_⟩⟩
      have h1 := congrArg (Submodule.map (H e).subtype) b.span_eq
      rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h1
    · exact ⟨0, fun h => absurd h he⟩
  choose z hz using h
  let F : BodyHingeFramework K k α β := ⟨G, fun e => extensorScrew (z e)⟩
  have hF0 : ∀ e ∈ E(G), F.supportExtensor e ≠ 0 := fun e he h0 =>
    (extensor_ne_zero_iff_linearIndependent (z e)).2 (hz e he).1 (congrArg ScrewSpace.val h0)
  have h1 := F.screwDim_add_deficiency_le_finrank_infinitesimalMotions fun e _ _ h _ =>
    hF0 e h.edge_mem
  rw [(screwMotionsEquiv F fun e he => ⟨hF0 e he, z e, rfl⟩).finrank_eq] at h1
  rwa [projectiveBodyMotions_congr (H' := H) fun e he =>
    (hingeSpace_extensorScrew (hz e he).1).trans (hz e he).2] at h1

/-- **Pencils at the lower bound, without a metric** (`thm:projective-body-count`): over an infinite
field there are hinges `H e` of codimension two, and at each body `a` a hyperplane `P a` and a
subspace `Q a` of codimension three in it, such that `Q a ≤ H e ≤ P a` for each edge `e` at `a`, and
the projective motions have dimension `D + def(G̃)`. -/
theorem exists_finrank_projectiveBodyMotions_eq (K : Type*) [Field K] [Infinite K] [Nonempty α]
    (hd : 2 ≤ d) {G : Graph α β} (hV : V(G) = Set.univ) :
    ∃ (H : β → Submodule K (Fin (d + 1) → K)) (P Q : α → Submodule K (Fin (d + 1) → K)),
      (∀ e ∈ E(G), finrank K (H e) + 2 = d + 1) ∧
      (∀ a, finrank K (P a) + 1 = d + 1 ∧ finrank K (Q a) + 3 = d + 1 ∧ Q a ≤ P a) ∧
      (∀ e a b, G.IsLink e a b → Q a ≤ H e ∧ H e ≤ P a) ∧
      (finrank K (projectiveBodyMotions G H) : ℤ) = (d + 1).choose 2 + G.deficiency d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨F, normal, plane, ⟨⟨rfl, hn, h0, hin⟩, hplane, hmem, hthr⟩, hr⟩ :=
    (Graph.graded_pencil_realization_theorem (K := K) (m := m) (G := G)
      (hV ▸ Set.univ_nonempty)).1
  have hV' : ∀ a, a ∈ V(F.graph) := fun a => hV ▸ Set.mem_univ a
  have hC : ∀ e ∈ E(F.graph), F.supportExtensor e ≠ 0 ∧
      ∃ z : Fin (m + 1) → _, (F.supportExtensor e).val = extensor z := fun e he => by
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet he
    obtain ⟨⟨z, hz, -⟩, -⟩ := hin e a b hab
    exact ⟨h0 e, z, hz⟩
  refine ⟨fun e => hingeSpace (F.supportExtensor e), fun a => dotPerp (K ∙ normal a),
    fun a => dotPerp (plane a), fun e he => ?_, fun a => ⟨?_, ?_, ?_⟩,
    fun e a b hab => ⟨?_, ?_⟩, ?_⟩ <;> beta_reduce
  · obtain ⟨hC0, z, hz⟩ := hC e he
    rw [hingeSpace_eq_span hC0 hz,
      finrank_span_eq_card (linearIndependent_of_val_eq_extensor hC0 hz).1, Fintype.card_fin]
  · rw [finrank_dotPerp_span_singleton_of_ne_zero (hn a (hV' a))]
  · have := finrank_dotPerp (plane a)
    rw [hplane a (hV' a)] at this
    exact (congrArg (· + 3) this).trans (by omega)
  · exact dotPerp_antitone ((Submodule.span_singleton_le_iff_mem _ _).2 (hmem a (hV' a)))
  · obtain ⟨⟨z, hz, h⟩, -⟩ := hthr e a b hab
    rwa [hingeSpace_eq_span (h0 e) hz]
  · obtain ⟨⟨z, hz, h⟩, -⟩ := hin e a b hab
    rw [hingeSpace_eq_span (h0 e) hz, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_dotPerp_span_singleton.2 (h i)
  · have h1 := F.finrank_span_rigidityRows_add_finrank_infinitesimalMotions
    rw [← (screwMotionsEquiv F hC).finrank_eq]
    rw [hV, Set.ncard_univ] at hr
    zify at h1
    rw [hr] at h1
    linear_combination h1

/-- **Pencils with points in `X` at the lower bound**: if vectors can be moved into `X`, the
subspaces of `exists_finrank_projectiveBodyMotions_eq` can be chosen to have points in `X`. Only for
`d = 2` the `Q a` have none, as then they are zero. -/
theorem IsMovable.exists_finrank_eq [Infinite K] [Nonempty α] {X : Set (Fin (d + 1) → K)}
    (hX : IsMovable X) (hd : 2 ≤ d) {G : Graph α β} (hV : V(G) = Set.univ) :
    ∃ (H : β → Submodule K (Fin (d + 1) → K)) (P Q : α → Submodule K (Fin (d + 1) → K)),
      (∀ e ∈ E(G), IsFlatIn X 2 (H e)) ∧
      (∀ a, IsFlatIn X 1 (P a) ∧ (3 ≤ d → IsFlatIn X 3 (Q a)) ∧ Q a ≤ P a) ∧
      (∀ e a b, G.IsLink e a b → Q a ≤ H e ∧ H e ≤ P a) ∧
      (finrank K (projectiveBodyMotions G H) : ℤ) = (d + 1).choose 2 + G.deficiency d := by
  obtain ⟨H, P, Q, hH, hPQ, hl, hr⟩ := exists_finrank_projectiveBodyMotions_eq K hd hV
  have hne : ∀ W : Submodule K (Fin (d + 1) → K), 0 < finrank K W → ∃ z ∈ W, z ≠ 0 := fun W hW =>
    W.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 hW)
  -- a nonzero vector in each hinge, and one in each `P a`, if possible in `Q a`
  have h1 : ∀ e ∈ E(G), ∃ z ∈ H e, z ≠ 0 := fun e he => hne _ (by have := hH e he; omega)
  have h2 : ∀ a, ∃ w ∈ P a, w ≠ 0 ∧ (3 ≤ d → w ∈ Q a) := fun a => by
    obtain ⟨hP, hQ, hle⟩ := hPQ a
    by_cases h3 : 3 ≤ d
    · obtain ⟨w, hw, h0⟩ := hne (Q a) (by omega)
      exact ⟨w, hle hw, h0, fun _ => hw⟩
    · obtain ⟨w, hw, h0⟩ := hne (P a) (by omega)
      exact ⟨w, hw, h0, fun h => absurd h h3⟩
  choose! z hz hz0 using h1
  choose w hw hw0 hwQ using h2
  obtain ⟨g, hg, h3⟩ := hX (z '' E(G) ∪ Set.range w) (Set.toFinite _) (by
    rintro (⟨e, he, h⟩ | ⟨a, h⟩)
    exacts [hz0 e he h, hw0 a h])
  have key : ∀ {W : Submodule K (Fin (d + 1) → K)} {k : ℕ} {y}, y ∈ W →
      (∃ c : K, c • g *ᵥ y ∈ X) → finrank K W + k = d + 1 →
      IsFlatIn X k (W.map g.mulVecLin) := fun {W k y} hy ⟨c, hc⟩ hW =>
    ⟨⟨_, hc, Submodule.smul_mem _ c ⟨y, hy, rfl⟩⟩, by rwa [finrank_map_mulVecLin hg]⟩
  have h4 : ∀ a, ∃ c : K, c • g *ᵥ w a ∈ X := fun a => h3 _ (Or.inr ⟨a, rfl⟩)
  refine ⟨fun e => (H e).map g.mulVecLin, fun a => (P a).map g.mulVecLin,
    fun a => (Q a).map g.mulVecLin,
    fun e he => key (hz e he) (h3 _ (Or.inl ⟨e, he, rfl⟩)) (hH e he),
    fun a => ⟨key (hw a) (h4 a) (hPQ a).1, fun h => key (hwQ a h) (h4 a) (hPQ a).2.1,
      Submodule.map_mono (hPQ a).2.2⟩,
    fun e a b hab => ⟨Submodule.map_mono (hl e a b hab).1, Submodule.map_mono (hl e a b hab).2⟩, ?_⟩
  rw [← (projectiveBodyMotionsMapEquiv hg G H).finrank_eq, hr]

/-! ## The theorems in `K^d` -/

/-- **Bodies and hinges in `K^d`, the lower bound** (`thm:bodies-euclidean`). The hinges are any
flats of codimension two. Then the space of motions has dimension at least `D + def(G̃)`, with
`D = (d + 1).choose 2`. -/
theorem add_deficiency_le_finrank_bodyMotions [Nonempty α] (hd : 2 ≤ d) (G : Graph α β)
    {ℓ : β → AffineSubspace K (Fin d → K)} (hℓ : ∀ e ∈ E(G), IsFlat 2 (ℓ e)) :
    ((d + 1).choose 2 : ℤ) + G.deficiency d ≤ finrank K (bodyMotions G ℓ) := by
  rw [← (bodyMotionsEquiv G ℓ).finrank_eq]
  refine add_deficiency_le_finrank_projectiveBodyMotions hd G fun e he => ?_
  have h := (hℓ e he).2
  rw [finrank_homogenizeSpan (hℓ e he).1]
  omega

/-- A framework in `K^d` at the lower bound, with panels, and with pencils if `d ≥ 3`. -/
private theorem exists_finrank_bodyMotions_eq (K : Type*) [Field K] [Infinite K] [Nonempty α]
    (hd : 2 ≤ d) {G : Graph α β} (hV : V(G) = Set.univ) :
    ∃ ℓ : β → AffineSubspace K (Fin d → K), (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ HasPanels G ℓ ∧
      (3 ≤ d → HasPencils G ℓ) ∧
      (finrank K (bodyMotions G ℓ) : ℤ) = (d + 1).choose 2 + G.deficiency d := by
  obtain ⟨H, P, Q, hH, hPQ, hl, hr⟩ :=
    (isMovable_range_homogenize (K := K) (d := d)).exists_finrank_eq hd hV
  have hP : ∀ a, IsFlat 1 (affinePart (P a)) := fun a => (hPQ a).1.isFlat_affinePart
  refine ⟨fun e => affinePart (H e), fun e he => (hH e he).isFlat_affinePart,
    ⟨fun a => affinePart (P a), hP, fun e a b hab => affinePart_mono (hl e a b hab).2⟩,
    fun h => ⟨fun a => affinePart (P a), fun a => affinePart (Q a),
      fun a => ⟨hP a, ((hPQ a).2.1 h).isFlat_affinePart, affinePart_mono (hPQ a).2.2⟩,
      fun e a b hab => ⟨affinePart_mono (hl e a b hab).1, affinePart_mono (hl e a b hab).2⟩⟩, ?_⟩
  rw [← (bodyMotionsEquiv G _).finrank_eq, ← hr,
    projectiveBodyMotions_congr fun e he => homogenizeSpan_affinePart (hH e he).1]

variable [Nonempty α]

/-- **The molecular theorem in `K^d`, by velocities** (`thm:bodies-euclidean`; Katoh and Tanigawa,
Theorem 5.6; Jackson and Jordán for `d = 2`): over an infinite field some framework on `G`, in which
the hinges of each body lie in one hyperplane, has a space of motions of dimension exactly
`D + def(G̃)`, the least possible (`add_deficiency_le_finrank_bodyMotions`). -/
theorem exists_hasPanels_finrank_bodyMotions_eq (K : Type*) [Field K] [Infinite K] (hd : 2 ≤ d)
    {G : Graph α β} (hV : V(G) = Set.univ) :
    ∃ ℓ : β → AffineSubspace K (Fin d → K), (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ HasPanels G ℓ ∧
      (finrank K (bodyMotions G ℓ) : ℤ) = (d + 1).choose 2 + G.deficiency d :=
  let ⟨ℓ, h1, h2, _, h3⟩ := exists_finrank_bodyMotions_eq K hd hV
  ⟨ℓ, h1, h2, h3⟩

/-- **The pencil theorem in `K^d`, by velocities** (`thm:bodies-euclidean`): for `d ≥ 3`, over an
infinite field, some framework on `G`, in which the hinges of each body lie in one hyperplane and
contain one flat of codimension three, has a space of motions of dimension exactly `D + def(G̃)`. In
space, the hinges of each body are lines of one plane through one point. -/
theorem exists_hasPencils_finrank_bodyMotions_eq (K : Type*) [Field K] [Infinite K] (hd : 3 ≤ d)
    {G : Graph α β} (hV : V(G) = Set.univ) :
    ∃ ℓ : β → AffineSubspace K (Fin d → K), (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ HasPencils G ℓ ∧
      (finrank K (bodyMotions G ℓ) : ℤ) = (d + 1).choose 2 + G.deficiency d :=
  let ⟨ℓ, h1, _, h2, h3⟩ := exists_finrank_bodyMotions_eq K (by omega) hV
  ⟨ℓ, h1, h2 hd, h3⟩

/-- **The molecular conjecture in `K^d`, by velocities** (`cor:molecular-euclidean`; conjectured by
Tay and Whiteley, proved by Katoh and Tanigawa), with pencils: if some framework on `G` is rigid,
then some framework with panels is rigid, and for `d ≥ 3` some framework with pencils. -/
theorem exists_bodyRigid_hasPanels_and_hasPencils [Infinite K] (hd : 2 ≤ d) {G : Graph α β}
    (hV : V(G) = Set.univ)
    (h : ∃ ℓ : β → AffineSubspace K (Fin d → K), (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ BodyRigid G ℓ) :
    (∃ ℓ : β → AffineSubspace K (Fin d → K),
      (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ HasPanels G ℓ ∧ BodyRigid G ℓ) ∧
    (3 ≤ d → ∃ ℓ : β → AffineSubspace K (Fin d → K),
      (∀ e ∈ E(G), IsFlat 2 (ℓ e)) ∧ HasPencils G ℓ ∧ BodyRigid G ℓ) := by
  obtain ⟨ℓ, hℓ, hr⟩ := h
  have h1 := add_deficiency_le_finrank_bodyMotions hd G hℓ
  have h2 := (bodyRigid_iff_finrank_le G ℓ).1 hr
  obtain ⟨ℓ', hℓ', hP, hQ, h3⟩ := exists_finrank_bodyMotions_eq K hd hV
  have h4 : BodyRigid G ℓ' := (bodyRigid_iff_finrank_le G ℓ').2 (by omega)
  exact ⟨⟨ℓ', hℓ', hP, h4⟩, fun h => ⟨ℓ', hℓ', hQ h, h4⟩⟩

end CombinatorialRigidity.SpaceForms
