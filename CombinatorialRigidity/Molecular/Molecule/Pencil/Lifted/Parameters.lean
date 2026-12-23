/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.LiftingSpaceDimension

/-!
# How many parameters the pencil realizations have

In a pencil realization the points of four members of a closed neighbourhood have determinant zero
(`det_point_eq_zero_of_mem_closedNbhd`), so where a closed neighbourhood has at least four members
the point families of pencil realizations lie in the zero set of one nonzero polynomial
(`Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization`).

The lifting space has dimension at most `|V(G)|` at every picture, with equality at an admissible
picture exactly when every closed neighbourhood has three members
(`Graph.finrank_liftingSpace_le_ncard`,
`Graph.IsAdmissiblePicture.finrank_liftingSpace_eq_ncard_iff`). With
`Graph.exists_mvPolynomial_finrank_liftingSpace_eq` at a non-root over `ℚ`, this gives
`3 + def₂(G) ≤ |V(G)|`, with equality exactly when every closed neighbourhood has three members
(`Graph.three_add_deficiency_le_ncard`, `Graph.three_add_deficiency_eq_ncard_iff`).
-/

@[expose] public section

open scoped Matrix Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-- **Four members of a closed neighbourhood have dependent points**
(`lem:pencil-closed-nbhd-det`; a body and three of its neighbours, when it has three): in a pencil
realization the `4 × 4` determinant of their points is zero, as `normal v ≠ 0` is orthogonal to all
of them. -/
theorem det_point_eq_zero_of_mem_closedNbhd
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point) {v : α} (hv : v ∈ V(G))
    {t : Fin 4 → α} (ht : ∀ i, t i ∈ G.closedNbhd v) :
    (Matrix.of fun i => point (t i)).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨normal v, h.1.2.1 v hv, ?_⟩
  funext i
  exact dotProduct_normal_eq_zero_of_mem_closedNbhd h hv (ht i)

/-- **The point families of pencil realizations lie in the zero set of one nonzero polynomial**
(`lem:pencil-closed-nbhd-det`) where a closed neighbourhood has at least four members: `P` is the
determinant of the matrix of variables of four of them. -/
theorem _root_.Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization
    {G : Graph α β} {v : α} (h4 : 4 ≤ (G.closedNbhd v).ncard) :
    ∃ P : MvPolynomial (α × Fin 4) K, P ≠ 0 ∧
      ∀ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
        HasPencilPanelRealization G F normal point →
        MvPolynomial.eval (fun x : α × Fin 4 => point x.1 x.2) P = 0 := by
  classical
  obtain ⟨t, htinj, ht⟩ := Set.exists_injective_fin_of_le_ncard h4
  have hv : v ∈ V(G) := by
    by_contra hv
    have h01 : t 0 = t 1 := by
      rcases ht 0 with h0 | ⟨e, he⟩
      · rcases ht 1 with h1 | ⟨e, he⟩
        · rw [h0, h1]
        · exact absurd he.left_mem hv
      · exact absurd he.left_mem hv
    exact absurd (htinj h01) (by decide)
  set M : Matrix (Fin 4) (Fin 4) (MvPolynomial (α × Fin 4) K) :=
    Matrix.of fun i j => MvPolynomial.X (t i, j) with hM
  refine ⟨M.det, ?_, fun F normal point h => ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval fun x : α × Fin 4 => if t x.2 = x.1 then (1 : K) else 0)
      h0
    rw [RingHom.map_det, map_zero] at h1
    have hone : (MvPolynomial.eval fun x : α × Fin 4 =>
        if t x.2 = x.1 then (1 : K) else 0).mapMatrix M = 1 := by
      ext i j
      simp [hM, Matrix.one_apply, htinj.eq_iff, eq_comm]
    rw [hone, Matrix.det_one] at h1
    exact one_ne_zero h1
  · rw [RingHom.map_det]
    have hmap : (MvPolynomial.eval fun x : α × Fin 4 => point x.1 x.2).mapMatrix M =
        Matrix.of fun i => point (t i) := by
      ext i j
      simp [hM]
    rw [hmap]
    exact det_point_eq_zero_of_mem_closedNbhd h hv ht

/-- Restricting a height of `L(q)` to `V(G)` loses nothing, as the height vanishes off `V(G)`
(helper of `lem:pencil-lifting-space-dim-le`). -/
theorem _root_.Graph.injective_funLeft_domRestrict_liftingSpace (G : Graph α β)
    (q : α × Fin 2 → K) :
    Function.Injective
      ((LinearMap.funLeft K K (Subtype.val : V(G) → α)).domRestrict (G.liftingSpace q)) := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
  refine Subtype.ext (funext fun w => ?_)
  by_cases hw : w ∈ V(G)
  · exact congr_fun h ⟨w, hw⟩
  · exact (hz.1 w hw).trans (hz'.1 w hw).symm

/-- **The lifting space has dimension at most `|V(G)|`** (`lem:pencil-lifting-space-dim-le`), at
every picture over every field. -/
theorem _root_.Graph.finrank_liftingSpace_le_ncard [Finite α] (G : Graph α β)
    (q : α × Fin 2 → K) :
    Module.finrank K (G.liftingSpace q) ≤ V(G).ncard := by
  classical
  have : Fintype V(G) := Fintype.ofFinite _
  have h := LinearMap.finrank_le_finrank_of_injective
    (G.injective_funLeft_domRestrict_liftingSpace q)
  rwa [Module.finrank_fintype_fun_eq_card, ← Set.ncard_eq_card_coe] at h

/-- **The dimension of the lifting space is `|V(G)|` exactly when every height that vanishes off
`V(G)` is in `L(q)`** (`lem:pencil-lifting-space-dim-le`). -/
theorem _root_.Graph.finrank_liftingSpace_eq_ncard_iff [Finite α] (G : Graph α β)
    (q : α × Fin 2 → K) :
    Module.finrank K (G.liftingSpace q) = V(G).ncard ↔
      ∀ z : α → K, (∀ w ∉ V(G), z w = 0) → z ∈ G.liftingSpace q := by
  classical
  have : Fintype V(G) := Fintype.ofFinite _
  set ρ := (LinearMap.funLeft K K (Subtype.val : V(G) → α)).domRestrict (G.liftingSpace q)
    with hρ
  have hinj : Function.Injective ρ := G.injective_funLeft_domRestrict_liftingSpace q
  have hcard : Module.finrank K (V(G) → K) = V(G).ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_card_coe]
  rw [← LinearMap.finrank_range_of_inj hinj, ← hcard]
  constructor
  · intro h z hz
    have htop : LinearMap.range ρ = ⊤ := Submodule.eq_top_of_finrank_eq h
    obtain ⟨⟨z', hz'⟩, hzz'⟩ : (fun x : V(G) => z x) ∈ LinearMap.range ρ :=
      htop ▸ Submodule.mem_top
    have hz'z : z' = z := by
      funext w
      by_cases hw : w ∈ V(G)
      · exact congr_fun hzz' ⟨w, hw⟩
      · rw [hz'.1 w hw, hz w hw]
    exact hz'z ▸ hz'
  · intro h
    have htop : LinearMap.range ρ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro g
      refine ⟨⟨fun w => if hw : w ∈ V(G) then g ⟨w, hw⟩ else 0,
        h _ fun w hw => by simp [hw]⟩, ?_⟩
      funext x
      simp [hρ]
    rw [htop, finrank_top]

/-- **At an admissible picture, `dim L(q) = |V(G)|` exactly when every closed neighbourhood has
three members** (`lem:pencil-lifting-space-dim-le`). -/
theorem _root_.Graph.IsAdmissiblePicture.finrank_liftingSpace_eq_ncard_iff [Finite α]
    {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) :
    Module.finrank K (G.liftingSpace q) = V(G).ncard ↔
      ∀ v ∈ V(G), (G.closedNbhd v).ncard = 3 := by
  classical
  rw [G.finrank_liftingSpace_eq_ncard_iff q]
  constructor
  · intro h v hv
    by_contra hne
    have h3 := hq.three_le_ncard_closedNbhd hv
    obtain ⟨t, ht, hli⟩ := hq.2 v hv
    -- A member of the closed neighbourhood off the independent triple.
    obtain ⟨w, hwN, hwt⟩ : ∃ w ∈ G.closedNbhd v, w ∉ Set.range t := by
      by_contra hcon
      push Not at hcon
      have hle := Set.ncard_le_ncard (s := G.closedNbhd v) (t := Set.range t) hcon
        (Set.toFinite _)
      have hr : (Set.range t).ncard ≤ 3 := by simpa using Set.ncard_range_le t
      omega
    have hwV : w ∈ V(G) := Graph.closedNbhd_subset_vertexSet hv hwN
    have hz := h (Pi.single w 1) fun u hu =>
      Pi.single_eq_of_ne (by rintro rfl; exact hu hwV) _
    obtain ⟨c, hc⟩ := hz.2 v hv
    have hc0 : c = 0 := hli.eq_zero_of_forall_dotProduct_eq_zero fun i => by
      have hi := hc (t i) (ht i)
      rw [Pi.single_eq_of_ne fun hiw => hwt ⟨i, hiw⟩] at hi
      exact hi.symm
    have hw1 := hc w hwN
    rw [Pi.single_eq_same, hc0, zero_dotProduct] at hw1
    exact one_ne_zero hw1
  · intro h3 z hz
    refine ⟨hz, fun v hv => ?_⟩
    obtain ⟨t, ht, hli⟩ := hq.2 v hv
    have htinj : Function.Injective t := fun i j hij => hli.injective (by simp [hij])
    have hrange : Set.range t = G.closedNbhd v := by
      refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact ht i) ?_ (Set.toFinite _)
      rw [h3 v hv, Set.ncard_range_of_injective htinj, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hM : IsUnit (Matrix.of fun i => pencilPicturePoint q (t i)) :=
      (Matrix.linearIndependent_row_iff_isUnit
        (A := Matrix.of fun i => pencilPicturePoint q (t i))).mp hli
    obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM fun i => z (t i)
    refine ⟨c, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ : w ∈ Set.range t := hrange ▸ hw
    rw [← congr_fun hc i]
    exact dotProduct_comm _ _

/-- **`3 + def₂(G) ≤ |V(G)|`** (`cor:pencil-deficiency-count`): the lifting space of a non-root of
the polynomial of `Graph.exists_mvPolynomial_finrank_liftingSpace_eq`, over `ℚ`. -/
theorem _root_.Graph.three_add_deficiency_le_ncard [Finite α] [Finite β] {G : Graph α β}
    (hSimple : G.Simple) (hV : V(G).Nonempty)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) :
    3 + G.deficiency 2 ≤ (V(G).ncard : ℤ) := by
  obtain ⟨P, hP, h⟩ :=
    Graph.exists_mvPolynomial_finrank_liftingSpace_eq (K := ℚ) hSimple hV h3
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero hP
  rw [← (h q hq).2]
  exact_mod_cast G.finrank_liftingSpace_le_ncard q

/-- **`3 + def₂(G) = |V(G)|` exactly when every closed neighbourhood has three members**
(`cor:pencil-deficiency-count`). -/
theorem _root_.Graph.three_add_deficiency_eq_ncard_iff [Finite α] [Finite β] {G : Graph α β}
    (hSimple : G.Simple) (hV : V(G).Nonempty)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) :
    3 + G.deficiency 2 = (V(G).ncard : ℤ) ↔ ∀ v ∈ V(G), (G.closedNbhd v).ncard = 3 := by
  obtain ⟨P, hP, h⟩ :=
    Graph.exists_mvPolynomial_finrank_liftingSpace_eq (K := ℚ) hSimple hV h3
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero hP
  rw [← (h q hq).2, ← (h q hq).1.1.finrank_liftingSpace_eq_ncard_iff]
  exact Nat.cast_inj

end CombinatorialRigidity.Molecular
