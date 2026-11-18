/-
Phase 45b (GROUNDWORK), package C. Slice 8, the S2 check: planes-meet with the inequality the
three-body step uses (report `notes/pencil-read/rebuild/slice8-s2-duplications.md`). Checked at
HEAD 237b4d4e, the parent of the commit that banks it, with `lake lean
notes/pencil-read/rebuild/slice8-planes-meet-le.lean`: 0 errors, 0 warnings. A read-only witness:
nothing imports it, and `lake build` does not compile it.
-/
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.PlanesMeet

/-! Slice 8 spike: `lem:pencil-d-planes-meet` with `≤` in place of `=`, the only direction the
three-body step uses. The proof of `Graph.exists_mvPolynomial_planesMeet` less the upper bound on
the rank (its `hup` and `hle`), so `exists_mem_liftingPlanes_of_mem_liftingSpace` goes unused, and
so does the hypothesis `a ≠ b`. -/

open scoped Graph Matrix

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*} {m : ℕ}

theorem _root_.Graph.exists_mvPolynomial_planesMeet_le {G : Graph α β}
    {V₁ : Set α} {y : Fin 2 → α} {a b : α} {e : Fin 3 → β} (hcover : V(G) = V₁ ∪ Set.range y)
    (hinj : Function.Injective y) (hyV₁ : ∀ i, y i ∉ V₁) (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hpath : ∀ i : Fin 3, G.IsLink (e i) (pathVertex a y b i.castSucc) (pathVertex a y b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) :
    ∃ R : MvPolynomial (α × Fin m) K, (∃ z ∈ G.liftingSpaceGrade q m, MvPolynomial.eval z R ≠ 0) ∧
      ∀ z ∈ G.liftingSpaceGrade q m, MvPolynomial.eval z R ≠ 0 → ∀ la lb : Fin m → Fin 3 → K,
        (∀ i, ∀ p ∈ G.closedNbhd a, z (p, i) = la i ⬝ᵥ pencilPicturePoint q p) →
        (∀ i, ∀ p ∈ G.closedNbhd b, z (p, i) = lb i ⬝ᵥ pencilPicturePoint q p) →
        Module.finrank K ↥(LinearMap.range (gradeSigma la) ⊓ LinearMap.range (gradeSigma lb)) ≤
          3 - min m (Module.finrank K ((G.induce V₁).liftingPlanesDiff q a b)) := by
  classical
  have haV : a ∈ V(G) := hcover ▸ Or.inl ha
  have hbV : b ∈ V(G) := hcover ▸ Or.inl hb
  obtain ⟨ta, Na, hta, hNa⟩ := exists_inv_of_isAdmissiblePicture hq haV
  obtain ⟨tb, Nb, htb, hNb⟩ := exists_inv_of_isAdmissiblePicture hq hbV
  set E := (G.induce V₁).liftingPlanesDiff q a b with hE
  set r := Module.finrank K E with hr
  -- the rows `lb i − la i` as a function of the heights
  let F : (α × Fin m → K) → Fin m → Fin 3 → K := fun s i =>
    (Nb *ᵥ fun j => s (tb j, i)) - (Na *ᵥ fun j => s (ta j, i))
  have hF : ∀ z i la lb, (∀ p ∈ G.closedNbhd a, z (p, i) = la ⬝ᵥ pencilPicturePoint q p) →
      (∀ p ∈ G.closedNbhd b, z (p, i) = lb ⬝ᵥ pencilPicturePoint q p) → F z i = lb - la := by
    intro z i la lb h1 h2
    simp only [F]
    rw [← hNa (fun p => z (p, i)) la h1, ← hNb (fun p => z (p, i)) lb h2]
  let c : Fin m → Fin 3 → MvPolynomial (α × Fin m) K := fun i j =>
    (∑ k, MvPolynomial.C (Nb j k) * MvPolynomial.X (tb k, i)) -
      ∑ k, MvPolynomial.C (Na j k) * MvPolynomial.X (ta k, i)
  have hc : ∀ s i j, (Pi.basisFun K (Fin 3)).repr (F s i) j = MvPolynomial.eval s (c i j) := by
    intro s i j
    simp [F, c, Matrix.mulVec, dotProduct, map_sum]
  -- some height reaches `min m r` independent rows
  have hlow : ∃ z ∈ G.liftingSpaceGrade q m,
      min m r ≤ Module.finrank K (Submodule.span K (Set.range (F z))) := by
    set B := Module.finBasis K E with hB
    have hNr : min m r ≤ r := min_le_right _ _
    have hNm : min m r ≤ m := min_le_left _ _
    let d : Fin m → Fin 3 → K := fun i =>
      if hi : i.val < min m r then (B ⟨i.val, lt_of_lt_of_le hi hNr⟩ : Fin 3 → K) else 0
    have hd : ∀ i, d i ∈ E := fun i => by
      by_cases hi : i.val < min m r
      · simp only [d, hi, dite_true]; exact (B _).2
      · simp only [d, hi, dite_false]; exact E.zero_mem
    have hex : ∀ i, ∃ h ∈ G.liftingPlanes q, h b - h a = d i := fun i => by
      obtain ⟨h, hh, hhd⟩ := Graph.mem_liftingPlanesDiff.mp (hd i)
      obtain ⟨h', hh', h1, h2⟩ := exists_mem_liftingPlanes_extend_ear hinj hyV₁ ha hb hpath hsep hq
        (fun f u w hf => hh f u w hf)
      exact ⟨h', hh', by rw [h1, h2, hhd]⟩
    choose H hH hHd using hex
    let z0 : α × Fin m → K := fun p => G.liftingPlanesEval q (H p.2) p.1
    have hz0 : z0 ∈ G.liftingSpaceGrade q m :=
      Graph.mem_liftingSpaceGrade.2 fun i => G.liftingPlanesEval_mem_liftingSpace (hH i)
    have hFz : ∀ i, F z0 i = d i := fun i => by
      rw [hF z0 i (H i a) (H i b)
        (fun p hp => G.liftingPlanesEval_apply_of_mem_closedNbhd (hH i) haV hp)
        (fun p hp => G.liftingPlanesEval_apply_of_mem_closedNbhd (hH i) hbV hp), hHd]
    refine ⟨z0, hz0, ?_⟩
    have hli : LinearIndependent K
        (fun i : Fin (min m r) => (B ⟨i.val, lt_of_lt_of_le i.2 hNr⟩ : Fin 3 → K)) := by
      have := (B.linearIndependent.comp (fun i : Fin (min m r) => (⟨i.val, lt_of_lt_of_le i.2 hNr⟩ :
        Fin r)) (fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)))
      exact this.map' E.subtype (Submodule.ker_subtype E)
    calc min m r = Module.finrank K (Submodule.span K (Set.range
          (fun i : Fin (min m r) => (B ⟨i.val, lt_of_lt_of_le i.2 hNr⟩ : Fin 3 → K)))) := by
            rw [finrank_span_eq_card hli]; simp
      _ ≤ _ := by
        refine Submodule.finrank_mono (Submodule.span_mono ?_)
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨i.val, lt_of_lt_of_le i.2 hNm⟩, ?_⟩
        rw [hFz]; simp only [d, i.2, dite_true]
  obtain ⟨z₀, hz₀, hz₀r⟩ := hlow
  obtain ⟨Q, hQ₀, hQ⟩ := exists_mvPolynomial_le_finrank_span_of_repr (Pi.basisFun K (Fin 3)) F c hc
    hz₀r
  refine ⟨Q, ⟨z₀, hz₀, hQ₀⟩, fun z hz hQz la lb hla hlb => ?_⟩
  have hrows : (fun i => lb i - la i) = F z := funext fun i => (hF z i _ _ (hla i) (hlb i)).symm
  rw [finrank_inf_range_gradeSigma, hrows]
  have hge := hQ z hQz
  omega

/-- What the step at three interior bodies takes from planes-meet (`hρκ` of
`Graph.HasLiftedRankGrade.of_openEar_three`, at `r = 3`): the inequality suffices. -/
example {κ r : ℕ} (hm4 : m ≤ 4) (hκ : κ ≤ 3 - min m r) (hr : r = 3) : m + 1 + κ ≤ 5 := by
  subst hr
  omega

end CombinatorialRigidity.Molecular
