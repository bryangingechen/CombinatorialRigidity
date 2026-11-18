/-
Phase 45b (GROUNDWORK), package C. Slice 7, finding 2 (banked by slice 8): the three-body step at
`d = 3` by stars-three alone, as a separate theorem beside `Grade/ShortThree.lean`. Copied
unchanged from slice 7's gitignored scratch file `scratch/45b/Slice7ThreeAtOne.lean`; this header
added. Checked at HEAD 237b4d4e, the parent of the commit that banks it, with `lake lean
notes/pencil-read/rebuild/slice7-three-at-one.lean`: 0 errors, 0 warnings. A read-only witness:
nothing imports it, and `lake build` does not compile it.
-/
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.ShortThree

/-! Slice 7 spike: the three-body ear step at one height (d = 3) by stars-three alone, for every
`ρ`, with no glued-ends, planes-meet or split on `r`. A copy of the stars-three branch of
`exists_mvPolynomial_earDataGrade_starsCond_three` without `2 ≤ m`, then `of_openEar_three`'s
proof at `m = 1` with `Pq = 1`, `Rz = 1`. -/

open CombinatorialRigidity.Molecular
open scoped Graph Matrix

variable {K : Type*} [Field K] {α β : Type*} {m : ℕ}

theorem starsCond_three_of_kappa [Infinite K] {V₁ : Set α}
    {q₁ : α × Fin 2 → K} {z₁ : α × Fin m → K} {la lb : Fin m → Fin 3 → K} {x : Fin 3 → α}
    (hinj : Function.Injective x) (hxV₁ : ∀ i, x i ∉ V₁)
    (ρ : Submodule K (⋀[K]^2 (Fin (m + 1 + 2) → K))) {pa pb : Fin (m + 1 + 2) → K}
    (hpa : pa ∈ LinearMap.range (gradeSigma la)) (hpb : pb ∈ LinearMap.range (gradeSigma lb))
    (hκ : m + 1 + Module.finrank K
      ↥(LinearMap.range (gradeSigma la) ⊓ LinearMap.range (gradeSigma lb)) ≤ 5) :
    ∃ g : MvPolynomial ((α × Fin 2) ⊕ (α × Fin m)) K, g ≠ 0 ∧ ∀ s, MvPolynomial.eval s g ≠ 0 →
      ∀ Y : Fin 2 → Fin (m + 1 + 2) → K, (∀ i j, Y i j = earConfigGrade V₁ q₁ z₁ (x 0) (x 2)
          (Set.range x) la lb s ((x ∘ Fin.succAbove 1) i, j)) →
        starGrade (Y 0) ⊔ starGrade (Y 1) ≤ ρ ⊔ Submodule.span K (Set.range fun i : Fin 3 =>
            normalsJoin (pathVertex pa Y pb i.castSucc) (pathVertex pa Y pb i.succ)) →
          ρ ⊔ Submodule.span K (Set.range fun i : Fin 3 =>
            normalsJoin (pathVertex pa Y pb i.castSucc) (pathVertex pa Y pb i.succ)) = ⊤ := by
  classical
  obtain ⟨f, hf₀, hf⟩ := exists_mvPolynomial_starsThree (k := m + 1) ρ
    (finrank_range_gradeSigma la) (finrank_range_gradeSigma lb) hκ hpa hpb
  have hv0 : ∀ i : Fin 2, (x ∘ Fin.succAbove 1) i = x 0 → i = 0 := by
    intro i h
    fin_cases i
    · rfl
    · exact absurd (hinj h) (by decide)
  have hvl : ∀ i : Fin 2, (x ∘ Fin.succAbove 1) i = x 2 → i = 1 := by
    intro i h
    fin_cases i
    · exact absurd (hinj h) (by decide)
    · rfl
  obtain ⟨g, ⟨s₀, hs₀⟩, hg⟩ := exists_mvPolynomial_earDataGrade_of_smul (V₁ := V₁) (q₁ := q₁)
    (z₁ := z₁) (xf := x 0) (xl := x 2) (X := Set.range x) (la := la) (lb := lb)
    (v := x ∘ Fin.succAbove 1) (hinj.comp (Fin.succAbove_right_injective)) (fun i => hxV₁ _)
    (fun i => Or.inr (Or.inr ⟨_, rfl⟩)) (hinj.ne (by decide))
    (fun Y => starGrade (Y 0) ⊔ starGrade (Y 1) ≤ ρ ⊔ Submodule.span K
        (Set.range fun i : Fin 3 =>
          normalsJoin (pathVertex pa Y pb i.castSucc) (pathVertex pa Y pb i.succ)) →
      ρ ⊔ Submodule.span K (Set.range fun i : Fin 3 =>
          normalsJoin (pathVertex pa Y pb i.castSucc) (pathVertex pa Y pb i.succ)) = ⊤)
    (fun Y c hc h => starsCond_of_smul ρ pa pb Y c hc h) (f := f)
    (by
      obtain ⟨Y, hY0, hY1, hYf⟩ := hf₀
      exact ⟨Y, fun i hi => hv0 i hi ▸ hY0, fun i hi => hvl i hi ▸ hY1, hYf⟩)
    (fun Y hYa hYb hYf => (hf Y (hYa 0 rfl) (hYb 1 rfl) hYf).2)
  refine ⟨g, fun h => hs₀ (by simp [h]), fun s hs Y hY => ?_⟩
  obtain rfl : Y = fun i j => earConfigGrade V₁ q₁ z₁ (x 0) (x 2) (Set.range x) la lb s
      ((x ∘ Fin.succAbove 1) i, j) := funext fun i => funext (hY i)
  exact hg s hs

open Classical in
theorem of_openEar_three_at_one [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ : Set α} {x : Fin 3 → α} {a b : α}
    {e : Fin 4 → β} (hcover : V(G) = V₁ ∪ Set.range x)
    (hinj : Function.Injective x) (hxV₁ : ∀ i, x i ∉ V₁) (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hab : a ≠ b)
    (hpath : ∀ i : Fin 4, G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    (h₁ : (G.induce V₁).HasLiftedRankGrade K 1)
    (h₂ : (G.splitOff (x 1) (x 0) (x 2) (e 1)).HasLiftedRankGrade K 1) :
    G.HasLiftedRankGrade K 1 := by
  classical
  have hx : ∀ i j, i ≠ j → x i ≠ x j := fun i j h h' => h (hinj h')
  obtain ⟨hcover'', hinj'', hxV₁'', hpath'', hsep'', hdeg2⟩ :=
    splitOff_ear_succAbove (k := 0) hcover hinj hxV₁ ha hb hab hpath hsep
  have l1 : G.IsLink (e 1) (x 0) (x 1) := by
    have := hpath 1
    rwa [pathVertex_eq_of_val_eq a b x (i := 0) (by simp),
      pathVertex_eq_of_val_eq a b x (i := 1) (by simp)] at this
  have l2 : G.IsLink (e 2) (x 1) (x 2) := by
    have := hpath 2
    rwa [pathVertex_eq_of_val_eq a b x (i := 1) (by simp),
      pathVertex_eq_of_val_eq a b x (i := 2) (by simp)] at this
  refine Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base (k := 2) hG le_rfl hcover hinj hxV₁
    ha hb hab hpath hsep hcover'' hinj'' hxV₁'' hpath'' hsep''
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) ⟨1, rfl⟩ (hxV₁ 0) l1 ?_
    (Graph.splitOff_deficiency_le_of_eq_left (n := 1 + 2)
      (by rw [Graph.bodyBarDim_add_one_eq_screwDim]; have := three_le_screwDim_succ (m := 1); omega)
      (hx 0 1 (by decide)) (hx 1 2 (by decide)).symm l1.symm l2 hdeg2) (xf := x 0) (xl := x 2)
      rfl rfl (hx 0 1 (by decide)).symm (hx 1 2 (by decide)) (Pq := 1) one_ne_zero
      (Rz := fun _ => 1) (fun q _ => ⟨0, Submodule.zero_mem _, by simp⟩)
      (fun q z zs la lb hgq hadm hzs hRzs hz hla hlb => ?_) h₁ h₂
  · have h := hpath'' 1
    have s0 : (Fin.succAbove 1 (0 : Fin 2) : Fin 3) = 0 := rfl
    have s1 : (Fin.succAbove 1 (1 : Fin 2) : Fin 3) = 2 := rfl
    rw [pathVertex_eq_of_val_eq a b _ (i := 0) (by simp),
      pathVertex_eq_of_val_eq a b _ (i := 1) (by simp)] at h
    simp only [Function.comp_apply, s0, s1] at h
    exact h
  have hpa : pencilConfigPointGrade q z a ∈ LinearMap.range (gradeSigma la) :=
    ⟨pencilPicturePoint q a, ((pencilConfigPointGrade_eq_gradeSigma_iff q z la a).mpr
      fun i => (hz a ha i).trans (hla i a (Or.inl rfl))).symm⟩
  have hpb : pencilConfigPointGrade q z b ∈ LinearMap.range (gradeSigma lb) :=
    ⟨pencilPicturePoint q b, ((pencilConfigPointGrade_eq_gradeSigma_iff q z lb b).mpr
      fun i => (hz b hb i).trans (hlb i b (Or.inl rfl))).symm⟩
  -- at one height `κ ≤ 3`, so `d + κ ≤ 6` for every `ρ`
  have hκ : 1 + 1 + Module.finrank K
      ↥(LinearMap.range (gradeSigma la) ⊓ LinearMap.range (gradeSigma lb)) ≤ 5 := by
    have := Submodule.finrank_mono (inf_le_left :
      LinearMap.range (gradeSigma la) ⊓ LinearMap.range (gradeSigma lb) ≤
        LinearMap.range (gradeSigma la))
    rw [finrank_range_gradeSigma] at this
    omega
  obtain ⟨g', hg'₀, hg'⟩ := starsCond_three_of_kappa hinj hxV₁ _ hpa hpb hκ
  exact ⟨g', hg'₀, fun s hs _ =>
    exists_insertion_earDataGrade hinj hxV₁ ha hb _ rfl rfl s (hg' s hs)⟩

/-- The `d = 3` statement of `thm:pencil-lifted-open-ear-three`, from the spike. -/
example [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ : Set α} {x : Fin 3 → α} {a b : α}
    {e : Fin 4 → β} (hcover : V(G) = V₁ ∪ Set.range x) (hinj : Function.Injective x)
    (hxV₁ : ∀ i, x i ∉ V₁) (ha : a ∈ V₁) (hb : b ∈ V₁) (hab : a ≠ b)
    (hpath : ∀ i : Fin 4,
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    (h₁ : (G.induce V₁).HasLiftedRank K)
    (h₂ : (G.splitOff (x 1) (x 0) (x 2) (e 1)).HasLiftedRank K) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 <|
    of_openEar_three_at_one hG hcover hinj hxV₁ ha hb hab hpath hsep
      (Graph.hasLiftedRankGrade_one_iff.2 h₁) (Graph.hasLiftedRankGrade_one_iff.2 h₂)
