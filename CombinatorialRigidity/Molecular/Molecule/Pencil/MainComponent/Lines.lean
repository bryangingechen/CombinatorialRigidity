/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Flat

/-!
# The geometry of lines for the open-ear steps

The geometry of lines that the open-ear steps use: the pairing of lines and the tetrahedron of six
independent joins (`sec:main-component-short`), and the insertion of two bodies at the ends of an
ear (`lem:pencil-insertion-two`, `sec:main-component-orbit`). Everything is read in the screw space
`ScrewSpace K 2 = Λ²K⁴`, in the flat coordinates `(σ S, π S)` of `flatScrewEquiv`
(`MainComponent/Flat.lean`, `lem:pencil-join-flat`; the chapter writes `τ` for `π`). The join of two
points `p, p' ∈ K⁴` is the screw `p ∧ p'` (`pointJoin`); a point is affine when its last coordinate
is `1`, and at infinity when it is `0`.

The pairing of lines `⟨c, J⟩ = σ c ⬝ π J + σ J ⬝ π c` is written in the flat coordinates, so that
the pairing of two joins is a determinant by a ring computation. The insertion needs no polynomial.
A vector `v ∉ S` has `v + t w ∉ S` for one of any two distinct nonzero `t`
(`exists_ne_zero_add_smul_notMem`), two of which an infinite field supplies. At two interior bodies
at non-adjacent ends both bodies move, `x₁` on the plane of `a` and `x₂` on that of `b`, along one
of four curves (`exists_insertion_two_aux`), chosen by which join of a basis of `K⁴` lies outside
the span.

## Main definitions

* `kleinLin J`: the pairing `c ↦ ⟨c, J⟩` against a fixed screw `J`, as a linear form
  (`def:pencil-line-pairing`).
* `tetA`, `tetB`: the two ends of the six edges of the tetrahedron on `Fin 4`.
* `liftPlane h u`: the point `(u₀, u₁, h ⬝ u, u₂)` of the plane `z = h ⬝ (x, y, w)` over `u ∈ K³`.

## Main results

* `klein_pointJoin_pointJoin`: `lem:pencil-line-pairing-join`, `⟨p ∧ q, r ∧ s⟩ = det[p; q; r; s]`.
* `linearIndependent_pointJoin_tetra` and `span_pointJoin_tetra_eq_top`: `lem:pencil-tetrahedron`,
  the six joins of four independent points are independent, so they span `Λ²K⁴` (the case `d = 3` of
  KT 2011 Lemma 2.1).
* `linearIndependent_pointJoin_pair`: a step of `thm:pencil-lifted-open-ear-one`, the two joins
  through the middle one of three independent points are independent.
* `exists_ne_zero_add_smul_notMem`: a vector off a subspace stays off it along a line, at some
  nonzero parameter.
* `exists_insertion_two`: `lem:pencil-insertion-two`, at two interior bodies, with `p_a` on the
  plane of `a` off that of `b`, `p_b` the other way round and `y` on both, some affine points `x₁`
  and `x₂` on the two planes give `ρ` and the three joins `p_a ∧ x₁`, `x₁ ∧ x₂`, `x₂ ∧ p_b`
  dimension at least `min(dim(ρ + span(p_a ∧ y, y ∧ p_b)) + 1, 6)`; `exists_insertion_two_aux`, a
  step of it, is the curve that moves one body.
-/

@[expose] public section

open scoped Matrix

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]

/-! ## The pairing of lines (`def:pencil-line-pairing`, `lem:pencil-line-pairing-join`) -/

/-- **The pairing of lines against a fixed screw** `J` (`def:pencil-line-pairing`): the linear
form `c ↦ σ c ⬝ π J + σ J ⬝ π c` in the flat coordinates. -/
noncomputable def kleinLin (J : ScrewSpace K 2) : ScrewSpace K 2 →ₗ[K] K where
  toFun c := flatSigma c ⬝ᵥ flatPi J + flatSigma J ⬝ᵥ flatPi c
  map_add' c c' := by simp only [map_add, add_dotProduct, dotProduct_add]; ring
  map_smul' t c := by
    simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- The pairing, unfolded. -/
theorem kleinLin_apply (J c : ScrewSpace K 2) :
    kleinLin J c = flatSigma c ⬝ᵥ flatPi J + flatSigma J ⬝ᵥ flatPi c := rfl

/-- **The pairing of two joins is a determinant** (`lem:pencil-line-pairing-join`):
`⟨p ∧ q, r ∧ s⟩ = det[p; q; r; s]`. -/
theorem klein_pointJoin_pointJoin (p q r s : Fin 4 → K) :
    kleinLin (pointJoin r s) (pointJoin p q) = (Matrix.of ![p, q, r, s]).det := by
  rw [kleinLin_apply, flatSigma_pointJoin, flatSigma_pointJoin, flatPi_pointJoin,
    flatPi_pointJoin, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, planarProj_apply, dotProduct,
    Fin.sum_univ_three, cross_apply, Matrix.of_apply, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-! ## The tetrahedron: six independent joins (`lem:pencil-tetrahedron`) -/

/-- The first ends of the six edges of the tetrahedron on `Fin 4`. -/
def tetA : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second ends of the six edges of the tetrahedron on `Fin 4`. -/
def tetB : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- **The six joins of four independent points are independent** (`lem:pencil-tetrahedron`; the case
`d = 3` of KT 2011 Lemma 2.1, pp. 651–652, for any four linearly independent vectors). Pair a
vanishing combination with the edge opposite each edge: two edges pair to the nonzero `± det` when
they are opposite and to `0` when they share a point. KT's proof, with the pairing in place of the
join with the opposite edge. -/
theorem linearIndependent_pointJoin_tetra {p : Fin 4 → Fin 4 → K} (hp : LinearIndependent K p) :
    LinearIndependent K (fun i => pointJoin (p (tetA i)) (p (tetB i))) := by
  have nz : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      (Matrix.of ![p (f 0), p (f 1), p (f 2), p (f 3)]).det ≠ 0 := by
    intro f hf
    have e : Matrix.of ![p (f 0), p (f 1), p (f 2), p (f 3)] = Matrix.of (p ∘ f) := by
      ext i j; fin_cases i <;> rfl
    rw [e]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (p ∘ f))).mp
        (hp.comp f hf))).ne_zero
  have z : ∀ (a b c d : Fin 4), (a = c ∨ a = d ∨ b = c ∨ b = d) →
      (Matrix.of ![p a, p b, p c, p d]).det = 0 := by
    intro a b c d h
    rcases h with rfl | rfl | rfl | rfl
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- pair the vanishing combination with the edge `(c, d)` opposite the edge `i₀`
  have key : ∀ (c d : Fin 4) (i₀ : Fin 6),
      (∀ i, i ≠ i₀ → (tetA i = c ∨ tetA i = d ∨ tetB i = c ∨ tetB i = d)) →
      Function.Injective ![tetA i₀, tetB i₀, c, d] → g i₀ = 0 := by
    intro c d i₀ h0 hinj
    have h := congrArg (kleinLin (pointJoin (p c) (p d))) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, klein_pointJoin_pointJoin] at h
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [z _ _ _ _ (h0 i hi), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h
    have := nz ![tetA i₀, tetB i₀, c, d] hinj
    exact (mul_eq_zero.mp h).resolve_right (by simpa using this)
  intro i
  fin_cases i
  · exact key 2 3 0 (by decide) (by decide)
  · exact key 1 3 1 (by decide) (by decide)
  · exact key 1 2 2 (by decide) (by decide)
  · exact key 0 3 3 (by decide) (by decide)
  · exact key 0 2 4 (by decide) (by decide)
  · exact key 0 1 5 (by decide) (by decide)

/-- **The six joins of four independent points span `Λ²K⁴`** (`lem:pencil-tetrahedron`): six
independent vectors in a space of dimension six. -/
theorem span_pointJoin_tetra_eq_top {p : Fin 4 → Fin 4 → K} (hp : LinearIndependent K p) :
    Submodule.span K (Set.range (fun i => pointJoin (p (tetA i)) (p (tetB i)))) = ⊤ :=
  (linearIndependent_pointJoin_tetra hp).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, screwSpace_finrank]; rfl)

/-- **The two joins through the middle one of three independent points are independent** (a step of
`thm:pencil-lifted-open-ear-one`): extend `p, u, r` to a basis of `K⁴`; the joins `p ∧ u`, `u ∧ r`
are
two of the six joins of its tetrahedron. -/
theorem linearIndependent_pointJoin_pair {p u r : Fin 4 → K}
    (h : LinearIndependent K ![p, u, r]) :
    LinearIndependent K ![pointJoin p u, pointJoin u r] := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank h
    (by rw [Module.finrank_fin_fun]; omega)
  have ht := (linearIndependent_pointJoin_tetra hw).comp ![0, 3] (by decide)
  convert ht using 1
  funext i
  fin_cases i <;> rfl

/-! ## The points of a plane -/

/-- **The point of the plane `z = h ⬝ (x, y, w)` over `u = (x, y, w)`** (a point of `π̂_h`):
`(u₀, u₁, h ⬝ u, u₂)`. -/
def liftPlane (h u : Fin 3 → K) : Fin 4 → K := ![u 0, u 1, h ⬝ᵥ u, u 2]

/-! ## A vector off a subspace along a line -/

/-- **A vector off a subspace stays off it along a line, at some nonzero parameter** (a step of
`lem:pencil-insertion-two` and `exists_insertion_gain_grade`, over an infinite `K`): if `v + 1 • w`
and `v + s • w` both lay in `S` for some `s ∉ {0, 1}`, so would `w` and `v`. -/
theorem exists_ne_zero_add_smul_notMem [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {S : Submodule K V} {v : V} (hv : v ∉ S) (w : V) : ∃ t : K, t ≠ 0 ∧ v + t • w ∉ S := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  by_contra! h
  have h1 := h 1 one_ne_zero
  have hw : w ∈ S := by
    refine (S.smul_mem_iff (sub_ne_zero.mpr hs.2)).mp ?_
    convert S.sub_mem (h s hs.1) h1 using 1
    rw [sub_smul, one_smul]; abel
  exact hv (by simpa using S.sub_mem h1 hw)

/-! ## Putting the second body back between the two end planes (`lem:pencil-insertion-two`) -/

/-- **Moving one body off a degenerate placement** (a step of `lem:pencil-insertion-two`, the curve
of its proof): with `x₂ = y + σ (Q − y)` on the line `y Q` (`σ ≠ 1`) and `x₁ = y + t u`, the three
joins `P ∧ x₁`, `x₁ ∧ x₂`, `x₂ ∧ Q` span with `ρ`, for some `t ≠ 0`, at least as much as `P ∧ y`,
`y ∧ Q` and the limit direction `u ∧ x₂` do. For `t ≠ 0` they contain `y ∧ Q`, `u ∧ x₂` and
`P ∧ y + t (P ∧ u)`; a vector off a subspace stays off it at some `t ≠ 0`
(`exists_ne_zero_add_smul_notMem`). -/
theorem exists_insertion_two_aux [Infinite K] (ρ : Submodule K (ScrewSpace K 2))
    (P y Q u : Fin 4 → K) {σ : K} (hσ : σ ≠ 1) :
    ∃ t : K, t ≠ 0 ∧ Module.finrank K ↥(ρ ⊔ Submodule.span K
        {pointJoin P y, pointJoin y Q, pointJoin u (y + σ • (Q - y))}) ≤
      Module.finrank K ↥(ρ ⊔ Submodule.span K
        {pointJoin P (y + t • u), pointJoin (y + t • u) (y + σ • (Q - y)),
          pointJoin (y + σ • (Q - y)) Q}) := by
  set x₂ := y + σ • (Q - y) with hx₂
  set R := ρ ⊔ Submodule.span K {pointJoin y Q, pointJoin u x₂} with hR
  have hJ1 : pointJoin x₂ Q = (1 - σ) • pointJoin y Q := by
    simp only [hx₂, pointJoin_add_left, pointJoin_smul_left, pointJoin_sub_left, pointJoin_self]
    module
  have hJ2 : ∀ t : K, pointJoin (y + t • u) x₂ = σ • pointJoin y Q + t • pointJoin u x₂ := by
    intro t
    rw [pointJoin_add_left, pointJoin_smul_left]
    congr 1
    simp only [hx₂, pointJoin_add_right, pointJoin_smul_right, pointJoin_sub_right, pointJoin_self]
    module
  have hJ3 : ∀ t : K, pointJoin P (y + t • u) = pointJoin P y + t • pointJoin P u := by
    intro t; rw [pointJoin_add_right, pointJoin_smul_right]
  -- the new span, for `t ≠ 0`
  have hnew : ∀ t : K, t ≠ 0 → R ⊔ K ∙ (pointJoin P y + t • pointJoin P u) ≤
      ρ ⊔ Submodule.span K {pointJoin P (y + t • u), pointJoin (y + t • u) x₂,
        pointJoin x₂ Q} := by
    intro t ht
    set S := Submodule.span K {pointJoin P (y + t • u), pointJoin (y + t • u) x₂,
      pointJoin x₂ Q} with hS
    have h1 : pointJoin P (y + t • u) ∈ S := Submodule.subset_span (by simp)
    have h2 : pointJoin (y + t • u) x₂ ∈ S := Submodule.subset_span (by simp)
    have h3 : pointJoin x₂ Q ∈ S := Submodule.subset_span (by simp)
    have hyQ : pointJoin y Q ∈ S := by
      have : pointJoin y Q = (1 - σ)⁻¹ • pointJoin x₂ Q := by
        rw [hJ1, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hσ))]
      rw [this]; exact S.smul_mem _ h3
    have hux : pointJoin u x₂ ∈ S := by
      have : pointJoin u x₂ = t⁻¹ • (pointJoin (y + t • u) x₂ - σ • pointJoin y Q) := by
        rw [hJ2, add_sub_cancel_left, inv_smul_smul₀ ht]
      rw [this]; exact S.smul_mem _ (S.sub_mem h2 (S.smul_mem _ hyQ))
    refine sup_le (sup_le le_sup_left (le_sup_of_le_right ?_)) (le_sup_of_le_right ?_)
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      exacts [hyQ, hux]
    · rw [Submodule.span_singleton_le_iff_mem, ← hJ3]; exact h1
  have hL : ρ ⊔ Submodule.span K {pointJoin P y, pointJoin y Q, pointJoin u x₂} =
      R ⊔ K ∙ pointJoin P y := by
    rw [hR, Submodule.span_insert, sup_comm (K ∙ pointJoin P y), ← sup_assoc]
  rw [hL]
  by_cases hPy : pointJoin P y ∈ R
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hPy)]
    exact Submodule.finrank_mono (le_sup_left.trans (hnew 1 one_ne_zero))
  · obtain ⟨t, ht, hnot⟩ := exists_ne_zero_add_smul_notMem hPy (pointJoin P u)
    refine ⟨t, ht, ?_⟩
    rw [Submodule.finrank_sup_span_singleton hPy, ← Submodule.finrank_sup_span_singleton hnot]
    exact Submodule.finrank_mono (hnew t ht)


/-- **Putting the second body back between the two end planes** (`lem:pencil-insertion-two`): let
`p_a` and `y` lie on the plane `p₂ = la ⬝ p̄` of `K⁴`, and `y` and `p_b` on the plane
`p₂ = lb ⬝ p̄`, where `p̄ = planarProj p = (p₀, p₁, p₃)`, all three affine, with `p_b` off the first
plane and `p_a` off the second. For every `ρ`, some affine `x₁` on the first plane and `x₂` on the
second have `dim(ρ + span(p_a ∧ x₁, x₁ ∧ x₂, x₂ ∧ p_b)) ≥ min(dim W + 1, 6)`, where
`W = ρ + span(p_a ∧ y, y ∧ p_b)`.

Proof. When `W = Λ²K⁴`, both bodies go to `y`. Otherwise let `u₀` be a direction at infinity of the
line of both planes. Then `p_a, y, u₀, p_b` is a basis of `K⁴`, so one of the joins `y ∧ u₀`,
`u₀ ∧ p_b`, `p_a ∧ u₀`, `p_a ∧ p_b` lies outside `W` (`span_pointJoin_tetra_eq_top`), and a curve of
`exists_insertion_two_aux` for the first of them outside `W` raises the span by one. For the four
joins in turn: `x₁` moves along `u₀` with `x₂` at `y`; `x₁` moves along `u₀` with `x₂` on the line
`y p_b`; `x₂` moves along `u₀` with `x₁` on the line `y p_a`, the two planes exchanged; `x₁` moves
along the line `y p_a` with `x₂` on the line `y p_b`. -/
theorem exists_insertion_two [Infinite K] (ρ : Submodule K (ScrewSpace K 2)) (la lb : Fin 3 → K)
    {pa y pb : Fin 4 → K} (hpa : pa 2 = la ⬝ᵥ planarProj pa) (hpb : pb 2 = lb ⬝ᵥ planarProj pb)
    (hya : y 2 = la ⬝ᵥ planarProj y) (hyb : y 2 = lb ⬝ᵥ planarProj y)
    (hpa3 : pa 3 = 1) (hy3 : y 3 = 1) (hpb3 : pb 3 = 1)
    (hoa : pa 2 ≠ lb ⬝ᵥ planarProj pa) (hob : pb 2 ≠ la ⬝ᵥ planarProj pb) :
    ∃ x₁ x₂ : Fin 4 → K, x₁ 3 = 1 ∧ x₁ 2 = la ⬝ᵥ planarProj x₁ ∧ x₂ 3 = 1 ∧
      x₂ 2 = lb ⬝ᵥ planarProj x₂ ∧
      min (Module.finrank K ↥(ρ ⊔ Submodule.span K {pointJoin pa y, pointJoin y pb}) + 1) 6 ≤
        Module.finrank K ↥(ρ ⊔ Submodule.span K
          {pointJoin pa x₁, pointJoin x₁ x₂, pointJoin x₂ pb}) := by
  classical
  set W := ρ ⊔ Submodule.span K {pointJoin pa y, pointJoin y pb} with hW
  have hsix : Module.finrank K (ScrewSpace K 2) = 6 := finrank_screwSpace_two
  have hpaW : pointJoin pa y ∈ W := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hypbW : pointJoin y pb ∈ W := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  -- plane membership is linear
  have hplane : ∀ (h : Fin 3 → K) (v w : Fin 4 → K) (c : K), v 2 = h ⬝ᵥ planarProj v →
      w 2 = h ⬝ᵥ planarProj w → (v + c • w) 2 = h ⬝ᵥ planarProj (v + c • w) := by
    intro h v w c hv hw
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul, dotProduct_add,
      dotProduct_smul, hv, hw]
  by_cases hWtop : W = ⊤
  · -- put both bodies at `y`
    refine ⟨y, y, hy3, hya, hy3, hyb, (min_le_right _ _).trans ?_⟩
    rw [← hsix, ← finrank_top K (ScrewSpace K 2), ← hWtop]
    refine Submodule.finrank_mono (sup_le_sup_left (Submodule.span_mono ?_) _)
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
    rcases hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  -- the direction `u₀` of the line of both planes
  set d := la - lb with hd
  have hdne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra! h
    have hd2 : d 2 = 0 := by
      have : d ⬝ᵥ planarProj y = 0 := by rw [hd, sub_dotProduct, ← hya, ← hyb, sub_self]
      simpa [dotProduct, Fin.sum_univ_three, planarProj_apply, h.1, h.2, hy3] using this
    apply hob
    have : la = lb := by
      funext i; have := congr_fun hd i
      fin_cases i <;> simp_all [sub_eq_zero]
    rw [this]; exact hpb
  set u₀ : Fin 4 → K := ![-d 1, d 0, la ⬝ᵥ ![-d 1, d 0, 0], 0] with hu₀
  have hu₀a : u₀ 2 = la ⬝ᵥ planarProj u₀ := by simp [hu₀, planarProj_apply]
  have hu₀b : u₀ 2 = lb ⬝ᵥ planarProj u₀ := by
    have : (la - lb) ⬝ᵥ ![-d 1, d 0, 0] = 0 := by
      rw [← hd]; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [sub_dotProduct, sub_eq_zero] at this
    simp [hu₀, planarProj_apply, this]
  have hu₀3 : u₀ 3 = 0 := by simp [hu₀]
  have hu₀ne : u₀ ≠ 0 := by
    intro h
    rcases hdne with h0 | h1
    · exact h0 (by simpa [hu₀] using congr_fun h 1)
    · exact h1 (by simpa [hu₀] using congr_fun h 0)
  -- `p_a, y, u₀, p_b` is a basis of `K⁴`: the two plane functionals separate `p_b` and `p_a`
  have hfun : ∀ h : Fin 3 → K, ∃ f : (Fin 4 → K) →ₗ[K] K, ∀ v, f v = v 2 - h ⬝ᵥ planarProj v := by
    intro h
    refine ⟨{ toFun := fun v => v 2 - h ⬝ᵥ planarProj v, map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro v w; simp only [Pi.add_apply, map_add, dotProduct_add]; ring
    · intro c v; simp only [Pi.smul_apply, map_smul, dotProduct_smul, smul_eq_mul,
        RingHom.id_apply]; ring
    · intro v; rfl
  obtain ⟨fa, hfa⟩ := hfun la
  obtain ⟨fb, hfb⟩ := hfun lb
  have hli : LinearIndependent K ![pa, y, u₀, pb] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv0 : ![pa, y, u₀, pb] 0 = pa := rfl
    have hv1 : ![pa, y, u₀, pb] 1 = y := rfl
    have hv2 : ![pa, y, u₀, pb] 2 = u₀ := rfl
    have hv3 : ![pa, y, u₀, pb] 3 = pb := rfl
    have hg' : g 0 • pa + g 1 • y + g 2 • u₀ + g 3 • pb = 0 := by
      rw [← hg, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    have ha' : g 0 * fa pa + g 1 * fa y + g 2 * fa u₀ + g 3 * fa pb = 0 := by
      have := congrArg fa hg'
      simpa [map_add, map_smul] using this
    have hb' : g 0 * fb pa + g 1 * fb y + g 2 * fb u₀ + g 3 * fb pb = 0 := by
      have := congrArg fb hg'
      simpa [map_add, map_smul] using this
    rw [hfa, hfa, hfa, hfa, hpa, hya, hu₀a, sub_self, sub_self, sub_self] at ha'
    rw [hfb, hfb, hfb, hfb, hpb, hyb, hu₀b, sub_self, sub_self, sub_self] at hb'
    have g3 : g 3 = 0 := by
      have : g 3 * (pb 2 - la ⬝ᵥ planarProj pb) = 0 := by linear_combination ha'
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hob)
    have g0 : g 0 = 0 := by
      have : g 0 * (pa 2 - lb ⬝ᵥ planarProj pa) = 0 := by linear_combination hb'
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hoa)
    have e3 := congr_fun hg' 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpa3, hy3,
      hu₀3, hpb3, g0, g3] at e3
    have g1 : g 1 = 0 := by linear_combination e3
    have g2 : g 2 = 0 := by
      by_contra hg2
      apply hu₀ne
      have : g 2 • u₀ = 0 := by
        rw [g0, g1, g3, zero_smul, zero_smul, zero_smul, zero_add, zero_add, add_zero] at hg'
        exact hg'
      exact (smul_eq_zero.mp this).resolve_left hg2
    intro i; fin_cases i
    exacts [g0, g1, g2, g3]
  have htop : pointJoin y u₀ ∈ W → pointJoin u₀ pb ∈ W → pointJoin pa u₀ ∈ W →
      pointJoin pa pb ∈ W → W = ⊤ := by
    intro h1 h2 h3 h4
    refine top_le_iff.mp ((span_pointJoin_tetra_eq_top hli) ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hpaW
    · exact h3
    · exact h4
    · exact h1
    · exact hypbW
    · exact h2
  -- one curve (`exists_insertion_two_aux`) for each join of the basis that may lie off `W`
  have hWc : ∀ c, ρ ⊔ Submodule.span K {pointJoin pa y, pointJoin y pb, c} = W ⊔ K ∙ c := by
    intro c
    rw [hW, show ({pointJoin pa y, pointJoin y pb, c} : Set (ScrewSpace K 2)) =
      {pointJoin pa y, pointJoin y pb} ∪ {c} by rw [Set.insert_union, Set.singleton_union],
      Submodule.span_union,
      sup_assoc]
  have hline : ∀ (h : Fin 3 → K) (v : Fin 4 → K), y 2 = h ⬝ᵥ planarProj y →
      v 2 = h ⬝ᵥ planarProj v → (v - y) 2 = h ⬝ᵥ planarProj (v - y) := by
    intro h v hy hv
    simp only [Pi.sub_apply, map_sub, dotProduct_sub, hy, hv]
  have hfinish : ∀ (u : Fin 4 → K) (σ : K), σ ≠ 1 → u 3 = 0 → u 2 = la ⬝ᵥ planarProj u →
      pointJoin u (y + σ • (pb - y)) ∉ W →
      ∃ x₁ x₂ : Fin 4 → K, x₁ 3 = 1 ∧ x₁ 2 = la ⬝ᵥ planarProj x₁ ∧ x₂ 3 = 1 ∧
        x₂ 2 = lb ⬝ᵥ planarProj x₂ ∧
        min (Module.finrank K ↥W + 1) 6 ≤ Module.finrank K ↥(ρ ⊔ Submodule.span K
          {pointJoin pa x₁, pointJoin x₁ x₂, pointJoin x₂ pb}) := by
    intro u σ hσ hu3 hua hc
    obtain ⟨t, -, hle⟩ := exists_insertion_two_aux ρ pa y pb u hσ
    refine ⟨y + t • u, y + σ • (pb - y), by simp [hy3, hu3], hplane la y u t hya hua,
      by simp [hy3, hpb3], hplane lb y (pb - y) σ hyb (hline lb pb hyb hpb), ?_⟩
    refine (min_le_left _ _).trans ?_
    rw [← Submodule.finrank_sup_span_singleton hc, ← hWc]
    exact hle
  obtain ⟨σ₀, hσ₀⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ₀
  obtain ⟨hσ0, hσ1⟩ := hσ₀
  have hpy3 : (pa - y) 3 = 0 := by simp [hpa3, hy3]
  by_cases h1 : pointJoin y u₀ ∈ W
  · by_cases h2 : pointJoin u₀ pb ∈ W
    · by_cases h3 : pointJoin pa u₀ ∈ W
      · by_cases h4 : pointJoin pa pb ∈ W
        · exact absurd (htop h1 h2 h3 h4) hWtop
        · -- `u = p_a − y`: the limit direction is `≡ σ₀ (p_a ∧ p_b)` modulo `W`
          refine hfinish (pa - y) σ₀ hσ1 hpy3 (hline la pa hya hpa) (fun hc => h4 ?_)
          have heq : pointJoin (pa - y) (y + σ₀ • (pb - y)) = pointJoin pa y +
              σ₀ • (pointJoin pa pb - (pointJoin pa y + pointJoin y pb)) := by
            simp only [pointJoin_add_right, pointJoin_smul_right, pointJoin_sub_right,
              pointJoin_sub_left, pointJoin_self]
            module
          rw [heq] at hc
          have h' := (Submodule.smul_mem_iff _ hσ0).mp ((Submodule.add_mem_iff_right _ hpaW).mp hc)
          have := W.add_mem h' (W.add_mem hpaW hypbW)
          rwa [sub_add_cancel] at this
      · -- the reversed curve: `x₂ = y + t u₀` next to `p_b`, `x₁` on the line `y p_a`
        obtain ⟨t, -, hle⟩ := exists_insertion_two_aux ρ pb y pa u₀ hσ1
        set x₁ := y + σ₀ • (pa - y) with hx₁
        set x₂ := y + t • u₀ with hx₂
        refine ⟨x₁, x₂, by simp [hx₁, hy3, hpa3],
          hplane la y (pa - y) σ₀ hya (hline la pa hya hpa), by simp [hx₂, hy3, hu₀3],
          hplane lb y u₀ t hyb hu₀b, (min_le_left _ _).trans ?_⟩
        have hc : pointJoin x₁ u₀ ∉ W := by
          intro hc
          apply h3
          rw [hx₁, pointJoin_add_left, pointJoin_smul_left, pointJoin_sub_left] at hc
          have h' := (Submodule.smul_mem_iff _ hσ0).mp ((Submodule.add_mem_iff_right _ h1).mp hc)
          simpa using W.add_mem h' h1
        rw [← Submodule.finrank_sup_span_singleton hc, ← hWc]
        rwa [pointJoin_swap y pb, pointJoin_swap pa y, pointJoin_swap x₁ u₀, pointJoin_swap x₂ pb,
          pointJoin_swap x₁ x₂, pointJoin_swap pa x₁, ← Set.neg_singleton, ← Set.neg_insert,
          ← Set.neg_insert, Submodule.span_neg, ← Set.neg_singleton, ← Set.neg_insert,
          ← Set.neg_insert, Submodule.span_neg, Set.insert_comm (pointJoin y pb),
          Set.insert_comm (pointJoin x₂ pb), Set.pair_comm (pointJoin x₂ pb),
          Set.insert_comm (pointJoin x₁ x₂)] at hle
    · -- `u = u₀`, `σ = σ₀`: the limit direction is `≡ σ₀ (u₀ ∧ p_b)` modulo `W`
      refine hfinish u₀ σ₀ hσ1 hu₀3 hu₀a (fun hc => h2 ?_)
      have heq : pointJoin u₀ (y + σ₀ • (pb - y)) = -(pointJoin y u₀) +
          σ₀ • (pointJoin u₀ pb + pointJoin y u₀) := by
        simp only [pointJoin_add_right, pointJoin_smul_right, pointJoin_sub_right]
        rw [pointJoin_swap y u₀]
        module
      rw [heq] at hc
      have h' := (Submodule.smul_mem_iff _ hσ0).mp
        ((Submodule.add_mem_iff_right _ (W.neg_mem h1)).mp hc)
      have := W.sub_mem h' h1
      rwa [add_sub_cancel_right] at this
  · -- `u = u₀`, `σ = 0`: the limit direction is `u₀ ∧ y = −(y ∧ u₀)`
    refine hfinish u₀ 0 zero_ne_one hu₀3 hu₀a (fun hc => h1 ?_)
    rw [zero_smul, add_zero, pointJoin_swap] at hc
    simpa using W.neg_mem hc

end CombinatorialRigidity.Molecular
