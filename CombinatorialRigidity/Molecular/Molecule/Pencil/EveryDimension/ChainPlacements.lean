/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.LongChain
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.SpanOfClosedNbhd
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Stars
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.ChainRank

/-!
# The ear data of an open ear, and openness along a polynomial parametrization, in every dimension

The ear data of `blueprint/src/chapter/pencil-induction.tex`, `sec:pencil-chain-four`, over fixed
base data in dimension `d = m + 2`, with `m` heights at grade `m + 1`: the nodes
`def:pencil-chain-placements` and `lem:pencil-chain-placements`, and the openness that the proof of
`lem:pencil-chain-suppressed` uses. The chapter calls the family of the points of the interior
bodies a *placement* of the chain; the ear data `s` below are coordinates on the placements. The
arguments are those of the SHORT-CORE workbook (`notes/attacks/short-core/workbook.md`), S20 and
S38.

The ear data `s : (α × Fin 2) ⊕ (α × Fin m) → K` give every body a point of `K²` (the picture) and
`m` values (the heights). Over base data `q₁`, `z₁` on `V₁` and the planes `Π_a = range (gradeSigma
la)`, `Π_b = range (gradeSigma lb)` of the two ends `xf`, `xl`:

* `earPictureGrade`, `earHeightGrade`, `earConfigGrade`: `def:pencil-chain-placements`, the picture,
  the heights (column `i` is `earHeight` at `la i`, `lb i`) and the configuration of the ear data
  `s`; `earPicturePolyGrade`, `earHeightPolyGrade` and `earPointPolyGrade` are the same as
  polynomials in `s`.
* `Graph.earHeightGrade_mem_liftingSpaceGrade`, `eval_earPointPolyGrade`, `earConfigGrade_of_mem`,
  `eval_bind₁_earPicturePolyGrade`: the heights are lifting heights of `G`
  (`lem:pencil-chain-placements`), the points are polynomial in `s` and those of the base data
  on `V₁`, and a polynomial in the picture is one in `s`. The heights are lifted one at a time, by
  `Graph.earHeight_mem_liftingSpace`.
* `earConfigGrade_first`, `earConfigGrade_last`, `earConfigGrade_of_mem_X`,
  `exists_earConfigGrade_eq`: the points of the ear data are the placements of
  `def:pencil-chain-placements`: they range independently over the vectors with last coordinate `1`
  of `Π_a`, `Π_b` and the whole space.
* `exists_mvPolynomial_earDataGrade`: a condition on the placements off the zero set of a polynomial
  in the points holds off the zero set of one in `s`.
* `exists_mvPolynomial_le_finrank_ofNormals_bind_grade`,
  `exists_mvPolynomial_le_finrank_sup_span_normalsJoin`: the rank of a hinge framework and the span
  of a family of joins, bounded below off a polynomial hypersurface along a polynomial
  parametrization.
-/

@[expose] public section

namespace CombinatorialRigidity.Molecular

open scoped Matrix

variable {K : Type*} [Field K] {k : ℕ}

open scoped Graph

variable {α β : Type*} {m : ℕ}

/-! ## The ear data over fixed base data, in every dimension (`def:pencil-chain-placements`) -/

open Classical in
/-- **The height of ear data** over the base heights `z₁`, at the picture `q`
(a part of `earHeightGrade`): `z₁` on `V₁`, the plane `ha` at the first interior body `xf`, the
plane `hb` at the last `xl`, the free heights `m` at the other interior bodies `X`, and `0`
elsewhere. -/
noncomputable def earHeight (V₁ : Set α) (z₁ : α → K) (xf xl : α) (X : Set α)
    (ha hb : Fin 3 → K) (q : α × Fin 2 → K) (m : α → K) : α → K :=
  fun w => if w ∈ V₁ then z₁ w else if w = xf then ha ⬝ᵥ pencilPicturePoint q w
    else if w = xl then hb ⬝ᵥ pencilPicturePoint q w else if w ∈ X then m w else 0

section EarDataGrade

variable (V₁ : Set α) (q₁ : α × Fin 2 → K) (z₁ : α × Fin m → K) (xf xl : α) (X : Set α)
  (la lb : Fin m → Fin 3 → K)

open Classical in
/-- The picture `q(s)` of the ear data `s` (a part of `earConfigGrade`): the base picture `q₁` at
the bodies of `V₁`, and at every other body `w` the point `(s (inl (w, 0)), s (inl (w, 1)))`. -/
noncomputable def earPictureGrade (s : (α × Fin 2) ⊕ (α × Fin m) → K) : α × Fin 2 → K :=
  fun p => if p.1 ∈ V₁ then q₁ p else s (Sum.inl p)

/-- The `m` heights `z(s)` of the ear data at the picture `q`, with free values `t` (`t` is the
height part of `s`), column by column: column `i` is `earHeight` of the base column `z₁ (·, i)`, the
end functionals `la i` at `xf` and `lb i` at `xl`, and the free values `t (·, i)` on `X`. It is the
base height on `V₁`, the affine function `la i` (`lb i`) of the picture at `xf` (`xl`), the free
value at the other bodies of `X`, and `0` elsewhere. -/
noncomputable def earHeightGrade (q : α × Fin 2 → K) (t : α × Fin m → K) : α × Fin m → K :=
  fun p => earHeight V₁ (fun w => z₁ (w, p.2)) xf xl X (la p.2) (lb p.2) q
    (fun w => t (w, p.2)) p.1

/-- The configuration `(q(s), z(s))` of the ear data `s` (`def:pencil-chain-placements`): the point
of body `w` is the picture of `w`, then its `m` heights, then `1`, as `pencilConfigPointGrade`, over
the picture `earPictureGrade` and the heights `earHeightGrade` at the height part of `s`. -/
noncomputable def earConfigGrade (s : (α × Fin 2) ⊕ (α × Fin m) → K) :
    α × Fin (m + 1 + 2) → K :=
  fun p => pencilConfigPointGrade (earPictureGrade V₁ q₁ s)
    (earHeightGrade V₁ z₁ xf xl X la lb (earPictureGrade V₁ q₁ s) (fun p => s (Sum.inr p))) p.1 p.2

open Classical in
/-- The picture coordinates of the ear data, as polynomials in `s`: the constant `q₁ p` on `V₁`,
the variable `s (inl p)` elsewhere. -/
noncomputable def earPicturePolyGrade (p : α × Fin 2) :
    MvPolynomial ((α × Fin 2) ⊕ (α × Fin m)) K :=
  if p.1 ∈ V₁ then MvPolynomial.C (q₁ p) else MvPolynomial.X (Sum.inl p)

open Classical in
/-- The height coordinates of the ear data, as polynomials in `s`: the constant `z₁ p` on `V₁`, the
affine form `la p.2 · (picture, 1)` at `xf` and `lb p.2 · (picture, 1)` at `xl`, the variable
`s (inr p)` at the other bodies of `X`, and `0` elsewhere. -/
noncomputable def earHeightPolyGrade (p : α × Fin m) :
    MvPolynomial ((α × Fin 2) ⊕ (α × Fin m)) K :=
  if p.1 ∈ V₁ then MvPolynomial.C (z₁ p)
  else if p.1 = xf then MvPolynomial.C (la p.2 0) * MvPolynomial.X (Sum.inl (p.1, 0))
    + MvPolynomial.C (la p.2 1) * MvPolynomial.X (Sum.inl (p.1, 1)) + MvPolynomial.C (la p.2 2)
  else if p.1 = xl then MvPolynomial.C (lb p.2 0) * MvPolynomial.X (Sum.inl (p.1, 0))
    + MvPolynomial.C (lb p.2 1) * MvPolynomial.X (Sum.inl (p.1, 1)) + MvPolynomial.C (lb p.2 2)
  else if p.1 ∈ X then MvPolynomial.X (Sum.inr p) else 0

/-- The coordinates of the configuration points of the ear data, as polynomials in `s`: the two
picture coordinates, the `m` heights, then `1`. -/
noncomputable def earPointPolyGrade (p : α × Fin (m + 1 + 2)) :
    MvPolynomial ((α × Fin 2) ⊕ (α × Fin m)) K :=
  Matrix.vecCons (earPicturePolyGrade V₁ q₁ (p.1, 0)) (Matrix.vecCons
    (earPicturePolyGrade V₁ q₁ (p.1, 1))
    (Fin.snoc (fun i => earHeightPolyGrade V₁ z₁ xf xl X la lb (p.1, i)) 1)) p.2

/-- The picture coordinates of the ear data evaluate to those of `earPictureGrade`. -/
theorem eval_earPicturePolyGrade (s : (α × Fin 2) ⊕ (α × Fin m) → K) (p : α × Fin 2) :
    MvPolynomial.eval s (earPicturePolyGrade V₁ q₁ p) = earPictureGrade V₁ q₁ s p := by
  unfold earPicturePolyGrade earPictureGrade
  split_ifs <;> simp

/-- The points of the configuration are polynomial in the ear data: the polynomial
`earPointPolyGrade`, evaluated at `s`, is the coordinate of `earConfigGrade`. -/
theorem eval_earPointPolyGrade (s : (α × Fin 2) ⊕ (α × Fin m) → K) (p : α × Fin (m + 1 + 2)) :
    MvPolynomial.eval s (earPointPolyGrade V₁ q₁ z₁ xf xl X la lb p) =
      earConfigGrade V₁ q₁ z₁ xf xl X la lb s p := by
  obtain ⟨w, j⟩ := p
  simp only [earPointPolyGrade, earConfigGrade, pencilConfigPointGrade]
  rw [map_vecCons_vecCons_snoc (MvPolynomial.eval s)]
  congr 3
  · exact eval_earPicturePolyGrade V₁ q₁ s _
  · exact eval_earPicturePolyGrade V₁ q₁ s _
  · funext i
    simp only [earHeightPolyGrade, earHeightGrade, earHeight]
    by_cases hw : w ∈ V₁
    · simp [hw]
    · by_cases hf : w = xf
      · subst hf
        simp [hw, dotProduct, Fin.sum_univ_three, pencilPicturePoint, earPictureGrade]
      · by_cases hl : w = xl
        · subst hl
          simp [hw, hf, dotProduct, Fin.sum_univ_three, pencilPicturePoint, earPictureGrade]
        · by_cases hX : w ∈ X <;> simp [hw, hf, hl, hX]
  · simp

/-- A polynomial `P` in the picture, read at `q(s)`, is a polynomial in the ear data, `P` with the
picture coordinates substituted by `earPicturePolyGrade`. -/
theorem eval_bind₁_earPicturePolyGrade (s : (α × Fin 2) ⊕ (α × Fin m) → K)
    (P : MvPolynomial (α × Fin 2) K) :
    MvPolynomial.eval s (MvPolynomial.bind₁ (earPicturePolyGrade V₁ q₁) P) =
      MvPolynomial.eval (earPictureGrade V₁ q₁ s) P := by
  rw [MvPolynomial.eval_bind₁]
  exact congrArg (fun f => MvPolynomial.eval f P) (funext (eval_earPicturePolyGrade V₁ q₁ s))

end EarDataGrade

section EarDataGradeFacts

variable {V₁ : Set α} {q₁ : α × Fin 2 → K} {z₁ : α × Fin m → K} {xf xl : α} {X : Set α}
  {la lb : Fin m → Fin 3 → K}

omit [Field K] in
/-- On `V₁` the picture of the ear data is the base picture. -/
theorem earPictureGrade_of_mem (s : (α × Fin 2) ⊕ (α × Fin m) → K) {w : α} (hw : w ∈ V₁)
    (i : Fin 2) : earPictureGrade V₁ q₁ s (w, i) = q₁ (w, i) := by
  simp [earPictureGrade, hw]

/-- On `V₁` the points of the ear data are those of the base data. -/
theorem earConfigGrade_of_mem (s : (α × Fin 2) ⊕ (α × Fin m) → K) {w : α} (hw : w ∈ V₁)
    (j : Fin (m + 1 + 2)) :
    earConfigGrade V₁ q₁ z₁ xf xl X la lb s (w, j) = pencilConfigPointGrade q₁ z₁ w j := by
  simp only [earConfigGrade, pencilConfigPointGrade_eq_gradeMk, earPictureGrade_of_mem s hw]
  congr 2
  funext i
  simp [earHeightGrade, earHeight, hw]

/-- The point of `xf`, off `V₁`, is `σ_a` of its picture with last
coordinate `1`, a vector of `Π_a`. -/
theorem earConfigGrade_first (s : (α × Fin 2) ⊕ (α × Fin m) → K) (hw : xf ∉ V₁) :
    (fun j => earConfigGrade V₁ q₁ z₁ xf xl X la lb s (xf, j)) =
      gradeSigma la ![s (Sum.inl (xf, 0)), s (Sum.inl (xf, 1)), 1] := by
  have h0 : earPictureGrade V₁ q₁ s (xf, 0) = s (Sum.inl (xf, 0)) := by simp [earPictureGrade, hw]
  have h1 : earPictureGrade V₁ q₁ s (xf, 1) = s (Sum.inl (xf, 1)) := by simp [earPictureGrade, hw]
  funext j
  simp only [earConfigGrade, pencilConfigPointGrade_eq_gradeMk, gradeSigma_apply, h0, h1]
  congr 2
  funext i
  simp only [earHeightGrade, earHeight, hw, ↓reduceIte]
  congr 1; funext c; fin_cases c <;> simp [pencilPicturePoint, h0, h1]

/-- The point of `xl`, off `V₁` and distinct from `xf`, is `σ_b` of its
picture with last coordinate `1`, a vector of `Π_b`. -/
theorem earConfigGrade_last (s : (α × Fin 2) ⊕ (α × Fin m) → K) (hw : xl ∉ V₁) (hfl : xl ≠ xf) :
    (fun j => earConfigGrade V₁ q₁ z₁ xf xl X la lb s (xl, j)) =
      gradeSigma lb ![s (Sum.inl (xl, 0)), s (Sum.inl (xl, 1)), 1] := by
  have h0 : earPictureGrade V₁ q₁ s (xl, 0) = s (Sum.inl (xl, 0)) := by simp [earPictureGrade, hw]
  have h1 : earPictureGrade V₁ q₁ s (xl, 1) = s (Sum.inl (xl, 1)) := by simp [earPictureGrade, hw]
  funext j
  simp only [earConfigGrade, pencilConfigPointGrade_eq_gradeMk, gradeSigma_apply, h0, h1]
  congr 2
  funext i
  simp only [earHeightGrade, earHeight, hw, hfl, ↓reduceIte]
  congr 1; funext c; fin_cases c <;> simp [pencilPicturePoint, h0, h1]

/-- The point of any other body `w` of `X` is the free vector with
picture `(s (inl (w, ·)))`, heights `s (inr (w, ·))` and last coordinate `1`. -/
theorem earConfigGrade_of_mem_X (s : (α × Fin 2) ⊕ (α × Fin m) → K) {w : α} (hw : w ∉ V₁)
    (hf : w ≠ xf) (hl : w ≠ xl) (hX : w ∈ X) :
    (fun j => earConfigGrade V₁ q₁ z₁ xf xl X la lb s (w, j)) =
      gradeMk (s (Sum.inl (w, 0))) (s (Sum.inl (w, 1))) (fun i => s (Sum.inr (w, i))) 1 := by
  funext j
  have h0 : earPictureGrade V₁ q₁ s (w, 0) = s (Sum.inl (w, 0)) := by simp [earPictureGrade, hw]
  have h1 : earPictureGrade V₁ q₁ s (w, 1) = s (Sum.inl (w, 1)) := by simp [earPictureGrade, hw]
  simp only [earConfigGrade, pencilConfigPointGrade_eq_gradeMk, h0, h1]
  congr 2
  funext i
  simp [earHeightGrade, earHeight, hw, hf, hl, hX]

/-- The point of a body reads only that body's coordinates of the ear data. -/
theorem earConfigGrade_congr {s s' : (α × Fin 2) ⊕ (α × Fin m) → K} {w : α}
    (hs : ∀ i, s (Sum.inl (w, i)) = s' (Sum.inl (w, i)))
    (ht : ∀ i, s (Sum.inr (w, i)) = s' (Sum.inr (w, i))) (j : Fin (m + 1 + 2)) :
    earConfigGrade V₁ q₁ z₁ xf xl X la lb s (w, j) =
      earConfigGrade V₁ q₁ z₁ xf xl X la lb s' (w, j) := by
  have hq : ∀ i, earPictureGrade V₁ q₁ s (w, i) = earPictureGrade V₁ q₁ s' (w, i) := fun i => by
    simp [earPictureGrade, hs]
  simp only [earConfigGrade, pencilConfigPointGrade_eq_gradeMk, hq]
  congr 2
  funext i
  have hp : pencilPicturePoint (earPictureGrade V₁ q₁ s) w =
      pencilPicturePoint (earPictureGrade V₁ q₁ s') w := by
    funext c; fin_cases c <;> simp [pencilPicturePoint, hq]
  simp only [earHeightGrade, earHeight, hp, ht]

end EarDataGradeFacts

open Classical in
/-- **The heights of ear data are lifting heights** (`lem:pencil-chain-placements`): at a
picture admissible for `G`, the base heights `z₁ ∈ L_{G[V₁]}(q)`, continued by planes `la`, `lb`
agreeing with `z₁` on the closed neighbourhoods of `a`, `b` in `G[V₁]` to the first and last
interior bodies and freely in the middle, form a height of `G`. This is
`Graph.earExtend_mem_liftingSpace` with the planes and the free heights explicit; its proof is the
same, through `Graph.mem_liftingSpace_of_ear`. -/
theorem _root_.Graph.earHeight_mem_liftingSpace [Finite α] {G : Graph α β} {V₁ : Set α}
    {k : ℕ} {x : Fin k → α} {a b : α} {e : Fin (k + 1) → β} (hk : 2 ≤ k)
    (hcover : V(G) = V₁ ∪ Set.range x) (hinj : Function.Injective x) (hxV₁ : ∀ i, x i ∉ V₁)
    (ha : a ∈ V₁) (hb : b ∈ V₁) (hab : a ≠ b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {z₁ : α → K}
    (hz₁ : z₁ ∈ (G.induce V₁).liftingSpace q) {la lb : Fin 3 → K}
    (hla : ∀ w ∈ (G.induce V₁).closedNbhd a, z₁ w = la ⬝ᵥ pencilPicturePoint q w)
    (hlb : ∀ w ∈ (G.induce V₁).closedNbhd b, z₁ w = lb ⬝ᵥ pencilPicturePoint q w) (m : α → K) :
    earHeight V₁ z₁ (x ⟨0, by omega⟩) (x ⟨k - 1, by omega⟩) (Set.range x) la lb q m
      ∈ G.liftingSpace q := by
  have hx0l : x ⟨0, by omega⟩ ≠ x ⟨k - 1, by omega⟩ := fun h => by
    have := hinj h; simp [Fin.ext_iff] at this; omega
  set z := earHeight V₁ z₁ (x ⟨0, by omega⟩) (x ⟨k - 1, by omega⟩) (Set.range x) la lb q m
    with hzdef
  have hzV₁ : ∀ w ∈ V₁, z w = z₁ w := fun w hw => by simp [hzdef, earHeight, hw]
  have hz0 : z (x ⟨0, by omega⟩) = la ⬝ᵥ pencilPicturePoint q (x ⟨0, by omega⟩) := by
    simp [hzdef, earHeight, hxV₁]
  have hzl : z (x ⟨k - 1, by omega⟩) = lb ⬝ᵥ pencilPicturePoint q (x ⟨k - 1, by omega⟩) := by
    simp [hzdef, earHeight, hxV₁, hx0l.symm]
  refine G.mem_liftingSpace_of_ear hcover hinj hxV₁ ha hb hpath hsep hq (fun w hw => ?_)
    (fun v hv => ?_)
  · rw [hcover] at hw
    simp only [Set.mem_union, not_or] at hw
    have h0 : w ≠ x ⟨0, by omega⟩ := fun h => hw.2 ⟨_, h.symm⟩
    have hl : w ≠ x ⟨k - 1, by omega⟩ := fun h => hw.2 ⟨_, h.symm⟩
    simp [hzdef, earHeight, hw.1, h0, hl, hw.2]
  · by_cases hva : v = a
    · subst hva
      refine ⟨la, fun w hw => ?_⟩
      rcases G.mem_closedNbhd_induce_of_ear (by omega) hxV₁ ha hb hpath hsep hv hw with
        hw' | ⟨-, rfl⟩ | ⟨h, rfl⟩
      · rw [hzV₁ w (Graph.closedNbhd_subset_vertexSet hv hw')]; exact hla w hw'
      · exact hz0
      · exact absurd h hab
    · by_cases hvb : v = b
      · subst hvb
        refine ⟨lb, fun w hw => ?_⟩
        rcases G.mem_closedNbhd_induce_of_ear (by omega) hxV₁ ha hb hpath hsep hv hw with
          hw' | ⟨h, -⟩ | ⟨-, rfl⟩
        · rw [hzV₁ w (Graph.closedNbhd_subset_vertexSet hv hw')]; exact hlb w hw'
        · exact absurd h hva
        · exact hzl
      · obtain ⟨h, hh⟩ := hz₁.2 v hv
        refine ⟨h, fun w hw => ?_⟩
        rcases G.mem_closedNbhd_induce_of_ear (by omega) hxV₁ ha hb hpath hsep hv hw with
          hw' | ⟨h', -⟩ | ⟨h', -⟩
        · rw [hzV₁ w (Graph.closedNbhd_subset_vertexSet hv hw')]; exact hh w hw'
        · exact absurd h' hva
        · exact absurd h' hvb

open Classical in
/-- `lem:pencil-chain-placements`: over base data on `V₁` for an open ear `a - x - b` of `G`
(`2 ≤ k` interior bodies, `a ≠ b` in `V₁`), at a picture `q` admissible for `G` the heights `z(s)`
of any ear data lie in the grade lifting space of `G`: height by height,
`Graph.earHeight_mem_liftingSpace`. -/
theorem _root_.Graph.earHeightGrade_mem_liftingSpaceGrade [Finite α] {G : Graph α β}
    {V₁ : Set α} {k : ℕ} {x : Fin k → α} {a b : α} {e : Fin (k + 1) → β} (hk : 2 ≤ k)
    (hcover : V(G) = V₁ ∪ Set.range x) (hinj : Function.Injective x) (hxV₁ : ∀ i, x i ∉ V₁)
    (ha : a ∈ V₁) (hb : b ∈ V₁) (hab : a ≠ b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {z₁ : α × Fin m → K}
    (hz₁ : z₁ ∈ (G.induce V₁).liftingSpaceGrade q m) {la lb : Fin m → Fin 3 → K}
    (hla : ∀ i, ∀ w ∈ (G.induce V₁).closedNbhd a, z₁ (w, i) = la i ⬝ᵥ pencilPicturePoint q w)
    (hlb : ∀ i, ∀ w ∈ (G.induce V₁).closedNbhd b, z₁ (w, i) = lb i ⬝ᵥ pencilPicturePoint q w)
    (t : α × Fin m → K) :
    earHeightGrade V₁ z₁ (x ⟨0, by omega⟩) (x ⟨k - 1, by omega⟩) (Set.range x) la lb q t
      ∈ G.liftingSpaceGrade q m :=
  Graph.mem_liftingSpaceGrade.2 fun i =>
    G.earHeight_mem_liftingSpace hk hcover hinj hxV₁ ha hb hab hpath hsep hq
      (Graph.mem_liftingSpaceGrade.1 hz₁ i) (hla i) (hlb i) _

/-! ## Ear data realize every family of points (the placements of `def:pencil-chain-placements`) -/

section EarDataGradeRange

variable {V₁ : Set α} {q₁ : α × Fin 2 → K} {z₁ : α × Fin m → K} {xf xl : α} {X : Set α}
  {la lb : Fin m → Fin 3 → K}

/-- A vector of `Π = range (gradeSigma h)` with last coordinate `1` is `gradeSigma h` of its first,
second and last coordinates (`gradeSigma` keeps those three). -/
theorem gradeSigma_eq_of_mem_range {h : Fin m → Fin 3 → K} {y : Fin (m + 1 + 2) → K}
    (hy : y ∈ LinearMap.range (gradeSigma h)) (hy1 : y (Fin.last (m + 2)) = 1) :
    gradeSigma h ![y 0, y 1, 1] = y := by
  obtain ⟨c, rfl⟩ := hy
  congr 1
  have h0 := congr_fun (gradeSigma_apply h c) 0
  have h1 := congr_fun (gradeSigma_apply h c) 1
  have h2 := congr_fun (gradeSigma_apply h c) (Fin.last (m + 2))
  rw [gradeMk_apply_last] at h2
  funext i; fin_cases i
  · simp [gradeSigma_apply]
  · simp [gradeSigma_apply]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [← hy1, h2]

/-- Every placement comes from ear data: points with last coordinate `1` at interior bodies, in
`Π_a` at `xf` and in `Π_b` at `xl`, are the points of an ear datum, which keeps the coordinates of
`s₀` at every other body. -/
theorem exists_earConfigGrade_eq {ι : Type*} (v : ι → α) (hv : Function.Injective v)
    (hvV₁ : ∀ i, v i ∉ V₁) (hvX : ∀ i, v i = xf ∨ v i = xl ∨ v i ∈ X) (hfl : xl ≠ xf)
    (Y : ι → Fin (m + 1 + 2) → K) (hY1 : ∀ i, Y i (Fin.last (m + 2)) = 1)
    (hYa : ∀ i, v i = xf → Y i ∈ LinearMap.range (gradeSigma la))
    (hYb : ∀ i, v i = xl → Y i ∈ LinearMap.range (gradeSigma lb))
    (s₀ : (α × Fin 2) ⊕ (α × Fin m) → K) :
    ∃ s, (∀ i j, earConfigGrade V₁ q₁ z₁ xf xl X la lb s (v i, j) = Y i j) ∧
      ∀ w, w ∉ Set.range v → ∀ j,
        earConfigGrade V₁ q₁ z₁ xf xl X la lb s (w, j) =
          earConfigGrade V₁ q₁ z₁ xf xl X la lb s₀ (w, j) := by
  classical
  set s : (α × Fin 2) ⊕ (α × Fin m) → K := Sum.elim
    (fun p => Function.extend v (fun i => ![Y i 0, Y i 1] p.2) (fun w => s₀ (Sum.inl (w, p.2))) p.1)
    (fun p => Function.extend v (fun i => gradeHeights (Y i) p.2) (fun w => s₀ (Sum.inr (w, p.2)))
      p.1) with hs
  refine ⟨s, fun i => ?_, fun w hw j => earConfigGrade_congr (fun c => ?_) (fun c => ?_) j⟩
  · have hp0 : s (Sum.inl (v i, 0)) = Y i 0 := by simp [hs, hv.extend_apply]
    have hp1 : s (Sum.inl (v i, 1)) = Y i 1 := by simp [hs, hv.extend_apply]
    intro j
    by_cases ha : v i = xf
    · subst ha
      rw [congr_fun (earConfigGrade_first s (hvV₁ i)) j, hp0, hp1,
        gradeSigma_eq_of_mem_range (hYa i rfl) (hY1 i)]
    by_cases hb : v i = xl
    · subst hb
      rw [congr_fun (earConfigGrade_last s (hvV₁ i) hfl) j, hp0, hp1,
        gradeSigma_eq_of_mem_range (hYb i rfl) (hY1 i)]
    have hX := ((hvX i).resolve_left ha).resolve_left hb
    have hh : (fun c => s (Sum.inr (v i, c))) = gradeHeights (Y i) := by
      funext c; simp [hs, hv.extend_apply]
    rw [congr_fun (earConfigGrade_of_mem_X s (hvV₁ i) ha hb hX) j, hp0, hp1, hh, ← hY1 i,
      ← gradeMk_eta]
  · simp [hs, Function.extend_apply' _ _ _ (by simpa using hw)]
  · simp [hs, Function.extend_apply' _ _ _ (by simpa using hw)]

/-- A condition `C` on the points of the interior bodies `v 0, …, v (n + 1)` that holds at the
placements of the chain off the zero set of a polynomial `f` in the points, nonzero at a placement,
holds at the points of the ear data off the zero set of a nonzero polynomial in the ear data: `f`
with `earPointPolyGrade` substituted. The first body is `xf` and the last is `xl`, so the points of
ear data are a placement (`earConfigGrade_first`, `earConfigGrade_last`), and every placement comes
from ear data (`exists_earConfigGrade_eq`). -/
theorem exists_mvPolynomial_earDataGrade {n : ℕ} {v : Fin (n + 2) → α}
    (hv : Function.Injective v) (hvV₁ : ∀ i, v i ∉ V₁) (hvX : ∀ i, v i ∈ X) (hxf : v 0 = xf)
    (hxl : v (Fin.last (n + 1)) = xl) {C : (Fin (n + 2) → Fin (m + 1 + 2) → K) → Prop}
    (hC : ∃ f : MvPolynomial (Fin (n + 2) × Fin (m + 1 + 2)) K,
      (∃ Y : Fin (n + 2) → Fin (m + 1 + 2) → K, (∀ i, Y i (Fin.last (m + 2)) = 1) ∧
        Y 0 ∈ LinearMap.range (gradeSigma la) ∧
        Y (Fin.last (n + 1)) ∈ LinearMap.range (gradeSigma lb) ∧
        MvPolynomial.eval (fun p => Y p.1 p.2) f ≠ 0) ∧
      ∀ Y : Fin (n + 2) → Fin (m + 1 + 2) → K, (∀ i, Y i (Fin.last (m + 2)) = 1) →
        Y 0 ∈ LinearMap.range (gradeSigma la) →
        Y (Fin.last (n + 1)) ∈ LinearMap.range (gradeSigma lb) →
        MvPolynomial.eval (fun p => Y p.1 p.2) f ≠ 0 → C Y) :
    ∃ g : MvPolynomial ((α × Fin 2) ⊕ (α × Fin m)) K, g ≠ 0 ∧ ∀ s, MvPolynomial.eval s g ≠ 0 →
      C (fun i j => earConfigGrade V₁ q₁ z₁ xf xl X la lb s (v i, j)) := by
  subst hxf hxl
  obtain ⟨f, ⟨Y, hY1, hYa, hYb, hYf⟩, hf⟩ := hC
  have hfl : v (Fin.last (n + 1)) ≠ v 0 := hv.ne (by simp [Fin.ext_iff])
  obtain ⟨s, hs, -⟩ := exists_earConfigGrade_eq (V₁ := V₁) (q₁ := q₁) (z₁ := z₁) v hv hvV₁
    (fun i => Or.inr (Or.inr (hvX i))) hfl Y hY1 (fun i hi => hv hi ▸ hYa)
    (fun i hi => hv hi ▸ hYb) 0
  have hg : ∀ s, MvPolynomial.eval s (MvPolynomial.bind₁ (fun p : Fin (n + 2) × Fin (m + 1 + 2) =>
      earPointPolyGrade V₁ q₁ z₁ (v 0) (v (Fin.last (n + 1))) X la lb (v p.1, p.2)) f) =
      MvPolynomial.eval (fun p => earConfigGrade V₁ q₁ z₁ (v 0) (v (Fin.last (n + 1))) X la lb s
        (v p.1, p.2)) f := fun s => by
    simp only [MvPolynomial.eval_bind₁, eval_earPointPolyGrade]
  refine ⟨_, fun h => hYf ?_, fun s hs => hf _ (fun i => by simp [earConfigGrade])
    ⟨_, (earConfigGrade_first s (hvV₁ _)).symm⟩ ⟨_, (earConfigGrade_last s (hvV₁ _) hfl).symm⟩
    (hg s ▸ hs)⟩
  simpa only [h, map_zero, hs] using (hg s).symm

end EarDataGradeRange

/-! ## Openness along a polynomial parametrization, in every dimension -/

section TransferGrade

variable {σ : Type*}

/-- A rank lower bound is open along a polynomial parametrization, at a witness with nonzero hinges:
`lem:rank-polynomial-of-le-finrank` with the picture polynomial in further parameters, a step of the
proof of `lem:pencil-chain-suppressed`. -/
theorem exists_mvPolynomial_le_finrank_ofNormals_bind_grade [Finite α] [Finite β]
    (H : Graph α β) (ends : β → α × α) (hends : Graph.RecordsLinks H ends)
    (P : α × Fin (k + 2) → MvPolynomial σ K) {s₀ : σ → K}
    (hne : ∀ e, H.IsLink e (ends e).1 (ends e).2 →
      (PanelHingeFramework.ofNormals (k := k) H ends
        (fun p => MvPolynomial.eval s₀ (P p))).toBodyHinge.supportExtensor e ≠ 0)
    {N : ℕ} (hN : N ≤ Module.finrank K (Submodule.span K
      (PanelHingeFramework.ofNormals (k := k) H ends
        (fun p => MvPolynomial.eval s₀ (P p))).toBodyHinge.rigidityRows)) :
    ∃ Q : MvPolynomial σ K, MvPolynomial.eval s₀ Q ≠ 0 ∧ ∀ s, MvPolynomial.eval s Q ≠ 0 →
      N ≤ Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals (k := k) H ends
          (fun p => MvPolynomial.eval s (P p))).toBodyHinge.rigidityRows) := by
  obtain ⟨Q, hQ₀, hQ⟩ :=
    PanelHingeFramework.exists_rankPolynomial_of_le_finrank_linking H ends hends hne hN
  refine ⟨MvPolynomial.bind₁ P Q, by rwa [MvPolynomial.eval_bind₁], fun s hs => hQ _ ?_⟩
  rwa [MvPolynomial.eval_bind₁] at hs

/-- A span lower bound `dim(ρ + span F) ≥ N`, for joins of polynomial points, is open along the
parametrization (a step of `lem:pencil-chain-suppressed`). -/
theorem exists_mvPolynomial_le_finrank_sup_span_normalsJoin {ι : Type*}
    (ρ : Submodule K (⋀[K]^2 (Fin (k + 2) → K))) (P : α × Fin (k + 2) → MvPolynomial σ K)
    (u w : ι → α) {s₀ : σ → K} {N : ℕ}
    (hN : N ≤ Module.finrank K ↥(ρ ⊔ Submodule.span K (Set.range fun i =>
      normalsJoin (fun j => MvPolynomial.eval s₀ (P (u i, j)))
        (fun j => MvPolynomial.eval s₀ (P (w i, j)))))) :
    ∃ Q : MvPolynomial σ K, MvPolynomial.eval s₀ Q ≠ 0 ∧ ∀ s, MvPolynomial.eval s Q ≠ 0 →
      N ≤ Module.finrank K ↥(ρ ⊔ Submodule.span K (Set.range fun i =>
        normalsJoin (fun j => MvPolynomial.eval s (P (u i, j)))
          (fun j => MvPolynomial.eval s (P (w i, j))))) := by
  classical
  have : Module.Free K ρ := Module.Free.of_divisionRing K ρ
  have : Module.Finite K ρ := inferInstance
  set bρ := Module.finBasis K ρ
  set b := (Pi.basisFun K (Fin (k + 2))).exteriorPower 2
  set G : (σ → K) → Fin (Module.finrank K ρ) ⊕ ι → ⋀[K]^2 (Fin (k + 2) → K) := fun s =>
    Sum.elim (fun i => (bρ i : ⋀[K]^2 (Fin (k + 2) → K))) (fun i =>
      normalsJoin (fun j => MvPolynomial.eval s (P (u i, j)))
        (fun j => MvPolynomial.eval s (P (w i, j)))) with hG
  have hspan : ∀ s, Submodule.span K (Set.range (G s)) = ρ ⊔ Submodule.span K (Set.range fun i =>
      normalsJoin (fun j => MvPolynomial.eval s (P (u i, j)))
        (fun j => MvPolynomial.eval s (P (w i, j)))) := by
    intro s
    rw [hG, Set.Sum.elim_range, Submodule.span_union]
    congr 1
    have := congrArg (Submodule.map ρ.subtype) bρ.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  set c : Fin (Module.finrank K ρ) ⊕ ι → Set.powersetCard (Fin (k + 2)) 2 → MvPolynomial σ K :=
    Sum.elim (fun i t => MvPolynomial.C (b.repr (bρ i) t)) (fun i t =>
      MvPolynomial.aeval (fun p : (ι ⊕ ι) × Fin (k + 2) => Sum.elim (fun i j => P (u i, j))
        (fun i j => P (w i, j)) p.1 p.2) (normalsJoinPoly (K := K) (Sum.inl i) (Sum.inr i) t))
    with hc
  have hGc : ∀ s i t, b.repr (G s i) t = MvPolynomial.eval s (c i t) := by
    intro s i t
    rcases i with i | i
    · simp [hG, hc, b]
    · simp only [hG, hc, Sum.elim_inr]
      have : MvPolynomial.eval s (MvPolynomial.aeval (fun p : (ι ⊕ ι) × Fin (k + 2) =>
          Sum.elim (fun i j => P (u i, j)) (fun i j => P (w i, j)) p.1 p.2)
          (normalsJoinPoly (K := K) (Sum.inl i) (Sum.inr i) t)) =
          MvPolynomial.eval (fun p : (ι ⊕ ι) × Fin (k + 2) => Sum.elim
            (fun i j => MvPolynomial.eval s (P (u i, j)))
            (fun i j => MvPolynomial.eval s (P (w i, j))) p.1 p.2)
            (normalsJoinPoly (K := K) (Sum.inl i) (Sum.inr i) t) := by
        rw [← MvPolynomial.coe_aeval_eq_eval]
        change MvPolynomial.aeval s (MvPolynomial.aeval _ _) = _
        rw [MvPolynomial.comp_aeval_apply]
        have hfun : (fun p : (ι ⊕ ι) × Fin (k + 2) => MvPolynomial.aeval s (Sum.elim
            (fun i j => P (u i, j)) (fun i j => P (w i, j)) p.1 p.2)) = fun p => Sum.elim
            (fun i j => MvPolynomial.eval s (P (u i, j)))
            (fun i j => MvPolynomial.eval s (P (w i, j))) p.1 p.2 := by
          funext p; rcases p with ⟨i | i, j⟩ <;> simp
        rw [hfun]; rfl
      rw [this, normalsJoinPoly_eval]
      rfl
  obtain ⟨Q, hQ₀, hQ⟩ := exists_mvPolynomial_le_finrank_span_of_repr b G c hGc
    (s₀ := s₀) (N := N) (by rw [hspan]; exact hN)
  exact ⟨Q, hQ₀, fun s hs => by rw [← hspan]; exact hQ s hs⟩

end TransferGrade

end CombinatorialRigidity.Molecular
