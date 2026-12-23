/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.LinearAlgebra.Matrix.Alternating
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Fields that preserve a form: the sphere and hyperbolic space (`sec:space-forms-forms`)

A geometry of dimension `d` is given by a symmetric invertible matrix `p` of order `d + 1`. The
sphere `x ⬝ᵥ x = 1` is given by `p = 1`. Hyperbolic space, one sheet of `x ⬝ᵥ p *ᵥ x = -1`, is given
by `p = diag(1, …, 1, -1)` (`lorentz`). The distance of `x` and `y` is a function of `x ⬝ᵥ p *ᵥ y`.
So the vectors `v x` at the points `x` of a set `X` are the velocities of a rigid motion iff
`v x ⬝ᵥ p *ᵥ x = 0` and `v x ⬝ᵥ p *ᵥ y + x ⬝ᵥ p *ᵥ v y = 0` for all `x` and `y` in `X`
(`formFields p X`). The file proves:

* `hasDerivAt_dotProduct_mulVec`, `hasDerivAt_arccos_iff`, `hasDerivAt_arcosh_iff`
  (`lem:distance-derivative`): why the second condition says that no distance changes to first
  order;
* `existsUnique_of_mem_formFields` (`thm:form-field`): if `X` spans, `v x = M *ᵥ x` for exactly one
  matrix `M` with `p * M` alternating. No linearity and no continuity is assumed, `K` is any field,
  and it is not used that `X` is a quadric;
* `finrank_formFields` (`cor:form-field-finrank`): these fields have dimension `n.choose 2`;
* `sphere_field` and `hyperbolic_field` (`cor:sphere-hyperbolic-field`): the case of the sphere and
  of hyperbolic space.

The facts are classical: the matrices `M` are the Lie algebra of the orthogonal group of the form.
-/

@[expose] public section

open Module Matrix

namespace CombinatorialRigidity.SpaceForms

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

/-! ## Why "no distance changes" -/

/-- The derivative of `x t ⬝ᵥ p *ᵥ y t` for moving points `x t` and `y t`
(`lem:distance-derivative`). -/
theorem hasDerivAt_dotProduct_mulVec (p : Matrix n n ℝ) {x y : ℝ → n → ℝ} {x' y' : n → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => x s ⬝ᵥ p *ᵥ y s) (x' ⬝ᵥ p *ᵥ y t + x t ⬝ᵥ p *ᵥ y') t := by
  have h1 : ∀ i, HasDerivAt (fun s => (p *ᵥ y s) i) ((p *ᵥ y') i) t := fun i =>
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hy j).const_mul (p i j)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_pi.1 hx i).mul (h1 i)
  rwa [Finset.sum_add_distrib] at h2

/-- If `f` has a nonzero derivative `c` at `f t`, then `f ∘ g` is constant to first order at `t` iff
`g` is. -/
private theorem hasDerivAt_comp_zero_iff {f g : ℝ → ℝ} {c g' t : ℝ} (hf : HasDerivAt f c (g t))
    (hc : c ≠ 0) (hg : HasDerivAt g g' t) : HasDerivAt (fun s => f (g s)) 0 t ↔ g' = 0 := by
  have h := hf.comp t hg
  refine ⟨fun h0 => (mul_eq_zero.1 (h.unique h0)).resolve_left hc, fun h0 => ?_⟩
  rwa [h0, mul_zero] at h

/-- **On the sphere** (`lem:distance-derivative`): the distance of two moving points with scalar
product `f t` is `arccos (f t)`. If the points are not equal or opposite, it is constant to first
order iff `f` is. -/
theorem hasDerivAt_arccos_iff {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (h1 : -1 < f t)
    (h2 : f t < 1) : HasDerivAt (fun s => Real.arccos (f s)) 0 t ↔ f' = 0 := by
  have h3 : √(1 - f t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  exact hasDerivAt_comp_zero_iff (Real.hasDerivAt_arccos h1.ne' h2.ne) (by simp [h3]) hf

/-- **In hyperbolic space** (`lem:distance-derivative`): the distance of two moving points with
`x ⬝ᵥ p *ᵥ y = -f t` is `arcosh (f t)`. If the points are not equal, it is constant to first order
iff `f` is. -/
theorem hasDerivAt_arcosh_iff {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (h1 : 1 < f t) :
    HasDerivAt (fun s => Real.arcosh (f s)) 0 t ↔ f' = 0 := by
  have h3 : √(f t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  exact hasDerivAt_comp_zero_iff (Real.hasDerivAt_arcosh (Set.mem_Ioi.2 h1)) (by simp [h3]) hf

/-! ## Fields that preserve a form -/

/-- **Fields that preserve the form `p` to first order** on the set `X` (`def:form-field`). The
first condition says that the field is tangent to `x ⬝ᵥ p *ᵥ x = c`. It follows from the second one
if `p` is symmetric and `2 ≠ 0` (`mem_formFields_iff`). -/
def formFields (p : Matrix n n K) (X : Set (n → K)) : Submodule K (X → n → K) where
  carrier := {v | (∀ x, v x ⬝ᵥ p *ᵥ x.1 = 0) ∧ ∀ x y, v x ⬝ᵥ p *ᵥ y.1 + x.1 ⬝ᵥ p *ᵥ v y = 0}
  zero_mem' := by simp
  add_mem' := fun hv hw => ⟨fun x => by rw [Pi.add_apply, add_dotProduct, hv.1, hw.1, add_zero],
    fun x y => by
      simp only [Pi.add_apply, add_dotProduct, mulVec_add, dotProduct_add]
      linear_combination hv.2 x y + hw.2 x y⟩
  smul_mem' := fun c v hv => ⟨fun x => by rw [Pi.smul_apply, smul_dotProduct, hv.1, smul_zero],
    fun x y => by
      simp only [Pi.smul_apply, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
      linear_combination c * hv.2 x y⟩

theorem mem_formFields {p : Matrix n n K} {X : Set (n → K)} {v : X → n → K} :
    v ∈ formFields p X ↔
      (∀ x, v x ⬝ᵥ p *ᵥ x.1 = 0) ∧ ∀ x y, v x ⬝ᵥ p *ᵥ y.1 + x.1 ⬝ᵥ p *ᵥ v y = 0 := Iff.rfl

/-- A symmetric matrix `p` gives a symmetric form. -/
theorem dotProduct_mulVec_symm {p : Matrix n n K} (hs : pᵀ = p) (x y : n → K) :
    x ⬝ᵥ p *ᵥ y = y ⬝ᵥ p *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

/-- If `2 ≠ 0`, the condition on tangency follows (`lem:form-field-iff`). -/
theorem mem_formFields_iff (h2 : (2 : K) ≠ 0) {p : Matrix n n K} (hs : pᵀ = p) {X : Set (n → K)}
    {v : X → n → K} :
    v ∈ formFields p X ↔ ∀ x y, v x ⬝ᵥ p *ᵥ y.1 + x.1 ⬝ᵥ p *ᵥ v y = 0 := by
  refine ⟨fun h => h.2, fun h => ⟨fun x => ?_, h⟩⟩
  have := h x x
  rw [dotProduct_mulVec_symm hs x.1, ← two_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2

/-- For a symmetric `p`, the matrix `p * M` is alternating iff the field `x ↦ M *ᵥ x` is tangent to
the quadrics `x ⬝ᵥ p *ᵥ x = c` (`lem:tangent-matrix`). -/
theorem mul_mem_alternating_iff {p M : Matrix n n K} (hs : pᵀ = p) :
    p * M ∈ alternating n K ↔ ∀ x, M *ᵥ x ⬝ᵥ p *ᵥ x = 0 := by
  rw [mem_alternating_iff_forall_dotProduct]
  exact forall_congr' fun x => by rw [← mulVec_mulVec, dotProduct_mulVec_symm hs]

/-- If `p * M` is alternating, the field `x ↦ M *ᵥ x` preserves `p` (`lem:tangent-matrix`). -/
theorem mulVec_mem_formFields {p M : Matrix n n K} (hs : pᵀ = p) (hM : p * M ∈ alternating n K)
    (X : Set (n → K)) : (fun x : X => M *ᵥ x.1) ∈ formFields p X := by
  refine ⟨fun x => (mul_mem_alternating_iff hs).1 hM x, fun x y => ?_⟩
  have h := dotProduct_mulVec_comm_of_mem_alternating hM x.1 y.1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_symm hs y.1] at h
  rw [h, add_neg_cancel]

variable [DecidableEq n]

/-- **A field on a spanning set `X` that preserves `p` is `x ↦ M *ᵥ x` for exactly one matrix `M`
with `p * M` alternating** (`thm:form-field`). The vectors `p *ᵥ v x` and `x` are as in
`Matrix.existsUnique_mem_alternating`, where no form occurs. -/
theorem existsUnique_of_mem_formFields {p : Matrix n n K} (hs : pᵀ = p) (hp : IsUnit p)
    {X : Set (n → K)} (hX : Submodule.span K X = ⊤) {v : X → n → K} (hv : v ∈ formFields p X) :
    ∃! M : Matrix n n K, p * M ∈ alternating n K ∧ ∀ x, v x = M *ᵥ x.1 := by
  have hinj : Function.Injective fun M : Matrix n n K => p * M := hp.mul_right_injective
  obtain ⟨A, ⟨hA, hAv⟩, hu⟩ := existsUnique_mem_alternating (x := fun x : X => x.1)
    (w := fun x => p *ᵥ v x) (by rw [Subtype.range_coe, hX])
    (fun x => by rw [dotProduct_comm, dotProduct_mulVec_symm hs, hv.1])
    (fun x y => by
      rw [dotProduct_comm, dotProduct_mulVec_symm hs, dotProduct_comm (p *ᵥ v y), hv.2])
  obtain ⟨q, rfl⟩ := hp
  set r : Matrix n n K := ↑q⁻¹ with hr
  have h1 : (q : Matrix n n K) * (r * A) = A := q.mul_inv_cancel_left A
  refine ⟨r * A, ⟨h1.symm ▸ hA, fun x => ?_⟩, fun M hM => hinj ?_⟩
  · rw [← mulVec_mulVec, ← hAv, mulVec_mulVec, q.inv_mul, one_mulVec]
  · exact (hu _ ⟨hM.1, fun x => by rw [hM.2, mulVec_mulVec]⟩).trans h1.symm

/-- The fields that preserve `p` on a spanning set are the alternating matrices: `A` goes to the
field `x ↦ p⁻¹ *ᵥ A *ᵥ x`. -/
noncomputable def formFieldsEquiv {p : Matrix n n K} (hs : pᵀ = p) (hp : IsUnit p)
    {X : Set (n → K)} (hX : Submodule.span K X = ⊤) : alternating n K ≃ₗ[K] formFields p X :=
  have hpq : p * p⁻¹ = 1 := p.mul_nonsing_inv ((isUnit_iff_isUnit_det p).1 hp)
  have h1 : ∀ A, p * (p⁻¹ * A) = A := fun A => by rw [← mul_assoc, hpq, one_mul]
  LinearEquiv.ofBijective
    { toFun := fun A => ⟨fun x => (p⁻¹ * A.1) *ᵥ x.1,
        mulVec_mem_formFields hs ((h1 A.1).symm ▸ A.2) X⟩
      map_add' := fun A B => by ext x i; simp [mul_add, add_mulVec]
      map_smul' := fun c A => by ext x i; simp [smul_mulVec] } <| by
    constructor
    · intro A B h
      have h2 := (existsUnique_of_mem_formFields hs hp hX
        (mulVec_mem_formFields hs ((h1 A.1).symm ▸ A.2) X)).unique
        ⟨(h1 A.1).symm ▸ A.2, fun _ => rfl⟩
        ⟨(h1 B.1).symm ▸ B.2, fun x => congrFun (congrArg Subtype.val h) x⟩
      exact Subtype.ext (by rw [← h1 A.1, h2, h1])
    · rintro ⟨v, hv⟩
      obtain ⟨M, ⟨hM, h⟩, -⟩ := existsUnique_of_mem_formFields hs hp hX hv
      refine ⟨⟨p * M, hM⟩, Subtype.ext (funext fun x => ?_)⟩
      change (p⁻¹ * (p * M)) *ᵥ x.1 = v x
      rw [← mul_assoc, p.nonsing_inv_mul ((isUnit_iff_isUnit_det p).1 hp), one_mul, h]

/-- **The rigid motions of a curved geometry of dimension `d` have dimension `(d + 1).choose 2`**
(`cor:form-field-finrank`, at `m = d + 1`). -/
theorem finrank_formFields {m : ℕ} {p : Matrix (Fin m) (Fin m) K} (hs : pᵀ = p) (hp : IsUnit p)
    {X : Set (Fin m → K)} (hX : Submodule.span K X = ⊤) :
    finrank K (formFields p X) = m.choose 2 := by
  rw [← (formFieldsEquiv hs hp hX).finrank_eq, finrank_alternating_fin]

/-! ## The sphere and hyperbolic space -/

variable {d : ℕ}

/-- **The unit sphere** `S^d` in `ℝ^(d+1)` (`def:sphere-hyperboloid`). -/
def unitSphere (d : ℕ) : Set (Fin (d + 1) → ℝ) := {x | x ⬝ᵥ x = 1}

/-- The matrix `diag(1, …, 1, -1)` of order `d + 1` (`def:sphere-hyperboloid`). -/
def lorentz (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (Fin.snoc (fun _ => 1) (-1))

/-- **Hyperbolic space** `H^d` (`def:sphere-hyperboloid`), one sheet of the hyperboloid:
`x₁² + ⋯ + x_d² - x_{d+1}² = -1` and `x_{d+1} > 0`. -/
def hyperboloid (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | x ⬝ᵥ lorentz d *ᵥ x = -1 ∧ 0 < x (Fin.last d)}

theorem transpose_lorentz (d : ℕ) : (lorentz d)ᵀ = lorentz d := diagonal_transpose _

theorem lorentz_mul_self (d : ℕ) : lorentz d * lorentz d = 1 := by
  rw [lorentz, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  cases i using Fin.lastCases <;> simp

theorem isUnit_lorentz (d : ℕ) : IsUnit (lorentz d) :=
  IsUnit.of_mul_eq_one _ (lorentz_mul_self d)

theorem dotProduct_lorentz (x y : Fin (d + 1) → ℝ) : x ⬝ᵥ lorentz d *ᵥ y
    = (∑ i : Fin d, x i.castSucc * y i.castSucc) - x (Fin.last d) * y (Fin.last d) := by
  simp [lorentz, dotProduct, mulVec_diagonal, Fin.sum_univ_castSucc, sub_eq_add_neg]

/-- A subspace that contains the unit vectors is the whole space. -/
private theorem eq_top_of_single_mem {S : Submodule ℝ (Fin (d + 1) → ℝ)}
    (h : ∀ i, Pi.single i 1 ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ _).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa using h i

/-- The sphere spans (`lem:sphere-hyperboloid-span`). -/
theorem span_unitSphere (d : ℕ) : Submodule.span ℝ (unitSphere d) = ⊤ :=
  eq_top_of_single_mem fun i => Submodule.subset_span (by simp [unitSphere])

/-- One sheet of the hyperboloid spans (`lem:sphere-hyperboloid-span`): it has the points `e_{d+1}`
and `(3/4) e_i + (5/4) e_{d+1}`. -/
theorem span_hyperboloid (d : ℕ) : Submodule.span ℝ (hyperboloid d) = ⊤ := by
  have h0 : (Pi.single (Fin.last d) 1 : Fin (d + 1) → ℝ) ∈ hyperboloid d := by
    refine ⟨?_, by simp⟩
    rw [dotProduct_lorentz]
    simp [Fin.castSucc_ne_last]
  refine eq_top_of_single_mem fun i => ?_
  cases i using Fin.lastCases with
  | last => exact Submodule.subset_span h0
  | cast i =>
    have h1 : (3 / 4 : ℝ) • Pi.single i.castSucc (1 : ℝ) + (5 / 4 : ℝ) •
        Pi.single (Fin.last d) (1 : ℝ) ∈ hyperboloid d := by
      refine ⟨?_, by simp [(Fin.castSucc_ne_last _).symm]⟩
      rw [dotProduct_lorentz]
      simp [Pi.single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
      norm_num
    have h2 := sub_mem (Submodule.subset_span (R := ℝ) h1)
      (Submodule.smul_mem _ (5 / 4 : ℝ) (Submodule.subset_span (R := ℝ) h0))
    rw [add_sub_cancel_right] at h2
    simpa [smul_smul] using Submodule.smul_mem _ (4 / 3 : ℝ) h2

/-- **The rigid motions of the sphere** (`cor:sphere-hyperbolic-field`). Vectors `v x` at the points
of `S^d` that change no distance to first order are `v x = Ω *ᵥ x` for exactly one alternating
matrix `Ω`. -/
theorem sphere_field (v : unitSphere d → Fin (d + 1) → ℝ)
    (hv : ∀ x y, v x ⬝ᵥ y.1 + x.1 ⬝ᵥ v y = 0) :
    ∃! Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      Ω ∈ alternating (Fin (d + 1)) ℝ ∧ ∀ x, v x = Ω *ᵥ x.1 := by
  simpa only [one_mul] using existsUnique_of_mem_formFields transpose_one isUnit_one
    (span_unitSphere d) ((mem_formFields_iff two_ne_zero transpose_one).2 fun x y => by
      simpa only [one_mulVec] using hv x y)

/-- **The rigid motions of hyperbolic space** (`cor:sphere-hyperbolic-field`), on one sheet of the
hyperboloid: vectors `v x` at the points of `H^d` that change no distance to first order are
`v x = M *ᵥ x` for exactly one matrix `M` with `lorentz d * M` alternating. -/
theorem hyperbolic_field (v : hyperboloid d → Fin (d + 1) → ℝ)
    (hv : ∀ x y, v x ⬝ᵥ lorentz d *ᵥ y.1 + x.1 ⬝ᵥ lorentz d *ᵥ v y = 0) :
    ∃! M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      lorentz d * M ∈ alternating (Fin (d + 1)) ℝ ∧ ∀ x, v x = M *ᵥ x.1 :=
  existsUnique_of_mem_formFields (transpose_lorentz d) (isUnit_lorentz d) (span_hyperboloid d)
    ((mem_formFields_iff two_ne_zero (transpose_lorentz d)).2 hv)

end CombinatorialRigidity.SpaceForms
