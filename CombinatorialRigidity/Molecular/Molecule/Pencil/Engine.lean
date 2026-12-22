/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Chart
public import CombinatorialRigidity.Molecular.AlgebraicInduction.PanelHingeForms

/-!
# The coordinates of `cross₃`, and `cross₃` of independent vectors

Steps of `lem:pencil-parametrization` and `thm:pencil-nondegenerate-characterization`
(`sec:pencil-parametrization`), on the chart of `Chart.lean`.

The coordinates of `cross₃` are determinants (`cross₃_apply`), so polynomials in those of its three
vectors (`cross₃Poly`), and over an infinite field finitely many polynomials, each nonzero at some
point, have a common non-root.

`cross₃` of three independent vectors is a nonzero multiple of any nonzero vector orthogonal to
them, which writing a given nondegenerate realization in the chart uses
(`exists_pencilSeed_of_nondeg_of_selectors`, `Reseed.lean`). And the `cross₃` of three distinct
standard basis vectors is a nonzero multiple of the fourth, which gives the points at the parameters
of an index map (`exists_steerPoint_eq_smul_pi_single`, `EveryDimension/Characterization.lean`).

## Main results

* `cross₃Poly` and `cross₃Poly_eval`: `cross₃` of vectors of polynomials.
* `exists_common_eval_ne_zero_of_forall_exists`: over an infinite field, finitely many polynomials,
  each nonzero at some point, have a common non-root.
* `exists_smul_cross₃_eq_of_linearIndependent`: `cross₃` of three independent vectors is a multiple
  of any nonzero vector orthogonal to them.
* `exists_smul_pencilChartPoint_of_hubSlotNormal_eq_pi_single`: a point of the chart whose hub slots
  are distinct standard basis vectors.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## `cross₃` in coordinates -/

/-- **The coordinates of `cross₃` are determinants** (a step of
`lem:pencil-parametrization`): `cross₃ x y z i = det[x, y, z, e_i]`, the value of
`dotProduct_cross₃` at the standard basis vector `e_i = Pi.single i 1` (`dotProduct_single_one`). So
they are polynomials in the coordinates of `x`, `y` and `z` (`cross₃Poly`). -/
theorem cross₃_apply (x y z : Fin 4 → K) (i : Fin 4) :
    cross₃ x y z i = Matrix.det (Matrix.of ![x, y, z, Pi.single i 1]) := by
  rw [← dotProduct_single_one (cross₃ x y z) i, dotProduct_cross₃]

/-- **`cross₃` of vectors of polynomials** (a step of `lem:pencil-parametrization`): for
`X Y Z : Fin 4 → MvPolynomial σ K`, the coordinate `i` is `det[X, Y, Z, e_i]`, as in `cross₃_apply`
(`cross₃Poly_eval`). -/
noncomputable def cross₃Poly {σ : Type*} (X Y Z : Fin 4 → MvPolynomial σ K) (i : Fin 4) :
    MvPolynomial σ K :=
  Matrix.det (Matrix.of ![X, Y, Z, Pi.single i (1 : MvPolynomial σ K)])

/-- **The value of `cross₃Poly`**: at `q`, it is `cross₃` of the values of `X`, `Y` and `Z`, as
evaluation commutes with `Matrix.det` (`RingHom.map_det`) and takes the row `e_i` to `e_i`. -/
theorem cross₃Poly_eval {σ : Type*} (X Y Z : Fin 4 → MvPolynomial σ K) (q : σ → K) (i : Fin 4) :
    MvPolynomial.eval q (cross₃Poly X Y Z i) =
      cross₃ (fun j => MvPolynomial.eval q (X j)) (fun j => MvPolynomial.eval q (Y j))
        (fun j => MvPolynomial.eval q (Z j)) i := by
  rw [cross₃_apply, cross₃Poly, (MvPolynomial.eval q).map_det]
  congr 1
  ext a b
  fin_cases a <;> simp [RingHom.mapMatrix_apply, Pi.single_apply]

/-! ## A common non-root -/

/-- **Finitely many polynomials, each nonzero at some point, have a common non-root** (a step of
`lem:pencil-parametrization`): over an infinite field, if each of finitely many polynomials
is nonzero at some point, then at some point they are all nonzero. Each is then a nonzero
polynomial, and `MvPolynomial.exists_eval_ne_zero_of_forall_ne_zero`
(`Mathlib/Algebra/MvPolynomial/Funext.lean`) takes a non-root of their product. -/
theorem exists_common_eval_ne_zero_of_forall_exists [Infinite K] {σ ι : Type*} [Finite ι]
    (P : ι → MvPolynomial σ K) (h : ∀ i, ∃ q : σ → K, MvPolynomial.eval q (P i) ≠ 0) :
    ∃ q : σ → K, ∀ i, MvPolynomial.eval q (P i) ≠ 0 :=
  MvPolynomial.exists_eval_ne_zero_of_forall_ne_zero P fun i h0 => by
    obtain ⟨q, hq⟩ := h i
    simp [h0] at hq

/-! ## `cross₃` of three independent vectors orthogonal to a point

To write a nondegenerate realization in the chart (`lem:pencil-parametrization`, part (3)), the
point of each body is written as `cross₃` of the normals of its closed hub-neighbourhood, which are
independent, orthogonal to the point and at most three, completed by padding vectors to an
independent triple orthogonal to the point (`exists_fill_cross₃_eq_smul_of_selector`,
`Reseed.lean`). `cross₃` of three independent vectors and a nonzero vector orthogonal to them lie in
the space of the vectors orthogonal to the three, of dimension `1`, so each is a nonzero multiple of
the other (`exists_smul_cross₃_eq_of_linearIndependent`). So the chart reproduces a realization up
to a nonzero scalar at each point, which, as that proof notes, changes neither its nondegeneracy nor
the line of any hinge. -/

/-- **`cross₃` of three independent vectors is a multiple of any nonzero vector orthogonal to them**
(a step of `lem:pencil-parametrization`): for independent `n₁, n₂, n₃` and `q ≠ 0` orthogonal
to the three, `cross₃ n₁ n₂ n₃ = c • q` for some `c ≠ 0`. Both lie in the space of the vectors
orthogonal to the three (`cross₃_dotProduct_fst` and its siblings), of dimension `1`
(`finrank_toDualPerp_triple_eq`), which `q` spans; and `cross₃ n₁ n₂ n₃ ≠ 0`
(`cross₃_ne_zero_iff_linearIndependent`). -/
theorem exists_smul_cross₃_eq_of_linearIndependent {n₁ n₂ n₃ q : Fin 4 → K}
    (hLI : LinearIndependent K ![n₁, n₂, n₃]) (hq : q ≠ 0)
    (hq1 : q ⬝ᵥ n₁ = 0) (hq2 : q ⬝ᵥ n₂ = 0) (hq3 : q ⬝ᵥ n₃ = 0) :
    ∃ c : K, c ≠ 0 ∧ cross₃ n₁ n₂ n₃ = c • q := by
  set perp : Submodule K (Fin 4 → K) :=
    ⨅ j : Fin 3, LinearMap.ker ((Pi.basisFun K (Fin 4)).toDual.flip (![n₁, n₂, n₃] j)) with hperp
  have hmem : ∀ x : Fin 4 → K, x ∈ perp ↔ x ⬝ᵥ n₁ = 0 ∧ x ⬝ᵥ n₂ = 0 ∧ x ⬝ᵥ n₃ = 0 := by
    intro x
    simp only [hperp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
      piBasisFun_toDual_eq_dotProduct]
    constructor
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · rintro ⟨h0, h1, h2⟩ j; fin_cases j <;> simpa
  have hqperp : q ∈ perp := (hmem q).2 ⟨hq1, hq2, hq3⟩
  have hcperp : cross₃ n₁ n₂ n₃ ∈ perp := (hmem _).2
    ⟨cross₃_dotProduct_fst n₁ n₂ n₃, cross₃_dotProduct_snd n₁ n₂ n₃,
      cross₃_dotProduct_thd n₁ n₂ n₃⟩
  have hdim : Module.finrank K perp = 1 := finrank_toDualPerp_triple_eq hLI
  have hspan : Submodule.span K {q} = perp := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqperp)) ?_
    rw [finrank_span_singleton hq, hdim]
  rw [← hspan] at hcperp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hcperp
  have hcross_ne : cross₃ n₁ n₂ n₃ ≠ 0 := (cross₃_ne_zero_iff_linearIndependent _ _ _).mpr hLI
  have hcne : c ≠ 0 := fun h0 => hcross_ne (by rw [← hc, h0, zero_smul])
  exact ⟨c, hcne, hc.symm⟩

/-! ## `cross₃` of standard basis vectors

Three distinct standard basis vectors of `K⁴` are independent
(`linearIndependent_pi_single_triple`), and their `cross₃` is a nonzero multiple of the fourth
(`exists_smul_cross₃_pi_single`), which is nonzero and orthogonal to the three. So a point of the
chart whose hub slots are three distinct standard basis vectors is a nonzero multiple of the fourth
(`exists_smul_pencilChartPoint_of_hubSlotNormal_eq_pi_single`). A nonzero scalar at each point does
not change the independence of points. -/

/-- **Three distinct standard basis vectors of `K⁴` are linearly independent** (a step of
`thm:pencil-nondegenerate-characterization`): they are the vectors of `Pi.basisFun K (Fin 4)` at the
injective `![a, b, c]`. -/
theorem linearIndependent_pi_single_triple {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    LinearIndependent K ![(Pi.single a (1 : K) : Fin 4 → K), Pi.single b 1, Pi.single c 1] := by
  have hinj : Function.Injective (![a, b, c] : Fin 3 → Fin 4) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := ((Pi.basisFun K (Fin 4)).linearIndependent).comp (![a, b, c] : Fin 3 → Fin 4) hinj
  have heq : (Pi.basisFun K (Fin 4)) ∘ (![a, b, c] : Fin 3 → Fin 4)
      = ![(Pi.single a (1 : K) : Fin 4 → K), Pi.single b 1, Pi.single c 1] := by
    funext j; fin_cases j <;> simp [Pi.basisFun_apply]
  rwa [heq] at h

/-- **`cross₃` of three distinct standard basis vectors is a nonzero multiple of the fourth** (a
step of `thm:pencil-nondegenerate-characterization`): for distinct `a, b, c, d : Fin 4`,
`cross₃ e_a e_b e_c` is a nonzero multiple of `e_d`, by `exists_smul_cross₃_eq_of_linearIndependent`
at `q := e_d`, which is nonzero and orthogonal to `e_a`, `e_b` and `e_c` (`dotProduct_single_one`).
-/
theorem exists_smul_cross₃_pi_single {a b c d : Fin 4} (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : K, e ≠ 0 ∧ cross₃ (Pi.single a (1 : K)) (Pi.single b 1) (Pi.single c 1)
      = e • Pi.single d (1 : K) := by
  have hLI := linearIndependent_pi_single_triple (K := K) hab hac hbc
  have hd_ne : (Pi.single d (1 : K) : Fin 4 → K) ≠ 0 := by
    intro h
    have := congrFun h d
    simp at this
  have hq1 : (Pi.single d (1 : K) : Fin 4 → K) ⬝ᵥ Pi.single a (1 : K) = 0 := by
    rw [dotProduct_single_one, Pi.single_apply, ite_eq_right had]
  have hq2 : (Pi.single d (1 : K) : Fin 4 → K) ⬝ᵥ Pi.single b (1 : K) = 0 := by
    rw [dotProduct_single_one, Pi.single_apply, ite_eq_right hbd]
  have hq3 : (Pi.single d (1 : K) : Fin 4 → K) ⬝ᵥ Pi.single c (1 : K) = 0 := by
    rw [dotProduct_single_one, Pi.single_apply, ite_eq_right hcd]
  exact exists_smul_cross₃_eq_of_linearIndependent hLI hd_ne hq1 hq2 hq3

/-- **A point of the chart whose hub slots are distinct standard basis vectors** (a step of
`thm:pencil-nondegenerate-characterization`): if slot `i` of `v`'s hub selector is `e_{σ i}`, for an
injective `σ : Fin 3 → Fin 4` that misses `d`, the point of `v` is a nonzero multiple of `e_d`
(`exists_smul_cross₃_pi_single`). -/
theorem exists_smul_pencilChartPoint_of_hubSlotNormal_eq_pi_single
    {seed : PencilSeed K α} {hubSel : α → Fin 3 → Option α} {v : α} {σ : Fin 3 → Fin 4} {d : Fin 4}
    (hσinj : Function.Injective σ) (hσd : ∀ i, σ i ≠ d)
    (hslot : ∀ i, hubSlotNormal seed hubSel v i = Pi.single (σ i) (1 : K)) :
    ∃ cc : K, cc ≠ 0 ∧ pencilChartPoint seed hubSel v = cc • (Pi.single d (1 : K) : Fin 4 → K) := by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (hσinj h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (hσinj h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (hσinj h) (by decide)
  obtain ⟨cc, hcc, hcross⟩ :=
    exists_smul_cross₃_pi_single (K := K) (hσd 0) (hσd 1) (hσd 2) h01 h02 h12
  exact ⟨cc, hcc, by rw [pencilChartPoint, hslot 0, hslot 1, hslot 2, hcross]⟩

end CombinatorialRigidity.Molecular
