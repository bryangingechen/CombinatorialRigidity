/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Framework
public import CombinatorialRigidity.SpaceForms.Joints
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Generic rigidity on the sphere and in hyperbolic space

**Two meanings of "rigid"** (`sec:space-forms-two-meanings`). In `JointRigid` every motion of the
joints is one of the whole space. The library's `SimpleGraph.IsInfinitesimallyRigid` bounds the
dimension of the space of motions by `d (d + 1) / 2`. The first implies the second. They agree if
the vectors `(x v, 1)` span at least a hyperplane (`jointRigid_iff_finrank_le`), and in the plane if
there are at least two joints (`jointRigid_iff_finrank_le_three`; `thm:joint-rigid-finrank`).

**The three geometries** (`sec:space-forms-generic`). The kernel of the library's rigidity map is
`jointMotions G.Adj x` (`finrank_ker_rigidityMap`, `lem:rigidityMap-ker-joint-motions`). Every
framework on the sphere `S^d` has a partner in `ℝ^d` with as many motions for each set of bars, and
conversely, and the same holds for hyperbolic space `H^d` (`HasEuclideanPartners`,
`thm:space-forms-partners`).
So a graph is generically rigid in dimension `d` iff some framework on `S^d` has at most
`(d + 1).choose 2` motions, and iff some framework in `H^d` has
(`thm:space-forms-generically-rigid`).
-/

@[expose] public section

open Module Matrix

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {V : Type*} {E : V → V → Prop} {d m : ℕ}

/-! ## Two meanings of "rigid" -/

/-- The projective motion `a ↦ A *ᵥ y a` of an alternating matrix `A`. -/
def alternatingMotion {n : Type*} [Fintype n] (E : V → V → Prop) (y : V → n → K) :
    alternating n K →ₗ[K] projectiveMotions E y where
  toFun A := ⟨fun a => A.1 *ᵥ y a,
    fun a => by rw [dotProduct_comm, dotProduct_mulVec_self_of_mem_alternating A.2],
    fun a b _ => by
      rw [dotProduct_comm, dotProduct_mulVec_comm_of_mem_alternating A.2, dotProduct_comm (_ *ᵥ _),
        neg_add_cancel]⟩
  map_add' A B := by ext a i; simp [add_mulVec]
  map_smul' c A := by ext a i; simp [smul_mulVec]

theorem projectivelyRigid_iff_surjective {n : Type*} [Fintype n] {y : V → n → K} :
    ProjectivelyRigid E y ↔ Function.Surjective (alternatingMotion E y) := by
  constructor
  · rintro h ⟨w, hw⟩
    obtain ⟨A, hA, hA'⟩ := h w hw
    exact ⟨⟨A, hA⟩, Subtype.ext (funext fun a => (hA' a).symm)⟩
  · intro h w hw
    obtain ⟨A, hA⟩ := h ⟨w, hw⟩
    exact ⟨A.1, A.2, fun a => (congrFun (congrArg Subtype.val hA) a).symm⟩

/-- A projectively rigid framework has at most `m.choose 2` projective motions
(`lem:projective-rigid-finrank`). -/
theorem ProjectivelyRigid.finrank_le {y : V → Fin m → K} (h : ProjectivelyRigid E y) :
    finrank K (projectiveMotions E y) ≤ m.choose 2 := by
  rw [← finrank_alternating_fin (K := K) m]
  exact LinearMap.finrank_le_finrank_of_surjective (projectivelyRigid_iff_surjective.1 h)

/-- **Rigid, by the dimension** (`lem:projective-rigid-finrank`): the converse holds if the vectors
`y a` span at least a hyperplane, as an alternating matrix that is zero on a hyperplane is zero. -/
theorem projectivelyRigid_of_finrank_le [Finite V] {y : V → Fin m → K}
    (hy : m ≤ finrank K (Submodule.span K (Set.range y)) + 1)
    (h : finrank K (projectiveMotions E y) ≤ m.choose 2) : ProjectivelyRigid E y := by
  have hinj : Function.Injective (alternatingMotion E y) :=
    (injective_iff_map_eq_zero _).2 fun A hA => by
      have h1 : Submodule.span K (Set.range y) ≤ LinearMap.ker A.1.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact congrFun (congrArg Subtype.val hA) a
      exact Subtype.ext (eq_zero_of_mem_alternating A.2 (by rwa [Fintype.card_fin]) fun x hx =>
        h1 hx)
  rw [projectivelyRigid_iff_surjective]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
    (by rwa [finrank_alternating_fin])

/-- **Rigid implies the bound on the dimension** (`thm:joint-rigid-finrank`). -/
theorem JointRigid.finrank_le {x : V → Fin d → K} (h : JointRigid E x) :
    finrank K (jointMotions E x) ≤ (d + 1).choose 2 := by
  rw [(jointMotionsEquiv x).finrank_eq]
  exact ((projectivelyRigid_iff_jointRigid x).2 h).finrank_le

/-- A framework that is rigid in the geometry of an invertible symmetric matrix of order `m` has at
most `m.choose 2` motions. -/
theorem JointRigidIn.finrank_le {p : Matrix (Fin m) (Fin m) K} (hs : pᵀ = p) (hp : IsUnit p)
    {y : V → Fin m → K} (h : JointRigidIn p E y) :
    finrank K (jointMotionsIn p E y) ≤ m.choose 2 := by
  rw [(jointMotionsInEquiv hs hp y).finrank_eq]
  exact ((projectivelyRigid_iff_jointRigidIn hs hp y).2 h).finrank_le

/-- **The two meanings of "rigid" agree if the vectors `(x a, 1)` span at least a hyperplane**
(`thm:joint-rigid-finrank`). -/
theorem jointRigid_iff_finrank_le [Finite V] {x : V → Fin d → K}
    (hx : d ≤ finrank K (Submodule.span K (Set.range fun a => homogenize (x a)))) :
    JointRigid E x ↔ finrank K (jointMotions E x) ≤ (d + 1).choose 2 := by
  refine ⟨JointRigid.finrank_le, fun h => (projectivelyRigid_iff_jointRigid x).1 ?_⟩
  exact projectivelyRigid_of_finrank_le (Nat.succ_le_succ hx)
    (by rwa [← (jointMotionsEquiv x).finrank_eq])

/-- **In the plane the two meanings of "rigid" agree if there are at least two joints**
(`thm:joint-rigid-finrank`). If all joints were equal, every family of velocities would be a motion,
and there would be at least four dimensions of them. -/
theorem jointRigid_iff_finrank_le_three [Finite V] [Nontrivial V] {x : V → Fin 2 → K} :
    JointRigid E x ↔ finrank K (jointMotions E x) ≤ 3 := by
  refine ⟨JointRigid.finrank_le, fun h => ?_⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, x a ≠ x b := by
    by_contra! h0
    have := Fintype.ofFinite V
    have h1 : jointMotions E x = ⊤ := eq_top_iff.2 fun u _ a b _ => by
      rw [h0 a b, sub_self, zero_dotProduct]
    rw [h1, finrank_top, Module.finrank_pi_fintype] at h
    have := Fintype.one_lt_card (α := V)
    simp only [finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    lia
  refine (jointRigid_iff_finrank_le ?_).2 h
  have h2 : LinearIndependent K ![homogenize (x a), homogenize (x b)] := by
    refine (LinearIndependent.pair_iff' fun h0 => ?_).2 fun c hc => hab (funext fun i => ?_)
    · exact one_ne_zero ((homogenize_last (x a)).symm.trans (congrFun h0 (Fin.last 2)))
    · have h3 := congrFun hc (Fin.last 2)
      rw [Pi.smul_apply, homogenize_last, homogenize_last, smul_eq_mul, mul_one] at h3
      simpa only [h3, one_smul, homogenize_castSucc] using congrFun hc i.castSucc
  calc 2 = finrank K (Submodule.span K (Set.range ![homogenize (x a), homogenize (x b)])) := by
        rw [finrank_span_eq_card h2, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exacts [⟨a, rfl⟩, ⟨b, rfl⟩]))

/-! ## The library's frameworks -/

section Library

open SimpleGraph

variable (G : SimpleGraph V)

/-- **The kernel of the rigidity map is the space of motions**
(`lem:rigidityMap-ker-joint-motions`). -/
noncomputable def kerRigidityMapEquiv (p : Framework V d) :
    LinearMap.ker (G.RigidityMap p) ≃ₗ[ℝ] jointMotions G.Adj fun a => (p a).ofLp :=
  (LinearEquiv.piCongrRight fun _ => WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).ofMemIff fun u => by
    have h : ∀ a b, inner ℝ (p a - p b) (u a - u b)
        = ((p a).ofLp - (p b).ofLp) ⬝ᵥ ((u a).ofLp - (u b).ofLp) := fun a b => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [LinearMap.mem_ker]
    constructor
    · intro hu
      ext ⟨e, he⟩
      induction e with
      | h a b => exact (rigidityMap_apply G _ u a b he).trans ((h a b).trans (hu a b he))
    · intro hu a b hab
      exact (h a b).symm.trans ((rigidityMap_apply G _ u a b hab).symm.trans
        (congrFun hu ⟨s(a, b), hab⟩))

/-- The library's infinitesimal rigidity, by motions (`lem:rigidityMap-ker-joint-motions`). -/
theorem isInfinitesimallyRigid_iff_finrank_jointMotions [Finite V] (p : Framework V d) :
    G.IsInfinitesimallyRigid p ↔
      finrank ℝ (jointMotions G.Adj fun a => (p a).ofLp) ≤ (d + 1).choose 2 := by
  rw [IsInfinitesimallyRigid, (kerRigidityMapEquiv G p).finrank_eq, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

/-- The library's generic rigidity, by motions. -/
theorem isGenericallyRigid_iff_finrank_jointMotions [Finite V] : G.IsGenericallyRigid d ↔
    ∃ x : V → Fin d → ℝ, finrank ℝ (jointMotions G.Adj x) ≤ (d + 1).choose 2 :=
  ⟨fun ⟨p, hp⟩ => ⟨_, (isInfinitesimallyRigid_iff_finrank_jointMotions G p).1 hp⟩, fun ⟨x, hx⟩ =>
    ⟨fun a => WithLp.toLp 2 (x a), (isInfinitesimallyRigid_iff_finrank_jointMotions G _).2 hx⟩⟩

end Library

/-! ## Frameworks in `ℝ^d`, on `S^d` and in `H^d` -/

/-- **The frameworks on `V` in the set `X`, in the geometry of `p`, have partners in `ℝ^d`**, and
conversely (`thm:space-forms-partners`). A framework and its partner have spaces of motions of the
same dimension, for every set `E` of bars at once. -/
def HasEuclideanPartners (V : Type*) (p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (X : Set (Fin (d + 1) → ℝ)) : Prop :=
  (∀ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ X) → ∃ x : V → Fin d → ℝ, ∀ E : V → V → Prop,
      finrank ℝ (jointMotionsIn p E y) = finrank ℝ (jointMotions E x)) ∧
    ∀ x : V → Fin d → ℝ, ∃ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ X) ∧ ∀ E : V → V → Prop,
      finrank ℝ (jointMotionsIn p E y) = finrank ℝ (jointMotions E x)

/-- A vector whose last coordinate is not zero is a multiple of some `(x, 1)`. -/
theorem exists_eq_smul_homogenize {z : Fin (d + 1) → K} (hz : z (Fin.last d) ≠ 0) :
    ∃ x : Fin d → K, z = z (Fin.last d) • homogenize x := by
  refine ⟨fun i => (z (Fin.last d))⁻¹ * z i.castSucc, funext fun i => ?_⟩
  cases i using Fin.lastCases <;> simp [mul_inv_cancel_left₀ hz]

/-- Over an infinite field, finitely many nonzero vectors can be moved off the hyperplane at
infinity by a linear map. -/
theorem exists_isUnit_mulVec_last_ne_zero [Infinite K] [Finite V] {y : V → Fin (d + 1) → K}
    (hy : ∀ a, y a ≠ 0) : ∃ g : Matrix (Fin (d + 1)) (Fin (d + 1)) K, IsUnit g ∧
      ∀ a, (g *ᵥ y a) (Fin.last d) ≠ 0 := by
  -- a functional `f` that is zero at no `y a` and not at `e_{d+1}`
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
    (fun o : Option V => o.elim (Pi.single (Fin.last d) 1) y) (by rintro (_ | a) <;> simp [hy])
  let φ : (Fin (d + 1) → K) →ₗ[K] Fin (d + 1) → K :=
    LinearMap.pi (Fin.snoc (fun i => LinearMap.proj i.castSucc) f)
  have h1 : ∀ z (i : Fin d), φ z i.castSucc = z i.castSucc := fun z i => by simp [φ]
  have h2 : ∀ z, φ z (Fin.last d) = f z := fun z => by simp [φ]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h3 : z = z (Fin.last d) • Pi.single (Fin.last d) 1 := by
      ext i
      cases i using Fin.lastCases with
      | last => simp
      | cast i => rw [← h1 z i, hz]; simp [Fin.castSucc_ne_last]
    have h4 := h2 z
    rw [hz, h3, map_smul, smul_eq_mul, Pi.zero_apply] at h4
    rw [h3, (mul_eq_zero.1 h4.symm).resolve_right (hf none), zero_smul]
  refine ⟨LinearMap.toMatrix' φ, ?_, fun a => ?_⟩
  · rw [← mulVec_injective_iff_isUnit]
    simpa [LinearMap.toMatrix'_mulVec, Function.Injective] using hinj
  · rw [LinearMap.toMatrix'_mulVec, h2]
    exact hf (some a)

/-- The point of the sphere on the line of `(x, 1)`. -/
theorem exists_smul_homogenize_mem_unitSphere (x : Fin d → ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ c • homogenize x ∈ unitSphere d := by
  have h : homogenize x ⬝ᵥ homogenize x = x ⬝ᵥ x + 1 := by
    simp [dotProduct, Fin.sum_univ_castSucc]
  have h0 : 0 < x ⬝ᵥ x + 1 := by
    have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  refine ⟨(√(x ⬝ᵥ x + 1))⁻¹, inv_ne_zero (Real.sqrt_pos.2 h0).ne', ?_⟩
  change _ ⬝ᵥ _ = _
  rw [smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- The point of the hyperboloid on the line of `(x, 1)`, for `x` in the open unit ball. -/
theorem exists_smul_homogenize_mem_hyperboloid {x : Fin d → ℝ} (hx : x ⬝ᵥ x < 1) :
    ∃ c : ℝ, c ≠ 0 ∧ c • homogenize x ∈ hyperboloid d := by
  have h : homogenize x ⬝ᵥ lorentz d *ᵥ homogenize x = -(1 - x ⬝ᵥ x) := by
    rw [dotProduct_lorentz]
    simp [dotProduct]
  have h0 : 0 < 1 - x ⬝ᵥ x := by linarith
  have h1 := Real.sqrt_pos.2 h0
  refine ⟨(√(1 - x ⬝ᵥ x))⁻¹, inv_ne_zero h1.ne', ?_, by simpa using h1⟩
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt h0.le, mul_neg, inv_mul_cancel₀ h0.ne']

/-- Multiplication of all joints by one number does not change the motions in `K^d`. -/
theorem jointMotions_smul {c : K} (hc : c ≠ 0) (x : V → Fin d → K) :
    jointMotions E (c • x) = jointMotions E x := by
  ext u
  refine forall₃_congr fun a b _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_dotProduct, smul_eq_mul, mul_eq_zero,
    or_iff_right hc]

/-- Finitely many points can be moved into the open unit ball by multiplication with one number. -/
theorem exists_smul_dotProduct_lt_one [Finite V] (x : V → Fin d → ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ a, (c • x) a ⬝ᵥ (c • x) a < 1 := by
  have := Fintype.ofFinite V
  have h0 : ∀ a, 0 ≤ x a ⬝ᵥ x a := fun a => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set S : ℝ := ∑ a, x a ⬝ᵥ x a
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => h0 a
  refine ⟨(S + 1)⁻¹, by positivity, fun a => ?_⟩
  have h1 : x a ⬝ᵥ x a ≤ S := Finset.single_le_sum (fun a _ => h0 a) (Finset.mem_univ a)
  rw [Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, inv_mul_lt_one₀ (by positivity)]
  nlinarith

/-- **Frameworks in `ℝ^d` and on `S^d`** (`thm:space-forms-partners`). -/
theorem hasEuclideanPartners_unitSphere [Finite V] : HasEuclideanPartners V 1 (unitSphere d) := by
  constructor
  · intro y hy
    obtain ⟨g, hg, h1⟩ := exists_isUnit_mulVec_last_ne_zero (y := y) fun a h => by
      simpa [unitSphere, h] using hy a
    choose x hx using fun a => exists_eq_smul_homogenize (h1 a)
    refine ⟨x, fun E => ?_⟩
    rw [(jointMotionsInEquiv transpose_one isUnit_one y).finrank_eq,
      (projectiveMotionsMulVecEquiv hg y).finrank_eq, funext hx,
      finrank_projectiveMotions_smul_homogenize h1]
  · intro x
    choose c hc h1 using fun a => exists_smul_homogenize_mem_unitSphere (x a)
    exact ⟨_, h1, fun E => finrank_jointMotionsIn_smul_homogenize transpose_one isUnit_one hc x⟩

/-- **Frameworks in `ℝ^d` and in `H^d`** (`thm:space-forms-partners`). -/
theorem hasEuclideanPartners_hyperboloid [Finite V] :
    HasEuclideanPartners V (lorentz d) (hyperboloid d) := by
  constructor
  · intro y hy
    choose x hx using fun a => exists_eq_smul_homogenize (hy a).2.ne'
    refine ⟨x, fun E => ?_⟩
    rw [funext hx]
    exact finrank_jointMotionsIn_smul_homogenize (transpose_lorentz d) (isUnit_lorentz d)
      (fun a => (hy a).2.ne') x
  · intro x
    obtain ⟨t, ht, h0⟩ := exists_smul_dotProduct_lt_one x
    choose c hc h1 using fun a => exists_smul_homogenize_mem_hyperboloid (h0 a)
    exact ⟨_, h1, fun E => by
      rw [finrank_jointMotionsIn_smul_homogenize (transpose_lorentz d) (isUnit_lorentz d) hc,
        jointMotions_smul ht]⟩

/-- Generic rigidity by the frameworks in `X`. -/
theorem HasEuclideanPartners.isGenericallyRigid_iff [Finite V]
    {p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {X : Set (Fin (d + 1) → ℝ)}
    (h : HasEuclideanPartners V p X) (G : SimpleGraph V) :
    G.IsGenericallyRigid d ↔ ∃ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ X) ∧
      finrank ℝ (jointMotionsIn p G.Adj y) ≤ (d + 1).choose 2 := by
  rw [isGenericallyRigid_iff_finrank_jointMotions]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, h1, h2⟩ := h.2 x
    exact ⟨y, h1, by rwa [h2]⟩
  · rintro ⟨y, h1, hy⟩
    obtain ⟨x, h2⟩ := h.1 y h1
    exact ⟨x, by rwa [← h2]⟩

/-- **Generic rigidity on the sphere** `S^d` is that in `ℝ^d`
(`thm:space-forms-generically-rigid`). -/
theorem isGenericallyRigid_iff_unitSphere [Finite V] (G : SimpleGraph V) :
    G.IsGenericallyRigid d ↔ ∃ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ unitSphere d) ∧
      finrank ℝ (jointMotionsIn 1 G.Adj y) ≤ (d + 1).choose 2 :=
  hasEuclideanPartners_unitSphere.isGenericallyRigid_iff G

/-- **Generic rigidity in hyperbolic space** `H^d` is that in `ℝ^d`
(`thm:space-forms-generically-rigid`). -/
theorem isGenericallyRigid_iff_hyperboloid [Finite V] (G : SimpleGraph V) :
    G.IsGenericallyRigid d ↔ ∃ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ hyperboloid d) ∧
      finrank ℝ (jointMotionsIn (lorentz d) G.Adj y) ≤ (d + 1).choose 2 :=
  hasEuclideanPartners_hyperboloid.isGenericallyRigid_iff G

end CombinatorialRigidity.SpaceForms
