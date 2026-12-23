/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.SpaceForms.Distance
public import CombinatorialRigidity.SpaceForms.RigidFields

/-!
# Joints and bars in every geometry (`sec:space-forms-frameworks`)

A framework has a joint for each `v : V` and a bar between `a` and `b` if `E a b`. A motion gives
each joint a velocity `u v`, such that no bar changes its length to first order:

* `jointMotions E x`, for joints `x v` in `K^d`: `(x a - x b) ⬝ᵥ (u a - u b) = 0` for each bar;
* `jointMotionsIn p E y`, for joints `y v` in the geometry of a symmetric matrix `p`
  (`Distance.lean`): `u v ⬝ᵥ p *ᵥ y v = 0`, and `u a ⬝ᵥ p *ᵥ y b + y a ⬝ᵥ p *ᵥ u b = 0` for each
  bar.

**The theorem** (`jointEquiv`, `thm:joints-transfer`; `jointRigidIn_homogenize_iff`,
`thm:joints-rigid-transfer`): `u v ↦ p⁻¹ *ᵥ (u v, -(u v ⬝ᵥ x v))` is an isomorphism from the motions
of the joints `x v` in `K^d` to those of the joints `(x v, 1)` in the geometry of any invertible
symmetric `p`, and one framework is rigid iff the other is. The proof goes through a space without a
metric, `projectiveMotions E y`: the families `w` with `w v ⬝ᵥ y v = 0`, and with
`w a ⬝ᵥ y b + w b ⬝ᵥ y a = 0` for each bar. In the geometry of `p` we have `w v = p *ᵥ u v`, and in
`K^d` we have `w v = (u v, -(u v ⬝ᵥ x v))`. Nothing is assumed of the characteristic, of `V`, which
may be infinite, or of the points.

Multiples of the vectors `y v` and linear maps do not change the projective motions, up to
isomorphism (`lem:projective-motions-invariance`). This gives the theorem for joints on the sphere
and on the hyperboloid (`thm:joints-transfer-multiples`), and projective invariance in `K^d`
(`thm:joints-projective`).

All of this is known. Projective invariance was stated by Rankine (1863) and proved by Liebmann
(1920) and Sauer (1935). The passage to the sphere and to hyperbolic space is due to Pogorelov
(1973, for smooth surfaces) and Volkov (1974). I. Izmestiev, *Projective background of the
infinitesimal rigidity of frameworks*, Geom. Dedicata **140** (2009), 183–203, Theorems 1 and 2,
proves both for frameworks, by statics, and sorts out the credit. The proof here is the dual one.
F. V. Saliola and W. Whiteley, arXiv:0709.3354 (2007), also map velocities to velocities.
-/

@[expose] public section

open Module Matrix

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {K : Type*} [Field K] {V : Type*} {n : Type*} [Fintype n] {d : ℕ} {E : V → V → Prop}

/-! ## The definitions -/

/-- **The motions in `K^d`** of the joints `x v` and the bars `E` (`def:joint-motions`). -/
def jointMotions (E : V → V → Prop) (x : V → Fin d → K) : Submodule K (V → Fin d → K) where
  carrier := {u | ∀ a b, E a b → (x a - x b) ⬝ᵥ (u a - u b) = 0}
  zero_mem' := by simp
  add_mem' := fun hu hw a b h => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, dotProduct_add, hu a b h, hw a b h, add_zero]
  smul_mem' := fun c u hu a b h => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, dotProduct_smul, hu a b h, smul_zero]

/-- **The motions in the geometry of `p`** of the joints `y v` and the bars `E`
(`def:joint-motions-form`). -/
def jointMotionsIn (p : Matrix n n K) (E : V → V → Prop) (y : V → n → K) :
    Submodule K (V → n → K) where
  carrier := {u | (∀ a, u a ⬝ᵥ p *ᵥ y a = 0) ∧
    ∀ a b, E a b → u a ⬝ᵥ p *ᵥ y b + y a ⬝ᵥ p *ᵥ u b = 0}
  zero_mem' := by simp
  add_mem' := fun hu hw => ⟨fun a => by rw [Pi.add_apply, add_dotProduct, hu.1, hw.1, add_zero],
    fun a b h => by
      simp only [Pi.add_apply, add_dotProduct, mulVec_add, dotProduct_add]
      linear_combination hu.2 a b h + hw.2 a b h⟩
  smul_mem' := fun c u hu => ⟨fun a => by rw [Pi.smul_apply, smul_dotProduct, hu.1, smul_zero],
    fun a b h => by
      simp only [Pi.smul_apply, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
      linear_combination c * hu.2 a b h⟩

/-- **The projective motions** of the joints `y v` and the bars `E` (`def:projective-motions`). No
metric occurs. -/
def projectiveMotions (E : V → V → Prop) (y : V → n → K) : Submodule K (V → n → K) where
  carrier := {w | (∀ a, w a ⬝ᵥ y a = 0) ∧ ∀ a b, E a b → w a ⬝ᵥ y b + w b ⬝ᵥ y a = 0}
  zero_mem' := by simp
  add_mem' := fun hu hw => ⟨fun a => by rw [Pi.add_apply, add_dotProduct, hu.1, hw.1, add_zero],
    fun a b h => by
      simp only [Pi.add_apply, add_dotProduct]
      linear_combination hu.2 a b h + hw.2 a b h⟩
  smul_mem' := fun c u hu => ⟨fun a => by rw [Pi.smul_apply, smul_dotProduct, hu.1, smul_zero],
    fun a b h => by
      simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]
      linear_combination c * hu.2 a b h⟩

theorem mem_jointMotions {x u : V → Fin d → K} :
    u ∈ jointMotions E x ↔ ∀ a b, E a b → (x a - x b) ⬝ᵥ (u a - u b) = 0 := Iff.rfl

theorem mem_jointMotionsIn {p : Matrix n n K} {y u : V → n → K} : u ∈ jointMotionsIn p E y ↔
    (∀ a, u a ⬝ᵥ p *ᵥ y a = 0) ∧ ∀ a b, E a b → u a ⬝ᵥ p *ᵥ y b + y a ⬝ᵥ p *ᵥ u b = 0 := Iff.rfl

theorem mem_projectiveMotions {y w : V → n → K} : w ∈ projectiveMotions E y ↔
    (∀ a, w a ⬝ᵥ y a = 0) ∧ ∀ a b, E a b → w a ⬝ᵥ y b + w b ⬝ᵥ y a = 0 := Iff.rfl

/-- **Rigid in `K^d`** (`def:joint-rigid`): every motion of the joints is that of a rigid field of
the whole space. (If the joints do not span, several rigid fields may give the same motion.) -/
def JointRigid (E : V → V → Prop) (x : V → Fin d → K) : Prop :=
  ∀ u ∈ jointMotions E x, ∃ f ∈ rigidFields K d, ∀ a, u a = f (x a)

/-- **Rigid in the geometry of `p`** (`def:joint-rigid`): every motion of the joints is
`u a = M *ᵥ y a` for a matrix `M` whose field is tangent to the quadrics `z ⬝ᵥ p *ᵥ z = c`. For an
invertible symmetric `p` these are the rigid motions of the whole space
(`existsUnique_of_mem_formFields`, `mul_mem_alternating_iff`). -/
def JointRigidIn (p : Matrix n n K) (E : V → V → Prop) (y : V → n → K) : Prop :=
  ∀ u ∈ jointMotionsIn p E y, ∃ M : Matrix n n K, (∀ z, M *ᵥ z ⬝ᵥ p *ᵥ z = 0) ∧
    ∀ a, u a = M *ᵥ y a

/-- **Projectively rigid** (`def:projective-rigid`): every projective motion is `w a = A *ᵥ y a` for
an alternating matrix `A`. -/
def ProjectivelyRigid (E : V → V → Prop) (y : V → n → K) : Prop :=
  ∀ w ∈ projectiveMotions E y, ∃ A ∈ alternating n K, ∀ a, w a = A *ᵥ y a

/-! ## The two isomorphisms with the projective motions -/

/-- Multiplication by a symmetric matrix `p` takes the motions in the geometry of `p`, and no other
families, to projective motions. -/
theorem mulVec_mem_projectiveMotions_iff {p : Matrix n n K} (hs : pᵀ = p) {y u : V → n → K} :
    (fun a => p *ᵥ u a) ∈ projectiveMotions E y ↔ u ∈ jointMotionsIn p E y := by
  have h : ∀ a b, p *ᵥ u a ⬝ᵥ y b = u a ⬝ᵥ p *ᵥ y b := fun a b => by
    rw [dotProduct_comm, dotProduct_mulVec_symm hs]
  simp only [mem_projectiveMotions, mem_jointMotionsIn, h]
  simp only [dotProduct_mulVec_symm hs (y _)]

/-- A linear equivalence restricts to subspaces that correspond to each other. -/
def equivOfMemIff {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] (e : M ≃ₗ[K] M') {S : Submodule K M} {S' : Submodule K M'}
    (h : ∀ x, e x ∈ S' ↔ x ∈ S) : S ≃ₗ[K] S' :=
  (LinearEquiv.ofEq _ _ (Submodule.ext fun x => (h x).symm)).trans (e.ofSubmodule' S')

section Form

variable [DecidableEq n] {p : Matrix n n K}

/-- Multiplication by an invertible matrix, as a linear equivalence. -/
noncomputable def mulVecEquiv {g : Matrix n n K} (hg : IsUnit g) :
    (n → K) ≃ₗ[K] n → K :=
  toLin'OfInv (nonsing_inv_mul g ((isUnit_iff_isUnit_det g).1 hg))
    (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg))

/-- **From the geometry of `p` to projective motions** (`lem:projective-motions-form`):
`w a = p *ᵥ u a`. -/
noncomputable def jointMotionsInEquiv (hs : pᵀ = p) (hp : IsUnit p) (y : V → n → K) :
    jointMotionsIn p E y ≃ₗ[K] projectiveMotions E y :=
  equivOfMemIff (LinearEquiv.piCongrRight fun _ => mulVecEquiv hp) fun _ =>
    mulVec_mem_projectiveMotions_iff hs

@[simp]
theorem jointMotionsInEquiv_apply (hs : pᵀ = p) (hp : IsUnit p) (y : V → n → K)
    (u : jointMotionsIn p E y) (a : V) :
    (jointMotionsInEquiv hs hp y u).1 a = p *ᵥ u.1 a := rfl

@[simp]
theorem jointMotionsInEquiv_symm_apply (hs : pᵀ = p) (hp : IsUnit p) (y : V → n → K)
    (w : projectiveMotions E y) (a : V) :
    ((jointMotionsInEquiv hs hp y).symm w).1 a = p⁻¹ *ᵥ w.1 a := rfl

end Form

theorem snoc_dotProduct_homogenize (u x : Fin d → K) (s : K) :
    (Fin.snoc u s : Fin (d + 1) → K) ⬝ᵥ homogenize x = u ⬝ᵥ x + s := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- The projective motion of velocities `u a` at points `x a` of `K^d`. -/
theorem snoc_mem_projectiveMotions_iff {x u : V → Fin d → K} :
    (fun a => Fin.snoc (u a) (-(u a ⬝ᵥ x a))) ∈ projectiveMotions E (fun a => homogenize (x a)) ↔
      u ∈ jointMotions E x := by
  simp only [mem_projectiveMotions, mem_jointMotions, snoc_dotProduct_homogenize, add_neg_cancel,
    implies_true, true_and]
  refine forall₃_congr fun a b _ => ?_
  rw [← neg_eq_zero]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (x _)]
  ring_nf

/-- A vector `w` with `w ⬝ᵥ (x, 1) = 0` is `(u, -(u ⬝ᵥ x))`, where `u` has its first `d`
coordinates. -/
theorem snoc_init_eq {w : Fin (d + 1) → K} {x : Fin d → K} (h : w ⬝ᵥ homogenize x = 0) :
    (Fin.snoc (Fin.init w) (-(Fin.init w ⬝ᵥ x)) : Fin (d + 1) → K) = w := by
  rw [← Fin.snoc_init_self w, snoc_dotProduct_homogenize] at h
  rw [neg_eq_of_add_eq_zero_right h, Fin.snoc_init_self]

/-- **From `K^d` to projective motions** (`lem:projective-motions-euclidean`):
`w a = (u a, -(u a ⬝ᵥ x a))`. -/
def jointMotionsEquiv (x : V → Fin d → K) :
    jointMotions E x ≃ₗ[K] projectiveMotions E fun a => homogenize (x a) where
  toFun u := ⟨fun a => Fin.snoc (u.1 a) (-(u.1 a ⬝ᵥ x a)), snoc_mem_projectiveMotions_iff.2 u.2⟩
  map_add' u w := by
    ext a i
    cases i using Fin.lastCases <;> simp [add_comm]
  map_smul' c u := by
    ext a i
    cases i using Fin.lastCases <;> simp
  invFun w := ⟨fun a => Fin.init (w.1 a), snoc_mem_projectiveMotions_iff.1 <| by
    simpa only [snoc_init_eq (w.2.1 _)] using w.2⟩
  left_inv u := by ext a i; simp
  right_inv w := Subtype.ext (funext fun a => snoc_init_eq (w.2.1 a))

@[simp]
theorem jointMotionsEquiv_apply (x : V → Fin d → K) (u : jointMotions E x) (a : V) :
    (jointMotionsEquiv x u).1 a = Fin.snoc (u.1 a) (-(u.1 a ⬝ᵥ x a)) := rfl

/-! ## Rigid and projectively rigid -/

/-- **Rigid in the geometry of `p` is projectively rigid** (`lem:projective-rigid-iff`). The
matrices correspond by `A = p * M`. -/
theorem projectivelyRigid_iff_jointRigidIn [DecidableEq n] {p : Matrix n n K} (hs : pᵀ = p)
    (hp : IsUnit p) (y : V → n → K) : ProjectivelyRigid E y ↔ JointRigidIn p E y := by
  have hp' := (isUnit_iff_isUnit_det p).1 hp
  constructor
  · intro h u hu
    obtain ⟨A, hA, hA'⟩ := h _ (jointMotionsInEquiv hs hp y ⟨u, hu⟩).2
    refine ⟨p⁻¹ * A, (mul_mem_alternating_iff hs).1 ?_, fun a => ?_⟩
    · rwa [mul_nonsing_inv_cancel_left _ _ hp']
    · rw [← mulVec_mulVec, ← hA', jointMotionsInEquiv_apply, mulVec_mulVec,
        nonsing_inv_mul _ hp', one_mulVec]
  · intro h w hw
    obtain ⟨M, hM, hM'⟩ := h _ ((jointMotionsInEquiv hs hp y).symm ⟨w, hw⟩).2
    refine ⟨p * M, (mul_mem_alternating_iff hs).2 hM, fun a => ?_⟩
    rw [← mulVec_mulVec, ← hM', jointMotionsInEquiv_symm_apply, mulVec_mulVec,
      mul_nonsing_inv _ hp', one_mulVec]

/-- The projective vector of the rigid field of `A` at `x` is `A *ᵥ (x, 1)`. -/
theorem snoc_rigidFieldEquiv (A : alternating (Fin (d + 1)) K) (x : Fin d → K) :
    (Fin.snoc ((rigidFieldEquiv K d A).1 x) (-((rigidFieldEquiv K d A).1 x ⬝ᵥ x)) :
      Fin (d + 1) → K) = A.1 *ᵥ homogenize x :=
  snoc_init_eq (w := A.1 *ᵥ homogenize x)
    (by rw [dotProduct_comm, dotProduct_mulVec_self_of_mem_alternating A.2])

/-- **Rigid in `K^d` is projectively rigid** (`lem:projective-rigid-iff`). -/
theorem projectivelyRigid_iff_jointRigid (x : V → Fin d → K) :
    ProjectivelyRigid E (fun a => homogenize (x a)) ↔ JointRigid E x := by
  constructor
  · intro h u hu
    obtain ⟨A, hA, hA'⟩ := h _ (jointMotionsEquiv x ⟨u, hu⟩).2
    refine ⟨_, (rigidFieldEquiv K d ⟨A, hA⟩).2, fun a => ?_⟩
    have := (hA' a).trans (snoc_rigidFieldEquiv ⟨A, hA⟩ (x a)).symm
    exact (Fin.snoc_injective2 (α := fun _ => K) this).1
  · intro h w hw
    obtain ⟨f, hf, hf'⟩ := h _ ((jointMotionsEquiv x).symm ⟨w, hw⟩).2
    obtain ⟨A, hA⟩ := (rigidFieldEquiv K d).surjective ⟨f, hf⟩
    refine ⟨A.1, A.2, fun a => ?_⟩
    have h1 : Fin.init (w a) = f (x a) := hf' a
    rw [← snoc_rigidFieldEquiv, hA]
    simp only [← h1, snoc_init_eq (hw.1 a)]

/-! ## The theorem -/

section Main

variable {p : Matrix (Fin (d + 1)) (Fin (d + 1)) K}

/-- **Joints and bars in every geometry** (`thm:joints-transfer`): the motions of the joints `x v`
in `K^d` are those of the joints `(x v, 1)` in the geometry of `p`, by
`u v ↦ p⁻¹ *ᵥ (u v, -(u v ⬝ᵥ x v))`. -/
noncomputable def jointEquiv (hs : pᵀ = p) (hp : IsUnit p) (x : V → Fin d → K) :
    jointMotions E x ≃ₗ[K] jointMotionsIn p E fun a => homogenize (x a) :=
  (jointMotionsEquiv x).trans (jointMotionsInEquiv hs hp _).symm

@[simp]
theorem jointEquiv_apply (hs : pᵀ = p) (hp : IsUnit p) (x : V → Fin d → K) (u : jointMotions E x)
    (a : V) : (jointEquiv hs hp x u).1 a = p⁻¹ *ᵥ Fin.snoc (u.1 a) (-(u.1 a ⬝ᵥ x a)) := rfl

/-- **A framework is rigid in one geometry iff it is in the other**
(`thm:joints-rigid-transfer`). -/
theorem jointRigidIn_homogenize_iff (hs : pᵀ = p) (hp : IsUnit p) (x : V → Fin d → K) :
    JointRigidIn p E (fun a => homogenize (x a)) ↔ JointRigid E x := by
  rw [← projectivelyRigid_iff_jointRigidIn hs hp, projectivelyRigid_iff_jointRigid]

end Main

/-! ## Multiples of the vectors, and linear maps -/

/-- The projective motions of the joints `c a • y a` are `c a • w a`
(`lem:projective-motions-invariance`). -/
noncomputable def projectiveMotionsSMulEquiv {c : V → K} (hc : ∀ a, c a ≠ 0) (y : V → n → K) :
    projectiveMotions E y ≃ₗ[K] projectiveMotions E fun a => c a • y a :=
  equivOfMemIff (LinearEquiv.piCongrRight fun a => LinearEquiv.smulOfNeZero K _ (c a) (hc a))
    fun w => by
      have h : ∀ a b, c a • w a ⬝ᵥ c b • y b = c a * c b * (w a ⬝ᵥ y b) := fun a b => by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      refine and_congr (forall_congr' fun a => ?_) (forall₃_congr fun a b _ => ?_)
      · change c a • w a ⬝ᵥ c a • y a = 0 ↔ _
        rw [h, mul_eq_zero, or_iff_right (mul_ne_zero (hc a) (hc a))]
      · change c a • w a ⬝ᵥ c b • y b + c b • w b ⬝ᵥ c a • y a = 0 ↔ _
        rw [h, h, mul_comm (c b), ← mul_add, mul_eq_zero,
          or_iff_right (mul_ne_zero (hc a) (hc b))]

@[simp]
theorem projectiveMotionsSMulEquiv_apply {c : V → K} (hc : ∀ a, c a ≠ 0) (y : V → n → K)
    (w : projectiveMotions E y) (a : V) :
    (projectiveMotionsSMulEquiv hc y w).1 a = c a • w.1 a := rfl

/-- Multiples of the vectors do not change projective rigidity
(`lem:projective-motions-invariance`). -/
theorem ProjectivelyRigid.smul {c : V → K} (hc : ∀ a, c a ≠ 0) {y : V → n → K}
    (h : ProjectivelyRigid E y) : ProjectivelyRigid E fun a => c a • y a := fun w hw => by
  obtain ⟨w, rfl⟩ : ∃ w', (projectiveMotionsSMulEquiv hc y w').1 = w :=
    ⟨_, congrArg Subtype.val ((projectiveMotionsSMulEquiv hc y).apply_symm_apply ⟨w, hw⟩)⟩
  obtain ⟨A, hA, hA'⟩ := h _ w.2
  exact ⟨A, hA, fun a => by rw [projectiveMotionsSMulEquiv_apply, hA', mulVec_smul]⟩

theorem projectivelyRigid_smul_iff {c : V → K} (hc : ∀ a, c a ≠ 0) {y : V → n → K} :
    ProjectivelyRigid E (fun a => c a • y a) ↔ ProjectivelyRigid E y :=
  ⟨fun h => by simpa only [inv_smul_smul₀ (hc _)] using h.smul fun a => inv_ne_zero (hc a),
    fun h => h.smul hc⟩

section Linear

variable [DecidableEq n] {g : Matrix n n K}

theorem isUnit_transpose_inv (hg : IsUnit g) : IsUnit (g⁻¹)ᵀ :=
  (isUnit_transpose _).2 ((isUnit_nonsing_inv_iff).2 hg)

theorem transpose_inv_mulVec_dotProduct (hg : IsUnit g) (w y : n → K) :
    (g⁻¹)ᵀ *ᵥ w ⬝ᵥ g *ᵥ y = w ⬝ᵥ y := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det g).1 hg), one_mulVec]

/-- The projective motions of the joints `g *ᵥ y a`, for an invertible matrix `g`, are
`(g⁻¹)ᵀ *ᵥ w a` (`lem:projective-motions-invariance`). -/
noncomputable def projectiveMotionsMulVecEquiv (hg : IsUnit g) (y : V → n → K) :
    projectiveMotions E y ≃ₗ[K] projectiveMotions E fun a => g *ᵥ y a :=
  equivOfMemIff (LinearEquiv.piCongrRight fun _ => mulVecEquiv (isUnit_transpose_inv hg)) fun w =>
    and_congr
      (forall_congr' fun a => by rw [← transpose_inv_mulVec_dotProduct hg (w a)]; rfl)
      (forall₃_congr fun a b _ => by
        rw [← transpose_inv_mulVec_dotProduct hg (w a),
          ← transpose_inv_mulVec_dotProduct hg (w b)]; rfl)

@[simp]
theorem projectiveMotionsMulVecEquiv_apply (hg : IsUnit g) (y : V → n → K)
    (w : projectiveMotions E y) (a : V) :
    (projectiveMotionsMulVecEquiv hg y w).1 a = (g⁻¹)ᵀ *ᵥ w.1 a := rfl

/-- Invertible linear maps do not change projective rigidity
(`lem:projective-motions-invariance`). -/
theorem ProjectivelyRigid.mulVec (hg : IsUnit g) {y : V → n → K} (h : ProjectivelyRigid E y) :
    ProjectivelyRigid E fun a => g *ᵥ y a := fun w hw => by
  obtain ⟨w, rfl⟩ : ∃ w', (projectiveMotionsMulVecEquiv hg y w').1 = w :=
    ⟨_, congrArg Subtype.val ((projectiveMotionsMulVecEquiv hg y).apply_symm_apply ⟨w, hw⟩)⟩
  obtain ⟨A, hA, hA'⟩ := h _ w.2
  refine ⟨(g⁻¹)ᵀ * A * g⁻¹, mem_alternating_iff_forall_dotProduct.2 fun z => ?_, fun a => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
      dotProduct_comm, dotProduct_mulVec_self_of_mem_alternating hA]
  · rw [projectiveMotionsMulVecEquiv_apply, hA', ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ g⁻¹, nonsing_inv_mul _ ((isUnit_iff_isUnit_det g).1 hg), one_mulVec]

end Linear

/-- The projective motions of any multiples of the vectors `(x a, 1)`. -/
theorem finrank_projectiveMotions_smul_homogenize {c : V → K} (hc : ∀ a, c a ≠ 0)
    (x : V → Fin d → K) : finrank K (projectiveMotions E fun a => c a • homogenize (x a))
      = finrank K (jointMotions E x) := by
  rw [← (projectiveMotionsSMulEquiv hc _).finrank_eq, (jointMotionsEquiv x).finrank_eq]

section Multiples

variable {p : Matrix (Fin (d + 1)) (Fin (d + 1)) K}

/-- **Any multiples of the vectors `(x a, 1)`** (`thm:joints-transfer-multiples`), for instance
those on the sphere or on the hyperboloid, have as many motions as the joints `x a` in `K^d`. -/
theorem finrank_jointMotionsIn_smul_homogenize (hs : pᵀ = p) (hp : IsUnit p) {c : V → K}
    (hc : ∀ a, c a ≠ 0) (x : V → Fin d → K) :
    finrank K (jointMotionsIn p E fun a => c a • homogenize (x a))
      = finrank K (jointMotions E x) := by
  rw [(jointMotionsInEquiv hs hp _).finrank_eq, finrank_projectiveMotions_smul_homogenize hc]

/-- **Any multiples of the vectors `(x a, 1)`** (`thm:joints-transfer-multiples`) are rigid in the
geometry of `p` iff the joints `x a` are in `K^d`. -/
theorem jointRigidIn_smul_homogenize_iff (hs : pᵀ = p) (hp : IsUnit p) {c : V → K}
    (hc : ∀ a, c a ≠ 0) (x : V → Fin d → K) :
    JointRigidIn p E (fun a => c a • homogenize (x a)) ↔ JointRigid E x := by
  rw [← projectivelyRigid_iff_jointRigidIn hs hp, projectivelyRigid_smul_iff hc,
    projectivelyRigid_iff_jointRigid]

end Multiples

section Projective

variable {g : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {x x' : V → Fin d → K} {c : V → K}

/-- **Projective invariance in `K^d`** (`thm:joints-projective`; Rankine, Liebmann, Sauer). If the
projective map of the matrix `g` takes each point `x a` to the point `x' a`, not at infinity, both
frameworks have as many motions. -/
theorem finrank_jointMotions_eq_of_projective (hg : IsUnit g) (hc : ∀ a, c a ≠ 0)
    (h : ∀ a, g *ᵥ homogenize (x a) = c a • homogenize (x' a)) :
    finrank K (jointMotions E x) = finrank K (jointMotions E x') := by
  rw [(jointMotionsEquiv x).finrank_eq, (projectiveMotionsMulVecEquiv hg _).finrank_eq, funext h,
    finrank_projectiveMotions_smul_homogenize hc]

/-- **Projective invariance in `K^d`** (`thm:joints-projective`; Rankine, Liebmann, Sauer), for
rigidity. -/
theorem JointRigid.of_projective (hg : IsUnit g) (hc : ∀ a, c a ≠ 0)
    (h : ∀ a, g *ᵥ homogenize (x a) = c a • homogenize (x' a)) (hx : JointRigid E x) :
    JointRigid E x' := by
  have h1 := ((projectivelyRigid_iff_jointRigid x).2 hx).mulVec hg
  rw [funext h, projectivelyRigid_smul_iff hc] at h1
  exact (projectivelyRigid_iff_jointRigid x').1 h1

end Projective

end CombinatorialRigidity.SpaceForms
