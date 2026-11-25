/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Bridge

/-!
# The pencil realizations lie in the zero set of a nonzero polynomial

In a pencil realization the points of four members of a closed neighbourhood have determinant zero
(`det_point_eq_zero_of_mem_closedNbhd`), so where a closed neighbourhood has at least four members
the point families of pencil realizations lie in the zero set of one nonzero polynomial
(`Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization`).
-/

@[expose] public section

open scoped Matrix Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-- **Four members of a closed neighbourhood have dependent points** (a body and three of its
neighbours, when it has three): in a pencil realization the `4 × 4` determinant of their points is
zero, as `normal v ≠ 0` is orthogonal to all of them. -/
theorem det_point_eq_zero_of_mem_closedNbhd
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point) {v : α} (hv : v ∈ V(G))
    {t : Fin 4 → α} (ht : ∀ i, t i ∈ G.closedNbhd v) :
    (Matrix.of fun i => point (t i)).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨normal v, h.1.2.1 v hv, ?_⟩
  funext i
  exact dotProduct_normal_eq_zero_of_mem_closedNbhd h hv (ht i)

/-- **The point families of pencil realizations lie in the zero set of one nonzero polynomial**
where a closed neighbourhood has at least four members: `P` is the determinant of the matrix of
variables of four of them. -/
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

end CombinatorialRigidity.Molecular
