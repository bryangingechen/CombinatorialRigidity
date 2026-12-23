/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.LamanTheorem
public import CombinatorialRigidity.SpaceForms.Framework

/-!
# Laman's theorem on the sphere and in the hyperbolic plane (`sec:space-forms-laman`)

A graph on at least two vertices has a rigid framework on `S²` iff it contains a Laman graph on all
its vertices, and the same holds in the hyperbolic plane `H²` (`laman_unitSphere`,
`laman_hyperboloid`, `thm:space-forms-laman`). "Rigid" has the strong meaning: every motion of the
joints is one of the whole space (`JointRigidIn`).

In the plane this is Laman's theorem (Pollaczek-Geiringer 1927, Laman 1970),
`SimpleGraph.isGenericallyRigid_two_iff_exists_isLaman_le`. That it holds on `S²` and in `H²`
follows from the transfer of frameworks (`Joints.lean`, with the credit), and is known.
-/

@[expose] public section

open Module Matrix SimpleGraph

namespace CombinatorialRigidity.SpaceForms

open Molecular

variable {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V)

/-- A graph on at least two vertices is generically rigid in the plane iff it has a framework in
which every motion of the joints is one of the whole plane. -/
theorem isGenericallyRigid_two_iff_exists_jointRigid :
    G.IsGenericallyRigid 2 ↔ ∃ x : V → Fin 2 → ℝ, JointRigid G.Adj x := by
  simp only [isGenericallyRigid_iff_finrank_jointMotions, jointRigid_iff_finrank_le_three]
  rfl

/-- A graph has a rigid framework on `S²` iff it is generically rigid in the plane. -/
theorem exists_jointRigidIn_unitSphere_iff :
    (∃ y : V → Fin 3 → ℝ, (∀ a, y a ∈ unitSphere 2) ∧ JointRigidIn 1 G.Adj y) ↔
      G.IsGenericallyRigid 2 := by
  constructor
  · rintro ⟨y, h1, hy⟩
    exact (isGenericallyRigid_iff_unitSphere G).2 ⟨y, h1, hy.finrank_le transpose_one isUnit_one⟩
  · rw [isGenericallyRigid_two_iff_exists_jointRigid]
    rintro ⟨x, hx⟩
    choose c hc h1 using fun a => exists_smul_homogenize_mem_unitSphere (x a)
    exact ⟨_, h1, (jointRigidIn_smul_homogenize_iff transpose_one isUnit_one hc x).2 hx⟩

/-- A graph has a rigid framework in `H²` iff it is generically rigid in the plane. -/
theorem exists_jointRigidIn_hyperboloid_iff :
    (∃ y : V → Fin 3 → ℝ, (∀ a, y a ∈ hyperboloid 2) ∧ JointRigidIn (lorentz 2) G.Adj y) ↔
      G.IsGenericallyRigid 2 := by
  have hs := transpose_lorentz 2
  have hp := isUnit_lorentz 2
  constructor
  · rintro ⟨y, h1, hy⟩
    exact (isGenericallyRigid_iff_hyperboloid G).2 ⟨y, h1, hy.finrank_le hs hp⟩
  · rw [isGenericallyRigid_two_iff_exists_jointRigid]
    rintro ⟨x, hx⟩
    obtain ⟨t, ht, h0⟩ := exists_smul_dotProduct_lt_one x
    choose c hc h1 using fun a => exists_smul_homogenize_mem_hyperboloid (h0 a)
    refine ⟨_, h1, (jointRigidIn_smul_homogenize_iff hs hp hc _).2 ?_⟩
    rwa [jointRigid_iff_finrank_le_three, jointMotions_smul ht, ← jointRigid_iff_finrank_le_three]

omit [Finite V] [Nontrivial V] in
/-- **Laman's theorem on the sphere** (`thm:space-forms-laman`): a graph on at least two vertices
has a rigid framework on `S²` iff it contains a Laman graph on all its vertices. -/
theorem laman_unitSphere [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (∃ y : V → Fin 3 → ℝ, (∀ a, y a ∈ unitSphere 2) ∧ JointRigidIn 1 G.Adj y) ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsLaman := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  rw [exists_jointRigidIn_unitSphere_iff, isGenericallyRigid_two_iff_exists_isLaman_le hV]

omit [Finite V] [Nontrivial V] in
/-- **Laman's theorem in the hyperbolic plane** (`thm:space-forms-laman`): a graph on at least two
vertices has a rigid framework in `H²` iff it contains a Laman graph on all its vertices. -/
theorem laman_hyperboloid [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (∃ y : V → Fin 3 → ℝ, (∀ a, y a ∈ hyperboloid 2) ∧ JointRigidIn (lorentz 2) G.Adj y) ↔
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsLaman := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hV
  rw [exists_jointRigidIn_hyperboloid_iff, isGenericallyRigid_two_iff_exists_isLaman_le hV]

end CombinatorialRigidity.SpaceForms
