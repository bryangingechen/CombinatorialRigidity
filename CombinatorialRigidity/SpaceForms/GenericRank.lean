/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.GenericRigidityMatroid
public import CombinatorialRigidity.Molecular.Molecule.Application
public import CombinatorialRigidity.SpaceForms.Framework

/-!
# The generic rank on the sphere and in hyperbolic space (`sec:space-forms-rank`)

Let `r_d` be the rank function of the generic rigidity matroid in `ℝ^d` (`SimpleGraph.genericRank`).
At every framework on `S^d` the space of motions of a graph `G` on `V` has dimension at least
`d |V| - r_d(G)`, and at some framework equality holds for all graphs `G` on `V` at once. The same
is true in `H^d` (`thm:space-forms-generic-rank`). So the three geometries have the same generic
rigidity matroid.

By the molecule rank formula (`SimpleGraph.molecule_rank_formula`; Jackson and Jordán's conjecture,
proved by Katoh and Tanigawa), the least dimension of the space of motions of a square `G²` on `S³`
or in `H³` is `6 + def(G̃)`, for a graph `G` of minimum degree at least two
(`cor:space-forms-square`).
-/

@[expose] public section

open Module Matrix SimpleGraph

namespace CombinatorialRigidity.SpaceForms

variable {V : Type*} {d : ℕ}

/-- Rank and nullity of the rigidity map, by motions. -/
theorem finrank_jointMotions_add_finrank_range [Finite V] (G : SimpleGraph V)
    (p : Framework V d) : finrank ℝ (jointMotions G.Adj fun a => (p a).ofLp)
      + finrank ℝ (LinearMap.range (G.RigidityMap p)) = d * Nat.card V := by
  have := Fintype.ofFinite V
  rw [← (kerRigidityMapEquiv G p).finrank_eq, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Framework.finrank, Nat.card_eq_fintype_card, mul_comm]

variable {p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {X : Set (Fin (d + 1) → ℝ)}

/-- **The bound by the generic rank** (`thm:space-forms-generic-rank`). -/
theorem HasEuclideanPartners.le_finrank_add_genericRank [Finite V]
    (h : HasEuclideanPartners V p X) {y : V → Fin (d + 1) → ℝ} (hy : ∀ a, y a ∈ X)
    (G : SimpleGraph V) :
    d * Nat.card V ≤ finrank ℝ (jointMotionsIn p G.Adj y) + G.genericRank d := by
  obtain ⟨x, hx⟩ := h.1 y hy
  rw [hx, ← finrank_jointMotions_add_finrank_range G fun a => WithLp.toLp 2 (x a)]
  exact Nat.add_le_add_left (finrank_range_rigidityMap_le_genericRank G _) _

/-- **One framework attains the generic rank of every graph** (`thm:space-forms-generic-rank`). -/
theorem HasEuclideanPartners.exists_finrank_add_genericRank_eq [Finite V]
    (h : HasEuclideanPartners V p X) : ∃ y : V → Fin (d + 1) → ℝ, (∀ a, y a ∈ X) ∧
      ∀ G : SimpleGraph V,
        finrank ℝ (jointMotionsIn p G.Adj y) + G.genericRank d = d * Nat.card V := by
  obtain ⟨q, hq⟩ := exists_isGenericPlacement (V := V) d
  obtain ⟨y, hy, h1⟩ := h.2 fun a => (q a).ofLp
  refine ⟨y, hy, fun G => ?_⟩
  rw [h1, ← finrank_range_rigidityMap_eq_genericRank G hq,
    finrank_jointMotions_add_finrank_range G q]

/-- **Squares of graphs** (`cor:space-forms-square`): for a graph `G` of minimum degree at least
two, the least dimension of the space of motions of `G²` at a framework in `X` is `6 + def(G̃)`. By
`hasEuclideanPartners_unitSphere` and `hasEuclideanPartners_hyperboloid` this holds on `S³` and in
`H³`. -/
theorem HasEuclideanPartners.isLeast_finrank_square [Fintype V] [Nonempty V]
    {p : Matrix (Fin 4) (Fin 4) ℝ} {X : Set (Fin 4 → ℝ)} (h : HasEuclideanPartners (d := 3) V p X)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : ∀ v, 2 ≤ G.degree v) :
    IsLeast {k : ℤ | ∃ y : V → Fin 4 → ℝ, (∀ a, y a ∈ X) ∧
      k = finrank ℝ (jointMotionsIn p G.square.Adj y)} (6 + G.shadowGraph.deficiency 3) := by
  have hr := G.molecule_rank_formula hmin
  constructor
  · obtain ⟨y, hy, h1⟩ := h.exists_finrank_add_genericRank_eq
    exact ⟨y, hy, by have := h1 G.square; lia⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := h.le_finrank_add_genericRank hy G.square
    lia

end CombinatorialRigidity.SpaceForms
