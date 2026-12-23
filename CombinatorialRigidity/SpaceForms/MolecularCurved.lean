/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.SpaceForms.Molecular

/-!
# The molecular conjecture on the sphere and in hyperbolic space (`sec:space-bodies-theorems`)

Let `G` be a finite multigraph with at least one body, `d ≥ 2` and `D = (d + 1).choose 2`. A
framework on `G` in the sphere `S^d` or in hyperbolic space `H^d` has at each edge `e` a hinge, a
flat of codimension two, given by a subspace `H e` of `ℝ^(d+1)` with a point in the geometry
(`IsFlatIn`). Its motions are the families of infinitesimal rigid motions of the geometry, one for
each body, that agree at the points of the hinges (`bodyMotionsIn`). In both geometries
(`thm:bodies-curved`, `cor:molecular-curved`):

* the motions of every framework have dimension at least `D + def(G̃)`
  (`add_deficiency_le_finrank_unitSphere`, `add_deficiency_le_finrank_hyperboloid`);
* some framework with panels has exactly this dimension (`exists_hasPanels_unitSphere`,
  `exists_hasPanels_hyperboloid`), and for `d ≥ 3` some framework with pencils
  (`exists_hasPencils_unitSphere`, `exists_hasPencils_hyperboloid`). All panels, and for `d ≥ 3` the
  flats that the hinges of a body have in common, contain points of the geometry;
* if some framework on `G` is rigid, then one with panels is, and for `d ≥ 3` one with pencils
  (`exists_bodyRigidIn_unitSphere`, `exists_bodyRigidIn_hyperboloid`).

That the molecular theorem holds in every metric with the same projective geometry is said by A.
Nixon, B. Schulze and W. Whiteley, *Rigidity through a projective lens*, Appl. Sci. **11** (2021),
11946, Section 10, with the reason. The proofs here use only four properties of the two geometries,
collected in `IsSpaceForm`.
-/

@[expose] public section

open Module Matrix
open scoped Graph

namespace CombinatorialRigidity.SpaceForms

variable {K : Type*} [Field K] {α β : Type*} [Finite α] [Finite β] [Nonempty α] {d : ℕ}

/-! ## The properties of a geometry that the proofs use -/

/-- **What the proofs use of a geometry**, given by a matrix `p` and the set `X` of its points: `p`
is symmetric and invertible, the points span, each subspace with a point is spanned by its points,
and finitely many vectors can be moved into `X`, up to multiples. -/
structure IsSpaceForm (p : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (X : Set (Fin (d + 1) → K)) :
    Prop where
  transpose_eq : pᵀ = p
  isUnit : IsUnit p
  span_eq_top : Submodule.span K X = ⊤
  span_inter : ∀ H : Submodule K (Fin (d + 1) → K), (X ∩ H).Nonempty →
    Submodule.span K (X ∩ H) = H
  isMovable : IsMovable X

theorem isSpaceForm_unitSphere (d : ℕ) : IsSpaceForm 1 (unitSphere d) :=
  ⟨transpose_one, isUnit_one, span_unitSphere d, fun H _ => span_unitSphere_inter H,
    isMovable_unitSphere⟩

theorem isSpaceForm_hyperboloid (d : ℕ) : IsSpaceForm (lorentz d) (hyperboloid d) :=
  ⟨transpose_lorentz d, isUnit_lorentz d, span_hyperboloid d, fun _ => span_hyperboloid_inter,
    isMovable_hyperboloid⟩

namespace IsSpaceForm

variable {p : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {X : Set (Fin (d + 1) → K)}

omit [Finite α] [Finite β] [Nonempty α] in
theorem finrank_bodyMotionsIn (h : IsSpaceForm p X) {G : Graph α β}
    {H : β → Submodule K (Fin (d + 1) → K)} (hH : ∀ e ∈ E(G), IsFlatIn X 2 (H e)) :
    finrank K (bodyMotionsIn p X G H) = finrank K (projectiveBodyMotions G H) :=
  (bodyMotionsInEquiv h.transpose_eq h.isUnit h.span_eq_top fun e he =>
    h.span_inter _ (hH e he).1).finrank_eq.symm

theorem add_deficiency_le_finrank (h : IsSpaceForm p X) (hd : 2 ≤ d) (G : Graph α β)
    {H : β → Submodule K (Fin (d + 1) → K)} (hH : ∀ e ∈ E(G), IsFlatIn X 2 (H e)) :
    ((d + 1).choose 2 : ℤ) + G.deficiency d ≤ finrank K (bodyMotionsIn p X G H) := by
  rw [h.finrank_bodyMotionsIn hH]
  exact add_deficiency_le_finrank_projectiveBodyMotions hd G fun e he => (hH e he).2

/-- A framework at the lower bound, with panels, and with pencils if `d ≥ 3`. -/
theorem exists_finrank_eq [Infinite K] (h : IsSpaceForm p X) (hd : 2 ≤ d) {G : Graph α β}
    (hV : V(G) = Set.univ) :
    ∃ H : β → Submodule K (Fin (d + 1) → K), (∀ e ∈ E(G), IsFlatIn X 2 (H e)) ∧
      HasPanelsIn X G H ∧ (3 ≤ d → HasPencilsIn X G H) ∧
      (finrank K (bodyMotionsIn p X G H) : ℤ) = (d + 1).choose 2 + G.deficiency d := by
  obtain ⟨H, P, Q, hH, hPQ, hl, hr⟩ := h.isMovable.exists_finrank_eq hd hV
  exact ⟨H, hH, ⟨P, fun a => (hPQ a).1, fun e a b hab => (hl e a b hab).2⟩,
    fun h3 => ⟨P, Q, fun a => ⟨(hPQ a).1, (hPQ a).2.1 h3, (hPQ a).2.2⟩, hl⟩,
    by rwa [h.finrank_bodyMotionsIn hH]⟩

theorem exists_bodyRigidIn [Infinite K] (h : IsSpaceForm p X) (hd : 2 ≤ d) {G : Graph α β}
    (hV : V(G) = Set.univ) (hG : ∃ H : β → Submodule K (Fin (d + 1) → K),
      (∀ e ∈ E(G), IsFlatIn X 2 (H e)) ∧ BodyRigidIn p X G H) :
    (∃ H : β → Submodule K (Fin (d + 1) → K),
      (∀ e ∈ E(G), IsFlatIn X 2 (H e)) ∧ HasPanelsIn X G H ∧ BodyRigidIn p X G H) ∧
    (3 ≤ d → ∃ H : β → Submodule K (Fin (d + 1) → K),
      (∀ e ∈ E(G), IsFlatIn X 2 (H e)) ∧ HasPencilsIn X G H ∧ BodyRigidIn p X G H) := by
  have hiff := bodyRigidIn_iff_finrank_le h.transpose_eq h.isUnit h.span_eq_top G
  obtain ⟨H, hH, hr⟩ := hG
  have h1 := h.add_deficiency_le_finrank hd G hH
  have h2 := (hiff H).1 hr
  obtain ⟨H', hH', hP, hQ, h3⟩ := h.exists_finrank_eq hd hV
  have h4 : BodyRigidIn p X G H' := (hiff H').2 (by omega)
  exact ⟨⟨H', hH', hP, h4⟩, fun h3 => ⟨H', hH', hQ h3, h4⟩⟩

end IsSpaceForm

variable {G : Graph α β}

/-! ## The sphere -/

/-- **Bodies and hinges on the sphere, the lower bound** (`thm:bodies-curved`): the motions of every
framework on `S^d` have dimension at least `D + def(G̃)`, with `D = (d + 1).choose 2`. -/
theorem add_deficiency_le_finrank_unitSphere (hd : 2 ≤ d) (G : Graph α β)
    {H : β → Submodule ℝ (Fin (d + 1) → ℝ)} (hH : ∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) :
    ((d + 1).choose 2 : ℤ) + G.deficiency d ≤ finrank ℝ (bodyMotionsIn 1 (unitSphere d) G H) :=
  (isSpaceForm_unitSphere d).add_deficiency_le_finrank hd G hH

/-- **The molecular theorem on the sphere** (`thm:bodies-curved`): some framework on `S^d`, in which
the hinges of each body lie in one great hypersphere, has a space of motions of dimension exactly
`D + def(G̃)`. -/
theorem exists_hasPanels_unitSphere (hd : 2 ≤ d) (hV : V(G) = Set.univ) :
    ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) ∧
      HasPanelsIn (unitSphere d) G H ∧
      (finrank ℝ (bodyMotionsIn 1 (unitSphere d) G H) : ℤ)
        = (d + 1).choose 2 + G.deficiency d :=
  let ⟨H, h1, h2, _, h3⟩ := (isSpaceForm_unitSphere d).exists_finrank_eq hd hV
  ⟨H, h1, h2, h3⟩

/-- **The pencil theorem on the sphere** (`thm:bodies-curved`): for `d ≥ 3` some framework on `S^d`,
in which the hinges of each body lie in one great hypersphere and contain one flat of codimension
three, has a space of motions of dimension exactly `D + def(G̃)`. -/
theorem exists_hasPencils_unitSphere (hd : 3 ≤ d) (hV : V(G) = Set.univ) :
    ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) ∧
      HasPencilsIn (unitSphere d) G H ∧
      (finrank ℝ (bodyMotionsIn 1 (unitSphere d) G H) : ℤ)
        = (d + 1).choose 2 + G.deficiency d :=
  let ⟨H, h1, _, h2, h3⟩ := (isSpaceForm_unitSphere d).exists_finrank_eq (by omega) hV
  ⟨H, h1, h2 hd, h3⟩

/-- **The molecular conjecture on the sphere** (`cor:molecular-curved`): if some framework on `G` in
`S^d` is rigid, then some framework with panels is rigid, and for `d ≥ 3` some framework with
pencils. -/
theorem exists_bodyRigidIn_unitSphere (hd : 2 ≤ d) (hV : V(G) = Set.univ)
    (h : ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ),
      (∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) ∧ BodyRigidIn 1 (unitSphere d) G H) :
    (∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) ∧
      HasPanelsIn (unitSphere d) G H ∧ BodyRigidIn 1 (unitSphere d) G H) ∧
    (3 ≤ d → ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ),
      (∀ e ∈ E(G), IsFlatIn (unitSphere d) 2 (H e)) ∧
      HasPencilsIn (unitSphere d) G H ∧ BodyRigidIn 1 (unitSphere d) G H) :=
  (isSpaceForm_unitSphere d).exists_bodyRigidIn hd hV h

/-! ## Hyperbolic space -/

/-- **Bodies and hinges in hyperbolic space, the lower bound** (`thm:bodies-curved`): the motions of
every framework in `H^d` have dimension at least `D + def(G̃)`, with `D = (d + 1).choose 2`. -/
theorem add_deficiency_le_finrank_hyperboloid (hd : 2 ≤ d) (G : Graph α β)
    {H : β → Submodule ℝ (Fin (d + 1) → ℝ)} (hH : ∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) :
    ((d + 1).choose 2 : ℤ) + G.deficiency d
      ≤ finrank ℝ (bodyMotionsIn (lorentz d) (hyperboloid d) G H) :=
  (isSpaceForm_hyperboloid d).add_deficiency_le_finrank hd G hH

/-- **The molecular theorem in hyperbolic space** (`thm:bodies-curved`): some framework in `H^d`, in
which the hinges of each body lie in one hyperplane of `H^d`, has a space of motions of dimension
exactly `D + def(G̃)`. -/
theorem exists_hasPanels_hyperboloid (hd : 2 ≤ d) (hV : V(G) = Set.univ) :
    ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) ∧
      HasPanelsIn (hyperboloid d) G H ∧
      (finrank ℝ (bodyMotionsIn (lorentz d) (hyperboloid d) G H) : ℤ)
        = (d + 1).choose 2 + G.deficiency d :=
  let ⟨H, h1, h2, _, h3⟩ := (isSpaceForm_hyperboloid d).exists_finrank_eq hd hV
  ⟨H, h1, h2, h3⟩

/-- **The pencil theorem in hyperbolic space** (`thm:bodies-curved`): for `d ≥ 3` some framework in
`H^d`, in which the hinges of each body lie in one hyperplane of `H^d` and contain one flat of
codimension three of `H^d`, has a space of motions of dimension exactly `D + def(G̃)`. -/
theorem exists_hasPencils_hyperboloid (hd : 3 ≤ d) (hV : V(G) = Set.univ) :
    ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) ∧
      HasPencilsIn (hyperboloid d) G H ∧
      (finrank ℝ (bodyMotionsIn (lorentz d) (hyperboloid d) G H) : ℤ)
        = (d + 1).choose 2 + G.deficiency d :=
  let ⟨H, h1, _, h2, h3⟩ := (isSpaceForm_hyperboloid d).exists_finrank_eq (by omega) hV
  ⟨H, h1, h2 hd, h3⟩

/-- **The molecular conjecture in hyperbolic space** (`cor:molecular-curved`): if some framework on
`G` in `H^d` is rigid, then some framework with panels is rigid, and for `d ≥ 3` some framework with
pencils. -/
theorem exists_bodyRigidIn_hyperboloid (hd : 2 ≤ d) (hV : V(G) = Set.univ)
    (h : ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) ∧
      BodyRigidIn (lorentz d) (hyperboloid d) G H) :
    (∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ), (∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) ∧
      HasPanelsIn (hyperboloid d) G H ∧ BodyRigidIn (lorentz d) (hyperboloid d) G H) ∧
    (3 ≤ d → ∃ H : β → Submodule ℝ (Fin (d + 1) → ℝ),
      (∀ e ∈ E(G), IsFlatIn (hyperboloid d) 2 (H e)) ∧
      HasPencilsIn (hyperboloid d) G H ∧ BodyRigidIn (lorentz d) (hyperboloid d) G H) :=
  (isSpaceForm_hyperboloid d).exists_bodyRigidIn hd hV h

end CombinatorialRigidity.SpaceForms
