/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Homogeneous coordinates

The homogeneous coordinate vector `(p, 1) ∈ K^(d+1)` of a point `p ∈ K^d`
(`def:homogeneous-coords`). It is in a file of its own because the frameworks of joints and bars in
`SpaceForms/` use it, and they need no exterior algebra. Its first lemmas, on affine independence,
are in `Molecular/Extensor.lean`.
-/

@[expose] public section

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {d : ℕ}

/-- **Homogeneous coordinates** (`def:homogeneous-coords`): the homogeneous coordinate vector
`p̄ = (p, 1) ∈ K^(d+1)` of a point `p ∈ K^d`, obtained by appending the coordinate `1`. -/
def homogenize (p : Fin d → K) : Fin (d + 1) → K :=
  Fin.snoc p 1

@[simp]
theorem homogenize_castSucc (p : Fin d → K) (i : Fin d) :
    homogenize p i.castSucc = p i := by
  simp [homogenize]

@[simp]
theorem homogenize_last (p : Fin d → K) :
    homogenize p (Fin.last d) = 1 := by
  simp [homogenize]

end CombinatorialRigidity.Molecular
