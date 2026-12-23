/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Upstream candidate: a linear equivalence restricts to subspaces that correspond to each other

Mathlib restricts a linear equivalence `e : M ≃ₗ[R] M'` to submodules by `LinearEquiv.ofSubmodule'`,
where the domain is a `comap`, and by `LinearEquiv.ofSubmodules`, from an equality of a `map`. Here
the hypothesis is `∀ x, e x ∈ S' ↔ x ∈ S`, which is what a proof has when `S` and `S'` are given by
equations. In `SpaceForms/` it gives the isomorphisms of the spaces of motions in the geometries.

The Lean namespace is the upstream one (`LinearEquiv`), so promotion to mathlib is a copy-paste. See
`DESIGN.md` "Mirror directory".

## Contents (target file: `Mathlib/Algebra/Module/Submodule/Equiv.lean`)

* `LinearEquiv.ofMemIff`: the restriction of `e` to an equivalence from `S` to `S'`.
-/

@[expose] public section

namespace LinearEquiv

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

/-- A linear equivalence restricts to submodules that correspond to each other. -/
def ofMemIff (e : M ≃ₗ[R] M') {S : Submodule R M} {S' : Submodule R M'}
    (h : ∀ x, e x ∈ S' ↔ x ∈ S) : S ≃ₗ[R] S' :=
  (ofEq _ _ (Submodule.ext fun x => (h x).symm)).trans (e.ofSubmodule' S')

@[simp]
theorem coe_ofMemIff_apply (e : M ≃ₗ[R] M') {S : Submodule R M} {S' : Submodule R M'}
    (h : ∀ x, e x ∈ S' ↔ x ∈ S) (x : S) : (e.ofMemIff h x : M') = e x := rfl

end LinearEquiv
