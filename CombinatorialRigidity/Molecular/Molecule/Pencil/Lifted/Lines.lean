/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.Flat

/-!
# The geometry of lines for the open-ear steps

The geometry of lines that the open-ear steps use: the tetrahedron of six independent joins
(`lem:pencil-tetrahedron`), in `⋀² K⁴`, and a vector off a subspace along a line. The join of two
points `p, p' ∈ K⁴` is `normalsJoin p p'`; in the screw space `ScrewSpace K 2`, which is `⋀² K⁴` by
definition, it is `pointJoin p p'` (`Lifted/Flat.lean`).

The insertions of `sec:pencil-chain-four` and `lem:pencil-insertion-two`
(`EveryDimension/Stars.lean`) need no polynomial. A vector `v ∉ S` has `v + t w ∉ S` for one of
any two distinct nonzero `t` (`exists_ne_zero_add_smul_notMem`), two of which an infinite field
supplies.

## Main definitions

* `tetA`, `tetB`: the two ends of the six edges of the tetrahedron on `Fin 4`.
* `liftPlane h u`: the point `(u₀, u₁, h ⬝ u, u₂)` of the plane `z = h ⬝ (x, y, w)` over `u ∈ K³`.

## Main results

* `linearIndependent_normalsJoin_tetra` and `span_normalsJoin_tetra_eq_top`:
  `lem:pencil-tetrahedron`, the six joins of four independent points are independent, so they span
  `⋀² K⁴` (the case `d = 3` of KT 2011 Lemma 2.1).
* `linearIndependent_pointJoin_pair`: a step of `thm:pencil-chain-one`, the two joins
  through the middle one of three independent points are independent.
* `exists_ne_zero_add_smul_notMem`: a vector off a subspace stays off it along a line, at some
  nonzero parameter.
-/

@[expose] public section

open scoped Matrix

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]

/-! ## The tetrahedron: six independent joins (`lem:pencil-tetrahedron`) -/

/-- The first ends of the six edges of the tetrahedron on `Fin 4`. -/
def tetA : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second ends of the six edges of the tetrahedron on `Fin 4`. -/
def tetB : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- **The six joins of four independent points are independent** (`lem:pencil-tetrahedron`; the case
`d = 3` of KT 2011 Lemma 2.1, pp. 651–652, for any four linearly independent vectors): they are
the exterior products of the pairs of an independent family, which are independent in `⋀² K⁴`
(`exteriorPower.ιMulti_family_linearIndependent_field`). -/
theorem linearIndependent_normalsJoin_tetra {p : Fin 4 → Fin 4 → K} (hp : LinearIndependent K p) :
    LinearIndependent K (fun i => normalsJoin (k := 2) (p (tetA i)) (p (tetB i))) := by
  have hlt : ∀ i, StrictMono ![tetA i, tetB i] := by decide
  set s : Fin 6 → Set.powersetCard (Fin 4) 2 := fun i =>
    Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono _ (hlt i)) with hs
  have hdec : ∀ i j, tetA i = tetA j → tetB i = tetB j → i = j := by decide
  have hinj : Function.Injective s := fun i j h => by
    have h' := Set.powersetCard.ofFinEmbEquiv.injective h
    exact hdec i j (congrArg (fun f : Fin 2 ↪o Fin 4 => f 0) h')
      (congrArg (fun f : Fin 2 ↪o Fin 4 => f 1) h')
  have heq : (fun i => normalsJoin (k := 2) (p (tetA i)) (p (tetB i)))
      = exteriorPower.ιMulti_family K 2 p ∘ s := by
    funext i
    rw [Function.comp_apply, exteriorPower.ιMulti_family, hs, Equiv.symm_apply_apply, normalsJoin]
    congr 1
    ext j : 1
    fin_cases j <;> rfl
  rw [heq]
  exact (exteriorPower.ιMulti_family_linearIndependent_field 2 hp).comp s hinj

/-- **The six joins of four independent points span `⋀² K⁴`** (`lem:pencil-tetrahedron`): six
independent vectors in a space of dimension six. -/
theorem span_normalsJoin_tetra_eq_top {p : Fin 4 → Fin 4 → K} (hp : LinearIndependent K p) :
    Submodule.span K (Set.range fun i => normalsJoin (k := 2) (p (tetA i)) (p (tetB i))) = ⊤ :=
  (linearIndependent_normalsJoin_tetra hp).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, exteriorPower.finrank_eq, Module.finrank_fin_fun]; rfl)

/-- **The two joins through the middle one of three independent points are independent** (a step of
`thm:pencil-chain-one`): extend `p, u, r` to a basis of `K⁴`; the joins `p ∧ u`, `u ∧ r` are two of
the six joins of its tetrahedron. -/
theorem linearIndependent_pointJoin_pair {p u r : Fin 4 → K}
    (h : LinearIndependent K ![p, u, r]) :
    LinearIndependent K ![pointJoin p u, pointJoin u r] := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank h
    (by rw [Module.finrank_fin_fun]; omega)
  have ht := (linearIndependent_normalsJoin_tetra hw).comp ![0, 3] (by decide)
  have h' : LinearIndependent K ![normalsJoin (k := 2) p u, normalsJoin u r] := by
    convert ht using 1
    funext i
    fin_cases i <;> rfl
  exact h'

/-! ## The points of a plane -/

/-- **The point of the plane `z = h ⬝ (x, y, w)` over `u = (x, y, w)`** (a point of `π̂_h`):
`(u₀, u₁, h ⬝ u, u₂)`. -/
def liftPlane (h u : Fin 3 → K) : Fin 4 → K := ![u 0, u 1, h ⬝ᵥ u, u 2]

/-! ## A vector off a subspace along a line -/

/-- **A vector off a subspace stays off it along a line, at some nonzero parameter** (a step of
`exists_insertion_gain_grade`, over an infinite `K`): if `v + 1 • w`
and `v + s • w` both lay in `S` for some `s ∉ {0, 1}`, so would `w` and `v`. -/
theorem exists_ne_zero_add_smul_notMem [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {S : Submodule K V} {v : V} (hv : v ∉ S) (w : V) : ∃ t : K, t ≠ 0 ∧ v + t • w ∉ S := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  by_contra! h
  have h1 := h 1 one_ne_zero
  have hw : w ∈ S := by
    refine (S.smul_mem_iff (sub_ne_zero.mpr hs.2)).mp ?_
    convert S.sub_mem (h s hs.1) h1 using 1
    rw [sub_smul, one_smul]; abel
  exact hv (by simpa using S.sub_mem h1 hw)

end CombinatorialRigidity.Molecular
