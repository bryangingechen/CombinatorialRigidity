/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Flat

/-!
# The flat rank

The rank of a flat configuration `(q, 0)`, with all heights zero, in dimension three, and its
corollaries: the forms at `d = 3` of `thm:pencil-flat-rank` and of
`cor:pencil-flat-lifted-rank` (`sec:pencil-flat`, `blueprint/src/chapter/pencil-lifting.tex`),
the two nodes in every dimension that state them. The rank is `6|V(G)| − 3 − dim L(q)` on a
connected graph over an admissible picture: the flat rank in every dimension
(`Graph.finrank_span_rigidityRows_ofNormals_flat_grade`, `EveryDimension/Flat.lean`) at one height,
as the configuration with one height is the configuration `(q, z)`
(`pencilConfigPointGrade_eq_pencilConfigPoint`). With
`dim L(q) ≥ 3 + def₂(G)` (`lem:pencil-lifting-space-deficiency`) and `def₃(G) ≤ def₂(G)` on a
connected graph (`Graph.Connected.deficiency_three_le_deficiency_two`), an admissible picture with
`dim L(q) ≤ 3 + def₃(G)` is a regular picture whose flat configuration has rank at least
`6(|V(G)| − 1) − def₃(G)`, and the general configuration of `G` attains.

The file sits after `EveryDimension/Flat.lean`, whose rank it specializes, and before
`Lifted/Bridge.lean`, which uses `Graph.hasLiftedRank_of_finrank_liftingSpace_le`.

## Main results

* `Graph.finrank_span_rigidityRows_ofNormals_flat`: `thm:pencil-flat-rank` at `d = 3`, pinned
  there.
* `Graph.hasLiftedRank_of_finrank_liftingSpace_le`: the last statement of
  `cor:pencil-flat-lifted-rank` at `d = 3`, pinned there.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The flat rank at `d = 3` (`thm:pencil-flat-rank`) -/

/-- **The flat rank is `6|V(G)| − 3 − dim L(q)`** (`thm:pencil-flat-rank`, at `d = 3`), at the
rank `Graph.HasLiftedRank` reads, on a connected graph over an admissible picture: the flat rank in
every dimension (`Graph.finrank_span_rigidityRows_ofNormals_flat_grade`) at one
height, `D = 6`, as the configuration with one height is the configuration `(q, z)`
(`pencilConfigPointGrade_eq_pencilConfigPoint`, rewritten in the normals before the ranks are
compared). -/
theorem _root_.Graph.finrank_span_rigidityRows_ofNormals_flat [Finite α] {G : Graph α β}
    (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {ends : β → α × α}
    (hends : Graph.RecordsLinks G ends) :
    (Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals (k := 2) G ends
          (fun p => pencilConfigPoint q 0 p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)
      = screwDim 2 * (V(G).ncard : ℤ) - 3 - Module.finrank K (G.liftingSpace q) := by
  have h := Graph.finrank_span_rigidityRows_ofNormals_flat_grade (m := 1) hG hq hends
  have hpt : (fun p : α × Fin (1 + 1 + 2) =>
      pencilConfigPointGrade q (0 : α × Fin 1 → K) p.1 p.2)
      = fun p => pencilConfigPoint q 0 p.1 p.2 :=
    funext fun p => congrFun (pencilConfigPointGrade_eq_pencilConfigPoint q _ p.1) p.2
  rw [hpt] at h
  rw [h, screwDim_two]
  push_cast
  ring

/-! ## The general configuration attains at a flat configuration -/

/-- **The general configuration attains when an admissible picture has `dim L(q) ≤ 3 + def₃(G)`**
(`cor:pencil-flat-lifted-rank`, its last statement at `d = 3`), on a connected graph: the
every-dimension form `Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le` at one height, through
`Graph.hasLiftedRankGrade_one_iff`. -/
theorem _root_.Graph.hasLiftedRank_of_finrank_liftingSpace_le [Finite α] [Finite β] {G : Graph α β}
    (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    (hL : (Module.finrank K (G.liftingSpace q) : ℤ) ≤ 3 + G.deficiency 3) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 (Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le hG hq hL)

end CombinatorialRigidity.Molecular
