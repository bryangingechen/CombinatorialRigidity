/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Flat

/-!
# The flat rank

The rank of a flat configuration `(q, 0)`, with all heights zero, in dimension three, and its
corollaries: the forms at `d = 3` of `thm:pencil-d-flat-rank` and of
`cor:pencil-d-flat-lifted-rank` (`sec:pencil-d-flat`, `blueprint/src/chapter/pencil-lifting.tex`),
the two nodes in every dimension that state them. The rank is `6|V(G)| − 3 − dim L(q)` on a
connected graph over an admissible picture: the flat rank in every dimension
(`Graph.finrank_span_rigidityRows_ofNormals_flat_grade`, `Grade/Flat.lean`) at one height, as the
configuration with one height is the configuration `(q, z)`
(`pencilConfigPointGrade_eq_pencilConfigPoint`). With
`dim L(q) ≥ 3 + def₂(G)` (`lem:pencil-lifting-space-deficiency`) and `def₃(G) ≤ def₂(G)` on a
connected graph (`Graph.Connected.deficiency_three_le_deficiency_two`), an admissible picture with
`dim L(q) ≤ 3 + def₃(G)` is a regular picture whose flat configuration has rank at least
`6(|V(G)| − 1) − def₃(G)`, and the general configuration of `G` attains.

The file sits after `Grade/Flat.lean`, whose rank it specializes, and before
`MainComponent/Bridge.lean`, which uses `Graph.hasLiftedRank_of_finrank_liftingSpace_le`.

## Main results

* `Graph.finrank_span_rigidityRows_ofNormals_flat`: `thm:pencil-d-flat-rank` at `d = 3`, pinned
  there. `Graph.finrank_span_rigidityRows_ofNormals_flat_le` and
  `Graph.finrank_span_rigidityRows_ofNormals_flat_eq_iff`: its bound and its case of equality at
  `d = 3`, which are not pinned.
* `Graph.hasLiftedRank_of_finrank_liftingSpace_le`: the last statement of
  `cor:pencil-d-flat-lifted-rank` at `d = 3`, pinned there.
  `Graph.finrank_liftingSpace_eq_three_add_deficiency_three_iff`: its second equivalence at
  `d = 3`, which is not pinned.
* `Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three`: the case `dim L(q) = 3`, which no node
  of the blueprint states.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The flat rank at `d = 3` (`thm:pencil-d-flat-rank`) -/

/-- **The flat rank is `6|V(G)| − 3 − dim L(q)`** (`thm:pencil-d-flat-rank`, at `d = 3`), at the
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

/-! ## The flat bound, and the general configuration attains at a flat configuration -/

/-- **The flat rank is at most `6(|V(G)| − 1) − def₂(G)`** (the bound of `thm:pencil-d-flat-rank`
at `d = 3`): the
exact flat rank (`Graph.finrank_span_rigidityRows_ofNormals_flat`) with `3 + def₂(G) ≤ dim L(q)`
(`Graph.three_add_deficiency_le_finrank_liftingSpace`). -/
theorem _root_.Graph.finrank_span_rigidityRows_ofNormals_flat_le [Finite α] [Finite β]
    {G : Graph α β} (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends) :
    (Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals (k := 2) G ends
          (fun p => pencilConfigPoint q 0 p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)
      ≤ screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 2 := by
  rw [Graph.finrank_span_rigidityRows_ofNormals_flat hG hq hends, screwDim_two]
  have := Graph.three_add_deficiency_le_finrank_liftingSpace hq hG.nonempty
  push_cast; linarith

/-- **The flat rank is `6(|V(G)| − 1) − def_n(G)` exactly when `dim L(q) = 3 + def_n(G)`**
(the case of equality of `thm:pencil-d-flat-rank` at `d = 3`, for `n = 2`; for `n = 3`, the first
equivalence of `cor:pencil-d-flat-lifted-rank` at `d = 3`), for every `n`, from the exact flat rank
(`Graph.finrank_span_rigidityRows_ofNormals_flat`). -/
theorem _root_.Graph.finrank_span_rigidityRows_ofNormals_flat_eq_iff [Finite α] {G : Graph α β}
    (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends)
    (n : ℕ) :
    (Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals (k := 2) G ends
          (fun p => pencilConfigPoint q 0 p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)
      = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency n ↔
    (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency n := by
  rw [Graph.finrank_span_rigidityRows_ofNormals_flat hG hq hends, screwDim_two]
  push_cast
  constructor <;> intro h <;> linarith

/-- **`dim L(q) = 3 + def₃(G)` exactly when `dim L(q) = 3 + def₂(G)` and `def₂(G) = def₃(G)`**
(the second equivalence of `cor:pencil-d-flat-lifted-rank` at `d = 3`), on a connected graph over an
admissible picture: the every-dimension form
`Graph.finrank_liftingSpace_eq_three_add_deficiency_iff` at `n = 3`. -/
theorem _root_.Graph.finrank_liftingSpace_eq_three_add_deficiency_three_iff [Finite α] [Finite β]
    {G : Graph α β} (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) :
    (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 3 ↔
      (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 2 ∧
        G.deficiency 2 = G.deficiency 3 := by
  exact Graph.finrank_liftingSpace_eq_three_add_deficiency_iff hG hq (by norm_num)

/-- **The general configuration attains when an admissible picture has `dim L(q) ≤ 3 + def₃(G)`**
(`cor:pencil-d-flat-lifted-rank`, its last statement at `d = 3`), on a connected graph: the
every-dimension form `Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le` at one height, through
`Graph.hasLiftedRankGrade_one_iff`. -/
theorem _root_.Graph.hasLiftedRank_of_finrank_liftingSpace_le [Finite α] [Finite β] {G : Graph α β}
    (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    (hL : (Module.finrank K (G.liftingSpace q) : ℤ) ≤ 3 + G.deficiency 3) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 (Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le hG hq hL)

/-- **The general configuration attains when the lifting space has dimension three**
(the case `dim L(q) = 3` of `cor:pencil-d-flat-lifted-rank` at `d = 3`, which no node of the
blueprint states): on a connected graph, if `dim L(q) = 3` at an admissible picture `q`, then
`def₂(G) = def₃(G) = 0` and the general configuration of `G` attains. By
`Graph.three_add_deficiency_le_finrank_liftingSpace`, `def₂(G) ≤ 0`, and `0 ≤ def₃(G) ≤ def₂(G)`
(`Graph.deficiency_nonneg`, `Graph.Connected.deficiency_three_le_deficiency_two`); then
`Graph.hasLiftedRank_of_finrank_liftingSpace_le` applies. -/
theorem _root_.Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three [Finite α] [Finite β]
    {G : Graph α β} (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    (h3 : Module.finrank K (G.liftingSpace q) = 3) :
    G.deficiency 2 = 0 ∧ G.deficiency 3 = 0 ∧ G.HasLiftedRank K := by
  have hb := Graph.three_add_deficiency_le_finrank_liftingSpace hq hG.nonempty
  have hi := hG.deficiency_three_le_deficiency_two
  have h0 := G.deficiency_nonneg 3 hG.nonempty
  rw [h3] at hb
  push_cast at hb
  refine ⟨by linarith, by linarith, Graph.hasLiftedRank_of_finrank_liftingSpace_le hG hq ?_⟩
  rw [h3]; push_cast; linarith

end CombinatorialRigidity.Molecular
