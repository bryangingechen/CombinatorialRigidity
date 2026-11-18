# Phase 45c — MERGE: the approved Lean merges of the rebuild (work log)

**Status:** closed 2026-11-18, the day it opened; the third sub-phase of Phase 45 (PENCIL-READ).
Ran without the PI. All seventeen items landed. Next: the open of RESTRUCTURE, with the PI's two
stops. Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**Closed. The next concrete step is the open of RESTRUCTURE** (design doc §9.3), which mints its
letter; *Hand-off* below lists what MERGE leaves it. MERGE made the Lean changes the PI approved at
45b's close (design doc §9.1, decisions 1, 2, 5 and 6). The `d = 3` chain steps (cycle, long
chain, four and three interior bodies), the two flat corollaries, the one-witness lemma and the
collineation and scale-and-shift lemmas are now derivations from their every-dimension forms, each
under its old name, statement and pin. The three-body chain step holds for `3 ≤ d ≤ 6`. The Lean
this left with neither a caller nor a node is deleted, the explicit `d = 3` polygons excepted. The
contraction theorem no longer asks connectivity and degree two. No main result's statement changed.

**Measured at the close** (HEAD `afccd86f`, the open `04d19d9d`).
- **Lean lines.** `git diff --shortstat 04d19d9d HEAD -- CombinatorialRigidity`: 27 files, 374
  insertions, 2,866 deletions, so 2,492 lines net. Slice 8 priced S7 and S8 at about 2,270 with the
  helper pins going; the open measured 2,248 lines of declarations to delete with the polygons
  kept, 759 of them the five roots that come back as short derivations. The diff is not the same
  measure: it also counts docstrings and module headers, and items 10 to 16.
- **Names, one by one.** 48 declarations are gone, each absent from the declaration heads at HEAD:
  2 in item 1 with its follow-up, 13 in item 3, 8 in item 7, 16 in item 8, 7 in item 9 (`star`
  among them, which was on no banked list), 1 each in items 10 and 11. The four chain steps and
  `Graph.hasLiftedRank_of_exists` are present, in `Gr/`. Every name of the keep lists is present:
  the four polygon certificates with the four flat-polygon lemmas and `certPt`,
  `linearIndependent_pointJoin_of_flat`, `closedNbhd_cycle_subset`, `liftPlane`, the pairing
  (`kleinLin`, `kleinLin_apply`, `klein_pointJoin_pointJoin`; item 8's "`klein`" is these), the
  five transport declarations, `dualAnnihilator_starGrade_sup_starGrade`.
- **Pins.** Every pin resolves at each of `lem:pencil-chain-span-certificates`,
  `lem:pencil-flat-split`, `lem:pencil-d-condition-linear`,
  `lem:pencil-lifted-two-hubs-obstruction`, `lem:pencil-d-lift-realization` and
  `lem:pencil-d-two-stars` (`blueprint/verify.sh`, and a grep of the declaration heads).
- **Gates at HEAD**, all green: a full `lake build` with no warning, `lake lint`,
  `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/check-docstring-labels.py` (0 findings),
  `notes/check-phase-note.py`.
- **The headline-axioms check.** The 21 main results of `formalization.yaml` print the standard
  three axioms. The output is byte for byte that of Phase 44's close, the last run kept, net of the
  harness's path and of the two names 45b renamed (`pencilClaims_of_nonempty`,
  `Graph.graded_pencil_claims`). The two pencil files that hold main results (`Gr/Generic.lean`,
  `MC/Statements.lean`) did not change in MERGE.
- **The five banked witnesses are history.** They compiled at the open. Three of them prove
  statements that are now the tree's own derivations, and they name declarations MERGE deleted; no
  one should expect them to compile, and the close did not run them.

## Architectural choices made up front

- **A merge transcribes its witness**; one that needs more is a blocker for the PI. None did.
- **A derived `d = 3` theorem keeps its name, statement and pin.** Its derivation sits at the end
  of the every-dimension form's `Grade/` file where that file imports the theorem's own (items 2,
  4, 6, 13), and in place otherwise (items 12, 14).
- **The blueprint moved the least that keeps the gates green**, by four rules. B1: a derived chain
  step keeps its node, and its proof is one sentence with `\uses` of the every-dimension node. B2:
  no surviving sentence describes a removed proof. B3: items 12 to 14 change no blueprint text. B4:
  a node that loses a pin loses the claim only that pin proved; a node with no pin left is removed
  and its references re-aimed or cut. No label was renamed.
- **The delete lists were banked at the open** (`notes/pencil-read/rebuild/merge-dead-lists.txt`),
  not recomputed, and a deletion was complete only when no deleted name survived as a live
  reference. Closed phases' notes, the banked reports and the witnesses keep the old names.
- **Kept on purpose** (decision 5): the polygons, the three exposition nodes with dead pins and
  their Lean, the transport half of `lem:pencil-d-lift-realization`.

## Lemma checklist

One commit each, in this order. Paths are under
`CombinatorialRigidity/Molecular/Molecule/Pencil/`; `MC/` is `MainComponent/`, `Gr/` is `Grade/`;
`main-component.tex`, `pencil-d.tex` and `pencil-theorem.tex` are in `blueprint/src/chapter/`.

- [x] **1. The closed-ear step deleted** (decision 5 (a)): `Graph.HasLiftedRank.of_closedEar`, its
  node `thm:pencil-lifted-closed-ear` and the remark `rem:pencil-lifted-ear-class`.
  `pathVertex_shift` went in a coordinator follow-up.
- [x] **2. S7, the cycle and the long chain as derivations**, at the end of `Gr/Chain.lean`.
- [x] **3. The helpers of the cycle and the long chain deleted**: 13 declarations of
  `MC/Chain.lean`, `MC/Ear.lean`, `MC/Flat.lean`; node `lem:pencil-join-independence-open` removed.
- [x] **4. S7, the four-body step as a derivation**, at the end of `Gr/Short.lean`.
- [x] **5. S8, the three-body step's range widened to `1 ≤ m ≤ 4`** (`Gr/ShortThree.lean`);
  `thm:pencil-d-open-ear-three` reads `3 ≤ d ≤ 6`, its `d = 3` sentence by `κ ≤ 3`.
- [x] **6. S8, the three-body step as a derivation**, at the end of `Gr/ShortThree.lean`. A
  coordinator follow-up restored the count `(⋆)` to `sec:main-component-short`.
- [x] **7. The shared factoring of the short steps deleted**: 8 declarations of `MC/Short.lean`,
  `MC/EarGen.lean`; `lem:pencil-ear-data-open` lost its first pin.
- [x] **8. The pairing proof of the three-body step deleted**: 16 declarations of `MC/Lines.lean`;
  nodes `lem:pencil-plane-lines`, `lem:pencil-bilinear`, `lem:pencil-two-stars` removed.
- [x] **9. The `d = 3` insertion deleted**: 7 declarations; `lem:pencil-insertion` repinned on
  `exists_insertion_gain_grade`.
- [x] **10. S10**: `polygonCollapseEdge_injective` deleted; in `lem:pencil-d-polygon-collapse` the
  edges are distinct because their joins are linearly independent.
- [x] **11. S9**: `dualMap_exteriorPower_map_mkQ_injective` deleted; at `lem:pencil-d-two-stars`
  its pin, the pairing paragraph and the first sentence of part (3) went.
- [x] **12. S13, the two flat corollaries as derivations** (`MC/FlatRank.lean`).
- [x] **13. S14, the one-witness lemma as a derivation**: `Graph.hasLiftedRank_of_exists`, now in
  `Gr/Witness.lean`.
- [x] **14. S15, the collineation and scale-and-shift lemmas as derivations**
  (`MC/Configuration.lean`).
- [x] **15. S11, the contraction theorem without connectivity and degree two** (decision 6): both
  forms take `G.Simple` and rebuild the standing hypotheses in the proof; both nodes follow.
- [x] **16. The docstring lines of lead 1**: `planarProj`, `flatPiForm`, `flatPi` each name their
  twin (`MC/Flat.lean`). No merge.
- [x] **17. The close of 45c.** Every clause of its condition checked at HEAD: *Current state*.

## Blockers / open questions

None. No merge needed more than its witness.

## Hand-off / next phase

**Next: the open of RESTRUCTURE** (design doc §9.3), a session with the PI's two stops already
agreed: after the first rebuilt chapter, and its close. It mints its letter at its open.
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended and names `notes/Phase45b.md`; the
row is the PI's to flip.

**What MERGE leaves for RESTRUCTURE**, each checked against the tree at the close. Design doc §9.3
carries the same list as plan.

- **(a) Four node pairs whose `d = 3` proof tells an argument the Lean no longer runs** (B3; the
  Lean docstrings say so): `cor:pencil-flat-lifted-rank` and `cor:pencil-d-flat-lifted-rank`;
  `lem:pencil-lifted-one-witness` and `lem:pencil-d-lifted-one-witness`;
  `lem:pencil-rank-collineation` and `lem:pencil-d-rank-collineation`;
  `lem:pencil-rank-scale-shift` and `lem:pencil-d-rank-scale-shift`.
- **(b) Four derived-step nodes with one-sentence proofs**, to merge into their every-dimension
  nodes: `thm:pencil-lifted-cycle`, `thm:pencil-lifted-open-ear`,
  `thm:pencil-lifted-open-ear-four`, `thm:pencil-lifted-open-ear-three`. **Two files hold one
  declaration each**: `MC/Chain.lean` (88 lines, `Graph.closedNbhd_cycle_subset`) and
  `MC/Short.lean` (59 lines, `induce_splitOff_ear`). `MC/Lines.lean` is not nearly empty: 459
  lines and 12 declarations, the pairing, the tetrahedron, `liftPlane` and the insertion at two
  interior bodies; its name and header are what to look at.
- **(c) Of decision 5 (c), two things that are new text**: the radical bound as its own lemma (it
  is the last pin of `lem:pencil-d-two-stars` now), and the mark on `lem:pencil-d-lift-realization`
  that its transport half is used by no later proof (the node carries no such sentence).
- **(d) Sentences that tell the old proofs.**
  - The introduction of `sec:pencil-d-short`: "At `d = 3` … one pairing of lines decides whether
    `W` is everything." The pairing argument has no node now; the pairing itself
    (`def:pencil-line-pairing`) stays, for the tetrahedron lemma.
  - `pencil-theorem.tex` section 6, the paragraph on three or four interior bodies: it tells both
    steps at `d = 3` through `lem:pencil-insertion`, `lem:pencil-tetrahedron` and the lines of a
    plane. Item 8 cut its `\cref` of `lem:pencil-bilinear` and re-aimed the other at
    `lem:pencil-d-two-stars` at `d = 3`. Decision 2 has this paragraph rewritten by the radical
    argument.
  - `main-component.tex`, the lead-in before `lem:pencil-insertion` ("In the steps of every
    dimension, whose insertion lemma … runs the proof of the next lemma"): the node is now pinned
    on the every-dimension insertion.
  - Item 6 cut from the proof of `thm:pencil-d-open-ear-three` the comparison with the `d = 3`
    proof, and with it the sentences on `d = 7` and on the coverage needing the step only at
    `d = 4`. Decision 8, item 7, wants why `d + κ ≤ 6` back in three sentences, with what is not
    known. `pencil-theorem.tex` section 8 still has the `d = 7` sentence.
  - Two mentions of `4 ≤ d ≤ 6`, true but narrower than the theorem now: the proof of
    `thm:pencil-d-coverage`, and `pencil-theorem.tex` section 8, which adds that at `d = 3` the
    step's "argument on `ρ` is different". The Lean now runs one argument.
- **(e) Removed or changed nodes to carry into the node table**: `thm:pencil-lifted-closed-ear`,
  `rem:pencil-lifted-ear-class`, `lem:pencil-join-independence-open`, `lem:pencil-plane-lines`,
  `lem:pencil-bilinear`, `lem:pencil-two-stars` are gone; `lem:pencil-insertion` is repinned;
  `lem:pencil-ear-data-open` has one pin; `lem:pencil-three-points` keeps its pin. The count `(⋆)`
  is defined in the lead-in of `sec:main-component-short` and cited at five places.
- **(f) For the PI's next stop** (design doc §6, S18 and S19): a lemma that packages the standing
  hypotheses from simplicity and two-edge-connectivity, built inline four times (the open entry
  of `notes/FRICTION.md` from item 15); and the two contraction corollaries
  `cor:pencil-lifted-contract-rigid` and `cor:pencil-d-contract-rigid`, which still ask the
  standing hypotheses beside two-edge-connectivity.
- **(g) Reference docs that name deleted declarations**: seven worked cases of `TACTICS-QUIRKS.md`
  and three entries of `notes/FRICTION.md` name `Graph.exists_earBase_splitOff`,
  `Graph.HasLiftedRank.of_openEar_splitOff`, `exists_insertion_of_star_sup_star`,
  `exists_insertion_four`, `klein_liftPlane`, `Graph.HasLiftedRank.of_cycle_of_certificate`,
  `Graph.HasLiftedRank.of_openEar_of_cert` or `eval_joinPicturePoly`. They are history and keep
  the names the declarations had (45b's rule, commit `21abd4b9`); the close changed none.

## Decisions made during this phase

- **The open.** One commit per merge; the cycle and the long chain together, the four-body step
  apart; the delete lists banked with `slice8_lean_graph.py dead --keep`.
- **Item 1.** The open's list of mentions of the closed-ear step was an undercount. A
  deletion's mentions are found by `grep` at the deletion, not listed in advance.
- **Item 5.** The `d = 3` sentence of `thm:pencil-d-open-ear-three` argues by `κ ≤ 3`, as the
  witness does, and not by the wording the open proposed.
- **Item 6.** Grep a label or a symbol such as `(⋆)` before cutting the paragraph that defines it.
- **Item 15.** The edit was contained, so the Lean follows the node (decision 6).
