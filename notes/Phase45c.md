# Phase 45c — MERGE: the approved Lean merges of the rebuild (work log)

**Status:** in progress, opened 2026-11-18; the third sub-phase of Phase 45 (PENCIL-READ). Runs
without the PI. Seventeen items, one commit each; items 1 to 7 landed. Next: item 8, the pairing
proof of the three-body step deleted. Plan and the PI's words: `notes/Phase45-design.md` §1, §9.1, §9.2.

## Current state

**Next concrete step: item 8 of the checklist.** Items 1 (the deletion of
`Graph.HasLiftedRank.of_closedEar` with its node `thm:pencil-lifted-closed-ear`), 2 (the cycle and
the long chain as derivations), 3 (their helpers deleted) and 4 (the four-body step as a
derivation, `Graph.HasLiftedRank.of_openEar_four` at the end of `Gr/Short.lean`) and 5 (the range of
`Gr/ShortThree.lean` widened to `1 ≤ m ≤ 4`; the caller `Gr/Coverage.lean` passes `by norm_num`; the blueprint
node `thm:pencil-d-open-ear-three` reads `3 ≤ d ≤ 6`, with a paragraph for `d = 3`: the planes are
three-dimensional in `K⁴`, so `κ ≤ 3`; the other two mentions of `4 ≤ d ≤ 6` are true as written and stay) and 6 (the three-body step as a
derivation, `Graph.HasLiftedRank.of_openEar_three` at the end of `Gr/ShortThree.lean`) and 7 (the shared
factoring of the short steps deleted; `MC/Short.lean` now holds only `induce_splitOff_ear`) have landed. MERGE makes the Lean
changes the PI approved at 45b's close (design doc §9.1, decisions 1, 2, 5 and 6): the `d = 3`
steps and lemmas that have a compiled derivation from their every-dimension forms become those
derivations, the three-body chain step is widened to `3 ≤ d ≤ 6`, and the Lean this leaves with
neither a caller nor a node is deleted, the explicit `d = 3` polygons excepted. No main result's
statement changes.

**MERGE has no red node.** Every node it touches is green before and after: each commit changes
Lean and moves the pins and nodes it must. So the checklist below stands in place of a red-node
gate, and the consistency read of a phase open was made on the banked witnesses and on the nodes
each item names.

**The five banked witnesses compile at HEAD `3ac7afac`** (the open; `lake lean <file>` against the
built tree, one at a time, foreground). No file under `CombinatorialRigidity/` or `blueprint/`
changed between `237b4d4e`, where they were banked, and the open.

| Witness (`notes/pencil-read/rebuild/`) | Result | For |
|---|---|---|
| `slice7-witness.lean` | 0 errors, 1 warning (a line over 100 characters, line 44) | items 2, 4 |
| `slice7-three-at-one.lean` | 0 errors, 0 warnings | item 6's earlier form; not transcribed |
| `slice8-witness.lean` | 0 errors, 0 warnings | items 12, 13, 14, 16 |
| `slice8-three-from-one.lean` | 0 errors, 0 warnings | items 5, 6 |
| `slice8-planes-meet-le.lean` | 0 errors, 0 warnings | none: S12 was not adopted |

## Architectural choices made up front

- **A merge transcribes its witness.** A merge that needs more than its witness (a new lemma, a
  changed statement the witness does not have, a proof that fails where the witness compiled) is
  a **blocker for the PI**: stop, return BLOCKED, change nothing.
- **A derived `d = 3` theorem keeps its name, its statement and its pin**; its call sites do not
  change. The old proof is deleted in the same commit (one name, one declaration). Where the
  `Grade/` file of the every-dimension form imports the theorem's own file (items 2, 4, 6, 13),
  the derivation goes at the end of that `Grade/` file, under a heading for the case `d = 3`;
  where it does not (items 12, 14), it stays in place. Its docstring names its node and says it
  is that form at one height.
- **The blueprint moves the least that keeps the gates green** (design doc §9.2); merging nodes,
  restating them and renaming labels are RESTRUCTURE's. Four rules follow.
  - **B1.** A derived chain step (items 2, 4, 6) keeps its node, label, statement, pin and
    `\leanok`. Its proof becomes one sentence, that it is the every-dimension step at one height,
    with `\uses` of that node alone. This is forced: the helper nodes the old proof used lose
    their Lean in items 3 and 7 to 9. Each every-dimension proof stands on its own (read at the
    open; its last paragraph compares it with the `d = 3` proof and is no part of the argument).
  - **B2.** In the same commit no surviving sentence describes the removed proof. `grep` the three
    chapters and `pencil-theorem.tex` for the derived node's label; where a sentence speaks of
    its *proof* (the every-dimension proof's closing "At `d = 3` this is …. There the dimension
    enters in …" keeps its first sentence only), cut or reword that sentence. Sentences that cite
    the statement stay.
  - **B3.** Items 12 to 14 change no blueprint text: no node loses a pin there, and the node pairs
    are RESTRUCTURE's to merge. Their `d = 3` proofs then tell an argument the Lean no longer
    runs; the Lean docstring says so, and the close hands RESTRUCTURE the list.
  - **B4.** A node that loses a pin: the name leaves its `\lean{...}`. If the statement then
    claims something no pin proves, that sentence goes with it. A node left with no pin is
    removed, and every `\uses` and `\cref` of it is re-aimed at the node the item names, or cut
    with its clause. No label is renamed.
- **The delete lists are banked, not recomputed.** `notes/pencil-read/rebuild/merge-dead-lists.txt`
  is `slice8_lean_graph.py dead` at the open, with the four polygon certificates kept by the
  script's new `--keep`. Once a step is a derivation its old helpers have no user at all, and the
  command leaves such declarations out; so the lists are those of the open. Before deleting, a
  builder runs `slice8_lean_graph.py users <name>` on each name and stops if one has a use outside
  the item's list. Line spans in the file are the open's and move; the names do not.
- **A deletion is complete when no deleted name survives as a live reference**
  (`CombinatorialRigidity/CLAUDE.md` *Forward-mode slices*, a deletion): `grep` the repository for
  each name, and repoint or remove every docstring and module-header line in the same commit.
  Closed phases' notes, the banked reports and the witnesses keep the old names, as history.
- **Kept, and on no delete list** (decision 5): the three exposition nodes whose pins are dead,
  with their Lean, `lem:pencil-flat-split`, `lem:pencil-d-condition-linear` and
  `lem:pencil-lifted-two-hubs-obstruction`; and the transport half of
  `lem:pencil-d-lift-realization` (`liftTransport_mem_baseLiftSpace_iff`,
  `finrank_liftNormal_transport`, with `liftTransport`, `liftAut`, `liftAut_liftVec`). No name of
  theirs is in `merge-dead-lists.txt` (checked at the open). Marking that node as used by no
  later proof is a change of its text, and RESTRUCTURE's.
- **Gates, every item**: a full `lake build`, warning-clean, and `lake lint`
  (`CombinatorialRigidity/CLAUDE.md`); `blueprint/verify.sh` and `blueprint/lint.sh`;
  `python3 scripts/check-docstring-labels.py`, diffed against the parent's report, on any moved
  pin; `python3 notes/check-phase-note.py`. One `lake build` at a time, in the foreground.
- **Out of scope**: any label, file or directory rename; merging or moving a node; the new
  chapter's prose beyond a cut `\cref`; a `d = 3` proof with no banked witness (the sixteen rows
  of decision 1 compared by statement only); S12 (the equality of planes-meet stays).

## Lemma checklist

One commit each, in this order. Paths are under
`CombinatorialRigidity/Molecular/Molecule/Pencil/`; `MC/` is `MainComponent/`, `Gr/` is `Grade/`;
`main-component.tex`, `pencil-d.tex` and `pencil-theorem.tex` are in `blueprint/src/chapter/`.
"Block X" is a block of `merge-dead-lists.txt`.

**Why this order.** Item 1 first: it is a leaf, and `of_closedEar` calls `of_cycle` in the file
that `of_cycle` leaves in item 2. A derivation comes before the deletion of what it orphans.
Item 5 before 6: the range, then the case. Items 7 to 9 after both 4 and 6: the factoring the
four-body and three-body steps share (`Graph.exists_earBase_splitOff`,
`Graph.HasLiftedRank.of_openEar_splitOff`, the insertion) has no user only once both are
derivations. Item 13 after 3, 7 and 12: of the callers of `Graph.hasLiftedRank_of_exists` that do
not yet import `Gr/Witness.lean`, three are deleted by then, and `MC/Cut.lean` alone gains the
import (slice 8 priced four). Items 10, 11 and 14 to 16 are independent and come last.

**The cycle, long-chain and four-body derivations are two commits, not one or three.** Slice 8
measured them together because their deletions overlap. As derivations they are three independent
examples of `slice7-witness.lean`. The cycle and the long chain go together (item 2): one file
pair (`MC/Chain.lean` to `Gr/Chain.lean`), one new import, adjacent nodes, and the helper nodes
they share (`lem:pencil-join-independence-open`, the polygons). The four-body step is its own
commit (item 4): another file pair (`MC/Short.lean` to `Gr/Short.lean`), and what it shares is
with the three-body step, whose range must be widened first.

- [x] **1. The closed-ear step deleted** (decision 5 (a); S16 in part). *Delete*:
  `Graph.HasLiftedRank.of_closedEar` (`MC/Chain.lean`, 109 lines; no caller). *Keep*: everything
  else in the file. *Blueprint*: the node `thm:pencil-lifted-closed-ear` and its proof go
  (`main-component.tex`; no `\uses` and no `\cref` reaches it). *Docstrings*: the module header
  of `MC/Chain.lean` and `MC/GoodEar.lean` (one mention each). No witness is needed. *Landed*, with
  more than that: the other live mentions in `MC/Chain.lean` (the section header and the
  *Main results* entry), `MC/Cut.lean` (two docstrings), `MC/Ear.lean` (two) were reworded; the
  chapter's lead-in and route sentences on the closed ear were cut, and the remark
  `rem:pencil-lifted-ear-class` (uncited, judged `drop` in slice 9, and false without the node)
  was deleted with it. `pathVertex_shift` (`MC/Cut.lean`), left with
  neither a caller nor a node, went in a coordinator follow-up (decision 5 (a)).
- [x] **2. S7, the cycle and the long chain as derivations** (`slice7-witness.lean`, its second
  and third examples). *Lean*: `Graph.HasLiftedRank.of_cycle` and `Graph.HasLiftedRank.of_openEar`
  leave `MC/Chain.lean` and are restated at the end of `Gr/Chain.lean`, each with its hypotheses
  unchanged and the witness's proof (`Graph.hasLiftedRankGrade_one_iff` around
  `Graph.HasLiftedRankGrade.of_cycle (m := 1)` and `.of_openEar (m := 1)`). `MC/Coverage.lean`
  gains `import … Grade.Chain` (no cycle: the import walk at the open). The witness's one long
  line is wrapped. *Blueprint*: B1 and B2 at `thm:pencil-lifted-cycle` (case of
  `thm:pencil-d-cycle`) and `thm:pencil-lifted-open-ear` (case of `thm:pencil-d-open-ear-long`).
  Known sentences on the removed proofs: the closing paragraphs of both every-dimension proofs,
  of `lem:pencil-d-polygon-collapse` and of `lem:pencil-d-polygon-normal`. *Keep*: both pins; the
  helpers of the old proofs, until item 3. *Landed*: `Grade/Chain.lean` keeps its import of
  `MC/Chain.lean` (it uses `closedNbhd_cycle_subset`), so `MC/Coverage.lean` has both imports. The
  witness's line is wrapped by no change: the `by simp [screwDim, Nat.choose]; omega` fits. Beyond
  the known sentences, B2 also cut the lead-in paragraphs of `sec:main-component-chain` that told
  the old proofs' scheme (heights, hexagon, cycle), the cycle clause of the introduction to the
  steps (`main-component.tex`), the `d = 3` paragraph of `lem:pencil-d-polygon-normal`'s and
  `-collapse`'s proofs and the scheme clause of `sec:pencil-d-long`'s opening. Docstrings in
  `MC/Chain.lean` (header rewritten: it keeps `closedNbhd_cycle_subset` and
  `of_cycle_of_certificate`), `MC/Ear.lean` (the ear-edge helpers, `of_openEar_of_cert`),
  `MC/Cut.lean`, `MC/Coverage.lean` and `Grade/Chain.lean` were reworded.
- [x] **3. The helpers of the cycle and the long chain deleted** (decision 5 (a); block C less its
  two roots). *Delete*, 13 declarations: `Graph.HasLiftedRank.of_cycle_of_certificate`
  (`MC/Chain.lean`); `ear_isLink_mid`, `certPicture`, `certHeights`,
  `pencilConfigPoint_certPicture`, `pencilConfigPoint_cert`,
  `Graph.HasLiftedRank.of_openEar_of_cert` (`MC/Ear.lean`); `joinPicturePoly`,
  `eval_joinPicturePoly`, `joinHeightPoly`, `eval_joinHeightPoly`,
  `exists_mvPolynomial_linearIndependent_pointJoin_picture` and `…_heights` (`MC/Flat.lean`; the
  last two pinned). ***Keep*** (decision 5): the four pins of
  `lem:pencil-chain-span-certificates`, `linearIndependent_pointJoin_certTriangle`, `…Square`,
  `…Pentagon`, `…Hexagon`, and what they use: `linearIndependent_flat_triangle`, `…_square`,
  `…_pentagon`, `…_hexagon`, `certPt` (`MC/Ear.lean`) and `linearIndependent_pointJoin_of_flat`
  (`MC/Flat.lean`, a pin of `lem:pencil-join-flat`, which keeps all four of its pins): 10
  declarations, 222 lines, the difference of blocks B and A. Also `closedNbhd_cycle_subset`
  (`MC/Chain.lean`, used by `Gr/Chain.lean`). *Blueprint* (B4): `lem:pencil-join-independence-open`
  loses both pins and is removed; its one remaining `\cref`, in the text after `def:open-ear`,
  is re-aimed at `lem:pencil-d-join-independence-open`. `lem:pencil-chain-span-certificates`
  stays as it is, node, pins and proof. *Landed* as listed, no extra deletion (every other
  declaration of the three files has a caller outside the list; checked with `users`). Docstrings:
  `MC/Chain.lean`'s header now says what the file holds (`closedNbhd_cycle_subset`); `MC/Ear.lean`'s
  header (the `of_openEar_of_cert` sentence, *Main definitions*' `certPicture`, the *Main results*
  entry) and `MC/Flat.lean`'s (three mentions of the node, the two pins, `joinPicturePoly` and
  `joinHeightPoly`; the section header now reads "The flat coordinates of a join"). The blueprint
  node was already free of `\cref`s; its "next four lemmas" lead-in reads three. *For RESTRUCTURE*:
  `lem:pencil-three-points` keeps its pin and its users; no other node of the section lost a pin.
- [x] **4. S7, the four-body step as a derivation** (`slice7-witness.lean`, its first example).
  *Lean*: `Graph.HasLiftedRank.of_openEar_four` leaves `MC/Short.lean` and is restated at the end
  of `Gr/Short.lean` with the witness's proof (`Graph.HasLiftedRankGrade.of_openEar_four
  (n := 0)`). `MC/Coverage.lean` gains `import … Grade.Short`. *Blueprint*: B1 and B2 at
  `thm:pencil-lifted-open-ear-four` (case `m = 1`, four interior bodies, of
  `thm:pencil-d-open-ear-four`). Known sentences on the removed proof: the closing paragraphs of
  `thm:pencil-d-open-ear-four`, `lem:pencil-d-insertion` and `lem:pencil-d-stars-four`. *Keep*:
  the pin; the helpers, until items 7 and 9. *Landed* as planned; `MC/Coverage.lean` keeps its
  other imports. Beyond the known sentences, B2 also cut the `k = 4` tetrahedron sentence of the
  subsection lead-in of `sec:main-component-short` and the ear-data lead-in's mention of four
  bodies, and the three-body proof's "as in the four-body step" now points at
  `thm:pencil-d-open-ear-four` (item 6 replaces that proof). Helpers on the delete lists (blocks
  A and B) keep their "step of `thm:pencil-lifted-open-ear-four`" docstrings; the live ones
  (`induce_splitOff_ear`, `ear_isLink_first/last`, the hinge-span lemmas, `pathEdge_injective`,
  `RecordsLinks.update_splitOff`) lost the four-body mention. Headers of `MC/Short.lean`,
  `MC/Ear.lean`, `MC/Coverage.lean` and `Gr/Short.lean` reworded.
- [x] **5. S8, the range of the three-body step widened to `1 ≤ m ≤ 4`**
  (`slice8-three-from-one.lean`, its two theorems; `diff` them against `Gr/ShortThree.lean`).
  *Lean*, three edits in `Gr/ShortThree.lean`: in
  `exists_mvPolynomial_earDataGrade_starsCond_three` the hypothesis `hm : 2 ≤ m` moves into the
  first alternative of `hρκ`; `Graph.HasLiftedRankGrade.of_openEar_three` asks `1 ≤ m`; at `m = 1`
  its `hρκ` is the second alternative (the seven-line branch). The one caller,
  `Gr/Coverage.lean`, passes `2 ≤ m` as `le_rfl` and needs `1 ≤ 2` in its place. *Blueprint*, a
  changed statement: `thm:pencil-d-open-ear-three` reads `3 ≤ d ≤ 6`, and its proof gains the
  sentence that at `d = 3` two three-dimensional subspaces of `K⁴` meet in dimension at least
  two, so `d + κ ≤ 6` for every `ρ`. The two other mentions of `4 ≤ d ≤ 6` (the proof of
  `thm:pencil-d-coverage`; `pencil-theorem.tex`, section 8) stay true and stay: RESTRUCTURE's.
- [x] **6. S8, the three-body step as a derivation** (`slice8-three-from-one.lean`, its closing
  example). *Lean*: `Graph.HasLiftedRank.of_openEar_three` leaves `MC/Short.lean` and is restated
  at the end of `Gr/ShortThree.lean` (`Graph.HasLiftedRankGrade.of_openEar_three (m := 1)`).
  `MC/Coverage.lean` imports `Grade.ShortThree`. *Blueprint*: B1 and B2 at
  `thm:pencil-lifted-open-ear-three` (case of `thm:pencil-d-open-ear-three`); the closing
  paragraph of that proof describes the pairing proof and is cut to its first sentence. What the
  new chapter says of the pairing proof (decision 2) is RESTRUCTURE's. *Keep*: the pin; the
  helpers, until items 7 to 9. *Landed* as planned. B1 replaced the whole proof (its `\uses` is
  `thm:pencil-d-open-ear-three` alone); the closing paragraph of that node's proof is cut to its first
  sentence; B2 also rewrote the lead-in of `sec:main-component-short` (it now says the steps at three
  and four are the case `d = 3` of the every-dimension nodes) and the section lead-in of
  `sec:pencil-d-short`, and tightened item 5's sentence on `d = 3` (`lem:pencil-d-stars-three`
  gives the condition whatever `r` is). Live helpers lost the three-body mention (`induce_splitOff_ear`
  re-aimed at the every-dimension nodes, `ear_isLink_first/last` likewise, the hinge-span lemmas,
  `pathEdge_injective`, `RecordsLinks.update_splitOff`); the helpers on the delete lists keep theirs.
  Headers of `MC/Short.lean`, `MC/Ear.lean`, `MC/EarGen.lean`, `MC/Coverage.lean` and
  `Gr/ShortThree.lean` reworded; the comment `(slice 7, finding 2)` is gone.
  *Coordinator follow-up to item 6*: its B2 cut the count `(⋆)` from the lead-in of
  `sec:main-component-short`, which `sec:main-component-orbit`, `sec:pencil-d-short` and
  `MC/Orbit.lean` cite; the count is restored there (B2 cuts sentences on a removed *proof*, not a
  display that other sections cite: grep a label or `(⋆)` before cutting its paragraph).
- [x] **7. The shared factoring of the short steps deleted** (decision 5 (a); block D's entries in
  `MC/Short.lean` and `MC/EarGen.lean`). *Delete*, 8 declarations: `splitOff_ear_four`,
  `splitOff_ear_three`, `linearIndependent_tetra_witness`, `Graph.exists_earBase_splitOff`,
  `Graph.HasLiftedRank.of_openEar_splitOff` (`MC/Short.lean`); `earConfig_of_mem_X`,
  `earConfig_congr`, `exists_mvPolynomial_le_finrank_ofNormals_bind` (`MC/EarGen.lean`; the last
  pinned). *Keep*: `induce_splitOff_ear` and whatever else of `MC/Short.lean` the script does not
  list (it is used by `Gr/Short.lean`, `Gr/ShortThree.lean`, `MC/Orbit.lean`);
  `exists_mvPolynomial_le_finrank_sup_span_pointJoin`. Which files remain is RESTRUCTURE's.
  *Blueprint* (B4): `lem:pencil-ear-data-open` loses the first of its two pins; its first claim
  (the rank bound along a parametrization) and the proof's sentence for it go, and the proof of
  `lem:pencil-d-ear-data-open` says that part (2) is that lemma at `d = 3`. If
  `thm:pencil-lifted-open-ear-two-orbit` cites the claim that goes, it cites
  `lem:pencil-d-ear-data-open` (1) instead. *Landed* as listed, no extra deletion (`users` found no
  use outside the list; `dead` with the keeps adds nothing). The node's statement now has only the
  span bound, so the two-orbit proof's `\cref` (which asks for the span bound) stands and is not
  re-aimed; the proof of `lem:pencil-d-ear-data-open` reads "At `d = 3`, part (2) is ...". Docstrings:
  headers of `MC/Short.lean` (now "Splitting off an interior body of an open ear") and
  `MC/EarGen.lean`; `Gr/Short.lean` (header, `splitOff_ear_succAbove`, the base-data and the
  factoring lemmas) no longer compare with the deleted `d = 3` forms. *For RESTRUCTURE*:
  `MC/Short.lean` holds one lemma.
- [ ] **8. The pairing proof of the three-body step deleted** (decisions 2 and 5 (a); block E's
  entries in `MC/Lines.lean`). *Delete*, 16 declarations: `kleinLin_comm`, `klein_pointJoin_same`,
  `star_sup_star_le_ker_klein`, `five_le_finrank_star_sup_star`, `eq_top_of_star_sup_star_le`,
  `planarProj_liftPlane`, `planeLines`, `mem_planeLines`, `finrank_planeLines_le`,
  `pointJoin_liftPlane_mem_planeLines`, `klein_liftPlane`, `finrank_sup_le_three_of_klein`,
  `kleinLin_pointJoin_liftPlane`, `exists_klein_liftPlane_affine_ne_zero`,
  `not_star_sup_star_le_of_klein`, `exists_insertion_three` (seven pinned). *Keep*: `star`, the
  pairing `klein` and its lemmas that the script does not list (`def:pencil-line-pairing`,
  `lem:pencil-line-pairing-join` and `lem:pencil-tetrahedron` keep their users, the one- and
  two-body steps); the insertion lemmas, until item 9. *Blueprint* (B4): `lem:pencil-plane-lines`
  (3 of 3 pins) and `lem:pencil-bilinear` (2 of 2) are removed; `lem:pencil-two-stars` loses 2 of
  3 and keeps only the definition `star`, so it is removed too and `star` goes unpinned. Their
  `\uses` in the proof of `lem:pencil-d-two-stars` goes; their `\cref`s (the introductions of
  `sec:main-component-short` and `sec:pencil-d-short`, the closing paragraph of
  `lem:pencil-d-two-stars`, two in `pencil-theorem.tex` section 6) are cut with their clause, or
  re-aimed at `lem:pencil-d-two-stars` where the sentence is about the two stars.
- [ ] **9. The `d = 3` insertion deleted, its node repinned** (decision 5 (a); the rest of block
  D). *Delete*, 6 declarations: `pointJoin_mem_star`, `exists_notMem_pointJoin_of_not_star_le`,
  `exists_insertion_gain`, `exists_insertion_of_star_sup_star`, `exists_insertion_four`
  (`MC/Lines.lean`); `pointJoin_add_smul_self_right` (`MC/Flat.lean`). *Blueprint*:
  `lem:pencil-insertion` is **kept and repinned** on `exists_insertion_gain_grade`
  (`Gr/Stars.lean`, unpinned today; it is the node's statement in `⋀²K^{d+1}` with `R` for
  `ρ + span F`, and its docstring says it runs this node's proof). The node cannot go:
  the proof of `lem:pencil-d-insertion` is told through its proof. The builder reads the Lean
  statement against the node's first; if it is not the node's statement at `d = 3`, then
  `exists_insertion_gain` and its pin stay, and the note says so for RESTRUCTURE.
- [ ] **10. S10, the separate distinctness argument** (decision 5 (c); block F). *Delete*:
  `polygonCollapseEdge_injective` (`Gr/Polygon.lean`, 10 lines; no caller). *Keep*: the node
  `lem:pencil-d-polygon-collapse`, its six other pins, and "distinct" in both parts of its
  statement. *Blueprint*: the pin leaves the list; in the proof the two sentences "The edges are
  distinct, as …" become one, that the edges are distinct because their joins are linearly
  independent. *Docstrings*: one mention in `Gr/Polygon.lean`.
- [ ] **11. S9, the unused part of the two-stars lemma** (decision 5 (c); block F). *Delete*:
  `dualMap_exteriorPower_map_mkQ_injective` (`Gr/Stars.lean`, 6 lines; no caller). *Blueprint*,
  at `lem:pencil-d-two-stars`: the pin leaves the list; the first sentence of part (3) and of
  its proof go; the paragraph on the pairing of `⋀²` with `⋀^{d−1}` in the text before the lemma
  and the proof's closing paragraph that reads part (2) through it go. ***Keep***: the first
  sentence of part (2) with its pin `dualAnnihilator_starGrade_sup_starGrade`; the second
  sentences of (2) and (3) with their pins. The radical bound as its own lemma is a new node,
  not a deletion: RESTRUCTURE's.
- [ ] **12. S13, the two flat corollaries as derivations** (`slice8-witness.lean`, lead 3). *Lean*,
  `MC/FlatRank.lean`, no import change, no caller change:
  `Graph.finrank_liftingSpace_eq_three_add_deficiency_three_iff` is
  `Graph.finrank_liftingSpace_eq_three_add_deficiency_iff` at `n = 3`, and
  `Graph.hasLiftedRank_of_finrank_liftingSpace_le` is
  `Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le` at one height. *Blueprint*: none (B3).
- [ ] **13. S14, the one-witness lemma as a derivation** (`slice8-witness.lean`, lead 5). *Lean*:
  `Graph.hasLiftedRank_of_exists` leaves `MC/Carrier.lean` (63 lines of proof) for the end of
  `Gr/Witness.lean`, with the witness's eight lines. `MC/Cut.lean` gains `import … Grade.Witness`
  (no cycle: the import walk at the open); `MC/Orbit.lean` and `MC/ContractAdditive.lean` have it
  already. Both nodes that pin the name keep it. *Blueprint*: none (B3); here B1 would be wrong,
  as the proof of `lem:pencil-d-lifted-one-witness` is told through the `d = 3` proof.
  *Docstrings*: the header of `MC/Carrier.lean`, and the mentions in
  `CombinatorialRigidity/Mathlib/` (two files) if they name the file.
- [ ] **14. S15, the collineation and scale-and-shift lemmas as derivations**
  (`slice8-witness.lean`, its last two examples). *Lean*:
  `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv` stays in
  `MC/Configuration.lean` as the one term `…_linearEquiv_grade (k := 2)`, and
  `Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts` stays there with the witness's
  ten lines. The file gains `import … Grade.Carrier`, which brings `Grade.Collineation` (no
  cycle: `Gr/Carrier.lean` does not reach `MC/Configuration.lean`, the import walk at the open).
  `pointJoinFramework` and its lemmas stay, used or not: they are on no delete list.
  *Blueprint*: none (B3).
- [ ] **15. S11, the contraction theorem without connectivity and degree two, if contained**
  (decision 6). *Lean*: `Graph.HasLiftedRank.of_additiveContract` (`MC/ContractAdditive.lean`)
  takes `hG : G.SimpleConnectedTwoLeDegree` beside `htec : G.TwoEdgeConnected` and uses it for a
  body, for simplicity, and for `three_le_ncard_closedNbhd` (once directly, once through
  `Graph.three_le_ncard_closedNbhd_rigidContract`). **Contained** means: `hG` is
  replaced by simplicity, the two other fields come from `htec` and `2 ≤ |W|`, `W ⊂ V(G)` by
  lemmas that exist or take at most twenty lines, and only this theorem, its every-dimension
  form `Graph.HasLiftedRankGrade.of_additiveContract` if it has the same shape, and their four
  call sites change. There is no witness; so if it is not contained the item is closed with no
  commit, and the note records what stood in the way, for RESTRUCTURE's node. If it lands, the
  nodes `thm:pencil-lifted-contract-additive` (and `thm:pencil-d-contract-additive`) drop the
  two hypotheses in the same commit.
- [ ] **16. The docstring lines of lead 1** (decision 6; `slice8-witness.lean`, lead 1). In
  `MC/Flat.lean`, one line on each of `planarProj`, `flatPiForm` and `flatPi` naming its twin:
  `gradePlanarProj` (itself `pictureProj m K`, `Gr/Configuration.lean`), `gradePiForm` and
  `gradePi` (`Gr/GluedEnds.lean`) at one height, `flatPi` through
  `ScrewSpace.equivExteriorPower K 2`. No merge.
- [ ] **17. The close of 45c.** *Close condition*: every item above landed, or closed with its
  reason in this note (only items 9 and 15 may close without their Lean change); the gates green
  at HEAD; the headline-axioms check (`PHASE-BOUNDARIES.md`, the harness) byte for byte the last
  run's, as no main result's statement or axioms may move; every pin of the keep lists still
  resolving. The close commit follows `PHASE-BOUNDARIES.md` for a sub-phase, records the Lean
  lines that went against slice 8's 2,270, and hands RESTRUCTURE: the nodes of B3, the files
  left nearly empty (`MC/Chain.lean`, `MC/Short.lean`, `MC/Lines.lean`), the radical bound, the
  mark on `lem:pencil-d-lift-realization`, and the new chapter's edits of design doc §9.3.

## Blockers / open questions

None at the open. Standing: a merge that needs more than its witness goes to the PI. Measured at
the open: blocks A and B of `merge-dead-lists.txt` are 48 declarations and 2,248 lines with the
polygons kept, 58 and 2,470 without; the five roots among them (759 lines) come back as
derivations of a few lines each.

## Hand-off / next phase

**Next: item 8**, one commit (the pairing proof of the three-body step deleted). Then the items in order; each is
one commit and one sitting, and its entry names its files, its witness and its pins.

After the close (item 17): the open of RESTRUCTURE, design doc §9.3.
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended and names `notes/Phase45b.md`;
the row is the PI's to flip.

## Decisions made during this phase

- **The open (2026-11-18).** One commit per merge, in the order above; the cycle and the long
  chain together, the four-body step apart. The blueprint rules B1 to B4. The delete lists banked
  from the open, with `slice8_lean_graph.py dead --keep`. Of decision 5 (c), the radical bound as
  its own lemma is left to RESTRUCTURE, being a new node and not a deletion; so is the mark on
  `lem:pencil-d-lift-realization`.
