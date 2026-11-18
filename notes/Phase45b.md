# Phase 45b — GROUNDWORK: the rebuild's mechanical part (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the second sub-phase of Phase 45
(PENCIL-READ) and the first of the rebuild. Runs without the PI until its close. Slices 1a to 9
have landed. Next: slice 10, the close, a stop with the PI. Plan, the PI's words and the rename
table: `notes/Phase45-design.md` §1, §8.

## Current state

**Next concrete step: slice 10 (Lemma checklist), the close of 45b, a stop with the PI.** Package C is complete. Slice 9 has landed (`notes/pencil-read/rebuild/slice9-node-table.md`; its script `slice9_node_table.py`, the judgments `slice9-judgments.md` and the raw output beside it): all 262 environments of the three chapters, each with its twin, its users, where the new chapter tells it and a proposed fate; 219 survive if the PI answers no to its Q1 and Q2, 187 if yes to both; one merged order against the new chapter's sections; six questions for the PI (Q1 the policy behind S7, Q2 S8, Q3 plumbing out of the blueprint, Q4 the partition lemmas to the deficiency chapter, Q5 dead pins kept as exposition, Q6 two new nodes). Slice 8 (`slice8-s2-duplications.md`): the range `4 ≤ d ≤ 6` costs nothing; of the seven leads 1, 3, 5 hold, 2 was done, 4 holds in part, 6 and 7 do not; S7 and S8 together delete about 1750 to 2270 Lean lines. Slice 7 (`slice7-short-long-contract.md`): no error, the contraction told with points confirmed. Packages A and B landed in slices 1a to 6 (the renames, the labels, the two general rank facts, the identity, `lem:pencil-lifted-lose-nothing`, the three corrections). The rebuild is split (the PI, design doc §1): 45b does what needs no decision of the PI,
and **RESTRUCTURE**, the three chapters put in one order, is scoped with the PI at 45b's close
from 45b's inventory. 45b has three packages: **A**, the coined names out of the Lean and the
labels, by a table the PI approved at the open; **B**, the changes the PI agreed at 45a's close;
**C**, a read-only inventory of the three chapters.

## Architectural choices made up front

- **The rename table is fixed** (design doc §8.2, approved by the PI). A name the table does not
  list is not renamed; a collision or a name that reads badly once applied is a blocker for the
  PI, not a builder's choice. Local hypothesis names (`hx0`) follow at the builder's discretion.
- **A rename changes no proof and no statement.** Each rename commit moves the `\lean{...}` pins,
  the Lean docstrings and `Nonvacuity.lean`'s witnesses with it, and is green on `lake build`,
  `blueprint/verify.sh` and `blueprint/lint.sh`.
- **Labels are renamed by a committed script** (`notes/scripts/`), which first checks that no new
  label collides with an existing one.
- **Prose terms do not change in 45b.** "Attains", "standing hypotheses" and "conditioned pair"
  stay in the three chapters' text until RESTRUCTURE rewrites it. 45b keeps the new chapter's
  dictionary (`sec:pencil-theorem-sources`) in step with the labels.
- **File, directory and section-label names wait for RESTRUCTURE** (`MainComponent/`,
  `Motive.lean`, `Pair.lean`, `sec:main-component-*`), which decides what the files are.
- **Package B's Lean changes are the PI's** (design doc §1, 45a's close), not the phase's own
  initiative. Package C changes no chapter and no Lean; a simplification it finds goes to design
  doc §6 and to the PI at the close.
- **One `lake build` at a time**: the Lean slices run in sequence.

## Lemma checklist

One commit each unless said. Order: A, then B, then C; C's slices are read-only and independent
of A and B except by name.

**A. Renames** (design doc §8.2)
- [x] **1a–1c.** The Lean names (`Graph.X0Attains` → `Graph.HasLiftedRank`, `Graph.IsX0Graph` →
  `Graph.SimpleConnectedTwoLeDegree`, `PencilPair` → `PencilClaims`, and the rest of the table).
- [x] **2.** The labels (`pencil-x0-` → `pencil-lifted-`, and those the table reads by meaning).

**B. The changes agreed at 45a's close** (design doc §5.17, *For REBUILD*, by item)
- [x] **3a, 3b.** `lem:block-rank-contract` for every body-hinge framework;
  `lem:deficiency-cut-vertex` with loops allowed; nodes and Lean (item 2).
- [x] **4.** The identity as the proof of `lem:deficiency-singleton-bound` (item 3; §6, S6).
- [x] **5.** `lem:pencil-lifted-lose-nothing`, node and Lean (item 5).
- [x] **6.** Blueprint only: items 6, 8 and 9 (`lem:deficiency-stable` moved; `pencil.tex` on
  KT Theorems 4.9 and 5.5; the fold of `ex:pencil-theta` argued).

**C. The inventory for RESTRUCTURE** (read-only; banked in `notes/pencil-read/rebuild/`)
- [x] **7.** `sec:pencil-d-short` and `sec:pencil-d-long` read whole, proofs included (45a never
  did); the contraction as the new chapter tells it with points, checked against
  `sec:main-component-contract` line by line (§5.17, P5). Report:
  `notes/pencil-read/rebuild/slice7-short-long-contract.md` (13 findings, then a table per node).
- [x] **8.** The S2 check (item 4) and the seven duplication leads of
  `notes/pencil-scenes/simplify-ii.md`, with slice 7's two, each verified or refuted and priced.
  Report: `notes/pencil-read/rebuild/slice8-s2-duplications.md` (16 findings, then the list for
  the PI); five banked Lean witnesses and `slice8_lean_graph.py` beside it.
- [x] **9.** The node table: every environment of the three chapters with its twin, its users and
  a proposed fate, against the new chapter's sections. Report:
  `notes/pencil-read/rebuild/slice9-node-table.md` (summary, the six questions, then the table,
  generated by `slice9_node_table.py` from `slice9-judgments.md`).
- [ ] **10. The close of 45b (a stop).** To the PI: what landed, the inventory, a proposed scope
  and split for RESTRUCTURE, the verified duplications, the node table's six questions, and the
  items of §5.17 that 45b does not touch (1, 7, 10, 11).

## Blockers / open questions

Labels that read badly after slice 2, carried to the close for the PI (renamed by the table's rule, not improved): `fmlnote:pencil-lifted-main-picture-open` and `lem:pencil-lifted-main-picture-open` (the node is now named `min-lifting-picture` in Lean and in `def:pencil-min-lifting-picture`); `cor:pencil-flat-lifted` beside `cor:pencil-flat-lifted-rank` (two corollaries one suffix apart); `lem:pencil-lifted-one-witness` beside `lem:pencil-d-lifted-one-witness`; `lem:pencil-d-lifted-rank-of-le`, `-distinct`, `-three` (the rule's `x0-attains` → `lifted-rank` puts the suffix after the rank); `rem:pencil-lifted-main-component` and `thm:pencil-lifted-theorem-s` (the "lifted" is redundant with the chapter). Also: the scope-pin counted 58 old labels; the list has 54 (44 with `x0` and ten read by meaning), all present at HEAD.

Slice 7 found no error in the text it read. Its findings for the close are the report's numbered
list; the simplifications among them are design doc §6, S7–S11. Slice 8's list for the PI is its
report's table; its new simplifications are design doc §6, S12–S16.

Not 45b's to decide, and carried to its close: the point names that change
between chapters (§5.17 item 1), the threshold `d + κ ≤ 6` (item 7), the rest of the three
introductions (item 10) and the open mathematical questions of design doc §7 (item 11).

## Hand-off / next phase

**Next: slice 10, the close of 45b, a stop with the PI** (checklist above). Its inputs are the
three reports of package C in `notes/pencil-read/rebuild/` (slices 7, 8, 9) and the blockers
below. The node table's six questions (its summary) are the decisions RESTRUCTURE's scope turns
on: Q1 and Q2 are S7 and S8 put as a policy, with slice 8's prices; Q3 to Q6 move no Lean. The
close proposes RESTRUCTURE's scope and split from the table's merged order (one rebuilt section per
new-chapter section 4 to 7, none for 8).

A session picking this up should know two things. The sub-phase has no red node at its open, so
the red-node gate of the phase open had nothing to read; slice 5 minted the only new node, now green. And
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended: the PI flips it if the driver is
to run 45b.

## Decisions made during this phase

- **Slices 7 to 9:** reports in `notes/pencil-read/rebuild/`; their Lean witnesses are banked beside
  them, each with its HEAD and command; counts from the committed source scan
  `slice8_lean_graph.py`, not a build. Slice 9's table is generated (`slice9_node_table.py table`
  joins `blueprint-deps.py`'s columns with `slice9-judgments.md`); edit the judgments, not the table.
- **Slices 5, 6:** `HasPencilPanelRealization.exists_liftedPicture` in point form, its node in
  `pencil-theorem.tex` (RESTRUCTURE may move it); `lem:deficiency-stable` after
  `lem:deficiency-antitone`; the fold of `ex:pencil-theta` argued by hand.
- **Slices 3a–4:** the two rank facts in general, proofs unchanged; slice 4 left the Lean as it
  was (the identity needs fibre sums that cost more than its 65 lines).
- **Slices 1a–2 (coordinator):** live surfaces follow a rename, history keeps the old names; the
  labels by `notes/scripts/labels/rename_pencil_labels.py`.

- **The open (2026-11-18).** The PI's words: design doc §1, verbatim. The rebuild is split;
  45b is GROUNDWORK, packages A, B and C; RESTRUCTURE gets its letter at its open. The rename
  table is design doc §8.2. Merging the Lean duplications is not in 45b: slice 8 verifies the
  leads and the PI sees the list first.
