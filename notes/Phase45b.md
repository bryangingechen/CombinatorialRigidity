# Phase 45b — GROUNDWORK: the rebuild's mechanical part (work log)

**Status:** closed 2026-11-18, the day it opened; the second sub-phase of Phase 45 (PENCIL-READ)
and the first of the rebuild. All ten slices landed. Its close, a stop with the PI, settled the
rest of the rebuild in ten decisions. MERGE opened after it as 45c (`notes/Phase45c.md`). Plan and the
PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**Closed. MERGE followed as 45c and closed the same day** (`notes/Phase45c.md`; design doc §9.2), the Lean changes the PI
approved, which ran without the PI; the next concrete step is in that note's hand-off. 45b did what needed no decision of the PI, in three packages:
**A**, the coined names out of the Lean and the labels, by a table the PI approved at the open
(slices 1a to 2); **B**, the changes the PI agreed at 45a's close (slices 3a to 6); **C**, a
read-only inventory of the three chapters (slices 7 to 9, reports in
`notes/pencil-read/rebuild/`). At the close (slice 10) the PI answered the node table's six
questions and four more, one at a time: a `d = 3` result is told as its every-dimension node's
case; the three-body chain step is one argument for `3 ≤ d ≤ 6`; plumbing leaves the blueprint;
the partition lemmas move to the deficiency chapter; Lean with neither a caller nor a node is
deleted, the explicit `d = 3` polygons excepted. The rest of the rebuild is two sub-phases,
**MERGE** then **RESTRUCTURE**, and two phases are queued behind Phase 45 (design doc §9).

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
- [x] **10. The close of 45b (a stop).** Ten decisions, the PI's words in design doc §1 and what
  follows from each in §9; `slice10_move_deps.py` checks the moves of the fourth.

## Blockers / open questions

None. The labels that read badly after slice 2 wait for RESTRUCTURE's one table of labels (design
doc §9.1, item 7); three of the nine go with their nodes. The scope-pin's count of 58 old labels
was a miscount: the list has 54, all present.

## Hand-off / next phase

**Done: MERGE opened as 45c and has closed** (`notes/Phase45c.md`, where the next step is), from design doc §9.2: a work log `notes/Phase45c.md`, the ROADMAP
row and §45, and a checklist of one commit per merge (S7; S8 with the range widened; S13 to S15;
the deletions; S11 if contained; the docstring lines). Its inputs are slice 8's report and the
five banked witnesses beside it. It has no red node: each commit changes Lean and moves the pins
and nodes it touches the least that keeps the gates green. Whether the cycle, long-chain and
four-body derivations are one commit or three is the open's to say; slice 8 measured them
together.

After MERGE, RESTRUCTURE (design doc §9.3), which opens with the PI's two stops already agreed.
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended: MERGE needs no decision of the
PI, and the PI flips the row if the driver is to run it.

## Decisions made during this phase

- **Slice 10, the close:** the PI's ten answers, design doc §1 (verbatim) and §9. Three depart
  from slice 9's table: `lem:pencil-chain-span-certificates` stays with its Lean; S9 is taken in
  part; the transport half of `lem:pencil-d-lift-realization` stays.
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
