# Phase 45b — GROUNDWORK: the rebuild's mechanical part (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the second sub-phase of Phase 45
(PENCIL-READ) and the first of the rebuild. Runs without the PI until its close. Next: slice 4,
the third of package B. Plan, the PI's words and the rename table: `notes/Phase45-design.md` §1, §8.

## Current state

**Next concrete step: slice 4 (Lemma checklist), the identity as the proof of `lem:deficiency-singleton-bound`; the Lean only if it shortens (package B, item 3 of design doc §5.17; §6 S6).** Slices 1a, 1b, 1c (the Lean renames), 2 (the labels: 54 renamed, no `x0` left in a label), 3a (`lem:block-rank-contract` for every body-hinge framework) and 3b (`lem:deficiency-cut-vertex`, loops allowed) have landed. The rebuild is split (the PI, design doc §1): 45b does what needs no decision of the PI,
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
- [x] **1a.** `Graph.X0Attains` → `Graph.HasLiftedRank`, `Graph.X0AttainsGrade` →
  `Graph.HasLiftedRankGrade`, `LiftAttains` → `HasNondegLiftRank`, with their dependent lemma
  names.
- [x] **1b.** `Graph.IsX0Graph` → `Graph.SimpleConnectedTwoLeDegree`, `Graph.X0Reduces` →
  `Graph.StepApplies`, `Graph.X0Below` → `Graph.FewerBodies`, `Graph.IsMainPicture` →
  `Graph.IsMinLiftingPicture`.
- [x] **1c.** `HasGenericPencilRealization` and its graded form → `HasNondeg…`; `PencilPair` →
  `PencilClaims`; `Graph.graded_pencil_conditioned_pair` → `Graph.graded_pencil_claims`, with
  the two witnesses of `Nonvacuity.lean` and any mention in `formalization.yaml`.
- [x] **2.** The labels: `pencil-x0-` → `pencil-lifted-` and the labels the table reads by
  meaning, in the chapters, the Lean docstrings and the dictionary of the new chapter.

**B. The changes agreed at 45a's close** (design doc §5.17, *For REBUILD*, by item)
- [x] **3a.** `lem:block-rank-contract` for every body-hinge framework, node and Lean (item 2).
- [x] **3b.** `lem:deficiency-cut-vertex` with loops allowed, node and Lean (item 2).
- [ ] **4.** The identity as the proof of `lem:deficiency-singleton-bound`; the Lean only if it
  shortens (item 3; design doc §6, S6).
- [ ] **5.** "Lifted pictures lose nothing": a node beside the remark of the new chapter's
  section 4, red first, then its Lean proof (item 5). Size not known: the PI's estimate is
  "quick"; if the first attempt shows otherwise, the node stays red and goes to the close.
- [ ] **6.** Blueprint only: `lem:deficiency-stable` moved to the deficiency chapter (item 6);
  `pencil.tex`'s "outer induction of KT Theorem 4.9" made to agree with the new chapter's
  section 9 (item 8); the rank of the fold argued in `ex:pencil-theta` (item 9, §5.6).

**C. The inventory for RESTRUCTURE** (read-only; banked in `notes/pencil-read/rebuild/`)
- [ ] **7.** `sec:pencil-d-short` and `sec:pencil-d-long` read whole, proofs included (45a never
  did); the contraction as the new chapter tells it with points, checked against
  `sec:main-component-contract` line by line (§5.17, P5).
- [ ] **8.** The S2 check: whether `lem:pencil-d-stars-three`, `lem:pencil-d-glued-ends` and
  `lem:pencil-d-planes-meet` shorten at `d = 4` alone (item 4). The seven duplication leads of
  `notes/pencil-scenes/simplify-ii.md` (*Other duplicated developments*), each verified in the
  Lean or refuted, with what a merge would cost.
- [ ] **9.** The node table: every environment of `pencil.tex`, `main-component.tex` and
  `pencil-d.tex`, with its twin in the other dimension if it has one, its users, and a proposed
  fate (keep, merge with its twin, move, restate, drop from the blueprint as plumbing), against
  the new chapter's sections.
- [ ] **10. The close of 45b (a stop).** To the PI: what landed, the inventory, a proposed scope
  and split for RESTRUCTURE, the verified duplications, and the items of §5.17 that 45b does not
  touch (1, 7, 10, 11).

## Blockers / open questions

Labels that read badly after slice 2, carried to the close for the PI (renamed by the table's rule, not improved): `fmlnote:pencil-lifted-main-picture-open` and `lem:pencil-lifted-main-picture-open` (the node is now named `min-lifting-picture` in Lean and in `def:pencil-min-lifting-picture`); `cor:pencil-flat-lifted` beside `cor:pencil-flat-lifted-rank` (two corollaries one suffix apart); `lem:pencil-lifted-one-witness` beside `lem:pencil-d-lifted-one-witness`; `lem:pencil-d-lifted-rank-of-le`, `-distinct`, `-three` (the rule's `x0-attains` → `lifted-rank` puts the suffix after the rank); `rem:pencil-lifted-main-component` and `thm:pencil-lifted-theorem-s` (the "lifted" is redundant with the chapter). Also: the scope-pin counted 58 old labels; the list has 54 (44 with `x0` and ten read by meaning), all present at HEAD.

Not 45b's to decide, and carried to its close: the point names that change
between chapters (§5.17 item 1), the threshold `d + κ ≤ 6` (item 7), the rest of the three
introductions (item 10) and the open mathematical questions of design doc §7 (item 11).

## Hand-off / next phase

**Next: slice 4**, the third of package B (checklist above): the identity as the proof of
`lem:deficiency-singleton-bound`; the Lean only if it shortens. After it the order is 5, 6, then 7 to 9.

A session picking this up should know two things. The sub-phase has no red node at its open, so
the red-node gate of the phase open had nothing to read; slice 5 mints the only new node. And
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended: the PI flips it if the driver is
to run 45b.

## Decisions made during this phase

- **Slice 3b: the cut-vertex deficiency for multigraphs with loops.** `partitionDef_split_of_vertexTwoCut`
  takes `u ≠ v → ¬ G.Adj u v` (a loop is never a crossing edge); the two cut-vertex theorems drop
  `Loopless` (`(fun h => absurd rfl h)` at `u = v`); three callers lose their first argument, nothing
  else changed. Node, `fmlnote` and the restated lemma of `pencil-theorem.tex` follow.

- **Slice 3a: the bound for every body-hinge framework.** `PanelHingeFramework.finrank_span_rigidityRows_induce_add_map_extProj_le`
  is replaced by `BodyHingeFramework.…` (`Coupling.lean`), at any supporting extensors, proof word
  for word; no wrapper. Its two callers (the two `of_additiveContract` steps) keep their `hcouple`
  by a type ascription. The node is restated, `\uses` `def:hinge-constraint`. In `pencil-theorem.tex`
  the two sentences on the panel restriction are deleted (nothing replaces them: the restated lemma
  now matches its node). `pencil-d.tex`'s "hold for panel-hinge frameworks in every dimension"
  (proof of the graded contraction step) is still true and stays, for RESTRUCTURE's read.

- **Slice 2: labels renamed by `notes/scripts/labels/rename_pencil_labels.py`.** Explicit 54-entry list, whole-label matching, collision check built in; 1121 replacements in 49 files (five blueprint `src` files, 44 `.lean` files (docstrings and comments), `ROADMAP.md` outside §45, `notes/BlueprintExposition.md`). The follow / history split is 1a's; closed notes, `notes/pencil*/`, `notes/scripts/` drivers and the Phase 45 design keep the old labels. 144 docstring lines pushed past 100 columns re-wrapped, whitespace only (compared whitespace-free). Gates: `lake build` (no warnings), `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/check-docstring-labels.py`.

- **Slice 1c: same follow / history split.** Five substring substitutions on eight `.lean` files, the three pencil chapters, `formalization.yaml`, the live `.md` surfaces and `notes/FRICTION.md`; two lines re-wrapped; checked by whitespace-free comparison. File names and labels unchanged (slice 2).

- **Renames: a deleted declaration keeps its old name (coordinator, after 1c).** A doc's mention
  of a declaration deleted before 45b (ten names, in `notes/FRICTION.md`, `TACTICS-QUIRKS.md`,
  `TACTICS-GOLF.md`, `DESIGN.md`, ROADMAP §39) is history and was restored to the name it had.
  Slice 2's labels follow the same rule: a label that no longer exists is not renamed in prose.

- **Slice 1b: same follow / history split as 1a.** Eight substring substitutions, no other edit;
  lines past 100 columns re-wrapped with whitespace only (checked by comparing old and new files
  with all whitespace removed). ROADMAP outside §45 followed; §45's "becomes" sentence keeps the old name.

- **Slice 1a: which files follow the rename (coordinator, 2026-11-18).** Live reference surfaces
  follow (Lean, blueprint `.tex` pins and Lean-name mentions but not labels, `formalization.yaml`,
  `DESIGN.md`, `TACTICS-QUIRKS.md`, `notes/FRICTION.md`, ROADMAP outside the Phase 45 section);
  history keeps the old names (closed notes, `notes/attacks/`, `notes/pencil*/`, the dispatch log,
  the Phase 45 design and 45a notes).

- **The open (2026-11-18).** The PI's words: design doc §1, verbatim. The rebuild is split;
  45b is GROUNDWORK, packages A, B and C; RESTRUCTURE gets its letter at its open. The rename
  table is design doc §8.2. Merging the Lean duplications is not in 45b: slice 8 verifies the
  leads and the PI sees the list first.
