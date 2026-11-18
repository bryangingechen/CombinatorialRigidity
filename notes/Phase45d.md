# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Nothing landed yet. Next: slice 1, the reduction chapter, then the first stop with
the PI. Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**The next concrete step is slice 1: the reduction chapter**, the first of the five and the
exemplar the PI reads at the first stop. RESTRUCTURE replaces `pencil.tex`, `main-component.tex`
and `pencil-d.tex` (12,154 lines now; 262 environments at 45b's close, six nodes fewer since
MERGE) by
five chapters in the order of the sections of the new chapter `pencil-theorem.tex`, each result
told once. The inputs are slice 9's node table (`notes/pencil-read/rebuild/slice9-node-table.md`,
its fates read with the PI's answers of design doc §9.1), the list MERGE left
(`notes/Phase45c.md` *Hand-off*, (a) to (g)), and the ten decisions of §9.1.

The work is blueprint text, with three exceptions the PI has agreed or will be asked: pins that
move with their nodes; the two near-empty Lean files folded into neighbours (agreed at the open);
S18 and S19 of design doc §6, put at the first stop. No main result's statement changes.

**Not pushed.** The PI holds the push of master until RESTRUCTURE closes: a push publishes the
blueprint, and until the close the old chapters stand beside the rebuilt ones.

## Architectural choices made up front

- **Five new files, the old three shrinking to nothing.** Each slice creates one chapter file,
  moves its environments out of the old files, and leaves the old files building. The last chapter
  slice deletes what is left of them. Working file names, the coordinator's, revisable in decision
  7's table: `pencil-realizations.tex`, `pencil-lifting.tex`, `pencil-reduction.tex`,
  `pencil-induction.tex`, `pencil-nondegenerate.tex`, entered in `main.tex` after
  `pencil-theorem.tex` in that order.
- **No label is renamed before the close** (decision 7). A merged node keeps the every-dimension
  label; the `d = 3` label it absorbs is re-aimed at every `\cref` and `\uses` in the same commit.
- **A merge starts by reading both proofs** (design doc §9.3). Slice 9 compared most twins by
  statement. A pair that is not a case stays two nodes and goes on the list for the PI's next
  stop, under *Blockers*.
- **Every row of the table is accounted for in its slice.** The slice's commit message gives the
  rows it took by fate (keep, restate, move, merge, drop) and any row whose fate it changed, with
  the reason. A dropped node's Lean stays, unpinned (decision 3).
- **Each chapter opens with two or three sentences** naming the section of the new chapter it
  supports and what it adds, and uses that chapter's symbols (decision 8, items 1 and 10).
- **The new chapter's citations follow each merge in the same commit**, so the gates stay green;
  its new prose (section 6's paragraph, section 8's sentence, section 9's additions) is item 8.
- **RESTRUCTURE has no red node.** Its two new nodes (decision 6) and the radical bound (decision
  5 (c)) are pinned on Lean that exists, so the red-node gate of a phase open has nothing to read;
  the reading it would force is the reading of both proofs before each merge.
- **Gates per slice**: `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/blueprint-deps.py`
  (the moves of decision 4 re-checked with it), `notes/check-phase-note.py`; a slice that touches
  Lean adds a full `lake build` and `lake lint`.

## Lemma checklist

One commit each unless the item says otherwise. Sections are named by their labels; the table's
"One development" paragraph is the outline of each chapter.

- [ ] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). From
  `sec:pencil-reduction` (4 rows) and `sec:pencil-d-reduction` (10 rows), with
  `lem:pencil-d-distinct-statement`. `thm:pencil-reduction` restated without "a property closed
  under five cases"; `lem:pencil-cut-nondegeneracy` merged into `lem:pencil-d-cut-reposition` as
  its polar at `d = 3`, after both proofs are read; `lem:pencil-contraction-deficiency` moved to
  `molecular-induction.tex` beside `lem:contract-deficiency-conservation`. Whether
  `def:pencil-rank-hypothesis` and `lem:pencil-d-two-pencil-extension` sit here or wait for the
  realizations chapter is the slice's call, by which chapter first uses them.
- [ ] **2. The first stop with the PI.** The reduction chapter read as the exemplar; S18 and S19
  (design doc §6); any pair slice 1 found not to be a case.
- [ ] **3. S18 and S19, if the PI approves them at the stop.** Lean. S19's change is unchecked:
  a compiled witness first.
- [ ] **4. The moves of decision 4 that no chapter slice makes**: the ten partition lemmas and
  the note to a closing subsection of `deficiency.tex`; the one- and two-body chain lemmas to
  their own subsection there; `lem:deficiency-additive-core` to `molecular-induction.tex`;
  `lem:deficiency-merge-rigid` after `lem:partitionDef-merge`, or left in place if neither home
  is clean; the other rows of the eighteen as the table has them.
- [ ] **5. Pencil realizations** (`pencil-realizations.tex`; sections 1 to 3).
- [ ] **6. Lifting pictures** (`pencil-lifting.tex`; section 4 and section 8's embedding). With
  it the four pairs of MERGE's list (a), and the mark on `lem:pencil-d-lift-realization` if that
  node lands here and not in item 9.
- [ ] **7. The induction on lifted pictures** (`pencil-induction.tex`; section 6). It may be two
  commits, the steps and then the case analysis, or two chapters if it runs long. With it: the
  four derived chain-step nodes merged (list (b)); the radical bound as its own lemma (list (c));
  the two new nodes of decision 6; the sentences of list (d) that live in these sections; why
  `d + κ ≤ 6`, in three sentences, at the stars-three node (decision 8, item 7).
- [ ] **8. The two near-empty Lean files folded** (agreed at the open): `MainComponent/Chain.lean`
  (`Graph.closedNbhd_cycle_subset`) and `MainComponent/Short.lean` (`induce_splitOff_ear`) into
  the file of each declaration's caller, the imports following. `MainComponent/Lines.lean` keeps
  its contents; its name is decision 7's.
- [ ] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's
  lifts). The old three files are empty after it and are deleted here, with their `main.tex` lines.
- [ ] **10. The new chapter's own edits**: section 6's paragraph on three or four interior bodies
  by the radical argument; section 8's sentences on the range and on `d = 7`; section 9's
  additions (that the pairing proof existed, its idea, a link to the last commit that formalized
  it; the paragraph of open questions, decision 9; the Maxwell–Cremona and Whiteley's-count
  remarks the table moves there); its guide to the details re-aimed at five chapters. Decision 9's
  five entries of `notes/IdeaBacklog.md`, checked present or added.
- [ ] **11. Cold reads** of what is new prose, banked in `notes/pencil-read/`, and their fixes.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names.
- [ ] **13. The close of 45d and of Phase 45**, the second stop. Condition: the three old files
  gone; every row of the table placed by its fate or reported; lists (a) to (f) of MERGE's
  hand-off discharged; the gates green on a full build; the 21 main results of
  `formalization.yaml` printing the axioms of Phase 44's close; `intro.tex`, `README.md` and
  `home_page/index.md` re-summarized; the queue row's `done` set, the row the PI's to flip.

## Blockers / open questions

None. For the first stop: S18 and S19.

## Hand-off / next phase

**Next: item 1, the reduction chapter**, one commit. It creates `pencil-reduction.tex`, takes the
fourteen rows of `sec:pencil-reduction` and `sec:pencil-d-reduction` by their fates, reads both
proofs of the one merge before making it, and opens with the sentences of decision 8, item 10.
It is small on purpose: the PI reads it as the pattern for the other four, so its length, how
much of the `d = 3` telling survives and how its opening reads are what the stop judges. After
it the session stops for the PI (item 2).

After Phase 45: PENCIL-FIGURES and PENCIL-NONDEG, then ORIGAMI (design doc §9.4; the queue).

## Decisions made during this phase

- **The open (2026-11-18, with the PI; words in design doc §1).** The push is held; the queue row
  stays attended; S18 and S19 go to the first stop as §6 has them; the two one-declaration Lean
  files are folded in this sub-phase.
