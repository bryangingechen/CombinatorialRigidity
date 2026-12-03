# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1, 14, 15, 16 and 17 of 20 landed. Item 2, the first stop with the PI, is
under way: the PI reads the reduction chapter, `pencil-reduction.tex`, as the exemplar, and six
rounds of comments are applied. The fifth, 2026-12-02, dropped the second statement of the lemma
on moving one side of a cut edge, with the two Lean declarations it pinned; rewrote the paragraph
on why two-edge-connected; and fixed seven small things. At it the PI also approved S18 and S19,
a renderer fix for lettered lists, cold reads of whole chapters, and item 17's change to the
parallel-edges step. The sixth, the same day, reworded the sentences in which a mathematical
object acts ("a loop asks nothing of a motion"), in the exemplar and in the overview's
subsection on the reduction; the other chapters are item 20 and the slices. **The next step is
the PI's: the sign-off of the exemplar**, whose prose of the fifth and sixth rounds and of item
17 the PI has not read. Beside it, not waiting on it, an agent takes items 3, 8, 18 and 19, one commit
each, S18 first. Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**The next concrete step is the PI's: the sign-off of the exemplar** (*Blockers*), the chapter
read as the pattern for the other four. Items 3 (S18, S19), 8, 18 and 19 do not wait on it: an
agent takes them beside the read, one commit each, in that order (*Hand-off*). Item 4 and the
chapters (items 5 to 9) wait on the sign-off.

**Item 17 is landed** (2026-12-02, one commit). `lem:pencil-d-nonsimple-case` assumes two edges
between `u ≠ w` and a realization of the contraction `G/{u, w}`, and its rank is an equality, by
motions. The Lean is `hasGradedPencilRealization_of_parallel` with
`BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify` (*Lemma checklist*). The
theorem's proof finds the two edges and says why the contraction is loopless. The PI left the
timing to the coordinator, who took it before the sign-off so that the PI reads step (4) once.

**The fifth round, 2026-12-02: applied.** The coordinator read the exemplar whole against the
PI's four rounds and put eleven points; the PI answered each (*Decisions*). In
`pencil-reduction.tex`:

- `lem:pencil-d-cut-reposition` has one statement and one pin. Its second statement (the move
  for points and planes at `d = 3`), the paragraph of its proof on it and its formalization note
  are gone; the proof closes with three sentences on `d = 3`.
  `exists_reposition_mutually_incident` and `exists_perp_linearIndependent` are deleted (no
  caller; `Pencil/Arms.lean`, now one declaration, is item 8's), and
  `exists_contragredient_linearEquiv` is unpinned, a helper.
- The paragraph on why two-edge-connected is rewritten: step (3) leaves exactly the
  two-edge-connected graphs; the induction on lifted pictures needs a larger class because its
  steps leave them; an example; and that it is not an induction along an ear decomposition. The
  example, two 5-cycles joined by an edge and by a chain with five interior bodies, is checked:
  `printf 'Nhc?HC@@K??@?@??__G\n' | PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py
  --g6 --show 2` counts it in the class where the first five rows of the table fail. The chain
  row then removes the chain, and the bridge is by inspection.
- Seven small things: `V(G)` for an unexplained `U` in base case (1); where lifted and admissible
  pictures are defined; a missing noun in the opening; "the first part of …, which writes
  `def(G̃)`" for "at `D`"; "in both of its forms" written out; one spelling of
  "two-edge-connected"; "contains the flats" for "the orthogonals of their subspaces". And one
  sentence of `pencil-theorem.tex`'s guide to the details, split in three.

**The sixth round, 2026-12-02: applied.** The PI, reading "The loops": sentences in which a
mathematical object acts, as in "A loop asks nothing of a motion" (*Decisions*). The habit is in
every chapter (`notes/FRICTION.md`, the open `[blueprint]` entry: "asks" 171 times, "requires"
17). The rule is `blueprint/AUTHORING.md` principle A, *Objects do not act*. Reworded to it:
`pencil-reduction.tex` whole, twenty passages ("asks", "gets", "keeps", "waits", "needs",
"takes", "says", "supplies", and a step or a lemma as the subject of an action); "The reduction"
of `pencil-theorem.tex`, with the sentence on loops in its preliminaries. No statement, pin or
`\uses` changed. The rest of `pencil-theorem.tex` is item 20, and the four chapters to come take
the rule in their slices.

**Prose the PI has not read**, for the sign-off and the second stop:

- of the exemplar: the sixth round's rewording, in every subsection; the fifth round's edits above; step (4) as item 17 left it (its opening, its
  lemma and proof, and step (4) of the theorem's proof); item 16's other prose (the opening's
  count, `thm:pencil-reduction` and its proof, the table and the paragraph after, "The loops",
  the rest of the theorem's proof), which the coordinator read on 2026-12-02 and would pass; the
  recast "mutually incident" sentences;
- of `pencil-theorem.tex`: the sixth round's rewording of "The reduction" ("Why every
  multigraph" and its next paragraph, the case "The loops"); "Mutually incident bodies" and its
  lemma, the reduction's proof with
  its case "The loops", the figure's caption, the dimension-`d` paragraph, "Where the cases of
  the reduction are proved", "What is new" (read by the coordinator the same day, who would pass
  them);
- elsewhere, not read by the coordinator on 2026-12-02 either: about thirty recast sentences of
  `pencil.tex` and `pencil-d.tex`; the thirteen notes of item 15; item 14's three nodes and its
  remark. Item 11's cold reads take these with their chapters, and item 13 puts the list to the
  PI.

RESTRUCTURE replaces `pencil.tex`, `main-component.tex` and `pencil-d.tex` by five chapters in
the order of the sections of `pencil-theorem.tex`, each result told once. The inputs are slice
9's node table (`notes/pencil-read/rebuild/slice9-node-table.md`, its fates read with the PI's
answers of design doc §9.1), the list MERGE left (`notes/Phase45c.md` *Hand-off*, (a) to (g)),
and the ten decisions of §9.1. The work is blueprint text, with these exceptions, each agreed by
the PI: pins that move with their nodes; the near-empty Lean files folded (item 8); S18 and S19;
the theorem renamed with "mutually incident"; items 14 and 16; the fifth round's deletion; and
item 17. No main result's statement changes.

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
  supports and what it adds, and uses that chapter's symbols (decision 8, items 1 and 10). A
  paragraph on the order of its subsections follows, and each subsection opens with its place in
  the argument (`blueprint/AUTHORING.md` principle F, *Where it is used*; *Decisions*).
- **The new chapter's citations follow each merge in the same commit**, so the gates stay green;
  its new prose (section 6's paragraph, section 8's sentence, section 9's additions) is item 8.
- **RESTRUCTURE has no red node.** Its two new nodes (decision 6) and the radical bound (decision
  5 (c)) are pinned on Lean that exists, so the red-node gate of a phase open has nothing to read;
  the reading it would force is the reading of both proofs before each merge. The nodes of item
  14 land green, each in the commit that proves it.
- **Gates per slice**: `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/blueprint-deps.py`
  (the moves of decision 4 re-checked with it), `notes/check-phase-note.py`; a slice that touches
  Lean adds a full `lake build` and `lake lint`.

## Lemma checklist

One commit each unless the item says otherwise. Sections are named by their labels; the table's
"One development" paragraph is the outline of each chapter.

- [x] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). *Landed*: the
  merge is a case; both waiting nodes went to the realizations chapter (*Decisions*). From
  `sec:pencil-reduction` (4 rows) and `sec:pencil-d-reduction` (10 rows), with
  `lem:pencil-d-distinct-statement`. `thm:pencil-reduction` restated without "a property closed
  under five cases"; `lem:pencil-cut-nondegeneracy` merged into `lem:pencil-d-cut-reposition` as
  its polar at `d = 3`, after both proofs are read; `lem:pencil-contraction-deficiency` moved to
  `molecular-induction.tex` beside `lem:contract-deficiency-conservation`. Whether
  `def:pencil-rank-hypothesis` and `lem:pencil-d-two-pencil-extension` sit here or wait for the
  realizations chapter is the slice's call, by which chapter first uses them.
- [ ] **2. The first stop with the PI.** The reduction chapter read as the exemplar. *Under way*
  since 2026-11-20, six rounds applied (*Decisions*): the induction restated, base cases first;
  one subsection to a case; "mutually incident"; the base case's formalization note as prose;
  the fifth, 2026-12-02, with item 17; and the sixth, the same day, objects that act (*Current
  state*). *Left*: the PI's sign-off of the
  chapter as the pattern, with the new prose listed under *Current state*.
- [ ] **3. S18 and S19** (design doc §6), **approved by the PI 2026-12-02** (*Decisions*). Lean,
  one commit each. S19's change is unchecked: a compiled witness first. Neither waits on the
  sign-off.
- [ ] **4. The moves of decision 4 that no chapter slice makes**: the ten partition lemmas and
  the note to a closing subsection of `deficiency.tex`; the one- and two-body chain lemmas to
  their own subsection there; `lem:deficiency-additive-core` to `molecular-induction.tex`;
  `lem:deficiency-merge-rigid` after `lem:partitionDef-merge`, or left in place if neither home
  is clean; the other rows of the eighteen as the table has them. With them, whether anything
  uses the two "dead pins" of 2026-11-05 still in the tree, `partitionDef_induce_id_le_of_maximal`
  and `deficiencyMerged_two_add_two_le` (`notes/FRICTION.md`, the `[process]` entry on pins).
- [ ] **5. Pencil realizations** (`pencil-realizations.tex`; sections 1 to 3). Item 14's node
  `lem:pencil-closed-nbhd-det` goes, with the fate keep, to the slice that takes
  `def:pencil-nondegenerate`, this one or item 9.
- [ ] **6. Lifting pictures** (`pencil-lifting.tex`; section 4 and section 8's embedding). With
  it the four pairs of MERGE's list (a), and the mark on `lem:pencil-d-lift-realization` if that
  node lands here and not in item 9. Also item 14's three nodes of `sec:main-component-jj`
  (`lem:pencil-lifting-space-dim-le`, `cor:pencil-deficiency-count`,
  `rem:pencil-parameter-count`), with the fate keep.
- [ ] **7. The induction on lifted pictures** (`pencil-induction.tex`; section 6). It may be two
  commits, the steps and then the case analysis, or two chapters if it runs long. With it: the
  four derived chain-step nodes merged (list (b)); the radical bound as its own lemma (list (c));
  the two new nodes of decision 6; the sentences of list (d) that live in these sections; why
  `d + κ ≤ 6`, in three sentences, at the stars-three node (decision 8, item 7).
  *From item 15, seen and not changed*: the note of `lem:pencil-d-two-stars` gives only the
  inclusion of the kernel in the sum of the stars (the Lean proves the other from
  `ȳ ∧ ū = 0`); the third condition in the proof of `thm:pencil-d-open-ear-four` asks that
  `y_1`, `y_3` be independent, which the Lean's condition does not, and no later step of that
  proof uses it.
- [ ] **8. The near-empty Lean files folded** (agreed at the open; the PI, 2026-12-02, of doing
  it beside the read: *Decisions*): `MainComponent/Chain.lean`
  (`Graph.closedNbhd_cycle_subset`) and `MainComponent/Short.lean` (`induce_splitOff_ear`) into
  the file of each declaration's caller, the imports following; and, since the fifth round,
  `Pencil/Arms.lean`, left with `exists_contragredient_linearEquiv` alone (callers in
  `Grade/Arms.lean` and `Grade/LiftCutEdge.lean`; `Pencil/Motive.lean` imports the file).
  `MainComponent/Lines.lean` keeps its contents; its name is decision 7's. One commit, with a
  full build and lint. It does not wait on the sign-off.
- [ ] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's
  lifts). The old three files are empty after it and are deleted here, with their `main.tex` lines.
  *From item 15, seen and not changed*: the last paragraph of the proof of
  `lem:pencil-d-good-ear` says that the statement of `lem:pencil-rigid-good-ear` gives
  `|X| ≥ 3` and `s(X) ≤ 1`, and part (iii) of the same proof derives both another way. The
  table merges `lem:pencil-rigid-good-ear` into this node (row 126), and the node's note cites
  that lemma twice, so the merge rewrites the note.
- [ ] **10. The new chapter's own edits**: section 6's paragraph on three or four interior bodies
  by the radical argument; section 8's sentences on the range and on `d = 7`; section 9's
  additions (that the pairing proof existed, its idea, a link to the last commit that formalized
  it; the paragraph of open questions, decision 9; the Maxwell–Cremona and Whiteley's-count
  remarks the table moves there); its guide to the details re-aimed at five chapters. Decision 9's
  five entries of `notes/IdeaBacklog.md`, checked present or added. From item 14: one sentence
  on how large the pencil realizations are among the molecular frameworks, and in the
  paragraph of open questions, what the other families of pencil realizations are.
- [ ] **11. Cold reads, one for each rebuilt chapter, of the whole chapter** (the PI,
  2026-12-02, *Decisions*; they were of new prose only), banked in `notes/pencil-read/`, and
  their fixes. A carried note or proof is read with the rest: the thirteen notes of item 15,
  item 14's three nodes and its remark, and the exemplar's prose of the fifth round and of item
  17 among them.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check.
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the
  PI, landed 2026-11-24 in two halves; *Decisions*). Lean, all in
  `MainComponent/Parameters.lean`. (a) `det_point_eq_zero_of_mem_closedNbhd` and
  `Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization`: the node
  `lem:pencil-closed-nbhd-det`, after the remark that follows `def:pencil-nondegenerate`. (b)
  The `finrank_liftingSpace` and `three_add_deficiency` declarations (`dim L(q) ≤ |V(G)|`;
  `3 + def_2(G) ≤ |V(G)|`, equality exactly when every body has degree two): the lemma
  `lem:pencil-lifting-space-dim-le`, the corollary `cor:pencil-deficiency-count` and the remark
  `rem:pencil-parameter-count`, in `sec:main-component-jj` after `cor:pencil-jj-flat`. None has
  a row in slice 9's table: item 5 or 9 (for (a)) and item 6 (for (b)) take them with the fate
  keep. The remark's counts are hand counts, stated as not formalized (`dim L(q) = 3 + def_2(G)`
  at random rational pictures of ten small graphs: measured, script not retained). It makes no
  statement on the dimension of a variety; what the other families are is open, and joins item
  10's paragraph of open questions.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits). The pattern is the note after `lem:pencil-d-base-case`
  (`git show 97668559`), the rule `blueprint/AUTHORING.md` principle D, *A note is prose, not a
  slot*; no gate reads a sentence's shape (the PI declined one). Each note was read against its
  pin's body, and none was false. What the read saw and did not change is with items 7 and 9.
- [x] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI,
  landed 2026-11-24, one commit; *Decisions*). `Graph.pencil_reduction` is one strong induction
  on `V(G).ncard` over loopless multigraphs, with two base cases and two steps; the parallel
  step contracts `G.induce {a, b}`, which leaves no loop;
  `Graph.graded_pencil_realization_theorem` realizes `G ＼ L` and gives the loops their hinges
  (`hasGradedPencilRealization_of_forall_isLoopAt`, the pin of `lem:pencil-d-loop-case`). New:
  `Graph.isKDof_zero_of_vertexSet_eq_pair`, `Graph.Loopless.rigidContract_induce`. No main
  result's statement changed.
- [x] **17. The parallel-edges step: the contraction alone, and the rank by motions** (added at
  the fifth round and landed 2026-12-02, one commit; S21 of design doc §6; *Decisions*).
  `hasGradedPencilRealization_of_parallel` (`Grade/Arms.lean`; it was `…_of_not_simple`, with no
  alias, and closed logs keep the old name) takes two edges `e₁ ≠ e₂` joining `a ≠ b` and a
  realization of `G.rigidContract (G.induce {a, b}) a`; it asks neither looplessness nor
  two-edge-connectedness. Its rank is an equality, by
  `BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify` (new, in the same file; its
  home is `notes/FRICTION.md`'s `mirror-candidate` entry). The caller in `Grade/Reduction.lean`
  finds the two edges and applies the induction at the contraction. The node is restated and
  its proof told by motions; the splice and the upper bound left the proof and its `\uses`.
- [ ] **18. Lettered lists on the web** (the PI, 2026-12-02: "Yes, we should fix the renderer").
  plasTeX numbers a hand-labelled `enumerate` 1, 2, 3, so claims (a), (b), (c) of
  `thm:pencil-realization-theorem` show as 1 to 3 while the prose cites them by letter; 24 such
  items (`notes/FRICTION.md`, the `[blueprint]` entry). The renderer is to keep the label; the
  prose is not renumbered. Not priced: read `blueprint/SETUP-AND-PITFALLS.md` *Pitfalls* and
  the plasTeX templates first. One commit, with the entry's `lint.sh` check if the fix leaves a
  form to forbid. It does not wait on the sign-off.
- [ ] **19. A lemma for the incidence at a link** (the coordinator's, 2026-11-24; queued
  2026-12-02 at the PI's word, *Decisions*). About ten calls in `Pencil/Motive.lean` build a
  closed-neighbourhood membership by hand (`Or.inr ⟨e, h⟩`) to read one incidence from
  `G.IsLink e u v`. One lemma, that linked bodies of a pencil realization are mutually incident,
  would shorten them. Untested: a compiled witness at two call sites first, and no commit if it
  does not shorten them. After item 3; it does not wait on the sign-off.
- [ ] **20. Objects that act, in the rest of `pencil-theorem.tex`** (the PI's sixth round,
  2026-12-02; the scope is the coordinator's, *Blockers*). The rule: `blueprint/AUTHORING.md`
  principle A, *Objects do not act*. The pattern: the exemplar and "The reduction". Left in the
  chapter: 52 uses of "asks", eight of them "asks nothing", and the verbs beside it
  (`notes/FRICTION.md`, the open `[blueprint]` entry, has the counts and the grep). One commit,
  each sentence re-derived from its mathematics and not replaced by pattern, after the PI has
  read the pattern. Items 5 to 9 apply the rule to the prose they carry, and item 11's cold reads
  check it. The chapters outside Phase 45 are that entry's, at the PI's word.
- [ ] **13. The close of 45d and of Phase 45**, the second stop. Condition: the three old files
  gone; every row of the table placed by its fate or reported; lists (a) to (f) of MERGE's
  hand-off discharged; the gates green on a full build; the 21 main results of
  `formalization.yaml` printing the axioms of Phase 44's close; `intro.tex`, `README.md` and
  `home_page/index.md` re-summarized; the queue row's `done` set, the row the PI's to flip.
  At the stop the PI is given the list of prose not yet read (*Current state*).

## Blockers / open questions

No blocker. No pair of item 1 failed to be a case. Left for the PI at the first stop (item 2):

- **The exemplar, signed off as the pattern.** Item 17 is landed, so the chapter is ready for
  it. The PI is reading its paragraph on the change of reading (the opening's "One reading
  changes …": normals and subspaces here, points and panels in the overview), which every later
  chapter inherits. The coordinator's read, put to the PI on 2026-12-02 and not answered: its
  length is right; the one-paragraph "At `d = 3`" closings stay; the theorem's title keeps "in
  every dimension".
- **Where *Objects do not act* draws its line** (the sixth round). Kept, as verbs a textbook
  uses of these subjects: a map takes, an edge joins its ends, a lemma gives, a step of an
  induction removes or applies, a section proves or treats, "the formalization bounds" in the
  note after `lem:pencil-d-base-case`. Reworded though "joins" is kept: "joins no two parts of a
  partition", now "both ends of a loop are in one part of every partition". The PI's to move,
  with the read; item 20 and the slices follow the answer.
- **"Ear decomposition"** is in the exemplar once, in the paragraph on why two-edge-connected
  (the induction on lifted pictures "is not one along an ear decomposition"). Design doc §5.2
  keeps "ear" out of the text; the PI's question used the word. The PI's to say, with the
  paragraph ("easier to evaluate after you make the proposed edits").

## Hand-off / next phase

**The next concrete step is the PI's: the sign-off of the exemplar** (*Blockers*). Each change
the PI asks of it is applied before another chapter starts, in the same commit to
`pencil-theorem.tex` where that chapter tells the same thing. Item 20 waits for the PI's read
of the sixth round's pattern (*Blockers*).

**Beside the PI's read, an agent's next commit is S18** (item 3's first half): one lemma that
gives the standing hypotheses from simplicity, two-edge-connectedness and three bodies, used at
its four sites (design doc §6; the open entry of `notes/FRICTION.md` names the lemma; about five
lines at each site, read and not compiled). Then S19 (a compiled witness first), item 8 (three
files), item 18 (the renderer) and item 19 (a witness first), one commit each. After the
sign-off: item 4 (the moves of decision 4), and the realizations chapter (item 5), which takes
the three nodes item 1 left for it: `def:pencil-rank-hypothesis`, now at the end of
`sec:pencil-realization`; `lem:pencil-d-two-pencil-extension`, now at the end of
`sec:pencil-d-realization`; and the merge of `lem:two-pencil-extension-iff` into it.

After Phase 45: PENCIL-FIGURES and PENCIL-NONDEG, then ORIGAMI (design doc §9.4; the queue).

## Decisions made during this phase

- **The open (2026-11-18, with the PI; words in design doc §1).** The push is held; the queue row
  stays attended; S18 and S19 go to the first stop as §6 has them; the two one-declaration Lean
  files are folded in this sub-phase.
- **Item 1, the reduction chapter.** `sec:pencil-reduction` is kept as the new chapter's label and
  `sec:pencil-d-reduction` is absorbed into it. `lem:pencil-cut-nondegeneracy` is a case of
  `lem:pencil-d-cut-reposition`, both proofs read: at `d = 3`, with the vectors read as points and
  the subspaces as planes, the same construction (the Lean of the `d = 3` form asks no incidence
  of a point with its own plane, and the node's note says so). The rank definition and the hinge
  in two pencils wait for the realizations chapter, where the new chapter first uses them (its
  sections 1 and 3). `lem:pencil-contraction-deficiency` sits after
  `lem:rigidContract-isMinimalKDof`, whose proof has the identity it needs.
- **Item 2, the PI's first comment (2026-11-20): an induction states its base cases first.** The
  PI: "usually when induction principles are stated, the base cases are put up front, right?" and
  "Maybe it would help to use variables / symbols for the number of bodies and number of edges?
  (Both here and throughout perhaps)". So `thm:pencil-reduction` has two base cases (at most two
  bodies; simple and two-edge-connected), then three steps (loop, cut, parallel edges), each a
  full sentence, with "smaller" said by `|V(G)|` and `|E(G)|`, plain `\item`s cited (1) to (5),
  and a table of case, lemma and smaller multigraphs. The overview's proof and figure follow,
  departing from design doc §5.3's order. The pattern for the later chapters' inductions.
- **Item 2, the PI's second comment (2026-11-20): a reader can tell where each section is going.**
  The PI: "The subsection "Moving one side of a cut" comes directly after the explanation of the
  induction, however it's not clear where that is used" and "we should ensure that a reader can
  tell where each section is going and how it fits into the whole." So the chapter has one
  subsection for each case, titled and ordered as `thm:pencil-reduction` numbers them, each
  opening with what its case uses and builds; the two moving lemmas sit in the cut's subsection,
  and the chapter's opening gives the order. No node's text, pin or `\uses` changed, and the
  overview needed no edit. The rule: `blueprint/AUTHORING.md` principle F, *Where it is used*.
- **Item 2, the PI's third round (2026-11-24): "mutually incident".** The PI, of the sentence at
  `pencil-theorem.tex:1297`: "I don't understand this sentence, which seems to be missing some
  words". Of a proposed definition: ""the cross-incidences of $uv$ hold" still feels obscure.
  This is a property of uv in the embedding, right? Can we come up with a better term or choose
  another verb here?" Of the adjectives offered, "cross-incident" and "mutually incident": "OK, I
  think I like "mutually incident" even better actually." So the term is an adjective of two
  bodies, and it replaces the "cross-incidences" that design doc §5.2's glossary kept.
  Applied (the next entry).
- **Item 2, the PI's answers of 2026-11-24, a second exchange: the term defined and applied.** Of
  the definition in the overview's notation paragraph, with no definition node: "Yes, I think we
  don't need a Lean node." Of the noun "mutual incidence": "OK". Of
  `exists_reposition_cross_incidences`: "Is the pin unused in the exposition as well? If so, then
  we can delete it. Otherwise we should rename it in the same commit." Of the definition and the
  sentence replacing `pencil-theorem.tex:1297`: "OK, these are much clearer." The pin is used (the
  second statement of `lem:pencil-d-cut-reposition`, restated as `rlem:pencil-theorem-move`), so
  the theorem is `exists_reposition_mutually_incident`, with no alias.
- **Item 2, the PI's fourth round (2026-11-24): a formalization note is prose.** The PI: "The
  formalization note starting with "The formalization reads the rank with one edge from two
  bounds," is really hard to understand. Can we fix that (and also try to address why something
  this poorly written ended up in the text)?" Why: CLEANUP-42 round 2 allowed its fifteen notes one
  sentence per kept part, in a fixed frame, where its model (`lem:pencil-d-steer`'s) has five; its
  gates read no prose; and item 1 carried the note as "keep". The rule is now principle D's *A note
  is prose, not a slot*; the thirteen left are item 15.
- **Item 2, the PI's answers on the note (2026-11-24, a second exchange).** Of the rewrite: "Yes,
  this rewrite looks much better. I'm not sure if we should do it now since we're nearing 200k
  tokens, perhaps we could leave instructions for a follow-up session?" Of a count in `lint.sh`:
  "I'm a little hesitant to add prose-related gates without evidence that they work (in fact, we
  should probably review the existing ones at some point). Let's avoid the gate for now." So the
  rewrite is the pattern, item 15 has its recipe, no gate is added, and the review of the
  existing ones is an open `[process]` entry of `notes/FRICTION.md`.
- **Item 14 added (the PI, 2026-11-24).** The PI asked, of the pencil and molecular theorems: "is
  it easy to see that there are many molecular configurations that are non-pencil (e.g. do we
  know the dimension of such configurations?)". Of the answer (a general one is not; `2n + 3 +
  def_2(G)` parameters over a general picture): "I think it could be worth stating and
  formalizing this." Of two Lean results and their nodes, with no statement on the dimension of
  a variety: "Yes, let's add it as a new 45d item. I guess we can start it in a fresh session
  rather than this one." So 45d has new mathematics, which its open did not plan.
- **Item 2, the PI on the dictionary (2026-11-24).** "We can add the row in the terminology
  dictionary if it would be helpful for future agents." The row is in `blueprint/AUTHORING.md`:
  items 5 to 9 rebuild four chapters from text, notes and Lean history that keep the old word.
  `blueprint/lint.sh` takes the word once item 12 has renamed the labels that carry it.
- **Item 16 added (the PI, 2026-11-24).** Asked how loops reach step (3), the PI was shown the
  parallel step's third edge, and a loopless induction. The PI: "Yes, I think dealing with loops
  all at once rather than carrying them through the induction is better." Asked whether to state
  everything for loopless multigraphs, shown that the earlier chapters admit loops throughout:
  "Great, let's go with the project convention so far then. Let's add it as a new item, but
  we'll do the commit in a fresh session." So the main results keep loops, and item 16 has its
  recipe.
- **Item 16, the builder's calls (2026-11-24).** The loop lemma takes any set `L` of loops, and
  the theorem applies it once at all of them (`G.loopRemove` was the alternative; the set reads as
  the blueprint states it). The rigidity of two bodies joined by two or more edges is one lemma for
  the base case and the parallel step. Beyond the recipe, four passages that said the induction
  runs over every multigraph say every loopless multigraph (two of `pencil-theorem.tex`, one each
  of `intro.tex` and `pencil.tex`), and the parallel step's proof says why the contraction leaves
  no loop; it does not claim that KT's minimal graphs never meet a third edge (the Lean bound,
  `edgeSet_ncard_le_two_of_isMinimalKDof_of_ncard_two`, is for two-vertex graphs only).
- **Item 2, the PI's fifth round (2026-12-02): the lemma on moving one side.** The coordinator
  put eleven points from a read of the exemplar against the first four rounds. Of the sentence
  "It uses … only for the two incidences …, which the second statement does not claim", and of
  that second statement, whose pin nothing called: "Yes, this also is incomprehensible to me.
  Let's drop that second statement as you suggested." So the statement and its Lean are gone.
  For these two declarations this overrides the PI's "Keep them" of 2026-11-05
  (`notes/Cleanup42.md`), given while the `d = 3` chapter's own proofs were kept.
- **Item 2, the fifth round: the Lean follows the simpler argument.** Of step (4)'s proof, which
  follows the Lean where the overview argues by motions: "If the informal text has a simpler
  argument than the Lean then we should replace the Lean argument with the informal one unless
  there's a good reason. I'm not sure if we want to do it for this case here in a quick session
  before signing off on the chapter or hold it for later though. I'll leave that timing to your
  best judgment on what would be most efficient." The rule: `blueprint/AUTHORING.md` principle
  D, *The simpler argument wins*. The case: item 17.
- **Item 2, the fifth round: three things to schedule.** Of the parallel-edges lemma's
  hypothesis: "This is also worth cleaning up, but I'm also not sure when we should do it so
  I'll leave it to you to schedule." Of S18 and S19: "Yes, I view these as being similar to
  3+4." Of folding the near-empty Lean files beside the read: "Yes, we should do this at some
  point; as above, please put this in the plan at an appropriate point." So item 17 takes the
  hypothesis with the proof, before the sign-off; items 3 and 8 follow it, beside the PI's read.
- **Item 2, the fifth round: the rest.** Of the paragraph on why two-edge-connected: "OK, I
  think this will be easier to evaluate after you make the proposed edits." Of the small things:
  "Good catches; please fix them." Of the lettered lists: "Yes, we should fix the renderer."
  (item 18). Of cold reads of whole chapters: "Good idea." (item 11). Of what the coordinator
  would leave for later: "For the items to look at later, let's make sure they are indeed queued
  for an appropriate time." (items 11, 13 and 19). Of the paragraph on the change of reading:
  "I'll read 41-53 while you work."
- **Item 2, the PI's sixth round (2026-12-02): objects do not act.** The PI, reading "The
  loops": "one AI-writing quirk sticks out to me" and "The issue is phrasing which makes
  inanimate mathematical objects or ideas seem like they're taking actions, so things like "A
  loop asks nothing of a motion ... it joins no two parts of a partition""; "presumably this
  occurs in lots of other places in the blueprint". It does, in every chapter. So the rule is
  principle A's *Objects do not act*; the exemplar and the overview's "The reduction" are
  reworded to it; the rest is item 20, the slices, and `notes/FRICTION.md`'s open entry.
