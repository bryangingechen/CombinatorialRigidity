# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Item 1 of 13 landed: the reduction chapter, `pencil-reduction.tex`. Item 2, the
first stop with the PI, is under way: the PI reads that chapter as the exemplar, and the first two
comments are applied. A third round, 2026-11-24, settled the term "mutually incident" and is
recorded, not applied. S18 and S19 are still to be asked. Plan and the PI's words:
`notes/Phase45-design.md` §1, §9.

## Current state

**The next concrete step is the rest of item 2, the first stop with the PI,** begun 2026-11-20.
It starts with the four edits of the read of 2026-11-24, listed below and not yet applied.
The PI's first two comments are applied: `thm:pencil-reduction` states its two base cases first
and its three steps after, and the overview follows; and the chapter has one subsection for each
of the five cases, in that order, with the lemmas on moving one side inside the cut's
(*Decisions*). The reduction chapter is
written (`blueprint/src/chapter/pencil-reduction.tex`, 675 lines, nine nodes, section label
`sec:pencil-reduction`), and no agent starts another chapter, S18, S19 or the moves of item 4
before the PI has finished reading it. RESTRUCTURE replaces `pencil.tex`, `main-component.tex`
and `pencil-d.tex` (12,154 lines now; 262 environments at 45b's close, six nodes fewer since
MERGE) by
five chapters in the order of the sections of the new chapter `pencil-theorem.tex`, each result
told once. The inputs are slice 9's node table (`notes/pencil-read/rebuild/slice9-node-table.md`,
its fates read with the PI's answers of design doc §9.1), the list MERGE left
(`notes/Phase45c.md` *Hand-off*, (a) to (g)), and the ten decisions of §9.1.

**The read of 2026-11-24: recorded, nothing applied.** The PI read the overview's paragraph "Why
every multigraph" (`pencil-theorem.tex`, `sec:pencil-theorem-reduction`) beside the exemplar, and
settled one term (*Decisions*). Line numbers are those of `e2c30b71`. The term is the PI's; every
wording below is the coordinator's and has not been read by the PI. To apply in one commit, to the
overview, the exemplar and the two old chapters, before another chapter starts:

- [ ] **"Mutually incident" replaces "cross-incidences", and is defined.** Two bodies `u` and `v`
  with points and panels are *mutually incident* if `p_u ∈ π_v` and `p_v ∈ π_u`; as each point
  lies in its own panel, both points then lie in both panels. It is a property of the two bodies
  in an assignment of points and panels, with no hinge and no edge, which is why it can be asked
  before `uv` is added. Now the term enters by a paragraph title and a lemma title
  (`pencil-theorem.tex:607`, `rlem:pencil-theorem-cross-incidences`) and by a lead-in
  (`pencil.tex:423`, before `lem:two-pencil-extension`, which item 5 takes), against
  `blueprint/AUTHORING.md` *Terminology*. Define it in a sentence at both places and state the
  lemma with it: a line through both points in both panels exists exactly when `u` and `v` are
  mutually incident. No `def:` node (*Blockers*).
- [ ] **The sweep.** "Cross-incidence" occurs 39 times: `pencil-theorem.tex` 25, `pencil.tex` 8,
  `pencil-reduction.tex` 4, `pencil-d.tex` 2. The sentences in which the incidences "hold", "are
  met" or "can be arranged", or an edge "asks" them, take "are", "become" or "make … mutually
  incident": `pencil-theorem.tex` 607, 718, 1297, 1301, 1311, 1317, 1489; `pencil-reduction.tex`
  59; `pencil.tex` 433, 468, 490. A proof that cites one of the two (`pencil-d.tex:430`) names
  that incidence. With it: the row of design doc §5.2's glossary ("cross-incidences, kept, defined
  by a figure"), and the eleven Lean lines that carry the word or the name
  `exists_reposition_cross_incidences` (docstrings, and that theorem's own line, in
  `Pencil/Statement.lean`, `Pencil/Chart.lean`, `Pencil/Arms.lean`, `Pencil/Grade/TwoPencil.lean`).
  The labels `rlem:pencil-theorem-cross-incidences` and `fig:pencil-cross-incidences` wait for
  item 12. Whether the old word gets a row in AUTHORING's dictionary is the PI's to say.
- [ ] **The sentence the PI could not read** (`pencil-theorem.tex:1297`: "An added edge asks its
  two cross-incidences of the realization, and at `K_4` they cannot be met by a realization of a
  4-cycle at its deficiency rank"). "Asks X of Y" is read as "the X of Y". Proposed: "An edge can
  be added to a realization only between mutually incident bodies, and no realization of a
  4-cycle at its deficiency rank has both pairs of opposite bodies mutually incident." Both
  diagonals are needed, as in the argument at lines 694 to 703. Line 718 has the same
  construction; lines 238 and 342 ("asks two incidences of the realization it is added to") read
  more easily and may stay.
- [ ] **Why two-edge-connected, said in base case (2)'s subsection of the exemplar.** The PI: "Is
  the reason why 2-edge-connected graphs appear as a base case because we later use an ear
  decomposition on them?" It is not, and the subsection does not say what the reason is.
  Proposed, two sentences. The cut step adds at most one crossing edge, so the two-edge-connected
  graphs are what the three steps leave (the overview's paragraph at line 1295 says where an edge
  can be added, and stops short of this). Such a graph on at
  least three bodies is connected with every degree at least two, which is all that the induction
  on lifted pictures asks: it runs over that wider class and has its own case of a graph that is
  not two-edge-connected (`thm:pencil-d-coverage`; the first row of the table of
  `sec:pencil-theorem-induction`). Its chains, "open ears" in the labels and the Lean, are one
  family of steps among several, found by extending a path through bodies of degree two
  (`lem:pencil-lifted-chain-exists`). Do not give an example unchecked: two triangles joined by
  two paths of length two keep two bridges when the middle body of one path is removed, but that
  graph has a planar-rigid set, and the table settles it at its fifth row, before any chain.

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
  supports and what it adds, and uses that chapter's symbols (decision 8, items 1 and 10). A
  paragraph on the order of its subsections follows, and each subsection opens with its place in
  the argument (`blueprint/AUTHORING.md` principle F, *Where it is used*; *Decisions*).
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

- [x] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). *Landed*: the
  merge is a case; both waiting nodes went to the realizations chapter (*Decisions*). From
  `sec:pencil-reduction` (4 rows) and `sec:pencil-d-reduction` (10 rows), with
  `lem:pencil-d-distinct-statement`. `thm:pencil-reduction` restated without "a property closed
  under five cases"; `lem:pencil-cut-nondegeneracy` merged into `lem:pencil-d-cut-reposition` as
  its polar at `d = 3`, after both proofs are read; `lem:pencil-contraction-deficiency` moved to
  `molecular-induction.tex` beside `lem:contract-deficiency-conservation`. Whether
  `def:pencil-rank-hypothesis` and `lem:pencil-d-two-pencil-extension` sit here or wait for the
  realizations chapter is the slice's call, by which chapter first uses them.
- [ ] **2. The first stop with the PI.** The reduction chapter read as the exemplar; S18 and S19
  (design doc §6); any pair slice 1 found not to be a case. *Under way* since 2026-11-20: the
  induction restated, base cases first; the chapter laid out one subsection to a case
  (*Decisions*); the four edits of the read of 2026-11-24 to apply (*Current state*); the read
  goes on.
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

No blocker. No pair of item 1 failed to be a case. For the first stop (item 2), the PI is asked:

- **The exemplar.** `pencil-reduction.tex`, read as the pattern for the other four: its length;
  its opening (what it supports, what it adds, the change of reading said once); how much of the
  `d = 3` telling survives (one closing paragraph in each proof, and the second statement of the
  merged lemma); titles without "in every dimension"; "adjacent-distinct" and "target" written
  out.
- **S18 and S19** (design doc §6), as written there.
- **The merged node's Lean.** `lem:pencil-d-cut-reposition` carries four pins, two of them dead
  (`exists_reposition_cross_incidences`, `exists_perp_linearIndependent`): the `d = 3` statement
  is proved separately, by the same construction, and no proof calls it. Decision 1 keeps it
  ("both pins on one node"); deleting it, or deriving it from `exists_reposition_planes`, is the
  PI's to say.
- **One hypothesis for the three steps of `thm:pencil-reduction`** (offered 2026-11-20, not
  answered). The cut and parallel steps assume the property at fewer bodies, the loop step at
  every smaller multigraph. The second form for all three reads more evenly and is a stronger
  theorem, so it needs a small edit to `Graph.pencil_reduction` and its one caller.
- **Lettered lists on the web.** plasTeX numbers a hand-labelled `enumerate` 1, 2, 3, so claims
  (a), (b), (c) of `thm:pencil-realization-theorem` show as 1 to 3 while the prose cites them by
  letter (`notes/FRICTION.md`, the `[blueprint]` entry). Renumbering the prose or a renderer that
  keeps the label: the PI's to say.
- **A Lean predicate for mutual incidence** (the PI wondered, 2026-11-24: "I wonder if all those
  could actually be simplified with a def and some API lemmas"). From a read of the Lean, with
  no build: it would not shorten it. The two incidences are stated as a pair in five theorems:
  `exists_extensor_two_pencils` (three call sites), `exists_extensor_two_pencils_iff` and
  `exists_reposition_cross_incidences` (pinned, called by no proof), and in the polar form
  `exists_extensor_two_pencils_iff_grade` (pinned, called by no proof) and
  `exists_reposition_planes` (one call site). The proofs use one incidence at a time over a
  closed neighbourhood (`dotProduct_point_eq_zero_of_mem_closedNbhd` and its mirror
  `dotProduct_normal_eq_zero_of_mem_closedNbhd`, about fifteen calls in `Pencil/Motive.lean`), or
  the subspace `B` of `perpExtensor_two_pencils`. The two forms also differ in type: dot products
  on `Fin 4 → K`, and membership in `Π_u ⊓ Π_v` with a dimension clause from `d = 4` on. So a
  predicate would only be the pin of a `def:` node, where all 139 definitions of the blueprint
  are pinned. The coordinator proposes the definition in prose and no node; a node with a
  two-line predicate, the two uncalled theorems restated with it, is cheap if the PI wants one.
  One lemma would shorten call sites, untested: the incidence read from `G.IsLink e u v`, where
  about ten calls build the closed-neighbourhood membership by hand (`Or.inr ⟨e, h⟩`). It is the statement
  that linked bodies of a pencil realization are mutually incident. If the term changes,
  `exists_reposition_cross_incidences` is the one Lean name that carries the old one.

## Hand-off / next phase

**Next: the rest of item 2, the first stop with the PI**, in a fresh session. First the four
edits of the read of 2026-11-24 (*Current state*), their wording put to the PI. The PI reads on in
`blueprint/src/chapter/pencil-reduction.tex`, the pattern for the other four chapters, and
answers the six questions under *Blockers*. Each change the PI asks of the exemplar is applied
before another chapter starts, and in the same commit to `pencil-theorem.tex` where that chapter
tells the same thing (as it did the order of the cases). Then item 3 (S18 and S19, if approved;
S19 needs a compiled witness first) and item 4 (the moves of decision 4), each one commit, and
the realizations chapter
(item 5), which takes the three nodes item 1 left for it: `def:pencil-rank-hypothesis`, now at
the end of `sec:pencil-realization`; `lem:pencil-d-two-pencil-extension`, now at the end of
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
  bodies, and it replaces the "cross-incidences" that design doc §5.2's glossary kept. Recorded,
  not applied (*Current state*).
