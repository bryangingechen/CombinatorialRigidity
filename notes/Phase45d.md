# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Item 1 of 14 landed: the reduction chapter, `pencil-reduction.tex`. Item 14, added
by the PI on 2026-11-24, is two new results on how large the pencil realizations are among the
molecular frameworks: (a) is landed, (b) is the next agent task. Item 2, the
first stop with the PI, is under way: the PI reads that chapter as the exemplar, and three rounds
of comments are applied. The third, 2026-11-24, put "mutually incident" in place of
"cross-incidences"; the PI has not read its recast sentences. S18 and S19 are still to be asked.
Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**The next concrete step is item 14 (b),** in a fresh session, not yet assessed or compiled.
The PI added item 14 on 2026-11-24 (*Decisions*): two Lean results and their nodes on how large
the pencil realizations are among the molecular frameworks. (a) is landed
(`MainComponent/Parameters.lean`, node `lem:pencil-closed-nbhd-det`). It is none of the things the first stop holds back (another
chapter, S18, S19, the moves of item 4), and it edits neither the exemplar nor the overview
chapter. That it need not wait for the read is the coordinator's reading of the PI's words.

**Beside it, the rest of item 2, the first stop with the PI,** begun 2026-11-20, goes on.
It starts by putting to the PI the wording of the read of 2026-11-24, applied and described
below.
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

**The read of 2026-11-24: applied, its wording not yet read by the PI.** The PI chose the term
"mutually incident" and approved two sentences: the definition, and the sentence that replaces
the one the PI could not parse (*Decisions*). Every other sentence of the four edits is the
builder's. They are the diff of the commit that applied the read, over `pencil-theorem.tex`,
`pencil-reduction.tex`, `pencil.tex` and `pencil-d.tex`, to put to the PI before another chapter
starts:

- [x] **The definition**, the PI's sentence, in the overview's notation paragraph
  (`sec:pencil-theorem-prelim`), with no `def:` node. *Not read*: the paragraph "Mutually
  incident bodies" and its restated lemma, retitled and stated with the term; the definition in
  `pencil.tex`'s own notation, before `lem:two-pencil-extension` (item 5 takes that chapter); the
  pointer at the exemplar's first use.
- [x] **The sweep.** No prose use of "cross-incidence" is left in `blueprint/src` or in the Lean.
  Nine hits stay, all labels, `\cref`s and the figure's file name (item 12). *Not read*: about
  thirty recast sentences. Two bodies "are", "become" or are "made" mutually incident; the noun
  is "the mutual incidence of adjacent bodies"; a use of one incidence names it (the point of a
  body in the panel of a neighbour). With them the docstrings of four Lean files,
  `TACTICS-GOLF.md` §23 and the row of design doc §5.2's glossary.
- [x] **The sentence the PI could not read** is the PI's sentence, in "Why every multigraph". Its
  twin before it, in the examples, reads the same with "a pencil realization". Lines 238 and 342
  ("asks two incidences …") are unchanged.
- [x] **Why two-edge-connected**, a second paragraph of the exemplar's subsection "Base case
  (2)", three sentences, *not read*. The PI had asked: "Is the reason why 2-edge-connected graphs
  appear as a base case because we later use an ear decomposition on them?" The paragraph says
  that the hypothesis is two-edge-connectedness because step (4) is the case of a cut crossed by
  at most one edge; that the induction on lifted pictures runs over all simple connected graphs
  of minimum degree two; and that a graph that is not two-edge-connected is its first case, the
  steps at a chain one kind among several. *Left out*: that its smaller graphs need not be two-edge-connected (no checked
  example), and the words "ear" and "ear decomposition" (design doc §5.2 keeps "ear" out).

The work is blueprint text, with five exceptions the PI has agreed or will be asked: pins that
move with their nodes; the two near-empty Lean files folded into neighbours (agreed at the open);
S18 and S19 of design doc §6, put at the first stop; the one theorem renamed with the term
(*Decisions*); the new results and nodes of item 14, which the PI added. No main result's
statement changes.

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
- [ ] **2. The first stop with the PI.** The reduction chapter read as the exemplar; S18 and S19
  (design doc §6); any pair slice 1 found not to be a case. *Under way* since 2026-11-20: the
  induction restated, base cases first; the chapter laid out one subsection to a case
  (*Decisions*); the four edits of the read of 2026-11-24 applied, their wording to put to the
  PI (*Current state*); the read goes on.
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
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check.
- [ ] **14. ((a) landed, (b) open.) How large the pencil realizations are among the molecular frameworks** (added by the
  PI, 2026-11-24, *Decisions*; numbered after the close so that no item is renumbered, and landed
  before it). New Lean and two nodes, each green in the commit that proves it: (a), then (b). No
  main result's statement changes. Nothing below is written or compiled; (a) is read from the
  bodies of the definitions, and (b) is a proof on paper.
  - **(a) LANDED.** `det_point_eq_zero_of_mem_closedNbhd` (the determinant) and
    `Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization` (the polynomial
    `P ≠ 0`, with `4 ≤ ncard` and no `v ∈ V(G)`), both in the new `MainComponent/Parameters.lean`,
    which (b) joins; node `lem:pencil-closed-nbhd-det` after `lem:two-pencil-extension-iff`.
    The determinant is three lines on `dotProduct_normal_eq_zero_of_mem_closedNbhd`, already in
    `Pencil/Motive.lean`. The sub-clause of the text below, that (a)'s first step is a lemma for
    the incidence at a link, was found stale (the closed-neighbourhood form is landed and (a) uses
    it) and is *not delivered*: no link lemma was added, and the question of one stays under
    *Blockers*. The text is as written before.
  - **(a) A general molecular framework is not a pencil realization.** In a pencil realization
    (`HasPencilPanelRealization G F normal point`), `point w ⬝ᵥ normal v = 0` for every `w` in
    `G.closedNbhd v`. At `w = v` it is a conjunct. At a link, the hinge is nonzero
    (`HasCoplanarPanelRealization`), lies in the panel of `v` and passes through `point w`, and
    `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint` (`Pencil/Statement.lean`)
    gives it. As `normal v ≠ 0`, the points of `v` and of any three of its neighbours are
    linearly dependent, and their `4 × 4` determinant is zero. So where a body has three
    neighbours, the point families of pencil realizations lie in the zero set of a nonzero
    polynomial, and a general molecular framework is not one. The first step is the lemma for
    the incidence at a link that *Blockers* proposes; its use at the ten call sites of
    `Pencil/Motive.lean` stays a question for the PI. The form of the last statement (the
    determinant, or a polynomial `P ≠ 0` as in `Graph.IsAdmissiblePicture.exists_mvPolynomial`)
    is the builder's to propose.
  - **(b) The count of parameters.** Under the hypotheses of
    `Graph.exists_mvPolynomial_finrank_liftingSpace_eq` (`G` simple, with a body, every closed
    neighbourhood of at least three members): `3 + G.deficiency 2 ≤ V(G).ncard`, with equality
    exactly when every closed neighbourhood has three members, that is, every body has degree
    two. Proof: `L(q)` lies in the heights that vanish off `V(G)`, a space of dimension
    `|V(G)|`. If every closed neighbourhood has three members, over an admissible picture their
    picture points are a basis of `K^3`, so every such height is in `L(q)`. If `v` has three
    neighbours, take `w` in its closed neighbourhood: at a general picture three other members
    have independent picture points, an affine function that vanishes at them is zero, and the
    height that is `1` at `w` and `0` elsewhere is not in `L(q)`. Then `thm:pencil-jj-equality`
    at a general picture. Helpers: `Graph.mem_liftingSpace` and
    `Graph.IsAdmissiblePicture.exists_mvPolynomial` (`MainComponent/Carrier.lean`).
  - **Where.** Lean: a new file that imports `MainComponent/Bridge.lean`, so that no existing
    file rebuilds. Nodes: (a) a lemma after `lem:two-pencil-extension-iff` in `pencil.tex`; (b) a
    corollary after `thm:pencil-jj-equality` in `sec:main-component-jj`. Neither has a row in
    slice 9's table: the chapter slice that takes its neighbour (item 5 for (a), item 6 for (b))
    takes it with the fate keep, and says so in its message.
  - **A remark with (b), prose only.** With `n = |V(G)|`, a molecular framework has `3n`
    parameters and the lifted pictures over a general picture `2n + 3 + def_2(G)`. This is
    `3n − Σ_v (deg v − 2)` when the partition into single bodies attains `def_2` (the count of
    Whiteley's lower bound, cited after `rlem:pencil-theorem-lower-bound`), and `2n + 3`, the
    frameworks with all points in one plane, when `def_2(G) = 0`. Examples (`3n`; over a general
    picture; all in one plane): `C_5` 15, 15, 13; `K_4` 12, 11, 11; `K_{2,3}` 15, 13, 13; the
    theta graph of the overview 18, 16, 15. The pencil realizations need not form one family:
    those of `K_{2,3}` with `x`, `y` and `z` on a line have 13 parameters too, and those of
    `K_{3,3}` not in one plane put each side on a line, 14 against 15. These are hand counts of
    the session of 2026-11-24, to be re-derived before they are written. (`dim L(q) = 3 +
    def_2(G)` at random rational pictures of ten small graphs, these among them: measured,
    script not retained.)
  - **Not in the item.** No statement on the dimension of a variety or on its irreducible
    components: the Lean uses no such notion, and what mathlib has at the pinned version was not
    checked. What the other families are, and which is largest, is open. It joins item 10's
    paragraph of open questions, and the overview chapter's sentence on all this is item 10's,
    as that chapter's prose is under the PI's read.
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
- **One hypothesis for the three steps of `thm:pencil-reduction`** (offered 2026-11-20, not
  answered). The cut and parallel steps assume the property at fewer bodies, the loop step at
  every smaller multigraph. The second form for all three reads more evenly and is a stronger
  theorem, so it needs a small edit to `Graph.pencil_reduction` and its one caller.
- **Lettered lists on the web.** plasTeX numbers a hand-labelled `enumerate` 1, 2, 3, so claims
  (a), (b), (c) of `thm:pencil-realization-theorem` show as 1 to 3 while the prose cites them by
  letter (`notes/FRICTION.md`, the `[blueprint]` entry). Renumbering the prose or a renderer that
  keeps the label: the PI's to say.
- **A lemma for the incidence at a link** (the coordinator's, 2026-11-24, untested, not asked).
  About ten calls in `Pencil/Motive.lean` build a closed-neighbourhood membership by hand
  (`Or.inr ⟨e, h⟩`) to read one incidence from `G.IsLink e u v`. One lemma, that linked bodies of
  a pencil realization are mutually incident, would shorten them. Item 14 (a) was to prove that lemma
  for its own use, but found the closed-neighbourhood form already landed and added none; the
  lemma and its call sites are still the question. The PI's own question
  (2026-11-24: "I wonder if all those could actually be simplified with a def and some API
  lemmas") is answered for the definition: no node (*Decisions*).

## Hand-off / next phase

**Next: item 14 (b), in a fresh session** (the PI, 2026-11-24): the parameter count and its
corollary node after `thm:pencil-jj-equality`, in `Parameters.lean`, with the prose remark. It is
still unassessed and uncompiled: assess whether it is one commit before starting.

**Beside it: the rest of item 2, the first stop with the PI**, in a fresh session. First the wording
of the read of 2026-11-24, applied and not yet read by the PI, is put to the PI (*Current
state*): the recast sentences, and the paragraph on why two-edge-connected. The PI reads on in
`blueprint/src/chapter/pencil-reduction.tex`, the pattern for the other four chapters, and
answers the questions under *Blockers*. Each change the PI asks of the exemplar is applied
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
