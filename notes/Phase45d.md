# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1, 14 and 15 of 16 landed. Item 1 is the reduction chapter, `pencil-reduction.tex`. Item 14, added
by the PI on 2026-11-24, is two new results on how large the pencil realizations are among the
molecular frameworks, and both halves are landed ((a), then (b)). Item 15 is the thirteen
one-sentence formalization notes of `pencil-d.tex`, all rewritten as prose (three commits,
2026-11-24); the PI has read none. **The next agent task is item 16**, added by the PI on
2026-11-24 for a fresh session: the reduction's induction over loopless multigraphs, the loops
handled once at the end (Lean and blueprint, one commit; its recipe is under the item). Item 2, the first stop with the PI, is under way beside it: the PI reads that chapter as the exemplar, and four rounds
of comments are applied. The third, 2026-11-24, put "mutually incident" in place of
"cross-incidences"; the fourth, the same day, rewrote the formalization note of base case (1), which
the PI approved; the third's recast sentences are not read. S18 and S19 are still to be asked.
Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**Item 14 is landed** (both halves, 2026-11-24; the PI added it, *Decisions*): two Lean results and
their nodes on how large the pencil realizations are among the molecular frameworks, all in
`MainComponent/Parameters.lean`. (a), node `lem:pencil-closed-nbhd-det`, is a lemma on four members
of a closed neighbourhood. (b), in `sec:main-component-jj` after `cor:pencil-jj-flat`, is the lemma
`lem:pencil-lifting-space-dim-le`, the corollary `cor:pencil-deficiency-count`
(`3 + def_2(G) ≤ |V(G)|`) and the remark `rem:pencil-parameter-count`, which counts parameters by
hand. None is one of the things the first stop holds back (another chapter, S18, S19, the moves of
item 4), and it edits neither the exemplar nor the overview chapter. The PI has not read the prose
of its three nodes and its remark (*Hand-off*).

**Item 15 is landed**, in three commits (2026-11-24). Commit (iii) took the notes after
`lem:pencil-d-lift-transfer`, `lem:pencil-d-lift-small`, `lem:pencil-d-lift-pendant-triangle` and
`lem:pencil-d-good-ear`. With them the notes after
`lem:pencil-d-chain-count`, `lem:pencil-d-two-stars`, `lem:pencil-d-ear-data`,
`thm:pencil-d-open-ear-four`, `lem:pencil-d-glued-ends`, `lem:pencil-d-planes-meet`,
`lem:pencil-d-polygon-normal`, `lem:pencil-d-polygons` and `thm:pencil-d-cycle` are prose now,
each read against its pin's body and found true. **The PI has read none of the thirteen.**
**The next agent task is item 16**, in a fresh session (the PI's choice, *Decisions*). **The
first stop, item 2,** begun 2026-11-20, goes on beside it.
It starts by putting to the PI the wording of the read of 2026-11-24, applied and described
below.
The PI's first two comments are applied: `thm:pencil-reduction` states its two base cases first
and its three steps after, and the overview follows; and the chapter has one subsection for each
of the five cases, in that order, with the lemmas on moving one side inside the cut's
(*Decisions*). The reduction chapter is
written (`blueprint/src/chapter/pencil-reduction.tex`, 699 lines, nine nodes, section label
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

**The fourth round, 2026-11-24: one note rewritten, and approved by the PI as the pattern.** The
formalization note after `lem:pencil-d-base-case` was one sentence of 71 words; it is now an
opening sentence and a paragraph for each of its two departures (the rank with one edge, the
deficiency with `m ≥ 2` edges), each saying what the proof does and then what the Lean does. Its
content and its three `\cref`s are unchanged. The rule it broke, and why it was written so, are in
`blueprint/AUTHORING.md` principle D, *A note is prose, not a slot* (*Decisions*). The thirteen
notes of the same shape in `pencil-d.tex` are rewritten on its pattern (item 15, landed). No gate
is added.

The work is blueprint text, with six exceptions the PI has agreed or will be asked: pins that
move with their nodes; the two near-empty Lean files folded into neighbours (agreed at the open);
S18 and S19 of design doc §6, put at the first stop; the one theorem renamed with the term
(*Decisions*); the new results and nodes of item 14, and the reduction's Lean of item 16, both
added by the PI. No main result's statement changes.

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
  five entries of `notes/IdeaBacklog.md`, checked present or added. From item 14: one sentence
  on how large the pencil realizations are among the molecular frameworks, and in the
  paragraph of open questions, what the other families of pencil realizations are.
- [ ] **11. Cold reads** of what is new prose, banked in `notes/pencil-read/`, and their fixes.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check.
- [x] **14. How large the pencil realizations are among the molecular frameworks** (landed, (a) and
  (b), 2026-11-24; added by the PI, *Decisions*; numbered after the close so that no item is
  renumbered, and landed before it). No main result's statement changes. Lean: all in
  `MainComponent/Parameters.lean`.
  - **(a) A general molecular framework is not a pencil realization.**
    `det_point_eq_zero_of_mem_closedNbhd`: in a pencil realization the points of four members
    of a closed neighbourhood have determinant zero.
    `Graph.exists_mvPolynomial_eval_point_eq_zero_of_hasPencilPanelRealization`: where
    `4 ≤ (G.closedNbhd v).ncard`, one polynomial `P ≠ 0` vanishes at the point family of every
    pencil realization. Node `lem:pencil-closed-nbhd-det`, after the remark that follows
    `def:pencil-nondegenerate`. *Not delivered*: the item's lemma for the incidence at a link,
    for which (a) had no use; the question stays under *Blockers*.
  - **(b) The count of parameters.** `Graph.injective_funLeft_domRestrict_liftingSpace` (helper),
    `Graph.finrank_liftingSpace_le_ncard` (`dim L(q) ≤ |V(G)|`, every picture, every field),
    `Graph.finrank_liftingSpace_eq_ncard_iff` (equality exactly when every height vanishing off
    `V(G)` is in `L(q)`) and `Graph.IsAdmissiblePicture.finrank_liftingSpace_eq_ncard_iff`
    (at an admissible picture, exactly when every closed neighbourhood has three members); then
    `Graph.three_add_deficiency_le_ncard` and `Graph.three_add_deficiency_eq_ncard_iff`
    (`3 + def_2(G) ≤ |V(G)|`, equality exactly when every body has degree two), by
    `thm:pencil-jj-equality` at a non-root over `ℚ`. Axioms: `propext`, `Classical.choice`,
    `Quot.sound`.
  - **Nodes of (b)**, in `sec:main-component-jj` after `cor:pencil-jj-flat` (not after
    `thm:pencil-jj-equality`: the corollary and the remark read after the flat corollary, and a
    sentence in the subsection's opening points to them): the lemma
    `lem:pencil-lifting-space-dim-le`, **added to the item** (the coordinator's call: its
    statements hold at every picture and over every field, so the corollary's node did not fit
    them), pinning the three `finrank_liftingSpace` declarations; the corollary
    `cor:pencil-deficiency-count`, pinning the two `three_add_deficiency` declarations; and the
    remark `rem:pencil-parameter-count`, prose only. Neither (a)'s nor (b)'s nodes has a row in
    slice 9's table: the chapter slice that takes its neighbour (that of `def:pencil-nondegenerate` for (a), item 6 for (b))
    takes it with the fate keep, and says so in its message.
  - **The remark** counts parameters (stated as not formalized): `3n` for the point families,
    `2n + 3 + def_2(G)` for the lifted pictures over a general picture (at most `3n`, equal
    exactly when every body has degree two), `2n + 3` for the families with all points in one
    plane, and `3n − Σ_v (deg v − 2)` where single bodies attain `def_2` (Whiteley's lower bound,
    cited as after `rlem:pencil-theorem-lower-bound`, no new reference). Examples (the three
    counts): `C_5` 15, 15, 13; `K_4` 12, 11, 11; `K_{2,3}` 15, 13, 13; the theta graph of the
    overview 18, 16, 15. The pencil realizations need not form one family: `K_{2,3}` with `x`,
    `y`, `z` on a line has 13 too; `K_{3,3}` not in one plane puts each side on a line, 14
    against 15. **These are hand counts**, derived by the coordinator and re-derived by the
    builder of (b); not machine-checked. (`dim L(q) = 3 + def_2(G)` at random rational pictures of
    ten small graphs: measured, script not retained.) *Not in it*: any statement on the dimension
    of a variety or its irreducible components (the Lean uses no such notion, and what mathlib has
    at the pinned version was not checked); what the other families are, and which is largest, is
    open, and joins item 10's paragraph of open questions. The overview chapter's sentence on all
    this is item 10's, as that chapter's prose is under the PI's read.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits; found the same day; numbered as item 14 was; the PI approved the pattern and asked for a fresh
  session, *Decisions*). Each is one sentence of 51 to 107 words, written under CLEANUP-42 round
  2's "one sentence per kept part". **The pattern** is the note after `lem:pencil-d-base-case` in
  `pencil-reduction.tex` (before and after: `git show 97668559`). The rule is
  `blueprint/AUTHORING.md` principle D, *A note is prose, not a slot*. **For each note:**
  - read the node's proof, then its row of `notes/Cleanup42.md` §2 (*Chapter:* and *Lean:*; the
    row numbers are below), then the pin's body, not its docstring;
  - write what the proof above does at the step, then what the formalization does, one departure
    at a time, each reason and its `\cref` in a sentence of its own, with an opening sentence
    only where there are two departures or more;
  - keep the content: no claim or `\cref` is added or dropped, and no statement, proof, pin,
    `\uses` or `\leanok` is edited. A note found false against the Lean is reported, not
    patched in passing.

  **Three commits, in the chapter's order**:
  - [x] (i) `lem:pencil-d-chain-count` (R-17), `lem:pencil-d-two-stars` (R-11),
    `lem:pencil-d-ear-data` (R-10), `thm:pencil-d-open-ear-four` (R-12). *Landed* 2026-11-24, no
    note false against its pin. *Seen, not changed*: the note of `-two-stars` gives only the
    inclusion of the kernel in the sum of the stars, as it did (the Lean proves the other from
    `ȳ ∧ ū = 0`); the third condition in the proof of `-open-ear-four` asks that `y_1`, `y_3` be
    independent, which the Lean's condition does not (it moves only "`W` is everything whenever
    it contains both stars" to the ear data), and no later step of that proof uses it. Both are
    for the slice that takes the node (item 7);
  - [x] (ii) `lem:pencil-d-glued-ends` (R-16), `lem:pencil-d-planes-meet` (R-15),
    `lem:pencil-d-polygon-normal` (R-3), `lem:pencil-d-polygons` (R-4), `thm:pencil-d-cycle` (R-5).
    *Landed* 2026-11-24, no note false against its pin. The note of `-glued-ends` has four
    departures, so it has an opening sentence and a paragraph for each;
  - [x] (iii) `lem:pencil-d-lift-transfer` (R-23), `lem:pencil-d-lift-small` (R-27, R-28),
    `lem:pencil-d-lift-pendant-triangle` (R-29), `lem:pencil-d-good-ear` (R-31, R-53). *Landed*
    2026-11-24, no note false against its pin. The notes of `-lift-small` and `-good-ear` have two
    and four departures, so each has an opening sentence and a paragraph for each. *Seen, not
    changed*: the last paragraph of the proof of `-good-ear` says that the statement of
    `lem:pencil-rigid-good-ear` gives `|X| ≥ 3` and `s(X) ≤ 1`, and part (iii) of the same proof
    derives both another way, so the proof has both routes that the note's first and fourth
    paragraphs compare. For the slice that takes the node (item 9, by its row of the table). The
    table also merges `lem:pencil-rigid-good-ear` into this node (row 126), and the note cites
    that lemma twice, so the merge rewrites the note.

  Gates: `blueprint/lint.sh`, `blueprint/verify.sh`, `notes/check-phase-note.py`. None reads a
  sentence's shape (the PI declined a gate), so the check is the re-read against the pattern.
  Each commit lists its notes under *Current state* as not read by the PI. Items 6, 7 and 9 then
  carry the thirteen as they are.
- [ ] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI
  2026-11-24, *Decisions*; numbered as items 14 and 15 were; one commit, in a fresh session).
  **Why.** Inside the induction a loop comes from one place: the parallel step contracts `e` and
  `f` alone, so a third edge between `u` and `w` becomes a loop at `u` (KT Lemma 6.2 never meets
  one: a minimal k-dof-graph has at most two edges on two vertices,
  `edgeSet_ncard_le_two_of_isMinimalKDof_of_ncard_two`). Contracting every `u`–`w` edge leaves no
  loop, so the induction needs no loop step and no count of edges. **Kept:** every main result's
  statement. The theorems still cover every multigraph, loops included, the project's convention
  since `body-bar.tex` (`rem:coplanar-conventions`; KT's multigraphs have none, §2.5, p. 654).
  - **Lean.** `Graph.pencil_reduction` (`Pencil/Grade/Reduction.lean`): no `hloop`; the
    conclusion and the hypotheses of `hcut` and `hparallel` are about loopless multigraphs; one
    strong induction on `V(G).ncard`. `hasGradedPencilRealization_of_not_simple`
    (`Pencil/Grade/Arms.lean`): contract `H' := G.induce {a, b}`; it is rigid by the argument
    inline in `hasGradedPencilRealization_of_ncard_le_two` (`isKDof_zero_of_parallel_pair` at two
    edges, then `deficiency_le_deficiency_of_le_vertexSet_eq`), one lemma for both if it extracts
    cleanly; one new lemma, that contracting an induced subgraph of a loopless graph leaves it
    loopless; hinges `e ↦ C_{B₁}`, every other edge of `H'` `↦ C_{B₂}` (base case (1)'s
    realization at `m ≥ 2` edges), the rest from the contraction; `hIH` asks looplessness. The
    loops lemma: `hasGradedPencilRealization_of_isLoopAt` and
    `deficiency_deleteEdges_singleton_eq_of_isLoopAt` (`Deficiency.lean`) taken from one loop to
    the set `L` of all loops, same proofs; `G ＼ L` is loopless, with the bodies of `G`. Names are
    the builder's call (a renamed pin re-aimed in the commit, and the docstring at
    `RigidityMatrix/Basic.lean:500`). `Graph.graded_pencil_realization_theorem`: the reduction at
    `G ＼ L`, then the loops lemma; a simple `G` is loopless, so the distinct conjunct takes `G`
    itself.
  - **`pencil-reduction.tex`.** The opening's count of cases and subsections; `thm:pencil-reduction`
    with two base cases and two steps, "smaller" gone, and its proof; the table and the paragraph
    after it ("The number of edges matters only at a loop"); the steps renumbered, cut (3) and
    parallel edges (4), at every "step (4)" and "step (5)" (base case (2)'s paragraph on why
    two-edge-connected among them). The parallel step contracts `G[{u, w}]`: its value at the
    partition into singletons is `D − m(D − 1) < 0`, read as base case (1) reads it (its
    formalization note has the Lean's departure; point to it, do not repeat it); `G/{u, w}` is
    loopless; the rank of `F_H` is base case (1)'s. The subsection "Step (3): a loop" becomes a
    subsection on loops before "The theorem": `lem:pencil-d-loop-case` keeps its label (item 12
    renames labels), retitled and stated for all loops at once, its one idea cited from
    `rem:coplanar-conventions`; its opening says where it is used (principle F). The theorem's
    proof applies it to `G − L`.
  - **`pencil-theorem.tex`.** The proof of `rthm:pencil-theorem-reduction` (its statement is
    unchanged); "Why every multigraph", whose list of where an edge is added loses the loop, **the
    PI's sentence in that paragraph kept word for word** (*Decisions*, third round); the figure's
    caption and `figures/pencil-reduction-cases.tex`, panels (ii) and (iv) (rebuilt with
    `figures/build.sh`, the PDF and SVG committed); the sentence "At a loop and at parallel edges"
    in the overview in dimension `d`; "Where the cases of the reduction are proved". Also
    `pencil-d.tex`'s paragraph "The reduction of `sec:pencil-reduction` gives a new edge a hinge at
    a loop, …". `formalization.yaml` and `README.md` name the five cases as Phase 44's record, and
    stay.
  - **It settles** the question of one hypothesis for the steps (offered 2026-11-20): both steps
    assume the property at loopless multigraphs with fewer bodies. Gates: a full `lake build` and
    `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/blueprint-deps.py`,
    `notes/check-phase-note.py`. The new prose joins what the PI reads in item 2.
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
- **Lettered lists on the web.** plasTeX numbers a hand-labelled `enumerate` 1, 2, 3, so claims
  (a), (b), (c) of `thm:pencil-realization-theorem` show as 1 to 3 while the prose cites them by
  letter (`notes/FRICTION.md`, the `[blueprint]` entry). Renumbering the prose or a renderer that
  keeps the label: the PI's to say.
- **Cold reads of prose a slice keeps** (offered 2026-11-24, not answered). Item 11's cold reads
  are of new prose, so a note or a proof carried with the fate "keep" has no reader due. Item 15
  rewrote the thirteen notes known (new prose now, so item 11's as it stands: the coordinator's
  reading); whether item 11 widens to the rest is the PI's to say.
- **A lemma for the incidence at a link** (the coordinator's, 2026-11-24, untested, not asked).
  About ten calls in `Pencil/Motive.lean` build a closed-neighbourhood membership by hand
  (`Or.inr ⟨e, h⟩`) to read one incidence from `G.IsLink e u v`. One lemma, that linked bodies of
  a pencil realization are mutually incident, would shorten them. Item 14 (a) was to prove that lemma
  for its own use, but found the closed-neighbourhood form already landed and added none; the
  lemma and its call sites are still the question. The PI's own question
  (2026-11-24: "I wonder if all those could actually be simplified with a def and some API
  lemmas") is answered for the definition: no node (*Decisions*).

## Hand-off / next phase

**Next agent task: item 16, in a fresh session**, one commit by its recipe (the reduction over
loopless multigraphs, the loops handled once; Lean and blueprint). It edits the exemplar at the
PI's request, as the rounds of item 2 did, so the first stop does not hold it back.
**With the PI: the rest of item 2, the first stop.** Item 15 is landed, and its thirteen
notes are new prose the PI has not read (*Current state*). The other open items wait on the
stop, on the PI or on the chapters. One that may not is item 8
(the two near-empty Lean files folded: agreed at the open, not among what the stop holds back,
one commit with a full build and lint). An agent could take it beside the read if the PI wants
that (the coordinator's reading, not asked, and not checked against the moves of items 6 and 7).
First the wording
of the read of 2026-11-24, applied and not yet read by the PI, is put to the PI (*Current
state*): the recast sentences, and the paragraph on why two-edge-connected; and, one line more,
that the prose of item 14's three nodes and its remark is new and the PI has not read it. The PI reads on in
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
