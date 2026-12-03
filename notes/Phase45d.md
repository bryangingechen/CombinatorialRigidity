# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1, 2, 3, 4, 5, 8, 14, 15, 16, 17, 18 and 19 (the last not adopted) of 21 closed. **The first stop is passed: on
2026-12-02 the PI signed off the reduction chapter, `pencil-reduction.tex`, as the exemplar**,
after six rounds of comments (*Decisions*). The pattern for the other four chapters is that file
with `blueprint/AUTHORING.md` principles A to F, which hold the rule of each round. **The
realizations chapter, `pencil-realizations.tex`, landed 2026-12-03 (item 5)**, the first written
from the pattern alone, and its two reads and a Lean audit are merged and acted on (item 11;
`notes/pencil-read/realizations.md`). **The next step is the merge of the reduction chapter's two
reads (item 11)**, whose reports the coordinator places; then the PI's short stop (item 21). On
2026-12-03 the PI adopted the
coordinator's three proposals on how the four chapters are written and read (*Decisions*): a short
stop after the realizations chapter (item 21), the three long chapters in several commits each
(*Architectural choices*), and two reads of each chapter at its completion (item 11). Plan and
the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**The next concrete step is the merge of the reduction chapter's two reads** (item 11): the
reports `notes/pencil-read/reduction-reader-a.md` and `reduction-reader-b.md`, which the
coordinator places, banked, merged and acted on in one commit (*Hand-off*). The realizations
chapter's two reads and its Lean audit are merged (`notes/pencil-read/realizations.md`,
2026-12-03): the chapter's opening, notation and lead-ins are rewritten, the audit's three
corrections are made, and one lost pin is restored. Then the PI's short stop
(item 21), and then the three long chapters, item 6 first. The moves of decision 4 are done
(item 4), but for one node that has no clean home (*Blockers*). Items 5 and 11 left eleven things
for the PI's stop (*Blockers*).

**The exemplar as signed off** has six rounds in it, each with its rule (*Decisions*;
`blueprint/AUTHORING.md` principles A, D and F): an induction states its base cases first, with
symbols for its sizes; one subsection to a case, each opening with where its result is used;
"mutually incident"; a formalization note is prose; one statement to a lemma, and the Lean
follows the text's simpler argument (item 17); objects do not act. One fact of it rests on a
command: the example in its paragraph on why two-edge-connected (two 5-cycles joined by an edge
and by a chain with five interior bodies) is in the class where the first five rows of the table
fail, by `printf 'Nhc?HC@@K??@?@??__G\n' | PYTHONHASHSEED=0 python3
notes/scripts/natural/shortrows.py --g6 --show 2`. The chain row then removes the chain, and the
bridge is by inspection.

**Prose the PI has not read**, for the stop at the close (the exemplar is read):

- of `pencil-theorem.tex`: the sixth round's rewording of "The reduction" ("Why every
  multigraph" and its next paragraph, the case "The loops"); "Mutually incident bodies" and its
  lemma, the reduction's proof with its case "The loops", the figure's caption, the
  dimension-`d` paragraph, "Where the cases of the reduction are proved", "What is new" (read
  by the coordinator on 2026-12-02, who would pass them);
- elsewhere, not read by the coordinator on 2026-12-02 either: about thirty recast sentences of
  `pencil.tex` and `pencil-d.tex`; the thirteen notes of item 15; item 14's three nodes and its
  remark. Item 11's cold reads take these with their chapters, and item 13 puts the list to the
  PI.

- of `pencil-realizations.tex` (item 5, and item 11's merge of its reads), the whole chapter.
  As item 11 left it: the opening, with the paragraph on the two comparisons at `d = 3` and its
  table, the three paragraphs of notation (the degree, the polar, the join sign, `C(x, y)`, the
  frameworks of earlier chapters), each subsection's opening and each lead-in, the remark's two
  paragraphs, the four formalization notes, the paragraphs after `def:pencil-d-realization` and
  after `def:pencil-d-nondegenerate`, the Whiteley paragraph, the cycles. Every statement was
  rewritten by item 5 but those of `lem:pencil-d-point-configuration` and
  `lem:pencil-d-two-pencil-extension`; item 11 reworded thirteen (the kind-name, "of rank", "in
  dimension `d`" after "Let `d = 3`"), and two of them say more exactly what their pins say
  (`lem:cycle-pencil-realization`: rigid on `V(G)`; part (1) of
  `lem:pencil-d-point-configuration`: the rows span the same space). The proofs of
  `lem:pencil-self-dual` and `lem:pencil-d-point-configuration` are reworded.
  Of `pencil-theorem.tex` with it: the theorem's Lean note, "Where the details are" with three
  rows of its table, the sentences before the dictionary (item 5); the degree, before the
  definition of nondegeneracy, the proof of `lem:pencil-lifted-lose-nothing` (`∧` for `∨`), the
  sentence on the bound `4 - |S|` (item 11). Of the old chapters: the openings of `pencil.tex`
  and of `sec:pencil-d-nondegenerate`.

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
- **The three long chapters land in several commits each** (the PI, 2026-12-03; *Decisions*).
  Items 6, 7 and 9 each open with one commit, by one hand, that creates the file with the
  chapter's opening and each subsection's first paragraph (principle F); then one commit to each
  group of subsections moves that group's environments out of the old files and writes the rest
  of its text. Item 5 is one commit. The gates are green at every commit, and each commit's
  message accounts for the rows of its group. Sizes of the old text, as the proposal of
  2026-12-02 counted them (not re-counted): about 800 lines for item 5, and about 2,400, 5,000
  and 2,500 for items 6, 7 and 9; the exemplar is 700 lines.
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
  its new prose (section 6's paragraph, section 8's sentence, section 9's additions) is item 10.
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

- [x] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). Landed:
  `lem:pencil-cut-nondegeneracy` merged into `lem:pencil-d-cut-reposition` as its case at
  `d = 3`; `lem:pencil-contraction-deficiency` moved to `molecular-induction.tex`;
  `def:pencil-rank-hypothesis` and `lem:pencil-d-two-pencil-extension` left for item 5
  (*Hand-off*).
- [x] **2. The first stop with the PI.** The reduction chapter read as the exemplar, 2026-11-20
  to 2026-12-02, in six rounds (*Decisions*): the induction restated, base cases first; one
  subsection to a case; "mutually incident"; the base case's formalization note as prose; the
  fifth, with item 17; the sixth, objects that act. **Signed off by the PI 2026-12-02.**
- [x] **3. S18 and S19** (design doc §6), approved by the PI 2026-12-02. Landed, one Lean commit
  each: S18 the lemma `Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected` at its four sites;
  S19 the two contraction corollaries take `G.Simple`, not the standing hypotheses (statements and
  blueprint nodes restated; the proofs used `hG.simple` alone).
- [x] **4. The moves of decision 4 that no chapter slice makes** (landed 2026-12-03). In
  `deficiency.tex`, two closing subsections: `sec:main-component-sparse` (the label moved with
  it) has nine partition lemmas and the note, with `def:crossing-edges-within` and
  `lem:partitionDef-merge` brought from `jacobs.tex` so that `lem:deficiency-merge-rigid`, and
  `lem:deficiency-core-bound-d` which uses it, sit there too; `sec:molecular-deficiency-chains`
  (new) has the two chain lemmas. `lem:deficiency-additive-core` follows
  `lem:pencil-contraction-deficiency`. `sec:pencil-d-deficiency` keeps its three core lemmas,
  retitled. The other rows of the eighteen: one moved by item 1, `lem:screw-embedding-rank` waits
  (*Blockers*), item 5 has one, item 10 two. The two dead pins went on 2026-11-08 (`f0c2f898`).
- [x] **5. Pencil realizations** (`pencil-realizations.tex`, label `sec:pencil-realization`;
  sections 1 to 3; landed 2026-12-03, one commit). Seventeen nodes in six subsections: the
  realizations in dimension `d` and with points; the polarity; the deficiency rank and the two
  forms of claim (b); a hinge in two pencils, with item 14's `lem:pencil-closed-nbhd-det` (fate
  keep); nondegenerate realizations (both definitions, the two necessary conditions, the
  comparison at `d = 3`); the cycles. Merged, each after reading
  both: `def:extensor-through-point` and `lem:extensor-through-flat-point` into
  `def:extensor-through-flat`; `def:pencil-rank-hypothesis` into `def:pencil-d-rank-hypothesis`;
  the two transport lemmas into `lem:pencil-self-dual`; `lem:two-pencil-extension` and `-iff` into
  `lem:pencil-d-two-pencil-extension`; `def:pencil-nondeg-realization` into
  `def:pencil-nondegenerate`. Dropped: `lem:coplanar-hinges-concurrent`,
  `lem:cycle-coplanar-realization`, `def:pencil-claims`. Not merged:
  `def:pencil-distinct-realization` (*Blockers*). Left for item 9:
  `lem:pencil-d-nondegenerate-maps` and `-feasible`, which use the embedding.
- [ ] **21. The stop at the realizations chapter**, a short one (the PI, 2026-12-03,
  *Decisions*). The PI reads `pencil-realizations.tex` after item 5 and its two reads, before
  the three long chapters are written: it is the first chapter written from the pattern with no
  round of the PI's, and the smallest. Items 6, 7 and 9 wait on it.
- [ ] **6. Lifting pictures** (`pencil-lifting.tex`; section 4 and section 8's embedding), in
  several commits (*Architectural choices*). With
  it the four pairs of MERGE's list (a), and the mark on `lem:pencil-d-lift-realization` if that
  node lands here and not in item 9. Also item 14's three nodes of `sec:main-component-jj`
  (`lem:pencil-lifting-space-dim-le`, `cor:pencil-deficiency-count`,
  `rem:pencil-parameter-count`), with the fate keep.
  *From item 5*: `pencil.tex` is one subsection, the sketch of lifting
  (`sec:pencil-main-component-route`); the note after `lem:pencil-d-point-configuration`, on
  labels that are not edges (row 7 of `sec:pencil-d-realization`), merges into the note on the
  ambient sets when this item writes it.
- [ ] **7. The induction on lifted pictures** (`pencil-induction.tex`; section 6), in several
  commits (*Architectural choices*), or two chapters, the steps and then the case analysis, if
  it runs long. With it: the
  four derived chain-step nodes merged (list (b)); the radical bound as its own lemma (list (c));
  the two new nodes of decision 6; the sentences of list (d) that live in these sections; why
  `d + κ ≤ 6`, in three sentences, at the stars-three node (decision 8, item 7).
  *From item 15, seen and not changed*: the note of `lem:pencil-d-two-stars` gives only the
  inclusion of the kernel in the sum of the stars (the Lean proves the other from
  `ȳ ∧ ū = 0`); the third condition in the proof of `thm:pencil-d-open-ear-four` asks that
  `y_1`, `y_3` be independent, which the Lean's condition does not, and no later step of that
  proof uses it.
- [x] **8. The near-empty Lean files folded.** `Graph.closedNbhd_cycle_subset` into
  `Grade/Chain.lean`, `induce_splitOff_ear` into `MainComponent/Ear.lean` (a new section),
  `exists_contragredient_linearEquiv` into `Grade/Arms.lean`; each moved unchanged, the three files
  deleted, imports and live pointers re-aimed; `Motive.lean` now imports what `Arms` gave it.
- [ ] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's
  lifts), in several commits (*Architectural choices*). The old three files are empty after its
  last commit and are deleted there, with their `main.tex` lines.
  *From item 15, seen and not changed*: the last paragraph of the proof of
  `lem:pencil-d-good-ear` says that the statement of `lem:pencil-rigid-good-ear` gives
  `|X| ≥ 3` and `s(X) ≤ 1`, and part (iii) of the same proof derives both another way. The
  table merges `lem:pencil-rigid-good-ear` into this node (row 126), and the node's note cites
  that lemma twice, so the merge rewrites the note.
  *From item 5*: `lem:pencil-d-nondegenerate-maps` and `-feasible` (rows 92 and 93, fate keep)
  are left in `sec:pencil-d-nondegenerate`, as they use the embedding of item 6's chapter; their
  statements still say "nondegeneracy-feasible".
- [ ] **10. The new chapter's own edits**: section 6's paragraph on three or four interior bodies
  by the radical argument; section 8's sentences on the range and on `d = 7`; section 9's
  additions (that the pairing proof existed, its idea, a link to the last commit that formalized
  it; the paragraph of open questions, decision 9; the Maxwell–Cremona and Whiteley's-count
  remarks the table moves there); its guide to the details re-aimed at five chapters. Decision 9's
  five entries of `notes/IdeaBacklog.md`, checked present or added. From item 14: one sentence
  on how large the pencil realizations are among the molecular frameworks, and in the
  paragraph of open questions, what the other families of pencil realizations are.
- [ ] **11. Two reads of each rebuilt chapter, of the whole chapter, at its completion** (the
  PI, 2026-12-02 and 2026-12-03, *Decisions*; they were cold reads of new prose only, at the
  end), so that a read's findings reach the next chapter's builder; banked in
  `notes/pencil-read/`, with their fixes. The first reader is the cold reader of design doc §4.
  The second is given the exemplar and the PI's six rounds
  (`notes/pencil-read/exemplar-rounds.md`), and reads for what those rounds
  found, which the five cold reads of `pencil-theorem.tex` did not report. The reduction
  chapter's reads run beside item 5's (the coordinator's scheduling). A carried note or proof
  is read with the rest: the thirteen notes of item 15, item 14's three nodes and its remark,
  and the exemplar's prose of the fifth round and of item 17 among them.
  *Done for the realizations chapter (2026-12-03)*: the two reads and a Lean audit of its
  statements against their pins, banked with their merge, `notes/pencil-read/realizations.md`,
  in which each finding is fixed or recorded; the fixes are in the chapter and, where it tells
  the same thing, the overview. *Open*: the reduction chapter's two reads (*Hand-off*); the
  reads of the three long chapters, each at its completion.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check.
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the
  PI, landed 2026-11-24 in two halves; *Decisions*). Lean in `MainComponent/Parameters.lean`.
  (a) The node `lem:pencil-closed-nbhd-det`, after the remark that follows
  `def:pencil-nondegenerate`. (b) `lem:pencil-lifting-space-dim-le` (`dim L(q) ≤ |V(G)|`),
  `cor:pencil-deficiency-count` (`3 + def_2(G) ≤ |V(G)|`, equality exactly when every body has
  degree two) and `rem:pencil-parameter-count`, in `sec:main-component-jj`. None has a row in
  slice 9's table: items 5, 6 and 9 name the slice that takes each, with the fate keep. The
  remark's counts are hand counts, stated as not formalized (`dim L(q) = 3 + def_2(G)` at random
  rational pictures of ten small graphs: measured, script not retained). It makes no statement
  on the dimension of a variety; what the other families are joins item 10's open questions.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits). The pattern is the note after `lem:pencil-d-base-case`
  (`git show 97668559`), the rule `blueprint/AUTHORING.md` principle D, *A note is prose, not a
  slot*; no gate reads a sentence's shape (the PI declined one). Each note was read against its
  pin's body, and none was false. What the read saw and did not change is with items 7 and 9.
- [x] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI,
  landed 2026-11-24, one commit; *Decisions*). `Graph.pencil_reduction` is one strong induction
  on `V(G).ncard` over loopless multigraphs; `Graph.graded_pencil_realization_theorem` realizes
  `G ＼ L` and gives the loops their hinges (the pin of `lem:pencil-d-loop-case`). No main
  result's statement changed.
- [x] **17. The parallel-edges step: the contraction alone, and the rank by motions** (added at
  the fifth round, landed 2026-12-02, one commit; S21 of design doc §6; *Decisions*).
  `hasGradedPencilRealization_of_parallel` (`Grade/Arms.lean`; it was `…_of_not_simple`, with no
  alias, and closed logs keep the old name) takes two edges joining `a ≠ b` and a realization
  of the contraction; its rank is an equality, by
  `BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify` (its home:
  `notes/FRICTION.md`'s `mirror-candidate` entry). The node's proof is told by motions.
- [x] **18. Lettered lists on the web** (the PI, 2026-12-02; landed 2026-12-03, one commit).
  `blueprint/src/templates/Lists.jinja2s`, named by `extra-templates=templates` in `plastex.cfg`,
  prints a labelled item's label for `enumerate` and `itemize`; all 24 show as written, the prose
  is untouched, unlabelled lists render as before (layout not seen). No `lint.sh` check: no form is left to forbid
  (`blueprint/SETUP-AND-PITFALLS.md` *Pitfalls*; the `[blueprint]` entry is resolved).
- [x] **19. A lemma for the incidence at a link**: not adopted (2026-12-03). Witness: `theorem
  dotProduct_point_eq_zero_of_isLink` (the one-line proof elaborates) at all eleven calls of the
  shape in `Pencil/Motive.lean` built clean, but the calls fell from 13 lines to 11 and the file
  grew from 936 to 944 lines (the lemma and its docstring cost ten); Lean put back, no pin.
- [ ] **20. Objects that act, in the rest of `pencil-theorem.tex`** (the PI's sixth round,
  2026-12-02; the scope is the coordinator's, *Blockers*). The rule: `blueprint/AUTHORING.md`
  principle A, *Objects do not act*. The pattern: the exemplar and "The reduction". Left in the
  chapter: 52 uses of "asks", eight of them "asks nothing", and the verbs beside it
  (`notes/FRICTION.md`, the open `[blueprint]` entry, has the counts and the grep). One commit,
  each sentence re-derived from its mathematics and not replaced by pattern, after the PI has
  read the pattern. Items 5 to 9 apply the rule to the prose they carry, and item 11's cold reads
  check it. The chapters outside Phase 45 are that entry's, at the PI's word.
- [ ] **13. The close of 45d and of Phase 45**, the last stop. Condition: the three old files
  gone; every row of the table placed by its fate or reported; lists (a) to (f) of MERGE's
  hand-off discharged; the gates green on a full build; the 21 main results of
  `formalization.yaml` printing the axioms of Phase 44's close; `intro.tex`, `README.md` and
  `home_page/index.md` re-summarized; the queue row's `done` set, the row the PI's to flip.
  At the stop the PI is given the list of prose not yet read (*Current state*).

## Blockers / open questions

No blocker. The first stop is passed. Open, for the PI:

- **`lem:screw-embedding-rank` has no clean home of the two the table names** (item 4). Its proof
  and its pin use `lem:case-II-placement-old-rows-extract` (`genericity-and-count.tex`, in the
  algebraic induction), which comes after `body-hinge.tex` and `rigidity-matrix.tex`. It stays in
  `sec:pencil-d-stable`. The choices: after that lemma; with its four users in the lifting chapter
  (item 6); or `rigidity-matrix.tex`, with that step (the screw assignments constant on a connected
  `V(G)`) counted directly, in the text and the Lean.

- **A finding of principle D** (*The simpler argument wins*), from re-reading
  `fmlnote:singleton-bound-split` as it moved: the proof sums singleton values over the parts, and
  the Lean splits off one part and inducts on the rest. Whether the text's argument is the simpler
  one, and so a Lean change, is the PI's call. The note now gives one idea a sentence.

- **Item 19's verdict rests on a test the item did not state.** The item's condition was that
  the lemma shorten the calls; the coordinator's prompt had the builder count the file's lines.
  The calls did get shorter (13 lines to 11, each without its hand-built `Or.inr ⟨e, h⟩`), and
  the file longer by eight (the lemma and its docstring). Whether to adopt it after all is the
  PI's, at item 21's stop; it is one small commit, and the witness is in `c7278607`'s message.

- **The labelled lists' layout on the web has not been seen by anyone** (no browser renders on
  the agents' machine; item 18's CSS is by the rules). The PI's eye at the next stop (item 21), on
  `thm:pencil-realization-theorem`.

- **Three points the sign-off did not speak to** (put on 2026-12-02, not answered). The
  coordinator reads them as settled as the
  text has them; that reading is the coordinator's, not the PI's words. The exemplar's length,
  its one-paragraph "At `d = 3`" closings, and "in every dimension" in the theorem's title.
  The line of *Objects do not act* as principle A draws it (a map takes, an edge joins its
  ends, a lemma gives, a step of an induction removes or applies, a section proves). And "ear
  decomposition", once, in the paragraph on why two-edge-connected, against design doc §5.2.
  Item 20 and the slices follow the exemplar on all three.

- **`def:pencil-distinct-realization` is not a case of `def:pencil-d-distinct-realization`**
  (item 5; the table merges the pair under Q1). The first requires independent points at every
  edge and the second independent normals. On one framework these are two conditions, and the
  two existence statements are equivalent only by the polarity
  (`lem:pencil-d-rank-agrees-three`). So they are two nodes, as the two definitions of
  nondegeneracy are. The PI's call at item 21: two nodes, or one that defines both forms of
  claim (b).

- **Round five's "one statement to a lemma" against decision 1's "both pins on one node"**
  (item 5). `def:pencil-d-rank-hypothesis` states its definition twice, in dimension `d` and
  with points at `d = 3`, and `def:extensor-through-flat` for a subspace and for a vector;
  `lem:pencil-d-two-pencil-extension` keeps its three parts, with a clause at `d = 3` in part
  (2), and has nine pins (item 11 put back the one that the merge lost). The PI's eye at item 21.

- **Two simplifications seen in item 5**, recorded and not acted on (design doc §6, S22 and
  S23): the `d = 3` biconditional on a hinge in two pencils is a second proof with no caller,
  and `exists_coplanarPanelRealization_cycle` has neither a caller nor a node. S22 is corrected
  by item 11: the half with callers is pinned again, and the node's note tells the two proofs
  apart.

- **Eight things from the reads of the realizations chapter** (item 11;
  `notes/pencil-read/realizations.md`, P1 to P8, with the readers' places). Each would change a
  node, a statement, a pinned passage or a term, so the wording is fixed and the rest is the
  PI's, at item 21:
  1. The term "pencil realization with points". The kind-name is now one phrase, set off from
     its data; whether it keeps this name is the PI's, as "mutually incident" was.
  2. Mutual incidence at adjacent bodies has no numbered statement. Part (2) of
     `lem:pencil-d-point-configuration` states `b_w ∈ Π_v` under independent normals, which
     neither its pin nor its proof needs. To choose: restate the part, or a lemma of its own.
  3. The proof of `lem:pencil-self-dual`, a finding of principle D (design doc §6, S24): it
     factors extensors, as the Lean does, where the polar form gives the lemma in two lines for
     hinges as subspaces.
  4. S22: the clause at `d = 3` of the lemma on a hinge in two pencils is proved beside the
     general part (2), and neither is derived from the other.
  5. Pinned material that no proof uses, six places: the cycles lemma; the lemma on four points
     of a closed neighbourhood, and its polynomial; the reading at `d = 2`; the remark's second
     paragraph; the remark and one passage that defend the definitions; two statements in the
     Lean's shape. Nine of the chapter's 51 pins are outside every main result's closure, the
     restored one among them: its callers are the formalized examples.
  6. Order within the chapter: `lem:pencil-d-point-configuration` is 200 lines before the
     definition whose realizations it describes, and the chapter ends on an example.
  7. Symbols: one for the closed neighbourhood and one for its bodies of degree at least
     three, in the chapter and the overview; `S` in two senses.
  8. A node for "a nonzero extensor determines its hinge" in every dimension, which the Lean
     has, unpinned.

## Hand-off / next phase

**The next commit is the merge of the reduction chapter's two reads (item 11)**: the reports
`notes/pencil-read/reduction-reader-a.md` and `reduction-reader-b.md`, which the coordinator
places unchanged, are banked, merged in a file `notes/pencil-read/reduction.md` and acted on, in
one commit, on the pattern of `notes/pencil-read/realizations.md`. The exemplar is signed off. So
that commit fixes only what is false as written, or stale against the realizations chapter as
item 11 left it, and records the rest for the PI. Then the PI's short stop (item 21): the
realizations chapter, the layout of the labelled lists on the web, item 19's verdict, and the
*Blockers* of items 5 and 11. Then item 6, in several commits (*Architectural choices*).

**A chapter's builder reads first** `pencil-reduction.tex` whole, `blueprint/AUTHORING.md`
principles A to F, and what the reads of the realizations chapter found most
(`notes/pencil-read/realizations.md`, L3: eight rules, among them a kind-name in one phrase, the
terms of earlier chapters glossed in the notation paragraph, a table where definitions run in
parallel, and the pinned names compared before and after a merge). Where the chapter tells what
`pencil-theorem.tex` tells, the builder changes both in one commit. **What items 5 and 11 leave
the later builders**: item 6's note on the ambient sets also takes three ambient points of the
audit (the merge file, L1). `pencil.tex` is one subsection, the
sketch of lifting (`sec:pencil-main-component-route`), for item 6. The note after
`lem:pencil-d-point-configuration`, on labels that are not edges, merges into the note on the
ambient sets when item 6 writes it. `sec:pencil-d-nondegenerate` keeps
`lem:pencil-d-nondegenerate-maps` and `-feasible` under a short lead-in, for item 9; their
statements, and the rest of the old chapters, still say "nondegeneracy-feasible", "generic" and
"hub", which the dictionary of the overview's section 9 carries until item 10.

After Phase 45: PENCIL-FIGURES and PENCIL-NONDEG, then ORIGAMI (design doc §9.4; the queue).

## Decisions made during this phase

- **The open (2026-11-18, with the PI; words in design doc §1).** The push is held; the queue row
  stays attended; S18 and S19 go to the first stop as §6 has them; the two one-declaration Lean
  files are folded in this sub-phase.
- **Item 1, the reduction chapter.** `sec:pencil-reduction` is the new chapter's label, with
  `sec:pencil-d-reduction` absorbed. `lem:pencil-cut-nondegeneracy` is a case of
  `lem:pencil-d-cut-reposition`, both proofs read (the node's note says what the `d = 3` Lean
  does not ask). The rank definition and the hinge in two pencils wait for the realizations
  chapter, where the new chapter first uses them. `lem:pencil-contraction-deficiency` sits after
  `lem:rigidContract-isMinimalKDof`.
- **Item 2, the six rounds and the sign-off (2026-11-20 to 2026-12-02): moved, as written, to
  `notes/pencil-read/exemplar-rounds.md`**, with the PI's words on scheduling (S18, S19, items
  8, 11, 13, 17, 18 and 19) and on the dictionary; a citation of *Decisions* for one of them is
  to that file. The rules they made: an induction states its base cases first, with symbols for
  its sizes; one subsection to a case, each opening with where its result is used (principle
  F); "mutually incident"; a note is prose, and no prose gate without evidence (principle D);
  one statement to a lemma, and the Lean follows the text's simpler argument (principle D);
  objects do not act (principle A).
- **Item 14 added (the PI, 2026-11-24).** The PI asked, of the pencil and molecular theorems: "is
  it easy to see that there are many molecular configurations that are non-pencil (e.g. do we
  know the dimension of such configurations?)". Of the answer (a general one is not; `2n + 3 +
  def_2(G)` parameters over a general picture): "I think it could be worth stating and
  formalizing this." Of two Lean results and their nodes, with no statement on the dimension of
  a variety: "Yes, let's add it as a new 45d item. I guess we can start it in a fresh session
  rather than this one." So 45d has new mathematics, which its open did not plan.
- **Item 16 added (the PI, 2026-11-24).** Asked how loops reach step (3), the PI was shown the
  parallel step's third edge, and a loopless induction. The PI: "Yes, I think dealing with loops
  all at once rather than carrying them through the induction is better." Asked whether to state
  everything for loopless multigraphs, shown that the earlier chapters admit loops throughout:
  "Great, let's go with the project convention so far then. Let's add it as a new item, but
  we'll do the commit in a fresh session." So the main results keep loops, and item 16 has its
  recipe.
- **Item 16, the builder's calls (2026-11-24).** The loop lemma takes any set `L` of loops; one
  lemma gives the rigidity of two bodies joined by two or more edges, for the base case and the
  parallel step; four passages now say "every loopless multigraph". The parallel step's proof
  does not claim that KT's minimal graphs never meet a third edge.
- **How the four chapters are written and read (the PI, 2026-12-03).** At the open of a
  coordinating session the coordinator put its three proposals of 2026-12-02 as one question,
  each a choice, beside "Decide at item 5". The PI chose all three: "(a) A third, short stop",
  "(b) Subsection-group commits", "(c) Cold reads per chapter". So the plan of design doc §9.3
  changes: item 21; items 6, 7 and 9 in several commits (*Architectural choices*); item 11 at
  each chapter's completion, with a second reader. That item 5's reads precede the stop, and
  that the reduction chapter is read beside it, are the coordinator's.
- **Item 5, the builder's calls (2026-12-03).** Nondegeneracy is defined in the realizations
  chapter, in both forms, with the two necessary conditions and the comparison at `d = 3`: the
  theorem's statement and the examples of section 3 are its first users, and
  `lem:pencil-d-point-configuration` uses the closed neighbourhood. The conditions of
  `def:pencil-d-nondegenerate` are numbered (i) to (iii) as the overview's section 8 numbers
  them, and five ordinal citations in `pencil-d.tex` follow. `fmlnote:pencil-claims` sits at the
  definition of the deficiency rank, cited from the theorem's Lean note (the table: in that
  note). The subsections keep the old labels that other chapters and docstrings cite.
- **Item 11, the realizations chapter's merge: the builder's calls (2026-12-03).** The chapter
  opens with a table of the four definitions and the lemma that compares each pair. "Form" is
  kept for the two forms of claim (b) and for the polar form, and
  `lem:pencil-d-rank-agrees-three` is retitled "Claims (a) and (b) in dimension three". The lost
  pin is back on `lem:pencil-d-two-pencil-extension`. The cycle lemma says "rigid on `V(G)`"
  now, and does not wait for item 6's note. Four findings were judged wrong in their reason and
  fixed in their sentence (the merge file, J1 to J4). The overview's four `∨` are `∧`.
