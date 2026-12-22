# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1 to 6, 8 and 14 to 39 of 39 closed (the PI reopened 19 as item 22). **The
reduction chapter, `pencil-reduction.tex`, is the exemplar** (signed off 2026-12-02,
*Decisions*): the pattern for the other four chapters is that file and the rebuilt realizations
chapter, with `blueprint/AUTHORING.md` principles A to F. The realizations chapter landed
2026-12-03 (item 5); item 21's stop rewrote both (items 22 to 29). **The PI's read of the two
(item 30) is done (2026-12-08 to 19)**: the openings by a rule on trial (item 32); the
realizations chapter rebuilt on another outline, by rules the PI has kept, and passed whole (item
35); the reduction chapter read, with one point, that its comments at `d = 3` go in a subsection
of their own (item 36, landed 2026-12-19). **The three long chapters are released, and the first,
`pencil-lifting.tex`, is written** (item 6, 2026-12-19 to 21), in seven subsections and six
groups of commits (`notes/pencil-read/lifting.md`); `pencil.tex` is deleted. The PI read group 1
and item 36's subsection (2026-12-20), with one point, the remark `rem:pencil-why-lifting`, and
groups 2 to 6 (2026-12-21), with a wish for figures. Not read by the PI: item 38, the overview's
paragraph on why the proof uses lifted pictures; items 37 and 39, on dimension two (39, the Lean
change, landed 2026-12-21). **The lifting chapter's two reads are acted on**, in two text
commits and one of shorter Lean proofs (item 11, `notes/pencil-read/lifting-reads.md`). **The induction
is open** (item 7), as two chapters, with their openings and an outline in eight groups
(`notes/pencil-read/induction.md`); group 1's first commit is landed. **Next: its second, "Chains".**
Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**The two written chapters are read by the PI (item 30, 2026-12-08 to 19).** The realizations
chapter, rebuilt on another outline (item 35; 1,121 lines for 1,404), is read whole and passed,
its builders' thirty-seven calls standing (`realizations.md`, *The rebuild, (a)* to *(e)*). The
reduction chapter is read in its second version, with one point, which item 36 made: "Dimension
three", its last subsection, which the PI read on 2026-12-20 (`reduction.md`, *Dimension three, a
subsection*, with the coordinator's six calls). The PI's words at each part:
`item30-the-pi-read.md`, and for the stop of item 21, `item21-for-the-pi.md`.

**Item 6 is landed (2026-12-19 to 21)**: `pencil-lifting.tex` is whole, with its opening, seven
subsections and thirty-six nodes, the note on the ambient sets, which the other pencil chapters
cite, dimension two told once, and each result at `d = 3` beside the overview's statement.
Seventeen nodes of the old chapters are merged or dropped, and `pencil.tex` is deleted. The
plan, the decisions C1 to C25 and the account of each commit, with its calls, are
`notes/pencil-read/lifting.md`. Groups 3 to 5 and item 37 are verified (C14, C17, C19, C21, C22);
of group 6 the coordinator read the statements against their pins (2026-12-21). Item 39 is landed
(2026-12-21). **Item 11's reads of it are acted on (2026-12-21)**: neither reader found a false
theorem, formula or number. The chapter has 2,579 lines, where it had 2,833, with one new example,
an admissible picture that is not regular, and two shorter Lean proofs, with which the pairing of
lines goes (`lifting-reads.md`, with the calls and the list of new prose).

**What the stop has changed in the pattern**, for every chapter's builder, beside the exemplar
(which shows those that apply to it, since item 28; the realizations chapter shows the one
name and the symbols, since item 26): at `d = 3` a pencil
realization has one name, with its points as data (the term "pencil realization with points"
goes); the comments at `d = 3` are a subsection of the chapter, as in the realizations chapter,
and not a paragraph after each proof (the PI, 2026-12-19; item 36 does it in the exemplar);
`N[v]` and `N_{≥3}[v]` for the closed neighbourhood and its bodies of degree
at least three, `T` for a set of bodies, `S` for motions; a formalization note says what the
proof does, what the formalization does, and why; the text's simpler argument is told even
where the Lean cannot follow it, with a note that gives the reason (7.2); sizes in symbols
wherever a sentence is matched against an item of a theorem, and a symbol for an object named
twice, such as a realization `(C, b, Π)` with `R(G, C)` and `Z(G, C)` (2026-12-18); a term of an earlier chapter
glossed at its first use, and no longer in "Throughout" (item 32); a fact told once, and a subsection's opener that
does not give the proof; "hinge" for its extensor, said once, in the reduction chapter; "Let `d ≥ 3`"
in every statement; a title says "in every dimension" only where a separate statement at
`d = 3` stands beside it; the line of *Objects do not act* as principle A has it; no target
for a chapter's length; kept by the PI on 2026-12-19, after item 35's chapter: the main line
first, the text's objects a paper's (`A_e`, inclusions, triples), one level of roadmap; and a
term for a construction or an idea that the text repeats in words (the PI, 2026-12-19).

**The exemplar** has the six rounds of the sign-off in it, each with its rule (*Decisions*,
item 2; `blueprint/AUTHORING.md` principles A, B, D and F). **One fact that item 28 cut
from it rests on a command**: the example of its paragraph on why two-edge-connected (two
5-cycles joined by an edge and by a chain with five interior bodies, whose ends are not the
edge's: item 11 added that clause from the graph the command names) is in the class where the
first five rows of the `d = 3` table fail, by `printf 'Nhc?HC@@K??@?@??__G\n' |
PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --g6 --show 2`. The chain row then
removes the chain, and the bridge is by inspection. Item 10 moves the example, as written, to
the overview (its entry has where the cut sentences are).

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

- of `pencil-realizations.tex`: item 37's sentence after `def:pencil-d-realization`; the PI has read
  the rest whole (item 35). Of `pencil-theorem.tex` with it: item 37's sentence in section 8's
  paragraph "Pencil realizations in dimension `d`"; the citations that item 35 re-aimed
  (`realizations.md`, *The rebuild, (a)*, *(b)* and *(d)*); the theorem's Lean note, "Where the
  details are" with three rows of its table, the sentences before the dictionary (item 5); the
  degree, before the definition of nondegeneracy, the proof of `lem:pencil-lifted-lose-nothing` (`∧`
  for `∨`), the sentence on the bound `4 - |S|` (item 11); four citations of the new lemma on mutual
  incidence, one in that proof and one in that table (item 26). Of the old chapters: the openings of
  `pencil.tex` and of `sec:pencil-d-nondegenerate`; two citations of the new lemma in `pencil-d.tex`
  (item 26).
- of `pencil-reduction.tex`: item 39's sentences on `d = 2`, in `lem:pencil-d-distinct-statement`
  and `thm:pencil-d-realization-theorem` with their proofs, and the paragraph after the second; the
  rest is read (2026-12-19 and 20). With it, not read: item 39's paragraph of section 8 of
  `pencil-theorem.tex`; one sentence of `pencil-theorem.tex`, the
  order of the three cases on at least three bodies in the reduction's proof; and the rules of
  `blueprint/AUTHORING.md` as worded, principle C's *Where a proof ends* since item 36 among them.
- of `pencil-theorem.tex`, item 20's 105 rewritten places: `notes/pencil-read/item20-objects.md`.
- of `pencil-induction.tex` and `pencil-cases.tex`: all.
- of `pencil-lifting.tex`: what item 11 changed after the PI's read, listed by subsection in
  `lifting-reads.md`; the rest is read (group 1 on 2026-12-20, groups 2 to 6 on 2026-12-21). With it,
  not said to be read: a sentence of the note after `lem:panel-hinge-dual-molecular` and a phrase of
  `rem:pencil-jj-count` (group 5); of `pencil-theorem.tex`, item 38's paragraph "Why lifted pictures" of section 4,
  its sentence of section 1, and its paragraph and two sentences of section 9's "Lifting
  pictures"; two sentences of section 8 (C3), the sentence after
  `rlem:pencil-theorem-one-witness` and a row of the dictionary, with the term "regular picture";
  that term for "main picture" in the two old chapters; a sentence of the note after
  `def:pencil-d-realization`; one sentence of section 9 on the flat rank in every dimension (group 4);
  four places of its sections 1 and 9, and two of `intro.tex` (group 6).

RESTRUCTURE replaces `pencil.tex`, `main-component.tex` and `pencil-d.tex` by five chapters in
the order of the sections of `pencil-theorem.tex`, each result told once. The inputs are slice
9's node table (`notes/pencil-read/rebuild/slice9-node-table.md`, its fates read with the PI's
answers of design doc §9.1), the list MERGE left (`notes/Phase45c.md` *Hand-off*, (a) to (g)),
and the ten decisions of §9.1. The work is blueprint text, with these exceptions, each agreed by
the PI: pins that move with their nodes; the near-empty Lean files folded (item 8); S18 and S19;
the theorem renamed with "mutually incident"; items 14 and 16; the fifth round's deletion; and
item 17. No main result's statement changes.

**Pushed 2026-12-21, before the close.** The PI released the hold of the open, knowing that the
published blueprint shows the old chapters beside the rebuilt ones until the close.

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
  of its text. The gates are green at every commit, and each commit's message accounts for the
  rows of its group. The old text, as counted on 2026-12-02: about 2,400, 5,000 and 2,500 lines.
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
  `d = 3`; `lem:pencil-contraction-deficiency` moved to `molecular-induction.tex`.
- [x] **2. The first stop with the PI.** The reduction chapter read as the exemplar, 2026-11-20
  to 2026-12-02, in six rounds (*Decisions*): the induction restated, base cases first; one
  subsection to a case; "mutually incident"; the base case's formalization note as prose; the
  fifth, with item 17; the sixth, objects that act. **Signed off by the PI 2026-12-02.**
- [x] **3. S18 and S19** (design doc §6), approved by the PI 2026-12-02; landed, one Lean commit
  each (`Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected`; the two contraction corollaries).
- [x] **4. The moves of decision 4 that no chapter slice makes** (landed 2026-12-03); of the
  other rows of the eighteen, item 10 has two and item 6 keeps one.
- [x] **5. Pencil realizations** (`pencil-realizations.tex`, `sec:pencil-realization`; sections
  1 to 3; landed 2026-12-03, one commit: `db7746ce`'s message and
  `notes/pencil-read/realizations.md`; rebuilt since, items 26 and 35). Two nodes are item 9's.
- [x] **21. The stop at the realizations chapter**, a short one (the PI, 2026-12-03,
  *Decisions*), held 2026-12-08 in two sessions; every bullet is answered, in the PI's words, in
  `notes/pencil-read/item21-for-the-pi.md`. The work it made is items 22 to 30.
- [x] **22. The incidence lemma, adopted** (the PI, 2026-12-08, bullet 1; landed 2026-12-08, one
  Lean commit): `dotProduct_point_eq_zero_of_isLink` (`Pencil/Motive.lean`) at the eleven calls.
- [x] **23. S23: `exists_coplanarPanelRealization_cycle` deleted** (bullet 5; six lines, no
  caller, no node). One Lean commit, with the deletion gate's grep; landed 2026-12-08.
- [x] **24. S22, a trial** (bullet 5): `exists_extensor_two_pencils` from `…_iff_grade`. Passed the
  PI's test; landed 2026-12-08 (`0300b2b8`); the two `d = 3` theorems take the normal of `u` nonzero.
- [x] **25. S24, a trial** (6.3). Passed the PI's test; landed 2026-12-08 (`63a592c8`): the two
  transport lemmas of `lem:pencil-self-dual` take `C ≠ 0`.
- [x] **26. The realizations chapter, its second version** (text; landed 2026-12-08;
  `notes/pencil-read/realizations.md`, *The second version*). Item 35 rebuilds it.
- [x] **27. `lem:decomposable-extensor-span-unique` restated for `j` vectors** (6.8; `meet.tex`),
  both Lean names pinned; text and a pin, one commit.
- [x] **28. The reduction chapter, its second version** (text; landed 2026-12-08;
  `notes/pencil-read/reduction.md`, *The second version*). Its opening is item 32 (b)'s since.
- [x] **29. The singleton bound, a trial** (the PI, 2026-12-08; `lem:deficiency-singleton-bound`;
  S26). Landed 2026-12-08; kept by the PI on 2026-12-17; `fmlnote:singleton-bound-split` deleted.
- [x] **30. The PI's read of the two second versions** (the PI, 2026-12-08: "Sure, let's have
  them wait for the read."), 2026-12-08 to 2026-12-19, the PI's words at each part in
  `notes/pencil-read/item30-the-pi-read.md`: the two openings (which made item 32); the
  realizations chapter whole, as item 35 rebuilt it; the reduction chapter, with one point
  (item 36). Items 6, 7 and 9, which waited on it, are released.
- [x] **32. The openings** (the PI, 2026-12-08, at the read: "Yes, let's try that."). (a) The rule:
  `blueprint/AUTHORING.md` principle F, *The opening, and where the rest goes*. (b), (c) The
  sample, the opening of `pencil-reduction.tex`, passed by the PI 2026-12-17 and 18. (d), (e) The
  opening of `pencil-realizations.tex` (2026-12-18): not passed; a rebuild approved, item 35.
- [x] **31. The audit of the realizations chapter's second version, and its wording fixes**
  (`notes/pencil-read/realizations-lean-audit-2.md`): the pinned statements are faithful; nine
  fixes landed 2026-12-08, fixes 4 and 5 with item 22, fix 9 (the PI's choice) 2026-12-17.
- [x] **33. The nodes of `pencil-realizations.tex` with four or more pins** (the PI,
  2026-12-17: "Let's fix all of them."; principle D). Landed 2026-12-17 (docstrings only): four
  nodes to three pins, two split by item 34 (`realizations.md`, *The pins*).
- [x] **34. The two splits of item 33** (the PI, 2026-12-17: "The suggested splits look
  reasonable."). Landed 2026-12-17 (docstrings only): `lem:pencil-d-two-pencil-hinges` and
  `def:pencil-closed-nbhd` are new (`realizations.md`, *The splits (item 34)*).
- [x] **35. The realizations chapter rebuilt on the outline of 32 (e)** (the PI, 2026-12-18: "1-3
  sound good, and let's try the rules that you suggest."), by `blueprint/AUTHORING.md` principle F,
  *The main line*; (a) on 2026-12-18, (b) to (e) on 2026-12-19, then four Lean files' docstrings.
  Nodes, pins, cuts and the builders' thirty-seven calls: `realizations.md`, *The rebuild, (a)* to
  *(e)*. **Read and passed by the PI**, (a) on 2026-12-18 and (b) to (e) on 2026-12-19.
- [x] **36. The reduction chapter's comments at `d = 3`, in a subsection of their own** (the PI,
  2026-12-19: "the d=3 comments spread throughout the chapter might work better as their own
  subsection, as we did in the realizations chapter"). Landed 2026-12-19, text only: the ten
  places are "Dimension three", the chapter's last subsection; principle C's *Where a proof
  ends* has the rule (`reduction.md`, *Dimension three, a subsection*). Read by the PI 2026-12-20.
- [x] **37. Pointers to where dimension two is told** (the PI, 2026-12-19: "we should add
  pointers there in a few other places where a reader might be naturally curious about d=2.
  (Can be done in a later step, perhaps)"). Landed 2026-12-20, text only: one sentence after
  `def:pencil-d-realization`, one in the overview's section 8 (`lifting.md`, *Item 37*, with the
  places left and the question at the theorem, whether it holds at `d = 2`, for the PI).
- [x] **38. The overview says why the proof uses lifted pictures** (the PI, 2026-12-20: "I think
  a remark is appropriate. Let's also schedule adding a pointer from the overview as well.").
  Landed 2026-12-20, text only: a paragraph of the overview's section 4, the literature in its
  section 9, a sentence of section 1, `rem:pencil-why-lifting` cut to its form in every
  dimension (`lifting.md`, *Item 38*, with the writer's four calls). Not read by the PI.
- [x] **39. Claims (a) and (b) from `d = 2`** (the PI, 2026-12-20, chose "Open a Lean item
  (Recommended)"; the question as put, and the witness: `lifting.md`, C24, C25). Landed 2026-12-21,
  one Lean commit with its three nodes: `1 ≤ m` dropped from the coverage theorem, its two
  corollaries and `Graph.graded_pencil_realization_theorem`; claim (c), and with it the main
  result, stays from `d = 3` (`lifting.md`, *Item 39*, with five calls). Not read by the PI.
- [x] **6. Lifting pictures** (`pencil-lifting.tex`, `sec:pencil-lifting`; section 4 and section
  8's embedding). Landed 2026-12-19 to 21, in an opening and six groups of commits: "Lifted
  pictures", with the note on the ambient sets (read by the PI 2026-12-20), "The general lifted
  picture", "Linear maps of the lifted points", "The flat lifted picture", "The dimension of the
  lifting space", "Dimension three" and "Examples and remarks", with item 14's three nodes;
  `pencil.tex` is deleted. Plan, nodes with their fates, decisions C1 to C25 and each commit's
  account, with its calls: `notes/pencil-read/lifting.md`. Left for item 10: the two remarks
  that the table moves to the overview. The mark on `lem:pencil-d-lift-realization` is item 9's.
- [ ] **7. The induction on lifted pictures** (section 6), in two chapters, the steps
  (`pencil-induction.tex`) and the case analysis (`pencil-cases.tex`), as it runs long; opened 2026-12-21,
  eight groups (`notes/pencil-read/induction.md`), group 1's first commit landed. With it: the
  four derived chain-step nodes merged (list (b)); the radical bound as its own lemma (list (c));
  the two new nodes of decision 6; the sentences of list (d) that live in these sections; why
  `d + κ ≤ 6`, in three sentences, at the stars-three node (decision 8, item 7).
  *From item 15, seen and not changed*: the note of `lem:pencil-d-two-stars` gives only the
  inclusion of the kernel in the sum of the stars (the Lean proves the other from
  `ȳ ∧ ū = 0`); the third condition in the proof of `thm:pencil-d-open-ear-four` asks that
  `y_1`, `y_3` be independent, which the Lean's condition does not, and no later step of that
  proof uses it.
- [x] **8. The near-empty Lean files folded** (`e06f2946`): three declarations moved unchanged
  into `Grade/Chain.lean`, `MainComponent/Ear.lean` and `Grade/Arms.lean`, their files deleted.
- [ ] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's
  lifts), in several commits (*Architectural choices*). `main-component.tex` and `pencil-d.tex`
  are empty after its last commit and are deleted there, with their `main.tex` lines
  (`pencil.tex` went with item 6's last group). With it the mark on
  `lem:pencil-d-lift-realization`, that its transport half is used by no later proof (MERGE's
  list (c)).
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
  *From item 21*: `N[v]`, `N_{≥3}[v]` and `T` defined in the preliminaries and used in
  statements and conditions (6.7; the two have their node, `def:pencil-closed-nbhd`, in the
  realizations chapter since item 34, and the preliminaries cite it); in the section on the induction
  is introduced, why the class is larger than the two-edge-connected graphs, with the example
  at `d = 3` and "ear decomposition" once (7.1, from the reduction chapter). **Moved, not
  rewritten**: the sentences that item 28 cut are lines 279 to 293 of
  `blueprint/src/chapter/pencil-reduction.tex` at `3f9421c5` (from "The induction on lifted
  pictures"; `git show 3f9421c5:blueprint/src/chapter/pencil-reduction.tex`), and the example
  in them is a checked fact (*Current state* has its command).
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
  *Done (2026-12-03)* for the realizations and the reduction chapters, each banked with its
  merge (`notes/pencil-read/realizations.md`, with a Lean audit, and `reduction.md`). *Done
  (2026-12-21)* for the lifting chapter (`lifting-reads.md`), in two text commits and a Lean commit.
  *Open*: the reads of the other two, each at its completion.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check. *From item 28*: labels for the seven subsections of
  `pencil-reduction.tex`, which has none and names them by position (7.10; `reduction.md`, P10).
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the
  PI, landed 2026-11-24; *Decisions*; `MainComponent/Parameters.lean`): (a)
  `lem:pencil-closed-nbhd-det`, here; (b) its other three nodes are item 6's, its question 10's.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits; the pattern `git show 97668559`). None was false against its
  pin's body. What the read saw and did not change is with items 7 and 9.
- [x] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI,
  landed 2026-11-24, one commit; *Decisions*). No main result's statement changed.
- [x] **17. The parallel-edges step: the contraction alone, and the rank by motions** (landed
  2026-12-02; S21). `hasGradedPencilRealization_of_parallel`, once `…_of_not_simple`.
- [x] **18. Lettered lists on the web** (landed 2026-12-03): `Lists.jinja2s` prints a labelled
  item's label; no `lint.sh` check. The PI passed the layout on 2026-12-08 (item 21).
- [x] **19. A lemma for the incidence at a link**: tried and not adopted on 2026-12-03 (the
  witness and its counts: `c7278607`'s message). **Adopted by the PI on 2026-12-08: item 22.**
- [x] **20. Objects that act, in the rest of `pencil-theorem.tex`** (the PI's sixth round,
  2026-12-02; released 2026-12-17). **Landed 2026-12-17, one text commit**, at 105 places, eight
  changed in content: `notes/pencil-read/item20-objects.md`. Items 6, 7 and 9 apply the rule to
  their prose, and item 11's reads check it; the chapters outside Phase 45 are the FRICTION entry's.
- [ ] **13. The close of 45d and of Phase 45**, the last stop. Condition: the three old files
  gone; every row of the table placed by its fate or reported; lists (a) to (f) of MERGE's
  hand-off discharged; the gates green on a full build; the 21 main results of
  `formalization.yaml` printing the axioms of Phase 44's close; `intro.tex`, `README.md` and
  `home_page/index.md` re-summarized; the queue row's `done` set, the row the PI's to flip.
  At the stop the PI is given the list of prose not yet read (*Current state*).

## Blockers / open questions

No blocker. Item 21's stop answered every point that stood here: the bullets, with the PI's
answers of 2026-12-08, are in `notes/pencil-read/item21-for-the-pi.md`. Open, and not
scheduled:

- **`S` for motions** (the PI, 2026-12-08, at 6.7): "S standing for motions might be confusing
  someday given that we also care about spaces of stresses in this area, but we can dea with
  that later." Not scheduled; item 13 puts it at the close.
- **Declarations with neither a pin nor a caller**, not deleted, for the PI (`lifting.md`, C12,
  C20, and the groups' accounts): `dotPerp_range_gradeSigma`, with the four that only it uses,
  which formalizes a clause of `lem:pencil-d-condition-linear`;
  `Graph.IsAdmissiblePicture.mem_liftingSpace_iff_coplanar`; `exists_hasPencilPlaneRealization_one_iff`,
  without a pin since 35 (a); since group 4, four forms at `d = 3` of the flat rank and its corollary.
- **The collineation lemma, a finding by *The simpler argument wins*** (group 3's call 2;
  `lifting.md`, C15): the rank follows from the invertibility of `* ∘ ⋀²g ∘ *⁻¹` alone, and the
  Lean proves it from the identity with `det g`, which has no other caller; the text's proof has the
  shorter way first (item 11). For the PI: does the identity stay in the statement?
- **The lower bound on `dim L(q)`, a finding by the same rule** (group 4's call 2; `lifting.md`,
  C18): the text counts on `F(q)`, and the Lean applies `lem:relative-deficiency-rank-bound`. With
  it, for the PI: whether the Lean states `Z(G, C) = F(q)` as the linear equivalence its proof builds.

## Hand-off / next phase

**Item 6 is landed (2026-12-19 to 21), with items 38 and 37: the lifting chapter is whole.**
Item 39 is landed (2026-12-21).
Item 11 is done for it (2026-12-21; `lifting-reads.md`).
**Item 7 is open**: `pencil-induction.tex` (the steps) and `pencil-cases.tex` (the case analysis) have
their openings, and the first its first two subsections (2026-12-21). **The next concrete commit is group
1's second**, alone: the subsection "Chains" (`notes/pencil-read/induction.md` §4 part 4, §6, §9, and the
first commit's account at its end). Then groups 2, 3, 4 and 6, which can be written at the same time. There is no stop at item 6. Open
with the PI, to read: item 39's text, with its five calls; item 38's text, with its four calls; item
37's two sentences, with its calls; item 20's 105 places (`notes/pencil-read/item20-objects.md`).
The audit of item 26's chapter: `notes/pencil-read/realizations-lean-audit-2.md`.

**A chapter's builder reads first** `pencil-reduction.tex` whole, the rebuilt
`pencil-realizations.tex`, which the PI passed and which shows the rules of *The main line*,
`blueprint/AUTHORING.md` principles A to F, what item 21's stop has changed in the pattern (*Current state*), and what the
reads of the realizations chapter found most (`notes/pencil-read/realizations.md`, L3: eight rules,
among them a kind-name in one phrase, a table where definitions run in parallel, which follows them
since 32 (d), and the pinned names compared before and after a merge; principle F's rule (2)
replaces its two rules on the notation paragraph). For an opening: the two files' *The opening by
principle F*, and the lessons of `reduction.md`, *The PI's read of the paragraphs*. What the PI
answered of the reduction chapter's reads is in the exemplar (`notes/pencil-read/reduction.md`, *The
second version*, has the places). Where the chapter tells what `pencil-theorem.tex` tells, the
builder changes both in one commit. **What items 5 and 11 leave the later builders**: for item
6, `lifting.md`, *The debts*. `sec:pencil-d-nondegenerate` keeps
`lem:pencil-d-nondegenerate-maps` and `-feasible` under a short lead-in, for item 9; their
statements, and the rest of the old chapters, still say "nondegeneracy-feasible", "generic" and
"hub", which the dictionary of the overview's section 9 carries until item 10.

After Phase 45: PENCIL-FIGURES and PENCIL-NONDEG, then ORIGAMI (design doc §9.4; the queue).

## Decisions made during this phase

- **The open (2026-11-18, with the PI; words in design doc §1).** The push is held (released
  2026-12-21, design doc §1); the queue row stays attended; S18 and S19 go to the first stop as §6
  has them; the two one-declaration Lean files are folded in this sub-phase.
- **Item 1, the reduction chapter.** `sec:pencil-reduction` absorbs `sec:pencil-d-reduction`;
  `lem:pencil-cut-nondegeneracy` is a case of `lem:pencil-d-cut-reposition`, both proofs read;
  `lem:pencil-contraction-deficiency` sits after `lem:rigidContract-isMinimalKDof`.
- **Item 2, the six rounds and the sign-off (2026-11-20 to 2026-12-02): moved, as written, to
  `notes/pencil-read/exemplar-rounds.md`**, with the PI's words on scheduling (S18, S19, items
  8, 11, 13, 17, 18 and 19) and on the dictionary; a citation of *Decisions* for one of them is
  to that file. The rules they made are `blueprint/AUTHORING.md`'s, in principles A, B, D and F,
  with "mutually incident" in its dictionary.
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
- **How the four chapters are written and read (the PI, 2026-12-03).** At the open of a
  coordinating session the coordinator put its three proposals of 2026-12-02 as one question,
  each a choice, beside "Decide at item 5". The PI chose all three: "(a) A third, short stop",
  "(b) Subsection-group commits", "(c) Cold reads per chapter". So the plan of design doc §9.3
  changes: item 21; items 6, 7 and 9 in several commits (*Architectural choices*); item 11 at
  each chapter's completion, with a second reader. That item 5's reads precede the stop, and
  that the reduction chapter is read beside it, are the coordinator's.
- **Item 21, the stop at the realizations chapter (the PI, 2026-12-08, two sessions).** The
  PI's words are in `notes/pencil-read/item21-for-the-pi.md`, under each bullet, with the
  question as put. Decided: the incidence lemma adopted; two forms of claim (b), two nodes;
  decision 1 stands; S23 deleted; S22, S24 and the singleton bound tried, each by a test the
  PI set; one name for a pencil realization at `d = 3`; a lemma for mutual incidence; closings
  after their proofs; `N[v]`, `N_{≥3}[v]`, `T`; the span lemma for `j` vectors; the readers'
  parts 5 to 10 as recommended; `lem:screw-embedding-rank` with its users; the length and the
  titles as the exemplar has them; the long chapters wait for the PI's read (item 30).
- **Item 30, the openings (the PI, 2026-12-08).** The PI's words, what the coordinator found in
  the reference papers and the growth of the two openings are in
  `notes/pencil-read/item30-the-pi-read.md`. Decided, on trial: the rule of item 32 (a), and
  the reduction chapter's opening as its sample.
- **The Lean trials run while the PI reads the sample (the PI, 2026-12-08).** Asked "After the
  sample opening (item 32 (b)) lands, the work log has a stop for you to read it (32 (c)), and
  says the two Lean trials (item 24, S22; item 29, the singleton bound) do not wait on your
  read. Shall I run them while you read?", the PI chose "Run 24 then 29 (Recommended)", whose
  description was "I tell you when the sample is ready, then dispatch item 24 and item 29 one
  at a time while you read; the chapters' text waits for your word on the sample." So the next
  step for an agent is item 24, then 29, with 32 (c) open beside them.
- **The PI's answers of 2026-12-17**, at the open of a session (words and the questions as
  put: `notes/pencil-read/item30-the-pi-read.md`, *The sample, and the points left open*). The
  sentence of "The induction" on the order of the table is cut; item 29 stands as landed; fix 9
  is the audit's wording. Told principle D's answer for the four pins, and that five more nodes
  of the chapter have four to eight, the PI: "Let's fix all of them." (item 33). Then the PI
  passed the opening, approved item 33's two splits (item 34) and released item 20.
- **32 (c), the PI's read of the sample's paragraphs (2026-12-18).** The PI's words:
  `notes/pencil-read/item30-the-pi-read.md`, *The paragraphs of the sample*. Four places are
  rewritten, with the lessons for 32 (d) (`reduction.md`, *The PI's read of the paragraphs*);
  the PI read them and passed the sample ("these samples now look good").
- **Symbols (the PI, 2026-12-18)**: words in `notes/pencil-read/item30-the-pi-read.md`,
  *Symbols*. *Sizes in symbols* widened in place to objects, without a new rule (the PI: "let's
  make sure we're not bloating them too mcuh"); the sample's six places in `reduction.md`.
- **32 (e), the PI's read and the rebuild (2026-12-18).** Words: `item30-the-pi-read.md`, *The
  realizations chapter's opening and first subsection*. Decided: the outline in five subsections, in place of item 26's order (the three
  moves); `A_e`, and `def:extensor-through-flat` folded into a note; triples, no names; the rules
  of *The main line* on trial ("let's try the rules that you suggest"). The coordinator's: the
  cold reader's outline over its own, and item 35's commits.
- **35 (a) read, and the hinge (the PI, 2026-12-18).** Words: `item30-the-pi-read.md`, *The
  rebuild's first part*. (a) is passed, its eight calls standing. The realizations chapter keeps
  the hinge as the flat `A_e`; the reduction chapter says "hinge" for its extensor, once.
- **The PI's answers of 2026-12-19.** Words, with each question as put: `item30-the-pi-read.md`,
  its last four sections. 35 (b) to (e) are passed, the twenty-nine calls standing. The reduction
  chapter is read, with one point, item 36, "in parallel with item 6", and the long chapters are
  released. The rules of *The main line* are kept ("Yes, let's proceed."). The long chapters
  gather their comments at `d = 3` in a subsection ("Yes"). The lifting chapter's order is judged
  at the read ("Let's make sure the explanation is clear."). Lifted pictures are defined from
  `d = 2` ("OK"), dimension two is told once, and pointers to it are item 37. A builder may
  introduce a term. The coordinator's: no stop at item 6's opening; item 36's six calls.
- **The PI's read of 2026-12-20.** Words: `lifting.md`, *The PI's read of group 1*. Item 36's
  subsection and group 1 are read, with one point: a comment on why liftings appear in the proof,
  its intuition and what the literature suggested. It is the remark `rem:pencil-why-lifting`, at
  the end of "Lifted pictures". The coordinator's: a remark and not the opening (principle F,
  *The opening*, rule (1)); the calls of group 1 stand, no point being raised on them. Then the
  PI: "I think a remark is appropriate", and the overview is to have the comment or a pointer:
  item 38, by the coordinator's split, which the PI did not change (`lifting.md`, *After group 2*).
- **The builders' calls, 2026-11-24 to 2026-12-19**, each marked in its file. In
  `notes/pencil-read/realizations.md`: items 11, 26, 34 and 32 (d), not passed by the PI. In
  `reduction.md`: items 11, 28 (one a correction) and 32 (b). Item 16: the loop lemma takes any
  set `L` of loops. Item 22: `92d66d32`'s message has its `\uses`. Item 29: the sum is over the
  labels `f` takes on `V(G)`; the measure is `notes/pencil-read/item29-measure.py`. In
  `lifting.md`: item 6's outline and its fifteen calls, with the coordinator's decisions C1 to C10
  on them (2026-12-19), and the calls of each group's commit; the PI read group 1 (2026-12-20).
- **The PI's read of 2026-12-21.** Words: `lifting.md`, *The PI's read of groups 2 to 6, and
  figures*. The lifting chapter is read whole, its calls standing. The wish for figures goes to
  PENCIL-FIGURES (design doc §9.4), by the coordinator's reading; no figure is drawn in 45d.
- **Dimension two (the PI, 2026-12-20).** The PI's question, the coordinator's two questions as
  put and the PI's choices: `lifting.md`, C24 and C25. Item 39 is opened, a Lean change, after
  group 6; group 6 waits for the usage window's reset, which the PI chose over extra usage. Landed
  2026-12-21 (`lifting.md`, *Item 39*).
