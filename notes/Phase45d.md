# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as six (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1 to 11 and 14 to 39 of 39 closed (the PI reopened 19 as item 22). **The
reduction chapter, `pencil-reduction.tex`, is the exemplar** (signed off 2026-12-02,
*Decisions*): the pattern for the other chapters is that file and the rebuilt realizations
chapter, with `blueprint/AUTHORING.md` principles A to F. **All six chapters are written, and the
three old files are gone.** Three are read by the PI: these two (item 30, 2026-12-08 to 19) and the
lifting chapter, `pencil-lifting.tex` (item 6, 2026-12-19 to 21; `notes/pencil-read/lifting.md`), with
a wish for figures. Not read by the PI: the two chapters on the induction, `pencil-induction.tex` and
`pencil-cases.tex` (item 7, redrafted at item 11, 2026-12-22; `notes/pencil-read/induction.md`,
`induction-reads.md`); the chapter on nondegenerate realizations,
`pencil-nondegenerate.tex` (item 9, redrafted at item 11, 2026-12-22;
`notes/pencil-read/nondegenerate.md`, `nondegenerate-reads.md`); item 38, the
overview's paragraph on why the proof uses lifted pictures; items 37 and 39, on dimension two.

**Next: the close of 45d and of Phase 45**, one commit, at the PI's word of 2026-12-22 (*Hand-off* has its parts). Dispatches run in cloud sessions since 2026-12-22 (`CLOUD.md`).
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
item 2; `blueprint/AUTHORING.md` principles A, B, D and F).

**Prose the PI has not read**, for the stop at the close (the exemplar is read):

- of `pencil-theorem.tex`: the sixth round's rewording of "The reduction" ("Why every
  multigraph" and its next paragraph, the case "The loops"); "Mutually incident bodies" and its
  lemma, the reduction's proof with its case "The loops", the figure's caption, the
  dimension-`d` paragraph, "Where the cases of the reduction are proved", "What is new" (read
  by the coordinator on 2026-12-02, who would pass them);
- of `pencil-nondegenerate.tex`: all (redrafted at item 11). Of `pencil-theorem.tex` with it (item 9): the paragraphs on the
  parametrization and on lifts in sections 7 to 9, and its last subsection, "Two remarks on the lifting
  space", whose remarks are moved (`nondegenerate.md`, *Outside the chapter*); and the few citations and one row of
  the dictionary that item 11 changed (`nondegenerate-reads.md`, *Outside the chapter*).
- of `pencil-realizations.tex`: item 37's sentence after `def:pencil-d-realization`; the last two sentences of the
  paragraph on open conditions before "At `d = 3`", which were wrong (item 11, 2026-12-22); the PI has read
  the rest whole (item 35). Of `pencil-theorem.tex` with it: item 37's sentence in section 8's
  paragraph "Pencil realizations in dimension `d`"; the citations that item 35 re-aimed
  (`realizations.md`, *The rebuild, (a)*, *(b)* and *(d)*); the theorem's Lean note, "Where the
  details are" with three rows of its table, the sentences before the dictionary (item 5); the
  degree, before the definition of nondegeneracy, the proof of `lem:pencil-lifted-lose-nothing` (`∧`
  for `∨`), the sentence on the bound `4 - |S|` (item 11); four citations of the new lemma on mutual
  incidence, one in that proof and one in that table (item 26).
- of `pencil-reduction.tex`: item 39's sentences on `d = 2`, in `lem:pencil-d-distinct-statement`
  and `thm:pencil-d-realization-theorem` with their proofs, and the paragraph after the second; the
  rest is read (2026-12-19 and 20). With it, not read: item 39's paragraph of section 8 of
  `pencil-theorem.tex`; one sentence of `pencil-theorem.tex`, the
  order of the three cases on at least three bodies in the reduction's proof; and the rules of
  `blueprint/AUTHORING.md` as worded, principle C's *Where a proof ends* since item 36 among them.
- of `pencil-theorem.tex`, item 20's 105 rewritten places: `notes/pencil-read/item20-objects.md`; and item 10's:
  `notes/pencil-read/item10-overview.md`, with three proofs of section 6 that are now other proofs.
- of `pencil-induction.tex` and `pencil-cases.tex`: all.
- of `pencil-lifting.tex`: what item 11 changed after the PI's read, listed by subsection in
  `lifting-reads.md`; the rest is read (group 1 on 2026-12-20, groups 2 to 6 on 2026-12-21). With it,
  not said to be read: a sentence of the note after `lem:panel-hinge-dual-molecular` and a phrase of
  `rem:pencil-jj-count` (group 5); of `pencil-theorem.tex`, item 38's paragraph "Why lifted pictures" of section 4,
  its sentence of section 1, and its paragraph and two sentences of section 9's "Lifting
  pictures"; two sentences of section 8 (C3), the sentence after
  `rlem:pencil-theorem-one-witness` and a row of the dictionary, with the term "regular picture"; a sentence of the note after
  `def:pencil-d-realization`; one sentence of section 9 on the flat rank in every dimension (group 4);
  four places of its sections 1 and 9, and two of `intro.tex` (group 6).

RESTRUCTURE replaces `pencil.tex`, `main-component.tex` and `pencil-d.tex` by five chapters (six,
as the induction has two) in the order of the sections of `pencil-theorem.tex`, each result told once. The inputs are slice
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

- [x] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). Two nodes merged or
  moved (*Decisions*).
- [x] **2. The first stop with the PI.** The reduction chapter read as the exemplar, 2026-11-20
  to 2026-12-02, in six rounds (*Decisions*). **Signed off by the PI 2026-12-02.**
- [x] **3. S18 and S19** (design doc §6), approved by the PI 2026-12-02; one Lean commit each.
- [x] **4. The moves of decision 4 that no chapter slice makes** (landed 2026-12-03); of the
  other rows of the eighteen, item 10 has two and item 6 keeps one.
- [x] **5. Pencil realizations** (`pencil-realizations.tex`; sections 1 to 3; landed 2026-12-03;
  `notes/pencil-read/realizations.md`; rebuilt since, items 26 and 35).
- [x] **21. The stop at the realizations chapter**, a short one (the PI, 2026-12-03,
  *Decisions*), held 2026-12-08 in two sessions; every bullet is answered, in the PI's words, in
  `notes/pencil-read/item21-for-the-pi.md`. The work it made is items 22 to 30.
- [x] **22. The incidence lemma, adopted** (the PI, 2026-12-08, bullet 1; landed 2026-12-08, one
  Lean commit): `dotProduct_point_eq_zero_of_isLink` (`Pencil/Motive.lean`) at the eleven calls.
- [x] **23, 24, 25. S23, a deletion; S22 and S24, two trials** (bullet 5, 6.3), landed 2026-12-08; the trials
  passed the PI's test (`0300b2b8`, `63a592c8`).
- [x] **26, 27, 28. The second versions of the two chapters**, and `lem:decomposable-extensor-span-unique` restated
  for `j` vectors (6.8; `meet.tex`), landed 2026-12-08 (`reduction.md`).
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
  (`notes/pencil-read/realizations-lean-audit-2.md`): faithful; nine fixes, the last 2026-12-17.
- [x] **33, 34. The nodes of `pencil-realizations.tex` with four or more pins, and two splits** (the PI,
  2026-12-17: "Let's fix all of them."; "The suggested splits look reasonable."). Landed 2026-12-17,
  docstrings only; two new nodes (`realizations.md`, *The pins*, *The splits (item 34)*).
- [x] **35. The realizations chapter rebuilt on the outline of 32 (e)** (the PI, 2026-12-18: "1-3
  sound good, and let's try the rules that you suggest."), by `blueprint/AUTHORING.md` principle F,
  *The main line*; (a) on 2026-12-18, (b) to (e) on 2026-12-19, then four Lean files' docstrings.
  Nodes, pins, cuts and the builders' thirty-seven calls: `realizations.md`, *The rebuild, (a)* to
  *(e)*. **Read and passed by the PI**, (a) on 2026-12-18 and (b) to (e) on 2026-12-19.
- [x] **36. The reduction chapter's comments at `d = 3`, in a subsection of their own** (the PI,
  2026-12-19: "the d=3 comments spread throughout the chapter might work better as their own
  subsection, as we did in the realizations chapter"). Landed 2026-12-19, text only
  (`reduction.md`, *Dimension three, a subsection*). Read by the PI 2026-12-20.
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
  (Recommended)"; `lifting.md`, C24, C25). Landed 2026-12-21, one Lean commit with its three nodes; claim (c), and
  with it the main result, stays from `d = 3` (`lifting.md`, *Item 39*, with five calls). Not read by the PI.
- [x] **6. Lifting pictures** (`pencil-lifting.tex`; section 4 and section 8's embedding), 2026-12-19 to 21, with
  item 14's three nodes; `pencil.tex` is deleted. Plan, decisions C1 to C25, accounts: `notes/pencil-read/lifting.md`.
- [x] **7. The induction on lifted pictures** (section 6), in two chapters, `pencil-induction.tex` and
  `pencil-cases.tex`; 2026-12-21 and 22, eight groups: `notes/pencil-read/induction.md`.
- [x] **8. The near-empty Lean files folded** (`e06f2946`): three declarations moved unchanged.
- [x] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's lifts), 2026-12-22,
  one commit; `main-component.tex` and `pencil-d.tex` are deleted: `notes/pencil-read/nondegenerate.md`.
- [x] **10. The new chapter's own edits** (`pencil-theorem.tex`), 2026-12-22, in three commits: (a) the induction, (b)
  letters and terms, (c) claim (c), (d) the class of the induction, moved from the reduction chapter, (e) section 9's
  additions. Every changed place, for the PI: `notes/pencil-read/item10-overview.md`. Decision 9's five entries of
  `notes/IdeaBacklog.md` are there.
- [x] **11. Two reads of each rebuilt chapter, whole, at its completion** (the PI, 2026-12-02 and 12-03,
  *Decisions*): a cold reader (design doc §4), and one with the exemplar and the PI's six rounds
  (`notes/pencil-read/exemplar-rounds.md`). The reports and the merges are in `notes/pencil-read/`: `realizations.md`
  and `reduction.md` (2026-12-03), `lifting-reads.md` (12-21), `induction-reads.md` and `nondegenerate-reads.md` (12-22).
- [x] **12. The table of labels and names** (decision 7). **Approved by the PI, 2026-12-22**, as written, with Q2 and Q3 as
  proposed (`notes/pencil-read/item12-labels.md`; *Decisions*). Two commits:
  (a) the labels, **done 2026-12-22**: `python3 notes/scripts/labels/rename_pencil_labels_45d.py --write`, with the changes by hand that the file
  lists (*With it, by hand, in the same commit*); a full `lake build`, as docstrings change in about seventy Lean files, and
  the other gates;
  (b) the directories, **done 2026-12-22**: `Pencil/MainComponent/` becomes `Pencil/Lifted/`, `Pencil/Grade/` becomes `Pencil/EveryDimension/`, with
  the imports and every live path that names them; the files in them keep their names. Not in the trial on a copy.
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the
  PI, landed 2026-11-24; *Decisions*; `MainComponent/Parameters.lean`): (a)
  `lem:pencil-closed-nbhd-det`, here; (b) its other three nodes are item 6's, its question 10's.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits; the pattern `git show 97668559`).
- [x] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI,
  landed 2026-11-24, one commit; *Decisions*). No main result's statement changed.
- [x] **17. The parallel-edges step: the contraction alone, and the rank by motions** (2026-12-02; S21).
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
  Done first, 2026-12-22, in one Lean commit: the ten deletions the PI approved on 2026-12-22, the two *Delete* groups of the last
  section of `notes/pencil-read/item13-rows.md`, with the docstrings that name them; the twelve others stay.
  Done, 2026-12-22: `README.md`, `home_page/index.md`, `formalization.yaml` and `intro.tex` say what
  the six chapters are, and no longer "main component"; at the close only "in progress" changes there. Every row of
  the table, and MERGE's lists (a) to (g), are accounted for: `notes/pencil-read/item13-rows.md`.

## Blockers / open questions

No blocker. Item 21's stop answered every point that stood here: the bullets, with the PI's
answers of 2026-12-08, are in `notes/pencil-read/item21-for-the-pi.md`. Open, and not
scheduled:

- **`S` for motions** (the PI, 2026-12-08, at 6.7): "S standing for motions might be confusing
  someday given that we also care about spaces of stresses in this area, but we can dea with
  that later." Not scheduled; item 13 puts it at the close.
- **The lower bound on `dim L(q)`, a finding by the same rule** (group 4's call 2; `lifting.md`,
  C18): the text counts on `F(q)`, and the Lean applies `lem:relative-deficiency-rank-bound`. With
  it, for the PI: whether the Lean states `Z(G, C) = F(q)` as the linear equivalence its proof builds.

## Hand-off / next phase

**All six chapters are written, their reads are acted on, and the overview follows them** (items 1, 5, 6, 7 and 9 to
11). The PI answered item 12's three questions and the one on unused Lean on 2026-12-22 (*Decisions*).
Item 12 (a), the rename of the labels, landed 2026-12-22; the node names above and
in closed items are the old ones. 12 (b), the directory move, landed the same day.
Item 13's ten deletions landed the same day (with 12 (a) and (b), these three by one cloud worker, one commit each, at the PI's word of 2026-12-22).
What did not wait for the answers is
done: the summaries for readers, and the account of the old chapters (`notes/pencil-read/item13-rows.md`).

**The next concrete task is the close, one commit**, by `PHASE-BOUNDARIES.md` *When this commit closes a phase*, as an
umbrella-phase close. The PI closes the phase before reading the chapters listed in *Current state*. Its parts here:
1. the full build and the axioms of the 21 main results, on the tree of the close;
2. "in progress" in `README.md`, `home_page/index.md`, `formalization.yaml`, `intro.tex`; the ROADMAP row to ✓ and re-thinned to
   a pointer (it has grown to a page); ROADMAP §45 to one paragraph; ROADMAP's queue section; `notes/MolecularConjecture.md`;
3. the list of text not read by the PI, whole and in one place, handed to PENCIL-FIGURES (design doc §9.4), whose open takes
   the PI's comments on it, as do the findings on the Lean and the two open points of *Blockers*;
4. the row PENCIL-READ of `.claude/autopilot/queue.toml`: `done = true`, its title and the comment above it (*Decisions*);
5. the exposition ledger, the dispatch log's grooming, the tails of `notes/Phase45-design.md` and of this note.

The findings on the Lean, for the PI, are lists in `induction.md`, `induction-reads.md`, `nondegenerate.md` and
`nondegenerate-reads.md`; the largest is that the steps at `d = 3` follow from the general ones (about 500 lines).
Open with the PI, to read: the chapters above; the overview's changed places (`item10-overview.md`); item 39's text, with its five calls; item 38's text, with its
four calls; item 37's two sentences, with its calls; item 20's 105 places
(`notes/pencil-read/item20-objects.md`). The audit of item 26's chapter:
`notes/pencil-read/realizations-lean-audit-2.md`.

**Whoever changes a chapter reads first** `pencil-reduction.tex` whole, the rebuilt
`pencil-realizations.tex`, which the PI passed and which shows the rules of *The main line*,
`blueprint/AUTHORING.md` principles A to F, what item 21's stop has changed in the pattern (*Current state*), and what the
reads of the realizations chapter found most (`notes/pencil-read/realizations.md`, L3: eight rules,
among them a kind-name in one phrase, a table where definitions run in parallel, which follows them
since 32 (d), and the pinned names compared before and after a merge; principle F's rule (2)
replaces its two rules on the notation paragraph). For an opening: the two files' *The opening by
principle F*, and the lessons of `reduction.md`, *The PI's read of the paragraphs*. What the PI
answered of the reduction chapter's reads is in the exemplar (`notes/pencil-read/reduction.md`, *The
second version*, has the places). Where the chapter tells what `pencil-theorem.tex` tells, the
builder changes both in one commit.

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
- **The PI's answers from 2026-11-24 to 2026-12-20 are moved, as written, to
  `notes/pencil-read/decisions-45d.md`**: items 14 and 16 added, how the chapters are written and read, the trials,
  the answers of 2026-12-17, 19 and 20, 32 (c) and (e), the symbols, and 35 (a). A citation of *Decisions* for one of
  them is to that file.
- **Item 21, the stop at the realizations chapter (the PI, 2026-12-08, two sessions).** The
  PI's words, under each bullet, with the question as put, and what was decided:
  `notes/pencil-read/item21-for-the-pi.md`. Its rules on the text are in *Current state*, its work
  in items 22 to 30.
- **Item 30, the openings (the PI, 2026-12-08).** The PI's words, what the coordinator found in
  the reference papers and the growth of the two openings are in
  `notes/pencil-read/item30-the-pi-read.md`. Decided, on trial: the rule of item 32 (a), and
  the reduction chapter's opening as its sample.
- **The builders' calls, 2026-11-24 to 2026-12-22**, each marked in its file, in
  `notes/pencil-read/`: `realizations.md` (items 11, 26, 34 and 32 (d), not passed by the PI),
  `reduction.md` (items 11, 28 and 32 (b)), `lifting.md` (item 6, with the coordinator's C1 to C10),
  `induction.md` (item 7), `nondegenerate.md` (item 9), and the three `-reads.md` files (item 11). Item 16: the loop lemma takes any set `L` of
  loops. Item 29: the sum is over the labels `f` takes on `V(G)`.
- **The PI's read of 2026-12-21.** Words: `lifting.md`, *The PI's read of groups 2 to 6, and
  figures*. The lifting chapter is read whole, its calls standing. The wish for figures goes to
  PENCIL-FIGURES (design doc §9.4), by the coordinator's reading; no figure is drawn in 45d.
- **Dimension two (the PI, 2026-12-20).** The PI's question, the coordinator's two questions as
  put and the PI's choices: `lifting.md`, C24 and C25. Item 39 is opened, a Lean change, after
  group 6; group 6 waits for the usage window's reset, which the PI chose over extra usage. Landed
  2026-12-21 (`lifting.md`, *Item 39*).
- **The PI's answers of 2026-12-21, on two proofs and a name** (landed 2026-12-22; `induction.md`,
  *One lemma for two steps*). On one lemma for the heights at a cut vertex and at a path of bridges:
  "Yes, nice find." On "`G` lifts to full rank": "I think that's acceptable." On the formula with
  `det g` in the collineation lemma, once explained: "Yes, let's just drop it."
- **Item 12, the unused Lean, and the cloud (the PI, 2026-12-22).** Chosen from the options as put. The table of labels:
  "Approve as written". The directories: "Directories now, files later (Recommended)". The unused Lean: "Delete all ten
  (Recommended)", `dualAnnihilator_starGrade_sup_starGrade` among them, which replaces decision 5 (c) of 45b's close for that
  one. The dispatches: "Push cloud/45d (Recommended)", with `master` pushed only at the PI's word; the procedure is `CLOUD.md`.
  One worker for item 12 (a), 12 (b) and the ten deletions, three commits: "Yes, please proceed with one worker." A read-only
  study beside it, to prepare the open of PENCIL-NONDEG, which stays unopened: "Yes, please proceed with a parallel study."
- **The close, before the read (the PI, 2026-12-22).** The question as put: "Should I close Phase 45 now, or keep it open until
  you've read these?", with the list of what is not read, the recommendation to close and take the comments into
  PENCIL-FIGURES, and what it costs: "the phase would be marked done with three chapters you haven't read, and your past reads
  have led to real changes". The answer: "Yes". And on a push of `master`: "Let's push after the checks finish."
  On the queue row, which was the PI's to flip: "Let's keep the autopilot rows updated as we go, though I don't think we'll
  use that for a bit." So the commit that closes a phase, or changes what a row says, updates its row.
