# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as six (work log)

**Status:** ✓ closed 2026-12-22 (opened 2026-11-18 with the PI), the fourth and last sub-phase of Phase 45 (PENCIL-READ),
whose close is Phase 45's: Phase 45 is complete. All 39 items are done. The PI closed it before reading three of the
chapters; the list of what is not read is `notes/pencil-read/unread-by-the-pi.md`. **Next: Phase 46
(PENCIL-NONDEG)**, opened the same day (`notes/Phase46.md`); then PENCIL-FIGURES, with the PI (*Hand-off*). Plan and the PI's words: `notes/Phase45-design.md` §1, §9; summary: ROADMAP §45.

## Current state

**Closed, and Phase 45 with it.** `pencil.tex`, `main-component.tex` and `pencil-d.tex` are gone. In their place are six
chapters behind the overview, `pencil-theorem.tex`, each result told once, in every dimension where its proof holds:

| Chapter | Supports, in the overview | Account of the work (`notes/pencil-read/`) | The PI |
|---|---|---|---|
| `pencil-realizations.tex` | sections 1 to 3 | `realizations.md` | read |
| `pencil-lifting.tex` | section 4, and the embedding of section 8 | `lifting.md`, `lifting-reads.md` | read, before its two reads changed it |
| `pencil-reduction.tex` | section 5 | `reduction.md` | read; the exemplar |
| `pencil-induction.tex`, the steps | section 6 | `induction.md`, `induction-reads.md` | not read |
| `pencil-cases.tex`, the case analysis | section 6 | the same | not read |
| `pencil-nondegenerate.tex` | section 7, and the lifts of section 8 | `nondegenerate.md`, `nondegenerate-reads.md` | not read |

Every row of slice 9's node table and MERGE's lists (a) to (g) are accounted for in `item13-rows.md`. In the Lean: claims
(a) and (b) hold from `d = 2`; several proofs follow the text's shorter arguments; ten unused declarations are deleted;
the directories are `Pencil/Lifted/` and `Pencil/EveryDimension/`. No main result's statement changed.

**Checked on the tree of the close**: `lake build` with no warning, `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh`
and `scripts/check-docstring-labels.py` pass, and each of the 21 main results of `formalization.yaml` depends on exactly
`propext`, `Classical.choice` and `Quot.sound` (`lake lean` on the harness of `PHASE-BOUNDARIES.md`). No main result is
added, so no witness is due.

## Lemma checklist

The numbers are cited in `notes/pencil-read/`, `notes/FRICTION.md` and commit messages.

- [x] **1. The reduction chapter** (2026-11-20). **2. The first stop**, six rounds; signed off by the PI 2026-12-02
  (`exemplar-rounds.md`). **3. S18 and S19.** **4. The moves of decision 4** (2026-12-03).
- [x] **5. The realizations chapter** (2026-12-03; rebuilt by items 26 and 35). **6. The lifting chapter** (2026-12-19 to
  21). **7. The two induction chapters** (2026-12-21 and 22). **8. Near-empty Lean files folded** (`e06f2946`).
  **9. The chapter on nondegenerate realizations** (2026-12-22).
- [x] **10. The overview's own edits** (2026-12-22; `item10-overview.md`). In (d), the paragraph on the class of the
  induction moved from `pencil-reduction.tex`, lines 279 to 293 at `3f9421c5`.
- [x] **11. Two reads of each rebuilt chapter, whole**, by a cold reader and by one with the exemplar and the PI's six
  rounds; every finding merged in the accounts above. It is the end-to-end read of the phase's close.
- [x] **12. The table of labels and names** (`item12-labels.md`; approved by the PI 2026-12-22): (a) the labels, (b) the
  two directories.
- [x] **13. The close** (2026-12-22): the ten deletions (`2e1feab2`), the summaries for readers, `item13-rows.md`, this commit.
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the PI; 2026-11-24).
  **15. Thirteen formalization notes as prose.** **16. The reduction over loopless multigraphs.** **17. Parallel edges by
  motions** (S21). **18. Lettered lists on the web.** **19.** The incidence lemma, first not adopted, then item 22.
- [x] **20. Objects that act, in the overview**, 105 places (2026-12-17; `item20-objects.md`).
- [x] **21. The short stop at the realizations chapter** (2026-12-08; `item21-for-the-pi.md`), which made **22** (the
  incidence lemma), **23, 24, 25** (S23, S22, S24), **26, 27, 28** (the second versions of the two chapters, and
  `lem:decomposable-extensor-span-unique` for `j` vectors), **29** (the singleton bound, S26) and **30**.
- [x] **30. The PI's read of the two second versions** (the PI, 2026-12-08: "Sure, let's have
  them wait for the read."), to 2026-12-19: `item30-the-pi-read.md`. It made items 32 to 37.
- [x] **31. The audit of the second realizations chapter against the Lean** (`realizations-lean-audit-2.md`): faithful.
- [x] **32. The openings** (the PI, 2026-12-08, at the read: "Yes, let's try that."): `blueprint/AUTHORING.md`
  principle F.
- [x] **33, 34. Pins, and two splits** (the PI, 2026-12-17: "Let's fix all of them."; "The suggested splits look
  reasonable.").
- [x] **35. The realizations chapter rebuilt** (the PI, 2026-12-18: "1-3
  sound good, and let's try the rules that you suggest."), read and passed by the PI 2026-12-19.
- [x] **36. The reduction chapter's comments at `d = 3` in one subsection** (the PI,
  2026-12-19: "the d=3 comments spread throughout the chapter might work better as their own
  subsection, as we did in the realizations chapter").
- [x] **37. Pointers to where dimension two is told** (the PI, 2026-12-19: "we should add
  pointers there in a few other places where a reader might be naturally curious about d=2.
  (Can be done in a later step, perhaps)").
- [x] **38. The overview says why the proof uses lifted pictures** (the PI, 2026-12-20: "I think
  a remark is appropriate. Let's also schedule adding a pointer from the overview as well.").
- [x] **39. Claims (a) and (b) from `d = 2`** (the PI, 2026-12-20, chose "Open a Lean item
  (Recommended)"; `lifting.md`, C24, C25, *Item 39*).

## Blockers / open questions

None. The two open points that stood here, the letter `S` for motions and the proof of the lower bound on `dim L(q)`, are
at the end of `notes/pencil-read/unread-by-the-pi.md`, with the findings on the Lean that wait for the PI.

## Hand-off / next phase

**Next: Phase 46 (PENCIL-NONDEG), which the PI put first on 2026-12-22 (`notes/Phase46.md`).** Then PENCIL-FIGURES,
which opens with the PI and takes its phase number then (`PHASE-BOUNDARIES.md` *When this commit
opens a phase*; ROADMAP's queue; candidates for the figures: design doc §9.4). Its open takes the PI's comments on the
text listed in `notes/pencil-read/unread-by-the-pi.md`, three chapters of it whole. After it: ORIGAMI, with
the PI. Dispatches can run in cloud sessions (`CLOUD.md`).

**Whoever changes a chapter reads first** `pencil-reduction.tex` whole, the rebuilt
`pencil-realizations.tex`, which the PI passed and which shows the rules of *The main line*,
`blueprint/AUTHORING.md` principles A to F, what item 21's stop has changed in the pattern (below), and what the
reads of the realizations chapter found most (`notes/pencil-read/realizations.md`, L3: eight rules,
among them a kind-name in one phrase, a table where definitions run in parallel, which follows them
since 32 (d), and the pinned names compared before and after a merge; principle F's rule (2)
replaces its two rules on the notation paragraph). For an opening: the two files' *The opening by
principle F*, and the lessons of `reduction.md`, *The PI's read of the paragraphs*. What the PI
answered of the reduction chapter's reads is in the exemplar (`notes/pencil-read/reduction.md`, *The
second version*, has the places). Where the chapter tells what `pencil-theorem.tex` tells, the
builder changes both in one commit.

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

## Decisions made during this phase

- **Where the PI's words are**: the open and the push of 2026-12-21, design doc §1; items 1 and 2, the six rounds,
  `exemplar-rounds.md`; the answers from 2026-11-24 to 2026-12-20, `decisions-45d.md`; item 21, `item21-for-the-pi.md`;
  item 30, `item30-the-pi-read.md`; the read of the lifting chapter, figures and dimension two, `lifting.md` (*The PI's
  read of groups 2 to 6, and figures*; C24, C25); "lifts to full rank", `lifting-reads.md`. All in `notes/pencil-read/`.
  A citation of this section for one of them is to that file.
- **The outline** (the open, 2026-11-18): each chapter opens with the section of the overview that it supports and what
  it adds; a merge starts by reading both proofs; every row of the node table is accounted for; the three long chapters
  land in several commits (the PI, 2026-12-03), but for item 9, which was whole before it landed.
- **Item 1.** `lem:pencil-cut-nondegeneracy` is a case of `lem:pencil-move-one-side`, both proofs read;
  `lem:pencil-contraction-deficiency` sits after `lem:rigidContract-isMinimalKDof`.
- **The builders' calls** are marked, each in its account in `notes/pencil-read/`.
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
