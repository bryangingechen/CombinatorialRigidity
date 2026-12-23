# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** ✓ complete, opened at the PI's word and closed on 2026-12-23. A Lean cleanup, run in cloud sessions (`CLOUD.md`): 2,140 lines
of Lean fewer, no new mathematics, and no main result's statement changed. Next: LIFT-RANK, then PENCIL-FIGURES (*Decisions*).
Summary: ROADMAP §47.

## What it delivered

Files are in `CombinatorialRigidity/Molecular/Molecule/Pencil/`.

- **The steps.** The induction on lifted pictures in dimension three (`Lifted/Steps.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for
  each case. Each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2` heights, applied at `m = 1` through
  `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/LiftedPicture.lean`), except at one and two interior bodies. Those two are for
  dimension three alone (`Lifted/ShortChains.lean`), and stay.
- **One and two interior bodies.** The ends are not assumed to be nonadjacent: `def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])` implies it, by
  `Graph.deficiency_le_deficiencyMerged_add_one_of_adj` (`Deficiency/Cut.lean`). The definition of a usable chain (`Graph.ChainUsable`) and the
  list of the steps (`Graph.StepApplies`) no longer name it either.
- **The rank at a chain.** `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_ear_eq` counts with `normalsJoin` and `joinRelScrews`, and
  `Graph.HasLiftedRankGrade.of_earConfigGrade` is the end of the steps at two or more interior bodies (`EveryDimension/ChainStep.lean`).
- **The additive set** when no chain is usable (`Lifted/AdditiveSet.lean`) is found as in the text: a maximal rigid set that avoids one body
  of degree two (`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore_of_rigidAt`), with no split on `def_3(G)`.
- **Where the planes of the ends meet** (`EveryDimension/PlanesMeet.lean`), the text's height on the chain replaces a family of lifting
  planes (`exists_mem_liftingSpace_extend_ear`).
- **The star lemmas** (`EveryDimension/Stars.lean`, `StarsThreeBodies.lean`) are about vectors with last coordinate one, on the affine space
  `placementSpace`, and no longer say that the two points are independent, which no proof used. The lemma on two polynomials is
  `MvPolynomial.exists_mem_affineSubspace_eval_ne_zero₂`.
- **Nondegenerate realizations.** The lifts of the rest are trivial by the text's two conditions
  (`isTrivialLift_of_finrank_baseLiftSpaceTilde_le`, `EveryDimension/TrivialLifts.lean`), and one lemma, `exists_putBackPoly`
  (`EveryDimension/LiftCases.lean`), gives the polynomial `E_Z` for the three theorems that put bodies back.
- **The file names.** 38 files in `Lifted/` and `EveryDimension/` have names in the blueprint's words, and two files on one subject have one
  name. The table is in `notes/scripts/labels/rename_pencil_files_47.py`. The names are the coordinator's proposal: the PI can change any.

**The text.** The nodes whose statements or proofs changed are in `notes/pencil-read/unread-by-the-pi.md`, section 8. The statements of ten
changed: `lem:pencil-two-polynomials`, `lem:pencil-form-moving-family`, `lem:pencil-stars-four`, `lem:pencil-stars-three` (these two again
at the close) and `lem:pencil-chain-placements` (item 5); `lem:pencil-chain-one-base`, `thm:pencil-chain-one`, `thm:pencil-chain-two` and
`lem:pencil-insertion-two` (item 6); and `def:pencil-usable-chain` (at the close).

**Checked on the tree of the close**: `lake build` with no warning, `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh` and
`scripts/check-docstring-labels.py` pass. Each of the 22 main results of `formalization.yaml`, and each witness in `Nonvacuity.lean`, depends on
exactly `propext`, `Classical.choice` and `Quot.sound` (`lake lean` on the harness of `PHASE-BOUNDARIES.md`, before the last changes to the star
lemmas and the usable chain, which CI built). A reader who had not worked on the phase read `pencil-induction.tex` whole and every passage that
the phase changed. That read found no false statement, and one false sentence, in the overview, which is corrected.

## Checklist

The numbers are cited in `notes/pencil-read/unread-by-the-pi.md`, `notes/FRICTION.md` and commit messages.

- [x] **1.** The cycle, and chains with three or more interior bodies. **2.** The contractions, and equal deficiencies. **3.** The additive set
  by one argument. **4.** A height in place of a family of lifting planes. **5.** The star lemmas on the affine space of placements.
- [x] **6.** One and two interior bodies. **7.** Nondegenerate realizations. **8.** The file names. **9.** The close.

## Blockers / open questions

None. Findings on the Lean that are not taken, by the coordinator's reading:
- *The sum of two stars as a kernel* (`starGrade_sup_starGrade_eq_ker`, part (1) of `lem:pencil-two-stars`): the text counts a basis, and the Lean uses the
  map to `⋀²` of the quotient, with no choice of basis. The Lean's proof has an interest of its own, and stays, with its note.
- *`hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`*: without it that file would need the whole induction on lifted pictures, and
  the text keeps the hypothesis for this reason (the paragraph before `lem:pencil-lift-no-planar-rigid`).
- *The explicit polygons* (`certPt` and its theorems, no user but their node): they are over every field, where the general lemma needs four
  elements. They stay (the PI, 45b's close).
- *The bound on `dim L(q)`* by the text's count: the Lean's lemma has other users, and the note says so.
- *Nodes with pins that no proof uses*, and `S` for motions: for the PI at PENCIL-FIGURES, as they are about the text.

## Hand-off / next phase

**Next: LIFT-RANK, opened the same day as Phase 48** (`notes/Phase48.md`), by the PI's word below: a read-only study first, on the first questions of its §3, with a verdict.
After it PENCIL-FIGURES, with the PI, whose open takes the PI's comments on the text that the PI has not read
(`notes/pencil-read/unread-by-the-pi.md`).

## Decisions made during this phase

- **The order, and the opens (the PI, 2026-12-23).** Told what is queued (PENCIL-STEPS, PENCIL-FIGURES, LIFT-RANK) and asked "Shall I open
  PENCIL-STEPS once that has landed?", the PI answered: "Yes, let's open each of the 3 listed phases as the previous ones close. I'd put LIFT-RANK
  before PENCIL-FIGURES, since that one might require a lot of my attention."
- **Pushing to GitHub's `master` (the PI, 2026-12-23).** Asked "may I push checked commits to `master` when CI is green, for Phase 47 and the two
  phases after it?" (LIFT-RANK and PENCIL-FIGURES), the PI answered: "Yes, you have my permission to push to master when CI is green."
- **Shorter proofs (the PI, 2026-12-23).** Told that some of the findings on the Lean could be done in this phase if the PI approved a short
  list, the PI answered: "OK, so shorter proofs and other similar improvements to the Lean / math can be approved by you. I would only
  bring the question to me if you judge that the proof that's being replaced has some independent mathematical interest." The coordinator's
  reading: this covers hypotheses that a lemma does not need, and not the statement of a main result.
- **The theorems at `d = 3` go, and are not kept as corollaries** (the coordinator). Each has one caller, and the node's first pin has its statement.
- **Equal deficiencies are in item 2** (the coordinator). The plan of 2026-12-22 did not name that step; it has the same two forms.
