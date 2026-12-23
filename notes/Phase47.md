# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word. A Lean cleanup: no new mathematics, and no main result's statement
changes. Nine items; items 1 to 8 are done. **Next: item 9, the close.** Dispatches run in cloud sessions
(`CLOUD.md`), on the branch `cloud/47`. Next phase: LIFT-RANK, then PENCIL-FIGURES (*Decisions*). Summary: ROADMAP §47.

## Current state

The induction on lifted pictures in dimension three (`Lifted/Steps.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for each
case. Except at one and two interior bodies, each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2`
heights, applied at `m = 1` through `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/LiftedPicture.lean`). The steps at one and two interior
bodies are for dimension three alone (`Lifted/ShortChains.lean`), and they stay. `Lifted/` lost four files (`EarGen.lean`, `Contract.lean`,
`ContractAdditive.lean`, `FlatRank.lean`); the kernel lemma at an additive set is at the end of `Lifted/ContractionCurve.lean`.

The additive set when no chain is usable (`Lifted/AdditiveSet.lean`) is found as in the text: a maximal rigid set that avoids one
body of degree two (`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore_of_rigidAt`), with no split on `def_3(G)`.

Where the planes of the ends meet (`EveryDimension/PlanesMeet.lean`), the differences of the lifting planes of `G[V_1]` are reached by the
text's height on the chain (`exists_mem_liftingSpace_extend_ear`). `Graph.exists_mvPolynomial_planesMeet` has `[Finite α]` since item 4.

The two star lemmas (`EveryDimension/Stars.lean`, `StarsThree.lean`) are about vectors with last coordinate one, on the affine space
`placementSpace`, and `exists_mvPolynomial_earDataGrade` (`EveryDimension/ChainPlacements.lean`) takes them to the ear data. The lemma on two
polynomials is `MvPolynomial.exists_mem_affineSubspace_eval_ne_zero₂`; `exists_mem_eval_ne_zero₂` is its case of a submodule, for the other callers.

At one and two interior bodies the ends are not assumed to be nonadjacent: `def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])` implies it, by
`Graph.deficiency_le_deficiencyMerged_add_one_of_adj` (`Deficiency/Cut.lean`). `Graph.StepApplies` and the usable chain keep the clause.
The steps count with `normalsJoin` and `joinRelScrews`, as the general ones do. In `EveryDimension/ChainStep.lean`,
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_ear_eq` is the rank at a chain in these terms, and
`Graph.HasLiftedRankGrade.of_earConfigGrade` is the end of the steps at two or more interior bodies. `earHeight` and `Graph.earHeight_mem_liftingSpace` are in `EveryDimension/ChainPlacements.lean`.

For nondegenerate realizations, `isTrivialLift_of_finrank_baseLiftSpaceTilde_le` (`EveryDimension/TrivialLifts.lean`) has the two conditions of the
text, and `holdsGenerally_earFree` has the two conclusions of its node, `lem:pencil-rest-lifts-trivial`. `Graph.IsPencilGoodEar` has no field `connected`.
The polynomial `E_Z` of `eq:pencil-put-back` is `exists_putBackPoly` (`EveryDimension/LiftCases.lean`), for the three theorems that put bodies back.

Files below are in `CombinatorialRigidity/Molecular/Molecule/Pencil/`.

## Checklist

- [x] **1. The cycle, and chains with three or more interior bodies.** The four theorems at `d = 3` are gone.
- [x] **2. The contractions, and equal deficiencies.** The three theorems at `d = 3` are gone, with what they alone used.
- [x] **3. The additive set by one argument.** The split on `def_3(G)` and the note after `thm:pencil-additive-set` are gone, and the lemma
  on a maximal rigid set is stated for one body.
- [x] **4. A height in place of a family of lifting planes.** The extension of the planes along the ear and the note after
  `lem:pencil-planes-meet` are gone.
- [x] **5. The two star lemmas on the affine space of placements.** Part (2) of `lem:pencil-chain-placements` and the scaling
  are gone, 158 lines of Lean fewer.
- [x] **6. One and two interior bodies.** The hypothesis that `a` and `b` are not adjacent is gone from three theorems and their nodes, the
  insertion of two bodies follows from `exists_insertion_gain_grade`, and the steps at two, at three, and at four or more interior bodies end by one
  lemma. Two commits, 130 and 657 lines of Lean fewer; `Lifted/EarGen.lean` is gone.
- [x] **7. Nondegenerate realizations.** The lifts of the rest are trivial by two conditions in place of three, the field `connected` is gone, and one
  lemma gives the polynomial `E_Z`. With two theorems that had no user since item 6, 204 lines of Lean fewer.
- [x] **8. The file names** in `Lifted/` and `EveryDimension/`: 38 files renamed, no declaration. The table of old and new names is in
  `notes/scripts/labels/rename_pencil_files_47.py`, which did it. Two small findings of Phase 46's close went with it.
- [ ] **9. The close.**

Items 3 to 7 were added on 2026-12-23, by the PI's rule on shorter proofs (*Decisions*). The accounts named are in `notes/pencil-read/`; without a
file name, `induction.md`. Each item gets its hand-off here before its dispatch, with the labels and names of that day. An item whose
shorter proof turns out not to be shorter, or not to work, is dropped with one line that says so.

## Hand-off / next phase

**The next concrete commit is item 9, the close**: `PHASE-BOUNDARIES.md` *When this commit closes a phase*. No statement of a main result has
changed, so for `formalization.yaml` only the paths and the axioms are to check. Also: whether the `[resolved]` entry of `notes/FRICTION.md` goes to
the archive; and the list for the PI of the statements that changed (`notes/pencil-read/unread-by-the-pi.md`, section 8, items 5 and 6).

**Gates**: `lake build` with no warning; `lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`;
`python3 scripts/check-docstring-labels.py`; `python3 notes/check-phase-note.py`; `git diff --check`; for the pins of each node that changes, the set
before and after, compared; `python3 scripts/blueprint-deps.py` before and after, with every new missing edge explained. The statements of
`Graph.StepApplies` and of `Graph.StepApplies.hasLiftedRank` do not change. No node's text changes unless an item says so. Each changed
passage of the blueprint gets a line in `notes/pencil-read/unread-by-the-pi.md`, section 8.

**The file names** are a proposal of the coordinator's: the PI can change any of them, and the script does it again with another table. The two directories
stay, by the PI's answer of 2026-12-22. A name says what the file has in the blueprint's words, and where both directories have a file on one subject,
it has one name (`AdditiveSet`, `DegreeTwoBody`, `LiftedPicture`).

**After the phase**: LIFT-RANK opens, by the PI's word below, with a read-only study (`notes/LiftRank.md` §3).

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
