# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word. A Lean cleanup: no new mathematics, and no main result's statement
changes. Nine items; items 1 and 2 are done. **Next: the coordinator writes the hand-off for item 3, the additive set.** Dispatches run in cloud sessions (`CLOUD.md`), on the branch
`cloud/47`. Next phase: LIFT-RANK, then PENCIL-FIGURES (*Decisions*). Summary: ROADMAP §47.

## Current state

The induction on lifted pictures in dimension three (`Lifted/Coverage.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for each
case. Except at one and two interior bodies, each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2`
heights, applied at `m = 1` through `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/Carrier.lean`). The steps at one and two interior
bodies are for dimension three alone (`Lifted/Orbit.lean`), and they stay. `Lifted/` lost three files (`Contract.lean`,
`ContractAdditive.lean`, `FlatRank.lean`); the kernel lemma at an additive set is at the end of `Lifted/ContractCurve.lean`.

Files below are in `CombinatorialRigidity/Molecular/Molecule/Pencil/`.

## Checklist

- [x] **1. The cycle, and chains with three or more interior bodies.** The four theorems at `d = 3` are gone.
- [x] **2. The contractions, and equal deficiencies.** The three theorems at `d = 3` are gone, with what they alone used.
- [ ] **3. The additive set by one argument.** `Graph.SimpleConnectedTwoLeDegree.exists_additiveCore` (`Lifted/CoverageTheoremS.lean`, 129 lines) follows
  the text's proof of `thm:pencil-additive-set`, with no split on `def_3(G)`. The note after that theorem goes. The proof compiled on
  2026-12-22, at 105 lines, but the file is not kept (`induction.md`, *Group 7*).
- [ ] **4. A height in place of a family of lifting planes.** `exists_mem_liftingPlanes_extend_ear` (`EveryDimension/PlanesMeet.lean`, 143 lines) and
  `isLink_ear_two` go; the text's height does it, by `Graph.mem_liftingSpace_of_ear`. A note goes (*Group 4, second commit*, 1).
- [ ] **5. The two star lemmas on the affine space of placements**, about 100 lines fewer, and part (2) of
  `lem:pencil-chain-placements` with its proof in the text (*Group 4*, both commits; second commit, 2). By hand only.
- [ ] **6. One and two interior bodies** (`Lifted/Orbit.lean`, `Lifted/Lines.lean`): the hypothesis that `a` and `b` are not adjacent is
  implied, and goes from three theorems and their nodes; `exists_insertion_two` by `exists_insertion_gain_grade`; the step at one body by joins, as
  at two (*Group 5*). By hand only.
- [ ] **7. Nondegenerate realizations** (`nondegenerate.md`, *Findings on the Lean*, and `nondegenerate-reads.md`, last section): the hypothesis `h3` of
  `earFree_of_finrank_baseLiftSpaceTilde_le`, with the note on it; the field `connected` of `Graph.IsPencilGoodEar`, with
  `Graph.preconnected_of_deficiency_two_lt`; `hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`; one lemma for the three proofs that
  build `E_Z`. By reading only.
- [ ] **8. The file names** in `Lifted/` and `EveryDimension/`, by a table that the coordinator writes here before it and the PI can
  change. With it, two small findings of Phase 46's close (`notes/pencil-read/unread-by-the-pi.md`, *The findings on the Lean*, the last).
- [ ] **9. The close.**

Items 3 to 7 were added on 2026-12-23, by the PI's rule on shorter proofs (*Decisions*). The accounts named are in `notes/pencil-read/`; without a
file name, `induction.md`. Each item gets its hand-off here before its dispatch, with the labels and names of that day. An item whose
shorter proof turns out not to be shorter, or not to work, is dropped with one line that says so.

## Hand-off / next phase

**The next step is the coordinator's hand-off for item 3**, the additive set, written here before its dispatch; items 4 to 7 get theirs
in the same way. The table of file names is item 8, after them. (The dispatch of items 1 and 2 calls it "item 3", its number before items
3 to 7 were added.) No build dispatch is ready.

**Gates**: `lake build` with no warning; `lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`;
`python3 scripts/check-docstring-labels.py`; `python3 notes/check-phase-note.py`; `git diff --check`; for the pins of each node that changes, the set
before and after, compared; `python3 scripts/blueprint-deps.py` before and after, with every new missing edge explained. The statements of
`Graph.StepApplies` and of `Graph.StepApplies.hasLiftedRank` do not change. No node's text changes unless an item says so. Each changed
passage of the blueprint gets a line in `notes/pencil-read/unread-by-the-pi.md`, section 8.

**After the phase**: LIFT-RANK opens, by the PI's word below, with a read-only study (`notes/LiftRank.md` §3).

## Blockers / open questions

None. Findings on the Lean that are not taken, by the coordinator's reading:
- *The sum of two stars as a kernel* (`starGrade_sup_starGrade_eq_ker`, part (1) of `lem:pencil-two-stars`): the text counts a basis, and the Lean uses the
  map to `⋀²` of the quotient, with no choice of basis. The Lean's proof has an interest of its own, and stays, with its note.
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
