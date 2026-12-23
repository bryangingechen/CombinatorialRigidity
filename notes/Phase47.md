# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word. A Lean cleanup: no new mathematics, and no main result's statement
changes. Nine items; items 1 to 6 are done. **Next: item 7.** Dispatches run in cloud sessions
(`CLOUD.md`), on the branch `cloud/47`. Next phase: LIFT-RANK, then PENCIL-FIGURES (*Decisions*). Summary: ROADMAP §47.

## Current state

The induction on lifted pictures in dimension three (`Lifted/Coverage.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for each
case. Except at one and two interior bodies, each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2`
heights, applied at `m = 1` through `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/Carrier.lean`). The steps at one and two interior
bodies are for dimension three alone (`Lifted/Orbit.lean`), and they stay. `Lifted/` lost four files (`EarGen.lean`, `Contract.lean`,
`ContractAdditive.lean`, `FlatRank.lean`); the kernel lemma at an additive set is at the end of `Lifted/ContractCurve.lean`.

The additive set when no chain is usable (`Lifted/CoverageTheoremS.lean`) is found as in the text: a maximal rigid set that avoids one
body of degree two (`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore_of_rigidAt`), with no split on `def_3(G)`.

Where the planes of the ends meet (`EveryDimension/PlanesMeet.lean`), the differences of the lifting planes of `G[V_1]` are reached by the
text's height on the chain (`exists_mem_liftingSpace_extend_ear`). `Graph.exists_mvPolynomial_planesMeet` has `[Finite α]` since item 4.

The two star lemmas (`EveryDimension/Stars.lean`, `StarsThree.lean`) are about vectors with last coordinate one, on the affine space
`placementSpace`, and `exists_mvPolynomial_earDataGrade` (`EveryDimension/EarData.lean`) takes them to the ear data. The lemma on two
polynomials is `MvPolynomial.exists_mem_affineSubspace_eval_ne_zero₂`; `exists_mem_eval_ne_zero₂` is its case of a submodule, for the other callers.

At one and two interior bodies the ends are not assumed to be nonadjacent: `def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])` implies it, by
`Graph.deficiency_le_deficiencyMerged_add_one_of_adj` (`Deficiency/Cut.lean`). `Graph.StepApplies` and the usable chain keep the clause.
The steps count with `normalsJoin` and `joinRelScrews`, as the general ones do. In `EveryDimension/Short.lean`,
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_ear_eq` is the rank at a chain in these terms, and
`Graph.HasLiftedRankGrade.of_earConfigGrade` is the end of the steps at two or more interior bodies. `earHeight` and `Graph.earHeight_mem_liftingSpace` are in `EveryDimension/EarData.lean`.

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
- [ ] **7. Nondegenerate realizations** (`nondegenerate.md`, *Findings on the Lean*, and `nondegenerate-reads.md`, last section): without `h3`, without the
  field `connected`, and one lemma for the polynomial `E_Z`.
- [ ] **8. The file names** in `Lifted/` and `EveryDimension/`, by the table below, which the PI can change. With it, two small findings
  of Phase 46's close (`notes/pencil-read/unread-by-the-pi.md`, *The findings on the Lean*, the last).
- [ ] **9. The close.**

Items 3 to 7 were added on 2026-12-23, by the PI's rule on shorter proofs (*Decisions*). The accounts named are in `notes/pencil-read/`; without a
file name, `induction.md`. Each item gets its hand-off here before its dispatch, with the labels and names of that day. An item whose
shorter proof turns out not to be shorter, or not to work, is dropped with one line that says so.

## Hand-off / next phase

**The next concrete commit is item 7**, by its hand-off below. The table of names for item 8 follows it.

**Gates**: `lake build` with no warning; `lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`;
`python3 scripts/check-docstring-labels.py`; `python3 notes/check-phase-note.py`; `git diff --check`; for the pins of each node that changes, the set
before and after, compared; `python3 scripts/blueprint-deps.py` before and after, with every new missing edge explained. The statements of
`Graph.StepApplies` and of `Graph.StepApplies.hasLiftedRank` do not change. No node's text changes unless an item says so. Each changed
passage of the blueprint gets a line in `notes/pencil-read/unread-by-the-pi.md`, section 8.

**Item 7**, after item 6 or beside it (it shares no file with it but `pencil-read/unread-by-the-pi.md`), one commit (Opus). From reading; nothing was compiled.
- *The lifts of the rest are trivial, with two conditions.* `isTrivialLift_of_finrank_baseLiftSpaceTilde_le` (`EveryDimension/EarFree.lean`) without `h3`:
  - Take `n_v ≠ 0` orthogonal to the whole subspace `P0 v`, which has dimension at most three, and not only to the points.
  - `exists_mem_baseLiftSpaceTilde_of_mem_baseLiftSpace` (`EveryDimension/LiftWitness.lean`) also says that the form of the extension at `v` is `lam.2 v` on `P0 v`. Its proof has this (`hψ`).
  - Then the extension is `Ψ (c, e)`, its form at `v` is `c` plus a multiple of `n_v`, and on `P0 v` it is `c`. The step `heq` and the induction on the span go.
  - So `h3` goes from `earFree_of_finrank_baseLiftSpaceTilde_le`. The first two conclusions there and in `holdsGenerally_earFree` have no user (`EveryDimension/Generic.lean` and
    `Nonvacuity.lean` use the last one): they go, with the condition on the triples `sel` in `isZariskiOpen_earFreeCond` and `earFreeCond_of_smul`.
  - The comment on the pins of `lem:pencil-rest-lifts-trivial` gets shorter. Its text does not change.
- *The field `connected`* of `Graph.IsPencilGoodEar` (`EveryDimension/GoodEar.lean`) goes, with `Graph.preconnected_of_deficiency_two_lt`; in the blueprint the half of the pin comment of
  `lem:pencil-triangle-or-degree-two` that names it, and `lem:cut-edge-decomposition` in the `\uses` of its proof, if the report of `scripts/blueprint-deps.py` agrees.
- *The polynomial `E_Z`* (`eq:pencil-put-back`): one lemma in `EveryDimension/LiftCases.lean` for the three theorems `hasNondegLiftRank_of_pendant`, `hasNondegLiftRank_of_ear` and
  `hasNondegLiftRank_of_pendantTriangle`. For a nondegenerate realization of `G` with normals `n⁰`, and `V'` that contains every body of degree at least three, there is `E` with its
  variables at bodies of `V'`, homogeneous in each block, nonzero at the realization, and `E(b, n) ≠ 0` implies `LinearIndepOn K n (G.closedHubNbhd y)` for every `y`.
  The three copies of `hind₀`, the two `choose` and the first three bullets of `hT1` go. The type of `hT1` need not be written out: give the term to `lift_transfer`.
- *Two theorems without a user since item 6* go: `BodyHingeFramework.relScrews_congr` (`RigidityMatrix/Bricks.lean`) and
  `BodyHingeFramework.finrank_span_rigidityRows_congr` (`AlgebraicInduction/Pinning.lean`), with what then has no user, no pin and no mention in a docstring.
- *Not taken*: `hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`. Without it that file would need the whole induction on lifted pictures, and the text keeps the
  hypothesis for this reason (the paragraph before `lem:pencil-lift-no-planar-rigid`).

**Item 8, the file names** (a proposal; the PI can change any row). The two directories stay, by the PI's answer of 2026-12-22. A name says what the file has in the
blueprint's words. Where both directories have a file on one subject, it has one name. No declaration is renamed. A script does it, with the
table in it: `git mv`, the imports, `CombinatorialRigidity.lean`, `formalization.yaml`, and the paths in docstrings, the blueprint's comments, `ROADMAP.md`, `DESIGN.md`, the `TACTICS` files
and the notes that are not history. Then one full build. The rows of `Lines` and `Short` were changed after item 6: the first file has the tetrahedron and one small
lemma, and the second has what the steps at two or more interior bodies share, with the step at four or more.

| `Lifted/` now | new | `EveryDimension/` now | new |
|---|---|---|---|
| `Bridge` | `LiftingSpaceDimension` | `Arms` | `ReductionCases` |
| `Carrier` | `LiftingSpace` | `Carrier` | `LiftedPicture` |
| `Configuration` | `LiftedPicture` | `Chain` | `LongChain` |
| `ContractCurve` | `ContractionCurve` | `Chains` | `ChainEdgeCount` |
| `Coverage` | `Steps` | `Collineation` | `LinearMapsOfNormals` |
| `CoverageChain` | `Chains` | `ConditionLinear` | `SpanOfClosedNbhd` |
| `CoverageCut` | `SmallerGraphs` | `Configuration` | `LiftedRealization` |
| `CoverageTheoremS` | `AdditiveSet` | `Contract` | `ContractionRank` |
| `Cut` | `SubgraphsAndPaths` | `ContractAdditive` | `Contraction` |
| `Ear` | `ChainRank` | `Coverage` | `LiftedRank` |
| | | `Cut` | `CutVertexAndBridges` |
| `Flat` | `LiftingPlanes` | `EarData` | `ChainPlacements` |
| `GenericBase` | `DistinctPanels` | `EarFree` | `TrivialLifts` |
| `GoodEar` | `DegreeTwoBody` | `Flat` | `FlatPicture` |
| `Lines` | `Tetrahedron` | `Generic` | `NondegenerateRank` |
| `Orbit` | `ShortChains` | `GluedEnds` | `RelativeScrews` |
| `Statements` | `Theorem` | `GoodEar` | `DegreeTwoBody` |
| | | `Short` | `ChainStep` |
| | | `ShortThree` | `ThreeInteriorBodies` |
| | | `StarsThree` | `StarsThreeBodies` |
| | | `TheoremS` | `AdditiveSet` |
| | | `Witness` | `OneLiftedPicture` |

These keep their names: `Parameters` and `SparseCount` in `Lifted/`; in `EveryDimension/` `Characterization`, `Embedding`, `JoinIndependence`, `Lift` and the five `Lift…` files,
`Nondegenerate`, `PlanesMeet`, `Polygon`, `Realization`, `Reduction`, `Stars`, `TwoPencil`, `ZariskiOpen`, `ZeroHeights`.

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
