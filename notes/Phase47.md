# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word. A Lean cleanup: no new mathematics, and no main result's statement
changes. Nine items; items 1 to 4 are done. **Next: item 5.** Dispatches run in cloud sessions
(`CLOUD.md`), on the branch `cloud/47`. Next phase: LIFT-RANK, then PENCIL-FIGURES (*Decisions*). Summary: ROADMAP §47.

## Current state

The induction on lifted pictures in dimension three (`Lifted/Coverage.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for each
case. Except at one and two interior bodies, each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2`
heights, applied at `m = 1` through `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/Carrier.lean`). The steps at one and two interior
bodies are for dimension three alone (`Lifted/Orbit.lean`), and they stay. `Lifted/` lost three files (`Contract.lean`,
`ContractAdditive.lean`, `FlatRank.lean`); the kernel lemma at an additive set is at the end of `Lifted/ContractCurve.lean`.

The additive set when no chain is usable (`Lifted/CoverageTheoremS.lean`) is found as in the text: a maximal rigid set that avoids one
body of degree two (`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore_of_rigidAt`), with no split on `def_3(G)`.

Where the planes of the ends meet (`EveryDimension/PlanesMeet.lean`), the differences of the lifting planes of `G[V_1]` are reached by the
text's height on the chain (`exists_mem_liftingSpace_extend_ear`). `Graph.exists_mvPolynomial_planesMeet` has `[Finite α]` since item 4.

Files below are in `CombinatorialRigidity/Molecular/Molecule/Pencil/`.

## Checklist

- [x] **1. The cycle, and chains with three or more interior bodies.** The four theorems at `d = 3` are gone.
- [x] **2. The contractions, and equal deficiencies.** The three theorems at `d = 3` are gone, with what they alone used.
- [x] **3. The additive set by one argument.** The split on `def_3(G)` and the note after `thm:pencil-additive-set` are gone, and the lemma
  on a maximal rigid set is stated for one body.
- [x] **4. A height in place of a family of lifting planes.** The extension of the planes along the ear and the note after
  `lem:pencil-planes-meet` are gone.
- [ ] **5. The two star lemmas on the affine space of placements**, about 100 lines fewer, and part (2) of
  `lem:pencil-chain-placements` with its proof in the text (*Group 4*, both commits; second commit, 2). By hand only.
- [ ] **6. One and two interior bodies** (`Lifted/Orbit.lean`, `Lifted/Lines.lean`), two commits: the hypothesis that `a` and `b` are not adjacent
  goes from three theorems and their nodes, and `exists_insertion_two` follows from `exists_insertion_gain_grade`; then one lemma for the end of a step
  (*Group 5*). By hand only.
- [ ] **7. Nondegenerate realizations** (`nondegenerate.md`, *Findings on the Lean*, and `nondegenerate-reads.md`, last section): without `h3`, without the
  field `connected`, and one lemma for the polynomial `E_Z`.
- [ ] **8. The file names** in `Lifted/` and `EveryDimension/`, by the table below, which the PI can change. With it, two small findings
  of Phase 46's close (`notes/pencil-read/unread-by-the-pi.md`, *The findings on the Lean*, the last).
- [ ] **9. The close.**

Items 3 to 7 were added on 2026-12-23, by the PI's rule on shorter proofs (*Decisions*). The accounts named are in `notes/pencil-read/`; without a
file name, `induction.md`. Each item gets its hand-off here before its dispatch, with the labels and names of that day. An item whose
shorter proof turns out not to be shorter, or not to work, is dropped with one line that says so.

## Hand-off / next phase

**The next concrete commit is item 5**, by its hand-off below. The hand-offs for items 6 and 7 and the table of names for item 8 follow it.

**Gates**: `lake build` with no warning; `lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`;
`python3 scripts/check-docstring-labels.py`; `python3 notes/check-phase-note.py`; `git diff --check`; for the pins of each node that changes, the set
before and after, compared; `python3 scripts/blueprint-deps.py` before and after, with every new missing edge explained. The statements of
`Graph.StepApplies` and of `Graph.StepApplies.hasLiftedRank` do not change. No node's text changes unless an item says so. Each changed
passage of the blueprint gets a line in `notes/pencil-read/unread-by-the-pi.md`, section 8.

**Item 5, after item 4**, one commit with the same gates. Written on 2026-12-23 from reading; nothing was compiled. It changes three nodes' statements.
Now the star lemmas are about vectors, and part (2) of `lem:pencil-chain-placements` scales them to last coordinate one. After it, they are about vectors
with last coordinate one from the start, so the scaling goes.
- *The argument, four or more.* `φ_0` is zero on `ρ + Λ''`, and `y_1`, `y_3` lie in its radical. Move `y_3` only by `w` with last coordinate zero. The present
  step says: if `φ_0(w ∨ y_4) = 0`, then `w` lies in the radical. For `w = y_4 - y_3` this holds, as `y_3` lies in the radical. So `y_4` does too. Then
  every `w` with last coordinate zero lies in the radical, and with `y_3` they span `K^{d+1}`.
- *Three.* Move `y_1` only by `u ∈ Π_a` with last coordinate zero; if `φ_0(p_a ∨ u) = 0`, then `u` lies in the radical. For `u = p_a - y_1` this holds, as
  `y_1` lies in the radical. So `p_a` does, then every such `u`, and with `y_1` all of `Π_a`. The same at `b`. This needs last coordinate one
  at `p_a` and `p_b`: a new hypothesis, which lifted points meet.
- *The points where the polynomial is not zero.* `y_1 ∈ Π_a` and `y_3` with last coordinate one and `y_3 ≠ y_1` are linearly independent. They exist
  if the last coordinate is not zero on `Π_a` and on `Π_b` (four or more: in place of `Π_a ≠ 0`); at three `y_3` has a plane to choose from.
- *Lean, the lemmas under them.* `MvPolynomial.exists_mem_eval_ne_zero₂` (in `Mathlib/Algebra/MvPolynomial/Funext.lean`, 28 lines of source name it), `exists_mvPolynomial_kernel_curve` and
  `exists_mvPolynomial_dual_kernel_curve` have `L : Submodule`, and use only that `L` has the line through two of its points. State them for an
  `AffineSubspace`, with `w` in its direction. The other callers of the first keep a form for a `Submodule`, one line from the general one.
- *Lean, the step to placements, once for both theorems*: `f` in the coordinates of the points `v i`, not zero at some family with last coordinates one and in
  `Π_a`, `Π_b` where asked, gives `g` in the ear data, not zero somewhere, with `eval s g = eval (the points of s) f`. It is
  `MvPolynomial.bind₁` of `earPointPolyGrade`; `exists_earConfigGrade_eq` gives the point. It takes the place of
  `exists_mvPolynomial_earDataGrade_of_smul`. `earConfigGrade_first` and `earConfigGrade_last` say that the points of `s` are such a family.
- *Goes*: `exists_mvPolynomial_earDataGrade_of_smul` and `eval_map_eval_sumAlgEquiv` (`EveryDimension/EarData.lean`), `starsCond_of_smul` and `span_range_smul_eq`
  (`EveryDimension/Short.lean`), `starGrade_smul` (`EveryDimension/Stars.lean`), `pathVertex_smul_comp` (`Lifted/Cut.lean`). None has another caller. `notes/FRICTION.md` has an entry
  that names `span_range_smul_eq`.
- *Blueprint*, `pencil-induction.tex`: `lem:pencil-two-polynomials` for an affine subspace; `lem:pencil-form-moving-family` with `Y` an affine space and `w` a
  direction of it; the two star lemmas and their proofs as above; `lem:pencil-chain-placements` keeps part (1) only, without the list, and loses its second pin
  and the `\uses` of `lem:pencil-two-polynomials`; the end of the proofs of `thm:pencil-chain-four` and `thm:pencil-chain-three` (the sentences on a
  nonzero scalar go: the families of a star lemma are the placements of the chain of `G''`); each `\cref{lem:pencil-chain-placements}(1)`. The overview
  in `pencil-theorem.tex` (*"This applies to `u = p_a`"*) must agree with the new proof.
- *Stop* and report if the Lean gets longer than it was, counted with the lemmas of the third and the fourth point.

**Item 6, after item 5**, two commits with the same gates (Opus). Written on 2026-12-23 from reading; nothing was compiled. The steps stay in dimension three, but use the
objects of the general steps at `m = 1`: `earConfigGrade`, `normalsJoin`, `joinRelScrews`. The two-body step is the only user of the ear data for one height
in `Lifted/EarGen.lean`, so those go.
- *First commit, the two small ones.*
  - *The ends are not adjacent.* A lemma beside `Graph.ne_of_deficiencyMerged_lt` (`Deficiency/Cut.lean`): `G.Adj u v → G.deficiency n ≤ G.deficiencyMerged n u v + 1`. At a
    partition of largest value, joining the parts of `u` and `v` loses `D` and gains at least `D - 1`; if they are one part, the two numbers are equal. So
    `def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])` implies that `a` and `b` are not adjacent. The hypothesis `hnadj` goes from `Graph.exists_oneEar_base`,
    `Graph.HasLiftedRank.of_openEar_one` and `Graph.HasLiftedRank.of_openEar_two_of_splitOff`, and the words from their three nodes. `Graph.StepApplies` keeps its two clauses, and
    `Graph.not_adj_and_deficiencyMerged_two_add_two_le` its statement: `lem:pencil-chain-one-no-planar-rigid` says the first half, and other proofs use it.
  - *The insertion.* `exists_insertion_two` in `⋀[K]^2 (Fin 4 → K)`, with `normalsJoin`, after `exists_insertion_gain_grade` (`EveryDimension/Stars.lean`), by the text's proof of
    `lem:pencil-insertion-two`: three cases by that lemma, one computation for the fourth. `exists_insertion_two_aux` goes, and so do the curves. The two pins of
    `lem:pencil-tetrahedron` for `normalsJoin` too: their proof is already by `exteriorPower.ιMulti_family_linearIndependent_field`. The comment on the pin's proof goes.
    Until the second commit the step at two bodies reads it through `ScrewSpace K 2`; if that costs more than a few lines, make it one commit.
- *Second commit, the end of a step.* One lemma for the end of `Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base` (`EveryDimension/Short.lean`, from `Qs` on) and of the step at
  two bodies, for every `m` and every chain with `k ≥ 2` interior bodies. Given base data `(q, z₁, la, lb)` for the chain of `G`, with `G[V₁]` at its deficiency rank there; a
  picture of ear data that is regular for `G`; and one `s` in the ear data with `dim(ρ + Λ) ≥ k + 1 + def(G[V₁]) - def(G)`. Then `G.HasLiftedRankGrade K m`. It is the
  paragraph "*The lifted picture of `G`*" in the proof of `thm:pencil-chain-two`. Read first what `Graph.exists_earBase_splitOff_grade` returns, and choose the hypotheses so
  that both callers have them.
  - *Two bodies*: the base data come from `Graph.exists_oneEar_base` as now, read at one height by `pencilConfigPointGrade_eq_pencilConfigPoint` and `Graph.hasLiftedRankGrade_one_iff`;
    `exists_earConfigGrade_eq` gives `s` from the two points of the insertion.
  - *One body*: the count by `card_le_finrank_of_linearIndependent_normalsJoin` (`EveryDimension/Chain.lean`).
  - *Goes*: in `Lifted/EarGen.lean` all but `earHeight` and `Graph.earHeight_mem_liftingSpace`, which `EveryDimension/EarData.lean` uses (move them there, and the file goes if nothing
    is left); in `Lifted/Ear.lean` `span_supportExtensor_comp_eq_map_pointJoin`, `finrank_sup_map_screwComplementIso` and `card_le_finrank_of_linearIndependent_pointJoin`; in
    `Lifted/Lines.lean` what loses its last user (`liftPlane`, `linearIndependent_pointJoin_pair`). `earConfig` is a pin of `def:pencil-chain-placements`, and
    `Graph.earHeight_mem_liftingSpace` one of `lem:pencil-chain-placements`: say in the pin comment what is left. `span_supportExtensor_eq_top_of_linearIndependent` (`MainComponent/Ear.lean`)
    has no pin and no caller, and goes too.
  - *Imports*: `Lifted/Orbit.lean` will need files of `EveryDimension/`. `Lifted/Coverage.lean` imports both, so this makes no cycle by reading; check it first.
- *Blueprint*, `pencil-induction.tex`: "whose ends are not adjacent" goes from the three nodes, and the paragraph on the condition says that it implies this, with the reason in one
  sentence. The cases in `pencil-cases.tex` keep their words. No proof changes but for the sentences that use the hypothesis.
- *Stop* and report if the second commit does not make the Lean at least 150 lines shorter; the first one can stand alone.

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
- *Not taken*: `hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`. Without it that file would need the whole induction on lifted pictures, and the text keeps the
  hypothesis for this reason (the paragraph before `lem:pencil-lift-no-planar-rigid`).

**Item 8, the file names** (a proposal; the PI can change any row). The two directories stay, by the PI's answer of 2026-12-22. A name says what the file has in the
blueprint's words. Where both directories have a file on one subject, it has one name. No declaration is renamed. A script does it, with the
table in it: `git mv`, the imports, `CombinatorialRigidity.lean`, `formalization.yaml`, and the paths in docstrings, the blueprint's comments, `ROADMAP.md`, `DESIGN.md`, the `TACTICS` files
and the notes that are not history. Then one full build. Rows marked * wait for what items 5 to 7 leave.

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
| `Ear` * | `ChainRank` | `Coverage` | `LiftedRank` |
| `EarGen` * | goes, or `ChainHeights` | `Cut` | `CutVertexAndBridges` |
| `Flat` | `LiftingPlanes` | `EarData` * | `ChainPlacements` |
| `GenericBase` | `DistinctPanels` | `EarFree` | `TrivialLifts` |
| `GoodEar` | `DegreeTwoBody` | `Flat` | `FlatPicture` |
| `Lines` * | `Joins` | `Generic` | `NondegenerateRank` |
| `Orbit` | `ShortChains` | `GluedEnds` | `RelativeScrews` |
| `Statements` | `Theorem` | `GoodEar` | `DegreeTwoBody` |
| | | `Short` * | `FourInteriorBodies` |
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
