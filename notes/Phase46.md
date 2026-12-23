# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem was proved on paper (`notes/PencilNondeg.md` §2), and is in Lean in every dimension `d ≥ 3` (items 1 and 2).
Claim (c) is restated by the two conditions (item 4), at the PI's word. A nondegenerate realization can restrict to every
subgraph (item 5), and can have different panels at every edge in no triangle, also at the deficiency rank (items 6a, 6b). Over
a finite field the two conditions are not sufficient (item 7). Which multigraphs satisfy claim (b), added by the PI on 2026-12-22,
is answered (item 8). **Next: item 9a, the last changes to the Lean, then 9b, the close.** Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Items 1 to 8 are done**, so the theorem is: a finite multigraph without loops has a pencil realization that is
nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A) every body of degree at least three has at most two
neighbours of degree at least three, that is, `|N_{≥3}[v]| ≤ 3` at every body `v`, and (B) no triangle contains two bodies of
degree at least three. At `d = 3` it is `pencilNondegFeasible_iff`
(`thm:pencil-nondegenerate-characterization`), and in dimension `d` `gradedPencilNondegFeasible_iff_hub_conditions`
(`lem:pencil-nondegenerate-dimensions`), both in `EveryDimension/Characterization.lean`. The old proof of the second, by a
projection to `K⁴`, is deleted. Claim (c) of the pencil realization theorem is now an equivalence: a simple graph has a
nondegenerate pencil realization at the deficiency rank if and only if (A) and (B) hold. In Lean the two conditions are
`Graph.PencilHubConditions` (`Motive.lean`). At a general nondegenerate realization at `d = 3` the points of every path of two
edges are independent (`holdsGenerally_linearIndepOn_path`, `lem:pencil-path-independent`), so some nondegenerate realization
restricts to a nondegenerate one of every subgraph at once (`exists_isNondegPencilRealization_forall_restrict`,
`lem:pencil-nondegenerate-restrict`). The old proof of the second is deleted. At a general one the panels of the two ends of every
edge in no triangle are different (`holdsGenerally_plane_ne`), and in a triangle the three panels are equal at every one
(`IsNondegPencilPlaneRealization.plane_eq_of_triangle`), both in `lem:pencil-distinct-panels`.
A simple graph with (A) and (B) has such a realization at the deficiency rank, and one with (A) and no triangle has a pencil
realization at that rank with distinct points and distinct panels at every edge (`thm:pencil-distinct-points-panels`); `K_{2,3}` is
the witness. So the overview's second open question is answered in part. For every finite field and every `d ≥ 3` some simple graph has (A)
and (B) and no realization that is nondegenerate in dimension `d` (`lem:pencil-finite-field`), so "infinite" cannot be dropped.
A multigraph `G` without loops satisfies the conclusion of claim (b), in dimension `d`, exactly when it has the deficiency of its
simple graph `G_s`, and exactly when the ends of any two parallel edges are in a set `X` of bodies with `def_d(G_s[X]) = 0`
(`Graph.hasGradedDistinctPencilRealization_tfae`, `thm:pencil-parallel-edges`). So the overview's first open question is gone,
and two are left.

## Architectural choices made up front

- **The conditions keep the form of `PencilNondegFeasible.hub_conditions`**, so its users don't change. Whether they
  get a name (a `def` on `Graph`) was item 1's call, and they had none. Item 4 named them: `Graph.PencilHubConditions`.
- **Loops and infinite degrees.** `Graph.PencilHub` uses a natural-number degree, zero where infinitely many edges
  meet. The theorem assumes finitely many bodies, no loops, and local finiteness or `[Finite β]`.
- **The proof goes through the chart that exists**: `steerSet`, `mem_steerSet_iff` (`EveryDimension/Lift.lean`), and
  `exists_forall_mem_of_isZariskiOpen` (`EveryDimension/Feasible.lean`) reduce it to one parameter point for each condition;
  `exists_injective_extension_of_isFin3SelectorOf` (`Witness.lean`) fills the slots of a product from an index map.
- **Every statement lands with its blueprint node in the same commit** (forward mode). The nodes go into
  `pencil-realizations.tex` and `pencil-nondegenerate.tex`, by `blueprint/AUTHORING.md` principles A to F.
- **The PI has not read the chapters this phase edits** (`notes/pencil-read/unread-by-the-pi.md`). Each item adds what
  it changes there to that list.

## Lemma checklist

One commit each. The proofs are in `notes/PencilNondeg.md`, by section.

- [x] **1. The theorem at `d = 3`** (2.1 to 2.3): (A) and (B) give `PencilNondegFeasible K G`; with `hub_conditions`, an `iff`.
- [x] **2. The theorem in dimension `d`** (2.4, 2.5): the `iff` for `GradedPencilNondegFeasible`, necessity proved directly in
  dimension `d` and over any field; `gradedPencilNondegFeasible_iff` becomes its corollary.
- [x] **3. The old proof deleted**: 21 declarations of `EveryDimension/Feasible.lean`, and two lemmas of `Realization.lean` that
  served them alone. The proof of `lem:pencil-nondegenerate-dimensions` went with item 2; no node served it alone.
- [x] **4. Claim (c) restated**: `Graph.graded_pencil_claims`, `PencilClaims`, `pencilClaims_of_nonempty` and
  `pencil_realization_theorem` with (A) and (B) in place of feasibility, the old form a corollary; the witnesses of
  `Nonvacuity.lean`, `formalization.yaml`, and the axioms of the 21 main results; the overview's theorem and its text.
  **Changes a main result's statement**, at the PI's word.
- [x] **5. Paths and subgraphs** (2.7): the points of a path of two edges are independent at a general nondegenerate realization;
  `lem:pencil-nondegenerate-restrict` without its hypothesis on the neighbours lost, and its three uses in `LiftCases.lean`.
- [x] **6a. Distinct panels** (2.8): at a general nondegenerate realization, at every edge in no triangle; equal panels in a triangle.
- [x] **6b. Distinct points and panels at the deficiency rank** (2.8, *Consequence*), and the overview's open question on distinct
  points and panels (its second since item 1) answered in part, `K_{2,3}` included.
- [x] **7. The finite-field example** (2.6): infinite cannot be dropped from the theorem.
- [x] **8. Which multigraphs satisfy claim (b)**: those without loops in which the ends of every multiple edge are in a
  set of bodies whose simple graph has deficiency zero. The overview's first open question, answered.
- [ ] **9a. The last changes to the Lean** (*Hand-off*): `EveryDimension/Feasible.lean` renamed, the necessity at `d = 3` from the
  one in dimension `d`, the index lemma in two cases, and `pencilNondegFeasible_iff` a main result, with its witness.
- [ ] **9b. The close.**

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate
  realization at the deficiency rank (parallel edges share a hinge, so `def_d(G) = def_d(G_s)` is necessary, as in
  `thm:pencil-parallel-edges`; whether it is sufficient is open, as the degrees of `G` count parallel edges, so that `G` can
  have more bodies of degree at least three than `G_s`); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is item 9a**, then 9b, the close, by `PHASE-BOUNDARIES.md` *When this commit closes a phase*. The
choices in them are settled (*Decisions*, the PI on the close). Read in the source on 2026-12-23; nothing below was compiled.

**Item 9a, the Lean.** No statement of a main result changes.
- *The rename*: `EveryDimension/Feasible.lean` becomes `EveryDimension/ZariskiOpen.lean`, as polynomial functions and Zariski-open sets
  are what it has since item 3. Importers: `Lift.lean` and `CombinatorialRigidity.lean`; `notes/FRICTION.md` and this note name it. Its
  one other lemma, `exists_hasPencilPlaneRealization`, goes to `Realization.lean`, after
  `PanelHingeFramework.hasPencilPlaneRealization_toPatchedBodyHinge`, from which it follows.
- *The necessity at `d = 3`*: `PencilNondegFeasible.hub_conditions` moves from `Motive.lean` to `EveryDimension/Nondegenerate.lean`, in one line
  from `gradedPencilNondegFeasible_two_iff` and `GradedPencilNondegFeasible.hub_conditions`, without `[Finite α]`; all its users are
  downstream. `not_pencilNondegFeasible_of_triangle_two_hubs` then has no user and no pin, and goes (this note said until 2026-12-23
  that it has others). `PencilNondegFeasible.ncard_closedHubNbhd_le_three` has other users and stays. Then what those two proofs alone
  used, by a search of each name. In the blueprint the note after `lem:pencil-nondegenerate-necessary` goes, and the edge of its
  proof to `lem:pencil-mutually-incident`.
- *The index lemma*: `Graph.exists_isPencilIndexing_triple` in two cases in place of three. If `a` and `b` are not adjacent,
  `exists_index_of_not_adj` gives `f`, and the free indices are `1` at `a`, `0` at `b` and `2` at `v`, hubs or not. If they are adjacent,
  `Graph.exists_isPencilIndexing_pair` gives `f` and two different indices, free at `a` and at `b`; by (B) at most one of the two is a
  hub, so the hubs near `v` have at most one index, and a fourth is free at `v`. `exists_isPencilIndexing_triple_of_hub` and
  `ncard_closedHubNbhd_le_one` go; `injOn_triple` has other users. The proof of `thm:pencil-nondegenerate-characterization`,
  condition (iii), follows.
- *The main result*: `pencilNondegFeasible_iff` joins `main_results` and `alignment` of `formalization.yaml`, the 22nd ("all twenty-one" is
  there once). Its witness in `Nonvacuity.lean`, `pencilNondegFeasible_iff_witness`, says that `K_{2,3}` is nondegeneracy-feasible, by the
  theorem from the two conditions, and takes the place of `k23_pencilNondegFeasible`, which builds a realization by hand.

**Item 9b, what the close touches.**
- *Status*: the ROADMAP row 46 and §46; `README.md`, `home_page/index.md` (its *Project status* and the phase table),
  `blueprint/src/chapter/intro.tex` and `formalization.yaml` (`status.scope`), all of which say "Phase 46, in progress", and none of which
  has item 8; `done = true` at PENCIL-NONDEG in `.claude/autopilot/queue.toml`; the entry in `notes/IdeaBacklog.md`, with the two questions
  under *Blockers*. In `alignment`, the note on `Graph.graded_pencil_claims` still has claim (c) as it was before item 4.
  `python3 notes/phasenote.py 46 --surfaces` lists the note's own.
- *The axioms* of the 22 main results, by the harness in `PHASE-BOUNDARIES.md`.
- *The blueprint*: `pencil-nondegenerate.tex` read from start to finish. Look at the last two subsections, which have grown by four
  results, and at the overview's paragraphs "Parallel edges" and "Claim (c)".
- *The notes*: *Decisions* below to one line each, but not the PI's words; `notes/BlueprintExposition.md` has no entry for Phase 46;
  `notes/dispatch-log.md` is the coordinator's.

After Phase 46 (the PI, 2026-12-22, *Decisions*): the Lean cleanup PENCIL-STEPS, while the PI reads; then PENCIL-FIGURES, opened with the PI.

## Decisions made during this phase

- **The close (the PI, 2026-12-22).** Asked "May I push checked Phase 46 commits to GitHub's `master` when CI is green?", the PI answered:
  "Yes". Asked "Should I dispatch item 9, the close of the phase, once item 8 has landed?", with two choices named, "whether to rename
  `EveryDimension/Feasible.lean`, whose name is out of date" and "whether `pencilNondegFeasible_iff` becomes a main result in
  `formalization.yaml`", the PI answered: "Yes, and please go with your recommendations for those items." The recommendations: both, as
  item 9a has them.
- **Item 8 added, and what comes after the phase (the PI, 2026-12-22).** Asked "1. Should I add this answer to Phase 46 as a small extra item
  before closing it?" (which multigraphs satisfy claim (b)), "2. Should the Lean cleanup run before PENCIL-FIGURES?" (the steps at `d = 3` from
  the general ones), and "3. For the phase after that, do you prefer ORIGAMI or IDENT-PANEL, or a short read-only study of each first?", the PI
  answered: "Yes to 1 and 2, and do some studies first." The studies: `notes/Origami.md`, *A study before the open*.
- **The wording of claim (c) (the PI, 2026-12-22).** Shown claim (c) as an equivalence, with the first condition "at every body v, at
  most three bodies among v and its neighbours have degree at least three", the PI answered: "Yes, this is approved, assuming there
  isn't a simpler equivalent condition that we're missing." There was one, as the condition says nothing at a body of degree at most
  two. Shown "every body of degree at least three has at most two neighbours of degree at least three" in its place, the PI
  answered: "Yes, this is approved." `Graph.PencilHubConditions` says it so, and the proofs take the bound three from
  `Graph.PencilHubConditions.ncard_closedHubNbhd_le_three`. Neither condition implies the other: `K_4` without an edge has (A) alone,
  and a body with three neighbours of degree three, in a tree, has (B) alone.
- **Item 8, as built** (2026-12-23). (1) is `Graph.deficiency_eq_iff_forall_exists_deficiency_induce_eq_zero` (`SparseDeficiency.lean`,
  `lem:deficiency-added-edges`), with the case of parallel edges `Graph.IsSimpleficationOf.deficiency_eq_iff`. (2) is one
  `List.TFAE` for any `H` with `H.IsSimpleficationOf G`, in `Generic.lean`, from `m = 0` on (the text has `d ≥ 3`), and its form with
  distinct points at `d = 3`, `Graph.hasDistinctPencilRealization_tfae`. Each direction of (i) ⇔ (ii) is a lemma over any field;
  only claim (b) for `H` needs an infinite one. The comparison of the motions is
  `BodyHingeFramework.infinitesimalMotions_withGraph_eq` (`AlgebraicInduction/Pinning.lean`), for any framework.
  Checked before on small multigraphs by `notes/scripts/natural/parallel_rigid.py`.
- **Item 7, as built** (2026-12-23), in `Characterization.lean`: `exists_pencilHubConditions_not_gradedPencilNondegFeasible`, for every
  grade `k`, as `2 ≤ k` is not used, and `exists_pencilHubConditions_not_pencilNondegFeasible`. `N` is larger than the number of
  subspaces of `K^{k+2}`, not of points. The overview's sentence "We make no claim about finite fields" now excepts this example.
- **Item 6b, as built** (2026-12-23), in `Generic.lean`: `exists_isNondegPencilRealization_normal_ne` and
  `exists_hasPencilPanelRealization_distinct`, stated with the points and normals of `def:pencil-nondegenerate`, as the overview is;
  distinct is linearly independent there. The witness has the rank as a number, `24`.
- **Item 6a, as built** (2026-12-23). For multigraphs: the proof does not use `G.Simple`, as it uses of a body that is not a hub
  only that it has at most two neighbours. The condition at an edge is that the two normals are independent, one shape for all
  cases, and no dot product is needed: the index map gives the normals too (`exists_steerNormal_eq_smul_pi_single`, of which
  `exists_steerPoint_eq_smul_pi_single` is now a corollary). §2.8's four cases at the path `t, u, v, w` became two, `t` and `w`
  adjacent or not. The second is one lemma, `exists_index_of_not_adj`, used three times, once in the characterization.
- **Item 5, as built** (2026-12-22): for every subgraph at once and for multigraphs, by `Graph.exists_isPencilIndexing_path`; the
  files `Lifted/GenericSteer.lean` and `Steer.lean` are deleted.
- **Item 4, as built** (2026-12-22). The equivalence is the coordinator's choice of form, and `Graph.PencilHubConditions` the name of
  (A) and (B). No further hypothesis. Part (2) of `thm:pencil-nondegenerate-rank` keeps the old form, as its proof is by feasibility.
- **Pushing to GitHub's `master` (the PI, 2026-12-22).** Asked whether checked Phase 46 commits other than item 4 may be pushed
  there when CI is green, and whether the `Claude-Session` line may stay in cloud workers' commits, the PI answered: "Yes, to
  both of your questions in this session." Item 4 waited for the PI's word on its statement (the entry above).
- **Item 3, as built** (2026-12-22). `dotPerp_top` stays: `Realization.lean` and `EarFree.lean` prove the same fact inline and could
  use it.
- **Item 2, as built** (2026-12-22). The necessity is over any field, by one count (`PencilNondegConditions.card_add_card_le`).
- **Item 1, as built** (2026-12-22). The choice of indices is one predicate, `Graph.IsPencilIndexing G S f t`.
- **The open (the PI, 2026-12-22).** The question as put: "Should PENCIL-NONDEG open next, ahead of PENCIL-FIGURES, as a
  Lean formalization instead of a research phase?", with the recommendation to start "with this theorem and with claim (c)
  restated using the two conditions", and what it costs: text about to be read would change. The answer: "Yes, let's open
  PENCIL-NONDEG first."
- **The scope (the PI, 2026-12-22).** Asked what the phase includes beside the theorem and claim (c), the PI chose all four
  options: "Delete the old proof (Recommended)", "Distinct points and panels (Recommended)", "Paths and subgraphs
  (Recommended)", "Finite-field example (Recommended)". They are items 3, 6, 5 and 7.
