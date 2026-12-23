# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem was proved on paper (`notes/PencilNondeg.md` §2), and is in Lean in every dimension `d ≥ 3` (items 1 and 2).
Claim (c) is restated by the two conditions (item 4), at the PI's word. A nondegenerate realization can restrict to every
subgraph (item 5), and can have different panels at every edge in no triangle, also at the deficiency rank (items 6a, 6b). Over
a finite field the two conditions are not sufficient (item 7). **Next: item 8, which multigraphs satisfy claim (b)**, added by the
PI on 2026-12-22; then item 9, the close. Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Items 1 to 7 are done**, so the theorem is: a finite multigraph without loops has a pencil realization that is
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
- [ ] **8. Which multigraphs satisfy claim (b)** (*Hand-off*): those without loops in which the ends of every multiple edge are in a
  set of bodies whose simple graph has deficiency zero. The overview's first open question, answered.
- [ ] **9. The close.** With it, two findings on the Lean: `PencilNondegFeasible.hub_conditions` proved in one line (below), and
  the name of `EveryDimension/Feasible.lean`, which is out of date since item 3 (a renaming is the PI's call).

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate realization
  at the deficiency rank (parallel edges share a hinge, so (ii) of item 8 is necessary; whether it is sufficient is open, as the degrees
  of `G` count parallel edges, so that `G` can have more bodies of degree at least three than `G_s`); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is item 8**, in one commit: the lemma on the deficiency (1), and the theorem that uses it (2). If (2)
does not compile in the time, land (1) alone with its node, and say what is left. Item 9 is the close, by `PHASE-BOUNDARIES.md`
*When this commit closes a phase*.

**Item 8: claim (b) for multigraphs** (proved by hand by the coordinator, 2026-12-22; not compiled). Let `K` be infinite, `d ≥ 3`, `G` a finite
multigraph without loops and with a body, and `G_s` its underlying simple graph: the same bodies, one edge for each adjacent pair. The
following are equivalent.
- (i) `G` has a pencil realization at the deficiency rank in which adjacent bodies have distinct panels (at `d = 3`, equivalently,
  distinct points), that is, `HasGradedDistinctPencilRealization` (`EveryDimension/Realization.lean`).
- (ii) `def_d(G) = def_d(G_s)`.
- (iii) The two ends of any two parallel edges are in a set `X` of bodies with `def_d(G_s[X]) = 0`.

*(1), the deficiency.* Let `H ≤ G` have the bodies of `G`, and let `D ≥ 2`. Then `def(G) = def(H)` if and only if the two ends of every edge
of `G` that is not in `H` are in a set `X` of bodies with `def(H[X]) = 0`. At `H = G_s` it is (ii) ⇔ (iii). *Proof*, by partitions, with
no matroid. The value of a partition in `G` is its value in `H` less `D − 1` for each edge not in `H` that crosses it. If the deficiencies are
equal, let `P` attain `def(G)`. Its value in `H` is at least `def(G) = def(H)`, so `P` attains `def(H)` too, and no further edge crosses it:
the ends of each are in one part `X`, and `def(H[X]) = 0`, as `X` is a part of a tight partition. Conversely, let `P` attain `def(H)`. Merge
along the set `X` of each further edge in turn. The value in `H` does not go down, and the parts only grow, so at the end no
further edge crosses the partition, and its value in `G` is `def(H)`. So `def(G) ≥ def(H)`, and `≤` holds as `H ≤ G`.
*In Lean*: a theorem in `Induction/SparseDeficiency.lean`, after `IsTightPartition.deficiency_induce_eq_zero`, which gives `def(H[X]) = 0`;
`exists_partitionDef_le_mergeOn` is one merging step, and its first clause (`f u = f w → g u = g w`) keeps the earlier sets in one
part, so the induction is on a finite set of edges; `exists_isTightPartition`, `partitionDef_le_deficiency`, and
`deficiency_le_deficiency_of_le_vertexSet_eq` for `≤`. In the blueprint a lemma after `lem:deficiency-tight-part` (`deficiency.tex`).

*(2), (i) ⇔ (ii).* `D = d(d+1)/2`, `n` the number of bodies. If the panels at `u` and `v` are distinct, they meet in a space of dimension
`d − 1`, which is the hinge of every edge `uv`. So parallel edges have one hinge, the rows of `G` span what the rows of `G_s` span, and
the rank is at most `D(n − 1) − def_d(G_s)`. As `def_d(G) ≤ def_d(G_s)`, (i) gives (ii). For the converse, take claim (b) for `G_s`, and give
every edge of `G` the hinge of the edge of `G_s` with its ends.
*In Lean*: in `EveryDimension/Generic.lean`, after `Graph.graded_pencil_claims`. `G_s` is any `H` with `H.IsSimpleficationOf G`
(the `Matroid` package, `Graph/Simple.lean`: `.simple`, `.le`, `.isSpanningSubgraph`, `.adj_iff`; `Graph.simplify φ` is one,
`simplify_isSimpleficationOf`). The upper bound is `BodyHingeFramework.finrank_span_rigidityRows_add_deficiency_le`
(`AlgebraicInduction/GenericityDevice.lean`), and claim (b) for `H` is the second conjunct of `Graph.graded_pencil_realization_theorem`,
which holds from `d = 2` on, so the theorem may too. A framework's rows depend on its hinges only through their spans
(`infinitesimalMotions_eq_of_isLink_span_supportExtensor`, used in `finrank_span_rigidityRows_congr`, `AlgebraicInduction/Pinning.lean`).
Loops: (i) excludes them, as a normal is not independent of itself, and (ii) does not see them, so the theorem has `[G.Loopless]`.

*Checks*: `notes/scripts/natural/parallel_rigid.py`, (ii) ⇔ (iii) at `d = 3` and `4` on 32,685 multigraphs with double edges on at most five
bodies, no disagreement. Both examples of the overview agree: the triangle with one edge doubled has (iii), two bodies joined by two edges don't.
*In the text*: a theorem beside `cor:pencil-claims`, with (i), (ii) and (iii). In `pencil-theorem.tex`, the paragraph "Parallel edges" gets
the answer, and the first open question goes. The theorem's claim (b) keeps its statement.

**Item 9, what the close touches** (read in the source, 2026-12-23).
- *Status*: the ROADMAP row 46 and §46; `README.md`, `home_page/index.md` (its *Project status* and the phase table),
  `blueprint/src/chapter/intro.tex` and `formalization.yaml` (`status.scope`), all of which say "Phase 46, in progress"; `done = true`
  at PENCIL-NONDEG in `.claude/autopilot/queue.toml`; the entry in `notes/IdeaBacklog.md`, with the two questions under *Blockers*.
  `python3 notes/phasenote.py 46 --surfaces` lists the note's own.
- *`formalization.yaml`*: `status.scope` names `pencilNondegFeasible_iff`, which is not a main result. If it is to be one (the
  coordinator's or the PI's call), it needs a witness in `Nonvacuity.lean`: `k23_pencilNondegFeasible` proves the left side at
  `K_{2,3}` by hand, and the theorem would give it from `Graph.PencilHubConditions`. The axioms of the 21 main results are printed again.
- *The blueprint*: `pencil-nondegenerate.tex` read from start to finish. Look at the last subsection, which has now the panels at an
  edge, distinct points and panels, and then the examples, and at the overview's paragraph "Claim (c)".
- *The Lean*: the two findings below, and the name of `EveryDimension/Feasible.lean`. Its importers are `Lift.lean` and
  `CombinatorialRigidity.lean`, and `notes/FRICTION.md` names it.
- *The notes*: *Decisions* below to one line each, but not the PI's words; `notes/dispatch-log.md` is the coordinator's.

**A first finding on the Lean, for the PI or a later commit**: `PencilNondegFeasible.hub_conditions` (`Motive.lean`), the necessity at
`d = 3`, is proved by itself. It would follow in one line from `gradedPencilNondegFeasible_two_iff` and
`GradedPencilNondegFeasible.hub_conditions`, without `[Finite α]`; all its users are downstream of `Nondegenerate.lean`. The note
after `lem:pencil-nondegenerate-necessary` would go. The two lemmas under it have other users and stay.

**A second finding on the Lean** (by hand only, not compiled): `Graph.exists_isPencilIndexing_triple` could have two cases in place of
its three, `a` and `b` adjacent (`exists_isPencilIndexing_pair`) or not (`exists_index_of_not_adj`). Two private lemmas would go, and
the blueprint's proof of the characterization would be shorter.

After Phase 46 (the PI, 2026-12-22, *Decisions*): the Lean cleanup PENCIL-STEPS, while the PI reads; then PENCIL-FIGURES, opened with the PI.

## Decisions made during this phase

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
- **Item 5, as built** (2026-12-22): for every subgraph at once and for multigraphs, by `Graph.exists_isPencilIndexing_path`, shorter
  than §2.7. Deleted: `Lifted/GenericSteer.lean`, `Steer.lean`, and what served the old proof alone in `Engine.lean`, `Reseed.lean`
  and `Chart.lean`.
- **Item 4, as built** (2026-12-22). The equivalence is the coordinator's choice of form, and `Graph.PencilHubConditions` the name of
  (A) and (B). No further hypothesis. Part (2) of `thm:pencil-nondegenerate-rank` keeps the old form, as its proof is by feasibility.
- **Pushing to GitHub's `master` (the PI, 2026-12-22).** Asked whether checked Phase 46 commits other than item 4 may be pushed
  there when CI is green, and whether the `Claude-Session` line may stay in cloud workers' commits, the PI answered: "Yes, to
  both of your questions in this session." Item 4 waited for the PI's word on its statement (the entry above).
- **Item 3, as built** (2026-12-22). `exists_forall_mem_of_isZariskiOpen` is kept; `dotPerp_inf` and `finrank_dotPerp_add` went too.
  `dotPerp_top` stays: `Realization.lean` and `EarFree.lean` prove the same fact inline, once each, and could use it.
- **Item 2, as built** (2026-12-22). The necessity is over any field and with no finiteness, by one count
  (`PencilNondegConditions.card_add_card_le`); in the blueprint it is told once, in dimension `d`.
- **Item 1, as built** (2026-12-22). The choice of indices is one predicate, `Graph.IsPencilIndexing G S f t`, with a lemma for each
  case, and one lemma turns it into a parameter point.
- **The open (the PI, 2026-12-22).** The question as put: "Should PENCIL-NONDEG open next, ahead of PENCIL-FIGURES, as a
  Lean formalization instead of a research phase?", with the recommendation to start "with this theorem and with claim (c)
  restated using the two conditions", and what it costs: text about to be read would change. The answer: "Yes, let's open
  PENCIL-NONDEG first."
- **The scope (the PI, 2026-12-22).** Asked what the phase includes beside the theorem and claim (c), the PI chose all four
  options: "Delete the old proof (Recommended)", "Distinct points and panels (Recommended)", "Paths and subgraphs
  (Recommended)", "Finite-field example (Recommended)". They are items 3, 6, 5 and 7.
