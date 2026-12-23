# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem was proved on paper (`notes/PencilNondeg.md` §2), and is in Lean in every dimension `d ≥ 3` (items 1 and 2).
Claim (c) is restated by the two conditions (item 4), at the PI's word. A nondegenerate realization can restrict to every
subgraph (item 5), and has different panels at every edge in no triangle (item 6a). **Next: item 6b, the same at the deficiency
rank.** Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Items 1 to 5 and 6a are done**, so the theorem is: a finite multigraph without loops has a pencil realization that is
nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A) `|N_{≥3}[v]| ≤ 3` at every body `v` and (B) no
triangle contains two bodies of degree at least three. At `d = 3` it is `pencilNondegFeasible_iff`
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
- [ ] **6b. Distinct points and panels at the deficiency rank** (2.8, *Consequence*), and the overview's open question on distinct
  points and panels (its second since item 1) answered in part, `K_{2,3}` included.
- [ ] **7. The finite-field example** (2.6): infinite cannot be dropped from the theorem.
- [ ] **8. The close.** With it, two findings on the Lean: `PencilNondegFeasible.hub_conditions` proved in one line (below), and
  the name of `EveryDimension/Feasible.lean`, which is out of date since item 3 (a renaming is the PI's call).

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate realization
  at the deficiency rank (parallel edges share a hinge); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is item 6b: a nondegenerate realization at the deficiency rank with distinct panels at every edge in no
triangle, its corollary for triangle-free graphs, the witness at `K_{2,3}`, and the overview's open question answered in part.**

**Item 4 waits for the PI**: they agreed to a restatement by the two conditions at the open (*Decisions*), and have not seen its
form as an equivalence. It goes to GitHub's `master` once they have.

**Item 6b in Lean** (read in the source; a draft compiles). `hasNondegLiftRank_of_simple` at `r = 0` gives a polynomial `Q` in the
points (`HasNondegLiftRank`). It is nonzero at one nondegenerate realization, so at a general one: `exists_mem_steerSet_of_isNondeg` puts
that realization in the chart up to scalars, and `eval_smul_ne_zero_of_isWeightedHomogeneous` (`LiftWitness.lean`) allows for them.
`HoldsGenerally.and` joins this with `holdsGenerally_plane_ne`. The lift at `r = 0` has the panels of the realization
(`map_liftProj_liftSubspace`). Its place is `Generic.lean`, and that of the witness `Nonvacuity.lean`, by `k23_degree` and
`k23_pencilNondegFeasible`. In the blueprint: after `lem:pencil-distinct-panels`, and the second open question of `pencil-theorem.tex`.

**Item 7 in Lean**, after item 6b (2.6; a draft compiles). For every finite field `K` and every grade `k ≥ 2` there is a finite simple
graph with `Graph.PencilHubConditions` that is not `GradedPencilNondegFeasible K k`. So "infinite" cannot be dropped from the
characterization, nor from claim (c). The graph is `K_N` with every edge subdivided once, `N ≥ 4`: the `N` old bodies are the hubs, no
two are adjacent, and every two have a common neighbour `x`. The second condition of `PencilNondegConditions` at `x` gives
`dim (Π_a ⊓ Π_b) ≤ 2`, so `Π_a ≠ Π_b`, as both have dimension three. So `N` is at most the number of subspaces of `K^{k+2}`, which is
finite, and a larger `N` is a contradiction. No count of points of a projective space is needed.

**A finding on the Lean, for the PI or a later commit**: `PencilNondegFeasible.hub_conditions` (`Motive.lean`), the necessity at
`d = 3`, is proved by itself. It would follow in one line from `gradedPencilNondegFeasible_two_iff` and
`GradedPencilNondegFeasible.hub_conditions`, without `[Finite α]`; all its users are downstream of `Nondegenerate.lean`. The note
after `lem:pencil-nondegenerate-necessary` would go. The two lemmas under it have other users and stay.

**A second finding on the Lean** (by hand only, not compiled): `Graph.exists_isPencilIndexing_triple` could have two cases in place of
its three, `a` and `b` adjacent (`exists_isPencilIndexing_pair`) or not (`exists_index_of_not_adj`). Two private lemmas would go, and
the blueprint's proof of the characterization would be shorter.

After Phase 46: PENCIL-FIGURES, then ORIGAMI, each opened with the PI.

## Decisions made during this phase

- **Item 6a, as built** (2026-12-23). For multigraphs: the proof does not use `G.Simple`, as it uses of a body that is not a hub
  only that it has at most two neighbours. The condition at an edge is that the two normals are independent, one shape for all
  cases, and no dot product is needed: the index map gives the normals too (`exists_steerNormal_eq_smul_pi_single`, of which
  `exists_steerPoint_eq_smul_pi_single` is now a corollary). §2.8's four cases at the path `t, u, v, w` became two, `t` and `w`
  adjacent or not. The second is one lemma, `exists_index_of_not_adj`, used three times, once in the characterization.
- **Items 6 and 7 in one dispatch** (the coordinator, 2026-12-22), before the PI has answered on item 4: neither reads claim (c) in
  its new form, so a change of its wording would be a commit on top.
- **Item 5, as built** (2026-12-22): for every subgraph at once and for multigraphs, by `Graph.exists_isPencilIndexing_path`, shorter
  than §2.7. Deleted: `Lifted/GenericSteer.lean`, `Steer.lean`, and what served the old proof alone in `Engine.lean`, `Reseed.lean`
  and `Chart.lean`.
- **Item 4, as built** (2026-12-22). The equivalence is the coordinator's choice of form, and `Graph.PencilHubConditions` the name of
  (A) and (B). No further hypothesis. Part (2) of `thm:pencil-nondegenerate-rank` keeps the old form, as its proof is by feasibility.
- **Pushing to GitHub's `master` (the PI, 2026-12-22).** Asked whether checked Phase 46 commits other than item 4 may be pushed
  there when CI is green, and whether the `Claude-Session` line may stay in cloud workers' commits, the PI answered: "Yes, to
  both of your questions in this session." Item 4 waits until the PI has seen its statement.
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
