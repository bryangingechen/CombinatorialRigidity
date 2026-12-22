# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem was proved on paper (`notes/PencilNondeg.md` §2), and is in Lean in every dimension `d ≥ 3` (items 1 and 2).
Claim (c) is restated by the two conditions (item 4), at the PI's word. A nondegenerate realization can restrict to every
subgraph (item 5). **Next: item 6, distinct points and panels.** Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Items 1 to 5 are done**, so the theorem is: a finite multigraph without loops has a pencil realization that is
nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A) `|N_{≥3}[v]| ≤ 3` at every body `v` and (B) no
triangle contains two bodies of degree at least three. At `d = 3` it is `pencilNondegFeasible_iff`
(`thm:pencil-nondegenerate-characterization`), and in dimension `d` `gradedPencilNondegFeasible_iff_hub_conditions`
(`lem:pencil-nondegenerate-dimensions`), both in `EveryDimension/Characterization.lean`. The old proof of the second, by a
projection to `K⁴`, is deleted. Claim (c) of the pencil realization theorem is now an equivalence: a simple graph has a
nondegenerate pencil realization at the deficiency rank if and only if (A) and (B) hold. In Lean the two conditions are
`Graph.PencilHubConditions` (`Motive.lean`). At a general nondegenerate realization at `d = 3` the points of every path of two
edges are independent (`holdsGenerally_linearIndepOn_path`, `lem:pencil-path-independent`), so some nondegenerate realization
restricts to a nondegenerate one of every subgraph at once (`exists_isNondegPencilRealization_forall_restrict`,
`lem:pencil-nondegenerate-restrict`). The old proof of the second is deleted.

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
- [ ] **6. Distinct points and panels** (2.8), and the overview's open question on distinct points and panels (its second
  since item 1) answered in part, `K_{2,3}` included.
- [ ] **7. The finite-field example** (2.6): infinite cannot be dropped from the theorem.
- [ ] **8. The close.** With it, two findings on the Lean: `PencilNondegFeasible.hub_conditions` proved in one line (below), and
  the name of `EveryDimension/Feasible.lean`, which is out of date since item 3 (a renaming is the PI's call).

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate realization
  at the deficiency rank (parallel edges share a hinge); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is the first step of item 6, distinct panels: at a general nondegenerate realization at `d = 3`,
`π_u ≠ π_v` at every edge `uv` in no triangle, in Lean and in the blueprint together.**

**Item 4 waits for the PI**: they agreed to a restatement by the two conditions at the open (*Decisions*), and have not seen its
form as an equivalence. It goes to GitHub's `master` once they have.

**Item 6 in Lean** (the proof is §2.8; read in the source on 2026-12-22, not compiled).
- *The statement*: a `HoldsGenerally` (`EveryDimension/Lift.lean`) on the subspaces, `P u ≠ P v` for every edge in no triangle, beside
  `holdsGenerally_linearIndepOn_path` (`Characterization.lean`), which has the pattern: `Option` of the finitely many conditions,
  `none` for `steerSet`, and `exists_forall_mem_of_isZariskiOpen`. The points need nothing new: they differ by condition (i).
- *Two hubs*: condition (ii) in `steerSet` (`mem_steerSet_iff`).
- *A third body `t` adjacent to `u` and not to `v`*: `steerPoint_dotProduct_steerNormal` gives `p_t · n_u = 0` in `steerSet`, so it is
  enough that `p_t · n_v ≠ 0` at one parameter. For a hub `v` that is one index map at `t` with the index of `v` free there. If
  neither is a hub, four independent points `p_t, p_u, p_v, p_w` give it: a `Graph.IsPencilIndexing G {t, u, v, w} f t'`, by the four
  cases of §2.8. The set has four members, so all four indices are used.
- *`u` with no neighbour but `v`*: the normal of `u` has a free auxiliary vector (`fillNbr`), and the third conclusion of
  `exists_steerPoint_eq_smul_pi_single` says only that it is nonzero, so this case needs a parameter point of its own.
- *Then the rank*: `hasNondegLiftRank_of_simple` at `r = 0` gives a polynomial in the points (`HasNondegLiftRank`), and
  `HoldsGenerally.and` (`LiftCutEdge.lean`) joins the two. That is a second commit, with the overview's question and `K_{2,3}`.
Whether the first step is one session's work is not known: the four cases of the index lemma are the bulk of it.
- *The checked cases of the index lemma* (the coordinator, 2026-12-22, by hand): for the path `t, u, v, w` with `uv` in no triangle and
  `u`, `v` no hubs, `A_u ⊆ {t}` and `A_v ⊆ {w}`, and the indices of §2.8 are free at the four bodies in each case.

**Item 7 in Lean**, after item 6 (2.6; not compiled). For every finite field `K` and every grade `k ≥ 2` there is a finite simple
graph with `Graph.PencilHubConditions` that is not `GradedPencilNondegFeasible K k`. So "infinite" cannot be dropped from the
characterization, nor from claim (c). The graph is `K_N` with every edge subdivided once, `N ≥ 4`: the `N` old bodies are the hubs, no
two are adjacent, and every two have a common neighbour `x`. The second condition of `PencilNondegConditions` at `x` gives
`dim (Π_a ⊓ Π_b) ≤ 2`, so `Π_a ≠ Π_b`, as both have dimension three. So `N` is at most the number of subspaces of `K^{k+2}`, which is
finite, and a larger `N` is a contradiction. No count of points of a projective space is needed.

**A finding on the Lean, for the PI or a later commit**: `PencilNondegFeasible.hub_conditions` (`Motive.lean`), the necessity at
`d = 3`, is proved by itself. It would follow in one line from `gradedPencilNondegFeasible_two_iff` and
`GradedPencilNondegFeasible.hub_conditions`, without `[Finite α]`; all its users are downstream of `Nondegenerate.lean`. The note
after `lem:pencil-nondegenerate-necessary` would go. The two lemmas under it have other users and stay.

After Phase 46: PENCIL-FIGURES, then ORIGAMI, each opened with the PI.

## Decisions made during this phase

- **Items 6 and 7 in one dispatch** (the coordinator, 2026-12-22), before the PI has answered on item 4: neither reads claim (c) in
  its new form, so a change of its wording would be a commit on top.
- **Item 5, as built** (2026-12-22). The route of the hand-off worked, for every subgraph at once and for multigraphs. At a hub `v`
  with neighbours `a`, `b` the indices are direct, shorter than §2.7: one index for `v`, two for the other hubs near `v`, the
  fourth for all other hubs (`Graph.exists_isPencilIndexing_path`). Deleted: `Lifted/GenericSteer.lean`, `Steer.lean`, and what
  served the old proof alone in `Engine.lean`, `Reseed.lean` and `Chart.lean` (the framework of the chart). Moved:
  `BodyHingeFramework.span_rigidityRows_eq_of_supportExtensor_proportional` to `RigidityMatrix/Basic.lean`, `linearIndepOn_triple_of_linearIndependent`
  and `Graph.closedNbhd_eq_insert` to `Motive.lean`, `extensor_stdBasis_pair_ne_zero` to `Lifted/Configuration.lean`.
- **Item 4, as built** (2026-12-22). The equivalence is the coordinator's choice of form. (A) and (B) have a name,
  `Graph.PencilHubConditions`, in both `hub_conditions`, in the two characterizations and in the two theorems on the good ear.
  `→` is `gradedPencilNondegFeasible_iff_hub_conditions` with `hasGradedNondegPencilRealization_of_simple`, `←` is
  `GradedPencilNondegFeasible.hub_conditions`, with no further hypothesis. At `d = 3` the conjunct follows by
  `hasGradedNondegPencilRealization_two_iff` alone. Part (2) of `thm:pencil-nondegenerate-rank` keeps the old form, as its
  proof is by feasibility.
- **Pushing to GitHub's `master` (the PI, 2026-12-22).** Asked whether checked Phase 46 commits other than item 4 may be pushed
  there when CI is green, and whether the `Claude-Session` line may stay in cloud workers' commits, the PI answered: "Yes, to
  both of your questions in this session." Item 4 waits until the PI has seen its statement.
- **Item 3, as built** (2026-12-22). `exists_forall_mem_of_isZariskiOpen` is kept, beside the other lemmas on Zariski-open sets.
  Outside `Feasible.lean` the deletion left three lemmas of `EveryDimension/Realization.lean` without a user or a pin. Two
  served the old proof alone and are deleted: `dotPerp_inf` and `finrank_dotPerp_add`. `dotPerp_top` stays: `Realization.lean` and
  `EarFree.lean` prove the same fact inline, once each, and could use it.
  `Feasible.lean` no longer has a theorem on feasibility, so its name is out of date; a renaming is the PI's call.
- **Item 2, as built** (2026-12-22). The necessity is `GradedPencilNondegFeasible.hub_conditions` (`Nondegenerate.lean`), over
  any field and with no finiteness at all. It uses one count three times (`PencilNondegConditions.card_add_card_le`): `m`
  independent normals in the subspaces of `|S|` hubs near one body give `m + |S| ≤ 4`. This is shorter than §2.5, which also
  uses a spanning pair. `gradedPencilNondegFeasible_iff` keeps its name and gains `[Finite β]` only; loops are excluded on
  both sides by `GradedPencilNondegFeasible.loopless`. In the blueprint the necessity is told once, in dimension `d`
  (`lem:pencil-d-nondegenerate-necessary`, new); `lem:pencil-nondegenerate-necessary` is its case `d = 3`.
- **Item 1, as built** (2026-12-22). The route of the hand-off worked. The choice of indices is one predicate,
  `Graph.IsPencilIndexing G S f t` (`f` the indices of the normals of the hubs, `t` those of the points of `S`), with a lemma
  each for one body, an edge, and a body with two neighbours; items 5 and 6 can add theirs. One lemma turns it into a
  parameter point (`exists_steerPoint_eq_smul_pi_single`), the nonzero normal at a body that is not a hub included. Two sets
  of two that share a body are coloured by that body alone, so equal sets are no case of their own. The hypotheses are
  `[Infinite K] [Finite α] [Finite β] [G.Loopless]`.
- **The open (the PI, 2026-12-22).** The question as put: "Should PENCIL-NONDEG open next, ahead of PENCIL-FIGURES, as a
  Lean formalization instead of a research phase?", with the recommendation to start "with this theorem and with claim (c)
  restated using the two conditions", and what it costs: text about to be read would change. The answer: "Yes, let's open
  PENCIL-NONDEG first."
- **The scope (the PI, 2026-12-22).** Asked what the phase includes beside the theorem and claim (c), the PI chose all four
  options: "Delete the old proof (Recommended)", "Distinct points and panels (Recommended)", "Paths and subgraphs
  (Recommended)", "Finite-field example (Recommended)". They are items 3, 6, 5 and 7.
