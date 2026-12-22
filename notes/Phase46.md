# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem is proved on paper (`notes/PencilNondeg.md` §2), and in Lean at `d = 3` (item 1). **Next: item 2, the theorem
in dimension `d`.** Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Item 1 is done**: `pencilNondegFeasible_iff` (`EveryDimension/Characterization.lean`,
`thm:pencil-nondegenerate-characterization`) is the theorem at `d = 3`. The target is one theorem: a finite multigraph
without loops has a pencil realization that is nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A)
`|N_{≥3}[v]| ≤ 3` at every body `v` and (B) no triangle contains two bodies of degree at least three. Claim (c) of the pencil
realization theorem is then restated with (A) and (B) as its hypothesis.

## Architectural choices made up front

- **The conditions keep the form of `PencilNondegFeasible.hub_conditions`**, so its users don't change. Whether they
  get a name (a `def` on `Graph`) was item 1's call: they have none, as only two statements have them. Item 4 may revisit it.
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
- [ ] **2. The theorem in dimension `d`** (2.4, 2.5): the `iff` for `GradedPencilNondegFeasible`, necessity proved directly in
  dimension `d` and over any field; `gradedPencilNondegFeasible_iff` becomes its corollary.
- [ ] **3. The old proof deleted**: the declarations of `EveryDimension/Feasible.lean` from `exists_mem_notMem_two` on that only the
  projection used (22 of them, about 550 lines, are named in no other file; keep those the new proof uses), and the
  proof of `lem:pencil-nondegenerate-dimensions` with the nodes that serve it alone.
- [ ] **4. Claim (c) restated**: `Graph.graded_pencil_claims`, `PencilClaims`, `pencilClaims_of_nonempty` and
  `pencil_realization_theorem` with (A) and (B) in place of feasibility, the old form a corollary; the witnesses of
  `Nonvacuity.lean`, `formalization.yaml`, and the axioms of the 21 main results; the overview's theorem and its text.
  **Changes a main result's statement**, at the PI's word.
- [ ] **5. Paths and subgraphs** (2.7): the points of a path of two edges are independent at a general nondegenerate realization;
  `lem:pencil-nondegenerate-restrict` without its hypothesis on the neighbours lost, and its three uses in `LiftCases.lean`.
- [ ] **6. Distinct points and panels** (2.8), and the overview's open question on distinct points and panels (its second
  since item 1) answered in part, `K_{2,3}` included.
- [ ] **7. The finite-field example** (2.6): infinite cannot be dropped from the theorem.
- [ ] **8. The close.**

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate realization
  at the deficiency rank (parallel edges share a hinge); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is item 2, the theorem in dimension `d`**: necessity over any field with no projection
(`notes/PencilNondeg.md` §2.5), the `iff`, and `gradedPencilNondegFeasible_iff` as its corollary. **Item 3 follows in the same
dispatch, as a commit of its own**, since item 2 leaves the old proof without a user. If the `iff` does not fit, land the
necessity alone and say so here.

**Item 2 in Lean** (names read in the source on 2026-12-22, the route not compiled):
- *Necessity*: `HasPencilPlaneRealization.normal_mem_plane_of_mem_closedNbhd` (`EveryDimension/Realization.lean`) puts the
  normal `b_w` in `Π_v` for `w ∈ N[v]`; the third conjunct of `PencilNondegConditions` (`EveryDimension/Nondegenerate.lean`)
  bounds `dim ⋂ Π_w + |S|` by 4. (A) is that bound at four hubs, whose subspaces all contain `b_v ≠ 0`; (B) is it at `{y, z}`,
  and at `{x, y, z}` if `x` is a hub too. No finiteness of `β` is needed. The home is `Nondegenerate.lean` or `Feasible.lean`.
- *The `iff`*: a new theorem in `EveryDimension/Characterization.lean`, from the necessity,
  `pencilNondegFeasible_iff` and `IsNondegPencilPlaneRealization.map_gradeEmbed`, which is all that the direction `←` of
  `gradedPencilNondegFeasible_iff` uses.
- *The old statement as a corollary*: `gradedPencilNondegFeasible_iff` has no hypothesis on `β` or on loops today. A loop
  makes both sides false, by condition (i), but the new proof needs `[Finite β]`. Its two users are
  `hasGradedNondegPencilRealization_of_simple` (`Generic.lean`) and `Nonvacuity.lean`; check whether both have it. It sits in
  `Feasible.lean`, upstream of the characterization, so it has to move downstream, and `Generic.lean` has to import that.
- *Blueprint*: `thm:pencil-nondegenerate-characterization` is at `d = 3`, in the first subsection of the chapter. The
  statement in dimension `d` goes to `lem:pencil-nondegenerate-dimensions`, whose proof changes with the Lean: §2.4 and
  §2.5 in place of the projection. The necessity is told once. If it gets a node of its own in dimension `d`, then
  `lem:pencil-nondegenerate-necessary` is its case `d = 3` and does not repeat the argument.

**Item 3 in Lean** (counted at `0beeeb90`): from `exists_mem_notMem_two` to `exists_proj_of_pencilNondegConditions`,
`Feasible.lean` has 22 declarations. `exists_forall_mem_of_isZariskiOpen` is used in `Characterization.lean` and stays. The
other 21 are named in no other Lean file and pinned by no node. Nothing above them loses its last user:
`isZariskiOpen_univ` is used by `isZariskiOpen_imp`. The module's docstring describes the old proof.

After Phase 46: PENCIL-FIGURES, then ORIGAMI, each opened with the PI.

## Decisions made during this phase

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
