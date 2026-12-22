# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem is proved on paper (`notes/PencilNondeg.md` §2, checked by the coordinator). **Next: item 1.**
Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

Nothing is built. The target is one theorem: a finite multigraph without loops has a pencil realization that is
nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A) `|N_{≥3}[v]| ≤ 3` at every body `v` and (B) no
triangle contains two bodies of degree at least three. Necessity at `d = 3` is in the tree
(`PencilNondegFeasible.hub_conditions`, `lem:pencil-nondegenerate-necessary`). Claim (c) of the pencil realization
theorem is then restated with (A) and (B) as its hypothesis.

## Architectural choices made up front

- **The conditions keep the form of `PencilNondegFeasible.hub_conditions`**, so its users don't change. Whether they
  get a name (a `def` on `Graph`) is item 1's call; `PencilNondegConditions` is taken by the geometric conditions.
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

- [ ] **1. The theorem at `d = 3`** (2.1 to 2.3): (A) and (B) give `PencilNondegFeasible K G`; with `hub_conditions`, an `iff`.
  The two index lemmas (2.2, at an edge; 2.3, at a body of degree at most two with two neighbours) are pure combinatorics of
  `Fin 4` and come first. If the whole does not fit one commit, they are the first one.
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
- [ ] **6. Distinct points and panels** (2.8), and the overview's third open question answered in part, `K_{2,3}` included.
- [ ] **7. The finite-field example** (2.6): infinite cannot be dropped from the theorem.
- [ ] **8. The close.**

## Blockers / open questions

- None. Not in scope, for `notes/IdeaBacklog.md` at the close: which multigraphs with (A) and (B) have a nondegenerate realization
  at the deficiency rank (parallel edges share a hinge); how large a finite field must be for a given graph.

## Hand-off / next phase

**The next concrete commit is item 1**: the two index lemmas, then the `iff` at `d = 3`. Its node goes into
`pencil-nondegenerate.tex`, after `lem:pencil-parametrization`, which the proof uses, and a sentence beside
`lem:pencil-nondegenerate-necessary` points to it. The same commit changes every sentence that says the question is open
(`notes/PencilNondeg.md` §5): the one after that lemma, and in `pencil-theorem.tex` the paragraph on (c) after the theorem
and the first open question of its last section. If the `iff` does not fit the session, land the two index lemmas alone,
leave those sentences, and say so here.

**Item 1 in Lean** (each name read in the source on 2026-12-22, the route not compiled; a shorter one is welcome). The target:
`theorem pencilNondegFeasible_iff [Infinite K] [Finite α] [Finite β] {G : Graph α β}`, with `G` loopless, between
`PencilNondegFeasible K G` and the two conjuncts of `PencilNondegFeasible.hub_conditions`, in a new file downstream of
`EveryDimension/Lift.lean`.
- *The selectors*: `exists_isFin3SelectorOf_of_ncard_le_three` (`Chart.lean`), by (A) at every body, and by
  `ncard_closedNbhd_le_three_of_not_pencilHub` (`Motive.lean`, needs `[Finite β]`) where the body is no hub.
- *The goal*: by `steerSet_nonempty_iff` (`Lift.lean`), `(steerSet G hubSel nbrSel).Nonempty`; `mem_steerSet_iff` gives it as
  five conditions, each Zariski-open (see the proof of `isZariskiOpen_steerSet`), so `exists_forall_mem_of_isZariskiOpen`
  (`Feasible.lean`), over conditions and bodies, asks for one parameter point `s` for each.
- *The points `s`*: from the index map, `exists_injective_extension_of_isFin3SelectorOf` (`Witness.lean`) fills the slots, and
  `exists_smul_cross₃_pi_single` (`Engine.lean`) gives `p_v` as a multiple of a basis vector.

After Phase 46: PENCIL-FIGURES, then ORIGAMI, each opened with the PI.

## Decisions made during this phase

- **The open (the PI, 2026-12-22).** The question as put: "Should PENCIL-NONDEG open next, ahead of PENCIL-FIGURES, as a
  Lean formalization instead of a research phase?", with the recommendation to start "with this theorem and with claim (c)
  restated using the two conditions", and what it costs: text about to be read would change. The answer: "Yes, let's open
  PENCIL-NONDEG first."
- **The scope (the PI, 2026-12-22).** Asked what the phase includes beside the theorem and claim (c), the PI chose all four
  options: "Delete the old proof (Recommended)", "Distinct points and panels (Recommended)", "Paths and subgraphs
  (Recommended)", "Finite-field example (Recommended)". They are items 3, 6, 5 and 7.
