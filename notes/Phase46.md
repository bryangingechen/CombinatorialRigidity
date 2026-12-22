# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** in progress, opened 2026-12-22 with the PI, ahead of PENCIL-FIGURES. A Lean formalization, not research:
the theorem was proved on paper (`notes/PencilNondeg.md` §2), and is in Lean in every dimension `d ≥ 3` (items 1 and 2).
**Next: item 4, claim (c) restated** (it changes a main result's statement). Dispatches run in cloud sessions (`CLOUD.md`), on the branch `cloud/46`.

## Current state

**Items 1 to 3 are done**, so the theorem is: a finite multigraph without loops has a pencil realization that is
nondegenerate in dimension `d ≥ 3`, over an infinite field, exactly when (A) `|N_{≥3}[v]| ≤ 3` at every body `v` and (B) no
triangle contains two bodies of degree at least three. At `d = 3` it is `pencilNondegFeasible_iff`
(`thm:pencil-nondegenerate-characterization`), and in dimension `d` `gradedPencilNondegFeasible_iff_hub_conditions`
(`lem:pencil-nondegenerate-dimensions`), both in `EveryDimension/Characterization.lean`. The old proof of the second, by a
projection to `K⁴`, is deleted. Claim (c) of the pencil realization theorem still supposes a nondegenerate realization; item 4
restates it with (A) and (B) as its hypothesis.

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
- [x] **2. The theorem in dimension `d`** (2.4, 2.5): the `iff` for `GradedPencilNondegFeasible`, necessity proved directly in
  dimension `d` and over any field; `gradedPencilNondegFeasible_iff` becomes its corollary.
- [x] **3. The old proof deleted**: 21 declarations of `EveryDimension/Feasible.lean`, and two lemmas of `Realization.lean` that
  served them alone. The proof of `lem:pencil-nondegenerate-dimensions` went with item 2; no node served it alone.
- [ ] **4. Claim (c) restated**: `Graph.graded_pencil_claims`, `PencilClaims`, `pencilClaims_of_nonempty` and
  `pencil_realization_theorem` with (A) and (B) in place of feasibility, the old form a corollary; the witnesses of
  `Nonvacuity.lean`, `formalization.yaml`, and the axioms of the 21 main results; the overview's theorem and its text.
  **Changes a main result's statement**, at the PI's word.
- [ ] **5. Paths and subgraphs** (2.7): the points of a path of two edges are independent at a general nondegenerate realization;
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

**The next concrete commit is item 4, claim (c) restated, in Lean and in the blueprint together. Item 5 follows in the same
dispatch, as a commit of its own.**

**Item 4: claim (c) becomes an equivalence** (the coordinator's choice of form, 2026-12-22): for a simple `G`, (A) and (B) hold
*if and only if* `G` has a nondegenerate pencil realization at the deficiency rank. `→` is the new claim, and `←` is
`hub_conditions`. So the old form follows at once, and the theorem says by itself that the conditions are the right ones.
Read in the source on 2026-12-22, not compiled:
- *In dimension `d`*: the third conjunct of `Graph.graded_pencil_claims` (`EveryDimension/Generic.lean`) has the hypothesis
  `GradedPencilNondegFeasible K (m + 1) G`, used in one place, by `hasGradedNondegPencilRealization_of_simple`. With (A) and (B)
  in its place, `gradedPencilNondegFeasible_iff_hub_conditions` at `2 ≤ m + 1` gives it back; `G.Simple` extends `G.Loopless`,
  and `Finite β` is there. `Generic.lean` imports `Characterization.lean` since item 2.
- *At `d = 3`*: `PencilClaims` (`Motive.lean`) has `PencilNondegFeasible K G` in its first conjunct. `pencilClaims_of_nonempty`
  (`Lifted/Statements.lean`) then passes the conditions on as they are, with no use of `gradedPencilNondegFeasible_two_iff`.
- *The direction `←`*: by `GradedPencilNondegFeasible.hub_conditions` and `PencilNondegFeasible.hub_conditions`, a realization at the
  deficiency rank being one. With `→` it gives the old form, in one line each.
- *A name for (A) and (B)*: four statements spell them out now, and item 4 adds two, one of them in `Motive.lean`, so a `def` on
  `Graph` there is worth it. The conjunction must stay reachable for the users of `hub_conditions`, which destructure it.
- *The witness*: `graded_pencil_claims_generic_witness` (`Nonvacuity.lean`) passes feasibility to the third conjunct; its (A) and (B)
  are `banana_single_pencilNondegFeasible.hub_conditions`.
- *Text*: `thm:pencil-realization-theorem` (c), `thm:pencil-nondegenerate-rank` (2) and `cor:pencil-claims` (c), with the
  note after the first; in `formalization.yaml` the three rows of these theorems and their two entries further down.

- *Outside the blueprint*: the statements of the theorem in `README.md` (two) and `home_page/index.md`, and in `intro.tex` the
  paragraph that states it. The accounts of phases 39 to 42 tell history and stay.
- Part (2) of `thm:pencil-nondegenerate-rank` keeps the old form (the coordinator, 2026-12-22): its proof is by feasibility.

The PI agreed to a restatement by the two conditions at the open (*Decisions*), and has not seen its form as an equivalence. It
goes to GitHub's `master` once they have.

**Item 5 in Lean** (read in the source on 2026-12-22, not compiled). The target: a finite graph without loops that has a
nondegenerate realization has one whose restriction to *every* subgraph `H ≤ G` is nondegenerate, over an infinite field.
- *The index lemma*: `Graph.IsPencilIndexing G {v, a, b} f t` at a hub `v` with two different neighbours, by §2.7, beside
  `Graph.exists_isPencilIndexing_triple`, which is the case where `v` is not a hub. `exists_steerPoint_eq_smul_pi_single` turns it
  into a parameter point, and `exists_forall_mem_of_isZariskiOpen` finds one point for all paths and for `steerSet`, as in the proof
  of `pencilNondegFeasible_iff`. The hypotheses are (A) and (B), which a nondegenerate realization gives by `hub_conditions`.
- *The restriction*: `IsNondegPencilRealization.mono` (`Motive.lean`) asks for the independence on `H.closedNbhd v` at a body that is a
  hub of `G` and not of `H`; there `H.closedNbhd v` has at most three members, so it is a path, an edge or `{v}`.
- *The old proof goes*: `Lifted/GenericSteer.lean` proves the lemma in the older chart, from `hdem`. Its three users are in
  `EveryDimension/LiftCases.lean`, which can import `Characterization.lean` (that one imports `Lift.lean` and `Witness.lean` only).
  `LiftCutEdge.lean` imports `GenericSteer.lean` too. Once unused, delete the module, and what served it alone in `Engine.lean`,
  `Steer.lean`, `Reseed.lean` and `Witness.lean`; `LiftWitness.lean` and `Characterization.lean` use some of these.
- *Blueprint*: `lem:pencil-nondegenerate-restrict` with the new statement and the proof of §2.7 in the chapter's notation; its
  uses in `pencil-nondegenerate.tex` (three `\uses`, `eq:pencil-put-back`, the remark on `d = 3`) and in the overview (two).

**A finding on the Lean, for the PI or a later commit**: `PencilNondegFeasible.hub_conditions` (`Motive.lean`), the necessity at
`d = 3`, is proved by itself. It would follow in one line from `gradedPencilNondegFeasible_two_iff` and
`GradedPencilNondegFeasible.hub_conditions`, without `[Finite α]`; all its users are downstream of `Nondegenerate.lean`. The note
after `lem:pencil-nondegenerate-necessary` would go. The two lemmas under it have other users and stay.

After Phase 46: PENCIL-FIGURES, then ORIGAMI, each opened with the PI.

## Decisions made during this phase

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
