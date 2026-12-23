# Phase 46 — PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization (work log)

**Status:** ✓ complete, opened 2026-12-22 with the PI and closed 2026-12-23. Two conditions on the graph decide which multigraphs have
a nondegenerate pencil realization, claim (c) of the pencil realization theorem is stated by them, and which multigraphs satisfy the
conclusion of claim (b) is answered too. A Lean formalization of proofs on paper (`notes/PencilNondeg.md` §2). Next: PENCIL-STEPS, not
open, with the PI (*Hand-off*). Summary: ROADMAP §46.

## What it delivered

A *hub* is a body of degree at least three. The two conditions, `Graph.PencilHubConditions` (`Motive.lean`), are: (A) every hub has at
most two neighbours that are hubs, that is, `|N_{≥3}[v]| ≤ 3` at every body `v`; (B) no triangle contains two hubs. Files are in
`Molecular/Molecule/Pencil/EveryDimension/`, and `K` is infinite unless said.

| Result | Lean | Blueprint |
|---|---|---|
| a finite multigraph without loops has a nondegenerate realization at `d = 3` iff (A) and (B); the 22nd main result, its witness at `K_{2,3}` | `pencilNondegFeasible_iff` (`Characterization.lean`) | `thm:pencil-nondegenerate-characterization` |
| the same in every dimension `d ≥ 3` | `gradedPencilNondegFeasible_iff_hub_conditions` | `lem:pencil-nondegenerate-dimensions` |
| (A) and (B) are necessary in every dimension, over any field | `GradedPencilNondegFeasible.hub_conditions` (`Nondegenerate.lean`) | `lem:pencil-d-nondegenerate-necessary` |
| over every finite field they are not sufficient | `exists_pencilHubConditions_not_gradedPencilNondegFeasible` | `lem:pencil-finite-field` |
| claim (c): a simple graph has a nondegenerate realization at the deficiency rank iff (A) and (B) | `Graph.graded_pencil_claims`, `PencilClaims` | `cor:pencil-claims`, `thm:pencil-realization-theorem` |
| at a general nondegenerate realization the points of every path of two edges are independent | `holdsGenerally_linearIndepOn_path` | `lem:pencil-path-independent` |
| so some nondegenerate realization restricts to one of every subgraph | `exists_isNondegPencilRealization_forall_restrict` | `lem:pencil-nondegenerate-restrict` |
| different panels at every edge in no triangle, equal panels in a triangle | `holdsGenerally_plane_ne`, `IsNondegPencilPlaneRealization.plane_eq_of_triangle` | `lem:pencil-distinct-panels` |
| distinct points and panels at the deficiency rank, for simple graphs with (A) and no triangle | `exists_hasPencilPanelRealization_distinct` (`Generic.lean`) | `thm:pencil-distinct-points-panels` |
| claim (b) for multigraphs without loops: iff `def_d(G) = def_d(G_s)`, iff the ends of any two parallel edges lie in a set `X` with `def_d(G_s[X]) = 0` | `Graph.hasGradedDistinctPencilRealization_tfae` (`Generic.lean`) | `thm:pencil-parallel-edges` |

One main result's statement changed, claim (c), at the PI's word. Of the overview's four open questions two are answered, on nondegenerate
realizations and on parallel edges, and one in part, on distinct points and panels; two are left. The old proofs of `lem:pencil-nondegenerate-dimensions`, by a projection
to `K⁴`, and of `lem:pencil-nondegenerate-restrict` are deleted. `EveryDimension/Feasible.lean` is now `ZariskiOpen.lean`.

**Checked on the tree of the close**: `lake build` with no warning, `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh` and
`scripts/check-docstring-labels.py` pass, and each of the 22 main results of `formalization.yaml` depends on exactly `propext`,
`Classical.choice` and `Quot.sound` (`lake lean` on the harness of `PHASE-BOUNDARIES.md`).

## Lemma checklist

The numbers are cited in `notes/pencil-read/unread-by-the-pi.md` §8, `notes/PencilNondeg.md`, `notes/FRICTION.md` and commit messages.

- [x] **1.** The theorem at `d = 3`. **2.** The theorem in dimension `d`. **3.** The old proof deleted. **4.** Claim (c) restated.
- [x] **5.** Paths and subgraphs. **6a.** Distinct panels. **6b.** Distinct points and panels at the deficiency rank. **7.** The
  finite-field example. **8.** Which multigraphs satisfy claim (b).
- [x] **9a.** The last changes to the Lean. **9b.** The close.

## Blockers / open questions

None. Two questions that the phase leaves are in `notes/IdeaBacklog.md`: which multigraphs with (A) and (B) have a nondegenerate
realization at the deficiency rank, and how large a finite field must be for a given graph.

## Hand-off / next phase

**Next: PENCIL-STEPS, which opens with the PI** and takes its phase number then (`PHASE-BOUNDARIES.md` *When this commit opens a
phase*): the steps of the pencil induction at `d = 3` proved from the general ones, and then the file names in `Pencil/Lifted/` and
`Pencil/EveryDimension/`. Plan: `notes/pencil-read/unread-by-the-pi.md`, *The findings on the Lean*. After it PENCIL-FIGURES, with the
PI, whose open takes the PI's comments on the text that the PI has not read; section 8 of the same file lists what Phase 46 changed there.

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
- **Pushing to GitHub's `master` (the PI, 2026-12-22).** Asked whether checked Phase 46 commits other than item 4 may be pushed
  there when CI is green, and whether the `Claude-Session` line may stay in cloud workers' commits, the PI answered: "Yes, to
  both of your questions in this session." Item 4 waited for the PI's word on its statement (the entry above).
- **The open (the PI, 2026-12-22).** The question as put: "Should PENCIL-NONDEG open next, ahead of PENCIL-FIGURES, as a
  Lean formalization instead of a research phase?", with the recommendation to start "with this theorem and with claim (c)
  restated using the two conditions", and what it costs: text about to be read would change. The answer: "Yes, let's open
  PENCIL-NONDEG first."
- **The scope (the PI, 2026-12-22).** Asked what the phase includes beside the theorem and claim (c), the PI chose all four
  options: "Delete the old proof (Recommended)", "Distinct points and panels (Recommended)", "Paths and subgraphs
  (Recommended)", "Finite-field example (Recommended)". They are items 3, 6, 5 and 7.
- **As built.**
  - The choice of indices is one predicate, `Graph.IsPencilIndexing G S f t`; the necessity is one count,
    `PencilNondegConditions.card_add_card_le`, and at `d = 3` it is the case of dimension `d`.
  - The equivalence in claim (c) is the coordinator's choice of form. Part (2) of `thm:pencil-nondegenerate-rank` keeps the old one,
    as its proof is by feasibility.
  - Item 8 is one `List.TFAE` for any `H` with `H.IsSimpleficationOf G`, checked before by `notes/scripts/natural/parallel_rigid.py`.
