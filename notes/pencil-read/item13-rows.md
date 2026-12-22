# Item 13: every row of the node table, and MERGE's lists

Phase 45d, 2026-12-22, before the labels are renamed (item 12). Slice 9's table
(`rebuild/slice9-node-table.md`) has a row for each of the 262 environments of `pencil.tex`, `main-component.tex` and
`pencil-d.tex`, with a proposed fate, which the PI answered at 45b's close. The three files are gone. This file says
what became of the rows, by `python3 notes/pencil-read/rebuild/item13_rows.py`, which compares the fates with the labels
of the blueprint and checks that each departure is named here.

## The count

Of the 262 rows, 230 ended as the table and the PI's answers have them. The other 32 are below, each with its
reason and where it was decided. 18 of them have a label, and 14 are formalization notes and a remark without one.

The rows cited 432 Lean names. 294 are cited by the new chapters, 110 are in the Lean and no longer cited, by the rule on
pins of 2026-12-17, and 28 are deleted or renamed: by MERGE; by items 2, 6, 11, 16, 17 and 23; and by the two shorter
proofs of 2026-12-21 (the heights at a cut vertex and at a path of bridges, and the collineation lemma).

## Kept, where the table merges or drops

| Row | Where | Why |
|---|---|---|
| `def:pencil-distinct-realization` | `pencil-realizations.tex` | the theorem's own form at `d = 3`, by its points; the subsection on dimension three compares it with the definition in dimension `d` (item 35) |
| `lem:pencil-config-distinct-realization` | `pencil-lifting.tex` | a node of "Dimension three": it takes the plane at each body, and no normal vectors (`lifting.md`, *Fates changed*, 1) |
| `fmlnote:pencil-claims` | `pencil-realizations.tex` | a note of its own beside the three definitions it is about; four places cite it |
| `fmlnote:pencil-lifting-space` | `pencil-lifting.tex` | this is the one note on the ambient sets that the table asks for, under the old label |
| `lem:pencil-chain-span-certificates` | `pencil-induction.tex` | the PI's answer at 45b's close: it stays with its Lean |

## Gone, where the table keeps, restates or moves

| Row | Where its content is | Decided |
|---|---|---|
| `lem:pencil-bridge-fibre` | one lemma for the heights at a cut vertex and at a path of bridges | the PI, 2026-12-21 (`induction.md`, *One lemma for two steps*) |
| `def:pencil-line-pairing`, `lem:pencil-line-pairing-join` | not needed: the tetrahedron lemma has a shorter proof | item 11 (`lifting-reads.md`) |
| `lem:pencil-ear-hinge-span` | the proof of the step at one interior body, its one user | `induction.md`, group 5, departure 1 |
| `def:pencil-ear-data`, `lem:pencil-ear-data` | cases of `def:pencil-d-ear-data` and `lem:pencil-d-ear-data` | `induction.md`, section 3 |
| `def:pencil-step-applies`, `thm:pencil-step-induction` | the list of cases at the start of `pencil-induction.tex`, and the proof of `thm:pencil-lifted-coverage` | item 11 (`induction-reads.md`) |
| `def:extensor-through-flat` | the definition of a pencil realization is by subspaces, and the extensors are in its note | item 35, approved by the PI |
| `lem:pencil-d-lifted-rank-three` | the note after `def:pencil-d-configuration`, with its Lean cited by `def:pencil-d-lifted-rank` | `lifting.md`, *Fates changed*, 2 |
| `lem:pencil-d-nondegenerate-maps` | the proofs of its two users | `nondegenerate.md` |
| `fmlnote:pencil-lifted-main-picture-open` | not needed: the lemma has the hypotheses that the Lean has | `lifting.md`, group 2 |
| `fmlnote:singleton-bound-split` | not needed: the Lean has the proof of the text | item 29 |

## The notes and the remark without a label

Named by their line of `pencil-d.tex` at slice 9. Item 15 rewrote the thirteen notes as prose on 2026-11-24. A note
stays where the text and the Lean still differ.

| Row | What it said | Now |
|---|---|---|
| `pencil-d.tex:2270` | the count of chains, without segments | the note after `lem:pencil-d-chain-count` |
| `pencil-d.tex:2548` | two stars, by the quotient and not by a basis | the note after `lem:pencil-d-two-stars` |
| `pencil-d.tex:2980` | a nonzero coefficient in place of a component | goes: the text has the argument of the Lean (`induction.md`, group 4, departure 2) |
| `pencil-d.tex:3311` | glued ends, without the merged deficiency | goes: the same (group 4, second commit, departure 2) |
| `pencil-d.tex:3406` | meeting planes, by a `3 × 3` inverse | replaced: the text has only that the functions are linear, and the note is about the functions at `x_1` and `x_2` (the same place, departure 3) |
| `pencil-d.tex:3648` | the normal form of a polygon, by a correction of the last coordinate | the note after the lemma |
| `pencil-d.tex:3800` | the joins of the triangle, by three functionals | the note after `lem:pencil-d-polygons` |
| `pencil-d.tex:3962` | the placement of a cycle in one step | goes: the text has one case too (`induction.md`, group 3) |
| `pencil-d.tex:4566` | two bodies, the rank by two bounds | the note after the base case, `pencil-reduction.tex` |
| `pencil-d.tex:5616`, `pencil-d.tex:5712`, `pencil-d.tex:6030`, `pencil-d.tex:6256` | the lifts: an open condition, the triangle, the pendant triangle, the good ear | go: the chapter's proofs are written anew (`nondegenerate.md`; its two readers found three notes, of which one is left) |
| `pencil-d.tex:6686` | the remark on a route without lifts at `d = 3` | the paragraph on it in "Dimension three" (`nondegenerate.md`, call 3) |

## MERGE's lists (`notes/Phase45c.md`, *Hand-off*)

- **(a)** The four pairs whose proof at `d = 3` told the older argument: each is one node now, `cor:pencil-d-flat-lifted-rank`,
  `lem:pencil-d-lifted-one-witness`, `lem:pencil-d-rank-collineation` and `lem:pencil-d-rank-scale-shift`.
- **(b)** The four derived steps are merged into the steps in dimension `d`. The two files with one declaration each are
  folded (item 8).
- **(c)** The bound by the radical is `lem:pencil-d-form-radical`. The transport half is a lemma of its own,
  `lem:pencil-d-lift-transport`, in the subsection of results that no later proof uses.
- **(d)** The sentences that told the older proofs are gone with their files. The overview's sections 6 and 8 have the
  argument by the radical, for `3 ≤ d ≤ 6`, with why `d + κ ≤ 6` and that the case `d ≥ 7` is not known. Its section 9 tells
  the older proof at three interior bodies, with the commit that has its Lean.
- **(e)** The nodes that MERGE removed are not in the new chapters. `lem:pencil-insertion` is merged into
  `lem:pencil-d-insertion`, `lem:pencil-ear-data-open` is a sentence, and `lem:pencil-three-points` is kept.
- **(f)** S18 and S19 are landed (item 3).
- **(g)** The names of deleted Lean in `TACTICS-QUIRKS.md` and `notes/FRICTION.md` are history, and stay by 45b's rule.

## Lean with neither a caller nor a node: a question for the PI

**Answered, 2026-12-22**: the ten under the two *Delete* groups go, the twelve under *Keep* stay (`notes/Phase45d.md`,
*Decisions*). Deleted the same day (`2e1feab2`). The labels and paths below are those of before item 12.

By `python3 notes/pencil-read/rebuild/slice8_lean_graph.py unused CombinatorialRigidity/Molecular/Molecule/Pencil`, a
search of names in the code without its comments: 22 declarations, 215 lines. (The first version of this list, in commit
`369f9b41`, had 27: the script did not count `foo.mp` as a use of `foo`. It is corrected.) Decision 5 (a) of 45b's
close deletes such Lean, and names the lemmas it meant. These came later, so nothing was deleted before the PI's answer.

- *Delete*, nine declarations, about 100 lines. The four at `d = 3` of `MainComponent/FlatRank.lean`: the bound and the case of
  equality of the flat rank, the second equivalence of its corollary, and
  `Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three`. And five helpers: `Graph.liftingRestrict_preimage_fst_apply`,
  `span_supportExtensor_eq_top_of_linearIndependent`, `flatSigma_pointJoin`, `flatPi_pointJoin` and
  `pencilPicturePoint_extPicture_some`.
- *Delete, against an earlier answer*: `dualAnnihilator_starGrade_sup_starGrade`, that a form is zero on two stars exactly
  when it factors through the projection from their line. At 45b's close the PI kept this sentence of
  `lem:pencil-d-two-stars` with its Lean (decision 5 (c), S9). The rebuilt chapter does not have the sentence (its part (2)
  is on the radical), and no proof uses it. Either the sentence comes back or the Lean goes.
- *Keep*, as each formalizes a clause that the text states: `Graph.finrank_liftingSpace_eq_three_add_deficiency_iff`,
  the second equivalence of `cor:pencil-d-flat-lifted-rank`; `dotPerp_range_gradeSigma` with the four that only it uses, a
  clause of `lem:pencil-d-condition-linear`; `exists_hasPencilPlaneRealization_one_iff`, dimension two;
  `Graph.IsAdmissiblePicture.mem_liftingSpace_iff_coplanar`, the condition at `d = 3`.
- *Keep*, as they are `simp` lemmas, whose uses such a search does not see: `pencilXPoly_eval`,
  `pencilConfigPointGrade_apply_zero` and `_one`, `toPatchedBodyHinge_graph`.

The ten deletions were tried on a copy (2026-12-22): 112 lines go, the whole build has no warning, `lake lint` passes, and
the 21 main results print the same axioms. The docstrings that name the ten were not changed there.
