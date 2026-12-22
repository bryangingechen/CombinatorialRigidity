# The chapter on nondegenerate realizations (Phase 45d, item 9)

The details of the overview's section 7 (`sec:pencil-theorem-nondegenerate`) and of the lifts of its section 8
(`sec:pencil-theorem-every-dimension`): claim (c), in one chapter, `pencil-nondegenerate.tex`, which replaces
`main-component.tex` and `pencil-d.tex`. Both are deleted, so the rebuild of the three old chapters as six is
complete. Written by the coordinator, 2026-12-22. "mc 118" is row 118 of `main-component.tex` in slice 9's node
table (`rebuild/slice9-node-table.md`), "pd 92" row 92 of `pencil-d.tex`. This is the account of the chapter's first
version; item 11 redrafted it the same day, with another order and one more node (`nondegenerate-reads.md`).

## The outline

| subsection | nodes, in order | from |
|---|---|---|
| Nondegenerate realizations in dimension three | note; `def:pencil-d-steer`; `lem:pencil-d-steer`; `def:pencil-d-general-nondegenerate`; `lem:pencil-generic-steer` | pd 94; mc 125 |
| Lifts | `def:pencil-d-lift`; `def:pencil-d-lifted-realization`; `lem:pencil-d-lift-realization`; `lem:pencil-d-lift-maps`; `def:pencil-d-nondeg-lift-rank`; `lem:pencil-d-lift-one-witness`, note | pd 92, 96 to 99 |
| From smaller graphs to `G` | `lem:pencil-d-lift-transfer`; `lem:pencil-d-lift-small`; `lem:pencil-d-lift-cut-edge`; `lem:pencil-d-lift-pendant`; `lem:pencil-d-lift-pendant-triangle` | pd 100, 102, 104 to 106 |
| Without a planar-rigid set | `lem:pencil-lifted-planes-separate`; `lem:pencil-lifted-conjunct-three`; `lem:pencil-d-lift-no-rigid` | mc 123, 124; pd 108 |
| A body of degree two in a planar-rigid set | `lem:pencil-d-good-ear`; `lem:pencil-d-lift-ear`; `lem:pencil-d-ear-extend`; `lem:pencil-d-ear-free`, note | mc 126; pd 109, 111 to 113 |
| The theorem in every dimension | `lem:pencil-d-nondegenerate-feasible`; `thm:pencil-d-generic`; `cor:pencil-d-claims` | pd 93, 114, 116 |
| Dimension three, examples and remarks | `lem:pencil-lifted-two-hubs-obstruction`; `rem:pencil-lifted-flatness`; `rem:pencil-d-lift-scenes`; `lem:pencil-d-lift-transport` | mc 119, 120; pd 97 (a half), 115 |

**Merged**, and the label goes: `lem:pencil-rigid-good-ear` (mc 126) into `lem:pencil-d-good-ear`, whose parts are
renumbered: (i) the body `x` with `a` and `b`; (ii) `G[X]`; (iii) the bodies outside `W_0`; (iv) the deficiencies.
`lem:pencil-d-nondegenerate-maps` (pd 92) into its two users, `lem:pencil-d-lift-realization` and
`lem:pencil-d-nondegenerate-feasible`, whose proofs argue directly.
**Dropped**: `def:pencil-two-ear-graph` with its note (mc 121, 122), a sentence of the proof of
`lem:pencil-lifted-planes-separate`; the notes pd 95, 101, 103, 107 and 110; the remark pd 115, whose content is the
paragraph "Dimension three". **Moved**: `lem:pencil-feasible-hub-conditions` (mc 118) was already in the
realizations chapter; `rem:pencil-maxwell-cremona` and `rem:pencil-jj-count` (mc 28, 43) go to the overview's new last
subsection, "Two remarks on the lifting space", as written but for their citations, as item 10 has it. The lists of terms and
the openings of both files go.
Labels that go with the old subsections: `sec:main-component`, `sec:pencil-d`, `sec:pencil-d-nondegenerate`.

**Fates changed from the table**: pd 92, keep, is merged. mc 121 and 122 were to be dropped, and are. pd 97 is
split: its transport half (S16, kept by the PI) is `lem:pencil-d-lift-transport`, in the subsection that no later proof
uses, which settles the mark that MERGE's list (c) asked for.

**New nodes**, five, each from the text of an old one: the definitions of the parametrization, of a general
nondegenerate realization and of the realization of a family of lifts; the lemmas on the maps of the lifts and on the
lifts of a transformed realization. New remark: the lifts are scenes in Whiteley's sense in higher dimensions
(`rem:pencil-d-lift-scenes`), from the old remark on lifts and scenes. The three displayed equations with labels are
`eq:pencil-incidences`, `eq:pencil-extended-lifts` and `eq:pencil-lifts-of-lifted-picture`.

## Pins

77 to 52: 26 go and one comes. They were pins on helpers, or on the statements merged above. The Lean stays,
unpinned. They are:
`HasNondegLiftRank.hasGradedNondegPencilRealization`, `IsNondegPencilPlaneRealization.map_gradeEmbed`,
`PencilNondegConditions.map`, `PencilSeed.ofGamma`, `.toGamma`, `baseLiftSpaceTilde_eq_ker`, `exists_earExtend_cond_poly`,
`exists_earFree_gammaL`, `exists_injOn_finrank_iInf_map_le`, `exists_linearIndepOn_of_finrank`,
`exists_pencilConfigPoint_of_dotProduct`, `exists_pencilSeed_of_nondeg_of_selectors`, `exists_planeDiff_ne_zero_poly`,
`exists_rowsMap_two`, `exists_rowsMap_three`, `exists_weightedHomogeneousComponent_of_eval_ne_zero`,
`finrank_baseLiftSpaceTilde_pencilConfigPoint_ker`, `isPolyFun_steerNormal`, `isPolyFun_steerPoint`,
`liftNormal_pencilConfigPoint`, `liftVec`, `mem_steerSet_iff`, `steerSet_nonempty_iff`, `Graph.addTwoEar`,
`Graph.closedEar_two_of_triangle`, `Graph.exists_eq_triple_of_minimal`. In the chapter on the induction
`planeDiff` goes, at `lem:pencil-flag-genericity` (call 9). The one that comes is `linearIndepOn_planeNormal_of_subset`, for
part (1) of `lem:pencil-lifted-conjunct-three`. No node of the chapter has more than three.

## Written anew

- **The opening**: why claim (c) has an induction of its own (`K_{2,3}`), what a lift is for, and the order of the
  subsections.
- **The parametrization** as a construction of its own, `Γ(G)` with the vector `m_v` and six auxiliary vectors at each
  body, before the lemma on it, and the notion of a property that holds at a general nondegenerate realization, with the
  two ways in which the proofs use it. The old lemma had thirteen pins, and its proofs spoke of seeds and selectors.
- **The lifts at `d = 3`**: the space `L(p, π)^{d-3}` is one point there, so the lemmas hold from `d = 3` on, and no
  proof has a case "at `d = 3`".
- **One witness** (`lem:pencil-d-lift-one-witness`): the space of extended lifts `L~(p)`, the kernel of a matrix in the
  points, with its dimension in one equation. The passage to a homogeneous polynomial is by rescaling the points.
- **A cut edge**: the linear map that glues the two realizations is built from two pairs of planes through the common
  line, chosen by one argument on both sides.
- **The polynomial `E_Z`** for the steps that put back bodies of degree at most two, told once before the three lemmas.
- **Without a planar-rigid set**: the deficiency of the graph with one more body is told by partitions, with the
  singleton value; the linear relation among three normals by its values at two picture points; and the lifts of a lifted
  picture are the heights in `L(q)`, with the dimensions as one equation.
- **`lem:pencil-d-ear-extend`**: the panels outside `W_0` are chosen at one body `v` at a time, by one dimension count, in
  place of the old cases by the number of neighbours.
- **`lem:pencil-d-ear-free`** with two conditions, that the points span `K^4` and the bound on the dimension, where the Lean has
  a third (a note says so).
- **`lem:pencil-d-nondegenerate-feasible`**: the map `g` for two and for three bodies by one argument, with
  `L_3 = b_v^⊥` for two.
- **The theorem's proof** is a table of the seven cases, each with its smaller graphs and its lemma, and a paragraph on
  why every graph is in some row.
- **"Dimension three"**: one paragraph. The chapter is close to the overview's section 7, as the induction is one for all
  `d`.

## Calls

1. The chapter landed as one commit, and not in several as the work log's *Architectural choices* have it: it was
   whole before the landing, and a part of it could not have replaced a part of the old files.
2. `rem:pencil-lifted-flatness` says "a general picture" where the old remark had every regular picture, and the extension
   to those is not kept: nothing uses it. The example of nine bodies is shorter.
3. The old remark on a route without lifts (pd 115) is the paragraph "Dimension three".
4. `lem:pencil-d-lift-transport` is the last node, under "The lifts of a realization are also compatible with the
   projective transformations of three-space".
5. `lem:pencil-d-embed-realization` stays in use, in the forward direction of `lem:pencil-d-nondegenerate-feasible`.
6. The new graph `G'` in the proof of `lem:pencil-lifted-planes-separate` has no name of its own.
7. The words "nondegeneracy-feasible", "generic", "hub", "conjunct", "target", "configuration", "attains" and
   "conditioned pair" are gone from the chapter, and so are nine rows of the overview's dictionary, whose terms no
   chapter has any more. A graph "has a nondegenerate realization".
8. "Has nondegenerate lifts of full rank in dimension `d`" follows the PI's choice of "lifts to full rank" (2026-12-21).
9. `lem:pencil-flag-genericity` has one pin for two: with the function `δ_z` (`planeDiff`) as a pin, three nodes of this
   chapter, which take the difference of two affine functions, showed an edge to a lemma that they do not use.

## Outside the chapter

- **The overview** (`pencil-theorem.tex`): every citation of the old labels; the paragraph on the parametrization, which
  loses the sentence on a nonzero normal vector; the paragraphs on lifts, which say "`d - 3` lifts that give the
  deficiency rank"; the guide's rows, "Other proofs", "An earlier proof", "How the parts depend" and "The two forms";
  the dictionary; the new last subsection. `intro.tex`: the labels, "six chapters", and a clause on an earlier route
  goes (the rest is item 13's). `pencil-lifting.tex` and `pencil-reduction.tex`: a citation each.
- **Lean**: docstrings of twenty-three files, which name the new labels and parts; no statement and no proof.

## Findings on the Lean (nothing changed; for the PI)

- `exists_rowsMap_two` and `exists_rowsMap_three` could be one lemma, by the chapter's uniform proof of
  `lem:pencil-d-nondegenerate-feasible` (by reading, not compiled). Both are since deleted (Phase 46 item 3).
- The hypothesis `h3` of `earFree_of_finrank_baseLiftSpaceTilde_le`, that the points of each closed neighbourhood span
  three dimensions, is not needed for the triviality of the lifts (by reading, not compiled). Without it the note after
  `lem:pencil-d-ear-free` goes.
- The last part of the proof of `lem:pencil-d-lift-no-rigid` could use `L(p, π) ≅ L(q)` in place of the kernels of the
  extended systems (by reading).
- The field `connected` of `Graph.IsPencilGoodEar` has no user. With it would go `Graph.preconnected_of_deficiency_two_lt`
  and an edge of the graph that the text does not explain (a source comment does).

## The counts

725 nodes for 723 (five new, three gone). 1,132 pins for 1,158, and 19 nodes with four or more pins for 26, none of them in
this chapter. **1 missing edge for 3**: the edge of the lemma on the transfer to the rank bound is there, and so is that of
`lem:pencil-d-good-ear` to `def:open-ear`; the last one is the overview's. 79 `\uses` reached only through another
pinned node for 90. 157 with no Lean basis for 152: eighteen are in this chapter. Twelve of these are at a definition that the
statement names and its Lean has in another form (`def:pencil-nondegenerate`, where the Lean has the form in
dimension `d` at `d = 3`), or at a lemma whose Lean was already cited so in the old chapters; the others are steps that the text takes
by a lemma of this chapter and the Lean by a direct argument. 202 dead pins, as before. The two old files had 2,540
lines, the new one has 1,910.

The first draft had 24 missing edges: it had left out, among others, the lemma on the incidence at adjacent bodies, which
every step uses, and the two on the motions of a rigid framework at a triangle. The report shows them only in
its count per chapter, and no other gate does, so this column is to be read at every landing.

## Checked, and not checked

- Every statement was read against the signatures of its pins: no mismatch. `isNondeg_pencilConfig_of_planeDiff` has
  weaker hypotheses than the text, which a source comment gives.
- Every proof was derived again by hand, and the draft was read whole twice, the second time in print (23 pages, with
  no line more than 5pt too wide).
- The page numbers and results of Whiteley's paper are those of the old remarks, which were checked in 45a
  (`notes/pencil-scenes/refs-liftings.md`); not opened again.
- Not checked: the web page, but for a search for "??".
- Item 11's two reads of the chapter are to come.
