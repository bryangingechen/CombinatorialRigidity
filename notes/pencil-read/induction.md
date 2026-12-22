# The induction chapters: outline, groups and debts (Phase 45d, item 7)

The details of the overview's section 6 (`sec:pencil-theorem-induction`) and of the induction of its
section 8 (`sec:pencil-theorem-every-dimension`), in **two chapters**, for which item 7 allows ("if it
runs long"): `pencil-induction.tex`, the steps, and `pencil-cases.tex`, the case analysis. This is the
plan of eight groups, on the model of `notes/pencil-read/lifting.md`, whose decisions C1 to C25 and whose
notation bind here. The outline is a recon's of 2026-12-21, which the coordinator accepted the same day,
with every recommendation of section 11 (*The coordinator's decisions*, there).

Counts and line numbers are at `8f9b1334`. "mc 12" is row 12 of `main-component.tex` in slice 9's node
table, "pd 36" row 36 of `pencil-d.tex`. **[L]**: checked on the body or the signature of the Lean
declaration. **[T]**: read in the text only. **[N]**: not checked. Unmarked facts about edges, pins
and counts come from a script over the `.tex` files and one run of `scripts/blueprint-deps.py`.

## 1. One chapter or two

| | nodes | old lines | expected new lines |
|---|---|---|---|
| one chapter | 72 | 5,170 | 4,300 to 5,400 |
| the steps | 54 (51 old, 3 new) | 4,120 | 3,300 to 4,100 |
| the case analysis | 18 | 1,050 | 1,050 to 1,300 |

In scope are 88 nodes (55 of mc, 33 of pd) and one remark: 16 merge, 3 are dropped, 69 stay, 3 are
new. For scale: the lifting chapter took 2,477 old lines to 2,833 (a factor 1.14) with 36 nodes, the
overview has 4,137, and the 19 nodes that go here are about 540 old lines. The estimates are that
arithmetic, and no more.

**Recommendation: two.** One chapter would be longer than the overview and twice the lifting chapter.
The cut is clean: with the assignment of section 4, **no `\uses` of a step reaches a node of the case
analysis** (script, over the statements and the proofs). The two parts have different objects, a
lifted picture and its rank in the first, a graph and its deficiencies in the second. And they can be
written at the same time, in two files.

*In reserve.* Subsections 4 to 9 of the first chapter (chains) cite nothing of 2 and 3 (the cut and
the contraction), so a third chapter "Chains" could start at subsection 4 without moving a node. Not
recommended now: both halves need subsection 1. To decide, if at all, when group 4 lands.

## 2. The opening commit

Both files are created with their openings, a paragraph of conventions, and the headings with their
first paragraphs. No environment moves, and the old files are not touched. `chapter/main.tex` gets both
after `pencil-reduction.tex`, before `main-component.tex`. New labels: `sec:pencil-induction`,
`sec:pencil-cases`. The old labels stay in the old files until a group takes them. Every label that the
openings cite existed at the commit. Of the old words, `def:open-ear` still says "open ear" until group 1.

The coordinator changed the recon's draft in its words only: the name of the property, "minimum degree",
and no sentence that restates its subsection's title.

What each claim of the openings rests on: the statements of the cited nodes **[T]**, and for each step
the signature of its every-dimension pin **[L]**: smaller graphs, range of `d`, conditions. Two
wordings to keep. "In dimensions three to six" is `1 ≤ m ≤ 4` with `d = m + 2`. "At a chain with one
or two interior bodies the step has a condition": the ends are not adjacent and
`def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])`, and with one also `def_3(G[V_1]) ≤ def_3(G)`; the table's
row for one has `def_3(G[V_1]; a, b) = def_3(G[V_1])` instead, from which the others follow when there is
no planar-rigid set (`lem:pencil-lifted-chain-reduces`, **[L]**). And one not to use: that at every such
graph "a step applies, or `def_2(G) = def_d(G)`". It is true at `d = 3`; from `d = 4` on the graphs with
`def_3(G) = def_d(G)` are settled by the embedding, and no step is shown to apply at them.

## 3. The pairs: is the `d = 3` node a case? (question 3)

Lean's grade is `m = d − 2`, and `Graph.hasLiftedRankGrade_one_iff` says that the grade-1 statement and
the statement at `d = 3` agree **[L]**. Field: every pair has `[Infinite K]` on both sides, or none on
either. "Separate" means that the `d = 3` declaration has a proof of its own.

| `d = 3` node | every-dimension node | a case? | the `d = 3` Lean |
|---|---|---|---|
| `thm:pencil-lifted-cut` | `thm:pencil-d-cut` | yes; same hypotheses on `G` | separate, 72 lines |
| `thm:pencil-lifted-bridge` | `thm:pencil-d-bridge` | yes | separate, 129 lines; its second pin (the deficiency count) is for every `n` |
| `lem:pencil-contract-magnified-rank` | `lem:pencil-d-contract-magnified-rank` | yes, one vector of unknowns a height | separate, 26 lines |
| `thm:pencil-lifted-contract-additive` | `thm:pencil-d-contract-additive` | yes; both `G` simple, two-edge-connected, `W ⊊ V(G)`, `\|W\| ≥ 2` | separate, 250 lines |
| `cor:pencil-lifted-contract-rigid` | `cor:pencil-d-contract-rigid` | yes | separate, 13 lines, from the theorem above at `d = 3` |
| `lem:pencil-lifting-restrict` | `lem:pencil-d-lifting-restrict` | yes; in Lean the `d`-form is proved **from** the one-height form | the one-height form is the source |
| `thm:pencil-lifted-cycle` | `thm:pencil-d-cycle` | yes | derived (MERGE), `m := 1` |
| `thm:pencil-lifted-open-ear` (`k ≥ 5`) | `thm:pencil-d-open-ear-long` (`k ≥ D − 1`) | yes | derived |
| `thm:pencil-lifted-open-ear-four` (`k = 4`) | `thm:pencil-d-open-ear-four` (`k ≥ 4`) | yes | derived, `n := 0` |
| `thm:pencil-lifted-open-ear-three` | `thm:pencil-d-open-ear-three` (`3 ≤ d ≤ 6`) | yes | derived |
| `def:pencil-ear-data`, `lem:pencil-ear-data`, `lem:pencil-ear-data-picture` | `def:pencil-d-ear-data`, `lem:pencil-d-ear-data` | **yes, against the table**, which keeps them for the two-body step | `earHeightGrade` is `earHeight` at each height, by definition; the lemma in dimension `d` is proved height by height from the one at `d = 3` |

All rows **[L]**. So in the text one proof serves each pair, and one formalization note, in subsection 1
of the steps, says once that the `d = 3` pins of the cut, the bridges and the contraction have proofs of
their own, which run the same argument at one height.

**Not a case** (each a finding):

1. **`lem:pencil-insertion` is not the case `d = 3` of `lem:pencil-d-insertion`** **[L]**. Its pin
   `exists_insertion_gain_grade` is already for every dimension. From one line `y ∨ u ∉ W` it gives a
   `t ≠ 0` at which the span gains a dimension. That is the first half of the proof of the other, whose
   conclusion is `min(dim W + 1, D)` under a hypothesis on two stars. Proposed: **one node with two
   parts**, both pins; the proof of the second then cites the first.
2. **`lem:pencil-chain-span-certificates` is not a case of `lem:pencil-d-polygons`** **[L]**: explicit
   polygons over every field, where the other needs at least four elements (`4 ≤ ENat.card K`). It has
   no user, and stays by §9.1, decision 5, in the last subsection.
3. **`thm:pencil-lifted-theorem-s` is not a case of `thm:pencil-d-chain-or-core`** **[L]**: the first is
   about chains that miss their condition, the second about chains with at most `ℓ` interior bodies.
   Neither implies the other. They share `lem:pencil-d-core-positive-deficiency` and
   `lem:pencil-d-chain-core`.
4. **`thm:pencil-lifted-coverage` and `thm:pencil-d-coverage`** **[L]**: the second claim of the first is
   the case `d = 3` of the second, but the proof of the second *uses* it, at `d = 3` and through the
   embedding. Two nodes, and no merge.
5. **`thm:pencil-lifted-open-ear-one` and `-two-orbit` have no counterpart** in dimension `d` **[L]**.
   `lem:pencil-lifted-sparse-count` and `lem:pencil-d-chain-count` are different counts **[L]**.

## 4. The outline: the steps (`pencil-induction.tex`)

"Pins" are the pins after the group, in order; the group writes their roles in the source comment. Where
unpinning a helper raises a missing edge or an unbacked `\uses`, the pin stays (C8); this was not tried
**[N]**, as it needs an edit.

### 1. The induction (`sec:pencil-d-induction`; group 1)

**The main line.** What is proved, and over which graphs. How a step is proved: (1) the picture, off the
zero sets of the regular-picture polynomial and of those of the smaller graphs; (2) the heights: when
restriction maps `L_G(q)^{d−2}` onto the heights of each smaller graph, the good heights of the smaller
graphs have a common point (`lem:pencil-lifted-fibre-intersection`); (3) the count. The rank of an
induced subgraph at `(q, z)` is its rank at the restricted heights. A step whose smaller graph is not a
subgraph (the contraction, a suppressed body) finds its heights in its own way.

| node | row | fate | pins |
|---|---|---|---|
| `def:pencil-lifted-hypotheses` | mc 45 | restate as "The graphs of the induction": the phrase is written out at every use, and the definition gives a name only to "smaller than `G`" (simple, connected, degrees at least two, fewer bodies) | `Graph.SimpleConnectedTwoLeDegree`, `Graph.FewerBodies`, `….three_le_ncard_closedNbhd` |
| `lem:pencil-d-lifting-restrict` | pd 42 | keep; absorbs `lem:pencil-lifting-restrict` (mc 46). Seven pins meet | `Graph.liftingRestrict_mem_liftingSpaceGrade`, `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_liftingRestrict_grade`, `eval_restrictPoly` |

Dropped: `lem:pencil-rank-congr` (mc 47): one sentence, "the rank of `G'` reads only the lifted points
of its bodies". Its declaration has callers. `Graph.liftingRestrict_preimage_fst_apply` is left with
neither pin nor caller **[L]**: report it.
**Off the line**: the formalization note on the separate proofs at `d = 3` (section 3).
**Moves here** (the coordinator, 2026-12-21; reader B, and `lifting-reads.md`, *Recorded*):
`lem:pencil-lifted-fibre-intersection`, with its closing paragraph, from the end of the second subsection
of `pencil-lifting.tex`, where no proof uses it. All its users come later, and the overview cites it by
label.

### 2. A cut vertex, and a path of bridges (`sec:pencil-d-cut`; group 1)

**The main line.** A height of one side extends by the affine function at `v`; so general heights of `G`
are general on both sides; the ranks add; the deficiencies add. For bridges the same from each end of the
path, and each of the `k + 1` bridges adds `D − 1` to the rank and one to the deficiency. The chain is
taken whole, as a side with a body of degree one has no admissible picture.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-cut-fibre` | mc 48 | keep; one lemma for this row and mc 50 since 2026-12-22 (the last section) | its one |
| `thm:pencil-d-cut` | pd 43 | keep; absorbs `thm:pencil-lifted-cut` (mc 49) | `Graph.HasLiftedRankGrade.of_cutVertex`, `Graph.HasLiftedRank.of_cutVertex` |
| `lem:pencil-bridge-fibre` | mc 50 | dropped 2026-12-22 (the row above) | none |
| `thm:pencil-d-bridge` | pd 44 | keep; absorbs `thm:pencil-lifted-bridge` (mc 52), whose proof its proof cites | `….of_bridgePath` at both, `Graph.deficiency_induce_union_range_of_bridgePath` |

### 3. The contraction of a rigid set (`sec:pencil-d-contract`; group 2)

**The main line.** `G[W]` and `G/W` are graphs of the induction. On a curve `q(t)` the bodies of `W` move
to the point of `r ∈ W`, and `q(1) = q`. The heights of `G` at `q(t)`, `t ≠ 0`, are the solutions of a
linear system `M(t)` whose entries are polynomials in `t`; at `t = 0` its solutions give heights of
`G/W`, and heights of `G[W]`. Additivity bounds the kernel at `t = 0` by that at a general `t`, so
solutions extend from `t = 0` to a polynomial family, and every height of `G[W]` occurs. At all but
finitely many `t` the rank is at least the rank of `G[W]`, magnified, plus that of the rows outside `W`,
which at `t = 0` is the rank of `G/W`. The count.

(Do not write "at small `t`": the field is arbitrary. "At all but finitely many `t`".)

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-contract-standing-rigid`, `lem:pencil-contract-standing` | mc 53, 54 | keep | one each |
| `def:pencil-contract-lifting-system` | mc 55 | keep; absorbs `def:pencil-weighted-lifting-system` (mc 21) | `Graph.contractLiftingMatrix`, `contractPicture`, `contractHeight` |
| `lem:pencil-contract-lifting-kernel`, `lem:pencil-contract-kernel-bound` | mc 56, 57 | keep | two each |
| `lem:pencil-contract-additive-kernel` | pd 45 | keep (the bound at one height; at `d = 3` it was inside the theorem's proof) | its one |
| `lem:pencil-contract-limit` | mc 58 | keep | its one |
| `lem:pencil-contract-degenerate-rank` | mc 59 | restate | its one; for every `k`, any placement constant on `W` with nonzero hinges **[L]** |
| `lem:pencil-d-contract-magnified-rank` | pd 20 | keep; absorbs `lem:pencil-contract-magnified-rank` (mc 60) | both |
| `thm:pencil-d-contract-additive` | pd 46 | restate; absorbs `thm:pencil-lifted-contract-additive` (mc 61). **The proof is written out**: it now says "We follow the proof of" the one that goes | both |
| `cor:pencil-d-contract-rigid` | pd 47 | keep; absorbs `cor:pencil-lifted-contract-rigid` (mc 63) | both |

In the order of the table no proof cites a later node (script).

### 4. Chains (group 1)

**The main line.** A chain `a − x_1 − … − x_k − b` on `V_1`. A body with two neighbours imposes no
condition on the heights, so with `k ≥ 2` a height of `G[V_1]` extends along the chain, with any values at
`x_2, …, x_{k−1}`. With
joins in place of hinges: the motions `S` with `S(u) − S(v) ∈ K (b_u ∨ b_v)`, the relative screws `ρ` of
`a` and `b` in `G[V_1]`, the span `Λ` of the joins of the chain, and
`rank G = rank G[V_1] + (D − 1)(k + 1) + dim(ρ + Λ) − D`. So a step at a chain has to prove the **chain
bound** `(⋆)`, `dim(ρ + Λ) ≥ k + 1 + def_d(G[V_1]) − def_d(G)`. This is told once, here, for every `d`
and `k`. It is in the old text in `sec:main-component-chain` and at the head of both "short" sections.

| node | row | fate | pins |
|---|---|---|---|
| `def:open-ear` | mc 64 | restate as "A chain on `V_1`"; the ends are distinct. The sentence on closed ears goes, as their step is deleted | `Graph.IsOpenEar` |
| `lem:pencil-three-points` | mc 65 | keep (credit: Whiteley 1989, Definition 3.2) | its one |
| `lem:pencil-ear-fibre` | mc 66 | keep | its two |

### 5. A cycle, and long chains (`sec:pencil-d-long`; group 3)

**The main line.** Closed polygons with `m ≤ D` vertices and linearly independent joins: one more vertex
can be inserted while the joins do not span; the start is a triangle. A cycle with
`m ≤ D` bodies goes on such a polygon, a longer one on a polygon with `D` vertices, consecutive bodies at
one vertex. Independence of joins is an open condition. A chain with `k ≥ D − 1` goes round a polygon with
`D` vertices, with all of `V_1` at one vertex, so that every height is zero on `V_1`, `x_1` and `x_k` and
extends; its joins span everything, and `(⋆)` holds whatever `ρ` is.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-d-polygon-normal`, note | pd 68, 69 | keep | its two |
| `lem:pencil-d-polygon-star`, `lem:pencil-d-polygon-insert` | pd 70, 71 | keep | one each |
| `lem:pencil-d-polygons`, note | pd 72, 73 | keep | its one |
| `lem:pencil-d-polygon-collapse` | pd 74 | restate: the map between index sets is the formalization's, and the text says which bodies share a vertex | at most three of six |
| `lem:pencil-d-join-independence-open` | pd 21 | keep | its two |
| `thm:pencil-d-cycle`, note | pd 75, 76 | keep; absorbs `thm:pencil-lifted-cycle` (mc 72) | `….of_cycle` at both; `….of_cycle_of_certificate` is unpinned |
| `thm:pencil-d-open-ear-long` | pd 77 | keep; absorbs `thm:pencil-lifted-open-ear` (mc 73) | `….of_openEar` at both; `….of_openEar_of_cert` is unpinned |

### 6. Chains with four or more interior bodies (`sec:pencil-d-short`; group 4)

**The main line.** The step counts against `G''`, `G` with `x_2` suppressed: there `W = ρ + Λ''` has at
least the dimension that `(⋆)` asks, less one. Put `x_2` back on a line through `y_1` or `y_3`: a dimension
is gained unless `W` contains both stars. The stars of two points span the kernel of `⋀²` of a quotient.
At a general point of the chain a nonzero form that kills `W` would have too large a radical, by moving
the points to first order. The points of the chain over fixed data at `V_1` are polynomials in free
parameters. The shared step, then the theorem.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-d-two-stars`, note | pd 51, 52 | restate, parts (1) and (2). In the note, add the second inclusion (from `ȳ ∧ ū = 0`; item 15) | `starGrade`, `finrank_starGrade_sup_starGrade`, `mem_dualAnnihilator_starGrade_sup_starGrade_iff` |
| **new**: the radical of a form | part (3) of pd 51 | its own lemma (list (c)): a nonzero form on `⋀²V` with `A` in its radical has `dim A + 2 ≤ dim V` | `finrank_add_two_le_of_forall_ιMulti_eq_zero`, for every finite-dimensional `V` **[L]** |
| `lem:pencil-d-insertion` | pd 53 | restate, two parts; absorbs `lem:pencil-insertion` (mc 82) (section 3, finding 1) | `exists_insertion_gain_grade`, `exists_insertion_of_starGrade_sup` |
| `lem:pencil-d-kernel-curve`, `lem:pencil-d-stars-four` | pd 54, 55 | keep | one each |
| `def:pencil-d-ear-data` | pd 57 | restate; absorbs `def:pencil-ear-data` (mc 83; **changed fate**) | `earConfigGrade`, `earConfig` |
| `lem:pencil-d-ear-data`, note | pd 58, 59 | restate; absorbs `lem:pencil-ear-data` (mc 84; **changed**) and `lem:pencil-ear-data-picture` (mc 85). Its proof of (1) now cites both | `Graph.earHeightGrade_mem_liftingSpaceGrade`, `exists_mvPolynomial_earDataGrade_of_smul`, `Graph.earHeight_mem_liftingSpace` |
| **new**: the step from `G''` | §9.1, decision 6; note pd 62 merges into it | "Suppose that at the base data `x_2` can be put back; then the statement at `G[V_1]` and at `G''` gives it at `G`", for a chain with at least three interior bodies | `Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base` |
| `thm:pencil-d-open-ear-four` | pd 61 | restate: the shared step and `lem:pencil-d-stars-four`; absorbs `thm:pencil-lifted-open-ear-four` (mc 87) | `….of_openEar_four` at both |

Dropped: `lem:pencil-ear-data-open` (mc 86) and `lem:pencil-d-ear-data-open` (pd 60): a sentence, "a bound
`dim ≥ n` on a span of vectors that are polynomial in a parameter is an open condition", with
`lem:rank-polynomial-of-le-finrank`. `dualAnnihilator_starGrade_sup_starGrade` is left with neither pin nor
caller **[L]**: report it.
The condition that `y_1`, `y_3` be independent goes from the proof of the theorem (item 15); it stays at
three interior bodies, where the case `r ≤ 2` uses it.

### 7. Chains with three interior bodies (group 4)

**The main line.** `y_1 ∈ Π_a`, `y_3 ∈ Π_b`; with `κ = dim(Π_a ∩ Π_b)` the argument works for every `ρ`
when `d + κ ≤ 6`. The space `E` of differences `h_b − h_a` over the lifting planes of `G[V_1]`, `r = dim E ≤
3`. If `r ≤ 2`, then `dim ρ ≤ 2`, and `W`, of dimension at most five, cannot contain two stars, which span
`2d − 1 ≥ 7` (from `d = 4`). If `r = 3`, general heights give `κ = 3 − min(d − 2, 3)`, and
`d + κ ≤ 6` for `d ≤ 6`. At `d = 3`, `κ ≤ 3` is enough.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-d-stars-three` | pd 56 | keep, with the reason for `d + κ ≤ 6` after it (below) | its one |
| **new**: the differences of the lifting planes at two bodies | §9.1, decision 6 | definition: `E = {h_b − h_a : h ∈ F(q)}`, `r = dim E` | `Graph.liftingPlanesDiff`, from `lem:pencil-d-planes-meet` |
| `lem:pencil-d-glued-ends`, note | pd 63, 64 | keep. Its proof cites the first statement of `lem:pencil-flat-split` in place of its own derivation that `h ∈ F(q)` (`lifting.md`). Lifted points are `b_v`, so "let `b` be the points", beside a body `b`, goes | its one |
| `lem:pencil-d-planes-meet`, note | pd 65, 66 | keep | `Graph.exists_mvPolynomial_planesMeet` |
| `thm:pencil-d-open-ear-three` | pd 67 | restate from the shared step; absorbs `thm:pencil-lifted-open-ear-three` (mc 88) | `….of_openEar_three` at both |

Draft of the three sentences (decision 8, item 7): "Suppose that `W` contains both stars and is not
everything, and let `φ` be a nonzero form that is zero on `W`. Moving `y_1` in `Π_a` and `y_3` in `Π_b`
shows that `Π_a + Π_b`, of dimension `6 − κ`, lies in the radical of `φ`. The radical of a nonzero form on
`⋀²K^{d+1}` has dimension at most `d − 1`, so `6 − κ ≤ d − 1`, that is `d + κ ≥ 7`." Then what is not
known: the bound cannot be dropped from the lemma (the example after it in the old text, `ρ` the span of
the lines that meet `Π_a + Π_b`, read again **[T]**), whether the *step* holds from `d = 7` on is open,
and the case analysis uses the step only at `d = 3` and `d = 4`.

### 8. Chains with one or two interior bodies, in dimension three (`sec:main-component-orbit`; group 5)

**The main line.** At a general height `p_b ∉ Π_a` and `p_a ∉ Π_b`, by the condition on the planar
deficiencies. One interior body: its lifted point has to lie on both planes, a condition on the heights of
`G[V_1]`, so the picture of `x_1` and the height are chosen together, as a point of an incidence; then two
independent joins give `(⋆)`. Two interior bodies: count against `G` with `x_2` suppressed, whose lifted
picture is that of the step at one. The points of `a`, `x_1`, `b` and the direction of `Π_a ∩ Π_b` are
independent, so their six joins span, and one of them is outside `W`.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-join-flat` | mc 67 | keep; the span at `d = 3` that the lifting chapter's last subsection can cite | `pointJoin`, `flatScrewEquiv_pointJoin`, `linearIndependent_pointJoin_of_flat` |
| `def:pencil-line-pairing`, `lem:pencil-line-pairing-join` | mc 76, 77 | out (landed 2026-12-21) | one each |
| `lem:pencil-tetrahedron` | mc 78 | keep (credit: KT Lemma 2.1; that of Crapo and Whiteley was for the pairing, and went with it) | its two |
| `lem:pencil-ear-hinge-span` | mc 71 | keep. Its one user is the step at one interior body, with two joins. The clause "if `m = 6`" is used by no proof | `card_le_finrank_of_linearIndependent_pointJoin`; the other pin has no caller **[L]** |
| `lem:pencil-flag-genericity`, `lem:pencil-one-ear-incidence`, `lem:pencil-one-ear-base` | mc 90 to 92 | keep | as now |
| `thm:pencil-lifted-open-ear-one` | mc 93 | keep | its one |
| `lem:pencil-insertion-two` | mc 94 | keep. "As in the proof of `lem:pencil-insertion`" becomes a citation of part (1) of the merged node, or the argument itself. The Lean has a lemma of its own, `exists_insertion_two_aux` **[L]** | its one |
| `thm:pencil-lifted-open-ear-two-orbit` | mc 95 | keep | its one |

### 9. Dimension three (group 8)

A list in the order of the chapter, one item a step: the overview's restated statement, the node, and
what is simpler at `d = 3` (one height; `D = 6`; `κ ≤ 3`; the stars span a hyperplane). It takes what is
worth keeping of the closing paragraphs "At `d = 3` …" of the old proofs. Then
`lem:pencil-chain-span-certificates` (mc 69), whose four pins stay, one a size, as one statement in four
sizes; the note on their order goes.

## 5. The outline: the case analysis (`pencil-cases.tex`)

### 1. The first cases (group 6)

**The main line.** Not two-edge-connected: a chain of bridges between two smaller graphs. `G − v`
disconnected: two sides that are smaller graphs. All degrees two: a cycle. A planar-rigid set, with
`def_2(G) > 0`: a maximal one is proper, and no outside body is adjacent to two of its bodies. What is left:
`G − v` connected for every `v`, a body of degree at least three, no planar-rigid set.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-lifted-cut-reduces` | mc 111 | restate as two statements on graphs | `….exists_bridgePath_of_not_twoEdgeConnected`, `….exists_cutVertex_of_not_connected` |
| `lem:pencil-lifted-cycle-reduces` | mc 110 | restate | `….exists_cycle_of_forall_degree_eq_two` |
| `lem:pencil-lifted-planar-rigid-reduces` | mc 114 | restate; no hypothesis on connectivity or degrees is needed **[L]** | `Graph.exists_rigidCore_of_deficiency_two_pos` |

These graph lemmas exist, and both `stepApplies_of_…` and the coverage for `d ≥ 4` call them **[L]**. With
these pins: "reduces" goes; the proof of `thm:pencil-d-coverage` cites statements, where it cites "the
proof of part (1)" today; three of its `\uses` get a Lean basis; and the three forward edges to
`def:pencil-step-applies`, the only ones from subsection 1 to 4, go. The `stepApplies_of_…` declarations
keep their callers.

### 2. Chains whose ends have degree at least three (group 6)

| node | row | fate | pins |
|---|---|---|---|
| `def:pencil-lifted-chain` | mc 107 | keep, retitled: "a chain whose ends have degree at least three" (the overview's words) | `Graph.IsChain` |
| `lem:pencil-lifted-chain-exists`, `lem:pencil-lifted-chain-standing` | mc 108, 109 | keep | one, two |

### 3. Additive sets (`sec:pencil-d-deficiency`; group 6)

**The main line.** The definition in prose: rigid in dimension `d`, at least two bodies, not all of `V(G)`,
no outside body adjacent to two of its bodies, additive in the plane. No Lean definition has these
together, so no definition node; the three statements write the conditions out, or cite the paragraph.
Then: a maximal set rigid in dimension `d`, among those that avoid a suitable body (or among all, when
`def_d(G) > 0`), is additive; the count of bodies of degree
two; the two ways to find a rigid set.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-lifted-sparse-count` | mc 115 | keep, plus one clause in (2): with `m` bodies of degree two, no two adjacent, `2m ≤ \|E(G)\|` | the two, and `….two_mul_ncard_le_ncard_edgeSet`. The Lean of `lem:pencil-d-core-positive-deficiency` calls it **[L]**, so its `\uses` of this node gets a basis, and its proof cites a statement and not "the count in the proof of" |
| `lem:pencil-d-maximal-rigid-core` | pd 33 | restate ("core"); `d ≥ 2` stays | its one |
| `lem:pencil-d-chain-core` | pd 35 | restate; `d ≥ 2` stays | its two |
| `lem:pencil-d-core-positive-deficiency` | pd 34 | restate | its one, `3 ≤ n` |

### 4. Some step always applies in dimension three (`sec:main-component-coverage`; group 7)

**The main line.** The table of the steps at `d = 3` with their smaller graphs; induction; a chain that
meets the condition of its row gives a step; when none does, an additive set; so some step always applies.

| node | row | fate | pins |
|---|---|---|---|
| `def:pencil-step-applies` | mc 105 | restate as the table of the cases, **in the row order of the overview's table**; absorbs `def:pencil-lifted-usable-chain` (mc 112) as "meets the condition of its row" | `Graph.StepApplies`, `Graph.ChainUsable` |
| `thm:pencil-step-induction` | mc 106 | restate | its two |
| `lem:pencil-lifted-chain-reduces` | mc 113 | restate: "some step of the table applies" | its one |
| `thm:pencil-lifted-theorem-s` | mc 116 | restate | its one |
| `thm:pencil-lifted-coverage` | mc 117 | restate | its two |

### 5. Dimension four and higher, and the theorem (`sec:pencil-d-coverage`; group 7)

**The main line.** The first cases again, with `def_d`. Then the embedding, when
`def_3(G) = def_d(G)`. Then the count: `ℓ = 2` at `d = 4`, `ℓ = 3` from `d = 5`. A chain with more than
`ℓ` interior bodies has a step in dimension `d`; otherwise there is an additive set.

| node | row | fate | pins |
|---|---|---|---|
| `lem:pencil-d-chain-count`, note | pd 48, 49 | keep | its one |
| `thm:pencil-d-chain-or-core` | pd 50 | restate | its one |
| `thm:pencil-d-coverage` | pd 78 | keep, `d ≥ 2` | its two |

### 6. Examples (group 8)

`rem:pencil-lifted-theta` (mc 89): keep. It names steps and cases, so it comes after both.

`rem:pencil-maxwell-cremona` (mc 28) and `rem:pencil-jj-count` (mc 43) stay in `main-component.tex` for
item 10. Rows mc 118 to 126 and pd 79 on are item 9's.

### Order

In sections 4 and 5, read in order, no `\uses` of a statement or a proof points to a later node, but for
five edges, each cured by its group: `lem:pencil-d-insertion` to `lem:pencil-join-flat` (it came with the
absorbed node, and has no Lean basis: drop it), `lem:pencil-d-glued-ends` to `lem:pencil-d-planes-meet`
(re-aim at the new definition), and the three of the case analysis to `def:pencil-step-applies`.

## 6. The groups

| group | subsections | old lines | rows | after |
|---|---|---|---|---|
| 0 | the opening of both chapters | — | — | — |
| 1 | steps 1, 2, 4 | 770 (mc 287–560, 1066–1178; pd 264–598, and 50 of 1131–1235) | mc 45 to 52, 64 to 66; pd 42 to 44 | 0 |
| 2 | steps 3 | 870 (mc 188–203, 561–1065; pd 87–110, 599–921) | mc 21, 53 to 63; pd 20, 45 to 47 | 1 |
| 3 | steps 5 | 570 (mc 1261–1295; pd 112–134, 2306–2812) | mc 72, 73; pd 21, 68 to 77 | 1 |
| 4 | steps 6, 7; two commits | 1,290 (mc 1391–1551; pd 1181–2305) | mc 82 to 88; pd 51 to 67 | 1 |
| 5 | steps 8 | 570 (mc 1179–1207, 1235–1260, 1296–1390, 1586–2003) | mc 67, 71, 76 to 78, 90 to 95 | 4's first commit |
| 6 | cases 1, 2, 3 | 350 (mc 2193–2313, 2356–2407; pd 136–263) | mc 107 to 111, 114, 115; pd 33 to 35 | 1 |
| 7 | cases 4, 5 | 700 (mc 2004–2192, 2314–2355, 2408–2529; pd 922–1130, 2813–2996) | mc 105, 106, 112, 113, 116, 117; pd 48 to 50, 78 | 2 to 6 |
| 8 | steps 9, cases 6, what is left of the old openings | 60, and the glossaries (mc 1–156, pd 1–71) that item 9 does not need | mc 69, 89 | 7 |

- **Group 1 is first and alone.** It fixes the scheme, the word "chain" and the chain bound, which every
  later step cites. It may land in two commits (C9): 1 and 2, then 4.
- **Parallel: groups 2, 3, 4 and 6**, in worktrees that start at group 1's last commit. No `\uses` joins
  two of them, except from group 6 to `lem:pencil-contract-standing` (group 2), whose label exists
  throughout, and from a node that group 4 drops (`lem:pencil-d-ear-data-open`) to one of group 3. **Group 5** can be written beside them: it cites the ear data of group 4, and re-aims two
  labels if group 4's first commit has landed. **Group 7** can be drafted once group 6 stands, and lands
  last.
- **Only the writing is parallel.** The machine runs one `lake build` at a time, and every group changes
  docstrings. So the gates run one group after another, on the group rebased on those before it.
- **What the parallel groups conflict on**: the chapter file (disjoint subsections, a clean merge; group 6
  is in the other file); the `\uses` lists of `thm:pencil-step-induction` and of `thm:pencil-d-coverage`,
  where each group re-aims the labels it absorbs, one word each; the overview's table of "Where the details
  are", its dictionary and the paragraphs "Other proofs" and "The two forms"; the account note and the work
  log (each group writes its section in its return, and the coordinator adds them in landing order); the
  counts of `blueprint-deps.py`, taken after the rebase. `RecordsLinks.lean` names a label of groups 1, 2
  and 3 each: **group 1 rewords that docstring without labels**, and the conflict is gone.
- **Every group** does what `lifting.md`, *The groups*, "Every group" asks. About 620 docstring mentions
  name a label in scope; those of absorbed or dropped labels, to change with the group:

| group | label | `\cref` | docstrings |
|---|---|---|---|
| 1 | `lem:pencil-lifting-restrict` | 10 | 9 |
| 1 | `lem:pencil-rank-congr` | 8 | 6 |
| 1 | `thm:pencil-lifted-cut`, `thm:pencil-lifted-bridge` | 7, 6 | 5, 18 |
| 2 | `def:pencil-weighted-lifting-system`, `lem:pencil-contract-magnified-rank` | 1, 3 | 3, 5 |
| 2 | `thm:pencil-lifted-contract-additive`, `cor:pencil-lifted-contract-rigid` | 8, 6 | 11, 8 |
| 3 | `thm:pencil-lifted-cycle`, `thm:pencil-lifted-open-ear` | 7, 8 | 3, 4 |
| 4 | `thm:pencil-lifted-open-ear-four`, `-three` | 7, 8 | 2, 2 |
| 4 | `lem:pencil-insertion`, `def:pencil-ear-data`, `lem:pencil-ear-data` | 5, 6, 2 | 3, 9, 5 |
| 4 | `lem:pencil-ear-data-picture`, `lem:pencil-ear-data-open`, `lem:pencil-d-ear-data-open` | 2, 2, 2 | 3, 5, 5 |
| 7 | `def:pencil-lifted-usable-chain` | 5 | 3 |

  Most of the absorbed steps are named in the title of a restated theorem of the overview
  (`rthm:pencil-theorem-cut-vertex` and others) and in its table: re-aim both. One citation of
  `lem:pencil-lifting-restrict` is in item 9's text.
- **The `sec:` labels.** Kept, with the subsection that takes them: `sec:pencil-d-induction`, `-cut`,
  `-contract`, `-long`, `-short`, `sec:main-component-orbit`, `sec:pencil-d-deficiency`,
  `sec:main-component-coverage`, `sec:pencil-d-coverage`. Absorbed, to re-aim: `sec:main-component-cut`
  (overview), `-contract` (`deficiency.tex`, `molecular-induction.tex`, overview), `-chain`
  (`deficiency.tex`, overview), `-short` (`molecular-induction.tex`, overview), `sec:pencil-d-chains`
  (overview). `sec:main-component` (`intro.tex`, `deficiency.tex`, `rigidity-matrix.tex`, eight places of
  the overview) and `sec:pencil-d` (`intro.tex`, overview) stay on the two old files until item 9; group 8
  re-aims the citations that mean the induction. `sec:main-component-sparse` is in `deficiency.tex` and
  does not move.

### What has to be proved in the text, and not only moved

| group | |
|---|---|
| 1 | the bridges in full in dimension `d` (the proof now cites the one at `d = 3`); the chain bound once, for every `d` |
| 2 | the contraction theorem in full in dimension `d` (now "We follow the proof of …"), with the bound on the rank outside `W` at all but finitely many `t` |
| 3 | nothing new; the collapse without its index maps |
| 4 | the shared step, statement and proof, cut out of the proof at four or more interior bodies; the ear data without the citations of the `d = 3` lemmas; the gain (part (1) of the insertion); the radical bound; the step at three from the shared step, in place of "We follow the proof of" the step at four |
| 5 | the insertion at two interior bodies without "as in the proof of" |
| 6 | the three graph lemmas as statements; the clause `2m ≤ \|E(G)\|` |
| 7 | the first cases by citation of these statements |

The Lean proof of each, with its size, is known (section 3); **the proofs themselves were not re-derived
here [N]**. Each group reads both proofs before it merges.

## 7. Fates changed from the table

1. `def:pencil-ear-data`, `lem:pencil-ear-data` (mc 83, 84): restate and keep, to **merge** into the
   every-dimension nodes. The table keeps them for the two-body step; that step is the case `d = 3`
   (section 3).
2. `lem:pencil-insertion` (mc 82): merge, as the table has it, but as **part (1)** of the node and not as
   its case.
3. `lem:pencil-lifted-cut-reduces`, `-cycle-reduces`, `-planar-rigid-reduces` (mc 110, 111, 114): restate,
   and **repin** on the graph lemmas.
4. `def:pencil-lifted-hypotheses` (mc 45): restate, and it takes "smaller than `G`" with its pin.
5. `lem:pencil-lifted-sparse-count` (mc 115): keep, with one clause and one pin more.
6. `def:pencil-line-pairing`, `lem:pencil-line-pairing-join` (mc 76, 77): keep, to drop (the PI,
   2026-12-21; landed).

## 8. The words and the letters

The table of `lifting.md`, *The notation*, holds. The overview's section 6 has the words of the induction.

| old | new |
|---|---|
| attains, has its target, `tgt_d(G)`, attaining heights | "`G` lifts to full rank in dimension `d`"; "`G[V_1]` has its deficiency rank at `(q, z)`" |
| configuration, flat configuration, main component | lifted picture, flat lifted picture, nothing |
| the standing hypotheses | "a simple connected graph of minimum degree at least two" |
| open ear on `V_1`; chain | chain on `V_1`; chain whose ends have degree at least three |
| core, additive core | rigid set `W`; additive set `W` |
| reduces to the graphs smaller than it | some step applies |
| usable chain | a chain that meets the condition of its row |
| structural coverage | the case analysis; "some step always applies" |
| sparse, as a hypothesis | "no planar-rigid set" (equivalent by `lem:deficiency-sparse`); "sparse" stays in `deficiency.tex` |
| singleton value `s_D(X)` | the value of the partition of `X` into single bodies, `s_D(X)` after one definition |
| the splitting-off whose new edge carries the label … | `G` with `x_2` suppressed; the label in a note |
| segment | piece (the overview) |

| letter | clash | ruling |
|---|---|---|
| `W` | the contracted set; the span `ρ + Λ''` | `W` is the set; the span is `Λ''` with `ρ` written, or `U` in a proof |
| `ρ` | the relative screws; the restriction of solutions to `G[W]` in the contraction | relative screws; the other is in words |
| `r` | the body of `W`; the polynomial in the heights; `dim E` | the body in the contraction; the polynomial as in `lifting.md`; `dim E` is written `dim E` in the statements of subsection 7 |
| `H`, `G/H` | with `G/W` in the overview | `G[W]`, `G/W` |
| `D`, `P`, `A`, `B` as polynomials | `D` the dimension, `P` a partition | lower case |
| `π_a`, `π_b` (planes at `d = 3`), `π` (a map) | `Π_v` | `Π_a`, `Π_b`; the map is `φ` where it is the projection to the picture |
| `ℓ` | `λ` in the overview's count | `ℓ`; item 10 changes the overview, or `λ` here (the coordinator's) |
| `b` for the points | the body `b` | `b_v` always with its index |

## 9. The debts, by group

| group | debt |
|---|---|
| 1 | `def:open-ear`: the closed ear (mc 1083–1087). The glossary of pd 283–352 goes: each word at its first use. pd 501, 587: closing paragraphs "At `d = 3` …" |
| 1 | "chain" for "open ear" elsewhere: a gloss at `rigidity-matrix.tex` 821 and the title of `lem:block-rank-ear`, `deficiency.tex` 1570 and at `lem:deficiency-ear`, `molecular-induction.tex` 1305 and 1344 (words only; no restatement) |
| 2 | the missing Lean basis of the `\uses` of `lem:pencil-contract-standing` at both additive theorems, and of `lem:block-rank-contract` at `lem:pencil-contract-degenerate-rank`; pd 692, 855, 912 |
| 3 | pd 2326–2329, 2521–2525, 2560–2564, 2704, 2810: the explicit polygons at `d = 3`, now nobody's proof; what is true goes to "Dimension three" |
| 4 | **list (d)**: pd 1196–1199, "one linear form decides"; the lead-in of `lem:pencil-insertion` (mc 1385–1389, and 1426–1431); why `d + κ ≤ 6`, with what is not known. Also pd 1293, 1501–1507, 1646, 1931, 2063–2065, 2172, 2303; `lifting.md`'s two points on `lem:pencil-flat-split`; item 15's two |
| 5 | the missing edges in scope (four, since the pairing went), all to `def:screw-space`: `lem:pencil-join-flat`, `lem:pencil-tetrahedron`, `lem:pencil-insertion-two` (add the `\uses`); mc 1176, "The next three lemmas" |
| 6 | "the count in the proof of", twice; the credit for the count at degree two (KT Lemmas 4.5, 4.6) |
| 7 | **list (d)**: "proved for `4 ≤ d ≤ 6`" in the proof of `thm:pencil-d-coverage` (pd 2990–2994). pd 925, 1034, 1113, 1125, 2974; the order of the rows |
| 8 | `lem:pencil-chain-span-certificates`: the sixth missing edge. The glossaries; `intro.tex`; the module docstrings that name the old files; the sentence of `lifting.md`'s "Dimension three" that can cite `lem:pencil-join-flat` |
| item 10 | the overview's paragraph on three and four interior bodies (list (d)), the sentence on `4 ≤ d ≤ 6` and "whose argument on `ρ` is different" (3507–3511, 3533–3537): the Lean now runs one argument |

Credits that move with their nodes (C10): Whiteley 1989 at `lem:pencil-three-points`; KT Lemma 2.1 and
Crapo and Whiteley 1982 at the tetrahedron; KT Lemma 6.3 and eq. (6.3) at the contraction; KT Lemmas 4.5
and 4.6 at the two counts.

## 10. Dimension two (question 7)

`thm:pencil-d-coverage` is stated for `d ≥ 2` since `8f9b1334`, and the Lean has no hypothesis on `m`
**[L]**. At `m = 0` its proof is one line, `cor:pencil-d-jj-flat` with `rfl`: no step is used.

- **The steps keep "Let `d ≥ 3`".** The Lean of the cut, the bridges, the contraction, the cycle, the long
  chain and the step at four holds at `m = 0` too **[L]**. Nothing uses it, and stating it would ask each
  proof to be read at no height. One sentence in the note of subsection 1, or none.
- **The case analysis says it twice**: in its opening and as the first sentence of the proof of
  `thm:pencil-d-coverage`. Neither tells what a lifted picture is at `d = 2`; that is told at
  `lem:pencil-d-embed-realization` (C11), and a `\cref` is enough.
- `lem:pencil-d-maximal-rigid-core` and `lem:pencil-d-chain-core` are for `d ≥ 2`, and stay so.
- Ranges, all **[L]**: the step at three, `1 ≤ m ≤ 4`; `thm:pencil-d-chain-or-core` and
  `lem:pencil-d-core-positive-deficiency`, `n ≥ 3`; `lem:pencil-contract-standing-rigid`, `d ≥ 1`.

## 11. The calls

### The PI's

1. **Two chapters, so six in place of five.** The work log allows it, so this is a report.
2. **The pairing of lines goes, from the text and the Lean**: "1. Yes" (the PI, 2026-12-21; the question
   and the PI's words are in `lifting-reads.md`, *The PI's two answers*). Landed 2026-12-21.
3. **A short name for the property that the induction proves**: yes, by the PI's second answer there. It
   is "`G` lifts to full rank in dimension `d`", the coordinator's proposal, which `def:pencil-d-lifted-rank`
   defines: "I think that's acceptable." (the PI, 2026-12-21).
4. **For the PI to know**: the two chapters say "of minimum degree at least two" for "whose bodies all
   have degree at least two". It is the usual term of graph theory, and earlier chapters use it.

### The coordinator's decisions

All as recommended (2026-12-21); in item 4, a gloss and the titles, in group 1; in item 5, `ℓ`, and the
overview changes at item 10.

1. The changed fates of section 7, items 1 to 5.
2. "Additive set" is defined in prose, as no Lean definition has its conditions together. The alternative is
   a definition in the Lean, with three statements changed. Recommended: prose.
3. File names, titles and the two new labels; subsections 6 and 7 of the steps as two.
4. "Chain" in place of "open ear" in three earlier chapters: a gloss and the titles, or nothing.
5. `ℓ` or `λ` for the bound in the count.
6. Declarations left with neither pin nor caller, to report and not delete (C8):
   `Graph.liftingRestrict_preimage_fst_apply`, `dualAnnihilator_starGrade_sup_starGrade`,
   `span_supportExtensor_eq_top_of_linearIndependent`. Each is a clause of its node's statement: the clause
   stays with its pin, or both go.
7. A formalization note at the shared step: its Lean takes the hypothesis "`x_2` can be put back" for one
   base datum and one `ρ`, in 49 lines of signature. The text's version should be the readable one, with the
   difference in the note (C18).

## 12. What was checked, and what was not

- **Against the Lean**: every pair of section 3 (signatures of both pins; for the ear data and the
  restriction also the bodies); the ranges of section 10; the graph lemmas of the first cases;
  `Graph.StepApplies`, `Graph.ChainUsable`, `Graph.FewerBodies`; the order of the cases in both coverage
  proofs; the signatures of the pins of the new nodes; the callers named above (a search of the sources).
- **In the text only**: the main lines; the sharpness of `d + κ ≤ 6` for the lemma; the credits, whose
  sources were not opened.
- **By script**: 88 nodes placed, none left over; the five forward edges; no edge from the steps to the case
  analysis; pins, citations and docstring mentions. `blueprint-deps.py` at `8f9b1334`: 742 nodes, 1,195 pins,
  31 nodes with four or more pins, 9 missing edges (6 in scope), 98 `\uses` reached only through another
  pinned node, 155 with no Lean basis, 206 unreached pins.
- **Not checked**: that a helper can be unpinned without a new missing edge; any
  proof re-derived; the sizes, which are estimates.

## Group 1, first commit: "The induction", and "A cut vertex, and a path of bridges" (2026-12-21)

The first two subsections of `pencil-induction.tex`, 182 and 202 lines. `main-component.tex` goes from
3,016 lines to 2,742, `pencil-d.tex` from 4,846 to 4,563, `pencil-lifting.tex` from 2,583 to 2,549.

**Where the rows went.**

| row | now | pins |
|---|---|---|
| mc 45, `def:pencil-lifted-hypotheses` | "The graphs of the induction", with "smaller than `G`" | three: `Graph.FewerBodies` in, `Graph.three_le_ncard_closedNbhd` out |
| pd 42, `lem:pencil-d-lifting-restrict` | kept; absorbs mc 46, `lem:pencil-lifting-restrict`, and mc 47, `lem:pencil-rank-congr` | three for eight |
| `lem:pencil-lifted-fibre-intersection` | moved here with its closing paragraph, word for word but for one sentence | its one |
| mc 48, `lem:pencil-cut-fibre` | kept | its one |
| pd 43, `thm:pencil-d-cut` | absorbs mc 49, `thm:pencil-lifted-cut` | two |
| mc 50, `lem:pencil-bridge-fibre` | kept, with the data of the theorem in its statement | its one |
| pd 44, `thm:pencil-d-bridge` | "A path of bridges"; absorbs mc 52, `thm:pencil-lifted-bridge` | three |

**Both pairs are cases.** The Lean proofs of each pair were read line by line: they are the same argument,
at one height and at `m` heights. The roles of the pins are in source comments.

**Pins that go**, all from `lem:pencil-d-lifting-restrict` and what it absorbs, but the last:
`Graph.liftingRestrict_mem_liftingSpace`, `pencilConfigPoint_liftingRestrict`,
`pencilConfigPointGrade_liftingRestrict`,
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_congr`,
`Graph.liftingRestrict_preimage_fst_apply`, `Graph.three_le_ncard_closedNbhd`; and the second copy of
`eval_restrictPoly`. All but the fifth have callers.

**The counts**: 736 nodes for 740 (four absorbed), 1,187 pins for 1,193, 30 nodes with four or more pins
for 31 (the restriction lemma), 5 missing edges as before, 98 `\uses` reached only through another pinned
node for 97 (`thm:pencil-lifted-open-ear-two-orbit` cites the restriction lemma where it cited
`lem:pencil-rank-congr`), 152 with no Lean basis for 154 (the two lemmas on the heights at a cut vertex and
at bridges now use `def:pencil-lifting-space`), 204 unreached pins for 205.

**Written anew.** The scheme as three parts, with "The case of two subgraphs": the proof that a picture as
in part (1) has heights at which both subgraphs have their deficiency ranks, when restriction is onto for
both. It was in the proof of `thm:pencil-d-cut`; the two theorems now cite it, and Chains can cite it for
one subgraph and a second condition. The proof of `lem:pencil-d-lifting-restrict`(2) has the argument of
the dropped lemma in three sentences, with its three `\uses`. The proof of the lemma on bridges names the
one edge that leaves `V_1`. In the proof for the bridges: the only edge with one end in `S_j`, in one
sentence for each kind of edge. After it, why the step is not its case `k = 0` repeated.
Re-derived by hand: every proof of the two subsections.

**Departures from the plan.**

1. The restriction lemma has three pins and its statement has no clause "the lifted points agree": that is
   the first sentence of the proof of (2). In the text a height is a map on `V(G)`, so `z'` is a
   restriction, with no "vanishes elsewhere".
2. The note after `lem:pencil-bridge-fibre`, on the sequence of the bodies of a path, is dropped: it
   described the formal statement, with Lean names, and gave no reason.
3. `thm:pencil-d-cycle` loses its `\uses` of `lem:pencil-d-lifting-restrict`, in group 3's text: the proof
   does not cite it, and the Lean uses only that the lifted points agree on `V(G)`.
4. The glossary of `pencil-d.tex` stays as "Terms of the steps in every dimension", without a label and
   with the old words that the later old text uses, for the later groups to remove. Its items on the pencil configuration space and on "general" go, as nothing later uses them, and
   so does the lead-in, whose facts and credits are in the lifting chapter.

**The builder's calls.**

1. The definition says "The graphs of the induction are …" and that `|N[v]| ≥ 3`, as its third pin does.
2. "Part (1)" and "the case of two subgraphs" are cited by `sec:pencil-d-induction`, with no node: no
   declaration states them.
3. The reason in the note on `d = 3` (`fmlnote:pencil-steps-dimension-three`): the induction in dimension
   three uses the statement with one height, and the lemmas on the restriction are for one height, so its
   proof uses them as they stand.
4. The overview says "a chain of bridges" and the chapter "a path of bridges". Only labels were changed
   there, with two cells of its table and the sentence on where the steps are proved.
5. In what is left of `main-component.tex` a "chain of bridges" is now a "path of bridges" (six places), and
   in the docstrings of the two files `Cut.lean`.

**Findings, for the PI or the coordinator.** The first two are landed (2026-12-22; *One lemma for two steps*, at
the end).

- *The simpler argument wins*: one lemma would serve the cut vertex and the bridges. If only one body of
  `V_1` has a neighbour outside `V_1`, then restriction maps `L_G(q)` onto `L_{G[V_1]}(q)`. After its first
  step (`hgate`) the Lean proof of the lemma on bridges is the proof of this. The text keeps two lemmas, as
  its pins do, and a merge would restate them in Lean.
- `Graph.HasLiftedRank.of_cutVertex` and `.of_bridgePath` could be derived from the forms with `m` heights
  by `Graph.hasLiftedRankGrade_one_iff`, as the other steps are; about 200 lines of Lean would go.
  `MainComponent/Coverage.lean` imports three files of `Grade/` already. The note on `d = 3` would then
  speak of the contraction only.
- `Graph.liftingRestrict_preimage_fst_apply` has neither pin nor caller.

**For the later groups.**

- *Chains* (group 1, second commit): `lem:pencil-ear-fibre` has a `\uses` of the restriction lemma with no
  Lean basis, as it had; `def:pencil-lifting-space` is what it uses. The gloss and the titles for "open ear"
  in the three earlier chapters are that commit's.
- All groups: "the rank of `G'` at `(q, z)`" and "`G'` has its deficiency rank at `(q, z)`" are defined in
  subsection 1. Heights with a prime are heights of a smaller graph, `r'` is a polynomial in them, and `y_i`,
  `ŷ_i` are used in the case of two subgraphs only. `L_G(q)` has its index when a second graph is about.
- Group 2: the note on `d = 3` already names the contraction, and its last two sentences do not speak of it.
- `RecordsLinks.lean` names no label of a step now.
- Item 10: "chain of bridges" in the overview (nine places, with a figure's caption and two table cells),
  and "The chain is taken whole".

**Not checked.** The web pages were built and not looked at; of the printed pages four were. The claims
of the note on `d = 3` about the contraction, the cycle and the chains are section 3's **[L]**, not read again.
The other statements that cite the re-aimed labels were read at the citation only.

## Group 1, second commit: "Chains" (2026-12-21)

The fourth subsection of `pencil-induction.tex`, 180 lines. `main-component.tex` goes from 2,742 lines to
2,624, `pencil-d.tex` from 4,563 to 4,539.

**Where the rows went.**

| row | now | pins |
|---|---|---|
| mc 64, `def:open-ear` | "A chain on `V_1`": distinct ends, `k ≥ 0` | its one |
| mc 65, `lem:pencil-three-points` | "The heights at a body with two neighbours", with Whiteley's credit | its one |
| mc 66, `lem:pencil-ear-fibre` | "The heights along a chain"; part (1) for every `k`, as its pin, and no longer for `k ≥ 2` | its two |

**The rank and the bound are text**, with two numbered equations, the first of the blueprint:
`eq:pencil-chain-rank`, the rank that a chain adds, and `eq:pencil-chain-bound`, the chain bound, both at the lifted
points of `(q, z)`, for every `d` and every `k ≥ 0`. Hypotheses: of the first, that the `k + 1` joins of the
chain are nonzero; of the second also that `G[V_1]` has its deficiency rank at `(q, z)`. Neither needs `G[V_1]`
connected or `q` admissible, and over an admissible picture the joins are nonzero. The bound is told as an
**equivalence**: `rank(q, z)` is at least the deficiency rank of `G` if and only if
`dim(ρ + Λ) ≥ k + 1 + def_d(G[V_1]) − def_d(G)`.

**No declaration states either.** `lem:block-rank-ear` is the first for a body-hinge framework; the count that
follows is inside four proofs (`Graph.HasLiftedRankGrade.of_openEar_of_cert`, `….of_openEar_splitOff_of_base`,
and the two steps of `Orbit.lean`). The nearest is `….of_openEar_of_cert`, unpinned, which has `n` independent
joins of the chain in place of `dim(ρ + Λ)`. A Lean lemma "`G[V_1]` has its deficiency rank and the bound holds;
then `rank(q, z)` is at least the deficiency rank", with `joinRelScrews` as `ρ`, would serve the four, and could be
a node. Not proposed for this phase.

**Written anew.** The rank formula with joins, from the isomorphism `*`; the bound, derived from it; that the bound
holds whenever `ρ + Λ` is everything (`k ≥ 1`, by `lem:deficiency-ear`); and, after `lem:pencil-ear-fibre`, that for
`k ≥ 2` a polynomial in the heights of `G`, nonzero somewhere on `L_G(q)^{d−2}`, gives `G[V_1]` its
deficiency rank. The last is the argument of "the case of two subgraphs" for one of them, cited and not repeated.

**The counts**: 736 nodes, 1,187 pins, 30 nodes with four or more pins, 5 missing edges, 98 and 204 as before;
151 `\uses` with no Lean basis for 152 (`lem:pencil-ear-fibre` no longer uses the restriction lemma). The pinned
names of every node are the same.

**What is left of the old text.** `sec:main-component-chain` has a new opening of six lines and then
`lem:pencil-join-flat` to `thm:pencil-lifted-open-ear`. The heads of `sec:main-component-short`,
`sec:main-component-orbit`, `sec:pencil-d-short` and `sec:pencil-d-long`, two proofs of group 3's rows and an entry of the
glossary of `main-component.tex` cite the two equations where they told or cited the formula and the bound. In
the old text `(⋆)` is the chain bound and "the ear rank formula" the first equation, each glossed where it is
first used.

**The builder's calls.**

1. The subsection has no label, as the plan says (item 12). Its equations are cited, also for `ρ`, `Λ` and the
   motions. They print as "Eq. (33.1)" and, on the web, "eq. 33.1", with links.
2. The gloss for "open ear" is the sentence after the definition: "A chain is also called an open ear, an ear with
   distinct ends".
3. `lem:deficiency-ear` has the title "The deficiency along a chain or a closed ear", as its two ends may be
   equal, and the chapter on the deficiency defines a closed ear. `deficiency.tex` near 1570 had the word "chain"
   and the citation already.
4. Two docstrings, in `Ear.lean` (that `def:open-ear` has closed ears) and `Orbit.lean` (where `(⋆)` is told).
5. In the overview, two places: a citation in section 8 and the row of the dictionary on the chain bound.

**For the later groups.**

- *All*: cite the equations with `\cref`, which `lint.sh` checks, and not with `\eqref`, which it does not. An
  equation is not a node: a proof that uses the bound has `lem:block-rank-ear` and `lem:pencil-d-lifted-one-witness`
  in its `\uses`, and `lem:deficiency-ear` if it uses that the bound holds when `ρ + Λ` is everything.
  `check-docstring-labels.py` does not know the prefix `eq`, so a docstring names the file and the subsection.
- *Group 3*: the count at a cycle on `m` bodies is the chain bound at `V_1 = {a, b}`. There `G[V_1]` is the edge
  `ab`, of deficiency one and rank `D − 1` at `(q, z)`, so it has its deficiency rank, and the right side is
  `m − def_d(G) ≤ min(m, D)`. (Derived here, not in the text. `G[V_1]` does not lift to full rank, and the bound
  does not ask for it.) The count at a long chain is one sentence, and its paragraph on the heights has its
  polynomial `R_1'` after `lem:pencil-ear-fibre`.
- *Group 4*: where `G''` and `G[V_1]` have their deficiency ranks, the equivalence at `G''` gives
  `dim(ρ + Λ'') ≥ k + def_d(G[V_1]) − def_d(G'')`, which replaces the count in the proof at four or more interior
  bodies. The docstrings of `joinMotions` and `joinRelScrews` in `Short.lean` name `sec:pencil-d-short` for the
  motions and `ρ`, which are now defined in "Chains". The first paragraph of the subsection says that the joins
  of a short chain cannot span, which "Chains" does not say.
- *Group 5*: part (1) of `lem:pencil-ear-fibre` now covers one interior body. As `Λ` is a span of joins, two
  independent joins give the bound at one interior body with no use of `lem:pencil-ear-hinge-span`, whose one user
  that step is. The head of `sec:main-component-orbit` cites `sec:main-component-short` for the planes of `a` and
  `b`, which are not told there.
- *Groups 6 and 7*: `def:pencil-lifted-chain` still says "a chain of `G`" for one whose ends have degree at least
  three; until it is restated, the glossary of `main-component.tex` has a sentence on the two uses.
- *The change to `Cut.lean`* (the coordinator's): its module docstring puts `lem:pencil-three-points` in
  `sec:main-component-chain`. It is now in "Chains", of `pencil-induction.tex`. Not touched here.

**Not checked.** Of the printed pages two were looked at, and the web page in its source only. Whiteley's
definition was not opened: the sentence is the old one. `intro.tex` still says "cycles and ears" of the steps.

## One lemma for two steps, and the collineation lemma (2026-12-22)

A commit of the coordinator's, in Lean and text, on the PI's answers of 2026-12-21 (the work log,
*Decisions*). It carries out the first two findings of group 1's first commit, and the lifting chapter's
question on `det g`.

**The heights.** `lem:pencil-cut-fibre` is now "Heights extend past one body"
(`Graph.exists_liftingRestrict_eq`): if no body of `V_1` other than `a` has a neighbour outside `V_1`,
restriction maps `L_G(q)` onto `L_{G[V_1]}(q)`, at every picture. It replaces two lemmas, at a cut vertex and
at a path of bridges, and `lem:pencil-bridge-fibre` goes.

**Two subgraphs.** The argument "The case of two subgraphs" of subsection 1 is a node,
`lem:pencil-two-subgraphs` (`Graph.HasLiftedRankGrade.exists_finrank_eq₂`), for induced subgraphs. Its proof
was in the Lean four times. "Chains" cites its proof for one subgraph.

**One statement for each step.** `Graph.HasLiftedRank.of_cutVertex` and `….of_bridgePath`, at `d = 3`, are
deleted with their pins. `MainComponent/Coverage.lean` uses the statements for `m` heights at `m = 1`, by
`Graph.hasLiftedRankGrade_one_iff`. The note on `d = 3` (`fmlnote:pencil-steps-dimension-three`) says which
steps have which statements.

**The collineation lemma** states the rank alone, and its Lean proof goes by `ψ_g`, as the text's did. The
identity with `det g` goes (`panelSupportExtensor_linearEquiv_eq_det_smul`), with `contragredientEquiv` and
`coe_contragredientEquiv`, which only it used. The inverse transpose is defined in the remark after the lemma.

**Also deleted**: `pathVertex_eq_or_exists`, which had no other caller. The module docstring of
`MainComponent/Cut.lean` is rewritten, as the file has no step any more.

**The counts**: 736 nodes as before (one goes, one is new), 1,184 pins for 1,187 (the two steps at `d = 3` and
the identity with `det g`); the others as before. About 500 lines of Lean go.

**For group 2.** The step at the contraction also has two proofs, one for one height and one for `m`. Whether
the first follows from the second by `Graph.hasLiftedRankGrade_one_iff`, as at the other steps, is a question
for its builder to answer in the account. No Lean change without the PI.

## Group 3: "A cycle, and long chains" (2026-12-22)

The subsection is written, with the label `sec:pencil-d-long`. It holds two theorems on one construction, in
every dimension: a cycle, and a chain with at least `D − 1` interior bodies.

**The order.** What a closed `m`-gon is, its joins `J_i` and their span `Λ(Y)`; the construction, told as
geometry; `lem:pencil-d-polygon-star`, `-insert`, `-normal`, `lem:pencil-d-polygons`; the placement, and
`lem:pencil-d-polygon-collapse`; `lem:pencil-d-join-independence-open`; `thm:pencil-d-cycle`;
`thm:pencil-d-open-ear-long`.

**Where the rows went.** `thm:pencil-lifted-cycle` and `thm:pencil-lifted-open-ear` are absorbed, and their
labels go. The section of `pencil-d.tex` on cycles and long ears is gone. `sec:main-component-chain` keeps its
label and three rows (`lem:pencil-join-flat`, `lem:pencil-chain-span-certificates`,
`lem:pencil-ear-hinge-span`), under the title "Joins of points in dimension three" and with a new opening.

### Written anew

- *One more vertex.* The proof that `J_i` is not in the span `A` of the other joins is a dimension count: `A`
  and `J_i` span `Λ(Y) + K (Y_i ∨ u)`, of dimension `m + 1`, and `A` has `m` generators.
- *Three vertices in normal position.* The map `g` is an invertible map of the hyperplane of last coordinate
  zero, together with `Y_i ↦ p_0`. No coordinates are chosen.
- *Many bodies on a closed polygon.* One lemma for all `3 ≤ N ≤ m`, about bodies and vertices. So the cycle
  has one case, `N = min(m, D)`, and the note after it goes. A chain whose ends are at one vertex is placed as
  the cycle `a, x_1, …, x_k`.
- *The open condition* has two parts at one lifted picture `(q_0, z_0)`: general pictures, then general
  heights.
- *The counts.* The cycle uses the chain bound at `V_1 = {a, b}`: its right side is `m − def_d(G) ≤ min(m,
  D)`. The long chain has two sentences, as its joins span everything.

The proofs were derived again by hand. No old proof was wrong.

### Departures from the plan

1. The normal position comes third, not first: its coordinates are needed only at the end of the construction.
2. `sec:main-component-chain` is not absorbed, by the brief.
3. `thm:pencil-d-cycle` had already lost its `\uses` of `lem:pencil-d-lifting-restrict` at the parent commit.
4. The cycle is stated as a cycle on `m ≥ 3` bodies. The form of the pin, an edge and a path, is in a source
   comment. "Whose ends may be adjacent" goes from the long chain, as the text after `def:open-ear` says it.

### Calls

- Letters: `p_0, p_1, p_2` for the old `P_j`, as `P` is a partition; `Λ(Y)` for `W(Y)`, as `W` is the
  contracted set; `μ, μ_1, μ_2` for functionals, as `ψ` is the embedding of screws; `N` for the number of
  vertices.
- Three formalization notes: the map `g` (the Lean extends the map on the three vertices, then corrects the
  last coordinate); the triangle (three functionals `μ` of the star's proof); the collapse (indices only, as
  it is applied to two kinds of bodies).
- In the overview (`pencil-theorem.tex`) the restated theorem's title ends ", at dimension three", and the
  table "where the details are" cites the new label in both columns.

### The counts

734 nodes for 736: the two absorbed. 1,178 pins for 1,184: four helpers of the collapse lemma
(`polygonCollapseEdge`, `polygonCollapse_zero`, `_one`, `_neg_one`) and two certificates
(`Graph.HasLiftedRankGrade.of_cycle_of_certificate`, `….of_openEar_of_cert`). 29 nodes with four or more pins
for 30: the collapse lemma has two. Missing edges as before (5), and so the last three totals (98, 151, 204).

### Findings on the Lean (nothing changed; for the PI)

- `Graph.HasLiftedRank.of_cycle` and `.of_openEar` (`Grade/Chain.lean`), at `d = 3`, are one application each
  of the statement for `m` heights, by `Graph.hasLiftedRankGrade_one_iff`. Each has one caller, in
  `MainComponent/Coverage.lean`, which could use the general statement as it does at the cut and the bridges.
  About 45 lines would go, two pins, and a clause of `fmlnote:pencil-steps-dimension-three`. The changed
  caller was not compiled.
- `of_cycle_of_certificate` compares the rank with the deficiency directly. A Lean lemma for the chain bound
  (group 1's finding) would shorten it, and `of_openEar_of_cert`.
- `exists_linearEquiv_polygon_normal` could follow the text's `g`. Whether it gets shorter is not clear.
- `certPt` and its four theorems still have no user but their node. The six unpinned names all have callers.

### For the later groups

- **Group 4**: cite `lem:pencil-d-join-independence-open` by its parts. The proof of
  `lem:pencil-d-ear-data-open` cites it. The functional `μ(a ∨ b) = μ_1(a) μ_2(b) − μ_2(a) μ_1(b)` is in the
  proof of `lem:pencil-d-polygon-star`.
- **Groups 5 and 8**: `sec:main-component-chain` holds only the three lemmas at `d = 3`.
- **Groups 6 and 7**: the clause on the cycle in `def:pencil-step-applies` cites `thm:pencil-d-cycle`.
- **Group 8, a paragraph for "Dimension three".** At `d = 3`, `D = 6`, and a long chain has `k ≥ 5`. In place
  of `lem:pencil-d-polygons` one can take the explicit points `Y_0, …, Y_5` of
  `lem:pencil-chain-span-certificates`: closed polygons on three to six vertices, whose joins have a maximal
  minor `±1`. So they are independent over every field, where the construction needs four elements. The steps
  have `K` infinite, so either serves. The heights of `Y_5, Y_0, Y_1` are zero, so the hexagon serves a long
  chain without a change of coordinates: `V_1` at `Y_0`, `x_1` at `Y_1`, `x_k` at `Y_5`, and `x_4, …, x_{k−1}`
  at `Y_4`. This is the placement of `lem:pencil-d-polygon-collapse` at `N = 6`. The inserted vertex is that
  of `lem:pencil-insertion` at `ρ = 0`, scaled to last coordinate one.
- **Figures**: the inserted vertex, and a long chain placed on a closed `D`-gon.

### The coordinator's read (2026-12-22)

The subsection was read whole at the landing, with the insertion, the collapse, the normal position and both
counts derived again: nothing to change. All gates were run, `lake lint` among them.

### Not checked

The printed pages of the subsection were looked at; the web page was only searched
for "??". The overfull boxes of the print log (48) were not compared with the parent's.

## Group 2: "The contraction of a rigid set" (2026-12-22)

The subsection is written, with the label `sec:pencil-d-contract`. It holds eleven nodes, and the step at an
additive set has its first proof written out in dimension `d`. A builder wrote it and ran out of context before
the gates. The coordinator read it whole, with every proof derived again, finished it and landed it.

**The order.** The two graphs `G[W]` and `G/W` (`lem:pencil-contract-standing-rigid`,
`lem:pencil-contract-standing`); the curve, its system `M(t)` and the map `μ_t`
(`def:pencil-contract-lifting-system`, `lem:pencil-contract-lifting-kernel`); the solutions at `t = 0`
(`lem:pencil-contract-kernel-bound`, `-additive-kernel`, `-limit`); the two ranks along the curve
(`lem:pencil-contract-degenerate-rank`, `lem:pencil-d-contract-magnified-rank`);
`thm:pencil-d-contract-additive`; `cor:pencil-d-contract-rigid`.

**Where the rows went.** Absorbed, with their labels: `def:pencil-weighted-lifting-system`,
`lem:pencil-contract-magnified-rank`, `thm:pencil-lifted-contract-additive`,
`cor:pencil-lifted-contract-rigid` and `sec:main-component-contract`.

### Written anew

- *The curve*, as one homothety of `K^3` with centre `(q_r, 0)`: it says why `M(t)` is the lifting system at
  `q(t)` in other unknowns, before the lemma that proves it.
- *The step* in dimension `d`, with `d − 2` heights: two open conditions (a) and (b) at `t = 0`, one family of
  solutions that has both, and one `t ≠ 0` at which they hold along the curve. The old proof in every dimension
  referred to the one at `d = 3`.
- *The degrees in `G/W`* by a count of edges. The Lean counts closed neighbourhoods, which is longer.

### Departures from the plan

1. The plan says that a solution at `t = 0` gives a height of `G/W`. That is false in general, as the bodies of
   `W` can have different affine functions. The text says what is true: on `W` a solution is a height of `G[W]`,
   and every height of `G/W` that is zero at `r` comes from a solution.
2. `lem:pencil-contract-standing` does not assume `|W| ≥ 2`, as its pin does not.

### Calls

- `lem:pencil-contract-standing` has two parts (the coordinator): (1), for `G` simple, `G/W` is simple; (2) is
  the old statement. Part (1) has a pin of its own, `Graph.rigidContract_induce_simple`, and
  `lem:pencil-d-glued-ends` cites it, where it said "`G'` is simple" without a reason.
- `μ_t z` for the heights over `q(t)`, where the overview writes `z(t)` (item 10).
- The credits to Katoh and Tanigawa are the old sentences. Their paper was not opened.

### The counts

730 nodes for 734: the four absorbed. 1,178 pins, as before: `Graph.weightedLiftingMatrix` goes, as the system
`M(t)` is defined without weights, and `Graph.rigidContract_induce_simple` comes. 29 nodes with four or more
pins and 5 missing edges, as before. 147 edges with no Lean basis for 151: the four that go include both debts
of §9 for this group, and no edge is new.

### Findings on the Lean (nothing changed; for the PI)

- `Graph.HasLiftedRank.of_additiveContract` and `.of_rigidContract`, at `d = 3`, have the hypotheses of the
  statements for `m` heights at `m = 1`, so they should follow by `Graph.hasLiftedRankGrade_one_iff`, as at the
  other steps. Checked on 2026-12-22 in a scratch file: both compile in that form. Their callers are in `MainComponent/Coverage.lean` and
  `MainComponent/Contract.lean`, and `Coverage.lean` would import `Grade/ContractAdditive.lean`, which makes no
  cycle. About 500 lines would go: the two theorems, `simpleConnectedTwoLeDegree_induce_of_deficiency_two_eq_zero`,
  `contractConfigPoly` with its evaluation, `finrank_span_rigidityRows_induce_contractHeight_eq`, and the forms at
  `d = 3` of the lemmas on a change of scale and on a collineation, which are pinned at
  `lem:pencil-d-rank-scale-shift` and `lem:pencil-d-rank-collineation`.

### For the later groups

- **Group 4**: `lem:pencil-d-kernel-curve` uses `μ` for a polynomial, and this subsection has `μ_t`. The proof of
  `lem:pencil-d-glued-ends` now cites `lem:pencil-contract-standing`(1).
- **Groups 6 and 7**: `lem:pencil-contract-standing`(2) is the statement that they cite, and
  `cor:pencil-d-contract-rigid` the step at a planar-rigid set.
- **Item 10**: the overview's `z(t)`. Its sentence on the solutions at `t = 0` is right: those that vanish on
  `W` give heights of `G/W`.

### Checked at the landing

The printed pages were looked at, and one display was split that ran into the margin. A title with `$G[W]$` in
it stopped the print build (`SETUP-AND-PITFALLS.md`). The web page was only searched for "??".

## Group 6: the first three subsections of the case analysis (2026-12-22)

The first three subsections of `pencil-cases.tex` are written: "The first cases", "Chains whose ends have
degree at least three" and "Additive sets". They are facts about graphs, and no lifted picture occurs in them.

**Where the rows went.**

| subsection | nodes, in order | from |
|---|---|---|
| The first cases | `lem:pencil-lifted-cut-reduces`, `-cycle-reduces`, `-planar-rigid-reduces` | mc 110, 111, 114 |
| Chains whose ends have degree at least three | `def:pencil-lifted-chain`, `lem:pencil-lifted-chain-exists`, `-chain-standing` | mc 107 to 109 |
| Additive sets (`sec:pencil-d-deficiency`) | `lem:pencil-d-maximal-rigid-core`, `lem:pencil-d-chain-core`, `lem:pencil-lifted-sparse-count`, `lem:pencil-d-core-positive-deficiency` | mc 115; pd 33 to 35 |

No node is absorbed and no label goes. `pencil-d.tex` has lost its subsection "Cores in every dimension".

**Pins that go**, four, all of the form "`G` reduces": `Graph.SimpleConnectedTwoLeDegree.stepApplies_of_…`,
with `not_twoEdgeConnected`, `not_connected`, `forall_degree_eq_two` and `deficiency_two_rigid`.
**Pins that come**, five: `….exists_bridgePath_of_not_twoEdgeConnected`,
`….exists_cutVertex_of_not_connected`, `….exists_cycle_of_forall_degree_eq_two`,
`Graph.exists_rigidCore_of_deficiency_two_pos`, and `….two_mul_ncard_le_ncard_edgeSet` for the new clause.
By script, the pinned names of the whole blueprint differ in these nine and in nothing else.

**The counts**: 736 nodes, 1,185 pins (1,184, less four, with five), 30 nodes with four or more pins and 5
missing edges as before, 96 (98), 153 (151) and 204 as before. The 98: `thm:pencil-d-coverage` calls the three
graph lemmas that are pinned now, and reaches `lem:deficiency-add-body` through one of them. The 151:
`lem:pencil-d-core-positive-deficiency` calls the lemma of the new clause, and three proofs cite
`lem:deficiency-sparse`, because the text assumes that there is no planar-rigid set where the Lean assumes
sparsity.

**Written anew.** The three graph lemmas as statements, with their proofs: the longest path of bridges, the
two sides at a cut vertex, the longest path of a graph of degree two. The definition of an additive set, in
prose, with the additivity of the planar deficiency at a set. "The planar count": the letters `e(X)`,
`s_D`, `s`, and "sparse". The clause `2m ≤ |E(G)|`, and the proof of the count from it. The proof of
`lem:pencil-d-core-positive-deficiency` cites the clause, and no longer "the count in the proof of".

**Departures from the plan.**
- `lem:pencil-lifted-sparse-count` stands after `lem:pencil-d-chain-core`, next to the lemma that uses it. The
  plan's table has it first in its subsection, and its main line has it after the maximal set.
- `lem:pencil-d-maximal-rigid-core` has two parts, for no body to avoid and for one, where the old text and
  the pin have a set `X_0` of at most one body. A comment in the source says so. The two are equivalent.
- Small changes in rows of group 7, so that they still read: the proof of `thm:pencil-lifted-coverage` goes
  from the graph lemmas to the clauses of `def:pencil-step-applies`; the proof of
  `thm:pencil-lifted-theorem-s` cites parts (1) and (2) of the maximal set; `thm:pencil-d-chain-or-core` says
  "additive set"; and the heads of `sec:main-component-coverage` and `sec:pencil-d-chains` say what "chain",
  and the second also what "core", means in them. In the overview one citation has moved within its sentence.

**The builder's calls.**
- The additive-set lemmas assume "no planar-rigid set", and the Lean assumes sparsity. A note says that the
  two are equivalent (`lem:deficiency-sparse`).
- That part (2) of `lem:pencil-lifted-chain-standing` applies at `x_2` for `k ≥ 2` is a paragraph after the
  lemma, and not a part of it, as no pin says it.
- The first two subsections have no label (item 12). The conditions of an additive set are cited by
  `sec:pencil-d-deficiency`.
- "A path could leave the set and come back only through one body" is said in two proofs, and has no node.
- The bridging sentence in the glossary of `main-component.tex` is gone.
- The credit to KT Lemmas 4.5 and 4.6 is the sentence that the overview already has, after the count.

**Findings.** No old proof was found wrong.
- The four `stepApplies_of_…` have no pin now, and one caller each,
  `Graph.SimpleConnectedTwoLeDegree.stepApplies` in `MainComponent/CoverageTheoremS.lean`. Their docstrings
  call them steps of `thm:pencil-lifted-coverage`. They could be put into that proof. No change is needed.
- The field `Graph.IsChain.degree_eq_two` follows from the open ear (`Graph.IsOpenEar.degree_eq_two`), so the
  structure could lose it. The definition in the text does not have it, and a source comment says why.
- `exists_additiveCore_of_rigidAt` uses of `SimpleConnectedTwoLeDegree` only that `G` is simple. The text has
  the hypotheses of the pin.
- The overview cites `lem:pencil-lifted-sparse-count` for "at least `(6/5)|V(G)|` edges". That is a line of
  its proof, and not in the statement (item 10).

**For the later groups.** Group 7 can cite, with "standing" for "simple, connected, of minimum degree at least
two":
- `lem:pencil-lifted-cut-reduces` (1), for a standing graph that is not two-edge-connected: the data of
  `thm:pencil-d-bridge`, with both sides smaller than `G`. (2), for a standing two-edge-connected graph with
  `G − v` disconnected: the data of `thm:pencil-d-cut`, with both sides smaller than `G`.
- `lem:pencil-lifted-cycle-reduces`, for a simple connected graph whose bodies all have degree two:
  `thm:pencil-d-cycle` applies.
- `lem:pencil-lifted-planar-rigid-reduces`, for any multigraph with `def_2(G) > 0` and a planar-rigid set. It
  gives the set only. That `G/W` is smaller than `G` is `lem:pencil-contract-standing` with
  `lem:reduction-measure`, and needs a standing two-edge-connected `G`; the step is
  `cor:pencil-d-contract-rigid`.
- `lem:pencil-lifted-chain-exists`, and part (1) of `lem:pencil-lifted-chain-standing`: a standing graph with
  `G − v` connected for every `v`; for the first, also a body of degree at least three. Part (2): any body of
  degree two of a standing graph, with neighbours that are not adjacent.
- The additive-set lemmas, for a standing graph with no planar-rigid set: the maximal set and the chain with
  two or more interior bodies for `d ≥ 2`, the positive deficiency for `d ≥ 3`.
- Each of these is a fact about graphs only. None says "some step applies".

What is left for group 7: the proof of `thm:pencil-d-coverage` still says "the proof of part (1) of", "the
proof of part (2)", "the proof of" and "As in the proof of" for the first cases; all four can cite the
statements now. The end of the proof of `lem:pencil-d-chain-count` cites "the count in the proof of part (2)"
of `lem:pencil-lifted-sparse-count` for `s_6 ≤ −2`; this is still true, as the statement has `≤ 0`. The two
local conventions on "chain" and "core" go with their sections.

**The coordinator's read (2026-12-22).** The three subsections were read whole at the landing, each statement
against its pin and each proof and count derived again: nothing to change. After the rebase on group 2 the
citation of `lem:pencil-contract-standing` names its part (2), and the subsection "Configurations in every
dimension" of `pencil-d.tex` loses the sentence on what is left of it, as nothing is. The counts there: 730 nodes
as before and 1,179 pins for 1,178. All gates were run, `lake lint` among them, and all the printed pages looked at.

**Not checked.** The web page, but for a search. The paper of Katoh and Tanigawa was not opened.

## Group 4, first commit: "Chains with four or more interior bodies" (2026-12-22)

The subsection is written, with the label `sec:pencil-d-short`: the step at a chain with four or more interior
bodies, in every dimension, and the part of it that three interior bodies share. One builder wrote it and ran
out of context before the gates. A second put it on group 3's commit, read it as a referee, and corrected it.

**The order.** `G''` and its chain bound (`eq:pencil-chain-bound-suppressed`, for `k ≥ 2`); a form and its
radical; `lem:pencil-d-two-stars`, note; **new** `lem:pencil-d-form-radical`; `lem:pencil-d-insertion`;
`lem:pencil-d-kernel-curve`; `lem:pencil-d-stars-four`; `def:pencil-d-ear-data`, note; `lem:pencil-d-ear-data`;
the base data of a lifted picture of `G''`; **new** `lem:pencil-d-chain-suppressed`, note;
`thm:pencil-d-open-ear-four`.

**Where the rows went.** Absorbed, and their labels go: `lem:pencil-insertion`, `def:pencil-ear-data`,
`lem:pencil-ear-data`, `lem:pencil-ear-data-picture`, `lem:pencil-ear-data-open`,
`thm:pencil-lifted-open-ear-four`, `lem:pencil-d-ear-data-open`, and `sec:main-component-short`. What is left of
the case of three interior bodies stands in the two old chapters under new headings without labels, with new
openings. `lem:pencil-tetrahedron` stays in `main-component.tex`.

### Written anew

- *The step from `G''`*, cut out of the proof at four or more interior bodies. It assumes that over the base data
  of a general lifted picture of `G''`, `x_2` can be put back at a general placement so that the span has one
  dimension more, or is everything. The theorem then cites it, the stars lemma, the ear data and the insertion.
- *The gain* (`lem:pencil-d-insertion` (1)) and *the radical bound*, each proved in full.
- *The ear data* without the lemmas at `d = 3`: part (1) from `lem:pencil-ear-fibre` (1); part (2) by a
  coefficient in the scaling variables, as in the Lean.
- *Openness*: a few sentences in the proof of the step, with `lem:rank-polynomial-of-le-finrank`.

Every proof was derived again by hand, and every count. No old proof was wrong.

### Departures from the plan

1. "Placement" is the family `y` of lifted points itself, not a parameter. So the old part (2) of
   `lem:pencil-d-ear-data` belongs to the definition, and the old part (3) is (2).
2. `lem:pencil-d-two-stars` (1) counts a basis. The kernel of `⋀²` of the quotient is in its note, with both
   inclusions (item 15). The note on the multihomogeneous component goes, as text and Lean now agree.

### Calls

- The span is written `ρ + Λ''`; `U` is used only in `lem:pencil-d-insertion`, for a general `R`.
- The pin of the shared step allows any interior body but `x_1` and `x_k` in place of `x_2`, the only case used.
  A source comment says it.
- `lem:pencil-d-join-independence-open` is not cited: it varies the picture or the heights, and a placement
  varies both, with a basis of `ρ` in the family. The functional `μ` of `lem:pencil-d-polygon-star` has no place.
- The overview's table cites, for three or four interior bodies, the subsection and the theorem at three.

### Corrected in the draft by the second builder

- The opening: the bound to reach is also at most `D`; the span contains *Plücker vectors* of lines.
- The shared step: "every hinge is nondegenerate" is now "every extensor of the framework on `G''` is nonzero",
  after the joins. The statement says what `G''` is. A sentence that told the theorem's proof before it is gone.
- Four missing edges. `lem:pencil-d-two-stars` now has `def:screw-space`, and `lem:pencil-d-embedding-join`, cited
  in its note; `lem:pencil-d-ear-data` has `lem:pencil-d-condition-linear`, cited after the definition.
- Old chapters: `pencil-d.tex` cited the subsection for a step at three interior bodies; "of which *at least* one
  lies in `U`" after `lem:pencil-d-stars-three`; the opening list of `main-component.tex`.

### The counts

729 nodes for 734: seven absorbed, two new. 1,160 pins for 1,178: 19 names go, and
`Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base` is new (the first builder expected 1,159). The 19 are the
sum of the stars as a kernel and its annihilator (2), the pictures, heights and evaluations of ear data at both
grades (14), and the openness lemmas (3). 27 nodes with four or more pins for 29: `lem:pencil-d-two-stars` had
six, `lem:pencil-d-ear-data` nine. The same 5 missing edges. The last three totals are 98, 144, 203 for 98, 151,
204: seven fewer edges without a Lean basis, and one pin fewer outside the closure of the main results, that of
`dualAnnihilator_starGrade_sup_starGrade`. 48 overfull boxes, as before.

### Findings on the Lean (nothing changed; for the PI)

- `dualAnnihilator_starGrade_sup_starGrade` (`Grade/Stars.lean`) has neither pin nor caller, and can go. The other
  unpinned names all have callers.
- `starGrade_sup_starGrade_eq_ker` then serves only `finrank_starGrade_sup_starGrade`. With Mathlib's
  `Module.Basis.exteriorPower` the Lean could count basis vectors as the text does, and the note would go.
- `exists_mvPolynomial_earDataGrade_of_smul` looks avoidable, and with it `lem:pencil-d-ear-data` (2),
  `starsCond_of_smul` and `starGrade_smul`. State both star lemmas on the affine space of placements, with the
  kernel curve along `y + tw` for `w` of last coordinate zero. At four, `w = y_4 − y_3` has `φ_0(w ∨ y_4) = 0`, as
  `y_3` lies in the radical. So `y_4` lies in it, then every `w` of last coordinate zero, and with `y_3`
  everything. At three, `p_a − y_1` in the same way. By hand only; the text would get shorter too.
- `Graph.HasLiftedRank.of_openEar_four`, at `d = 3`, is one application of the statement for `m` heights, with one
  caller in the project, `MainComponent/Coverage.lean`: as group 3 found for its two.
- Of the ear data at `d = 3` (`MainComponent/EarGen.lean`), `earHeight` and `Graph.earHeight_mem_liftingSpace`
  serve every grade; the rest serves only the step with two interior bodies (`MainComponent/Orbit.lean`).

### For the later groups

- **Group 4, second commit**: `lem:pencil-d-chain-suppressed` covers `k = 3`. The text before the theorem says when
  an `x` as in `eq:pencil-chain-put-back` exists. `lem:pencil-d-ear-data` (2) is for the scaling, and
  `lem:pencil-d-form-radical` gives `6 − κ ≤ d − 1`. The proof in `pencil-d.tex` already cites these.
- **Group 5**: `eq:pencil-chain-bound-suppressed` holds at `k = 2`, where `x_3 = b`; `def:pencil-d-ear-data`,
  `lem:pencil-d-ear-data` (1) and `lem:pencil-d-insertion` (1) are cited already by the proof with two orbits.
- **Figure**: `x_2` put back on a line through `y_1`, beside the chain of `G''`.

### The coordinator's read (2026-12-22)

The subsection was read whole at the landing, with both star lemmas, the insertion, the kernel along a line and
the shared step derived again: nothing to change. After the rebase on groups 2 and 6: 725 nodes for 730 and 1,161
pins for 1,179, with the same names as above going and coming. All gates were run, `lake lint` among them, and all
the printed pages looked at.

### Not checked

Whether a Lean change above compiles, or shortens the Lean. The text at three interior bodies in the old chapters
was read only where this commit changed it.

## Group 4, second commit: "Chains with three interior bodies" (2026-12-22)

The subsection is written: the step at a chain with three interior bodies, in dimensions three to six, on the
step from `G''` that the first commit cut out. With it group 4 is done.

**The order.** `lem:pencil-d-stars-three`; why its bound cannot be dropped; **new**
`def:pencil-lifting-planes-diff`; `lem:pencil-d-planes-meet`, note; `lem:pencil-d-glued-ends`;
`thm:pencil-d-open-ear-three`; what is not known from dimension seven on.

**Where the rows went.** `lem:pencil-d-stars-three`, `lem:pencil-d-glued-ends`, `lem:pencil-d-planes-meet` and
`thm:pencil-d-open-ear-three` moved, with their labels. `thm:pencil-lifted-open-ear-three` is absorbed, and
its label goes: eight citations re-aimed in `main-component.tex`, `pencil-d.tex` and `pencil-theorem.tex`, and
two in `Grade/ShortThree.lean`. The subsection of `pencil-d.tex` is gone. In `main-component.tex` the one that
held the theorem keeps `lem:pencil-tetrahedron` and `rem:pencil-lifted-theta`, under a new heading and
opening.

### Written anew

- *The stars lemma* in full, where the old proof followed that at four or more interior bodies. The part at
  `y_3` is the part at `y_1` for the chain read from `b` to `a`.
- *Glued ends*, along the Lean's proof, which is the simpler one. (1) It uses `def_2(G')` throughout, for `G'`
  with the ends identified, and not the merged deficiency. (2) If `a` and `b` are not joined in the part `X`,
  it splits `X` in two, not into all its components, and reads `dim E >= 3` off `dim F(q) = 3 + def_2(G)`. (3)
  That `h` lies in `F(q)` is the first statement of `lem:pencil-flat-split`, which needs `q` admissible. The
  old proof took only `q_u != q_v` on the edges from its polynomial, which was enough for its own derivation.
  Now `q` is general, so regular.
- *Meeting planes*: that `G` and `G[V_1]` have the same space `E`. The old proof extended a family of lifting
  planes along three lines. Now a height does it: `h_v(q_v)` on `V_1`, `h_a(q_{x_1})` and `h_b(q_{x_2})` on
  the chain, which lies in `L_G(q)` by `lem:pencil-ear-fibre` (1).
- *The theorem* from `lem:pencil-d-chain-suppressed`, in two cases: `d + kappa <= 6`, and `d >= 4` with
  `dim E <= 2`.

Every proof was derived again by hand, with its counts, and the example after the stars lemma. No old proof
was wrong.

### Departures from the plan

1. `lem:pencil-d-planes-meet` stands before `lem:pencil-d-glued-ends`. The stars lemma asks for `kappa`, and
   meeting planes gives it; what is left is `dim E <= 2`, for which glued ends is.
2. The note of glued ends goes, as the text now has the argument of the Lean.
3. The note of meeting planes no longer has the inverse matrix (the text says that the functions are linear in
   the heights, and the matrix computes them). It has the new departure, the extension along three lines, and
   gives no reason for it, as there is none: finding 1.
4. The sentence on what is not known does not say that "the step" is open from `d = 7` on. As an implication
   the step holds in every dimension, since `thm:pencil-d-coverage` proves its conclusion. What is not known
   is whether `x_2` can be put back when `dim E = 3`. The second case, `dim E <= 2`, holds for every `d >= 4`,
   and the text says so.
5. The three sentences of the draft are not in one place, but in the proof of the stars lemma, after it, and
   at the end of the subsection.

### Calls

- `lem:pencil-d-planes-meet` has no "Let `K` be infinite", as its pin has none: "general heights of
  `L(q)^{d-2}`" is defined for every `K`. Its chain is `a - x_1 - x_2 - b`, of any `G`, and the theorem
  applies it to `G''`.
- The sentences of `pencil-d.tex` that announced further steps are reworded, as none is left there.

### The counts

725 nodes as before: one absorbed, one new. 1,161 pins as before, with the same names:
`Graph.liftingPlanesDiff` moved to the new definition, and `Graph.HasLiftedRank.of_openEar_three` to the
theorem. 27 nodes with four or more pins, and the same 5 missing edges. The last three totals are 94, 142, 203
for 96, 142, 203: two fewer edges without a direct Lean basis. 45 overfull boxes, none in the new text. The
subsection has 415 lines, for 468 and 20 in the old chapters. Four `.lean` files changed, in docstrings only.

### Findings on the Lean (nothing changed; for the PI)

1. `exists_mem_liftingPlanes_extend_ear` (`Grade/PlanesMeet.lean`, about 140 lines, with `isLink_ear_two`, 15)
   can go. The height above, with `Graph.mem_liftingSpace_of_ear`, is by estimate 40 lines, and the note goes
   with it. The lemma needs the height and not the family: it now turns the family back into one
   (`Graph.liftingPlanesEval`).
2. *The star lemmas on the affine space of placements* (the first commit's finding). From reading the Lean I
   think that it shortens both. At three: `u = p_a - y_1` has last coordinate zero, and `phi_0(p_a v u) =
   -phi_0(p_a v y_1) = 0`, as `p_a v y_1` lies in the span. So `u` lies in the radical, and so does `p_a`, as
   `y_1` does. Then every `u` in `Pi_a` of last coordinate zero does, and with `y_1` all of `Pi_a`. This needs
   that `p_a` and `p_b` have last coordinate one, which lifted points have.
   - Goes: `exists_mvPolynomial_earDataGrade_of_smul` with `eval_map_eval_sumAlgEquiv` (`Grade/EarData.lean`,
     120 lines), `starsCond_of_smul`, `span_range_smul_eq`, `starGrade_smul` and `pathVertex_smul_comp` (75),
     which have no other callers, and one of the three pins of `lem:pencil-d-ear-data`. About 195 lines.
   - Comes: the kernel curve on an affine subspace (`exists_mvPolynomial_kernel_curve` has a linear `L`; its
     proof uses only that `y_0 + tw` stays in it), a nonzero point there for a product of two polynomials,
     witnesses of last coordinate one, and the substitution of `earPointPolyGrade` in the polynomial, once for
     both steps (`exists_earConfigGrade_eq` gives the nonzero point). By estimate 70 to 90 lines.
   - So about 100 lines of Lean fewer. In the text `lem:pencil-d-ear-data` (2) goes with its proof (35 lines)
     and two sentences on scaling, for some ten lines more in the star lemmas.
3. `Graph.HasLiftedRank.of_openEar_three`, at `d = 3`, is one application of the statement for `m` heights,
   with one caller, `MainComponent/Coverage.lean`: as at four or more, and as group 3 found for its two.

### For the later groups

- **Group 5**: `lem:pencil-tetrahedron` is under "Four independent points in dimension three, and an example"
  of `main-component.tex`, with no label, and the opening of that chapter names its
  `sec:main-component-orbit`.
- **Group 7**: the last paragraph of the subsection says that the case analysis uses the step at `d = 3` and
  `d = 4` only, and cites `thm:pencil-d-coverage`. The end of that theorem's old proof still has "proved for
  `4 <= d <= 6`".
- **Item 10**: the overview still has "whose argument on `rho` is different" for `d = 3`. Its `r` is `dim E`.

### The coordinator's read (2026-12-22)

The subsection was read whole at the landing, its four statements against their pins, and every proof and the
example derived again: nothing to change. The two points that item 15 left are met by the first commit's text.

### Not checked

Whether a Lean change above compiles; the sizes are estimates from reading. The other statements that cite the
re-aimed label were read at the citation only.

## Group 5: "Chains with one or two interior bodies, in dimension three" (2026-12-22)

The eighth subsection of `pencil-induction.tex` is written, with the label `sec:main-component-orbit`: the two
steps at `d = 3`, in the letters and the words of the chapter. The old subsection of that label is gone.

**The order.** The condition on the ends (`eq:pencil-chain-ends`, new); the idea at one interior body, then at
two; what the condition says of the two planes; `lem:pencil-flag-genericity`; `lem:pencil-one-ear-incidence`;
`lem:pencil-one-ear-base`, note (new); `lem:pencil-join-flat`; `lem:pencil-tetrahedron`;
`thm:pencil-lifted-open-ear-one`; `lem:pencil-insertion-two`; `thm:pencil-lifted-open-ear-two-orbit`.

**Where the rows went.** Eight of the nine nodes are there, with their labels. `lem:pencil-ear-hinge-span` is
folded: its label goes (departure 1). Left in `main-component.tex`: `sec:main-component-chain` has only the
four explicit polygons ("Closed polygons with independent joins"), and "Open ears with three interior bodies"
has the theorem at `d = 3` and the remark on `θ`-graphs, both with new openings. The glossary's entry "flat
coordinates" went, as nothing there uses it.

### Written anew

- *The insertion at two interior bodies* (`lem:pencil-insertion-two`), with a shorter proof. If a join with
  the second point `u` of the line `Π_a ∩ Π_b` lies outside `U`, one body stays at `y`, and the other is
  placed by `lem:pencil-d-insertion` (1): at `y + tu`, `p_b + tu` or `p_a + tu`. If `p_a ∨ p_b` does, both
  bodies move, to `(1 − t)y + tp_a` and `(1 − t)y + tp_b` with `t ≠ 0, 1`, and the span is `U + K (p_a ∨
  p_b)`: no limit is needed.
- *The first three lemmas in heights*, with `δ_z = h_a − h_b` as in the overview, in place of the solutions
  `(z, h)` of the lifting system. The note after `lem:pencil-one-ear-base` says why the two are equivalent,
  and why the Lean has the solutions.
- *The last part of the step at two interior bodies*, the pass to a general placement, in full. It is the
  argument of `lem:pencil-d-chain-suppressed`, which is for `k ≥ 3`, as `G''` has no space of placements at `k
  = 2`.

Every proof was derived again by hand, with its hypotheses and counts. No old proof was wrong.

### Departures from the plan

1. `lem:pencil-ear-hinge-span` is not kept. Its content is that the extensors at edges with independent joins
   are independent, and "Chains" says once, for every `d`, that `*` is an isomorphism and that we compute with
   joins. So the step at one interior body has two independent joins in `Λ`, and the bound. Its pin
   `card_le_finrank_of_linearIndependent_pointJoin` is now an unpinned step of that theorem's Lean.
2. `lem:pencil-flag-genericity` is stated for `G' + ab`, the one case used. The pin has any graph whose closed
   neighbourhoods are contained in those of `G' + ab`. A source comment says it.
3. `lem:pencil-join-flat` and `lem:pencil-tetrahedron` stand after the lemmas on heights, where the count
   begins, and not first. So the subsection opens on its difficulty.

### Calls

- `lem:pencil-join-flat` is not used by a proof of the subsection: the polygons of "Dimension three" are its
  users. It stays here, as planned, since `pointJoin`, pinned there, is in the statements of the tetrahedron
  and the insertion. The splitting `W' ⊕ W_Π` left its statement. `flatScrewEquiv` is unpinned, as in the
  plan's table.
- The lifted points of the ends are `p_a` and `p_b` in the insertion and the step that uses it, as in group
  4's proof.
- No formalization note at the insertion: the difference has no reason but history. It is a finding, below.

### The counts

724 nodes for 725: one absorbed. 1,158 pins for 1,161: `flatScrewEquiv`,
`card_le_finrank_of_linearIndependent_pointJoin` and `span_supportExtensor_eq_top_of_linearIndependent` go,
and none is new. 26 nodes with four or more pins for 27 (`lem:pencil-join-flat` had four). 3 missing edges for
5: the edges to `def:screw-space` are there. The last three totals are 94, 149, 202 for 96, 142, 203. The
seven more without a Lean basis are what the text cites and the Lean does another way: `def:open-ear` and
`def:join`, `lem:pencil-d-insertion`, `lem:pencil-ear-fibre`, and `lem:pencil-d-condition-linear`. 44 overfull
boxes for 48.

### Findings on the Lean (nothing changed; for the PI)

- *The hypothesis that `a` and `b` are not adjacent is implied* by `def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])`.
  If an edge joins two parts, their union loses `3` and gains at least `2`, so the maximum with `a` and `b` in
  one part is at least `def_2 − 1`. So `hnadj` can go from `Graph.exists_oneEar_base` and from both steps,
  with a lemma beside `Graph.ne_of_deficiencyMerged_lt`; `Graph.not_adj_and_deficiencyMerged_two_add_two_le`
  and a clause of the usable chain would get shorter. By hand only. The text keeps the hypothesis, as its pins
  have it.
- *The text's insertion is simpler than the Lean's.* `exists_insertion_two` could use
  `exists_insertion_gain_grade` at `k = 2` in three cases and one computation in the fourth, and
  `exists_insertion_two_aux` would go (55 lines). But `Grade/Stars.lean` imports `MainComponent/Lines.lean`,
  so the lemma has to move, to `Grade/Stars.lean` or after it; and its joins are `pointJoin`, in `ScrewSpace K
  2`, where the other has `normalsJoin`, in `⋀[K]^2 (Fin 4 → K)`.
- `span_supportExtensor_eq_top_of_linearIndependent` (`MainComponent/Ear.lean`) has neither pin nor caller,
  and can go.
- `Graph.HasLiftedRank.of_openEar_one` could compute with joins as the step at two interior bodies does
  (`span_supportExtensor_comp_eq_map_pointJoin`, `finrank_sup_map_screwComplementIso`). Then
  `card_le_finrank_of_linearIndependent_pointJoin` would go too.
- `Graph.two_le_finrank_map_planeDiff` has one caller, at `G' + ab`.

### For the later groups

- **Group 7**: the condition on the ends is `eq:pencil-chain-ends`. `pencil-d.tex` says why the steps are not
  extended (two three-dimensional subspaces of `K^{d+1}` can meet only in zero from `d = 5` on); the new text
  says only that they are used in dimension three.
- **Group 8**: `lem:pencil-join-flat` is just before "Dimension three", and its lead-in names the polygons
  there. The vectors of the isomorphism are `p_3 p̄' − p'_3 p̄` and `p̄ × p̄'`, with no names `σ`, `τ`.
  `lem:pencil-chain-span-certificates` now reaches `def:screw-space` through it, so that debt is paid.
- **Item 10**: the overview tells the insertion at two interior bodies by the old curves ("each on a line
  through the old point `p_{x_1}`"); now `x_2` or `x_1` may also be placed on a line through `p_b` or `p_a`.
  Its sentence "Multiplying a height by a nonzero scalar …" matches the proof of the incidence lemma, which
  multiplies by `t`.
- **Figure**: the planes `Π_a` and `Π_b`, their line with `y` and `u`, and `p_a`, `p_b` off the other plane.

### The coordinator's read (2026-12-22)

The subsection was read whole at the landing, its statements against their pins, and every proof derived again,
with the claim that the condition on the ends implies that they are not adjacent: nothing to change but two line
breaks. After the rebase on group 4, `lem:pencil-ear-hinge-span` and the old heading over the tetrahedron are gone
from `main-component.tex`, whose second subsection there is now "An example", for group 8.

### Not checked

Whether a Lean change above compiles, or shortens the Lean. The web page was only searched for "??"; the
printed pages were looked at. The overview's account of the two steps was read against the new text, and not
changed but for one citation (`lem:pencil-config-point-join-rank` for the folded lemma). KT Lemma 2.1 was not
opened: the sentence is the old one.

## Group 7: "Some step always applies in dimension three", and "Dimension four and higher, and the theorem" (2026-12-22)

The fourth and the fifth subsection of `pencil-cases.tex` are written, with the labels
`sec:main-component-coverage` and `sec:pencil-d-coverage`. The case analysis is complete but for the examples.

**Where the rows went.**

| subsection | nodes, in order | from |
|---|---|---|
| Some step always applies in dimension three | `def:pencil-step-applies`, note; `thm:pencil-step-induction`; `lem:pencil-lifted-chain-reduces`; `thm:pencil-lifted-theorem-s`, note; `thm:pencil-lifted-coverage` | mc 105, 106, 112, 113, 116, 117 |
| Dimension four and higher, and the theorem | `lem:pencil-d-chain-count`, note; `thm:pencil-d-chain-or-core`; `thm:pencil-d-coverage` | pd 48 to 50, 78 |

Absorbed, and their labels go: `def:pencil-lifted-usable-chain` (into `def:pencil-step-applies` (1)) and
`sec:pencil-d-chains` (into `sec:pencil-d-coverage`). The subsections "The structural coverage", "Chains with few
interior bodies in every dimension" and "The coverage in every dimension" are gone from the old files.

**Pins that go or come**: none, by script. `def:pencil-step-applies` has `Graph.ChainUsable` as its second pin.

### The counts

724 nodes for 725 (one absorbed), 1,161 pins and 27 nodes with four or more pins as before. **6 missing edges for
5**, until group 4 lands: `thm:pencil-step-induction` cites `thm:pencil-d-open-ear-three` at `d = 3`, as the brief
asks, and its Lean calls `Graph.HasLiftedRank.of_openEar_three`, which is still the pin of
`thm:pencil-lifted-open-ear-three` here. When group 4 moves that pin, the edge and its counterpart below go. 95 for
96: the proof of `thm:pencil-lifted-coverage` no longer names `lem:pencil-lifted-chain-exists`, which it reached
through another node. 144 for 142: the edge at three interior bodies just named, and `lem:deficiency-sparse` in the
proof of `lem:pencil-lifted-chain-reduces`, whose text assumes "no planar-rigid set" where the Lean assumes
sparsity (as in group 6). 203 as before. After group 4, by hand: 5 and 143.

### Written anew

- *The definition*, as one table of the cases in the row order of the overview, with two defined phrases: a chain
  "meets the condition of its row", and a step "applies" to `G`. "The graphs that the step uses" are the last
  column. The six clauses of the old definition, which gave the hypotheses of each step again, are gone.
- *The proof of `thm:pencil-lifted-theorem-s`*: see the finding below.
- *The count*: pieces, as in the overview, with `p` pieces and `n` bodies of degree at least three. No lengths of
  pieces are needed, as `|V(G)| = n + |E(G)| - p`.
- *The proof of `thm:pencil-d-coverage`*, as eight numbered cases in order, each with its step and its smaller
  graphs. The four citations of "the proof of" are gone.

Every proof and count was derived again by hand. No old proof was wrong. The numbers: `3(ℓ + 1) ≤ D` allows only
`ℓ = 1` at `d = 3` (`D = 6`), `ℓ ≤ 2` at `d = 4` (`D = 10`), and `ℓ ≤ 4` at `d = 5` (`D = 15`), where 3 is enough.

### Departures from the plan

- `thm:pencil-lifted-theorem-s` has a shorter proof than the Lean, the old text and the overview (below).
- The proofs' closing paragraphs "At `d = 3` …" are not kept. What is true of them is one paragraph after
  `lem:pencil-d-chain-count` (the values of `ℓ`; the step at three interior bodies is used only at `d = 3` and
  `d = 4`) and one after `thm:pencil-d-chain-or-core` (why dimension three has an analysis of its own).

### Calls

- The table has the case analysis's condition at `k = 1`, one equality, and not the three hypotheses of the step.
  A paragraph after it says so, as the overview does.
- The Lean's `StepApplies` has a property `P` of graphs as a parameter. The text has none, and a note says it.
- A sentence of the overview, that KT count along such chains in the proof of their Lemma 4.6, stands after the
  count. It was checked in the published paper (pp. 664 and 665).
- The note on "no planar-rigid set" for sparsity (group 6) names `lem:pencil-lifted-chain-reduces` too.
- The word "coverage" is gone from the text around the nodes: in `intro.tex` (one clause), the overview's
  dictionary (two rows) and the two old files (the glossary entry, five sentences). The sentence before
  `lem:pencil-d-core-positive-deficiency` no longer says "when `def_3(G) = 0`".
- Docstrings: three citations of the absorbed definition, two file names, "segments".

### Findings on the Lean (nothing changed; for the PI)

- **`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore` splits cases that it need not.** When no chain meets its
  condition, every rigid set `Y` that avoids a body `x` of degree two gives an additive set
  (`lem:pencil-d-maximal-rigid-core` (2)): two neighbours of `x` in a rigid set that avoids `x` would make
  `a - x - b` a chain that meets the condition at `k = 1`. This does not use `def_3(G)`. So all three cases end the
  same way: at a chain of two with non-adjacent ends `x = x_1`; at one with adjacent ends `x` is a body of degree
  two off the 4-cycle, which exists as there are four; otherwise `x` is any body of degree two. The Lean proof
  splits on `def_3(G) = 0` twice, and calls `exists_additiveCoreAt_of_deficiency_induce_eq_zero` and
  `exists_core_of_deficiency_three_pos`, which are not needed here. **The shorter proof compiles** without a
  warning, with the same statement: 105 lines for 120, in `g7_simpler.lean` in the folder of the briefs.
  The text tells the short proof, with a note (`fmlnote` after the theorem) that goes if the Lean follows; so do
  two of its `\uses`, `lem:pencil-d-chain-core` and `lem:pencil-d-core-positive-deficiency`.
- If the Lean follows, part (1) of `lem:pencil-d-maximal-rigid-core` (`X_0 = ∅`) has no user, and the lemma can be
  stated for one body `x`. `exists_core_of_deficiency_three_pos` keeps its caller in every dimension.
- `Graph.StepApplies` and `Graph.ChainUsable` could be one table with `k = 3, 4` in one row, as in the text. No
  gain, and no change proposed.

### For the later groups

- **Group 4**: move `Graph.HasLiftedRank.of_openEar_three` to `thm:pencil-d-open-ear-three`, and the counts above
  settle. The remark on theta graphs (`main-component.tex`) still cites `thm:pencil-lifted-open-ear-three`.
- **Group 8**: `rem:pencil-lifted-theta` has the new words only in its second paragraph. The glossaries keep "core".
- **Item 10**: the overview's sketch of `thm:pencil-lifted-theorem-s` (the table of six sets `W`, and the paragraph
  "*The set `W`*") can become the short proof: one column, "maximal among the rigid sets that contain `Y` and avoid
  `x`". It is right as it stands, and agrees with the Lean of today. Its `λ` is `ℓ` here. It says that the step
  at three interior bodies is proved for `4 ≤ d ≤ 6`; the theorem is for `3 ≤ d ≤ 6`.
- **Figure**: the three cases of the additive set, with `x` and `Y` marked, would help.

### The coordinator's read (2026-12-22)

Both subsections were read whole at the landing, the definition against `Graph.StepApplies` and `Graph.ChainUsable`,
and every proof derived again, with the count and its note, the shorter proof of `thm:pencil-lifted-theorem-s`, and
the values of `ℓ`: nothing to change. After the rebase on groups 4 and 5 the edge at three interior bodies is no
longer missing.

### Not checked

The web page, but for a search for "??". The page before the table is loose in print, as the table does not break;
the pages move when the other groups land.

## Group 8: "Dimension three", "Examples", and what is left of the two old openings (2026-12-22)

The last group, written by the coordinator. With it both chapters are whole: `pencil-induction.tex` has nine
subsections and `pencil-cases.tex` six.

**Where the rows went.** `lem:pencil-chain-span-certificates` (mc 69) is the one node of "Dimension three", with its
four pins, one a size, in a source comment. `rem:pencil-lifted-theta` (mc 89) is "Examples". The label
`sec:main-component-chain` is gone: no chapter cited it, and the one docstring that did names the lemma.

### Written anew

- **"Dimension three"**: a list in the order of the chapter, each step beside the overview's statement, with what is
  simpler at `d = 3`. It takes the overview's two arguments that the chapter does not have: the six joins of `y_1`,
  `y_3`, `y_4`, `p_b` at four interior bodies, and at three the hyperplane of the `ω` with `ω ∧ y_1 ∧ y_3 = 0`.
- **The proof of the polygons' lemma** shows the nine joins in the coordinates of `lem:pencil-join-flat`, and then
  argues as the overview does: the joins with an end `Y_2` or `Y_3` have independent first vectors, and the others
  have first vector zero and independent second vectors. The old proof only said that a maximal minor is `±1`. The
  minors were computed again, by hand and by a script.
- **The theta graphs**: the steps at `p_3 ≥ 4`, then a table of the seven graphs with `p_3 ≤ 3` and the row that
  applies to each. The deficiencies, the planar-rigid sets and the conditions of the rows were computed over all
  partitions of these graphs. The old remark said nothing false, and did not say which row applies.

### The old openings

- `main-component.tex` is now "Lemmas on nondegenerate realizations": an opening, one list of terms for the two old
  files, "Nondegeneracy", and "Two remarks on the lifting space", for item 10. The list has only the terms that the
  remaining text uses; "core", "additive", "open ear", "(⋆)", "usable" and "main component" are gone from it, and
  "nondegeneracy-feasible", "generic", "pencil hub" and "closed hub-neighbourhood", which no chapter defined any
  more, are in it.
- `pencil-d.tex` keeps its first paragraph and loses its two subsections of terms; its second paragraph is about claim
  (c) only.
- The label `sec:main-component` stays until item 9.
- `lem:pencil-lifted-two-hubs-obstruction` and `def:pencil-two-ear-graph` say "a multigraph `G`", as their Lean
  does: the old opening's "Throughout" had made them narrower.

### Re-aimed

The citations of the two old files that meant the induction, in the overview (nine places), `intro.tex` (its
paragraphs on phases 39 and 40 no longer define the main component), `deficiency.tex` and `rigidity-matrix.tex`; and
docstrings of eight files. In the overview, "Other proofs" has two arguments and not three: the lemma on polygons is now
proved as there. The row of its dictionary on chains loses `(⋆)`.

### Calls

1. "Dimension three" is a list and one lemma, with no second proof of any step.
2. The sentence of the lifting chapter that could cite `lem:pencil-join-flat`, for the kernel of `⋀²φ`, is not
   added: its list says nothing of the kernel, and nothing there uses it.
3. The theta graphs stay a remark, with its label, which the overview cites.
4. "Main component" stays in `README.md`, `home_page/index.md` and `formalization.yaml`, for item 13.

### The counts

723 nodes, 1,158 pins, 26 nodes with four or more pins and 3 missing edges, as before; no pin goes or comes. 152
edges with no Lean basis for 151: `def:join` at the polygons' lemma, whose Lean has the join of two vectors of `K^4`
as a definition of its own, the first pin of `lem:pencil-join-flat`. The statement cites both, as that of
`lem:pencil-tetrahedron` does. 202 dead pins as before, the four of this lemma among them: the proof at `d = 3` is a
case of the proof in every dimension, which constructs its polygons.

### Not checked

The web page was searched for "??" only; the printed pages were looked at.
