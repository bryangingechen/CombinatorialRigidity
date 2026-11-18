# Slice 9: the node table of `pencil.tex`, `main-component.tex` and `pencil-d.tex`

Phase 45b (GROUNDWORK), package C, read-only, the last inventory before 45b's close with the PI.
At HEAD `0224b71b`; no chapter and no Lean file is changed. **The table is complete**: all 262
environments, 20 of `pencil.tex`, 126 of `main-component.tex` and 116 of `pencil-d.tex` (219 nodes,
and 43 remarks, examples and formalization notes), each with a filled row. No section remains.

**How it was made.** The script columns (pins, dead pins, users, the new chapter's citations) come
from `slice9_node_table.py`, which imports `scripts/blueprint-deps.py` (its TeX parse, which the
script checks against its own scan, and its cached Lean half for the dead pins and the reach); their
full lists are `slice9-node-table-raw.md`. The judgment columns (twin, how the new chapter tells
it, fate, reason) are `slice9-judgments.md`, and the table below is generated from both by
`python3 notes/pencil-read/rebuild/slice9_node_table.py table`. **How each part was read**: all
three chapters by their statements, the first lines of each proof and every paragraph that compares
the two dimensions (the script's `digest` mode); `sec:pencil-d-short`, `sec:pencil-d-long`,
`sec:main-component-contract` and `sec:main-component-short` whole, by slice 7, not re-read; the new
chapter by the sentences that cite each node (`cites` mode) and design doc §5.5 to §5.16. No Lean
was opened or compiled here: every "compiled" in the table is slice 7's or slice 8's.

**The PI's answers (45b's close, 2026-11-18)**: Q1 to Q4 yes, Q5 and Q6 as below, with three
departures from the fates in the table: `lem:pencil-chain-span-certificates` stays with its Lean;
S9 is taken in part; the transport half of `lem:pencil-d-lift-realization` stays. The words are
`notes/Phase45-design.md` §1, what follows from each §9.1. The table below is as slice 9 left it.

## Summary

**Counts by fate** (per chapter at the end of the table). If the PI answers no to both questions
below: keep 158, restate 43, move 18, merge 18, drop 25, so 219 environments survive. If yes to
both: keep 131, restate 38, move 18, merge 47, drop 28, so 187 survive. Twenty-seven rows turn on Q1
alone, three on Q2 alone and two on both. Of the 32 formalization notes, 14 stay (each records a
divergence of the Lean), 8 merge (six into one note on the ambient sets of bodies and edge labels)
and 9 drop (pin order and the like); of the 11 remarks and examples, 6 stay. Every node takes the
vocabulary of design doc §5.2; `restate` marks a statement that needs more than that.

**One development, against the new chapter.** In the order of the new chapter's sections. Under
Q1 yes each `d = 3` twin is a case inside its every-dimension node; under Q1 no it sits beside it.

- *Realizations* (§1 to §3; the definitions §5 and §7 use). Pencil realizations in dimension `d`,
  with the point form at `d = 3` and the bridge between them (`def:extensor-through-flat`,
  `def:pencil-d-realization`, `def:pencil-panel-realization`, `lem:pencil-d-agrees-three`,
  `rem:pencil-d-strongest`, `lem:pencil-d-point-configuration`); the polarity at `d = 3`
  (`lem:pencil-self-dual`); the deficiency rank (`def:pencil-d-rank-hypothesis`,
  `def:pencil-d-distinct-realization`, `lem:pencil-d-rank-agrees-three`); a hinge in two pencils
  (`lem:pencil-d-two-pencil-extension`, the cross-incidences its `d = 3` reading); nondegeneracy
  (`def:pencil-nondegenerate`, `def:pencil-d-nondegenerate`, `lem:pencil-d-nondegenerate-three`,
  `-maps`, `-feasible`, `lem:pencil-feasible-hub-conditions`).
- *Lifting pictures* (§4, and §8's embedding). The picture, `L(q)` and `Aff(q)`, the lifting system,
  the polynomial section, two open conditions meeting; lifted pictures in dimension `d`, one height
  at `d = 3` (`def:pencil-d-configuration`, `lem:pencil-d-condition-linear` with the map σ,
  `lem:pencil-d-config-realization`, the point and panel readings `lem:pencil-config-point-join-rank`,
  the collineation and scale-shift lemmas); the general lifted picture's rank
  (`def:pencil-d-lifted-rank`, `lem:pencil-d-lifted-rank-three`, pictures of least `dim L(q)`, one
  witness, `lem:pencil-lifted-lose-nothing`); the lifting planes and the lower bound; the flat split,
  the flat rank and its corollary; the upper bound (`lem:pencil-jj-chart`, `thm:pencil-jj-equality`);
  equal deficiencies (`cor:pencil-d-jj-flat`, `rem:pencil-d-flat-class`); `ex:pencil-theta`; a lower
  dimension (`def:pencil-d-embedding` to `lem:pencil-d-lifted-rank-distinct`).
- *The reduction* (§5). `thm:pencil-reduction` restated; the loop, two bodies, the cut edge (with
  `lem:pencil-d-projective-transport` and `lem:pencil-d-cut-reposition`) and parallel edges, in
  dimension `d`; `thm:pencil-d-realization-theorem`, `lem:pencil-d-distinct-statement`. The Lean is
  one development here already: the `d = 3` reduction runs in dimension `d`.
- *The induction on lifted pictures* (§6, and §8's other two places). (a) The hypotheses,
  restriction, the cut vertex, the chain of bridges. (b) The contraction: the two standing lemmas,
  the curve and `M(t)` (absorbing the weighted system), the kernel lemmas with
  `lem:pencil-contract-additive-kernel` as the step's node, the degenerate and magnified ranks, the
  theorem and its planar-rigid corollary. (c) Long chains: the joins (`lem:pencil-join-flat` at
  `d = 3`, openness, `lem:pencil-ear-hinge-span`), closed polygons (`lem:pencil-d-polygons` and its
  four helpers; the explicit `d = 3` polygons under Q1 no), the cycle, the long chain. (d) Short
  chains: a new node for the step both chain theorems share (slice 7 F7), the two stars, the
  insertion, the kernel curve, stars-four, the ear data, four bodies; a new definition of the
  differences `h_b − h_a` (F6), glued ends, planes meet, stars-three, three bodies; under Q2 no the
  `d = 3` pairing proof beside it. (e) `d = 3` only: the tetrahedron and the one- and two-body
  chains (`sec:main-component-orbit`). (f) Some step always applies: chains, the reductions as rows
  of the table (`def:pencil-step-applies`, the usable chains merged into it), the degree-two count,
  the additive rigid sets (`lem:pencil-d-maximal-rigid-core`, `-core-positive-deficiency`,
  `-chain-core`), theorem S and the coverage at `d = 3`, then the chain count,
  `thm:pencil-d-chain-or-core` and the coverage in dimension `d`. The partition lemmas are in the
  deficiency chapter (Q4) or a section just before (f).
- *Nondegenerate realizations* (§7, and §8's lifts). `K_{2,3}`
  (`lem:pencil-lifted-two-hubs-obstruction`, `rem:pencil-lifted-flatness`); separated planes and
  the hub normals; the two parametrizations (`lem:pencil-generic-steer`, `lem:pencil-d-steer`); the
  good ear (`lem:pencil-d-good-ear`, absorbing `lem:pencil-rigid-good-ear`); the lifts (definition,
  realization, rank, one witness, transfer); the cases (two bodies and the triangle, a cut edge, a
  pendant body, a pendant triangle, no planar-rigid set, the ear with `lem:pencil-d-ear-extend` and
  `-ear-free`); `thm:pencil-d-generic`, the `d = 3` route without lifts, `cor:pencil-d-claims`.
- *Every dimension* (§8) needs no section of its own: its three places fall in the sections above.
  `d = 3` alone, under every answer: the polarity, the two readings of a lifted picture, the
  tetrahedron and the pairing, the one- and two-body chains, theorem S and the coverage at `d = 3`.

**Decisions for the PI.** Lean prices are slice 8's, not re-derived.

- **Q1** (S7, with S13 to S15). *Is a `d = 3` result that its every-dimension node covers told once,
  as that node's case?* Yes: 26 `d = 3` environments merge into their twins and
  `lem:pencil-chain-span-certificates` drops. Lean: S7 about 960 lines (1,270 if the `d = 3`
  helper nodes' pins go), S13 about 15, S14 about 75, S15 about 10 each, so about 1,070 to 1,380.
  Two merges need no Lean change (the flat rank is already the case; the restriction in dimension
  `d` is built from the `d = 3` one). Sixteen (ten results: the cut vertex, the bridges, the
  contraction and its corollary, equal deficiencies, the magnified rank, the lifting lemma, the
  realization of a lifted picture, the cut repositioning, the hinge in two pencils; and six
  definitions and bridges) carry both pins on one node, with a note where the `d = 3` Lean is a
  separate proof, or take a derivation slice 8 did not price. No: the 27 stay beside their twins.
- **Q2** (S8). *Is the three-body step at `d = 3` told as the every-dimension step, its range
  widened to `3 ≤ d ≤ 6`?* Yes: the `d = 3` step merges, `lem:pencil-plane-lines` and
  `lem:pencil-bilinear` drop, and with Q1 `lem:pencil-two-stars` and `lem:pencil-insertion` merge
  too. Lean about 320 lines (465 with helper pins), 1,750 to 2,270 with S7, and ten lines to widen
  the range. What goes is the formalized proof by the pairing of lines, the more geometric one at
  `d = 3`; the new chapter's §6 can keep it as prose. No: the five stay.
- **Q3.** *Does formalization plumbing leave the blueprint* (D3's last clause)? Yes: 25 rows drop,
  14 nodes (the ambient-set and edge-orientation lemmas `lem:pencil-picture-local` and
  `lem:pencil-rank-congr`, which carry 18 `\uses` edges; four helpers for chosen bodies, rescaling,
  edge labels and a two-edge ear; the bundled `thm:pencil-lifted-main-component`; the two openness
  lemmas of the ear data; `def:pencil-claims`; four whose only pin is dead, three of them with no
  user), two remarks and
  nine notes. No Lean change: the declarations stay, unpinned (`thm:pencil-lifted-closed-ear`'s 109
  lines could go too, S16). No: they stay, the notes and helpers beside their users.
- **Q4.** *Do the partition lemmas move to the deficiency chapter*, as `lem:deficiency-stable` did?
  Yes: the eight lemmas and the note of `sec:main-component-sparse`, the four deficiency lemmas of
  `sec:pencil-d-deficiency` and `lem:pencil-contraction-deficiency`; with them
  `lem:screw-embedding-rank` to the body-hinge chapter, the Maxwell–Cremona and Whiteley's-count
  remarks to the new chapter's §9, which tells both, and the cycles of `sec:pencil-cycle` to a
  closing section of examples (18 rows). No Lean change. No: they stay, as a section before (f).
- **Q5.** *Are nodes with dead pins kept as exposition?* 27 environments carry 44 dead pins (of
  437), nine of them no live one. The table drops four of the nine (Q3), merges one, moves one and
  keeps three: the flat split (the argument, not the formal route), the lifting lemma in dimension
  `d` (5 of 5 pins dead) and the `K_{2,3}` obstruction. The dead parts of `lem:pencil-d-two-stars`,
  `-polygon-collapse` and `-lift-realization` (S9, S10, S16) are restated or dropped with their
  sentences; S16's transport half is about 55 Lean lines. The alternative: the dead Lean goes too.
- **Q6.** *Two new nodes* (slice 7 F6, F7): the differences `h_b − h_a` as a definition before glued
  ends and planes meet, which removes a forward edge; and the step both chain theorems share
  (`Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base`, pinned nowhere today), which absorbs a
  note. No Lean change. With them, S11 and S12 as slice 8 put them.

**Not checked.**

- Proofs, beyond their first lines and the paragraphs comparing the two dimensions (except slice
  7's four sections): a twin "by statement" compares statements and the source's own comparison.
- Whether the sixteen unpriced `d = 3` results of Q1 are the `m = 1` cases of their twins in the
  Lean, and what a derivation of each would save.
- What `blueprint-deps.py` would report after the merges and drops (an edge through a pin that
  leaves the blueprint may show as missing); which pin of a partly dead node is the dead one,
  beyond slices 7 and 8.
- The new chapter beyond its citing sentences: "not cited" does not mean "not told".
- Whether the deficiency chapter can take the partition lemmas without forward references (Q4).

## The table

<!-- generated by slice9_node_table.py table; edit slice9-judgments.md, not below -->

Columns: **#** in the chapter; **kind** (def, lem, thm, cor, prop, rem, ex, fml); **pins** the number of `\lean` names, with `d` the dead ones; **u** the environments that `\uses` it, **c** the other places that `\cref` it (both outside the new chapter; the lists are in `slice9-node-table-raw.md`); **new chapter** the places of `pencil-theorem.tex` that name it, `section:label` with the prefix `pencil-theorem-` dropped and `prose` for text outside its environments, then the judgment of how it is told; **twin** the node of the other dimension and whether this one is its special case (or the reverse); **fate** the proposal, `Q1?a:b` meaning a if the PI answers Q1 yes and b if not (`Q12`: both Q1 and Q2 yes).

### `pencil.tex`


#### `sec:pencil-through-point`: Extensors through a point

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `def:extensor-through-point` | def | Extensor through a point | 1 | 8 | 0 | not cited; §1 says it in words | `def:extensor-through-flat` at a one-dimensional subspace (`lem:extensor-through-flat-point`; by statement) | `Q1?merge:keep` | Q1 yes: one definition, "passes through a subspace", with the point as its case and both pins |

#### `sec:pencil-realization`: Pencil realizations

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | `def:pencil-panel-realization` | def | Pencil realization | 1 | 6 | 5 | 1:prose, 4:lem:pencil-lifted-lose-nothing; §1 defines it in words | `def:pencil-d-realization`, equivalent at d = 3 by `lem:pencil-d-agrees-three` (pinned) | `restate` | the pinned d = 3 theorem's form, so it stays under every answer; in points and panels (§5.1), not a "per-body nonzero homogeneous point" added to a hinge-coplanar realization |

#### `sec:pencil-duality`: The polarity and self-duality

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | `lem:pencil-transport-through-to-in` | lem | Passing through a point transports to lying in a panel | 1 | 1 | 0 | not cited | – (the polarity is d = 3 only, `rem:pencil-d-point-type`) | `merge` | into `lem:pencil-self-dual` with its converse: the two halves of one proof |
| 4 | `lem:pencil-transport-in-to-through` | lem | Lying in a panel transports to passing through a point | 1 | 1 | 0 | not cited | – | `merge` | into `lem:pencil-self-dual`, as its converse |
| 5 | `lem:pencil-self-dual` | lem | Self-duality of pencil realizations | 1 | 2 | 2 | 1:prose, 9:prose; §1 the two forms of (b); §9 "not found stated" | – (no polarity of hinges for d ≥ 4) | `keep` | the bridge between the two forms of claims (b) and (c); d = 3 under every answer |

#### `sec:pencil-cycle`: Pencil cycles: degree-two concurrency is automatic

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 6 | `lem:coplanar-hinges-concurrent` | lem | Two coplanar hinges share a concurrency point | 1 (1d) | 1 | 2 | 1:prose; §1: two lines in a plane meet | – | `drop` | dead pin; a classical fact, one sentence of the cycle lemma's proof |
| 7 | `lem:cycle-pencil-realization` | lem | Pencil realization of a cycle | 1 (1d) | 1 | 0 | 3:prose; §3 the triangle and the 4-cycle | – | `move` | dead pin; an example off the main line (§2 finding 6): to a closing section of examples |
| 8 | `lem:cycle-coplanar-realization` | lem | Coplanar realization of a cycle | 1 (1d) | 0 | 0 | not cited | – | `drop` | dead pin, no user: the lemma above without its points |

#### `sec:pencil-extension`: The two-pencil extension step

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 9 | `lem:two-pencil-extension` | lem | Two-pencil extension hinge | 1 (1d) | 1 | 0 | not cited | – | `merge` | dead pin; the forward half of `lem:two-pencil-extension-iff`, which survives |
| 10 | `lem:two-pencil-extension-iff` | lem | Two-pencil extension biconditional | 2 (1d) | 3 | 7 | 3:rlem:cross-incidences, 4:lem:pencil-lifted-lose-nothing; §3 rlem:cross-incidences, argued in full | `lem:pencil-d-two-pencil-extension` (2) at d = 3 (by statement; that node's d = 3 paragraph) | `Q1?merge:keep` | main pin dead: the formal reduction at d = 3 runs in dimension d. Q1 yes: the cross-incidences become the d lemma's d = 3 reading |

#### `sec:pencil-reduction`: Reduction on all spanning multigraphs

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 11 | `def:pencil-rank-hypothesis` | def | Pencil realization at the deficiency rank | 1 | 4 | 3 | not cited | `def:pencil-d-rank-hypothesis`, equivalent at d = 3 by `lem:pencil-d-rank-agrees-three` | `Q1?merge:keep` | Q1 yes: the d definition with the point form as its d = 3 reading (both pins); "the target ... restricted to the pencil condition" goes |
| 12 | `thm:pencil-reduction` | thm | Reduction on all spanning multigraphs | 1 | 1 | 6 | 9:prose; §5 rthm:reduction states the reduction; §9 names it | – (dimension-free; `thm:pencil-d-realization-theorem` applies it) | `restate` | "a property closed under five cases" is the formalization's induction principle (§2 finding 5): say what it reduces, case by case |
| 13 | `lem:pencil-cut-nondegeneracy` | lem | Existence of a repositioning automorphism | 3 (2d) | 2 | 2 | 5:rlem:move; §5 rlem:move, argued in full | `lem:pencil-d-cut-reposition` is its polar at d = 3 (by statement; that node's paragraph) | `Q1?merge:restate` | 2 of 3 pins dead; stated through a contragredient pair and pt_1(u): "a projective map moves one side so that both cross-incidences hold". Q1 yes: into the d lemma |
| 14 | `lem:pencil-contraction-deficiency` | lem | Deficiency is unchanged by contracting a proper rigid subgraph | 1 | 6 | 2 | 2:prose, 5:rthm:reduction; §2, §5 stated | shared (used at every D) | `move` | the deficiency alone: to `deficiency.tex` beside `lem:contract-deficiency-conservation` (Q4); "without assuming G minimal" is history |

#### `sec:pencil-nondegenerate`: Nondegenerate realizations and the conditioned pair

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 15 | `def:pencil-nondegenerate` | def | Nondegenerate pencil realization, feasibility | 5 | 15 | 7 | 1:prose, 7:prose, 9:prose; §1, §7 in words | `def:pencil-d-nondegenerate`, equivalent at d = 3 under the polarity by `lem:pencil-d-nondegenerate-three` | `restate` | claim (c)'s point form, kept under every answer; "pencil hub", "closed hub-neighbourhood" and "nondegeneracy-feasible" written out (§5.2) |
| 16 | `pencil.tex:686` | fml | – | 0 | 0 | 0 | – | – | `drop` | pin order only |
| 17 | `def:pencil-nondeg-realization` | def | Generic pencil realization | 1 | 2 | 1 | 9:prose; §9 dictionary only | the last sentence of `def:pencil-d-nondegenerate` | `merge` | into `def:pencil-nondegenerate` as its last sentence, as the d definition has it; "generic" goes (§5.1) |
| 18 | `def:pencil-distinct-realization` | def | Adjacent-distinct pencil realization | 1 | 2 | 2 | 9:prose; §9 dictionary only | `def:pencil-d-distinct-realization`, equivalent at d = 3 by `lem:pencil-d-rank-agrees-three` | `Q1?merge:restate` | "adjacent-distinct" written out (§5.2). Q1 yes: into the d definition |
| 19 | `def:pencil-claims` | def | The conditioned pair | 1 | 0 | 2 | 1:thm:pencil-realization-theorem, 1:pencil-theorem.tex:205, 9:prose; §1 the theorem's pin; §9 dictionary | – (`cor:pencil-d-claims` states the three claims in dimension d) | `drop` | "the conditioned pair" is the Lean's conjunction (§5.2 drops it); the theorem states the three claims, and `PencilClaims` stays as its pin's type |
| 20 | `fmlnote:pencil-claims` | fml | – | 0 | 0 | 0 | – | – | `merge` | into the Lean note of `thm:pencil-realization-theorem` (the deficiency at d, the realizations at k = 2) |

### `main-component.tex`


#### `sec:main-component-carrier`: Planar pictures, the lifting space, and the main component

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `def:pencil-admissible-picture` | def | Admissible planar picture | 2 | 24 | 4 | 4:prose, 4:lem:pencil-lifted-lose-nothing; §4 defined | shared | `keep` | dimension-free |
| 2 | `def:pencil-lifting-space` | def | The lifting space | 2 | 36 | 7 | 4:prose, 4:lem:pencil-lifted-lose-nothing; §4 defined | shared | `keep` | dimension-free, with `Aff(q)` |
| 3 | `lem:pencil-lifting-space-affine` | lem | The lifting space contains the affine heights | 3 (1d) | 3 | 3 | 4:prose; §4 with its reason | shared | `keep` | one pin dead |
| 4 | `fmlnote:pencil-lifting-space` | fml | – | 0 | 0 | 1 | – | – | `merge` | into one note on the ambient sets of bodies and edge labels at the head of the rebuilt chapter (§5.2 keeps them out of the new chapter) |
| 5 | `lem:pencil-picture-local` | lem | Admissibility and the lifting space read only the bodies of the graph | 2 | 7 | 0 | not cited | shared | `drop` | plumbing of the ambient body set; its 7 users lose a `\uses` edge |
| 6 | `def:pencil-configuration` | def | Configurations and their planes | 3 | 11 | 6 | not cited; §4 "lifted picture" | `def:pencil-d-configuration` at one height (by statement; `thm:pencil-flat-rank`'s proof says so) | `Q1?merge:restate` | "configuration" is "lifted picture" (§5.2); the plane normal from chosen bodies a_v, b_v, c_v is the Lean's device. Q1 yes: into the d definition |
| 7 | `lem:pencil-selector-plane-contains-nbhd` | lem | The plane through three points of a closed neighbourhood contains all of it | 1 | 2 | 0 | not cited | – | `drop` | plumbing of the chosen bodies: a sentence of `lem:pencil-condition-linear`'s proof |
| 8 | `def:pencil-lifted-rank` | def | The general configuration attains | 1 | 25 | 7 | 4:prose, 9:prose; §4 "the general lifted picture has rank r"; §9 dictionary | `def:pencil-d-lifted-rank`, equivalent at d = 3 by `lem:pencil-d-lifted-rank-three` (pinned; slice 7 F1 derives through it) | `Q1?merge:restate` | "the general configuration attains" (§5.2); the panel-normal reading said once (§5.17 P5). Q1 yes: into the d definition |
| 9 | `lem:pencil-config-point-join-rank` | lem | The rank of a configuration is the rank of the joins of its points | 3 (1d) | 5 | 6 | 4:lem:pencil-lifted-lose-nothing, 4:prose, 8:prose, 9:prose; §4, §8, §9: the two readings agree | – (d = 3 polarity; in dimension d the hinge is the complement of the join by definition) | `keep` | the bridge from the lifted points to the panel reading the Lean computes; one pin dead |
| 10 | `fmlnote:pencil-config-point-join-rank` | fml | – | 0 | 0 | 0 | – | – | `merge` | into the ambient note (labels that are not edges) |
| 11 | `lem:pencil-config-distinct-realization` | lem | A configuration over an admissible picture is a pencil realization | 1 | 1 | 1 | 4:rlem:lifting, 4:lem:pencil-lifted-lose-nothing; §4 rlem:lifting, argued in full | `lem:pencil-d-config-realization`, read at d = 3 through `lem:pencil-d-agrees-three` and the polarity (by statement) | `Q1?merge:keep` | Q1 yes: into the d lemma, the point form its d = 3 reading (both pins) |
| 12 | `lem:pencil-condition-linear` | lem | Coplanarity is linear in the heights | 2 (1d) | 3 | 7 | 4:rlem:lifting, 4:lem:pencil-lifted-lose-nothing; §4 rlem:lifting, argued in full | `lem:pencil-d-condition-linear` is it at d = 3 (by statement; that node's paragraph) | `Q1?merge:keep` | one pin dead; the d twin's five pins are all dead, so this is the live one. Q1 yes: one lemma in dimension d |
| 13 | `lem:pencil-rank-collineation` | lem | A collineation of the normals preserves the rank | 1 | 2 | 0 | not cited | `lem:pencil-d-rank-collineation` at k = 2 (slice 8 F15, compiled; S15) | `Q1?merge:keep` | Q1 yes: the case, as its docstring says; about 10 Lean lines |
| 14 | `lem:pencil-rank-scale-shift` | lem | Scaling and affine shifts of the heights preserve the rank | 1 | 1 | 2 | 4:prose; §4 a collineation of space | `lem:pencil-d-rank-scale-shift` at m = 1, T = t id (slice 8 F15, compiled; S15) | `Q1?merge:keep` | Q1 yes: the case; about 10 Lean lines |
| 15 | `def:pencil-lifting-system` | def | The lifting system | 3 | 5 | 6 | not cited; §4 the linear equations in q | shared | `keep` | dimension-free; the d proofs take one solution per height |
| 16 | `main-component.tex:636` | fml | – | 0 | 0 | 0 | – | – | `merge` | pin order and the ambient set: into the ambient note |
| 17 | `lem:pencil-polynomial-section` | lem | A polynomial section of the kernel | 1 | 7 | 2 | 4:prose, 6:prose; §4, §6 (Cramer's rule) | shared | `keep` | linear algebra for the one-witness and contraction steps |
| 18 | `def:pencil-min-lifting-picture` | def | Main pictures | 1 | 10 | 2 | 9:prose; §9 dictionary only | shared | `restate` | ℓ_0 and U are symbols §5.1 drops: "a picture at which dim L(q) is least" |
| 19 | `rem:pencil-lifted-main-component` | rem | The geometry of the main component | 0 | 0 | 5 | not cited | – | `drop` | the main component is never formed (§5.2); its sentence on "general" moves to the lifting definitions; 5 places cite it |
| 20 | `lem:pencil-lifted-one-witness` | lem | One attaining configuration forces the general one | 1 | 11 | 7 | 4:rlem:one-witness; §4 rlem:one-witness, sketched | `lem:pencil-d-lifted-one-witness` at m = 1 (slice 8 F9, compiled; S14) | `Q1?merge:keep` | Q1 yes: the case; about 75 Lean lines, the theorem moving after `Grade/Witness.lean` |
| 21 | `def:pencil-weighted-lifting-system` | def | The lifting system with weights | 1 | 1 | 0 | not cited | shared | `merge` | into `def:pencil-contract-lifting-system`, its only user |
| 22 | `lem:pencil-lifted-main-picture-open` | lem | The main pictures are nonempty and Zariski-open | 3 | 19 | 2 | not cited | shared | `restate` | general pictures are pictures of least dim L(q); the label and title say "main picture"; 19 users |
| 23 | `fmlnote:pencil-lifted-main-picture-open` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence: the Lean assumes two consequences of the hypotheses |
| 24 | `lem:pencil-lifted-fibre-intersection` | lem | Two open conditions on a fibre meet | 1 | 25 | 7 | 6:prose, 6:rthm:long-chain, 7:prose, 8:prose; §6, §7, §8: two open conditions meet | shared | `keep` | general position on a linear space; 25 users |
| 25 | `thm:pencil-lifted-main-component` | thm | The main component | 3 | 1 | 0 | not cited | – | `drop` | three lemmas bundled, each claim pinned on its own lemma; "main component" is dropped (§5.2) |
| 26 | `main-component.tex:890` | fml | – | 0 | 0 | 0 | – | – | `drop` | goes with its theorem |
| 27 | `ex:pencil-theta` | ex | The theta graph with paths of lengths two, two and three | 0 | 0 | 1 | 4:prose; §4, the fold argued (slice 6) | – (its last paragraph is in dimension four) | `keep` | the one worked example |
| 28 | `rem:pencil-maxwell-cremona` | rem | Scenes of the closed neighbourhoods and the Maxwell--Cremona correspondence | 0 | 0 | 0 | 9:prose; §9 tells it | – | `move` | side material (§2 finding 6) that the new chapter's §9 already tells: there, not here |

#### `sec:main-component-flat`: The flat rank

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 29 | `def:pencil-lifting-planes` | def | The lifting planes | 1 | 6 | 1 | 4:prose; §4 defined | shared | `keep` | dimension-free |
| 30 | `lem:pencil-lifting-planes-dim` | lem | The lifting planes and the lifting space | 1 | 4 | 6 | 4:prose; §4 stated | shared | `keep` | dimension-free |
| 31 | `fmlnote:pencil-lifting-planes` | fml | – | 0 | 0 | 0 | – | – | `merge` | into the ambient note |
| 32 | `lem:pencil-lifting-planes-motions` | lem | The lifting planes are the motions of a plane framework | 2 | 4 | 8 | 4:prose, 9:prose; §4, §9 | shared | `keep` | the plane framework of the picture |
| 33 | `lem:pencil-lifting-space-deficiency` | lem | The flat lower bound on the lifting space | 1 | 11 | 4 | 4:rlem:lower-bound; §4 rlem:lower-bound, argued in full | shared | `keep` | dimension-free |
| 34 | `thm:pencil-flat-rank` | thm | The flat rank | 3 (2d) | 1 | 3 | 4:rthm:flat-rank, 9:prose; §4 rthm:flat-rank, argued in full by the flat split | `thm:pencil-d-flat-rank` at one height, already in proof and Lean (slice 8 F6) | `Q1?merge:keep` | Q1 yes: into the d theorem with no Lean change; 2 of 3 pins dead |
| 35 | `cor:pencil-flat-lifted-rank` | cor | When the flat configuration has the deficiency rank | 2 (1d) | 2 | 2 | not cited | `cor:pencil-d-flat-lifted-rank` at m = 1 (slice 8 F7, compiled; S13) | `Q1?merge:keep` | Q1 yes: the case, about 15 Lean lines with its sibling; one pin dead |
| 36 | `cor:pencil-flat-lifted` | cor | The general configuration when the lifting space has dimension three | 1 (1d) | 0 | 0 | not cited | – (slice 8 F7: no twin) | `drop` | dead pin, no user: the case dim L(q) = 3 of `cor:pencil-flat-lifted-rank` |

#### `sec:main-component-jj`: The dimension of the lifting space

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 37 | `lem:pencil-jj-rescale` | lem | Rescaling the panel normals | 3 | 1 | 2 | 4:prose; §4 one clause | – | `drop` | plumbing (a multiple of a normal gives the same panel): a clause of `lem:pencil-jj-chart`'s proof |
| 38 | `lem:pencil-jj-chart` | lem | The planar case of KT Theorem 5.6, in the chart | 1 | 1 | 3 | 4:prose; §4 the upper bound | shared | `restate` | "in the chart" is the formalization's: at a general picture the plane framework has the rank of KT Theorem 5.6 at d = 2 |
| 39 | `fmlnote:pencil-jj-embed-edges` | fml | – | 0 | 0 | 0 | – | – | `merge` | into the ambient note (spare edge labels) |
| 40 | `lem:pencil-jj-embed-edges` | lem | Relabelling the edges keeps the lifting spaces and the pictures | 3 | 1 | 1 | not cited | – | `drop` | plumbing of edge labels |
| 41 | `main-component.tex:1509` | fml | – | 0 | 0 | 0 | – | – | `drop` | pin order only |
| 42 | `thm:pencil-jj-equality` | thm | The dimension of the lifting space | 3 | 8 | 11 | 4:rthm:lifting-dim; §4 rthm:lifting-dim, the upper bound sketched | shared | `keep` | dim L(q) = 3 + def_2(G) |
| 43 | `rem:pencil-jj-count` | rem | A second derivation over the reals, by Whiteley's count | 0 | 0 | 0 | 9:prose; §9 tells it | – | `move` | a second derivation over the reals, with no Lean: to the new chapter's §9, which already tells it |
| 44 | `cor:pencil-jj-flat` | cor | The general configuration attains when the two deficiencies agree | 1 | 2 | 8 | 4:prose, 6:prose; §4, §6 the first row | `cor:pencil-d-jj-flat` with def_d for def_3 (by statement; Lean separate, not priced) | `Q1?merge:keep` | Q1 yes: the case d = 3 |

#### `sec:main-component-cut`: Cut vertices and bridges

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 45 | `def:pencil-lifted-hypotheses` | def | The standing hypotheses | 3 | 37 | 5 | 9:prose; §4 written out in Proposition B; §9 dictionary | shared | `restate` | "the standing hypotheses" (§5.2): simple, connected, every body of degree at least two, under its pin's name |
| 46 | `lem:pencil-lifting-restrict` | lem | Heights restrict to a subgraph | 3 | 12 | 2 | 6:prose; §6 | `lem:pencil-d-lifting-restrict` is built from it height by height (the reverse) | `Q1?merge:keep` | Q1 yes: one lemma for d − 2 heights; part (3) is polynomial plumbing |
| 47 | `lem:pencil-rank-congr` | lem | The rank reads only the bodies of the graph | 1 | 11 | 1 | not cited | shared | `drop` | plumbing: the rank reads only the bodies of G, not the orientation of an edge; 11 users lose an edge |
| 48 | `lem:pencil-cut-fibre` | lem | The heights at a cut vertex | 1 | 2 | 1 | 6:rthm:cut-vertex; §6 rthm:cut-vertex | shared | `keep` | dimension-free (`thm:pencil-d-cut` uses it) |
| 49 | `thm:pencil-lifted-cut` | thm | A cut vertex | 1 | 2 | 5 | 6:rthm:cut-vertex; §6 rthm:cut-vertex, argued in full | `thm:pencil-d-cut` is it at d = 3 (by statement; that node's paragraph; Lean separate, not priced) | `Q1?merge:keep` | Q1 yes: the case; its pin rides on the d node with a note, or takes a derivation (unpriced) |
| 50 | `lem:pencil-bridge-fibre` | lem | The heights along a chain of bridges | 1 | 2 | 1 | 6:prose; §6 | shared | `keep` | dimension-free |
| 51 | `main-component.tex:1825` | fml | – | 0 | 0 | 0 | – | – | `drop` | the path encoding (`pathVertex`) |
| 52 | `thm:pencil-lifted-bridge` | thm | A chain of bridges | 2 | 2 | 3 | 6:prose; §6 | `thm:pencil-d-bridge` is it at d = 3 (by statement; Lean separate, not priced) | `Q1?merge:keep` | as the cut vertex |

#### `sec:main-component-contract`: Contraction at an additive core

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 53 | `lem:pencil-contract-standing-rigid` | lem | A rigid core satisfies the standing hypotheses | 1 | 6 | 1 | 6:prose; §6 | shared | `keep` | used at every d |
| 54 | `lem:pencil-contract-standing` | lem | The contraction satisfies the standing hypotheses | 1 | 5 | 0 | 6:prose; §6 | shared | `keep` | used at every d |
| 55 | `def:pencil-contract-lifting-system` | def | The contraction curve and the rescaled lifting system | 3 | 6 | 3 | 6:prose; §6 the curve and M(t) | shared | `keep` | absorbs the weighted lifting system |
| 56 | `lem:pencil-contract-lifting-kernel` | lem | The rescaled system off the end of the curve | 2 | 3 | 0 | 6:prose; §6 | shared | `keep` | – |
| 57 | `lem:pencil-contract-kernel-bound` | lem | The kernel at the end of the curve, through the core heights | 2 | 3 | 2 | 6:prose; §6 (its middle term left out, slice 7 F12) | shared | `keep` | – |
| 58 | `lem:pencil-contract-limit` | lem | The rescaled system at the end of the curve | 1 | 2 | 1 | 6:prose; §6 | shared | `keep` | – |
| 59 | `lem:pencil-contract-degenerate-rank` | lem | The surviving rows near the collapsed placement | 1 | 2 | 2 | 6:prose; §6 | shared (the d proof applies it to the normals b') | `restate` | the one node of the contraction in panel normals (slice 7 F13): state it with every body of W at the point of r |
| 60 | `lem:pencil-contract-magnified-rank` | lem | The rank of the core along the curve | 1 | 1 | 2 | 6:prose; §6 the homothety | `lem:pencil-d-contract-magnified-rank` at one height (by statement; Lean separate, not priced) | `Q1?merge:keep` | Q1 yes: the case |
| 61 | `thm:pencil-lifted-contract-additive` | thm | Contraction at an additive core | 1 | 2 | 4 | 6:rthm:contraction; §6 rthm:contraction, outlined | `thm:pencil-d-contract-additive` follows its proof with d − 2 heights (by statement; Lean separate, not priced) | `Q1?merge:restate` | S11: connectivity and degree two follow from two-edge-connectivity at two or more bodies (Lean change unchecked). Q1 yes: the case |
| 62 | `main-component.tex:2342` | fml | – | 0 | 0 | 0 | – | – | `drop` | says the Lean proves the kernel step by `lem:pencil-contract-additive-kernel`; in one order that lemma is the step's node |
| 63 | `cor:pencil-lifted-contract-rigid` | cor | Contraction at a core of planar deficiency zero | 1 | 1 | 4 | 6:prose; §6 | `cor:pencil-d-contract-rigid` is it at d = 3 (by statement; Lean separate, not priced) | `Q1?merge:keep` | Q1 yes: the case |

#### `sec:main-component-chain`: Ears and cycles

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 64 | `def:open-ear` | def | Open ears | 1 | 9 | 4 | 6:prose, 9:prose; §6 "a chain on V_1"; §9 dictionary | shared | `restate` | "ear" is not used (§5.2): a path on V_1, which `def:pencil-lifted-chain` restricts to interior bodies of degree two |
| 65 | `lem:pencil-three-points` | lem | Three points impose nothing | 1 | 4 | 2 | 6:prose; §6 | shared | `keep` | – |
| 66 | `lem:pencil-ear-fibre` | lem | The heights of an open ear | 2 | 7 | 1 | 6:rthm:long-chain; §6 rthm:long-chain | shared | `keep` | – |
| 67 | `lem:pencil-join-flat` | lem | Joins in flat coordinates | 4 | 10 | 4 | 9:prose; §9 one sentence | – (d = 3 coordinates; dimension d reads joins by minors) | `keep` | keeps users under every answer (the pairing, the one- and two-body steps); loses 1 of 4 pins under Q1 if helper pins go (slice 8 F12) |
| 68 | `lem:pencil-join-independence-open` | lem | Independence of joins is an open condition | 2 | 2 | 1 | not cited | `lem:pencil-d-join-independence-open` is it at d = 3 (by statement) | `Q1?merge:keep` | Q1 yes: its Lean goes if helper pins go (2 of 2; slice 8 F12) |
| 69 | `lem:pencil-chain-span-certificates` | lem | Four closed polygons with independent joins | 4 | 2 | 7 | 6:rlem:polygons; §6 rlem:polygons, argued by hand | `lem:pencil-d-polygons` builds such polygons over fields with four elements; these are explicit, over every field | `Q1?drop:keep` | Q1 yes: no user left but the new chapter's (slice 7 F3), and its Lean goes if helper pins go (4 of 4); the explicit polygons can stay as prose in §6 |
| 70 | `main-component.tex:2606` | fml | – | 0 | 0 | 0 | – | – | `drop` | pin order only |
| 71 | `lem:pencil-ear-hinge-span` | lem | Independent joins span the hinges | 2 (1d) | 3 | 1 | 9:prose; §9 one sentence | – (dimension d reads the hinges as complements by definition) | `keep` | `thm:pencil-lifted-open-ear-one` keeps it under every answer; one pin dead |
| 72 | `thm:pencil-lifted-cycle` | thm | A cycle | 1 | 2 | 7 | 6:prose; §6 sketched | `thm:pencil-d-cycle` at m = 1 (slice 7 F1, compiled; S7) | `Q1?merge:keep` | Q1 yes: the case; S7's Lean, about 960 net lines with the long and four-body steps |
| 73 | `thm:pencil-lifted-open-ear` | thm | An open ear with at least five interior bodies | 1 | 1 | 8 | 6:rthm:long-chain; §6 rthm:long-chain, argued in full | `thm:pencil-d-open-ear-long` at m = 1 (slice 7 F1, compiled; S7) | `Q1?merge:keep` | as the cycle |
| 74 | `thm:pencil-lifted-closed-ear` | thm | A closed ear | 1 (1d) | 0 | 0 | not cited | – | `drop` | dead pin, no user (slice 8 F16; S16): a cut vertex and a cycle |
| 75 | `rem:pencil-lifted-ear-class` | rem | Graphs built from a cycle by ears | 0 | 0 | 0 | not cited | – | `drop` | a special case of the coverage, as it says |

#### `sec:main-component-short`: Open ears with three or four interior bodies

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 76 | `def:pencil-line-pairing` | def | The pairing of lines | 1 | 3 | 0 | not cited | – (d = 3: two lines pair to zero exactly when they meet) | `keep` | the tetrahedron's proof keeps it under every answer (slice 7 F3) |
| 77 | `lem:pencil-line-pairing-join` | lem | The pairing of two joins | 1 | 2 | 0 | not cited | – | `keep` | as the pairing |
| 78 | `lem:pencil-tetrahedron` | lem | The joins of four independent points | 2 | 4 | 5 | 6:prose; §6 | – (stars-four takes its place in dimension d) | `keep` | the one- and two-body steps keep it under every answer (slice 7 F3) |
| 79 | `lem:pencil-two-stars` | lem | The lines through two points | 3 | 3 | 2 | 6:prose; §6 the hyperplane of the two stars | `lem:pencil-d-two-stars` (1) at d = 3, with the pairing reading (by statement) | `Q12?merge:keep` | Q2 yes: 2 of 3 pins lose their Lean (slice 8 F13); with Q1 too no user is left: into the d lemma |
| 80 | `lem:pencil-plane-lines` | lem | The lines of a plane | 3 | 2 | 0 | not cited | – | `Q2?drop:keep` | the d = 3 pairing proof of the three-body step; Q2 yes: 3 of 3 pins lose their Lean (slice 8 F13) |
| 81 | `lem:pencil-bilinear` | lem | Lines joining two planes | 2 | 1 | 3 | 6:prose; §6 | – (dimension d: stars-three, glued ends, planes meet) | `Q2?drop:keep` | as the plane lines (2 of 2 pins); the argument can stay as prose in §6 |
| 82 | `lem:pencil-insertion` | lem | Putting a body back next to a neighbour | 1 | 3 | 3 | 6:prose; §6 | `lem:pencil-d-insertion` runs this proof as it stands, plus the choice of x (by statement) | `Q12?merge:keep` | with Q1 and Q2 its Lean goes (slice 8 F14) |
| 83 | `def:pencil-ear-data` | def | The ear data over fixed base data | 3 | 6 | 3 | 6:prose; §6 described | `def:pencil-d-ear-data` at one height, h_a for σ_a (by statement) | `restate` | the two-body step keeps it under every answer; "every body" is the ambient set (slice 7 F9 at d = 3 too) |
| 84 | `lem:pencil-ear-data` | lem | An open ear over fixed base data | 3 | 4 | 0 | not cited | `lem:pencil-d-ear-data` (1) at one height | `keep` | the two-body step keeps it under every answer |
| 85 | `lem:pencil-ear-data-picture` | lem | Pictures along the ear data | 1 | 4 | 1 | not cited | part of `lem:pencil-d-ear-data` (1) | `merge` | into `lem:pencil-ear-data`, as the d lemma has it |
| 86 | `lem:pencil-ear-data-open` | lem | Openness along a polynomial parametrization | 2 | 4 | 1 | not cited | `lem:pencil-d-ear-data-open` with K^4 (slice 7) | `drop` | plumbing, as its d twin (slice 7 F9) |
| 87 | `thm:pencil-lifted-open-ear-four` | thm | An open ear with four interior bodies | 1 | 1 | 8 | 6:prose; §6 sketched | `thm:pencil-d-open-ear-four` at m = 1, n = 0 (slice 7 F1, compiled; S7) | `Q1?merge:keep` | as the cycle; the tetrahedron route at d = 3 goes |
| 88 | `thm:pencil-lifted-open-ear-three` | thm | An open ear with three interior bodies | 1 | 1 | 7 | 6:prose; §6 sketched | `thm:pencil-d-open-ear-three` holds at d = 3 by stars-three (slice 7 F2, slice 8 F3, compiled; S8) | `Q2?merge:keep` | Q2 yes: the d step's range widens to 3 ≤ d ≤ 6 (+10 Lean lines) and the pairing proof is no longer the formal one |
| 89 | `rem:pencil-lifted-theta` | rem | $\theta$-graphs | 0 | 0 | 1 | 6:prose; §6 the theta graph walked to its row | – | `keep` | the worked example of the table |

#### `sec:main-component-orbit`: Open ears with one or two interior bodies at non-adjacent ends

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 90 | `lem:pencil-flag-genericity` | lem | The incidence functionals at the two ends are independent | 2 | 3 | 1 | 6:prose; §6 | – (d = 3 only: dimension d settles short chains by the count) | `keep` | d = 3 under every answer |
| 91 | `lem:pencil-one-ear-incidence` | lem | An incidence meets two open conditions | 1 | 1 | 1 | 6:prose; §6 | – | `keep` | d = 3 only |
| 92 | `lem:pencil-one-ear-base` | lem | The base configuration of a one-body ear | 1 | 2 | 1 | 6:prose; §6 | – | `keep` | d = 3 only |
| 93 | `thm:pencil-lifted-open-ear-one` | thm | An open ear with one interior body | 1 | 1 | 2 | 6:prose; §6 sketched | – | `keep` | d = 3 only |
| 94 | `lem:pencil-insertion-two` | lem | Putting the second body back between the two end planes | 1 | 1 | 1 | 6:prose; §6 | – | `keep` | d = 3 only |
| 95 | `thm:pencil-lifted-open-ear-two-orbit` | thm | An open ear with two interior bodies at non-adjacent ends | 1 | 1 | 5 | 6:prose; §6 sketched (the close reads' M1) | – | `keep` | d = 3 only |

#### `sec:main-component-sparse`: The deficiency of a sparse graph

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 96 | `lem:deficiency-singleton-bound` | lem | The singletons bound the partitions of a sparse graph | 2 | 9 | 3 | 6:prose; §6 the identity (slice 4) | shared (every D) | `move` | partitions of a sparse graph, the deficiency alone: to `deficiency.tex` (Q4) |
| 97 | `fmlnote:singleton-bound-split` | fml | – | 0 | 0 | 0 | – | – | `move` | with its node: a divergence (the Lean splits off one part) |
| 98 | `lem:deficiency-add-body` | lem | Adding one body | 3 | 10 | 1 | 6:prose; §6 | shared | `move` | as above (Q4) |
| 99 | `lem:deficiency-sparse` | lem | A set of nonpositive singleton value contains a set of deficiency zero | 2 | 7 | 1 | 6:prose, 7:prose, 8:prose; §6, §7, §8 | shared | `move` | as above (Q4) |
| 100 | `lem:deficiency-merge-rigid` | lem | Merging along a set of deficiency zero | 3 | 3 | 1 | 6:prose, 7:prose; §6, §7 | shared | `move` | as above (Q4) |
| 101 | `lem:deficiency-tight-rigid` | lem | A tight set is rigid | 1 | 3 | 2 | not cited | – | `move` | as above (Q4) |
| 102 | `lem:deficiency-additive-core` | lem | The planar deficiencies of a core and its contraction add up to at most that of the graph | 2 | 3 | 1 | 6:prose; §6 | shared | `move` | as above (Q4); "core" is no noun (§5.2) |
| 103 | `lem:deficiency-one-body-chain` | lem | The planar merged deficiency at a body of degree two | 1 | 1 | 0 | 6:prose; §6 | – | `move` | as above (Q4) |
| 104 | `lem:deficiency-two-body-chain` | lem | A non-adjacent pair with a small planar drop lies in a rigid set | 1 | 1 | 0 | 6:prose; §6 | – | `move` | as above (Q4) |

#### `sec:main-component-coverage`: The structural coverage

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 105 | `def:pencil-step-applies` | def | One step of the induction | 1 | 6 | 1 | §6 the table, not cited | – (the d coverage applies the steps directly) | `restate` | "G reduces to P" goes (§5.2): the table of cases, "some step applies" |
| 106 | `thm:pencil-step-induction` | thm | The induction on the number of bodies | 2 | 1 | 2 | 6:prose; §6 | – | `restate` | an induction over a property P: say what it proves |
| 107 | `def:pencil-lifted-chain` | def | Chains | 1 | 6 | 1 | not cited; §6 "a chain" | shared | `keep` | – |
| 108 | `lem:pencil-lifted-chain-exists` | lem | Every body of degree two lies on a chain | 1 | 4 | 0 | 6:prose; §6 | shared | `keep` | – |
| 109 | `lem:pencil-lifted-chain-standing` | lem | The standing hypotheses at the smaller graphs of a chain | 2 | 2 | 0 | 6:prose; §6 | shared | `keep` | – |
| 110 | `lem:pencil-lifted-cycle-reduces` | lem | A graph of degree two everywhere is a cycle | 1 | 2 | 0 | not cited | shared (the d coverage cites its proof) | `restate` | a graph fact (connected, every degree two: a cycle); "reduces" goes |
| 111 | `lem:pencil-lifted-cut-reduces` | lem | Graphs that are not 2-connected | 2 | 2 | 1 | 6:prose; §6 | shared (as above) | `restate` | "reduces" goes |
| 112 | `def:pencil-lifted-usable-chain` | def | Usable chains | 1 | 2 | 2 | 6:prose, 9:prose; §6; §9 dictionary | – | `merge` | into the table (`def:pencil-step-applies`): "usable chain" is dropped (§5.2) |
| 113 | `lem:pencil-lifted-chain-reduces` | lem | A usable chain gives a reduction | 1 | 1 | 1 | not cited | – | `restate` | "reduces" goes |
| 114 | `lem:pencil-lifted-planar-rigid-reduces` | lem | Contraction at a maximal planar-rigid set | 1 | 2 | 0 | 6:prose; §6 | shared | `restate` | "reduces" goes |
| 115 | `lem:pencil-lifted-sparse-count` | lem | Counting bodies of degree two | 2 | 2 | 1 | 6:prose; §6 | – (`lem:pencil-d-chain-count` is the count in dimension d) | `keep` | – |
| 116 | `thm:pencil-lifted-theorem-s` | thm | A core when no chain is usable | 1 | 1 | 6 | 6:rthm:additive-set, 6:prose; §6 rthm:additive-set, stated | – (d = 3 only; dimension d uses `thm:pencil-d-chain-or-core`) | `restate` | "core" (§5.2), and its label (slice 2's blockers) |
| 117 | `thm:pencil-lifted-coverage` | thm | The structural coverage | 2 | 1 | 10 | 4:prose, 6:prose, 9:prose; §4 Proposition B; §6 | `thm:pencil-d-coverage` cites it at d = 3: the reverse, not a case (the one- and two-body steps are d = 3 only) | `restate` | "the structural coverage": "some step always applies", and Proposition B |

#### `sec:main-component-statements`: Nondegeneracy

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 118 | `lem:pencil-feasible-hub-conditions` | lem | Feasibility bounds the hub neighbourhoods | 1 | 5 | 2 | 1:prose, 3:prose, 7:prose; §1, §3, §7: the two necessary conditions | – | `keep` | – |
| 119 | `lem:pencil-lifted-two-hubs-obstruction` | lem | Two hubs with three common neighbours | 2 (2d) | 0 | 4 | 3:prose, 7:prose; §3, §7: K_{2,3} | – | `keep` | dead pins (2 of 2), kept as the example that motivates claim (c)'s own induction |
| 120 | `rem:pencil-lifted-flatness` | rem | Planar-rigid sets over a main picture | 0 | 0 | 1 | 7:prose; §7 | – | `keep` | no proof uses it: why K_{2,3} degenerates, and an example beyond the lemma |
| 121 | `def:pencil-two-ear-graph` | def | A new body joined to two bodies | 1 | 1 | 0 | not cited | – | `drop` | plumbing: a sentence of `lem:pencil-lifted-planes-separate`'s proof |
| 122 | `fmlnote:pencil-two-ear-graph` | fml | – | 0 | 0 | 0 | – | – | `drop` | goes with it |
| 123 | `lem:pencil-lifted-planes-separate` | lem | The planes of two bodies separate without a planar-rigid set | 1 | 2 | 1 | 7:prose, 9:prose; §7 | shared (`lem:pencil-d-lift-no-rigid` uses it) | `keep` | – |
| 124 | `lem:pencil-lifted-conjunct-three` | lem | The hub normals of a configuration | 1 | 2 | 2 | 7:prose; §7 | – | `restate` | "conjunct" is coined (§5.2) |
| 125 | `lem:pencil-generic-steer` | lem | Nondegenerate realizations of a subgraph | 2 | 4 | 2 | 7:prose, 9:prose; §7 | – | `keep` | "generic" is in the label only |
| 126 | `lem:pencil-rigid-good-ear` | lem | A body of degree two with hub neighbours, or a pendant triangle | 3 | 1 | 3 | 7:prose; §7 | `lem:pencil-d-good-ear` applies it and adds (iii) to (v): not a dimension twin | `merge` | into `lem:pencil-d-good-ear`, which survives with both pins (the new chapter restates that one) |

### `pencil-d.tex`


#### `sec:pencil-d-realization`: Pencil realizations in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `def:extensor-through-flat` | def | Extensor through a subspace | 1 | 3 | 0 | not cited | absorbs `def:extensor-through-point` under Q1 | `keep` | – |
| 2 | `lem:extensor-through-flat-point` | lem | Through the span of one vector | 1 | 1 | 0 | not cited | the bridge to `def:extensor-through-point` | `Q1?merge:keep` | Q1 yes: a sentence of the merged definition |
| 3 | `def:pencil-d-realization` | def | Pencil realization in every dimension | 3 (1d) | 7 | 1 | 8:prose; §8 defined | `def:pencil-panel-realization` at d = 3 through `lem:pencil-d-agrees-three` (both stay) | `keep` | one pin dead |
| 4 | `rem:pencil-d-point-type` | rem | Hinges through a point | 0 | 0 | 0 | not cited | – | `merge` | with `rem:pencil-d-strongest`, which survives: one remark on why this definition |
| 5 | `lem:pencil-d-agrees-three` | lem | Pencil realizations in dimension three | 2 | 2 | 1 | 8:prose; §8 | the bridge at d = 3 | `keep` | – |
| 6 | `lem:pencil-d-point-configuration` | lem | Pencil realizations with independent adjacent normals | 5 (1d) | 6 | 3 | 8:prose; §8 | – | `keep` | 5 pins (principle D), one dead |
| 7 | `pencil-d.tex:250` | fml | – | 0 | 0 | 0 | – | – | `merge` | into the ambient note |
| 8 | `def:pencil-d-rank-hypothesis` | def | Pencil realization at the deficiency rank, in every dimension | 1 | 10 | 3 | not cited | absorbs `def:pencil-rank-hypothesis` under Q1 | `keep` | – |
| 9 | `def:pencil-d-distinct-realization` | def | Adjacent-distinct pencil realization, in every dimension | 1 | 9 | 1 | not cited | absorbs `def:pencil-distinct-realization` under Q1 | `restate` | "adjacent-distinct" written out |
| 10 | `lem:pencil-d-rank-agrees-three` | lem | At the deficiency rank in dimension three | 2 | 2 | 3 | 1:thm:pencil-realization-theorem, 8:prose, 9:prose; §1 the theorem's proof; §8 | the bridge at d = 3 | `keep` | the pinned d = 3 theorem uses it |
| 11 | `rem:pencil-d-strongest` | rem | A larger common flat makes the hinges at a body equal | 0 | 0 | 0 | 8:prose; §8 | – | `keep` | absorbs `rem:pencil-d-point-type` |

#### `sec:pencil-d-carrier`: Configurations in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 12 | `def:pencil-d-configuration` | def | Configurations in every dimension | 4 | 17 | 5 | 4:prose, 8:prose; §4, §8 | absorbs `def:pencil-configuration` under Q1 | `restate` | "configuration" is "lifted picture" |
| 13 | `def:pencil-d-affine-heights-map` | def | The map of affine heights | 1 | 2 | 1 | not cited | – | `merge` | notation: into `lem:pencil-d-condition-linear`, where it is used (slice 7 F9: glossed only after the definition) |
| 14 | `lem:pencil-d-config-realization` | lem | A configuration over an admissible picture is a pencil realization | 5 | 8 | 2 | 8:prose; §8 | absorbs `lem:pencil-config-distinct-realization` under Q1 | `keep` | 5 pins |
| 15 | `def:pencil-d-lifted-rank` | def | The general configuration attains, in every dimension | 3 | 22 | 1 | 8:prose, 9:prose; §8; §9 dictionary | absorbs `def:pencil-lifted-rank` under Q1 | `restate` | "attains" (§5.2) |
| 16 | `lem:pencil-d-lifted-rank-three` | lem | Attaining in dimension three | 1 | 1 | 2 | not cited | the bridge at d = 3 (slice 7 F1's derivations go through it) | `keep` | – |
| 17 | `lem:pencil-d-rank-collineation` | lem | A collineation of the normals preserves the rank, in every dimension | 2 | 3 | 0 | not cited | absorbs `lem:pencil-rank-collineation` under Q1 | `keep` | – |
| 18 | `lem:pencil-d-rank-scale-shift` | lem | Linear changes and affine shifts of the heights preserve the rank | 1 | 1 | 0 | 8:prose; §8 | absorbs `lem:pencil-rank-scale-shift` under Q1 | `keep` | – |
| 19 | `lem:pencil-d-lifted-one-witness` | lem | One attaining configuration forces the general one, in every dimension | 1 | 9 | 1 | not cited | absorbs `lem:pencil-lifted-one-witness` under Q1 | `keep` | its proof cites the d = 3 proof; under Q1 yes it is written out here |
| 20 | `lem:pencil-d-contract-magnified-rank` | lem | The rank of the core along the curve, in every dimension | 1 | 1 | 0 | not cited | absorbs `lem:pencil-contract-magnified-rank` under Q1 | `keep` | belongs with the contraction, not the configurations |
| 21 | `lem:pencil-d-join-independence-open` | lem | Independence of joins is an open condition, in every dimension | 2 | 3 | 2 | not cited | absorbs `lem:pencil-join-independence-open` under Q1 | `keep` | – |

#### `sec:pencil-d-stable`: From a lower dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 22 | `def:pencil-d-embedding` | def | Embedding a lower dimension | 4 | 5 | 3 | not cited | – | `keep` | – |
| 23 | `lem:pencil-d-embedding-join` | lem | The screw embedding of a hinge of two panels | 2 | 5 | 0 | not cited | – | `keep` | – |
| 24 | `lem:screw-embedding-rank` | lem | An injective map of screw spaces adds to the rank | 3 | 2 | 0 | not cited | – (a fact about body-hinge frameworks) | `move` | about any injective map of screw spaces: to `body-hinge.tex` or `rigidity-matrix.tex` |
| 25 | `lem:pencil-d-embed-realization` | lem | A pencil realization in a lower dimension | 3 (2d) | 2 | 0 | not cited | – | `keep` | 2 of 3 pins dead |
| 26 | `lem:pencil-d-embed-config-rank` | lem | Zero heights add to the rank | 4 | 2 | 1 | 8:prose, 9:prose; §8, §9 | – | `keep` | – |
| 27 | `lem:pencil-d-lifted-rank-of-le` | lem | Attaining in a lower dimension | 1 | 1 | 5 | 8:prose; §8 | – | `keep` | its label puts the suffix after the rank (slice 2's blockers) |
| 28 | `lem:pencil-d-lifted-rank-distinct` | lem | The general configuration attaining gives an adjacent-distinct realization, in every dimension | 1 | 1 | 3 | not cited | – | `keep` | – |

#### `sec:pencil-d-deficiency`: The deficiency at every screw dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 29 | `lem:deficiency-planar-nonpos` | lem | A planar value at most zero is at most zero in every dimension | 2 | 2 | 1 | not cited | – | `move` | the deficiency alone: to `deficiency.tex` (Q4) |
| 30 | `lem:deficiency-rigid-higher` | lem | A graph of deficiency zero has deficiency zero in every higher dimension | 1 | 4 | 2 | not cited | – | `move` | as above (Q4) |
| 31 | `lem:deficiency-core-bound-d` | lem | A maximal rigid set bounds the singleton values above it, in every dimension | 2 | 2 | 2 | 6:prose; §6 | – | `move` | as above (Q4); "core" |
| 32 | `lem:deficiency-tight-part` | lem | A part of a tight partition has deficiency zero | 1 | 1 | 0 | 6:prose; §6 | – | `move` | as above (Q4) |
| 33 | `lem:pencil-d-maximal-rigid-core` | lem | A maximal rigid set is a core, in every dimension | 1 | 2 | 2 | 6:prose; §6 | – | `restate` | "core" and "standing hypotheses" (§5.2); theorem S uses it at d = 3 |
| 34 | `lem:pencil-d-core-positive-deficiency` | lem | A core when the deficiency in dimension three is positive | 1 | 2 | 1 | 6:prose, 8:prose; §6, §8 | – | `restate` | as above |
| 35 | `lem:pencil-d-chain-core` | lem | A core at an open ear of two or more interior bodies | 2 | 2 | 0 | 8:prose; §8 | – | `restate` | as above |

#### `sec:pencil-d-induction`: The induction in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 36 | `lem:pencil-d-condition-linear` | lem | Coplanarity is linear in the heights, in every dimension | 5 (5d) | 3 | 3 | 8:prose; §8 | absorbs `lem:pencil-condition-linear` under Q1 | `keep` | all 5 pins dead (the formal proofs go through `lem:pencil-d-config-realization`); the lifting lemma in dimension d |

#### `sec:pencil-d-flat`: The flat rank in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 37 | `lem:pencil-flat-split` | lem | The flat split | 5 (5d) | 1 | 5 | 9:prose; §9 | – (its d = 3 case is the new chapter's argument for the flat rank) | `keep` | all 5 pins dead and no node reaches it (§5.4): the geometric argument, not the formal route |
| 38 | `thm:pencil-d-flat-rank` | thm | The flat rank, in every dimension | 3 (2d) | 2 | 3 | 8:prose; §8 | absorbs `thm:pencil-flat-rank` under Q1 (already its case) | `keep` | 2 of 3 pins dead |
| 39 | `cor:pencil-d-flat-lifted-rank` | cor | When the flat configuration has the target, in every dimension | 3 (2d) | 1 | 0 | not cited | absorbs `cor:pencil-flat-lifted-rank` under Q1 | `keep` | 2 of 3 pins dead |
| 40 | `cor:pencil-d-jj-flat` | cor | The general configuration attains when the two deficiencies agree, in every dimension | 1 | 2 | 2 | 8:prose; §8 | absorbs `cor:pencil-jj-flat` under Q1 | `keep` | – |
| 41 | `rem:pencil-d-flat-class` | rem | Equal deficiencies in one dimension and in all | 0 | 0 | 0 | 8:prose; §8 | – | `keep` | – |

#### `sec:pencil-d-cut`: Cut vertices and bridges in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 42 | `lem:pencil-d-lifting-restrict` | lem | Heights restrict to a subgraph, in every dimension | 5 (1d) | 6 | 0 | 8:prose; §8 | absorbs `lem:pencil-lifting-restrict` under Q1 | `keep` | 5 pins, one dead |
| 43 | `thm:pencil-d-cut` | thm | A cut vertex, in every dimension | 1 | 1 | 2 | not cited; §8 "the steps hold in dimension d" | absorbs `thm:pencil-lifted-cut` under Q1 | `keep` | – |
| 44 | `thm:pencil-d-bridge` | thm | A chain of bridges, in every dimension | 1 | 1 | 1 | 8:prose; §8 | absorbs `thm:pencil-lifted-bridge` under Q1 | `keep` | – |

#### `sec:pencil-d-contract`: Contraction at an additive core in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 45 | `lem:pencil-contract-additive-kernel` | lem | The kernel at the end of the curve, at an additive core | 1 | 2 | 2 | not cited; §6 argues it | shared (one height) | `keep` | the contraction's kernel step as a node (the d = 3 proof has it inline) |
| 46 | `thm:pencil-d-contract-additive` | thm | Contraction at an additive core, in every dimension | 1 | 2 | 3 | 8:prose; §8 | absorbs `thm:pencil-lifted-contract-additive` under Q1 | `restate` | S11's redundancy, by statement (the d pin unchecked) |
| 47 | `cor:pencil-d-contract-rigid` | cor | Contraction at a core of planar deficiency zero, in every dimension | 1 | 1 | 1 | not cited | absorbs `cor:pencil-lifted-contract-rigid` under Q1 | `keep` | – |

#### `sec:pencil-d-chains`: Chains with few interior bodies in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 48 | `lem:pencil-d-chain-count` | lem | Counting edges when every chain has few interior bodies | 1 | 1 | 1 | 8:prose; §8 | – (at d = 3, the count of `lem:pencil-lifted-sparse-count` (2)) | `keep` | – |
| 49 | `pencil-d.tex:2270` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence (the Lean counts without segments) |
| 50 | `thm:pencil-d-chain-or-core` | thm | A chain with many interior bodies, a core, or rigidity in dimension three | 1 | 1 | 5 | 8:prose; §8 | – | `restate` | "core" |

#### `sec:pencil-d-short`: Open ears with three or more interior bodies in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 51 | `lem:pencil-d-two-stars` | lem | The lines through two points, in every dimension | 7 (2d) | 4 | 1 | 8:prose; §8 | absorbs `lem:pencil-two-stars` under Q1 and Q2 | `restate` | S9: the first sentences of (2) and (3), and the pairing paragraph, are used by no proof and their pins are dead (slice 7 F4); 7 pins |
| 52 | `pencil-d.tex:2548` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence (a linear section, not a basis) |
| 53 | `lem:pencil-d-insertion` | lem | Putting a body back next to a neighbour, in every dimension | 1 | 2 | 2 | not cited | absorbs `lem:pencil-insertion` under Q1 and Q2 | `keep` | – |
| 54 | `lem:pencil-d-kernel-curve` | lem | A kernel vector to first order along a line | 1 | 2 | 1 | not cited | – | `keep` | self-contained, no source cited (slice 7) |
| 55 | `lem:pencil-d-stars-four` | lem | A span containing two stars, at four or more interior bodies | 1 | 1 | 3 | 8:prose; §8 | replaces the tetrahedron condition at d = 3 (slice 7) | `keep` | – |
| 56 | `lem:pencil-d-stars-three` | lem | A span containing two stars, at three interior bodies | 1 | 1 | 1 | 8:prose; §8 | holds at d = 3 with no condition (slice 7 F2) | `keep` | – |
| 57 | `def:pencil-d-ear-data` | def | The ear data over fixed base data, in every dimension | 3 | 2 | 0 | not cited | – (the d = 3 ear data stay for the two-body step) | `restate` | formalization language: "every body", σ_a glossed late, heights vanishing "at every other body" (slice 7 F9) |
| 58 | `lem:pencil-d-ear-data` | lem | An open ear over fixed base data, in every dimension | 9 | 2 | 1 | not cited | – | `restate` | 9 pins (principle D); (3) is plumbing, for a formalization note (slice 7 F9) |
| 59 | `pencil-d.tex:2980` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence in (3)'s proof |
| 60 | `lem:pencil-d-ear-data-open` | lem | Openness along a polynomial parametrization, in every dimension | 2 | 2 | 0 | not cited | – | `drop` | plumbing: the rank's semicontinuity along a parametrization (slice 7 F9) |
| 61 | `thm:pencil-d-open-ear-four` | thm | An open ear with four or more interior bodies, in every dimension | 1 | 2 | 1 | 8:prose; §8 | absorbs `thm:pencil-lifted-open-ear-four` under Q1 (its m = 1, n = 0 case) | `restate` | after a new node for the step both chain theorems share (slice 7 F7): "the step, with stars-four" |
| 62 | `pencil-d.tex:3184` | fml | – | 0 | 0 | 0 | – | – | `merge` | into that new node, which it describes |
| 63 | `lem:pencil-d-glued-ends` | lem | Glued ends in the plane bound the relative screws | 1 | 1 | 1 | 8:prose; §8 | – | `keep` | its statement's forward edge to planes-meet: a definition of the differences before both (slice 7 F6) |
| 64 | `pencil-d.tex:3311` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 65 | `lem:pencil-d-planes-meet` | lem | Where the planes of the ends meet, in every dimension | 2 | 2 | 1 | 8:prose; §8 | – | `keep` | S12: keep the equality |
| 66 | `pencil-d.tex:3406` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 67 | `thm:pencil-d-open-ear-three` | thm | An open ear with three interior bodies, in dimensions four to six | 1 | 1 | 2 | 8:prose; §8 | absorbs `thm:pencil-lifted-open-ear-three` under Q2 (slice 7 F2, slice 8 F3) | `restate` | its proof cites the four-body proof for the shared step (slice 7 F7); Q2 yes: also its range, 3 ≤ d ≤ 6 (+10 Lean lines) |

#### `sec:pencil-d-long`: Cycles and long open ears in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 68 | `lem:pencil-d-polygon-normal` | lem | Three consecutive vertices of a closed polygon | 2 | 1 | 1 | not cited | – (at d = 3 the hexagon needs no change of coordinates) | `keep` | after the insertion, as it is used only at the end (slice 7) |
| 69 | `pencil-d.tex:3648` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 70 | `lem:pencil-d-polygon-star` | lem | A line through a vertex off the span of the joins | 1 | 1 | 1 | not cited | – | `keep` | – |
| 71 | `lem:pencil-d-polygon-insert` | lem | Inserting a vertex into a closed polygon | 1 | 1 | 0 | not cited | – | `keep` | – |
| 72 | `lem:pencil-d-polygons` | lem | Closed polygons with independent joins, in every dimension | 1 | 2 | 1 | 8:prose; §8 | absorbs `lem:pencil-chain-span-certificates` under Q1 | `keep` | – |
| 73 | `pencil-d.tex:3800` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 74 | `lem:pencil-d-polygon-collapse` | lem | A long cycle or ear on a closed $D$-gon | 7 (1d) | 2 | 2 | not cited | – (at d = 3, the placements in the cycle's and the long chain's proofs) | `restate` | S10: the edges' distinctness follows from the independence and its pin is dead; 7 pins; the map π_m is the formalization's |
| 75 | `thm:pencil-d-cycle` | thm | A cycle, in every dimension | 2 | 1 | 2 | 8:prose; §8 | absorbs `thm:pencil-lifted-cycle` under Q1 (m = 1) | `keep` | – |
| 76 | `pencil-d.tex:3962` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 77 | `thm:pencil-d-open-ear-long` | thm | An open ear with $D - 1$ or more interior bodies | 2 | 1 | 1 | 8:prose; §8 | absorbs `thm:pencil-lifted-open-ear` under Q1 (m = 1) | `keep` | – |

#### `sec:pencil-d-coverage`: The coverage in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 78 | `thm:pencil-d-coverage` | thm | The coverage, in every dimension | 2 | 2 | 2 | 8:prose; §8 | uses `thm:pencil-lifted-coverage` at d = 3 | `keep` | – |
| 79 | `lem:pencil-d-distinct-statement` | lem | Adjacent-distinct realizations of simple two-edge-connected multigraphs, in every dimension | 1 | 1 | 4 | 8:prose, 9:prose; §8, §9 | – | `keep` | claim (b)'s formal route at d = 3 too |

#### `sec:pencil-d-reduction`: Reduction on all multigraphs in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 80 | `lem:pencil-d-two-pencil-extension` | lem | A hinge in two pencils, in every dimension | 6 (2d) | 4 | 3 | 8:prose, 9:prose; §8, §9 | absorbs `lem:two-pencil-extension-iff` under Q1 | `keep` | 6 pins, 2 dead |
| 81 | `pencil-d.tex:4400` | fml | – | 0 | 0 | 0 | – | – | `drop` | says only that the Lean is more general |
| 82 | `lem:pencil-d-projective-transport` | lem | Moving a pencil realization by a linear map, in every dimension | 1 | 1 | 0 | not cited | – | `keep` | – |
| 83 | `lem:pencil-d-cut-reposition` | lem | Moving one side of a cut edge, in every dimension | 1 | 1 | 3 | 8:prose, 9:prose; §8, §9 | absorbs `lem:pencil-cut-nondegeneracy` under Q1 (its polar) | `keep` | – |
| 84 | `lem:pencil-d-loop-case` | lem | The loop case, in every dimension | 1 | 1 | 2 | 9:prose; §9 | – | `keep` | – |
| 85 | `lem:pencil-d-base-case` | lem | At most two bodies, in every dimension | 2 | 1 | 3 | 9:prose; §9 | – | `keep` | – |
| 86 | `pencil-d.tex:4566` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 87 | `lem:pencil-d-cut-case` | lem | The cut-edge case, in every dimension | 2 | 1 | 2 | 8:prose, 9:prose; §8, §9 | – | `keep` | – |
| 88 | `lem:pencil-d-nonsimple-case` | lem | A multigraph with parallel edges, in every dimension; cf.\ KT Lemma~6.2 | 1 | 1 | 2 | 9:prose; §9 | – | `keep` | – |
| 89 | `thm:pencil-d-realization-theorem` | thm | Pencil realizations at the deficiency rank, in every dimension | 1 | 1 | 3 | 8:prose, 9:prose; §8, §9 | – (at d = 3, claims (a) and (b) through `lem:pencil-d-rank-agrees-three`) | `keep` | – |

#### `sec:pencil-d-nondegenerate`: Nondegenerate realizations in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 90 | `def:pencil-d-nondegenerate` | def | Nondegenerate pencil realization in every dimension | 4 | 8 | 1 | 8:prose; §8 | – | `restate` | its last sentence's "generic pencil realization" (§5.1) |
| 91 | `lem:pencil-d-nondegenerate-three` | lem | Nondegeneracy in dimension three | 5 | 10 | 1 | 1:thm:pencil-realization-theorem, 8:prose, 9:prose; §1 the theorem's proof; §8 | the bridge at d = 3 | `keep` | – |
| 92 | `lem:pencil-d-nondegenerate-maps` | lem | Nondegeneracy under linear maps | 3 | 2 | 1 | not cited | – | `keep` | – |
| 93 | `lem:pencil-d-nondegenerate-feasible` | lem | Nondegeneracy-feasibility does not depend on the dimension | 4 | 1 | 1 | 8:prose; §8 | – | `keep` | – |

#### `sec:pencil-d-lift`: Lifts of nondegenerate realizations

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 94 | `lem:pencil-d-steer` | lem | A parametrization in dimension three | 13 | 5 | 1 | 7:prose; §7 | – (a parametrization in K^4, d = 3) | `keep` | 13 pins (principle D): list them in a formalization note |
| 95 | `pencil-d.tex:5260` | fml | – | 0 | 0 | 0 | – | – | `drop` | a free parameter the Lean carries |
| 96 | `def:pencil-d-lift` | def | Lifts of a realization in dimension three | 6 | 3 | 2 | 8:prose, 9:prose; §8 | – | `keep` | – |
| 97 | `lem:pencil-d-lift-realization` | lem | Lifts are nondegenerate realizations | 6 (2d) | 9 | 1 | 8:prose; §8 | – | `restate` | S16: the transport half of (3) has dead pins (slice 8 F16): keep as exposition, or drop with its sentences |
| 98 | `def:pencil-d-nondeg-lift-rank` | def | The general lift attains | 2 | 9 | 1 | 8:prose, 9:prose; §8, §9 | – | `restate` | "the general lift attains" |
| 99 | `lem:pencil-d-lift-one-witness` | lem | One lift suffices | 5 | 6 | 1 | 8:prose, 9:prose; §8 | – | `keep` | – |
| 100 | `lem:pencil-d-lift-transfer` | lem | Lifts restrict to a subgraph | 1 | 4 | 1 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 101 | `pencil-d.tex:5616` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |

#### `sec:pencil-d-generic`: The generic conjunct in every dimension

| # | label | kind | title | pins | u | c | new chapter | twin | fate | reason |
|---|---|---|---|---|---|---|---|---|---|---|
| 102 | `lem:pencil-d-lift-small` | lem | Few bodies, a triangle, and a disconnected multigraph | 3 | 2 | 2 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 103 | `pencil-d.tex:5712` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 104 | `lem:pencil-d-lift-cut-edge` | lem | A cut edge between two sides | 1 | 1 | 1 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 105 | `lem:pencil-d-lift-pendant` | lem | A body of degree one | 1 | 1 | 2 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 106 | `lem:pencil-d-lift-pendant-triangle` | lem | A pendant triangle | 1 | 1 | 2 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 107 | `pencil-d.tex:6030` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 108 | `lem:pencil-d-lift-no-rigid` | lem | Without a planar-rigid set | 7 | 2 | 4 | 7:prose, 8:prose; §7, §8 | – | `keep` | 7 pins |
| 109 | `lem:pencil-d-good-ear` | lem | A body of degree two in a minimal planar-rigid set, or a pendant triangle | 2 | 3 | 3 | 7:rlem:good-ear, 7:prose, 8:prose; §7 rlem:good-ear | absorbs `lem:pencil-rigid-good-ear` | `keep` | – |
| 110 | `pencil-d.tex:6256` | fml | – | 0 | 0 | 0 | – | – | `keep` | a divergence |
| 111 | `lem:pencil-d-lift-ear` | lem | A body of degree two with hub neighbours | 2 | 2 | 3 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 112 | `lem:pencil-d-ear-extend` | lem | Extending the points of the rigid set | 3 | 1 | 1 | not cited | – | `keep` | – |
| 113 | `lem:pencil-d-ear-free` | lem | The rest of the rigid set lifts only trivially | 4 | 1 | 2 | 7:prose, 8:prose; §7, §8 | – | `keep` | – |
| 114 | `thm:pencil-d-generic` | thm | The generic conjunct, in every dimension | 2 | 1 | 7 | 7:rthm:nondegenerate, 7:prose, 8:prose, 9:prose; §7 rthm:nondegenerate; §8, §9 | – | `restate` | "the generic conjunct" is claim (c) (§5.2) |
| 115 | `pencil-d.tex:6686` | rem | A route without lifts at $d = 3$ | 0 | 0 | 0 | §7 follows this route; §9 "the remark after" | – | `keep` | the route of the new chapter's §7 at d = 3 (S3) |
| 116 | `cor:pencil-d-claims` | cor | The conditioned pair, in every dimension | 1 | 0 | 5 | 1:thm:pencil-realization-theorem, 8:rthm:every-dimension, 9:prose; §1 the theorem; §8 rthm:every-dimension | – (at d = 3, the three claims through the two bridges) | `restate` | "the conditioned pair" (§5.2) |

### Counts by fate

Under each answer to Q1 and Q2 (the summary); every environment counted once.

| chapter | answer | keep | restate | move | merge | drop |
|---|---|---|---|---|---|---|
| pencil | Q1 no, Q2 no | 4 | 5 | 2 | 5 | 4 |
| pencil | Q1 yes, Q2 no | 1 | 3 | 2 | 10 | 4 |
| pencil | Q1 no, Q2 yes | 4 | 5 | 2 | 5 | 4 |
| pencil | Q1 yes, Q2 yes | 1 | 3 | 2 | 10 | 4 |
| main-component | Q1 no, Q2 no | 69 | 19 | 11 | 9 | 18 |
| main-component | Q1 yes, Q2 no | 51 | 16 | 11 | 29 | 19 |
| main-component | Q1 no, Q2 yes | 66 | 19 | 11 | 10 | 20 |
| main-component | Q1 yes, Q2 yes | 46 | 16 | 11 | 32 | 21 |
| pencil-d | Q1 no, Q2 no | 85 | 19 | 5 | 4 | 3 |
| pencil-d | Q1 yes, Q2 no | 84 | 19 | 5 | 5 | 3 |
| pencil-d | Q1 no, Q2 yes | 85 | 19 | 5 | 4 | 3 |
| pencil-d | Q1 yes, Q2 yes | 84 | 19 | 5 | 5 | 3 |
| all | Q1 no, Q2 no | 158 | 43 | 18 | 18 | 25 |
| all | Q1 yes, Q2 no | 136 | 38 | 18 | 44 | 26 |
| all | Q1 no, Q2 yes | 155 | 43 | 18 | 19 | 27 |
| all | Q1 yes, Q2 yes | 131 | 38 | 18 | 47 | 28 |

Nodes (definition, lemma, proposition, theorem, corollary): 219; other environments (remark, example, formalization note): 43.
