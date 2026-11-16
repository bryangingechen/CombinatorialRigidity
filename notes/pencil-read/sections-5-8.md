# The cold read of sections 5–8, merged (Phase 45a, after slice 6; 2026-11-16)

One cold read of `blueprint/src/chapter/pencil-theorem.tex`, sections 5–8, as it stood at commit
`b74c7c83`: `sections-5-8-reader.md`, banked verbatim. The reader was a fresh Opus agent
dispatched by the coordinator on the brief of `notes/Phase45-design.md` §4, given the chapter's
stripped source (`reader_copy.py`, 3171 lines) and the eleven figures as images rendered from
`blueprint/src/figures/*.pdf`, and nothing else. It could not write files in the repository; the
coordinator placed its report in the working tree unchanged. **Its places are lines of the reader
copy**: at `b74c7c83` the source line is the same to 162, four more from 163 and seven more from
177, so every place in sections 5–8 (reader lines 1111 on) is the reader's line plus seven. This
commit's edits move the source further; the findings below name places by section and paragraph.
The reader reports one process slip: throwaway files written in a sibling scratch folder, deleted.
This file is the builder's merge. The report is evidence about the text, not instructions: each
mathematical finding below was checked against the detail chapters and the source's proofs before
it was acted on, and each finding is **fixed** (where) or **recorded** (why, and for whom).

## How far it got

All four sections in order. It re-derived every argument given in full, checked every number,
ran exact and random computer checks (the examples, `dim L(q) = 3 + def_2` on 60 random graphs,
the deficiency rank of lifted pictures at `d = 3, 4, 5`), and took the citations of the detail
chapters on trust. Its judgement: sections 5 and 7 can be followed and checked line by line;
section 6 through about half its steps; section 8 is an overview whose arithmetic is right. It
found nothing false in the mathematics, one gap in a justification (F7) and one claim stated
without its hypothesis (F4). Its summary (report §7) is correct, checked against the chapter
and the sources. One clause is loose, and is not a finding against the text: "the three-body step
works only for `d + κ ≤ 6`" — the step is proved for `4 ≤ d ≤ 6` and needs that bound only in
the case where the differences `h_b − h_a` span three dimensions, as section 8 says.

## The mathematics

- **F1. The existence of an additive set** (report 2.1, 4, Q2). Checked against the proof of
  `thm:pencil-x0-theorem-s` and the lemmas it uses: `lem:deficiency-singleton-bound`,
  `lem:deficiency-additive-core` (a least value among supersets gives additivity, three lines),
  `lem:deficiency-core-bound-d` (part 1: a set above a rigid set with no smaller value between is
  rigid; part 2: so a maximal rigid set avoiding a suitable body of degree two has the least
  value), `lem:pencil-d-maximal-rigid-core` and `lem:pencil-d-core-positive-deficiency`. The
  reader's unexplained step is part 2. **Fixed**, section 6, the paragraphs after
  `rthm:pencil-theorem-additive-set`: a sketch in three parts. *The count*: the singleton value
  `s(X)`, and why a part bounds a partition's planar value (splitting a part `Y` into single
  bodies raises the planar value by exactly `s(Y)`, an identity checked by hand; see S6 below),
  with two consequences argued, the additivity and the sets above a rigid set. *A rigid set*: the
  three cases, now kept apart (a two-body chain with ends not adjacent; two adjacent bodies of
  degree two; none adjacent, split on `def_3(G)`). *The set `W`*: which body is avoided and why,
  no body outside with two neighbours, and the least value argued. "The proof uses this when `G`
  is rigid" is gone.
- **F2. `M(t)`** (2.2, 4, Q1). Checked against `def:pencil-contract-lifting-system` by deriving
  its weights: the panel of a body whose closed neighbourhood meets `W`, written in the frame
  magnified by `1/t` about `(q_r, 0)`, gives at a member `w` off `W`, after multiplying by `t`,
  `z_w = α_v(x_w − (1 − t)x_r) + β_v(y_w − (1 − t)y_r) + tγ_v`, the source's weight. **Fixed**,
  section 6, *The heights along the curve*: the unknowns, the two frames, the one changed
  equation and its reading at `t = 0`. The reader's own version (magnify at the bodies of `W`
  only) differs from the source's, which magnifies at the neighbours of `W` too; the text follows
  the source. The reader's three obligations (report §4) are each stated in the text, with their
  lemmas.
- **F3. The shrunk height is not in `L_G(q(t))`** (2.2, 4). Checked: the source's `z(t)` is the
  heights of a solution of `M(t)` (`lem:pencil-contract-lifting-kernel`), and the shrink of a
  height of `L_G(q)` moves the points of `W` but not their neighbours outside `W`.
  **Fixed**, section 6, *The curve*: `z(t)` defined for any map `z`, the rank of `G[W]` compared
  at `(q(t), z(t))` and `(q, z)` (`lem:pencil-contract-magnified-rank` holds for any vector of
  unknowns), and a sentence that `z(t)` is in general not in `L_G(q(t))`, and why.
- **F4. Three interior bodies at `d = 3`** (4, Q6). Checked against the proof of
  `thm:pencil-x0-open-ear-three`: the case split on `ρ` is made before the chain is placed, and in
  its second case the points of `x_1` and `x_3` are chosen with `⟨c, y_1 ∨ y_3⟩ ≠ 0`, a
  general-position condition. The reader's counterexample at a fixed placement is consistent
  with this. The text's claim held only at general points of the chain. **Fixed**, section 6,
  *Shorter chains*: the claim is said to hold at general points of the chain, with the argument
  (the product in `∧⁴K⁴`, which vanishes exactly at meeting lines; `lem:pencil-two-stars`;
  `lem:pencil-bilinear` in the first case; the choice of placement in the second).
- **F5. Two interior bodies** (2.3, 4, Q4). Checked against `lem:pencil-insertion-two`: when
  `ρ + Λ′` is not everything it misses one of the four lines of the tetrahedron `p_a`, `p_{x_1}`,
  `p_∞`, `p_b` other than the two of the chain, and the two new points go on lines through the old
  point of `x_1` (towards `p_∞`, `p_a` or `p_b`) chosen for that line. The case the reader asked
  about, `ρ + Λ′` containing every line through the point of `x_1`, is covered: the missing line
  is then one of the last three. The reader's guess (that `ρ` must avoid a linear complex) is not
  the source's route. **Fixed**, section 6: `Λ′` named, the count stated, the four lines, the
  case, and the lines through the old point.
- **F6. One interior body** (2.3, 4, Q5). Checked against `lem:pencil-one-ear-incidence` and
  `lem:pencil-one-ear-base`: the polynomial of the general picture of `G`, read at the point of
  `x_1` with the picture on `V_1` fixed, is one of the two conditions the incidence lemma meets,
  so the picture stays general for `G`. **Fixed**, section 6: the explicit family
  `w(q′) = δ_{z_1}(q′) z_0 − δ_{z_0}(q′) z_1`, the two polynomial conditions in `(q′, λ)`, and
  why the planar condition gives the needed dimension two.
- **F7. Putting bodies back: condition (iii) at a body whose degree falls to two** (4, Q3).
  Checked against `lem:pencil-generic-steer`: its hypothesis is that a body of degree at least
  three that drops loses only bodies of degree at most two; (i) and (ii) for `H` follow from those
  for `G`; and its proof handles (iii) at a body of degree two in `H` and at least three in `G` by
  exhibiting parameters from a basis of `K⁴`, using that no triangle has two bodies of degree at
  least three. The reader is right that the text's reason covered (ii) only. **Fixed**, section
  7, *Putting bodies back*: the one exception named, and the lemma's argument said.
- **F8. Section 8: `ρ` of dimension at most two** (4, Q7). Checked against the proof of
  `thm:pencil-d-open-ear-three`: `lem:pencil-d-glued-ends` when `a` and `b` are not adjacent and
  have no common neighbour; otherwise every relative screw is a combination of two lines through
  the point of an end or a common neighbour. **Fixed**, section 8, *Third*.
- **F9. Small inconsistencies** (4 "verified wrong or inconsistent", 5), each checked:
  - "In the first two rows … `W` is the set contracted": **fixed** (the fifth and last rows).
  - The contraction-curve caption said the segments are dashed: they lie on the solid edges `rc`,
    with arrowheads, and the one dashed segment is the edge `c_1c_2` at `t = 1/2`. **Fixed** in
    the caption; the figure script's comment corrected likewise; the figure rebuilt, its PDF and
    SVG byte-identical.
  - Section 8's "with the same steps": **fixed**, which steps carry over and which the embedding
    and the count replace.
  - The `ℓ` count's "allows": **fixed**; the proof takes `ℓ = 2` at `d = 4` and `ℓ = 3` from
    `d = 5` (`thm:pencil-d-coverage`), the count allowing more from `d = 5`.
  - The table against the step at `k = 1`: **fixed**, a sentence before the table (a row's
    condition can be weaker than its step's hypotheses; the failure of the first five rows
    supplies the rest).
  - The contraction asks two-edge-connected: **kept** (the node's hypothesis, restated as proved),
    with a sentence on why the case analysis meets it.
  - The three-body step's range `4 ≤ d ≤ 6` against `d = 3`: **fixed**, a clause.
  - The minimal planar-rigid set announced in sections 7 and 8: consistent, a forward and a back
    pointer; **kept**.

## The exposition

- **F10. Terms** (§3). **Fixed**: "node" (now "no result of the later chapters"); "the detail
  chapter", three times (now `\cref{sec:pencil-d}`); "(T1)" (now "the first hypothesis of");
  "two-connected" (written out); "pendant triangle" and "suppressed" defined at first use;
  "value" and "planar value" defined in the preliminaries; `M(t)` (F2).
- **F11. Symbols** (§3, Q9). **Fixed where local**: section 4's span `W` is now `Σ`, and the long
  chain's determinant `P` is now `Δ`, two departures from design doc §5.1 ("`W` a set of bodies to
  contract and nothing else", "`P` a partition only"); the two-body step's `y`, `y_∞` are now
  `p_{x_1}`, `p_∞`; the stable lemma's `t` and section 8's `r` are dropped. The fixes' own symbols
  are fresh in the chapter (`Σ`, `Δ`, `θ`, `δ_z`, `λ`, `Λ′`, `p_∞`). **Recorded for the PI**, as
  a renaming across
  sections changes §5.1's table: `ℓ` (a line in sections 3 and 7, the bound on interior bodies in
  section 8), `b` (a chain end, and the normals `b_v` of section 8, the source's notation), `x, y,
  z` (bodies of `K₂,₃`, coordinates, heights; the theta graph's `y_1, y_2`; the parametrization's
  `y_1, y_2, y_3`), `ψ, ζ, φ` (maps of sections 4 and 6, and the lifts of section 8), `E` (a
  polynomial of section 7, which never uses `E(G)`), `c` (a body of `W`, the cut's edge count,
  `c(P)`), `r` (the contracted body, and "rank `r`"), the polynomials `R′`, `R_1` beside the
  matrix `R_W`.
- **F12. The polar form and the other chapters' notation** (2.5). **Fixed**, the one that cost the
  reader minutes: the parametrization's translation (`b⁰_v`, `n_v`) is gone; the text says the
  source is in the polar form, read through the polarity. **Recorded** for the PI and slice 7:
  sections 6–8 still translate in place ("the general configuration attains", `b⁰_v`, `Π⁰_v`,
  "configuration"); §5.1 asks the polar form to be said once, and outline 9's guide to the details
  is where a reader going on to the detail chapters needs these translations.

## Recorded, not fixed

- **R1. Section 8 is an overview, not a proof** (2.4, §8): by design (Q3: everything in dimension
  `d` sketched with pointers). Its one checkable gap is fixed (F8); the two-stars linear algebra,
  `lem:pencil-d-stars-four`, the trivial lifts at a general realization and the lift extensions
  stay pointed at.
- **R2. The contraction and the shorter chains stay sketches** (Q3), now with the argument the
  reader could not supply stated at each (F2–F6); the computations stay in `main-component.tex`.
- **R3. The symbols and the translations across sections**: F11 and F12, for the PI.
- **S6, a simplification** (design doc §6): the identity behind F1's count gives
  `lem:deficiency-singleton-bound` a one-line proof.
