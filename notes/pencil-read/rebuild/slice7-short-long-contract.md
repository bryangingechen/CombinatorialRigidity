# Slice 7: the short and long chains in every dimension, and the contraction told with points

Phase 45b (GROUNDWORK), package C, read-only. Written for the PI and the RESTRUCTURE builders.
Read at HEAD `e3c653fa`: `sec:pencil-d-short` and `sec:pencil-d-long` (`blueprint/src/chapter/pencil-d.tex`
lines 2348–4078) whole, proofs and formalization notes included; the contraction in
`blueprint/src/chapter/pencil-theorem.tex` (lines 1683–1878, with the restated bound at 508–525)
against `sec:main-component-contract` (`blueprint/src/chapter/main-component.tex` lines 1880–2378),
whole. For the twins at `d = 3`: `sec:main-component-short` read whole; `sec:main-component-chain`
read at its theorem statements and the Lean statements only. Section 8 of the new chapter
(`pencil-theorem.tex` 3047–3539) read whole. No chapter and no Lean file is changed.

How sure, in each finding: **compiled** (a Lean file checked with `lake lean`; slice 8 banked both
beside this report), **read and
checked against the Lean statement** (the pinned declaration opened), **read** (the prose
followed and the arithmetic redone, the Lean not opened), **unchecked**.

## Findings

1. **The `d = 3` cycle, long-chain and four-body chain steps are the case `m = 1` of their
   every-dimension forms** (`main-component.tex` `thm:pencil-lifted-cycle`,
   `thm:pencil-lifted-open-ear`, `thm:pencil-lifted-open-ear-four`; `pencil-d.tex`
   `thm:pencil-d-cycle`, `thm:pencil-d-open-ear-long`, `thm:pencil-d-open-ear-four`). **Compiled.**
   `Graph.HasLiftedRank.of_cycle`, `.of_openEar` and `.of_openEar_four` follow, with their exact
   hypotheses, from `Graph.HasLiftedRankGrade.of_cycle (m := 1)`, `.of_openEar (m := 1)` and
   `.of_openEar_four (n := 0)` through `Graph.hasLiftedRankGrade_one_iff`
   (`lem:pencil-d-lifted-rank-three`); the long chain's `5 ≤ k` is `screwDim 2 - 1 ≤ k` by `simp`
   and `omega`. Witness `notes/pencil-read/rebuild/slice7-witness.lean` (banked by slice 8 from
   this slice's scratch file): `lake lean` gives 0 errors and one long-line style warning. No
   import cycle stands in the way: `Grade/Short.lean`, `Grade/ShortThree.lean` and
   `Grade/Chain.lean` do not import `MainComponent/Coverage.lean`, even transitively (an import
   walk over the source, not a build).
   This lead is not among the seven of `notes/pencil-scenes/simplify-ii.md`. What a merge costs in
   the Lean was left to slice 8 (the grade files import `MainComponent/Short.lean` and
   `MainComponent/Chain.lean` for shared infrastructure, which stays); it is priced in
   `slice8-s2-duplications.md`, findings 12 to 14.

2. **The three-body step holds at `d = 3` by the every-dimension argument, with `lem:pencil-d-stars-three`
   alone** (`thm:pencil-d-open-ear-three`, stated for `4 ≤ d ≤ 6`). **Compiled.** At `d = 3` two
   three-dimensional subspaces of `K⁴` meet in dimension `κ ≥ 2`, and `κ ≤ 3`, so the bound
   `d + κ ≤ 6` of stars-three always holds: the third condition holds for every `ρ`, and the split
   on `r`, `lem:pencil-d-glued-ends` and `lem:pencil-d-planes-meet` are not needed. In the Lean,
   `2 ≤ m` enters `exists_mvPolynomial_earDataGrade_starsCond_three` only in its first branch
   (`dim ρ ≤ 2`, where `2d − 1 ≥ 7` is used); its stars-three branch does not use it. Spike
   `notes/pencil-read/rebuild/slice7-three-at-one.lean` (banked by slice 8): a copy of that branch
   without `2 ≤ m`,
   then the proof of `Graph.HasLiftedRankGrade.of_openEar_three` at `m = 1` with the polynomials
   `Pq = 1` and `Rz = 1` and `κ ≤ 3` for `hρκ`. It derives the exact statement of
   `Graph.HasLiftedRank.of_openEar_three`. `lake lean`: 0 errors, 0 warnings. So the step could
   read `3 ≤ d ≤ 6`. The `d = 3` argument by the pairing of lines (`lem:pencil-bilinear`,
   `lem:pencil-plane-lines` and the split in `thm:pencil-lifted-open-ear-three`) is then a second
   proof. It is the more geometric one at `d = 3` (two lines pair to zero exactly when they meet),
   which is a reason to keep it in the new chapter's section 6. Section 8 of the new chapter says
   that at `d = 3` the step "is the step of section 6, whose argument on `ρ` is different". That
   is true of the text, but the every-dimension argument also covers `d = 3`.

3. **With findings 1 and 2, every step of the two sections has its `d = 3` twin as a special
   case**. Thirteen of the 19 nodes end their proofs with an "At `d = 3` …" paragraph that
   compares the two, and two more (the ear data, the openness) begin with one (read). If RESTRUCTURE tells these steps once, in dimension `d`, the following
   `main-component.tex` nodes lose every user (checked by a grep of `\uses` and `\cref` over the
   blueprint, not by Lean references): `lem:pencil-bilinear`, `lem:pencil-plane-lines`, and
   `lem:pencil-chain-span-certificates`, whose only other user is the new chapter's restated
   polygons. `lem:pencil-tetrahedron` and `def:pencil-line-pairing` keep users (the one- and
   two-body steps; the tetrahedron's proof).

4. **Part of `lem:pencil-d-two-stars` and the pairing paragraph before it are used by no proof**
   (`pencil-d.tex` 2449–2463, 2491–2496, 2533–2538). **Read; checked with `blueprint-deps.py`.**
   The perfect pairing of `⋀²` with `⋀^{d−1}`, the first sentences of parts (2) and (3) of the
   lemma, and the closing remark of its proof are used only by that remark. Their pins
   `dualAnnihilator_starGrade_sup_starGrade` and `dualMap_exteriorPower_map_mkQ_injective` are
   dead (outside every main result's closure). The proofs of stars-four and stars-three use part
   (1), the second sentence of (2), and the second sentence of (3). That last sentence is a fact
   about alternating forms on any `V` (a nonzero one has `dim A + 2 ≤ dim V` for `A` in its
   radical), bundled into a lemma about two stars.

5. **"The edges are distinct" in `lem:pencil-d-polygon-collapse` follows from the independence of
   their joins**: two equal edges would carry one join twice. Its pin `polygonCollapseEdge_injective` is
   dead. **Read; dead pin by `blueprint-deps.py`.**

6. **A forward edge in the dependency graph.** `lem:pencil-d-glued-ends` (line 3201) has
   `lem:pencil-d-planes-meet` (line 3328) in its *statement's* `\uses`, because the space of
   differences `h_b − h_a` over the lifting planes (`Graph.liftingPlanesDiff`, a definition) is
   pinned on planes-meet. **Read and checked against the pins.** For RESTRUCTURE: a definition
   beside `def:pencil-lifting-planes`, before both lemmas.

7. **One Lean theorem carries both chain steps, and the blueprint has no node for it.**
   `Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base` holds the two stages and the count, and
   takes as a hypothesis that `x₂` can be put back at the base data. Both `of_openEar_four` and
   `of_openEar_three` are this theorem plus a lemma that the span is everything once it contains
   both stars (`HasLiftedRank.of_openEar_splitOff` is its `d = 3` form). The blueprint tells the
   shared part inside the proof of `thm:pencil-d-open-ear-four` and its formalization note, and
   again at `d = 3`. `thm:pencil-d-open-ear-three` cites `thm:pencil-d-open-ear-four` for it,
   an edge `blueprint-deps.py` reports as unbacked. **Read and checked against the Lean.** A
   node for the shared step would leave each chain theorem as "the step, with one lemma of linear
   algebra".

8. **No step found wrong.** **Read** for every proof of the two sections; **checked against the
   Lean statement** for every theorem node and for stars-three, stars-four, insertion,
   kernel-curve, glued-ends, planes-meet and the polygon lemmas. Recomputed: the ear rank formula
   at `G″` and at `G` (`dim W ≥ k + f − def_d(G″)`, and `(⋆)`), the cycle's
   `(D − 1)m − D + λ` against `tgt ≤ (D − 1)m − D + min(m, D)`, the long chain's
   `tgt(G) ≤ tgt(G[V₁]) + (D − 1)(k + 1)`, the counts `κ = 3 − min(d − 2, r)` and `d + κ` at
   `d = 4, 5, 6, 7`, the sharpness of `d + κ ≤ 6` (the remark after stars-three), the polygon
   insertion's three excluded values, and the collapse's indices. The Lean is wider than the
   blueprint in `d`: the cycle, the long chain, the four-body chain, glued-ends, planes-meet,
   stars-four, insertion and the polygon lemmas hold for every number `m ≥ 0` of heights, where the
   blueprint says `d ≥ 3`. The three-body chain is `2 ≤ m ≤ 4` in the Lean, exactly `4 ≤ d ≤ 6`.

9. **Language and packaging** (read). The ear data are in the formalization's language
   (`def:pencil-d-ear-data`). They give "every body" a point, which is the ambient body set. They
   use maps `σ_a` "that keep the first, the second and the last coordinate", glossed only after
   the definition. They have heights vanishing "at every other body". `lem:pencil-d-ear-data` (3)
   and `lem:pencil-d-ear-data-open` are plumbing: they move a projective polynomial condition to
   the affine parametrization, and the rank's semicontinuity. The latter's proof is "the `d = 3`
   proof holds in dimension `d`". Three nodes have more pins than `AUTHORING.md` D allows:
   `lem:pencil-d-ear-data` (9), `lem:pencil-d-two-stars` (7) and
   `lem:pencil-d-polygon-collapse` (7). The coined words of §5.2 are throughout (attains,
   standing hypotheses, main picture, target, configuration), and so are the symbols §5.1 drops
   (`ρ`, `Λ`, `(⋆)`, `σ_a`).

10. **Where a rigidity theorist would be lost** (read). (a) The opening of `sec:pencil-d-short`
    describes the three-body logic backwards (2425–2430: "we show … that they do whenever `W`
    contains the lines through `y₁` and `y₃` without being everything"), where the proof splits on
    `r` first. Section 8 of the new chapter tells it in the proof's order. (b) The perfect-pairing
    paragraph (finding 4) comes before any use and has none. (c) The first-order argument of
    stars-four and stars-three is told through the coordinate matrix of a family of vectors. In two
    sentences it reads: a nonzero form killing `W` has, along any line of points, a first-order
    companion, and this puts the direction in the form's radical. (d) The ear data come before the
    step they parametrize. Smaller points: the long section says that the heights of `a`, `b`,
    `x₁`, `x_k` "must vanish" (3567), where they are chosen so. The title of
    `thm:pencil-d-open-ear-long` lacks the "in every dimension" of the others.

11. **For slice 8 (S2), an input, not a shortening** (read). At `r = 3` planes-meet gives
    `κ = 1` at `d = 4` and `κ = 0` at `d = 5`, one below what stars-three allows (2 and 1). So at
    `d = 4` stars-three applies as soon as `r ≥ 1`. Glued-ends is still needed at `r = 0`, so
    nothing shortens on this count alone.

12. **The contraction told with points (question B) is the detail section's argument, step for
    step** (§5.17 P5 confirmed). **Read line by line; the theorem, the block bound and
    `lem:pencil-contract-degenerate-rank` checked against their Lean statements.** Every
    sentence of the chapter's telling has its counterpart in `sec:main-component-contract`. The
    statements are the same under the polarity, with field, finiteness, simplicity and bodies
    carried over (table below). The chapter's "the bound holds for every body-hinge framework" now
    matches `lem:block-rank-contract`, restated in slice 3a, and its pin
    `BodyHingeFramework.finrank_span_rigidityRows_induce_add_map_extProj_le`, which takes any
    supports. Four differences, none an error:
    - The chapter drops "connected, every body of degree at least two" from the theorem's
      hypotheses and derives them from simple, two-edge-connected and at least two bodies. That is
      right (`Graph.TwoEdgeConnected` implies connectivity, and a body of degree at most one
      would be a set crossed by fewer than two edges). So the pin's `hG` is partly redundant
      beside `htec`; the Lean change is *unchecked*.
    - The chapter's display (1833–1837) omits the middle term `dim ρ(ker M(0))` of the detail's
      chain (`main-component.tex` 2295–2296). "The first inequality is an equality, and the
      heights on `W` … fill all of `L_{G[W]}(q)`" then needs the reader to reassemble it from the
      sentences before. This is a gap in the sketch, not an error.
    - Two sentences have no counterpart. One says that the homothety moves only `W`, and the
      other that `z(t)` is in general not in `L_G(q(t))`. They are motivation, correct, and the
      "in general" is *unchecked*.
    - The chapter proves inline that deleting the column of `r` loses no rank, where the detail
      cites `lem:extProj-preserves-rank-of-inter`. It is the same statement and argument (a
      constant assignment is a motion).

13. **The detail section is already in points, save one lemma** (read). `sec:main-component-contract`
    works with the lifted points and the planes of the bodies: the curve, the rescaled system, the
    limit, the kernel bound and the magnified rank. Only `lem:pencil-contract-degenerate-rank` is
    in panel normals ("every body of `W` at the normal `n_r`"), together with one sentence of the
    subsection's opening (1936–1940). That sentence points at "the proof of
    `lem:pencil-lifted-one-witness`" for the panel reading, where the definition is
    `def:pencil-lifted-rank`. So the polar form that §5.17 P5 describes is, in this section, one
    node and one sentence.

## A. The environments of `sec:pencil-d-short` and `sec:pencil-d-long`

Users are the `\uses` and `\cref` references outside the node itself (`grep`). "Reached by" is
`scripts/blueprint-deps.py --label`. "Twin" is the `d = 3` node in `main-component.tex`.

### `sec:pencil-d-short` (2348–3539)

The prose before the first node (2350–2463) sets up the step. It covers ranks through joins (the
hinge is `*(b_u ∨ b_v)`), the motions `S`, `ρ` and `Λ`, the count `(⋆)` against `G″`, putting `x₂`
back, the plan, and the notation (stars, forms, annihilators, radicals). The pairing paragraph
(finding 4) closes it. All of it was read. The count matches `sec:main-component-short`'s with `D`
for 6.

| Label | What it says | How it is proved | Uses / used by / pins | Notes |
|---|---|---|---|---|
| `lem:pencil-d-two-stars` | For independent `y, y'`, the lines through them span the kernel of `⋀²K^{d+1} → ⋀²(K^{d+1}/⟨y,y'⟩)`, of dimension `2d − 1`. A form kills it exactly when `y, y'` are in its radical. A nonzero alternating form with `A` in its radical has `dim A + 2 ≤ dim V`. | A basis extending `y, y'`; forms vanishing on a kernel factor through the map; for the bound, `u, w` with `φ(u ∧ w) ≠ 0`. | Uses `def:join`, `def:extensor`; proof `lem:pencil-two-stars` (a comparison only, unbacked), `lem:pencil-d-embedding-join`. Used by `lem:pencil-d-insertion`, `-stars-four`, `-stars-three`, `thm:pencil-d-open-ear-three`, section 8. 7 pins, 2 dead. | Twin `lem:pencil-two-stars`. Findings 4 and 9. Read; all three parts follow. |
| `lem:pencil-d-insertion` | If `W = R + K(y ∨ y')` contains both stars only when it is everything, some `x` with last coordinate 1 has `dim(R + span(y∨x, x∨y')) ≥ min(dim W + 1, D)`. | `x = y` when `W` is everything; otherwise the `d = 3` lemma's proof, unchanged, at a line through `y` or `y'` off `W`. | Uses `def:join`, two-stars; proof `lem:pencil-insertion` (unbacked; the Lean reruns it as `exists_insertion_gain_grade`). Used by both chain theorems. 1 pin. | Twin `lem:pencil-insertion` plus the choice of `x` in `thm:pencil-lifted-open-ear-four`. The `d = 3` lemma is free of the dimension but for its carrier, so one node would serve both. Checked against the Lean statement. |
| `lem:pencil-d-kernel-curve` | For a polynomial matrix `M(y)`, `y` in a vector space, off the zero set of a minor the kernel is least, and every kernel vector `ξ₀` has `ξ₁` with `M(y₀)ξ₁ + M_w ξ₀ = 0` along any line. | Otherwise `r + 1` vectors stay independent at some `t ≠ 0`, and the rank jumps. | Uses nothing. Used by stars-four, stars-three. 1 pin. | No twin. Checked against the Lean statement (parameters in a subspace of a coordinate space). The proof is self-contained, and no source is cited. |
| `lem:pencil-d-stars-four` | `k ≥ 4`: at general points of the chain, `y₁, y₃` are independent, and `ρ + J(y)` is everything whenever it contains both stars, for every `ρ`. | A nonzero form `φ₀` killing `W`, moved to first order along `y₃ + tw`, puts `w` in its radical when `φ₀(w ∨ y₄) = 0`: first `y₄`, then every `w`. | Uses `def:join`; proof two-stars, kernel-curve, `lem:pencil-lifted-fibre-intersection`. Used by `thm:pencil-d-open-ear-four`, section 8. 1 pin. | Twin: the tetrahedron condition in `thm:pencil-lifted-open-ear-four`, which this lemma replaces at `d = 3` (finding 1). Checked (`Sa ≠ ⊥` is the only hypothesis). |
| `lem:pencil-d-stars-three` | `Π_a, Π_b` three-dimensional, `κ = dim(Π_a ∩ Π_b)`, `d + κ ≤ 6`: at general `(y₁, y₃) ∈ Π_a × Π_b` the same conclusion for `ρ + span(p_a∨y₁, y₁∨y₃, y₃∨p_b)`, every `ρ`. | As stars-four, moving `y₁` in `Π_a` and `y₃` in `Π_b`. Then `Π_a + Π_b` is in the radical of a nonzero form, so `6 − κ + 2 ≤ d + 1`. | Uses `def:join`; proof as stars-four. Used by `thm:pencil-d-open-ear-three`, section 8. 1 pin. | Twin: `lem:pencil-bilinear` with `lem:pencil-plane-lines`. Holds at `d = 3` without condition (finding 2). The remark after it (the bound is sharp) was checked. Checked against the Lean statement (`k + κ ≤ 5`, `d = k + 1`). |
| `def:pencil-d-ear-data` | Base data `(q₁, z₁, σ_a, σ_b)`, and ear data `s` giving a picture point and `d − 2` values. The configuration of `s` keeps `V₁`, puts `x₁` in `Π_a` and `x_k` in `Π_b`, and leaves the other interior bodies free. | — | Uses `def:open-ear`, `def:pencil-d-configuration`, `def:pencil-lifting-space`, `def:pencil-ear-data`. Used by `lem:pencil-d-ear-data` and the four-body proof. 3 pins. | Twin `def:pencil-ear-data` (`h_a` becomes `σ_a`). Finding 9. |
| `lem:pencil-d-ear-data` | (1) The heights lie in `L_G` at an admissible picture, and the points are polynomial in `s`. (2) The points range independently over `Π_a`, `Π_b`, `K^{d+1}` (last coordinate 1). (3) A scale-invariant condition that holds generically on the points holds generically on the ear data. | (1) The `d = 3` proof, height by height. (2) Directly. (3) A multihomogeneous component, times the last coordinates. | Uses 5 nodes; the proof uses six, among them `thm:pencil-lifted-main-component` (through the pin `MvPolynomial.exists_mem_eval_ne_zero₂`). Used by both chain theorems. **9 pins.** | Twin `lem:pencil-ear-data` with `lem:pencil-ear-data-picture` (part 1); (2) and (3) are new. (3) checked. Plumbing (finding 9). |
| `lem:pencil-d-ear-data-open` | Along a polynomial parametrization, a rank bound and a span bound hold off the zero set of a polynomial nonzero where they hold. | Minors, as at `d = 3`. | Uses `def:pencil-d-configuration`, `def:join`. Used by both chain theorems. 2 pins. | Twin `lem:pencil-ear-data-open`, the same statement with `K⁴`. A merge candidate, and plumbing. |
| `thm:pencil-d-open-ear-four` | The chain step at `k ≥ 4` interior bodies, every `d ≥ 3`, from `G[V₁]` and `G″`. | Base data where `G[V₁]` and `G″` have their targets; three generic conditions on the ear data; `x₂` put back by insertion and stars-four; the count. | Proof uses 18 nodes. Used by `thm:pencil-d-coverage`, the proof of the three-body step, section 8. 1 pin. | Twin `thm:pencil-lifted-open-ear-four` (`k = 4`): its `m = 1`, `n = 0` case, compiled (finding 1). Counts redone. Findings 7, 3. Formalization note: the factored order (finding 7). |
| `lem:pencil-d-glued-ends` | `G` simple, every degree at least two, `a, b` neither adjacent nor sharing a neighbour. At a general picture with `r ≤ 2`, `dim ρ ≤ r` at every height, every `d`. | `Z⁰(q)`, the lifting planes with `h_a = h_b`, has dimension exactly `3 + def₂(G; a, b)` (the glued graph and `thm:pencil-jj-equality`). Every member is constant on the parts of a best partition, and a part joins `a` to `b`, else `r ≥ 3`. Then `⋀²π` sends `ρ` injectively into the differences. | Statement uses planes-meet (finding 6); proof uses 11 nodes. Used by the three-body step, section 8. 1 pin. | No twin. Read line by line. Checked against the Lean statement: no connectivity is asked, and none is needed. Formalization note: the Lean's route (the split into two parts only). |
| `lem:pencil-d-planes-meet` | At an admissible picture of a graph with a two-body chain, general heights make `dim(Π_a ∩ Π_b) = 3 − min(d − 2, r)`. | The rows `λ_b − λ_a` range over the differences of `G`, which have dimension `r` by an extension along the chain (three independent affine functions); then a minor. | Uses 6 definitions. Used by glued-ends (its statement, for the definition) and the three-body step. 2 pins (one a definition). | No twin (at `d = 3` it says `κ ≥ 2`). Read line by line; checked against the Lean statement. |
| `thm:pencil-d-open-ear-three` | The chain step at three interior bodies, `4 ≤ d ≤ 6`. | As four bodies, with the third condition by a split: `r ≤ 2` gives `dim ρ ≤ 2` (glued-ends, or the common neighbour), so `W` has dimension at most 5, below `2d − 1 ≥ 7`; `r = 3` gives `κ` small and stars-three. | Proof uses 15 nodes, `thm:pencil-d-open-ear-four` among them (unbacked). Used by `thm:pencil-d-coverage` (at `d = 4`), section 8. 1 pin. | Twin `thm:pencil-lifted-open-ear-three`, which this argument also proves (finding 2, compiled). Counts redone, including the "from `d = 7` on" remark. Findings 10(a), 11. |

The formalization notes of this section (two-stars, ear data, the four-body step, glued-ends,
planes-meet) each say how the Lean departs, and each reads correctly against its pin. Only the
four-body step's note carries structure a reader needs (finding 7).

### `sec:pencil-d-long` (3540–4078)

The opening (3543–3583) says: an ear whose joins span adds `(D − 1)(k + 1)`, the placement need not
be over an admissible picture but its heights must lie in every lifting space, and closed polygons
are built rather than written down. It then defines closed `m`-gons. Read and right. "Must vanish"
is a choice (finding 10).

| Label | What it says | How it is proved | Uses / used by / pins | Notes |
|---|---|---|---|---|
| `lem:pencil-d-polygon-normal` | In a closed polygon with independent joins, (1) three consecutive vertices are independent, and (2) a linear map keeping the last coordinate sends them to `P₁, P₀, P₂`, keeping the joins independent. | (1) A relation would give `J_i = −α J_{i−1}`. (2) An explicit affine map in the first `d` coordinates. | Uses `def:join`. Used by `lem:pencil-d-polygons` (its last line only). 2 pins. | No twin (the hexagon at `d = 3` is normalized as written). `d ≥ 2` suffices, as the proof says. Read; the Lean statements have no bound on `d`. |
| `lem:pencil-d-polygon-star` | If `m < D`, some line through a vertex is off the span of the joins. | If the vertices span, every join is in it and `m = D`; otherwise a `2 × 2` minor functional kills the joins but not `Y₀ ∨ u`. | Uses `def:join`, `def:screw-space`. Used by polygons. 1 pin. | Checked against the Lean statement. |
| `lem:pencil-d-polygon-insert` | Over a field with at least four elements, a vertex with last coordinate 1 can be inserted after `Y_i`, keeping the joins independent. | `y(t) = (Y_i + t u)/(1 + tω)`. Independence fails for at most one `t`, and `0` and `−1/ω` are excluded. | Uses `def:join`. Used by polygons. 1 pin. | Read. The remark that at `d = 3` this is `lem:pencil-insertion` at `ρ = 0` is unchecked. |
| `lem:pencil-d-polygons` | For `3 ≤ m ≤ D`, a closed `m`-gon with independent joins, last coordinates 1, normalized at three consecutive vertices. | Induction from the triangle `P₀P₁P₂`: polygon-star, then insert, then normalize. | Uses `def:join`, `def:screw-space`. Used by the cycle and the long chain, section 8. 1 pin. | Twin `lem:pencil-chain-span-certificates` (explicit polygons over every field; here at least four elements). |
| `lem:pencil-d-polygon-collapse` | A cycle on `m ≥ D` bodies, or a chain with `k ≥ D − 1`, placed on a closed `D`-gon (bodies `D − 2, …` at one vertex), has `D` distinct edges carrying `J₀, …, J_{D−1}`. | An index check. | Uses `def:join`. Used by the cycle and the long chain. 7 pins, 1 dead. | Twin: the placements in the proofs of `thm:pencil-lifted-cycle` and `-open-ear`. Finding 5. The map `π_m` is the formalization's device. |
| `thm:pencil-d-cycle` | The general configuration of a cycle attains in dimension `d`. | Placement on a polygon or a collapse; heights impose nothing on a cycle; the rank is `(D − 1)m − D + λ` against `tgt ≤ (D − 1)m − D + min(m, D)`. | Uses `def:pencil-d-lifted-rank`; proof uses 13 nodes. Used by `thm:pencil-d-coverage`, `main-component.tex` 973, section 8. 2 pins. | Twin `thm:pencil-lifted-cycle`: its `m = 1` case, compiled (finding 1). Count redone. Formalization note: one placement, not two cases. |
| `thm:pencil-d-open-ear-long` | The chain step at `k ≥ D − 1`, from `G[V₁]` alone. | `V₁` at `P₀`, `x₁` at `P₂`, `x_k` at `P₁`, so the heights vanish on `V₁ ∪ {x₁, x_k}` and lie in `L_G(q)` at every admissible `q`. Lift `G[V₁]`'s generic height, then the count. | Proof uses 12 nodes. Used by `thm:pencil-d-coverage`, section 8. 2 pins. | Twin `thm:pencil-lifted-open-ear`: its `m = 1` case, compiled (finding 1). Count redone. Whether the pin uses connectivity is unchecked. |

### The two sections as a whole

**The order a reader needs, against the order of the text.** The chain steps in dimension `d` turn
on two ideas. (i) The step of `d = 3`, unchanged: base data where the smaller graphs have their
targets, a general chain over them, `x₂` put back on a line through a neighbour's point, and the
count against `G″`. (ii) One question of linear algebra that the dimension changes: when must a
span containing the lines through two points be everything? A reader needs (i) once, then (ii) in
its two cases. At four or more bodies, `y₃` is free and stars-four answers for every `ρ`. At three,
the room the planes of the ends leave decides (stars-three), and where it does not, a bound on `ρ`
from the plane (glued-ends, planes-meet) takes over. The parametrization (the ear data) and the
semicontinuity are plumbing, wanted last or in a formalization note. The text gives the step's
overview in its opening. It then gives all of the linear algebra (two-stars, insertion,
kernel-curve, stars-four, stars-three), then the ear data, then the four-body step, which carries
(i) in its proof. Glued-ends and planes-meet come only after that step, then the three-body step.
(i) is never stated as a result, so the three-body step points into the four-body step's proof
(finding 7). A rebuilt order is: (i) as a node, then the stars question, then four bodies, then
three bodies with its two plane lemmas, then the plumbing. With findings 1 and 2, the same nodes
serve `d = 3`. `sec:pencil-d-long` is already in a reader's order (polygons, collapse, cycle, long
chain); polygon-normal could follow insertion, as it is used only at the end of the polygons'
proof.

**What the new chapter's section 8 already tells, and what it leaves.** Section 8 (3259–3447) tells
the following, in the proof's order and correctly against these sections: the cycle's
`min(m, D)` independent vectors, the polygons built a vertex at a time, and the collapse; the
long chain's range `k ≥ D − 1` and the four-body step's range; the codimension `binom(d−1, 2)` of
two stars; what stars-four and stars-three conclude, with `κ`; the split on `r`, with glued-ends'
conclusion, the common-neighbour case and the count `5 < 2d − 1`; planes-meet's
`κ = 3 − min(d − 2, 3)` and the table of `d + κ`; and the put-back. It leaves to these sections:
the proofs of two-stars, kernel-curve, stars-four and stars-three (the first-order argument);
insertion's proof; the ear data and the semicontinuity; glued-ends' proof (the glued graph, the
best partition, the injectivity of `⋀²π`); planes-meet's proof (the extension along the chain);
the polygon construction (the excluded values, the four field elements); the long chain's
zero-height placement and its count; and the sharpness of `d + κ ≤ 6`. One sentence of section 8
would change under finding 2 (3404–3406, the three-body step at `d = 3`).

## B. The contraction, sentence by sentence

Chapter: `pencil-theorem.tex` 1683–1860, with the restated bound (508–521). Detail:
`main-component.tex` 1880–2378. Under the polarity at `d = 3` a lifted point `p_v` is the normal of
the panel of `v` in the formalization's reading (`def:pencil-lifted-rank`), and the rank is the same
in both readings (`lem:pencil-config-point-join-rank`).

| Chapter (line) | Detail node and step | Same statement? |
|---|---|---|
| 1683–1685: KT Lemma 6.3, carried out on lifted pictures | Opening, 1896–1904 | Yes. The page ranges differ (pp. 674–675 against pp. 673–675); both are unchecked against the PDF. |
| 1687–1699: restated theorem. `K` infinite; `G` simple, two-edge-connected; `W` rigid (at least two bodies, `def₃(G[W]) = 0`), not all of `V(G)`; no body outside `W` adjacent to two of `W`; `r ∈ W`; additivity; the proposition at `G[W]` and `G/W` | `thm:pencil-lifted-contract-additive`; pin `Graph.HasLiftedRank.of_additiveContract` (`hG`, `htec`, `hr`, `W ⊂ V(G)`, `2 ≤ |W|`, `hdef3`, `hadd`, `hatt`, `hH`, `hc`; `Finite α`, `Finite β`, `Infinite K`) | Yes, but the chapter drops "connected, every degree at least two" and derives them (1706–1709; finding 12). Field, finiteness, simplicity and the bodies are carried over. |
| 1701–1716: `G[W]` and `G/W` satisfy the hypotheses; a planar-rigid `W` is additive and the proposition holds at `G[W]` | `lem:pencil-contract-standing-rigid`, `lem:pencil-contract-standing`, `cor:pencil-lifted-contract-rigid` and its proof | Yes. |
| 1724–1728: the block-triangular bound for every body-hinge framework | `lem:block-rank-contract`, now for every body-hinge framework (slice 3a); pin `BodyHingeFramework.finrank_span_rigidityRows_induce_add_map_extProj_le` (any supports `supp`) | Yes, at node and pin. |
| 1729–1732: the deficiency ranks add | Theorem proof, "A good parameter" (2336–2339), `lem:pencil-contraction-deficiency`, `lem:reduction-measure` | Yes. |
| 1732–1735: the picture off the scheme's polynomials and the lifting-dim polynomials of `G[W]` and `G/W` | "The picture" (2264–2275): five polynomials | Yes. The chapter takes `G`'s lifting-dim polynomial where the detail takes the main-picture polynomial; the two are equivalent by the remark after `rlem:pencil-theorem-one-witness`. |
| 1736–1741: one lifted picture at `dim L = 3 + def₂(G)` suffices; the picture is one of a curve | `lem:pencil-lifted-one-witness`; opening 1914–1926 | Yes. |
| 1743–1748: the curve `q(t)` | `def:pencil-contract-lifting-system` | Yes. |
| 1748–1755: the shrunk heights `z(t)`, the homothety, the rank of `G[W]` kept | `def:pencil-contract-lifting-system` (`z(t)`); `lem:pencil-contract-magnified-rank` (the linear map of `K⁴`) | Yes. The homothety is the detail's linear map in homogeneous coordinates. |
| 1755–1760: `z(t)` in general not in `L_G(q(t))`; the heights come from a system | None | Motivation, correct. "In general" is unchecked. |
| 1760–1765: at `t = 0` every body of `W` is at `(q_r, 0)`; the polar of KT's choice in Claim 6.4 | Opening 1935–1940 ("every panel of the core is then the panel of `r`; Katoh and Tanigawa make the same choice") | Yes, under the polarity: same point against same panel. |
| 1765–1773: hinges at `t = 0` are those of `G/W`; the rows of `R_W` are those of `G/W` with `r`'s column deleted, and the deletion loses no rank | `lem:pencil-contract-degenerate-rank` and its proof (collapsed placement; `lem:extProj-preserves-rank-of-inter`) | Yes, under the polarity. The lemma is stated in panel normals ("every body of `W` at the normal `n_r`"), and the chapter's inline argument is that lemma's. The lemma's hypothesis that the hinges of `G/W` are nonzero is left implicit; it holds at an admissible picture. |
| 1773–1779: semicontinuity gives the rank near `t = 0`; KT eq. (6.9) from genericity | The proof of `lem:pencil-contract-degenerate-rank`; the paragraph before it (2170–2174) | Yes. |
| 1781–1803: the lifting equations over `q(t)`, the magnified frame, the equation multiplied by `t` | `def:pencil-contract-lifting-system` (the weight `ω(v, w)`) and the paragraph after it (2050–2061) | Yes. The display is the weight, recomputed. The chapter adds the coordinates of `w` in the magnified frame. |
| 1804–1809: `M(0)` is defined; at `t = 0`, `w` is on the parallel plane through `(q_r, 0)`; the core rows do not depend on `t` | The paragraphs after the definition (2050–2069) | Yes. |
| 1809–1811: at `t ≠ 0` the solutions are exactly `L_G(q(t))` | `lem:pencil-contract-lifting-kernel` | Yes. The detail has the first half at every `t`. |
| 1812–1816: at `t = 0`, the heights on `W` are in `L_{G[W]}(q)`; solutions vanishing on `W` give heights of `G/W`; conversely, a height of `G/W` vanishing at `r` comes from a solution | `lem:pencil-contract-kernel-bound` (1) and the proof of (2); `lem:pencil-contract-limit` | Yes. The converse needs "no body outside `W` adjacent to two of `W`", which is in the theorem's hypotheses (the limit lemma uses it for the constant coefficient). |
| 1818–1821: the polynomial section, provided the kernel does not jump | Opening 1945–1948; `lem:pencil-polynomial-section` | Yes. |
| 1822–1825: below, `dim ker M(t) ≥ dim L_G(q(t)) ≥ 3 + def₂(G)` and no larger than at 0 | Theorem proof, "The kernel at the end of the curve" (2277–2291) | Yes. The detail gets "no larger than at 0" by the section through the zero solution. |
| 1826–1838: above, the display | `lem:pencil-contract-kernel-bound` (2); the theorem's second chain (2294–2297) | Yes, with the middle term `dim ρ(ker M(0))` omitted (finding 12). |
| 1838–1842: the bounds meet; the heights on `W` fill `L_{G[W]}(q)`; additivity is used only here | Theorem proof 2298–2301 | Yes. The middle term is needed for "fill" (finding 12). |
| 1844–1855: two open conditions at `t = 0`; a common solution | "Two open conditions" (2303–2313); `lem:pencil-rank-scale-shift` for `z'_r = 0` | Yes. |
| 1855–1860: carried along the curve; the count; one witness | "The curve", "A good parameter" (2315–2340) | Yes. The detail's formalization note says the Lean asks only that `q(t)` be admissible. |

`fig:pencil-contraction-curve` (1862–1877) has no counterpart in the detail section, which has no
figure.
