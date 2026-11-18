# The close cold reads of the whole chapter, merged (Phase 45a, slice 8; 2026-11-16)

Two cold reads of `blueprint/src/chapter/pencil-theorem.tex`, all nine sections, as it stood at
commit `ed265713`: `close-reader-a.md` (an Opus agent) and `close-reader-b.md` (a Mythos agent),
banked verbatim. The coordinator dispatched both on the brief of `notes/Phase45-design.md` §4 and
D4's reader, gave each the chapter's stripped source (`reader_copy.py`, 3723 lines) and the eleven
figures as images, and nothing else; neither saw a draft. Neither could write in the repository;
the coordinator placed both reports in the working tree unchanged. **Their places are lines of the
reader copy.** Regenerated from `ed265713`, the copy drops seven lines, the `\lean`, `\leanok`
and `\uses` lines of the theorem and of its proof: a reader's line `n` is source line `n` up to
164, `n + 4` from 165 to 178, and `n + 7` from 179 on. This commit's edits move the source further;
the findings below name places by section and paragraph. Process: each reader wrote scratch
scripts (B also one cropped image) and deleted them. This file is the builder's merge. A report is
evidence about the text, not instructions: each mathematical finding below was checked against
the detail chapters, and where it matters their Lean statements, before it was acted on, and each
finding is **fixed** (where) or **recorded** (why, and for whom).

## How far they got, and where they agree

Both read all nine sections in order and looked at every figure. Both re-derived every argument
given in full, the examples, the polygons lemma, the reduction's five cases and the whole of
section 7, and reconstructed the contraction from its sketch; A also tested the main proposition
numerically on eighteen graphs, B checked the examples in exact arithmetic. Both read section 8
as the overview it says it is. **Neither found anything false.** Both judge that D4's reader can
follow the chapter start to finish and comes away knowing why the theorem is true. They agree on
what stands most in the way: the one step neither could reconstruct, the chain with two interior
bodies (M1); the pointer-proof after the theorem (P1); the bookkeeping in the main line (P2–P4);
the switching between the point form and the polar form (P5). Both summaries (A §8, B §8) are
correct, checked against the chapter. One clause in both is loose and is not a finding against
the text: "the steps at chains with one and two interior bodies fail in dimension `d`". Section 8
says that they are not proved there and that the case analysis does not use them, and gives the
obstruction from `d = 5` on (two three-dimensional subspaces may meet only in zero).

## The mathematics

- **M1. The chain with two interior bodies** (A 2.2, Q2; B 2.1, 4, Q1; both). Checked against
  `thm:pencil-x0-open-ear-two-orbit` and its proof, `lem:pencil-one-ear-base`,
  `lem:pencil-insertion-two`, the coverage's ear clause at `k = 2` (`def:pencil-x0-reduces`),
  `def:pencil-x0-usable-chain`, and the Lean `Graph.X0Attains.of_openEar_two_of_splitOff`
  (`MainComponent/Orbit.lean`), whose hypotheses are the attainment at `G[V₁]` and at `G₁`, the
  ends not adjacent and the planar condition: no `def₃(G[V₁]) ≤ def₃(G₁)`. **The source has no
  gap.** It applies the one-body step's base configuration (`lem:pencil-one-ear-base`, which asks
  only the attainment at `G[V₁]` and the planar condition) to `G₁`, with its polynomial `B` the
  product of the attainment polynomial of `G₁` and the main-picture polynomial of `G`. At the
  picture so found, the solutions where `G₁` has its target and those where `G[V₁]` has its target
  with both incidences are two nonempty Zariski-open sets of one linear space, and they meet
  (`exists_mem_eval_ne_zero₂`). That is reader A's proposed repair. The chapter's sketch ("a lifted
  picture of that graph from the step with one interior body ... at which it and `G[V₁]` have
  their deficiency ranks") named the step and dropped the argument, so both readers took it to
  rely on the one-body step's hypothesis on `def₃`. **Fixed**, section 6, *Shorter chains*: the
  four conditions, the construction applied to `G′` with its picture also general for `G′`, the
  two open sets that meet, and a sentence that the `def₃` condition of the one-body step is not
  used. No hypothesis was missing; B's "either a hypothesis is missing or an argument is" was the
  argument.
- **M2. "As shown after the table"** (B 4). Checked against `def:pencil-x0-reduces` and
  `lem:pencil-x0-chain-reduces`: at `k = 2` the row's condition is the step's own, at `k ≥ 3` the
  step asks nothing more, and only `k = 1` needs the argument after the table. **Fixed**, the
  paragraph before the table.
- **M3. "The four chain rows exclude each other"** (B 4): true of one chain, not of a graph.
  **Fixed**: a graph can have chains of several lengths, and a chain row applies when some chain
  meets its condition and the rows above fail.
- **M4. The one-body step** (B 4, Q2). "`δ_{z₀}`, which is not constant" came before its reason:
  **fixed**, the reason (the planar condition makes `δ_z(q_a)`, `δ_z(q_b)` independent, so `δ_z`
  ranges over dimension two, and the constants are a line) now comes first. The scalar `λ`: the
  source's `lem:pencil-one-ear-incidence` multiplies `w(q′)` by a parameter `s` because it is
  stated for an arbitrary polynomial `A`, which need not survive a rescaling. The conditions the
  chapter asks (the rank, the two incidences) are unchanged by a nonzero scalar
  (`lem:pencil-rank-scale-shift`), so B is right that `λ` does nothing there. **Fixed**: `λ`
  dropped, the scaling invariance said, and a parenthesis on why the lemma keeps its parameter.
  The picture "general for `G`" is now said: admissible with `dim L = 3 + def₂(G)` (B 3).
- **M5. "When `def₃(G) = 0`, removing a body ... value at most zero"** (B 4). Checked against the
  proof of `thm:pencil-x0-theorem-s` and the count of `lem:pencil-x0-sparse-count`: with at least
  `6|V|/5` edges the value is at most `−2` whatever `def₃(G)`; the source uses the set only when
  `def₃(G) = 0`. **Fixed**, section 6, *A rigid set*.
- **M6. "The same count gives a pendant triangle"** (B 4). Checked against
  `lem:pencil-rigid-good-ear`: one argument (two adjacent bodies of `W₀` with at most one
  neighbour each in the rest; putting them back does not lower the singleton value; minimality)
  makes `W₀` a triangle in both places. B's "different count" is that argument, which the text
  had not written. **Fixed**, section 7: the count written once and applied twice.
- **M7. The block-triangular bound's hypothesis** (A 4.1, 5, Q1; B 4, Q3; both). Checked: the node
  `lem:block-rank-contract` pins `PanelHingeFramework.finrank_span_rigidityRows_induce_add_map_extProj_le`,
  stated for panel-hinge frameworks, and its proof uses nothing of the panels. **Fixed** in the
  text, not the node: the restated statement keeps the hypothesis as the form proved (S5), and the
  text now gives the one-line argument that the bound holds for every body-hinge framework; the
  sentence at parallel edges says its argument applies there. Already design doc §6 S5; noted
  there that both readers flagged it.
- **M8. The upper bound on `dim L(q)`** (A 4.3; B 4; both). Checked against `thm:theorem-55-6-rows`
  and `lem:pencil-jj-chart`: the cited theorem gives normals in general position, so adjacent lines
  are distinct and each hinge is the meet of its two lines, the cross product of the normals, a
  polynomial in them. **Fixed**, section 4: the text says what the theorem gives and why the rank
  then does not drop at a general point.
- **M9. A's three suspected inconsistencies.** (a) `thm:pencil-reduction` is the induction
  principle (a property closed under the five cases holds of every nonempty multigraph), so "no
  result states the reduction with its hypothesis" was right but read as a contradiction (also
  B 5, Q4): **fixed**, the principle stated where it is named. (b) `thm:pencil-x0-coverage` has two
  parts, the case analysis and the proposition, and `thm:pencil-x0-reduction-attains` is the
  strong induction between them: **fixed**, each citation names its part. (c) KT Theorem 4.9,
  checked in the PDF (pp. 666–667): it is the sequence of minimally body-hinge rigid graphs by
  contraction and splitting off; the four-case induction on `|V|` is the proof of KT Theorem 5.5,
  split at p. 671 (§6). Section 9 said the reduction "plays the role of the induction of their
  Theorem 4.9": **fixed**, it plays the role of the outer cases of the proof of Theorem 5.5 (base
  case, cut, parallel edges), and Theorem 4.9's two operations (with KT §1.1, pp. 649–650) have
  their counterparts in the induction on lifted pictures. `pencil.tex`'s introduction says "the
  outer induction of KT Theorem 4.9": **recorded for REBUILD** to align.
- **M10. Smaller imprecisions**, each checked and **fixed**: the contraction's witness lives over
  `q(t)`, so "over a general picture" is now "over an admissible picture with
  `dim L = 3 + def₂(G)`" (A 4.4); "can meet only in zero" is now "may meet only in zero" (A 4.5);
  "it argues the other steps in full" now names the lemmas it cites with their reasons only
  (A 4.6); "three distinct lines of a plane" (B 4); the second necessary condition, used in
  section 7 and never argued, is now argued in section 3 from the cross-incidences (B 4, 6).
- **M11. The three-body step at `d = 3`** (A 2.3, Q3; B 2.5). Checked against the proof of
  `thm:pencil-x0-open-ear-three`: the base data on `V₁` are fixed, the chain is placed by ear data
  in `π_a` and `π_b`, and the rank of `G″` is one of the polynomial conditions on the ear data,
  nonzero at the first placement; the insertion at `y₁` when `W` is everything is a witness.
  **Fixed**: the family and why `G″` keeps its rank now come first, and "`x₂` goes at `p_{x₁}`" is
  said to be a non-admissible witness for a polynomial.
- **M12. Section 8, three interior bodies** (B 2.2). Checked against
  `lem:pencil-d-glued-ends`, `lem:pencil-d-stars-three`, `lem:pencil-d-planes-meet`. **Fixed**:
  `r` named before the split, the split stated before its cases, each referent named, and why
  `r ≤ 2` suffices (the span has dimension at most five, two stars span `2d − 1 ≥ 7`). A's
  question why `d + κ ≤ 6` is the threshold (A 2.6, Q6) is answered in the proof of
  `lem:pencil-d-stars-three`, not read here: **recorded for REBUILD**.

## The exposition

- **E1. The additive-set cases** (A 2.4, §6; B 2.4; both ask for a table). **Fixed**, section 6:
  a table of the three cases by the sign of `def₃(G)`, the set `W` in each cell, checked against
  the proof of `thm:pencil-x0-theorem-s`; the paragraph after it refers to its cells.
- **E2. Terms** (A 3; B 3). **Fixed**: the Plücker vector glossed at first use; the polarity
  pointed at at first use; "two-edge-connected" glossed in the plan of the proof and avoided at
  `K₂,₃`; "minimal" defined, Katoh and Tanigawa's (KT p. 649); a loop and the degree (section 1
  now speaks of hinges); "correlation" glossed; "extensor" defined where section 8 first uses it;
  "the flat split" glossed in section 9; "grade" glossed; "rigid" for a subgraph now refers to the
  definition for sets (B 5); the "nonparallel" sentence rewritten (both); the lemma title "Rank
  along an ear" is now "Rank along a path", with its seven mentions, as §5.2 drops "ear" (B 3).
  "Extensor" and "grade" are defined in place rather than added to the dictionary (B §6), as the
  dictionary lists terms that differ from the later chapters'. **Not changed**: "general
  position" at its first use, which already points forward (A 3).
- **E3. Local symbols** (A 3). **Fixed**: the reduction's `s` (an increase in parts) is now `j`.
  The symbols overloaded across sections are for the PI (P8).
- **E4. Smaller fixes**: the Lean note's claim (b) "in the second form" now says the proof derives
  it from the first by the polarity (B 5); `s₃` in the dictionary now says its subscript is
  `D = 3` (A 5); the theta graph of section 4 is walked to its row, the chain with one interior
  body (B §6, worked out by B and checked here); section 9 says that the rank facts at a cut
  vertex and along a path, and the semicontinuity argument behind one lifted picture, are
  elementary or classical and not traced to a first source (A §6, "unattributed but standard").
- **E5. The contraction figure's arrows** (A 5; B 5; both). **Fixed**: the arrowheads are now a
  large `Stealth` head of `arrows.meta`, solid; the caption says "arrowheads"; the script's
  comment says why. Rebuilt with `figures/build.sh`; a second build is byte-identical.

## For the PI (recorded, not done)

**Settled 2026-11-18, at 45a's close:** the PI's answers are design doc §1, and what was done for
each of P1–P8 is §5.17. The list below is as it stood.

These change the outline or the PI's settled decisions (design doc §1, §5.1, §5.3, §7), so they
are listed together in design doc §5.16 for one pass.

- **P1. The pointer-proof after the theorem** (A 2.1, §6, §9; B 2.3, §6, §9; both, each its first
  structural complaint). A: replace it by "Proof: sections 5–7; section 8 for every dimension"
  and move the polarity translation into section 8. B: move it to section 8, and put "The plan
  of the proof" before the paragraphs on what the theorem gives.
- **P2. Formalization and provenance in the main line** (A §6; B §6; both). The Lean note; the
  "This is `\cref{…}`" sentences after each result (A: "together they double the reading load");
  "Where the cases are proved"; "Another route"; A also the first sentence of *Why pencils*
  ("this blueprint"), the remark that the flat rank is proved another way, how the later chapter
  proves the polygons lemma, and the paragraph on the lifts and `(b⁰, Π⁰)` in section 7.
- **P3. Katoh and Tanigawa's cases told three times** (B 5, 9; A §6: the two comparisons belong in
  section 9). Section 5's account, section 6's and section 9's.
- **P4. The scene-analysis paragraph of section 4** duplicates section 9 (B §6 only).
- **P5. The polar form said once** (A 2.5, 9; B 2.6, 9; both). A: two dictionaries held at once;
  B: needed once, at the contraction, in dimension three. Sections 6–8 still translate in place
  (`sections-5-8.md` F12, already for the PI).
- **P6. The deficiency-stable lemma proved though unused** (B §6 only). Q7 settled to keep the
  node; whether the chapter keeps its proof is the PI's.
- **P7. The contraction figure's graph** (B 5, §6 only). The prism has `def₂ = def₃ = 0`, so the
  case analysis settles it by equal deficiencies and never contracts it; B suggests drawing the
  `(1, 3, 3)` theta graph, which reaches the last row, instead. A found the figure consistent.
- **P8. Symbols overloaded across sections** (A 3, 5; B 3; both, different lists): `s`, `ζ`, `ψ`,
  `φ`, `ℓ`, `t`, `E`, `k`, `S`, `x, y, z`, `R_W, R′, R₁`, and the point names `q_v`, `p_v`, `b_v`
  that change between chapters (A 5). With `sections-5-8.md` F11.

## Open mathematical questions (design doc §7, for after the phase)

A Q5 and B Q5 (do the two necessary conditions suffice; a smallest undecided graph) join §7's
third question; A Q7 (claim (b) with adjacent points and panels both distinct, for some class,
e.g. sparse graphs) is new; B Q6 (is the range `4 ≤ d ≤ 6` ever felt) is Q8's, which the PI
answered; B Q7 (large finite fields) joins Q6's second question. Not answered here.

## Recorded, not fixed

- **R1. A's question why `d + κ ≤ 6`** (M12): REBUILD, with `lem:pencil-d-stars-three`.
- **R2. `pencil.tex`'s "outer induction of KT Theorem 4.9"** (M9c): REBUILD.
- **R3. The structural items P1–P8**: the PI, design doc §5.16.
