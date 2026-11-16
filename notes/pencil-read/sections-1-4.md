# The cold read of sections 1–4, merged (Phase 45a, after slice 4; 2026-11-15)

One cold read of `blueprint/src/chapter/pencil-theorem.tex`, sections 1–4, as it stood at commit
`18fbecd3`: `sections-1-4-reader.md`, banked verbatim. The reader was a fresh agent dispatched by
the coordinator on the brief of `notes/Phase45-design.md` §4, given the chapter's stripped source
(`reader_copy.py`) and the seven figures as images rendered from `blueprint/src/figures/*.pdf`, and
nothing else. It could not write files; the coordinator took the report unchanged from its final
message. **Its places are lines of the reader copy**: at `18fbecd3` the source line is the same to
151, four more from 152 and seven more from 165. This file is the builder's merge. The report is
evidence about the text, not instructions: each mathematical finding below was checked before it
was acted on, and each finding is **fixed** (where) or **recorded** (why, and for whom).

## How far it got

All four sections in order, at referee speed. It re-derived every argument given in full, checked
every number of the examples by hand and with exact rational arithmetic, and looked at every
figure; it took the results of the later chapters on trust. Its summary of the theorem, the plan
and the lifting (report §7) is correct. It found one false statement (F1) and no error in a proof,
and judged that a rigidity theorist can read the four sections start to finish. What stood in its
way, most serious first: the theorem's proof and formalization note (F2), nondegeneracy without
motivation (R1), formalization meta-text (F10, F12) and notation that changes roles (F9, F13).

## The mathematics

- **F1. "Claim (b) fails for multigraphs with parallel edges" is false as a universal** (4.1).
  Checked: the triangle with one edge doubled has deficiency zero, and giving both copies one hinge
  in either realization of the triangle keeps the rank twelve. **Fixed**, section 1, *Parallel
  edges*: (b) does not extend to all multigraphs; the doubled triangle satisfies it, two bodies
  joined by two edges do not. Which multigraphs satisfy (b) (Q5): **recorded** for the PI, design
  doc §7, Q6's list of questions for after the phase.
- **F2. Which form of (b) each result gives** (2.1, 2.2, 4.3, Q1). Checked consistent:
  `cor:pencil-d-conditioned-pair` asks independent normals at adjacent bodies
  (`def:pencil-d-distinct-motive`), the first form; the pinned `def:pencil-distinct-motive` asks
  distinct points, the second; `lem:pencil-d-rank-agrees-three` passes between them by the
  polarity; section 4's proposition gives the second directly. **Fixed**, the theorem's proof: what
  a pencil realization in dimension `d` is, what the theorem in every dimension claims, that it
  gives the first form and why (its lifted points are panel normals), its nondegeneracy written out
  at `d = 3` (conditions (i)–(iii) with points and panels exchanged), and which lemma turns each
  into the chapter's form. The formalization note says in plain words which form the Lean
  statement uses and what its two statements are. The full statement in dimension `d` stays
  outline 8's (slice 6).
- **F3. The route at `K₄` fails only if every minimal subgraph is a 4-cycle** (4.5). Checked: a
  spanning subgraph with at most three edges has deficiency at least 3 (singletons); one with four
  edges is a 4-cycle or a triangle with a pendant edge (deficiency at least 1); one with five or
  six contains a 4-cycle. **Fixed**, section 3, the `K₄` paragraph.
- **F4. The explicit `K₂,₃` realization already has the deficiency rank 24** (4.6). Checked by
  the ear formula: `p_a, p_x, p_b, p_y` are a basis, so the 4-cycle `a x b y` has rank 18 and
  constant motions, and the path `a z b` adds `10 + 2 − 6`. (The reader's route, through the
  relative screws along the three paths, checks too.) **Fixed**, section 3: the rank argued, claim
  (c) no longer invoked for it, the caption says rank 24.
- **F5. Two hypotheses stronger than the mathematics needs** (4.4, Q4): no loop at the cut
  vertex's deficiency (`lem:deficiency-cut-vertex`; a loop never joins two parts), and panel-hinge
  at the block-triangular bound (`lem:block-rank-contract`; the rows of `G[W]` vanish outside the
  columns of `W` in any framework). Both checked. **Kept** in the restated lemmas as the forms
  proved, each with a sentence saying so and that the proof uses no other case; **recorded** as
  S5, design doc §6, for REBUILD and the PI. The third, "a rigid set other than `V(G)`", is
  harmless and is the node's and KT's form: kept, nothing to record.
- **F6. "Parallel" in projective space** (4.2). **Fixed**: KT's "nonparallel" glossed at first
  use (no two panels parallel in affine 3-space, `def:panel-nonparallel`), with the consequence
  the polarity uses, adjacent panels distinct; *Claim (c)* says "parallel in affine space".

## The exposition

- **F7. The plan** (2.3, Q2 in part). "The second part" twice; "a suitable picture" now the two
  conditions of an admissible one; the plan says the proof is written in dimension three and in
  every dimension; "Claims (a) and (b) do not use" claim (c) (checked: `thm:pencil-d-generic` is
  not in the dependency closure of `thm:pencil-d-realization-theorem`). **Fixed**.
- **F8. Where each rank fact is used** (2.4). **Fixed**: one sentence before them. KT eqs.
  (6.4)–(6.5) stay, a citation.
- **F9. Notation across chapters, and why the polar form** (2.5, Q1). **Fixed**: the *Notation*
  paragraph says `q` is a picture from section 4 on and what the later chapters write; section 4
  says why the polar form: it is the form that extends to every dimension.
- **F10. "The flat split", "the formal proof"** (2.6). **Fixed**: one sentence, with references.
- **F11. The one-witness lemma** (2.7, 4.7). **Fixed**: the two hypotheses said to agree; two
  sentences on the linear system behind Cramer's rule. The normals' rescaling (4.7) now says why
  it changes nothing: it changes no panel.
- **F12. Terms used undefined** (§3). **Fixed**: hinges in general position (preliminaries), KT
  (introduced), "pins" and "ambient set" (formalization note rewritten), "this project" and
  "formalized" (*Why pencils*), "a general picture" in section 3 (a reference to section 4).
- **F13. Symbols with two meanings** (§3). **Fixed**: `P` is a partition only (the polynomials
  became "a general picture", the plane framework "the planar framework of `q`"); the numbers of
  parts `p` and `m` became `|P|`; the hinge `h` of a caption became `π_u ∩ π_v`. **Kept**:
  `d_G(P)`, KT's notation.
- **F14. Small items.** Plücker vectors at the polarity, the flat pencil, the minimum degree at
  the flat rank, the proposition's class against the reduction's, the circular caption:
  **fixed**. "At least three members in every closed neighbourhood" and "degree at least two" are
  now one phrasing, the equivalence said once. `\Q` is a macro of the preamble: no change.
- **F15. The figures** (§5). **Fixed**, through `build.sh`: the cross-incidences and `K₂,₃` drawn
  as folds, one panel upright and one level, so that the two panels are seen to differ; the
  `K₂,₃` caption no longer describes the panels of `x`, `y`, `z`, which are not drawn (the text
  does); the triangle's hinges drawn past its panels, so that they read as lines; the lifted
  picture's `q_b` moved, so that the hinges at `v` do not look collinear.

## Recorded, not fixed

- **R1. Why conditions (i)–(iii)** (Q2, §8.2). Outline 7's, slice 6. **Answered** in section 7,
  *What the conditions ask* (design doc §5.11).
- **R2. Is the restriction to lifted pictures without loss?** (Q3). The reader's claim: a pencil
  realization with adjacent points distinct, and no body whose hinges all coincide, becomes a
  lifted picture after a projective change of coordinates. *The builder's check, not formalized*:
  true when every body has degree at least two, as each panel is then spanned by the points of its
  closed neighbourhood; take a plane at infinity missing every point, and a vertical direction on
  it that lies in no panel (so on no hinge). A sentence in section 4 would answer it, but no node
  carries it: for the PI at the next stop.
- **R3. A modified route of Katoh and Tanigawa at `K₄`** (Q6): realize the subgraph below its
  own deficiency rank. Section 3's realization of `K₄` is exactly that (the 4-cycle at rank 17).
  Why the proof does not go this way in general belongs to outline 5's "why the induction runs
  over every multigraph": slice 5.
- **R4. Whether the two necessary conditions suffice, and finite fields** (Q7, Q8): already on
  design doc §7's list for after the phase.
- **R5. Prior work, and "planar bonding"** (Q9). The chemists' phrase is gone ("the bonds at each
  atom lie in one plane"). Where the search for prior work was made is outline 9's account of the
  sources: slice 7.
- **R6. Formalization meta-text** (§8.3). What remains is the convention for restated statements
  (`blueprint/AUTHORING.md`), one sentence naming each node: kept.
- **R7. The proof, the reduction and the main induction by reference** (4.7): expected here;
  slices 5 and 6 argue them.
