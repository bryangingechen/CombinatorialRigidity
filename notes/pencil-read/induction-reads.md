# The reads of the two induction chapters, merged (Phase 45d, item 11; 2026-12-22)

Two reports on `pencil-induction.tex` ("I") and `pencil-cases.tex` ("C") as they stood at
`4c0368dc`, banked unchanged: `induction-reader-a.md` ("A", the cold reader of design doc §4) and
`induction-reader-b.md` ("B", who read against the PI's six rounds). **The readers' places are
lines of the reader copies**, which `python3 notes/pencil-read/reader_copy.py OUTDIR FILES`
regenerates at `4c0368dc`. This file names places by subsection and node. "A 1" is A's section 1,
"B R3" B's round 3, "B 2.4" item 4 of B's section 2.

**Neither reader found a false theorem or a false proof step.** A computed the seven theta graphs,
82 further graphs, the polygons over six fields and the four placements at two interior bodies; B
the theta graphs, the polygons and 549 graphs for "whose ends are not adjacent". Both name: the
word "additive" with two meanings; "a picture as in part (1) of a step" used as a term; a chain that
"meets the condition of its row", which cannot be read without a table; `lem:pencil-join-flat` in the
wrong subsection; the reason for "dimension three only", which left out `d = 4`; the set-up of the
two star lemmas told twice; the first five cases told twice.

The PI had read neither chapter, so both were redrafted whole and not patched. Counts, before and
after: I 3,404 lines, 26,912 words, 177,025 bytes; 3,425, 27,118, 178,801. C 1,205 lines, 9,170
words, 63,175 bytes; 1,091, 8,295, 57,498, with two new examples in it.

## Fixed

**The induction and its cases**

- B R1, B 2.3, A 4.8: the subsection "The induction" now states it, as cases (1) to (7) with the two
  base cases first, says in which order they are taken, and says what a base case and a step are.
  C's opening and its first subsection list the same first five cases, and each is argued once
  (A 7, B 4), for every `d ≥ 3`.
- A 1, B R3, "part (1) of a step": "How a step is proved" has the picture, the heights and the count,
  and the property that was cited is a display, `eq:pencil-subgraph-general-heights`, with its proof.
  B's I:47–48, which could not be parsed, is gone: "Subgraphs" says it before the lemma.
- B R3, R5, "Shaped like the formal proof"; A 1, the three nested notions; A 7, a theorem that says
  little: `def:pencil-step-applies` and `thm:pencil-step-induction` are dropped with their table. A
  new definition, `def:pencil-usable-chain`, has the condition on a chain, and
  `thm:pencil-lifted-coverage` is the theorem in dimension three, with a proof in the form of the one
  for `d ≥ 4`. The formal split is told in the note after it.
- B R3, long phrases repeated: "graph of the induction", "maximal chain" (`def:pencil-lifted-chain`),
  "usable chain".
- B 2.4, 2.5, A 4.11, why `d = 3` is separate and what happens at `d = 4`: the paragraphs after
  `thm:pencil-d-chain-or-core` give both reasons and the dimensions of `Π_a ∩ Π_b` at 3, 4 and 5 on.

**The contraction**

- A 2, B 2.1, B E, "additive": one definition, "Additive sets", at the head of the contraction, which
  C recalls; the word is no longer used for the inequality alone. "Planar-rigid" and "rigid in
  dimension `d`" are defined there and in C's opening (B 2.2).
- A 3, A 5, that additivity is an equality: the reason why the opposite inequality always holds is in
  that paragraph.
- A 1: the direction of the homothety and the place of a body outside `W`; "The solutions at `t = 0`"
  says which equations do not depend on `t` and compares with a height of `G/W`. "The curve" has the
  idea before the definition.

**The chains**

- A 1, the unnumbered lemma on `G[V_1]`: after `lem:pencil-ear-fibre`, from the display above.
- A 2, "suppressed": defined at its first use in the subsection on four or more, which cites
  `fig:pencil-chain-suppression` (A 8, B 7).
- B's rule B, a definition inside a lemma: `def:pencil-star`.
- A 1, what `lem:pencil-d-kernel-curve` is for: "General points of a chain" gives the idea before it.
  The lemma is stated for forms on a vector space, with the matrix form as its second pin.
- A 7, B 4, told twice: the set-up of the star lemmas is told in the first and cited in the second;
  the passage to a general placement is "General placements" after `def:pencil-d-ear-data`.
- B R2: `lem:pencil-d-form-radical` is in the subsection on three interior bodies, and
  `lem:pencil-join-flat` in "Dimension three", with its idle last sentence cut (A 4.9).
- B F, the opening of the subsection on one and two interior bodies: it is cut into "The condition on
  the ends", "The planes of the two ends", "One interior body", "The count" and "Two interior bodies",
  each where it is used. "The incidence" is defined (A 2).
- A 2, B 2, letters: `G'` is only the smaller graph, `G_1` is `G[V_1]` or `H[V_1]`, `\bar G` the graph
  with its ends identified, `p_a` and `p_b` the lifted points of the ends, `d_G(P)` the edges between
  parts, `σ` the map of a hyperplane.

**Additive sets and the search for one**

- A 1, A 3, A 7, why a maximal rigid set is additive: a paragraph with the whole argument, after
  `eq:pencil-least-singleton-value`.
- A 3: where "not adjacent" is used in case (1), and `|Y| ≥ 3` in case (2), of
  `thm:pencil-lifted-theorem-s`; the three hypotheses at `k = 1` are `lem:pencil-lifted-chain-reduces`.
- B R3, the truism in the edge count; B 4, the count derived twice: once, `eq:pencil-sparse-edge-count`.
- A 1, the choice of a longest path of bridges: "Among all such choices take one with the largest `k`".
- B R5: part (1) of `lem:pencil-d-maximal-rigid-core`, "that avoids `x_1`", `d ≥ 2` where it is
  vacuous, the extra conclusions of `thm:pencil-d-chain-or-core`(3) and of the chain count, and part
  (3) of `lem:pencil-d-lifting-restrict` are out of the statements, and in pin comments.
- A 5, whether cases (1) and (3) occur: `rem:pencil-additive-set-cases`, with A's two graphs, whose
  deficiencies were computed again with the functions of `notes/scripts/natural/shortrows.py`.

**Notes and wording**

- B R4: the note at `def:pencil-step-applies` is gone, and the four others on B's line say what the
  proof does, what the Lean does, and why. The one on dimension three says why the contraction has two
  proofs.
- B R6: the 22 places on the line, and those near it, except standard usage (a path that leaves a
  set, a polygon that closes up).

**Found in the redraft and its proofread**: `def:pencil-d-lifted-rank` has two items, as the text used
"lifts to full rank over `q`" without a definition; the dependency graph lacked seven edges (one of
them old, at `lem:pencil-lifted-lose-nothing`), and now lacks none.

## Recorded, and left

- A 7, the contraction after the chains: the order is kept, as it is the order of the overview, and as
  the second base case and the contraction at a planar-rigid set come before the chains in the
  induction.
- A 7, the short arguments at `d = 3` before the general ones: kept in "Dimension three", by the PI's
  rule of 2026-12-19 on comments at `d = 3`.
- B R5, "whose ends are not adjacent" is implied by the condition on the planar deficiencies: the pins
  have the hypothesis. It is with the Lean findings below, for the PI.
- B R5, the coordinates in `lem:pencil-insertion-two`: the pin needs the clause, and its comment says
  that the proof does not use it. "At least four elements" in the polygon lemmas: it is what the
  proofs use.
- A 4.10, "`y_1` and `y_3` are linearly independent" in the star lemmas: the pins conclude it, and the
  proofs begin with it.
- A 5, open questions: a candidate against three interior bodies at `d ≥ 7`, and whether the
  conditions at one and two interior bodies are necessary. The text says "We do not know" of the first.
- A 4.1 to 4.7, B 2 *Overview*, B 4 *With the overview*: item 10, by the list below.
- The figures (A 8, B 7): design doc §9.4, PENCIL-FIGURES.

## For item 10, in `pencil-theorem.tex`

The chapters are right in each case, and the overview follows them.

- The table of six sets `W`, with its split by `def_3(G)`, and "It enters only in the search for an
  additive set": the chapter has one argument for all three cases (`thm:pencil-lifted-theorem-s`).
- The range of the step at three interior bodies is `3 ≤ d ≤ 6`, by one argument; at three and four the
  argument is the radical's, at two the insertion is `lem:pencil-insertion-two`'s, which moves one body,
  and "Two arguments of this chapter are carried out differently there" is incomplete.
- Letters: `G''`, `Λ''` for the graph with `x_2` suppressed, `ℓ` and `p` in the count, `k ≥ 0` in a
  chain, "path of bridges", "by two" and not "by at least two", `μ_t z` for `z(t)`.
- The dictionary's "standing hypotheses", "attains", "configuration", "pencil hub", "target"; and the
  new terms "maximal chain", "usable chain", "star", with the order of the first five cases.
- What both tell in full: the explicit polygons, the contraction, the two sketches at one and two
  interior bodies, the edge count, the theta graphs `(1, 3, 3)` and `(2, 2, 3)`.

## Judged wrong

- A 4.9 in part: the Lean proof of `lem:pencil-insertion-two` does compute with
  `lem:pencil-join-flat`, so the edge stays, with a comment.

## Calls

1. The two dropped nodes and the four new terms: "maximal chain", "usable chain", "star", and
   "`G` lifts to full rank over `q`". The first changes the meaning of `def:pencil-lifted-chain`'s
   title only, not its pin.
2. `thm:pencil-lifted-coverage` states only that every graph of the induction lifts to full rank. That
   some case applies, its second pin, is in the proof and the note.
3. `lem:pencil-d-kernel-curve` is stated for forms, which its uses are, and not for matrices.

## For the PI: the Lean, nothing changed

`notes/pencil-read/induction.md` has the earlier list. The reads add: the hypothesis "not adjacent" of
`Graph.exists_oneEar_base` and of the steps at one and two interior bodies is implied by
`def_2(G[V_1]; a, b) + 2 ≤ def_2(G[V_1])` (B's proof: merging the parts of `a` and `b` lowers a value
by at most one if `ab` is an edge); `Graph.exists_additiveCore` splits on `def_3(G)` where the text
has one argument, and a proof without the split compiles; `exists_insertion_two` could use
`exists_insertion_gain_grade`; an additive set has no Lean name.
