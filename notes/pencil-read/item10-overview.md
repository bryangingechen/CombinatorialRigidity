# Item 10 of Phase 45d: the overview's own edits, the places changed

The overview is `blueprint/src/chapter/pencil-theorem.tex`, which the PI has read. Item 10 brings it into line with
the six rebuilt chapters. This file lists every place whose text changed, for the PI's read, with the reason. The
task, in parts (a) to (e), is in `notes/Phase45d.md`. Sections are named by their titles.

## Parts (a) and (b): the induction, letters and terms (2026-12-22)

**The proofs that are now other proofs.** Each was checked against the chapter that proves it.

- *Shorter chains*, three interior bodies. The old text split on `ρ` and argued from the hyperplane of the lines that
  meet `p_{x_1} p_{x_3}`. The new text is the proof of `lem:pencil-d-stars-three` at `d = 3`: a nonzero form that is
  zero on `ρ + Λ''` has `p_{x_1}` and `p_{x_3}` in its radical, and moving `x_1` in `π_a` puts `π_a` there, but the
  radical has dimension at most two. At `d = 3` it is enough to move `x_1`; the chapter also moves `x_3`, as it
  needs `Π_a + Π_b` in higher dimensions.
- *Shorter chains*, two interior bodies. The two new points are chosen by the missing line, as in
  `lem:pencil-insertion-two`: one of the bodies stays at the old point of `x_1`, unless the missing line is
  `p_a p_b`.
- *The additive set*, after `rthm:pencil-theorem-additive-set`. "A maximal rigid set" and "A rigid set that avoids a
  body of degree two" replace "A rigid set", its table of six sets `W`, and "The set `W`". It is the proof of
  `thm:pencil-lifted-theorem-s` and of `lem:pencil-d-maximal-rigid-core`, without the split by `def_3(G)`. "The
  count" is unchanged but for its last sentence before the list.
- Section 8, *Third*: the step at three interior bodies for `3 ≤ d ≤ 6` by one argument, with the radical; the split
  on `r` is now by the bound `d + κ ≤ 6`, with `E` for the space of differences; that we do not know whether the step
  holds from `d = 7` on.

**The case analysis**, *Some step always applies*: the first five rows in the order of `sec:pencil-first-cases`, base
cases first; "maximal chain" and "usable chain" defined before the table, and one row for a usable chain in place of
four; the two theta graphs after it say which rows fail in the new order.

**Statements.** `rthm:pencil-theorem-additive-set` says "no maximal chain of `G` is usable" for the condition on the
rows of the table. Nothing else in a statement changed.

**Terms and letters.** "Path of bridges" for "chain of bridges", with "The path is taken whole" (preliminaries,
section 6, section 9 and its table); a chain with `k ≥ 0`; `G''` and `Λ''` for the graph with `x_2` suppressed, at two
interior bodies also; "star"; `μ_t z` for `z(t)` in the contraction; `ℓ` and `p` for `λ` and `m` in section 8's
count; "lowers by two" for "by at least two"; "the general lifted picture has the deficiency rank" for "has rank
`r`", in sections 4 and 8, as in `def:pencil-d-lifted-rank`.

**Section 9.** The sentence on the deficiency in Katoh and Tanigawa's last two cases, which the case analysis in
dimension three no longer uses; "a maximal chain with two interior bodies that is not usable"; "Other proofs in the
later chapters" has two more differences, the polygons and the chain with four interior bodies; three rows of the
dictionary are gone, as the terms are now the same (chain, usable chain, additive set).

**Layout only**: three displays and one list of lines broken, which ran into the margin.

**Outside the overview**: two items of "Dimension three" in `pencil-induction.tex`, which compare the steps with the
overview's.

**Kept**: at four interior bodies, the six lines through two of `p_{x_1}`, `p_{x_3}`, `p_{x_4}` and `p_b`, which is
shorter than the chapter's proof and holds at `d = 3` only ("Other proofs" says so); the sketch at one interior body;
the explicit polygons.

## Part (c): claim (c), sections 7 to 9 (2026-12-22)

**Symbols.** A paragraph *Closed neighbourhoods* in the preliminaries defines `N[v]` and `N_{≥3}[v]`, citing
`def:pencil-closed-nbhd`; section 4 no longer defines the term. The two symbols stand in the formulas and conditions of
sections 4, 7 and 8, `rlem:pencil-theorem-good-ear` included. The set in condition (ii) of section 8 is `T`, as `S` is
for motions. Section 1 keeps its words, as it comes before the preliminaries. So does prose about a closed
neighbourhood that has no formula.

**Told shorter**, where the chapter has the proof:

- *A cut edge*: that the projective transformation `g` exists. The two bases that give it are in the proof of
  `lem:pencil-d-lift-cut-edge`.
- *Without a planar-rigid set*: why the three affine functions are affinely independent, in one sentence less.
- After `rlem:pencil-theorem-good-ear`: the minimal planar-rigid set. The two facts that the chapter calls (A) and (B)
  are stated, and their counts are left to it.
- *Putting bodies back*: how the lemma finds its parameters.

**Said more exactly.**

- *A parametrization*: at a body of degree at most two, condition (iii) is the reason also when it has fewer than two
  neighbours. The chapter's definition has a vector at every body, and the text now says that those at bodies of
  degree at most two are not used.
- Section 8, the step at a body of degree two: "need not extend" cites its example, `rem:pencil-d-lift-cycle`.
- Section 9: `lem:pencil-generic-steer` says that some nondegenerate realization of `G` restricts to a nondegenerate
  one of the smaller graph, not that "the missing bodies can be put back".

**Kept in full, though the chapter tells it too**: the parametrization, general realizations and `K_{2,3}`. Section 7
cannot be read without the first two, and the third is its worked example.

## Part (d): the class of the induction (2026-12-22)

*The class of graphs*, a new paragraph in section 6, before "This subsection gives the scheme". It is lines 279 to 293
of `pencil-reduction.tex` at `3f9421c5`, which the PI's read of that chapter moved here: why the induction is over a
larger class than the two-edge-connected graphs, with the example. Changed in the move: its first sentence, as the
class is defined just above; "path of bridges"; and "the step at the chain removes its interior bodies" for "the step
of the induction at it removes the chain", as one of the two cycles can have a chain of three interior bodies, and the
case analysis may take either. The deficiencies of the example are `def_2 = 8` and `def_3 = 1`, and it has no
planar-rigid set, so the row of a usable chain is the one that applies.

## Part (e): section 9's additions (2026-12-22)

All four paragraphs are new prose, not read by the PI.

- *An earlier proof at three interior bodies*, after *An earlier proof of claim (c)*: that the proof by the pairing of
  lines existed, its idea, why it is for `d = 3` only, and the last commit that formalized it, `ce53382a` (decision 2 of
  `notes/Phase45-design.md` §9.1).
- *How many pencil realizations there are*, after *What is new*: the two counts of `rem:pencil-parameter-count`, for
  item 14's question.
- *Open questions* (decision 9), four of them: which multigraphs have a nondegenerate realization; which satisfy the
  conclusion of claim (b); which simple graphs have adjacent bodies with both distinct points and distinct panels, at
  the deficiency rank; what all the pencil realizations of a graph are. As decided, whether `d = 3` is the hardest
  case, and finite fields, are not there.
- With the first question, a computation: the two necessary conditions suffice for the 933 simple two-edge-connected
  graphs on 4 to 10 bodies that satisfy them. `notes/scripts/natural/nondeg.py` finds each realization over `ℚ` in
  exact arithmetic, about ten seconds in all. A cold reader's 253 graphs on 4 to 9 bodies are among them.
- With the third, a small fact not in the text before: the triangle has no such realization.

The opening of section 9 names the open questions, and section 1 cites the section where it says that the first is
open.
