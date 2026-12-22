# The reads of the chapter on nondegenerate realizations, merged (Phase 45d, item 11; 2026-12-22)

Two reports on `pencil-nondegenerate.tex` ("N") as it stood at `4c0368dc`, banked unchanged:
`nondegenerate-reader-a.md` ("A", the cold reader of design doc §4) and `nondegenerate-reader-b.md` ("B",
who read against the PI's six rounds). **The readers' places are lines of the reader copy**, which
`python3 notes/pencil-read/reader_copy.py OUTDIR FILES` regenerates at `4c0368dc`. This file names places
by subsection and node. "A 1.6" is item 6 of A's section 1, "B R3" B's round 3, "B 2.4" item 4 of B's
section 2.

**Neither reader found a false theorem or a false proof step.** Both found false sentences in the
connecting text, most of them on `d = 3`. A computed 253 graphs on 4 to 9 bodies, B the structure
lemma on 41 graphs and `K_{2,3}` at `d = 3`, 4 and 5. Both name: the hypotheses on lifts "empty" at
`d = 3`; "lifted pictures do not help"; the induction told only at the end; the name "nondegenerate lifts
of full rank"; conditions (i) to (iii) cited and never stated; a last lemma that nothing uses. B's counts:
29 places on the line and 26 near it for the rounds, 19 and 8 for the rules.

The PI had not read the chapter, so it was redrafted whole and not patched. Counts, before and after:
1,912 lines, 14,728 words, 102,628 bytes; 2,109, 16,681, 114,164. The growth is the list of cases, the
reasons that the readers missed, and one remark. 28 nodes for 27; pins as before, 52.

## Fixed

**False sentences**

- A 4.1, B 2.1, the hypotheses on lifts at `d = 3`: the space of lifts does not depend on `d`, and only the
  family of `d - 3` lifts is empty at `d = 3`. The hypotheses can fail there, and the two proofs do not use
  them. This is told once, in "Dimension three", with the new example, `rem:pencil-d-lift-cycle`; the three
  other comments on `d = 3` are gone (B, *Where a proof ends*).
- A 4.2, B 2.2, "lifted pictures do not help": the correct condition, two bodies of `W` of degree at least
  three in one closed neighbourhood.
- B 2.3, "all panels distinct" gives (ii) only with `|N_{≥3}[v]| ≤ 3`; B 2.4, the bound on the rank is for
  nondegenerate realizations; B 2.5, the points of `X` are the points at parameters `μ` that need not give a
  realization, in the title and the lead-in too; A 1.3 and B 2.6, a citation that did not fit; B 2.7, the
  embedding; B 2.8, `K` infinite; A 4.4 and B 2.10, the opening on one choice of lifts.
- B 2.9, `K_{2,3}` is planar-rigid: argued in full, by the singleton values.
- A 4.3, the sentence of the realizations chapter on where the induction for claim (c) chooses its points.
- B's two gaps: "a general picture is admissible", and the hypotheses of `lem:pencil-d-lift-ear` that the
  theorem's proof did not check. A 3, `|X| ≥ 3` where the singleton values give rigidity.

**The order**

- B R1, B 5, A 7: a new subsection, "The cases of the induction", after "Lifts", with the cases as (1) to
  (7), base cases first, sizes in symbols, and why each smaller graph is smaller. "Without a planar-rigid
  set", the second base case, follows it, before the steps.
- B R1: `lem:pencil-d-lift-small` was a base case and a step in one. Its second part is a lemma of its own,
  `lem:pencil-d-lift-two-sides`.
- B R2, B 5: `lem:pencil-generic-steer` is in the subsection that uses it. `E_Z` is a display with a label,
  `eq:pencil-put-back`, told before its three users.
- A 7, B 5, the long subsection on a body of degree two: cut in two, the graph lemma and the step, and "The
  lifts of the rest of the planar-rigid set".
- A 7: the opening says that the graphs with a nondegenerate realization are the same in dimension `d` and in
  dimension three, and names what is new for a reader of the overview.
- B R2: every subsection opens with what it is for.

**Terms and reasons**

- B R3: conditions (i) to (iii) are recalled at the start of the first subsection.
- A 1.1, A 1.2, points that become normal vectors: a paragraph before the definition says that the points are
  read as normals from there on, why, and that the rank does not change.
- A 1.4, A 4.6, B R3, the name: "the nondegenerate realizations of `G` lift to full rank in dimension `d`",
  after the PI's "`G` lifts to full rank" (2026-12-21). A 1.5: why `Q` is homogeneous in each point.
- A 1.6, A 7, the hypotheses of `lem:pencil-d-lift-transfer`: a paragraph before it says what (a) and (b) are for,
  and why a panel may change.
- A 2: "planar-rigid", "planar value", the singleton value with its formula, "general point" and "open
  condition", with the lemma on finitely many open conditions, are in the notation paragraph.
- A 1.8, the cut edge: the four planes and the two lines are named before the map `g`.
- A 1.9: the vectors `n_y` are one family, and the choice at one `v` shows that one condition can be met.
- A 2, B 3, letters: `Y` is a set of bodies only, `ν_i` for the vectors in the flats `F_i`, `θ` for a point of
  `Γ_X`, parts (1) to (4) of `lem:pencil-d-good-ear` where they were (i) to (iv).
- B R4: of the three notes one is left, with its reason; the other two are pin comments. B R5: "of degree
  at least three" in the two-hubs lemma is not a hypothesis now but a remark in it, and
  `lem:pencil-d-ear-extend` and `-ear-free` cite the lemma as a whole. "The first three auxiliary
  vectors … places" is one clause, on the order of the factors at every `μ`.
- B R6: the eleven places on the line and those near it; the overview's name "transfer" is not used.
- B 3: the sketch before `lem:pencil-d-ear-extend` is shorter, and the sentences with four conditions are cut.

**Outside the chapter**: the overview's citations of the two lemmas and of the remark on Whiteley's scenes
(B, *Disagreements*), its row of the dictionary, and "no lift is chosen" at `d = 3`; one citation of
`deficiency.tex`; docstrings of fourteen Lean files, for the new parts, the new label and the new term.

**Found in the redraft**: two edges of `lem:pencil-d-lift-two-sides` that the old lemma had through its other
pins are now in its proof's `\uses`, with a comment.

## Recorded, and left

- A 4.6, B R5, the hypothesis "If `G` lifts to full rank" of `lem:pencil-d-lift-no-rigid`: the pin has it, and the
  lead-in says that every such graph does.
- A 4.5, B R5, "degree at least four" in the pendant triangle, and "degree at least two" in (a) of
  `lem:pencil-d-lift-transfer`, where three would do: the pins have them.
- B R5, the vector `m_v` at every body, used at those of degree at least three: the pin has it, and the text says
  which vectors a point depends on.
- B 4, the bound `|X| + 4` on the extended lifts: the proof uses it, as it is the condition that is open.
- A 5.4, B R5: `lem:pencil-d-lift-transport` is used nowhere. The PI kept it (S16), so it stays; call 4.
- A 5.6, whether the two necessary conditions suffice for two-edge-connected graphs: true for A's 253, and for all
  933 on 4 to 10 bodies (`notes/scripts/natural/nondeg.py`); PENCIL-NONDEG.
- A 5.2, `K_{2,3}` at `d = 4`: `rem:pencil-d-lift-cycle` has its lifts, not the rank as a number.
- What the chapter and the overview both tell (A 7, B 4): item 10.
- The figures (A 8, B 7): design doc §9.4, PENCIL-FIGURES.

## For item 10, in `pencil-theorem.tex`

- The chapter and the overview tell at nearly the same length: the parametrization, general realizations, the
  cut edge, when a lifted picture is nondegenerate, the graph lemma, `K_{2,3}`. The chapter keeps its
  proofs; the overview can be shorter.
- "The missing bodies can be put back", said of `lem:pencil-generic-steer` in its section 9: the lemma says that some
  realization of `G` restricts to a nondegenerate one.
- The parametrization has a vector only at the bodies of degree at least three there, and at every body here.

## Judged wrong

- A 3, B 2.11, the lemma on ranks at a cut vertex cited for two disjoint sides: the lemma allows them, and the text
  now says so.
- B 2.12, that polynomial rows span the row space only where the extensors are not zero: at a nondegenerate
  realization they are not zero, and the text now says so before it uses the polynomials.

## Calls

1. The two names: "the nondegenerate realizations of `G` lift to full rank in dimension `d`", and the title "Every
   nondegenerate realization has parameters" for `lem:pencil-d-steer`.
2. The base case with no planar-rigid set comes before the steps, though its proof is the longer one.
3. The new remark `rem:pencil-d-lift-cycle`, from both readers' examples: why `x` is taken in a planar-rigid set.
4. `lem:pencil-d-lift-transport` stays last, as the PI kept it. Both readers would drop it.

## For the PI: the Lean, nothing changed

`nondegenerate.md` has the earlier list. The reads add: `hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`
could be discharged inside it; `4 ≤ G.degree c` in the pendant triangle could be 3; `2 ≤` in hypothesis (T1) of
`lift_transfer` could be 3, a stronger lemma; the three proofs that build `E_Z` could share one lemma. All by reading,
not compiled.
