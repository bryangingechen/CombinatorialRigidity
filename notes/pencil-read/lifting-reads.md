# The reads of the lifting chapter, merged (Phase 45d, item 11; 2026-12-21)

Two reports on `blueprint/src/chapter/pencil-lifting.tex` as it stood at `8f9b1334`, banked
unchanged: `lifting-reader-a.md` ("A", the cold reader of design doc §4) and
`lifting-reader-b.md` ("B", who was given the exemplar and `exemplar-rounds.md`, and read for
what the PI's rounds found). **The readers' places are lines of the reader copy** (2,600 lines;
`python3 notes/pencil-read/reader_copy.py OUTDIR blueprint/src/chapter/pencil-lifting.tex` at
`8f9b1334` regenerates it). The source had 2,833 lines. A reader's line is before the source line
by 4 at the definition of the lifting space, 35 at the start of the second subsection, 72 at the
third, 130 at the fourth, 177 at the fifth, 204 at the sixth and 220 at the last. This file names
places by subsection and node.

**Neither reader found a false theorem, formula or number.** The false or misleading sentences are
connective prose. Both name: "the second condition" for a simple graph; the "three cases of the
statement", of which one is not a case; `def_2 = 0` by one partition; the formula for `C(gx, gy)`
told three times, twice by a lemma that comes later; the seven-cycle inside the theta graph's
example; the fifty lines on the literature after `thm:pencil-jj-equality`; the note on the fixed
sets of bodies, too early; the passage on Crapo and Ryan. A alone asks about regular pictures,
the cone and the span of the heights; B alone counts what is told twice.

The PI had read the chapter whole ("OK"), so this is a revision by the PI's standing rules, in two
text commits, with a Lean commit of the coordinator between them for the proof of `lem:pencil-jj-chart`. The
coordinator decided each finding before the first commit; "decision 2.4" names those decisions.
References: "A 5.2" is A's section 5, item 2; "B 2.4" B's section 2, item 4; "B told 6" item 6 of
B's list in its section 4; "B R3" B's round 3.

## First commit: the opening and the first three subsections

2,833 lines, 21,329 words and 147,108 bytes before; 2,798, 20,955 and 145,026 after, with one
example's result, the determinant identity's proof and three explanations added. The large cuts
are in the last four subsections.

**Fixed**

- B 2.1, "from the injectivity of `ψ` alone": the lead-in of `lem:screw-embedding-rank` says "on a
  connected multigraph".
- A §1, B 2.2, "the second condition": the paragraph after `def:pencil-admissible-picture` says it
  of two neighbours and degree two.
- B 2.4, an element that is zero or not an extensor: the same lead-in says what a framework of
  `def:hinge-constraint` is, once, and why zero occurs.
- B 2.9, 2.10, A §4, the cases and the last subsection: the paragraph after
  `def:pencil-d-lifted-rank` has two cases and one passage between dimensions, and the chapter's
  opening names what the last subsection has.
- B 2.3, "trivial scenes" against "flat scenes": "flat (or trivial)" at the first mention here and in
  the overview's section 9. Both words are in Whiteley's Definition 2.3.
- B 2.11, a lemma for `d ≥ 3` cited at `d ≥ 2`: the proof of `lem:pencil-d-lifted-one-witness`
  gives the one-line reason instead.
- A §1, the lifted point is the normal: said in the chapter's opening, and after
  `lem:pencil-d-config-realization`, that `Π_v` is not the panel. "Base case (2)" says what it is.
- B §5, "Linear maps": the main line is invariance, embedding, zero heights, a lower dimension;
  dimension two and `lem:pencil-d-embed-realization` are at the end (no proof of the subsection uses
  the lemma), and the opening says that the subsection compares dimensions and names them.
- A §1, B R5, B told 12, the formula for `C(gx, gy)`: once, at the head of the subsection, with the
  letter `ψ_g`. The proof of `lem:pencil-d-rank-collineation` has the rank first, by `ψ_g` alone.
  The identity with `det g` is then proved by the pairing in place of a pointer (A §3, second
  item). The statement is unchanged, and so are the `\uses`.
- A §1, B R4, the note on the fixed sets: `fmlnote:pencil-lifting-space` is at the end of the last
  subsection. The label to spare is told in the note after `lem:pencil-jj-chart` only.
- B R4, told 13, the two definitions at `d = 3`: one note, after `def:pencil-d-configuration`, with
  the reason (determinants in coordinates; a height is one map on the bodies). Two docstrings of
  `Grade/Carrier.lean` and four source comments name it.
- B told 4, 6, 7, 10, 11, 14: the home of each is in these subsections, and the copies here are
  gone. The copies in the last four are the second commit's.
- B §3, the literature off the main line: each credit is one sentence at its node. Out, as section 9
  of the overview has the equations: the form of the plane of a face, how an incidence gives an
  equation, what Sugihara's transformation does to polyhedra. Out as general knowledge: the edge
  function of a graph, and why the generic degree of freedom is attained at an admissible picture.
- B §3 F, lead-ins that restate their node, and the text on itself: after
  `def:pencil-d-lifted-rank`, before `lem:pencil-d-lifted-rank-distinct`,
  `lem:pencil-polynomial-section` and `lem:pencil-d-lifted-rank-of-le`.
- B R1, coefficients: `α, β, γ` in `lem:pencil-d-condition-linear`, the lifting system and the one
  place of "Dimension three" with `n^1`. `lem:pencil-d-rank-scale-shift` had them already, for the
  same thing.
- B §3 B, "a nonzero polynomial `f`": `lem:pencil-lifted-main-picture-open` says "a general picture",
  and keeps that the polynomial can be nonzero at the given regular picture, which its pin has.
- B §3 B, two definitions with proofs: `def:pencil-lifting-system` and `def:pencil-d-embedding`
  introduce their objects, and the consequences are the paragraph after each. The pins stayed.
- B §3 B, long statements: `lem:pencil-d-condition-linear` and `lem:pencil-d-embed-realization`,
  shorter by glosses.
- B R3, A §2: `φ` is defined before the lemma that uses it; "not vertical" is said at `d = 3`; "no
  picture to check" and "near" say what is meant; "the statement" is "the property".
- B R2, what `lem:pencil-lifting-space-affine` is for: its lead-in. A §3, why nonzero extensors
  matter: the proof of `lem:pencil-d-lifted-one-witness`.
- B R4, the note after `lem:pencil-d-embed-realization`: its second departure has its reason, the two
  definitions of the formalization.
- B R6: the places of these subsections, on the line and near it, but one (below).
- A 5.6, the span of the heights modulo `Aff(q)`: after `lem:pencil-d-rank-scale-shift`, from the lemma
  as stated (two families of `d - 2` vectors with one span differ by an invertible matrix).
- A 5.2, a picture that is not regular: one sentence after `def:pencil-min-lifting-picture`, on
  `K_{2,3}`, re-derived (`5 - 1 = 4` against `5 - 2 = 3`). The example itself is the second commit's.

**Recorded**

- B R6, "make up the difference", in `rem:pencil-why-lifting`: the PI's item 38, its words kept.
- B R5, the restated clause of `lem:pencil-d-config-realization`: a pin states it. For the PI, with the
  other clauses that nothing uses.
- B §5, `lem:pencil-lifted-fibre-intersection` belongs with its users: for item 7's
  outline (decision 2.7). Its closing paragraph is shorter.
- B R1, a term for "simple, connected, every body of degree at least two": for the PI (below).
- The docstring of `gradeSigma` (`Grade/Carrier.lean`) writes the coefficients `a, c, e`: for a commit
  that changes that file for another reason.

**Judged wrong**: none of this share. B's "`lem:pencil-lifting-space-affine` ... no proof in the chapter
cites it" is right of the chapter; `main-component.tex` and `pencil-d.tex` use it.

**Calls**

1. The label to spare is told at `lem:pencil-jj-chart`, whose pin has the hypothesis, and the note at
   the end points there; the decision could be read either way.
2. The text now proves the rank in `lem:pencil-d-rank-collineation` without the determinant, and the
   Lean with it. No formalization note says so, as the PI's answer (*Blockers* of the work log)
   settles which way both go.
3. The first statement of `lem:pencil-lifted-main-picture-open` keeps a clause on the polynomial. Without
   it the statement would be below its second pin.
4. The two sentences of later subsections that counted "the three cases" are reworded, as the count is
   gone.

**Prose that is new or substantially changed since the PI read the chapter**

- *The opening*: its first two paragraphs, and the third from "The second defines".
- *Lifted pictures*: the paragraph after `def:pencil-lifting-space` and the lead-in after it; the credit
  after `lem:pencil-lifting-space-affine`; the note after `def:pencil-d-configuration`; the definition of
  `φ`; the statement of `lem:pencil-d-condition-linear`, its last four lines above all; the paragraph
  after its proof; two sentences on `Π_v` after `lem:pencil-d-config-realization`.
- *The general lifted picture*: the opening; the three paragraphs after `def:pencil-d-lifted-rank`; the
  paragraph before `def:pencil-lifting-system` and the one after it; the paragraphs after
  `lem:pencil-polynomial-section` and `def:pencil-min-lifting-picture`; the first statement of
  `lem:pencil-lifted-main-picture-open`; "The rank" in the proof of `lem:pencil-d-lifted-one-witness`; the
  last paragraph.
- *Linear maps of the lifted points*: the opening and the paragraph on `ψ_g`; the proof of
  `lem:pencil-d-rank-collineation`; the paragraph after `lem:pencil-d-rank-scale-shift`; the paragraph after
  `def:pencil-d-embedding`; the lead-ins of `lem:screw-embedding-rank` and
  `lem:pencil-d-lifted-rank-of-le`; the statement of `lem:pencil-d-embed-realization` and the last sentence
  of its note.
- *Later*: the lead-ins of `cor:pencil-d-flat-lifted-rank` and `cor:pencil-d-jj-flat` (a sentence each);
  the note after `lem:pencil-jj-chart` (its first two sentences); `fmlnote:pencil-lifting-space` (three
  sentences).

## The Lean commit: two shorter proofs (2026-12-21)

By the coordinator, by *The simpler argument wins* (`blueprint/AUTHORING.md`). No statement in
the text changes; in the Lean one hypothesis goes.

- **`lem:pencil-jj-chart`** (B, round 5). The old proof moved the rank polynomial's non-root into general
  position, divided each normal by its last coordinate, and took a second rank polynomial at the
  picture so obtained. The new one takes the first rank polynomial at the normals `c_v (q_v, 1)`, where
  the `c_v` are the last coordinates of one non-root: at these it is a polynomial in the picture. General
  position is not used, as KT Theorem 5.6 gives nonzero extensors. The Lean now cites the form of that
  theorem that assumes nothing of the labels
  (`finrank_span_rigidityRows_genuine_recordsLinks_of_theorem_55_gen`), so the hypothesis of a spare
  label goes, with the note after the lemma, the paragraph of `fmlnote:pencil-lifting-space` that pointed
  to it, and the relabelling in the proof of `thm:pencil-jj-equality`. So call 1 above is moot.
- **`lem:pencil-tetrahedron`**. The products of the pairs of a basis are a basis of the exterior square
  (Mathlib's `exteriorPower.ιMulti_family_linearIndependent_field`), so the six joins are independent. The
  pairing of lines had no other use, and goes: `def:pencil-line-pairing`,
  `lem:pencil-line-pairing-join`.
- **Deleted in Lean**, with no caller left: `kleinLin`, `kleinLin_apply`, `klein_pointJoin_pointJoin`
  (`MainComponent/Lines.lean`); `Graph.closedNbhd_embedEdges`, `Graph.liftingSpace_embedEdges`,
  `Graph.isAdmissiblePicture_embedEdges_iff`, `Graph.finrank_liftingSpace_embedEdges`,
  `Graph.isMinLiftingPicture_embedEdges_iff` (`MainComponent/Bridge.lean`). `Graph.embedEdges` stays, for KT
  Theorem 5.6.

## Second commit: the last four subsections

2,752 lines, 20,604 words and 142,419 bytes before; 2,579, 18,958 and 132,184 after, with an example
and the description of the flat lifted picture added. No node, pin, `\uses` edge or statement's strength
changes; the flat split now follows the corollary of the flat rank.

**Fixed**

- B §5, A §1, the order in "The flat lifted picture": the corollary follows the flat rank, and the flat
  split is the last lemma, with the reason that it is there: the overview proves the flat rank by it, and
  the induction uses its first statement at all heights.
- A 5.1, what the flat lifted picture looks like: a cone over the planar framework, with the flat of
  every body as its vertex. Re-derived: at zero heights `Π_v` is the image of `K³` at every `v`, so
  `Π_v^⊥` is spanned by the coordinate vectors of the heights, and `b_u^⊥ ∩ b_v^⊥` is the sum of that
  span and of the point where the lines of `u` and `v` meet.
- A 5.2, 5.3, the picture that is not regular: `ex:pencil-not-regular`, on `K_{2,3}`. Re-derived: the
  condition at `a` and that at `b` are one equation on the three points of the line, so
  `dim L(q) = 5 - 1 = 4`, and the flat rank is `24 + 3 - 4 = 23`; with the three points not on a line,
  `L(q) = Aff(q)` and it is 24. The parameter count says that these pictures give its second family,
  with `9 + 4` parameters (`2 + 3 + 4` for the line, the three points and the two others).
- A 5.4, why the theorem is for simple graphs: before `thm:pencil-jj-equality`, with the doubled
  five-cycle, where `dim L(q) = 5` and `3 + def_2 = 3`.
- B §3, A §1, the fifty lines after `thm:pencil-jj-equality`: two sentences there, and one paragraph of
  `rem:pencil-plates`. Out: Whiteley's Remark 2 (p. 287), which neither the text nor the readers could
  connect to the claim; his Theorem 5.4, which section 9 of the overview has; Jackson and Jordán's
  Theorem 7.4, on the same.
- B told 1 to 9 and 14: one home each. The shortfall is told after the theorem only, and in the PI's
  remark; a motion, the planar framework, the incidence structure and the independence of two lifted
  points are cited from their homes.
- B R1: the maps of the flat split are `S`, as in the Lean, the overview and `pencil-d.tex`, and `T` is
  the matrix on the heights only; `|V| + 3|F| - |R|`; `|V(G)|` for `n` in the parameter count.
- B §3 B: `thm:pencil-jj-equality` says "a general picture". `lem:pencil-flat-split` and
  `lem:pencil-config-distinct-realization` are shorter by glosses.
- B R5, `lem:pencil-config-distinct-realization`: its proof cites `lem:pencil-d-condition-linear`.
- B R3, the passage on Crapo and Ryan: three sentences, with "locally linear" explained, after pp. 52-53
  of the paper. Section 9 of the overview points to it.
- B R4, the note after `lem:pencil-lifting-planes-motions`: its reason, that its two uses need the
  dimension only.
- B 2.5: `rem:pencil-d-flat-class` says "From `d = 3` on". B 2.6 to 2.8, A §3: the parameter count gives a
  bound at every partition, and says what it counts. B 2.12: "flat picture" is named as the overview's.
- A §1, B §5, the seven-cycle: an example of its own, `ex:pencil-seven-cycle`, with its moral.
- A §7, B §4, the theta graph: what the overview derives is cited. What stays is that the picture is
  regular, the planar rank 14, the two planes, and the rank at every height.
- A §7, B §3 and §5, the list of "Dimension three": 46 lines for 99.
- A §3, the two identifications of an affine function: one sentence after `lem:pencil-flat-split`.
- B §3 F, B R6, "a node", "formalized" outside a note, sketches and lead-ins: the places on the line.

**Recorded**

- `lem:pencil-config-distinct-realization` and `lem:pencil-config-point-join-rank`: the text cites
  `lem:pencil-d-condition-linear` and the proof of `lem:pencil-d-config-realization`, and the Lean proves
  both steps again at `d = 3`. No `\uses` edge is added, as no Lean would back it.
- B §4, "nothing uses": the second equivalence of `cor:pencil-d-flat-lifted-rank` and "if and only if every
  height lies in `L(q)`" stay; the second is pinned. For the PI, with the others.
- A §5, question 5: `cor:pencil-d-flat-lifted-rank` is about one given admissible picture, over any field.
  The text says at `rem:pencil-d-flat-class` that the case of equal deficiencies follows from `d' = 2` too.
- `lem:pencil-jj-chart` keeps "a nonzero polynomial `f`", with the rest of its text.

**Judged wrong**: nothing of this share.

**Calls**

1. The panels that turn about fixed lines (A §7, "the best geometric description in the chapter") moved
   from `rem:pencil-scenes` to "Dimension three", after the polar, in place of a paragraph on what `C'`
   is not.
2. The two new labels are of examples, which are not nodes of the graph.
3. Jackson and Jordán's result and Whiteley's independent case are in `rem:pencil-plates`, not in a new
   remark, as they are about that framework.
4. One word of a docstring changed, the letter of the map of the flat split (`joinMotionsPlanes`).
5. `lem:pencil-lifted-lose-nothing` is told in one sentence, without its hypotheses in vectors.

**Prose that is new or substantially changed since the PI read the chapter**

- *The general lifted picture*: the sentence on `K_{2,3}` after `def:pencil-min-lifting-picture`.
- *The flat lifted picture*: the opening and the paragraph on the cone; the paragraph after
  `def:pencil-lifting-planes`; the note after `lem:pencil-lifting-planes-motions`; the lead-ins of
  `lem:pencil-lifting-space-deficiency` and `lem:pencil-flat-split`; the statement of the latter, and
  the two paragraphs after its proof.
- *The dimension of the lifting space*: the opening; the paragraph before `thm:pencil-jj-equality` and
  its statement; the two paragraphs after its proof; the first sentence of `rem:pencil-d-flat-class`. (The
  lead-in and proof of `lem:pencil-jj-chart` are the Lean commit's.)
- *Dimension three*: the statement and the first half of the proof of
  `lem:pencil-config-distinct-realization`; the paragraph on the panels that turn; the list; the last
  paragraph.
- *Examples and remarks*: the opening; the three examples; `rem:pencil-parameter-count`; the second half of
  `rem:pencil-scenes`; `rem:pencil-plates`.

## The PI's two answers (2026-12-21)

The coordinator asked two things, from the outline of item 7: (1) whether the pairing of lines goes
from the text and the Lean, recommended; (2) whether the property that the induction proves, "the
general lifted picture of `G` has the deficiency rank in dimension `d`" (`def:pencil-d-lifted-rank`),
gets a short name, with "`G` has the lifting property in dimension `d`" as the suggestion.
**PI, 2026-12-21:**

> 1. Yes
> 2. Yes, but "the lifting property" might be too generic; can we come up with a more distinctive name
> (is there anything similar in the literature?)

**What the coordinator found and proposed.** "Liftable" is taken, for point-line configurations whose
collinear points lift to a non-degenerate realization (Clarke, Masiero and Mohammadi, arXiv
2402.07737) and then for matroids, with an application to Whiteley's sharp scenes (arXiv 2610.01854);
only the abstracts were read. "Flat", "foldable" and "sharp" are Whiteley's, for
pictures (1984, Definition 2.3), and "regular" is used for frameworks of maximal rank and here for
pictures. Proposed: "`G` lifts to full rank in dimension `d`", after the "generic full-rank
realization" of `def:rank-hypothesis`, which is at the deficiency rank too; the others were
"rank-liftable" and "lift-regular". The coordinator said that the opening of the induction chapter
would use the first unless the PI prefers another. **PI, 2026-12-21:** "I think that's acceptable."

## Recorded, not done

- For the PI: perhaps a term for the graphs "simple, connected, every body of degree at least two" (B
  rounds 1 and 3; the induction chapter uses it in every statement); B's "statements that nothing uses"
  that carry pins. The formula of the collineation lemma is dropped (the PI, 2026-12-21; landed
  2026-12-22, `induction.md`, *One lemma for two steps*).
- For PENCIL-FIGURES: both readers' wishes are in `notes/Phase45-design.md` §9.4, one line each.
- For item 7: `lem:pencil-lifted-fibre-intersection`. For item 10: the overview's dictionary, which says
  that the later chapters write "configuration", as `main-component.tex` still does (B 2.12).

## Checked by the coordinator (2026-12-21)

Group 6's statements against their eleven pins ("Dimension three" after its first two paragraphs,
"Examples and remarks"): each is what its pin states, with the same hypotheses. The bodies of
`IsAdmissiblePicture`, `pencilConfigFramework`, `pencilNormalOfPicture` and `HasPencilPanelRealization`,
and the signatures of the rest, were read. The arithmetic of the theta graph, of the seven-cycle and of the
parameter counts was redone by hand.
