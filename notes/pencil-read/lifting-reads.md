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
"rank-liftable" and "lift-regular". **The PI has not chosen**; the coordinator said that the opening
of the induction chapter would use the first unless the PI prefers another.

## Left for the second commit

The last four subsections. Beside the coordinator's plan for them, what the first commit leaves:

- copies of facts whose home is now settled: the planar framework, in the opening of "The flat lifted
  picture", before `lem:pencil-lifting-planes-motions` and in `lem:pencil-jj-chart` (home: after
  `def:pencil-d-configuration`); what a motion is, twice in "The flat lifted picture" (home:
  `sec:pencil-d-realization`); the incidence structure of bodies and closed neighbourhoods (home: after
  `def:pencil-lifting-space`); the independence of two lifted points and the plane of `N[v]`, in the
  proof of `lem:pencil-config-distinct-realization` (homes: `lem:pencil-d-config-realization`,
  `lem:pencil-d-condition-linear`); Whiteley's p. 84 (home: after `def:pencil-lifting-system`);
- the example of a picture that is not regular, and then a `\cref` to it from the paragraph after
  `def:pencil-min-lifting-picture`.

## Recorded, not done

- For the PI: the term for the property of `def:pencil-d-lifted-rank` (above), and perhaps one for the
  graphs "simple, connected, every body of degree at least two" (B rounds 1 and 3; the induction chapter
  uses both in every statement); the formula of the collineation lemma (the work log's *Blockers*); B's
  "statements that nothing uses" that carry pins.
- For PENCIL-FIGURES (`notes/Phase45-design.md` §9.4), both readers' figure lists. They agree on three:
  the planar framework beside its picture (B 1, A 2); why the one lifted picture must be over a regular
  picture (B 2, A 3); the normal or polar form at `d = 3`, panels turning about fixed lines (A 1, B 4).
  Both also ask for the ranks as bars.
- For item 7: `lem:pencil-lifted-fibre-intersection`. For item 10: the overview's dictionary, which says
  that the later chapters write "configuration", as `main-component.tex` still does (B 2.12).

## Checked by the coordinator (2026-12-21)

Group 6's statements against their eleven pins ("Dimension three" after its first two paragraphs,
"Examples and remarks"): each is what its pin states, with the same hypotheses. The bodies of
`IsAdmissiblePicture`, `pencilConfigFramework`, `pencilNormalOfPicture` and `HasPencilPanelRealization`,
and the signatures of the rest, were read. The arithmetic of the theta graph, of the seven-cycle and of the
parameter counts was redone by hand.
