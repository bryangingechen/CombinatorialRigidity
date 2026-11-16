# Cold read: `pencil-theorem.tex`, sections 1–4

Places are line numbers of `pencil-theorem.tex`.

## 1. What I read, and how carefully

- I read all 1000 lines in order at referee speed, with no skimming. That covers the introduction (1–29), the theorem (31–258), the preliminaries (260–414), the examples (416–611) and lifting pictures (613–1000).
- I re-derived every argument given in full:
  - the deficiency bound at 57–60;
  - the cut-vertex, cut-edge and ear rank facts;
  - the cycle count and the cross-incidences;
  - the K4, 4-cycle and K_{2,3} arguments;
  - the lifting lemma and the bijection between L(q) and F(q);
  - the flat rank theorem and the lower bound on dim L(q);
  - the outline of the lifting-dimension theorem.
- I checked every example number by hand, then recomputed the ranks with exact rational arithmetic in an inline script. No files were kept: I briefly made two enlarged figure crops in the scratchpad and deleted them.
  - Ranks: triangle 12; K4 in a plane 18, and its 4-cycle 17; theta flat picture 29, fold 30; one instance of the K_{2,3} construction 24.
  - Also: det(p_a, p_3, p_4, p_b) = −1, and the fold's closed neighbourhoods are coplanar.
- I looked at all seven figures, enlarged the right halves of the theta and triangle figures, and checked the theta picture against its coordinates.
- I took the cross-referenced results on trust: the d-dimensional theorem, the reduction, the main induction, and Katoh–Tanigawa in every dimension.

## 2. Where I lost the thread

1. **166–176, the proof of the main theorem.** This is the worst spot.
   - "The theorem in every dimension at d = 3" appears without warning. It is never stated, and the introduction (19–29) and the plan (241–258) never mention a d-dimensional version.
   - "Nondegeneracy in the sense of dimension three" is never defined.
   - The proof then moves points, panels and the "first" and "second" forms of (b) across the polarity. I could not tell which form the d-dimensional theorem produces, or why.
2. **179–184, the `fmlnote`.** "The two pins", "the ambient set" and "whose three parts are…" are opaque to a mathematician. The note also seems to contradict 167–168 (see 4.3).
3. **248–255, the plan.** "The second part" is introduced twice (248 and 252), so on first reading the plan seems to have four parts. "At a suitable picture" (250) is never tied to "an admissible picture with a height in L(q)".
4. **341–400, the four rank facts.** Only the ear lemma is used in these sections. The cut-vertex, cut-edge and block-triangular facts are recalled for later, and the comparison with G/W points to "KT eqs. (6.4), (6.5)", which this reader cannot see. One sentence saying where each fact is used would help.
5. **411–414 with 683–686, notation for later sections.**
   - In a later section the point of a body is written q_v, but in section 4, q_v is the picture point in K².
   - The main induction works in "the polar form", where the lifted p_v becomes a normal vector.
   - So both letters change roles, and nothing says why the polar form is used.
6. **781–793.** "The flat split at d = 3" and "the formal proof … takes another route" break the reading just after a complete proof has been checked. The Whiteley remarks that follow are useful.
7. **984–989.** "That lemma asks that dim L(q_0) be the least value…" makes the reader wonder whether the restated lemma and the proved lemma have different hypotheses. The next sentence reconciles them.

## 3. Terms and symbols used before definition, or never defined

| Place | Term | Status |
|---|---|---|
| 61, 66 | hinges "in general position" | Only "general point of K^N" is defined (402–409). It never says which K^N parametrizes the hinges. |
| 63 onward | "KT" | Never introduced as an abbreviation. |
| 104, 229 | panels "parallel" / "nonparallel" | Undefined in projective 3-space; see 4.2. |
| 166 | "the theorem in every dimension" | Never stated. |
| 168, 174 | "nondegeneracy in the sense of dimension three" | Never defined. |
| 180–183 | "pins", "ambient set" | Formalization jargon. |
| 217–218, 782 | "this project", "formalized", "the formal proof" | Never explained. |
| 683 | "the polar form" | Described in one clause only. |
| 782 | "the flat split" | Never defined. |
| 598 | "a general picture in the plane" | Used before section 4 defines pictures. |

Symbol overloads:
- **P** is a partition (48, 804), a polynomial (828, 945) and the framework P_q (836). All three appear within about 50 lines around 824–852.
- **d** is the dimension and also appears in d_G(P), the number of crossing edges (307).
- **p** is the number of parts (431–432) where p_v are points. At 881 the number of parts becomes m, which was the cycle length at 420.
- **h** is an affine function h_v and also the hinge h in the caption at 510.
- **q_v**: see 2.5.

## 4. Steps I could not reconstruct, and wrong or imprecise statements

### 4.1 Wrong as written (high confidence): line 199
"Claim (b) fails for multigraphs with parallel edges" reads as a statement about every such multigraph, and that is false.
- Take the triangle with one edge doubled. Its deficiency is 0 and its deficiency rank is 12.
- Give the doubled edge the same hinge twice in the distinct-points triangle realization (446–452). That is a pencil realization with adjacent points distinct, of rank 12. By polarity there is also one with adjacent panels distinct.
- K5 with a doubled edge works the same way.

Suggested wording: "Claim (b) does not extend to multigraphs."

### 4.2 Imprecise: lines 103–104 and 229
"No two parallel" and "nonparallel" are affine notions in a projective setting. The polarity argument needs adjacent panels distinct. Please say which is meant: all pairs or only adjacent ones, and "distinct" or "parallel" in some affine chart.

### 4.3 Possible inconsistency (moderate confidence): 167–168, 180–182 and 965
- The proof says the d = 3 theorem gives the **first** form of (b), with distinct panels.
- The `fmlnote` says the pinned definition contains the **second** form.
- Section 4 says the proposition gives the **second** form (965).

These may be consistent through the polar form (683–686), but a reader cannot check it. Please reconcile them, or say which form each result produces.

### 4.4 Hypotheses that look unnecessary (moderate confidence)
- **Line 390, the block-triangular bound.** "The hinge of each edge is the line where the panels of its ends meet" seems unneeded. For any framework, the rows of the edges of G[W] vanish outside the columns of W, so the bound is plain linear algebra. If it is needed, for example because the rows are built from panel normals, say so.
- **Line 347.** "If G has no loop": loops never join different parts of a partition, so def_d ignores them, and the additivity holds with loops. I checked both inequalities.
- **Line 330.** "Other than V(G)": if V(G) is rigid, both sides are 0, so the exclusion is harmless but unnecessary.

### 4.5 A gap in the argument that Katoh–Tanigawa's route fails at K4 (571–575)
The text shows that *a* 4-cycle is a minimal spanning subgraph with deficiency 0. To conclude that the route fails, it needs *every* such subgraph to fail. Add one line: the only other candidates with at most four edges are trees (deficiency 3) and a triangle with a pendant edge (deficiency at least 1). So the minimal ones are exactly the 4-cycles.

### 4.6 Understated: the K_{2,3} example (594–595)
The explicit nondegenerate realization already has rank 24, so claim (c) is not needed.
- Set S_a = 0. The relative screws of b along the path a–x–b form p_x ∧ M, where M = span(p_a, p_b); the same holds for y and z.
- A nonzero element shared by two of these spaces would be the line ℓ, and ℓ would have to meet the line p_a p_b.
- But the line p_a p_b meets π_a only at p_a, which is not on ℓ. So the motions are constant and the rank is 30 − 6 = 24.

I confirmed this numerically for one instance.

### 4.7 Terse but reconstructible
- **990–997, Cramer's rule.** L(q) is the kernel of a matrix polynomial in q, whose rank is largest at q_0. Taking a nonzero maximal minor and its adjugate gives Z(q) polynomial in q with Z(q_0) = z_0, and Z(q) lies in L(q) by density. Two more sentences would let a reader check it.
- **847–851.** Rescaling the normals works because each rank minor is multihomogeneous in the normals. Say so.
- **Not reconstructible here:** the proof of the theorem (165–177), the reduction and the main induction. They are entirely by reference, which is expected for these sections.

### 4.8 The worked examples: every number checks

| Place | Claim | Result |
|---|---|---|
| 201–206 | two bodies, two edges: deficiency 0; rank 5 when the hinges are equal | ✓ |
| 426–435 | cycle: rank 5m − 6 + s; deficiency 0 for m ≤ 6 | ✓ |
| 446–458 | triangle: rank 12; the first form is nondegenerate, the polar form is not | ✓ |
| 524–566 | K4: deficiency 0, rank 18; the 4-cycle has rank 17, and the case analysis for rank ≤ 17 holds | ✓ |
| 573 | path on four bodies: deficiency 3 | ✓ |
| 578–601 | K4 has no nondegenerate realization; K_{2,3} is nondegenerate and p_x, p_y, p_z must be collinear | ✓ |
| 880–899 | theta graph: def_3 = 0, def_2 ≥ 1; the picture is admissible; dim L(q) = 4; flat rank 29 | ✓ |
| 904–921 | fold height lies in L(q) with h_b = ξ; det(p_a, p_3, p_4, p_b) = −1; ranks 18 and 30 | ✓ |

The two necessary conditions for nondegeneracy (235–237) also check out:
- The first holds because every panel of a closed neighbourhood contains p_v.
- For the second, take adjacent bodies u and v of degree at least three and a common neighbour w. Conditions (ii) and (i) force p_w onto the line p_u p_v. That contradicts (ii) at u if w also has degree at least three, and (iii) at w otherwise.

## 5. The figures

- **`pencil`.** Shows what the caption says.
- **`pencil-triangle`.** Both panels are correct. On the right, the vertical hinge (π_2 ∩ π_3) is drawn as thin as a box edge above p, so it reads as an edge of the box rather than a hinge.
- **`pencil-cross-incidences`.**
  - The two distinct panels are drawn as one shaded flat parallelogram, so they look like a single plane, which is the opposite of the point being made. Draw a fold, as in the theta figure.
  - The caption is circular ("passes through p_u and p_v only if both points lie on h").
- **`pencil-k4`.** Correct.
- **`pencil-k23`.**
  - Same flat-parallelogram problem: π_a ≠ π_b, which (ii) at x relies on, cannot be seen.
  - The panels of x, y and z described in the caption are not drawn.
- **`pencil-lifted-picture`.** Correct, but the hinges p_a p_v and p_v p_c look nearly collinear, which suggests a degenerate neighbourhood.
- **`pencil-theta-fold`.** The left panel matches the coordinates at 888–889 exactly. The right panel is consistent: the fold line runs through p_1 and p_2. This is the best figure.

## 6. Questions for the authors

1. Can you state the d-dimensional theorem and its nondegeneracy informally in section 1? Which form does it produce, and why is the induction run in the polar form?
2. Why are conditions (i)–(iii) the right ones? Is claim (c) used anywhere for (a) and (b)?
3. Is the restriction to lifted pictures without loss? Every pencil realization with adjacent points distinct and no body whose hinges all coincide should become a lifted picture after a projective change of coordinates. A sentence saying so would help.
4. Why are the hypotheses at 390 and 347 needed?
5. Which multigraphs satisfy (b)? The triangle with a doubled edge does.
6. At K4, could a modified Katoh–Tanigawa route work, realizing the subgraph below its own deficiency rank?
7. Is there evidence on whether the two necessary conditions suffice for a nondegenerate realization?
8. Is there a finite field over which (a) fails?
9. In the molecular reading, is "planar bonding" meant in the chemists' sense, and where did you search for prior work (line 224)?

## 7. In my own words

**The theorem.** A pencil realization gives each body a point and a plane through it. Each hinge passes through the point and lies in the plane at both of its ends, so the hinges at a body are both concurrent and coplanar.
- **(a)** Every multigraph, over any infinite field, has such a realization at the generic body-hinge rank, 6(n − 1) minus the deficiency.
- **(b)** For simple graphs one can also make adjacent panels distinct, so each hinge is the meet of its two panels. Equivalently, by polarity, adjacent points distinct, so each hinge is the join of its two points: a molecular framework at generic rank with coplanar bonds at every atom.
- **(c)** A simple graph that has some nondegenerate realization has one at generic rank. Neither hypothesis can be dropped: K4 and the double edge show it.

**The plan of the proof.**
1. An induction reduces (a) and (b) to simple 2-edge-connected graphs on at least three bodies. Katoh and Tanigawa's method of adding edges to a realized subgraph fails, because each added edge imposes two cross-incidences, and at K4 these cannot be met.
2. For those graphs, place the bodies at generic points of a plane and lift them by heights. A later induction shows that a generic lift reaches the deficiency rank. Each step needs only one witness, over a picture whose lifting space has the least possible dimension; a polynomial section spreads it to generic pictures.
3. Claim (c) gets its own induction, because generic lifts can be degenerate (K_{2,3}).

**Lifting pictures.**
- Choose heights so that each closed neighbourhood lifts into a plane. These heights form a linear space L(q), the space of scenes of the incidence structure whose faces are the closed neighbourhoods.
- Each body gets its lifted point and the plane of its lifted closed neighbourhood. Each hinge is the line through its two points, and it lies in both panels because each end belongs to both closed neighbourhoods.
- So, with adjacent points distinct, the pencil condition becomes "closed neighbourhoods coplanar", which is linear in the heights.
- The flat picture has rank 6n − 3 − dim L(q), and at a generic picture dim L(q) = 3 + def_2: a partition count gives the lower bound, and Katoh–Tanigawa in the plane gives the upper bound. So the flat picture falls short by def_2 − def_3. The non-affine heights have to make up the difference, as the theta fold does, taking the rank from 29 to 30.

## 8. Overall judgement

Yes, a rigidity theorist can read these four sections start to finish. Sections 3 and 4 are clear, well chosen and correct, with honest attribution.

What stands in the way, most serious first:
1. Section 1's proof and the formalization note (165–184), which rest on unstated material and an unclear first/second form switch.
2. Nondegeneracy is given without motivation.
3. Formalization meta-text distracts a mathematical reader.
4. Notation changes roles across sections.

Fixing 4.1 and 4.5, and adding a paragraph that states the d-dimensional theorem and explains nondegeneracy, would remove most of the friction.

## Small items
- 98: "applied to the hinges" should say "applied to the Plücker vectors of the hinges", since the images need not be lines.
- 115–117 vs 276–279: "flat pencil" means both the set of lines and the two-dimensional span of their Plücker vectors.
- 252: the duplicated "second part".
- 827, 938, 976 vs 955: two phrasings of one hypothesis (at least three members per closed neighbourhood, degree at least two).
- 868: the minimum-degree hypothesis is implicit; state it.
- 243 vs 955: the reduction targets 2-edge-connected graphs, while the proposition covers a wider class. Consistent, but say so.
- 885: `\Q` is presumably a macro defined elsewhere.
- 510: the circular caption.
- 217–218: the "formalized" remark; explain it or drop it.
