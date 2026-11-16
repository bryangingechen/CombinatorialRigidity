# Cold read of `pencil-theorem.tex`, sections 5–8 (lines 1111–3171)

**In short:** sections 5 and 7 can be followed and checked line by line, and they hold up. Section 6 can be followed through about half its steps: the contraction is believable with effort, but the short chains and the existence of an additive set are assertions a reader cannot check. Section 8 is a well-organized overview whose arithmetic is right; it is not a proof a reader can verify. I found nothing false in the mathematics. The problems are imprecisions, one gap in a justification, and presentation.

## 1. What I read and how carefully

**Sections 1–4 (lines 1–1110).** I read these once, at referee speed, as background. I re-checked the examples I needed later by computer: the theta graph (dim L(q) = 4, flat rank 29, fold rank 30, det(p_a, p_3, p_4, p_b) = −1), K_{2,3} (the explicit realization has rank 24), and the 4-cycle at rank 17 in the K_4 picture. All agree with the text. Nothing in those sections stopped me, apart from a few jargon items listed in §3.

**Section 5, the reduction (1111–1374).** I re-derived the whole proof:
- the five-case split and why exactly one case holds;
- every number in the two-body case (deficiencies 6, 1, 0; motion space of dimension 7; ranks 0, 5, 6);
- both directions of the deficiency formula at a cut;
- the gain of 10 − 6 > 0 that justifies the contraction at parallel edges;
- the motion count after contraction;
- the projective move of the moving-one-side lemma (`rlem:pencil-theorem-move`) and the incidences it secures;
- the cut-edge rank inequality (from the motion space), which I proved independently.

I checked the reduction-cases figure against its caption.

**Section 6, the induction on lifted pictures (1376–2239).** Re-derived in full:
- the scheme, including the common non-root argument;
- the cut vertex, including why the restriction map is onto;
- the chain of bridges: the rank count, the deficiency count, and the extension of heights;
- the cycle step;
- the closed-polygon lemma: every ψ image, both determinants equal to 1, the Y∞ relations, and independence of Y0, Y5, Y∞. I also confirmed by exact rational arithmetic that the Plücker vectors have rank 3, 4, 5 and 6 for n = 3, 4, 5, 6;
- the placement for m ≥ 6, and the hexagon placement of the long chain (every lifted point matches Y0–Y5);
- that z* lies in L(q), and the k ≥ 4 / k ≥ 5 remark;
- the chain bound and the proof that its right side is at most 6;
- the equivalence between the planar condition and "adding ab lowers def₂ by two";
- why a general height puts p_b off π_a and p_a off π_b (each incidence is one linear condition, so codimension ≥ 2 forces each to be proper);
- every row of the case table: why the sides satisfy the hypotheses, the maximal planar-rigid set, the k = 1 conditions from sparsity, the lemma on bodies of degree two, the 6n/5 edge bound and the value −2;
- the theta graph with paths of one, three and three edges, by hand and by brute force over partitions: def₃ = 0, def₂ = 1, the graph is sparse, G[W] has def₂ = 1, G/W is a triangle with def₂ = 0, and 30 = 18 + 12.

I reconstructed the contraction step only after supplying my own version of the system M(t); see §4. The short-chain sketches I reconstructed only in part.

**Section 7, nondegenerate realizations (2241–2714).** Re-derived:
- the parametrization: the incidences, and the converse that every nondegenerate realization arises from a parameter;
- the "general nondegenerate realization" principle;
- the small cases and the disconnected case;
- the cut-edge step: the choice of τ, the construction of g, each nondegeneracy condition, and the count;
- the degree-one step;
- the step without a planar-rigid set: the normal vector (α, β, −1, γ), affine independence, and the auxiliary graph used to separate panels (I re-derived def₂(G⁺) ≤ def₂(G) − 1 from sparsity);
- the lemma on a pendant triangle or a body of degree two, in full. That includes the claim that W₀ \ {x} is rigid: I proved it from c(W₀ \ {x}) = 1 and sparsity; the text only cites it;
- the pendant-triangle and degree-two steps;
- K_{2,3}: the values 1, 2, 1, and 18 + 6 = 24.

I checked by computer that random lifted pictures of the theta graph above, C₅ and the theta graph with three two-body chains are nondegenerate at the deficiency rank, and that for K_{2,3} condition (ii) fails, as the text says.

**Section 8, every dimension (2716–3171).** Re-derived:
- the deficiency-stabilization lemma (`rlem:pencil-theorem-stable`) and the remark on which graphs fall under the fourth row in every dimension;
- the flat-rank formula and the term (D − 6)(|V| − 1);
- the hinge-polar description and the bound 4 − |S|;
- the edge count, step by step (|V₁| − 1 = n − m + e(V₁), and the final bound −(ℓ + 1));
- the codimension C(d−1, 2), κ = 3 − min(d − 2, 3), the values of d + κ, and 2d − 1 ≥ 7;
- the argument that every lift is trivial at a lifted picture, with the dimension count 4 = 4.

The two-stars linear algebra, the r-split and the extension lemmas for lifts I took on trust.

**Computer checks.** On 60 random simple connected graphs with 4–8 bodies and minimum degree two, I took random integer pictures and random heights in L(q):
- dim L(q) = 3 + def₂(G) every time;
- the lifted picture reached the deficiency rank in d = 3, 4 and 5 (in d = 4, 5 I used b_u ∧ b_w as the text prescribes). The one miss was a degenerate random draw on C₄; 40 out of 40 redraws gave 18;
- the stabilization lemma and the fourth-row remark held for d up to 6.

All throwaway files are deleted. One process slip: I wrote them in a sibling folder of the scratchpad rather than inside `coldread-5-8`. Nothing in `coldread-5-8` was touched.

**Taken on trust.** Every `\cref` to another chapter; all citations of Katoh–Tanigawa (KT), Whiteley, Sugihara and Jackson–Jordán; and the lemmas named in §4 as not reconstructible.

## 2. Where I lost the thread (most serious first)

1. **The existence of an additive set, lines 2134–2163.** This is the one place I could not follow the logic in order.
   - The paragraph interleaves three sub-cases: a chain with two interior bodies; no two bodies of degree two adjacent with G rigid; and no two adjacent with G not rigid.
   - "the proof uses this when G is rigid" (2148) has an unclear antecedent.
   - The decisive sentence, "In a sparse graph either choice gives W the least value of 3(|X|−1) − 2e(X) among the sets X that contain it" (2160–2162), carries the whole argument and gets no explanation at all.
   - I did reconstruct the rest: that a non-adjacent two-body chain failing its planar condition gives a set X ∋ a, b with c(X) = 1, which is then rigid; that no body outside W has two neighbours in it; and that "least c among supersets" implies additivity. That last implication takes three lines and could be in the text.
   - I could not see why a maximal rigid set avoiding a body of degree two should minimize c among its supersets.
2. **The heights along the contraction curve, lines 1643–1684.** The system M(t) is described only as "written in coordinates magnified by 1/t about (q_r, 0) at the bodies of W and their neighbours" (1645–1646). I could not tell which variables are rescaled.
   - I rebuilt a workable version: rescale the plane of each body c of W as ζ′ = k_c + ℓ_c(x′), keep the actual h_v at the outside neighbours, and divide by t. With that version every claim in 1650–1684 checks.
   - The reader has to invent it.
   - Lines 1619–1621 ("a height z over q gives the height t z_c ...") also read at first as if the shrunk height lay in L_G(q(t)). It does not; the next paragraph quietly corrects this.
3. **Chains with one and two interior bodies, lines 1981–2023.** For two bodies, "places x₂ in π_b, on lines through y chosen so that the span gains a dimension" (2007–2009) does not say what happens when ρ + Λ′ already contains every line through y. For one body, the role of "range over a space of dimension at least two" (2021–2023) became clear only after I worked it out (§4).
4. **Section 8, "Third", lines 3042–3080.** This is a dense list of dimension-specific facts (two-stars codimension, κ, r, d + κ ≤ 6). I can check that the numbers agree with one another, but nothing here is an argument a reader can verify.
5. **The constant switching between "the form of this chapter" and "the polar form"**, and between chapters that use p, q, b⁰, n or Π for the same objects (1414–1420, 2343–2348, 2411–2417, 2723–2735, 3087–3091). Each passage is consistent once decoded, but decoding costs real effort. Lines 2344–2346 ("its vectors b⁰_v are our points and its vectors n_v our normal vectors") took me several minutes.

## 3. Terms and symbols used before definition, or never defined

- **"node"** (1334: "so no node states the reduction with its hypothesis"). Blueprint jargon, undefined for a mathematical reader.
- **"the detail chapter"** (2687, 2713, 2871). Never says which chapter.
- **"condition (T1) of `lem:pencil-d-lift-transfer`"** (2469). Meaningless without the other chapter.
- **"two-connected"** (2078). Not defined; the table uses "G − v is disconnected", which is the working definition.
- **"pendant triangle"** (2402). Used before line 2614 and the heading at 2644, and only defined implicitly there.
- **"suppressed"** (1399). Used before its definition at 1838.
- **"planar value"** (2088, 2159). Fine to infer, but not defined.
- **"configuration"** (1418, 2871) and the notation **b⁰_v, Π⁰_v** (2345, 2413, 3091). These are other chapters' notation, mentioned without being needed.
- **M(t)** (1647). Not defined precisely (see §2).
- **Overloaded symbols:**
  - *r*: the contracted body (1566), a rank (1048, 2883), and the dimension of the space of differences (3072).
  - *ℓ*: a line (663, 2669, 2705) and the maximum number of interior bodies (3004).
  - *b*: a chain end, while b_v are normal vectors in section 8. "Π_a and Π_b" sits right next to b_v at 3068.
  - *y*: picture coordinates, the bodies y₁ and y₂ (2180), "the point y of x₁" (2002), the vectors y₁, y₂, y₃ (2304), and y ∈ π_v (3110).
  - *ψ*: 1756 and 3096. *ζ*: 721 and 3092. *φ*: 847 and 3093.
  - *P*: the determinant polynomial (1883) and a partition.
  - *E*: a polynomial (2454) and the edge set E(G).
  - *c*: number of cut edges (1202), a body of W (1617), a body (2645), and c(P) (2840).
  - *t*: the curve parameter, and t = def₂ (2847).
  - *W*: a set, and a span in section 4 (855).
  - *x, y, z*: bodies of K_{2,3}, picture coordinates, and heights.

## 4. Steps I could not reconstruct, and statements that are imprecise, wrong or overstated

### Verified wrong or inconsistent (minor)

- **Lines 2031–2032:** "In the first two rows V₁ and V₂ are the two sides, and W is the set contracted." W does not occur in the first two rows. The sentence is garbled.
- **Caption of `fig:pencil-contraction-curve`, lines 1710–1711:** "moves to q_r along the segment ..., dashed". In the image the movement segments run along the solid edges rc₁ and rc₂, with small arrowheads. The only dashed segment is the vertical one joining the two open circles, which is the edge c₁c₂ at t = 1/2. The caption does not mention it.
- **Line 2935–2936:** "proved as in §6 ... with the same steps". This conflicts with:
  - lines 2992–2993, which say the chain steps with one and two interior bodies "are not proved in dimension d";
  - the new step of embedding dimension three (2985–2991);
  - the edge count that replaces the chain rows (3000–3040).

### Imprecise, or stronger than the argument given

- **Line 3036–3037:** "The count allows ℓ = 2 at d = 4 ... and ℓ = 3 from d = 5 on." The condition 3(ℓ + 1) ≤ D allows ℓ = 4 at d = 5 and ℓ = 6 at d = 6. As written it reads as a maximum. It is harmless, since three is what the case analysis needs, but it should say "at least 3".
- **Lines 1972–1976, the step at three interior bodies, d = 3:** "... contains them only if it is all of ∧²K⁴". As a statement at a fixed configuration this is false. If ρ is a 2-dimensional subspace of the linear complex of lines meeting p_{x₁}p_{x₃}, with ρ ∩ Λ″ = 0, then ρ + Λ″ is that 5-dimensional complex. The claim needs "at general points of the chain", which section 8 states (3064–3065) but section 6 omits.
  - At d = 3 I can supply the argument. If ρ = 0, then ρ + Λ″ has dimension at most 3, so it cannot contain the 5 dimensions of lines through p_{x₁} or p_{x₃}. If ρ ≠ 0, a general line p_{x₁}p_{x₃} (p_{x₁} ∈ π_a, p_{x₃} ∈ π_b) is not reciprocal to a nonzero screw of ρ, so ρ is not inside that complex, and ρ + Λ″ is everything.
  - The text's "an argument on the relative screws" is presumably this; one sentence would settle it.
- **Lines 2457–2460, putting bodies back:** "such a realization exists, as no body of H loses a neighbour of degree at least three". That reason covers condition (ii). It does not cover condition (iii) at a body whose degree falls from three to two: for example u in the degree-one step when deg_G u = 3, or c in the pendant triangle when deg_G c = 4.
  - In G nothing forces the three remaining points to be non-collinear.
  - When both remaining neighbours have degree at least three, (ii) at u in G does force it: three independent panels mean the hinges π_u ∩ π_{w_i} are distinct lines.
  - Otherwise the claim needs genericity in the parametrization. I believe it, but the text's justification is incomplete.
- **Line 1619–1626:** the shrunk height (t z_c on W, z_w off W) is generally not in L_G(q(t)), because bodies outside W adjacent to W break it. The text never says so, so the first reading misleads.

### Sketches I believe, and what the omitted detail must show

- **The contraction (1593–1702).** I believe it. The omitted detail must show that with an explicit M(t):
  1. at t ≠ 0 the kernel is exactly L_G(q(t));
  2. at t = 0 the restriction to W lands in L_{G[W]}(q), and the kernel of that restriction injects into heights of G/W vanishing on N[r];
  3. the solutions coming from G/W with z_r = 0 lie in ker M(0).

  With my version of M(t) all three hold, and the dimension sandwich 3 + def₂(G) ≤ dim ker M(t) ≤ dim ker M(0) ≤ 3 + def₂(G) closes as stated.
- **Three or four interior bodies (1952–1979).** I believe it. The insertion lemma is a limit argument I reconstructed: put p_{x₂} = p_{x₁} + s·w. The hinge x₁x₂ tends to the line through p_{x₁} in direction w, and x₂x₃ tends to x₁x₃, so for general s semicontinuity gives Λ″ + p_{x₁}∧w. The four-body case is immediate.
- **One interior body (2011–2023).** Partly. I reconstructed the dimension bound: the kernel of z ↦ h_a − h_b lies in L_{G₁+ab}(q), so the image has dimension at least def₂ drop ≥ 2. The omitted detail must show that choosing q_{x₁} on the zero line of h_a − h_b for a general height still leaves the picture general enough that dim L(q) = 3 + def₂(G), so that the lemma on one lifted picture applies.
- **Two interior bodies (1999–2009).** I cannot reconstruct it. The omitted detail must handle the case where ρ + Λ′ contains every line through y. Five of the six edges of the tetrahedron on p_a, y, y∞, p_b meet ℓ = yy∞, so they span only the complex of lines meeting ℓ. Presumably one must show that ρ is not contained in that complex.
- **The existence of an additive set (2134–2163).** Not reconstructible at the step named in §2.1.
- **Section 8.** Not checked beyond arithmetic:
  - "If r ≤ 2 then ρ has dimension at most two" (3073–3074);
  - `lem:pencil-d-stars-four`;
  - "The same holds at the restriction to X of a general nondegenerate realization of G" (3160–3161);
  - the extension of lifts at a cut edge, a pendant body and a pendant triangle (3131–3134).

## 5. Inconsistencies

- **The table against the steps for k = 1.**
  - The step list (1398–1401) and the sketch (1981–1988, 2011–2012) say the k = 1 step needs non-adjacent ends, the planar condition and def₃(G[V₁]) ≤ def₃(G).
  - The table row (2067–2070) lists only def₃(G[V₁]; a, b) = def₃(G[V₁]).
  - The text reconciles them only at 2094–2098, via sparsity. I checked the reconciliation: a triangle violates sparsity; c(X ∪ {x₁}) = c(X) − 1 forces the planar gap ≥ 2; and merging gives def₃(G) ≥ def₃(G₁; a, b).
  - A reader meeting the table first will think it contradicts the step.
- **Hypotheses of the steps.** The contraction theorem assumes "simple two-edge-connected" (1562), while every other step assumes "simple connected, degree ≥ 2". This is consistent only because of the row order (row 1 fails first), and that is never said at 1562.
- **Contraction-curve figure.** See §4.
- **Range of the three-body step.** Line 3049 says it is proved for 4 ≤ d ≤ 6, while the criterion d + κ ≤ 6 also covers d = 3 (κ = 2, d + κ = 5). Section 6 proves d = 3 separately, so this is a presentational, not logical, inconsistency.
- **Use of the minimal planar-rigid set.** Section 7 (2684–2689) says the step at a body of degree two uses W₀ "at d = 3 only" for the deficiency. Section 8 (3148–3164) uses it for lifts. This is consistent, but it is announced twice in different words.
- **Figures.** The reduction cases, cut vertex and chain of bridges, chain suppression and K_{2,3} figures all match their text.

## 6. What I would ask the authors

1. Write M(t) explicitly: which unknowns, which rescaling, and the equations at outside neighbours of W.
2. Why does a maximal rigid set that avoids a body of degree two have the least c(X) among its supersets in a sparse graph? Also, please state the three-line proof that this implies additivity.
3. In "Putting bodies back", what guarantees condition (iii) for H at a body whose degree drops to two?
4. For the two-body chain: what is done when ρ + Λ′ contains every line through y? Is the needed fact that ρ is not inside the complex of lines meeting ℓ, and where does the planar condition give it?
5. For the one-body chain: how is generality of the picture (dim L = 3 + def₂(G)) kept when q_{x₁} is chosen together with the heights?
6. Add "at general points of the chain" to the three-body claim in section 6, or give the reciprocity argument.
7. In section 8: why does r ≤ 2 force dim ρ ≤ 2?
8. Replace "with the same steps" (2935); fix the sentence at 2031–2032 and the figure caption; replace "node" and "the detail chapter" with names a reader can resolve.
9. Consider renaming the overloaded symbols, at least r, b, y and ℓ.

## 7. Summary in my own words

**(a) The theorem.** Over any infinite field, every finite multigraph has a body-hinge framework at the generic (Jackson–Jordán / Tay–Whiteley) rank 6(|V| − 1) − def₃(G) in which each body carries a flat pencil: a point and a plane through it, with every hinge at the body through the point and inside the plane.

For simple graphs one can also make adjacent points distinct, or equivalently by polarity adjacent planes distinct. So molecular frameworks with coplanar bonds at each atom, and panel-hinge frameworks with concurrent hinges on each panel, reach the generic rank.

Claim (c) uses a stronger "nondegenerate" condition:
- adjacent points distinct;
- maximal independence of the panels of the bodies of degree at least three around each body;
- maximal independence of the points around each body of degree at most two.

A simple graph that has some nondegenerate realization has one at the generic rank. In dimension d the same holds with D = C(d+1, 2), a panel hyperplane and a (d−3)-flat.

**(b) Claims (a) and (b) at d = 3.**
- *The reduction (section 5)* is an induction on bodies, then edges:
  - a loop takes any line of its body's pencil;
  - two bodies are realized by hand;
  - a cut of at most one edge: realize the two sides, move one side by a projective map so that each end's point lies in the other end's plane, and use the line through the two points as the hinge. Deficiencies add with +6 − 5c, and the cut edge adds at least 5 to the rank;
  - parallel edges are contracted, the identified bodies get one point and one plane, and the doubled edge gets two distinct pencil lines, which forces equal screws;
  - only simple two-edge-connected graphs remain.
- *Lifted pictures.* For those graphs, place bodies in the plane in general position and lift by heights that are affine on every closed neighbourhood (the lifting space L(q)). Every cross-incidence then holds automatically. The flat lift has rank 6(|V| − 1) − def₂, so the heights must make up def₂ − def₃.
- *The induction (section 6)* is on bodies. Each step produces one lift (q, z), with q general so that dim L(q) = 3 + def₂, at the deficiency rank; Cramer's rule and semicontinuity then make a general lift reach it too. The steps:
  - equal deficiencies: the flat lift;
  - a cut vertex or a chain of bridges: rank additivity, with heights extended affinely from the side;
  - a cycle: an explicit polygon with independent hinges;
  - chains of degree-two bodies, counted with the rank along an ear: a long chain uses the explicit hexagon; shorter chains compare with the graph with x₂ suppressed and gain the missing dimension by placing x₂;
  - contraction of a rigid set W that is additive in the plane: shrink W to a point along a curve of pictures; additivity keeps the lifting system from jumping at t = 0; a block-triangular rank bound adds the ranks of G[W] and G/W.
- *The case analysis.* Once the first five rows fail, G is sparse in the planar count, so it has at least four bodies of degree two, all lying on chains. If no chain step applies, an additive set exists.

**(c) Claim (c) (section 7).**
- Parametrize nondegenerate realizations polynomially: points as triple cross-products of panel normals of the bodies of degree at least three around them, and panels of bodies of degree at most two as cross-products of the points around them. A "general nondegenerate realization" then makes sense, and any rank lower bound reached once is reached generally.
- Induct on bodies:
  - small cases and disconnected graphs are direct;
  - a cut edge: keep the edge on both sides, then glue by a projective map that matches the edge's line and chooses new panels at its ends to keep (ii);
  - a pendant body;
  - a two-edge-connected graph with no planar-rigid set: a general lift with distinct panels is already nondegenerate, because the necessary conditions cap condition (ii) at three panels;
  - otherwise a minimal planar-rigid set yields either a pendant triangle (glued at a cut vertex, +12) or a degree-two body x whose neighbours a and b have degree at least three, are non-adjacent, and def₃(G − x) = def₃(G). Then put p_x on π_a ∩ π_b off the line p_a p_b; the rank along an ear adds 6.

**(d) Dimension d (section 8).**
- The lifted point becomes the normal of the panel hyperplane; d − 2 heights from the same planar L(q).
- The reduction carries over with D − 1 conditions per edge and a linear map g at a cut. Whether a hinge exists now also needs dim(Π_u ∩ Π_v) ≥ 2.
- The induction keeps the first five rows; polygons with D vertices are built one vertex at a time.
- If def₃ = def_d, embed the dimension-three result with zero extra heights.
- Otherwise the one- and two-body chain steps are not available, since from d = 5 on two 3-dimensional planes can meet only in zero. An edge count replaces them: when all chains are short (ℓ = 2 at d = 4, at least 3 from d = 5), V₁ contains a d-rigid set that is additive in the plane.
- The three-body step works only for d + κ ≤ 6 and is used only at d = 4; the long chain needs k ≥ D − 1.
- Claim (c) lifts a general nondegenerate three-dimensional realization by d − 3 "lifts" (heights over its points). The extra difficulty is extending lifts across a body of degree two, solved by showing that all lifts on W₀ \ {x} are trivial.

## 8. Overall judgment

The reader you describe can follow **section 5 start to finish**: every case closes and I verified each one. They can follow **section 7** almost entirely; I reconstructed every step, with one gap in a justification (condition (iii) when bodies are put back).

**Section 6** splits. The scheme, cut vertex, bridges, cycles and the long chain are complete and correct. The contraction is believable only once the reader rebuilds M(t). The steps for one and two interior bodies, and above all the existence of an additive set, are assertions the reader cannot check from this text. Those are exactly the hard combinatorial and geometric core of the proposition.

**Section 8** is a navigational overview, not a proof. Its arithmetic is right, and it says where dimension enters.

What stands most in the way:
1. the unexplained "least c among supersets" step in the additive-set argument;
2. the undefined M(t);
3. the sketchy two-body chain;
4. heavy overloading of symbols;
5. constant translation between this chapter's form, the polar form and other chapters' notation, with a citation to an unseen lemma in nearly every sentence.

Nothing I checked is false. My random tests of the proposition in d = 3, 4, 5 also support the theorem's statement independently of the text.
