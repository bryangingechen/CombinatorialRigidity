# Cold read of `pencil-theorem.tex`, "The pencil realization theorem"

**Bottom line.** I found no mathematical error. Every example's numbers check, by hand and by exact computer computation. A reader with the stated background can follow the chapter and come away knowing why the theorem is true. What gets in the way is presentation: the opening proof that leans on later material, the polar-form bookkeeping, notes about the formalization in the main line, and two short-chain sketches whose dependencies are unclear.

## 1. What I read and how carefully

I read all nine sections in order (lines 1–3723) and looked at all eleven figures where the text includes them.

**Re-derived by hand:**
- **Section 1.** The deficiency bound, the two-bodies/two-edges counterexample to (b), and the necessity of the two conditions on nondegenerate realizations.
- **Section 2.** All four rank facts, including the ear formula from the motion space. Also the bound along an ear, def₃ ≤ def₂ for connected graphs, "planar-rigid implies rigid", and invariance of the deficiency under contracting a rigid subgraph.
- **Section 3.** All examples: the cycle count, the triangle, the cross-incidences, K₄ (rank 18, its 4-cycle at rank 17, the minimal-subgraph enumeration) and K₂,₃ (construction, nondegeneracy, rank 24).
- **Section 4.** The lifting lemma, the L ≅ F identification, the flat-rank proof, the lower bound, the planar-framework identification behind the upper bound, the theta graph, and the one-witness sketch (the Cramer section argument).
- **Section 5.** All five reduction cases and the move lemma.
- **Section 6:**
  - the scheme, cut vertex, chain of bridges and cycle;
  - the polygons lemma, every ψ-image and determinant;
  - the long chain, including the placement of q*;
  - the contraction sketch. I re-derived the M(t) equation at 1690, the description of ker M(0) in both directions, and the kernel bound at 1722–1726;
  - for the 3/4-chains: the chain bound, the two-stars hyperplane and the bilinear dichotomy;
  - for 2-chains: one case of the insertion;
  - for 1-chains: the whole construction;
  - all ten table rows, the degree-two lemma, both consequences of the count, the additive-set case analysis line by line, and the 1-3-3 theta example.
- **Section 7.** Every step: the parametrization, the cut edge (including the map g), degree one, no planar-rigid set (normal vectors (α,β,−1,γ) and affine independence), the planes-separate count, the good-ear lemma, the pendant triangle, the degree-two step and K₂,₃.
- **Section 8.** The stabilisation lemma, the flat-rank formula, the codimension C(d−1,2), the edge-count inequality at 3226, the ℓ/D table and the κ arithmetic.

**Computed exactly** (rational arithmetic, scratch scripts since deleted):
- **Theta graph.** det(p_a,p₃,p₄,p_b) = −1 ✓. The fold has rank 30 and the flat picture rank 29 ✓.
- **Polygons lemma.** The closed n-gons have hinge rank 3, 4, 5, 6 for n = 3…6 ✓.
- **Brute-force deficiencies** for K₄, K₂,₃, both theta graphs, the prism, K₃,₃, W₅, the cube, C₅, C₇, theta(2,3,4), (3,3,3), (1,4,4), (4,4,4), (1,2,5), (2,2,2,2), subdivided K₄ and a barbell.
- **A numerical test of the main proposition** (line 1069). On each of those graphs I took a random admissible picture, computed L(q) and its dimension (always 3 + def₂), took a random height in L(q), and computed the rank of the lifted picture. It equalled 6(|V|−1) − def₃ every time. The flat rank equalled 6(|V|−1) − def₂ every time.
- **Contraction-curve figure.** I enlarged it to look for the arrows its caption mentions.

**Taken on trust:**
- every `\cref` to another chapter, and in particular:
  - the insertion lemmas `lem:pencil-insertion` and `lem:pencil-insertion-two`;
  - `lem:pencil-generic-steer`;
  - `lem:pencil-d-stars-three` (the d + κ ≤ 6 criterion);
  - `lem:pencil-d-ear-free`;
  - `lem:pencil-d-nondegenerate-feasible`;
  - the dimension-d contraction and chain lemmas;
- all KT page and lemma numbers, and all literature attributions in Section 9 (no web search);
- that Katoh and Tanigawa's planar realization can be taken with adjacent panels distinct (see 4.4 below).

Section 8 I read as the overview it says it is: I checked its counts, not its sketches.

## 2. Where I lost the thread (most serious first)

1. **The proof of the theorem at lines 178–209.** It "proves" the d = 3 theorem by deferring to the every-dimension theorem. That uses hyperplanes and (d−3)-flats, def_d, "the lifted points of Section 4", and nondegeneracy "with the points and the panels exchanged" (193–198), none of which exist yet. I could not check it until after Section 8 (2973–2988). On first reading it also left me unsure which form, points or panels, the chapter's own proof would produce. It is coherent in the end, but it reads as the proof when it is only bookkeeping.

2. **Two interior bodies (2068–2094).** "Take a lifted picture of that graph from the step with one interior body, below, at which it and G[V₁] have their deficiency ranks." The table (row k = 2) says the proposition is assumed at the graph with x₂ suppressed, call it G′. The step needs three things at one lifted picture of G′:
   - G′ at its deficiency rank;
   - G[V₁] at its deficiency rank;
   - p_b ∉ π_a and p_a ∉ π_b.

   The scheme's argument does not deliver the last two, because restricting heights from G′ to G[V₁] is not onto: its image is the hyperplane δ_z(q_{x₁}) = 0. The one-interior construction delivers the last two. But it gets G′'s rank only through def₃(G[V₁]) ≤ def₃(G′), which the k = 2 row does not provide. The step is fixable: the assumed proposition at G′ gives a dense open set of good heights in L_{G′}(q), and the w(q′) construction shows that the other conditions are a nonempty open set there too, so the two meet. But the text does not say this, and I had to reconstruct it.

3. **Three or four interior bodies (2001–2048).** The step "takes a lifted picture of G″ at which both have their deficiency ranks". It then splits on ρ "before it places the chain", and re-places x₁ and x₃ generically in π_a and π_b. How the deficiency rank of G″ survives that re-placement is left to "Throughout, the bodies of the chain move … in a polynomial family over fixed data on V₁" (2045–2048). I believe it, but that sentence carries the whole genericity argument.

4. **The additive-set case split (2284–2336).** There are three cases (a 2-chain with non-adjacent ends; adjacent degree-2 bodies; neither). These cross with def₃ = 0 versus def₃ > 0, and with "maximal avoiding x" versus "least value". It took me two passes to see which combination uses which construction (2307–2316). Every step checks out. A four-line table would help.

5. **Polar-form bookkeeping across the whole chapter:**
   - the lifted point is a point in Sections 4–6 but a normal vector in Section 8 and the later chapters;
   - the notation (b⁰, Π⁰) appears at 2592 in the middle of the d = 3 claim-(c) argument;
   - Section 8's (b, Π) is the chapter's (p, π) read the other way.

   I verified it is all consistent. But the reader has to hold two dictionaries at once.

6. **Section 8, "Third" (3263–3296).** I followed the codimension count and the κ arithmetic. I could not see why d + κ ≤ 6 is the right criterion.

## 3. Terms or symbols used before their definition, or never defined

**Used before definition:**
- Plücker vector: line 50; defined 318–321.
- General position: line 70; defined 469–478.
- The polarity x ↦ x^⊥: line 100; defined 328–333.
- def_d, D, hyperplane, (d−3)-flat, "lifted points", "nondegeneracy in the exchanged sense": lines 179–198. Defined at 351–361, at 725–742 (lifted points), and at 2938–2988.
- Two-edge-connected: used at 287 and 677 (K₂,₃); defined only at 1133–1135.
- (b⁰, Π⁰): line 2592; explained only at 3305–3307.

**Never defined, or defined only in passing:**
- "Minimal spanning subgraph" (644): the meaning, minimal among spanning subgraphs of the same deficiency, is only implied.
- How a loop counts in the degree. This matters a little at 143–146 and 1137.
- "Correlation" (335): standard, undefined.
- "Extensor" (2941): named only.
- "The flat split" (3540): used as a term; it is only the argument of the flat-rank proof (888).
- "Grade k = d − 1" (3665).
- "Pencil hub", "usable", "main picture", "configuration" and the other later-chapter names appear only in the dictionary (fine there).

**Overloaded symbols:**
- s: the hinge-span dimension (496, 1771), an increment in the number of parts (1229), the parameters (2489), and the singleton planar value s(X) (2249).
- ζ: a coordinate (725), a height in the polygons proof (1800), and a lift map (3308).
- ℓ: a line (667, 2860) and the chain-length bound (3210).
- t: scalars, the curve parameter, and the number of edges into a set (2328).
- E: E(G) and the extension polynomial E.
- k: the number of interior bodies and the "grade" (3665).

## 4. Steps I could not reconstruct; statements false, imprecise or overstated

**Verified wrong:** nothing.

**Imprecise or overstated:**

1. **The block-triangular bound (453–467).** It is stated with the hypothesis that each hinge is the meet of its two panels. But as stated, rank G ≥ rank G[W] + rank R_W holds for any block lower-triangular matrix, so for every framework. The text then says, at 1360–1365, that it "does not apply there as stated, since the panels of u and w coincide", while the later chapter uses "a bound that holds for every body-hinge framework". At 1616–1618 it checks the hypothesis again. Either the hypothesis is vestigial (the likely case) or rows are defined in some panel-dependent way the chapter doesn't mention. Say which.

2. **Line 114–116** is garbled: "in affine 3-space, the points with last coordinate 1, no two of them are parallel". It is unclear whether "them" means the panels, and whether "no two" means all pairs or adjacent pairs.

3. **Line 962–968 (upper bound on dim L).** "The rank does not drop when the normals move to a general point" needs the hinges of Katoh and Tanigawa's planar realization to be polynomial in the normals, that is, adjacent panels distinct. This is unstated here; it is presumably their nonparallel condition (line 114).

4. **Line 1628–1630.** "It suffices to find a lifted picture of G, over a general picture …". The witness actually lives over q(t), which is not a general picture. What the argument needs, and the last paragraph (1746–1749) supplies, is q(t) admissible with dim L = 3 + def₂(G).

5. **Line 3200–3202.** "from d = 5 on two three-dimensional subspaces of K^{d+1} can meet only in zero" reads as "always meet in zero". It should say "may meet only in zero".

6. **Line 3627–3631.** "It argues the other steps in full" is generous. The claim-(c) steps rest on the existence of E (`lem:pencil-generic-steer`, sketched at 2636–2650). "Without a planar-rigid set" rests on `lem:pencil-x0-planes-separate` (sketched at 2779–2788). The case-analysis side lemmas are cited.

**Suspected, but I cannot check without the other chapters:**
- **Line 1342 versus 1347–1349.** "The induction is `thm:pencil-reduction`", yet "no result of the later chapters states the reduction with its hypothesis". These look contradictory unless `thm:pencil-reduction` states something different.
- **Line 1077 versus 1421, 2133 and 2346.** `thm:pencil-x0-coverage` is named both as the proposition and as the case analysis, while the proposition is also attributed to `thm:pencil-x0-reduction-attains`.
- **Line 3404 versus 1368 and 2390.** The reduction is said to play the role of Katoh and Tanigawa's Theorem 4.9 (pp. 666–667), but their case split is placed at p. 671. Which of their inductions is the counterpart?

## 5. Inconsistencies

**Text and figures:**
- **Figure 6 (contraction curve).** The caption at 1757–1758 says "as the small arrows show". The arrowheads exist but are only about 1 mm at 12 cm width; I saw them only after enlarging the image four times.
- **Every other figure matches its text and caption:**
  - **Figure 1 (pencil):** matches.
  - **Figure 2 (triangle):** matches.
  - **Figure 3 (cross-incidences):** the dashed lines are in the right panels.
  - **Figure 4 (K₄):** matches.
  - **Figure 5 (K₂,₃):** p_x, p_y, p_z on ℓ; p_a and p_b off it.
  - **Figure 6 (lifted picture):** matches.
  - **Figure 7 (theta fold):** coordinates match line 1007; p₄ lies on ζ = ξ.
  - **Figure 8 (reduction cases):** matches.
  - **Figure 9 (cut vertex and bridges):** matches.
  - **Figure 11 (chain suppression):** G[V₁] is K₄ minus ab; consistent.

**Between sections:**
- The rank-fact lemmas carry vestigial hypotheses. Besides the block-triangular bound (4.1), the cut-vertex deficiency lemma is restricted to loopless multigraphs (412–418), although loops never affect the deficiency.

**Notation:**
- **s(X) versus s₃(X).** The dictionary (3717) maps s(X) to "s(X) = s₃(X)". In this chapter the subscript in def₃ means d = 3 (D = 6), but s(X) is the planar (D = 3) value. A reader moving to the later chapters will misread s₃.
- **Swapped point names.** q_v is a picture point here but a point in `sec:pencil`, and p_v versus b_v swap between chapters. The text warns twice (480–488, 3663–3664), but it is still a trap.

## 6. The chapter as a whole

**The opening.** Yes, it tells what will be proved and how. The first paragraph and "The plan of the proof" (280–304) are good. They name the three parts, explain why Katoh and Tanigawa's edge-adding route fails (at K₄), and say why claim (c) needs its own induction. The examples section is excellent motivation. K₄ explains the reduction, K₂,₃ explains claim (c), and the theta graph shows a fold that makes up the gap left by the flat picture.

**Order of sections.** Right. The one change I would make: replace the proof at 178–209 with "Proof: Sections 5–7; Section 8 for every dimension", and move the polarity translation into Section 8.

**Belongs in a remark or later:**
- the formalization note on Lean (211–218);
- the first sentence of "Why pencils" (254–258, "this blueprint");
- "Where the cases are proved" (1342–1365);
- the two passages comparing with Katoh and Tanigawa's cases (1367–1378, 2389–2412), which belong in Section 9;
- the remark that the flat-rank theorem is proved another way (887–891);
- how the later chapter proves the polygons lemma (1852–1859);
- the lifts and (b⁰, Π⁰) paragraph at 2586–2605;
- "Another route" (2900–2905).

There are also many "This is \cref{…}, which states its hypothesis as …" sentences. Each is harmless, but together they double the reading load.

**Missing that I needed:**
- an explicit "fixable as follows" in the 2-chain step (item 2.2);
- one sentence on why the polynomial family in the 3/4-chain steps contains a deficiency-rank picture of G″;
- a small table for the additive-set cases.

**Section 9.** On provenance it is good. It credits Katoh and Tanigawa (the cut, parallel edges, contraction, degree-two counts, the planar theorem), Crapo and Whiteley (pencils, correlations), Tay and Whiteley (polarity), Maxwell, Whiteley, Sugihara, Crapo–Ryan, Jackson–Jordán and Edmonds–Rota. It says clearly what is new.

Unattributed but standard: the one-witness semicontinuity argument, and the elementary cut-vertex and ear rank identities.

The guide table and dictionary would let me go on to the later chapters. The hazards are s₃, def(G̃) and tgt, q_v as a point, the unexplained "grade k = d − 1", and the polar convention. "The two forms in the later chapters" (3645–3665) is the paragraph that makes the jump possible.

## 7. Questions for the authors

1. Is the panel-hinge hypothesis of the block-triangular bound (453) needed for anything? If so, how are the rows of R_W defined?
2. In the 2-chain step, what exactly is assumed at G′: only the proposition, or the one-interior construction together with its hypothesis def₃(G[V₁]) ≤ def₃(G′)?
3. In the 3/4-chain steps, why does G″ stay at its deficiency rank when x₁ and x₃ are re-placed generically in π_a and π_b?
4. Does `thm:pencil-reduction` state the reduction with its hypothesis (compare 1342 with 1349)?
5. Do you have any evidence either way on whether the two necessary conditions for a nondegenerate realization (274–276) are sufficient? A small counterexample search seems cheap.
6. Why exactly is d + κ ≤ 6 the threshold in the d-dimensional 3-chain step?
7. Can claim (b) be strengthened to *all* adjacent pairs having distinct points *and* distinct panels for some class (for example sparse graphs, where the general lifted picture has pairwise distinct panels, line 2754)?

## 8. Summary in my own words

**The theorem.** Over any infinite field, every finite multigraph has a body-hinge framework in projective 3-space with these properties:
- each body gets a point and a plane through it, and all its hinges are lines of that flat pencil;
- the rank equals the generic (Jackson–Jordán) rank 6(|V|−1) − def₃(G).

For simple graphs one can also make adjacent bodies have distinct points, or dually distinct panels. Such a framework is at once a molecular framework whose bonds at each atom are coplanar, and a panel-hinge framework whose hinges on each panel are concurrent. If a simple graph has any nondegenerate realization, it has one at this rank. Here nondegenerate means adjacent points distinct, panels as independent as possible at bodies of degree at least three, and points independent at bodies of degree at most two.

**The reduction.** Katoh and Tanigawa's route (realize a smaller subgraph, then add edges) fails, because an added edge needs both cross-incidences (each end's point in the other's panel). At K₄ these force every 4-cycle below its deficiency rank. So the induction runs over all multigraphs, on bodies and then edges, and adds edges only where the incidences can be arranged:
- **A loop:** any line of the pencil.
- **Two bodies:** explicit.
- **A cut with at most one edge:** realize both sides, then move one side by a projective map so that the cross-incidences hold. The edge adds 5 to the rank and 1 to the deficiency.
- **Parallel edges:** contract the rigid two-body piece and give both ends the same point and panel, with two distinct lines.

Only simple two-edge-connected graphs on at least three bodies remain.

**Lifted pictures.** For a simple graph with minimum degree at least 2:
- Put the bodies at a general picture in the plane. Lift them by heights such that each closed neighbourhood stays coplanar. These heights form a linear space L(q), the scenes of scene analysis.
- The lifted points, the planes of the closed neighbourhoods, and the joins as hinges then form a pencil realization with adjacent points distinct.
- The flat lift (all heights zero) has its motions identified with families of affine functions, so its rank is 6|V| − 3 − dim L(q). Katoh and Tanigawa's planar theorem gives dim L = 3 + def₂ at a general picture. So the flat lift falls short by def₂ − def₃, and the heights must make this up.
- Strong induction on the number of bodies shows that general heights do. Each step builds one witness at the deficiency rank. A semicontinuity lemma (a polynomial section of L(q) through the witness, where dim L is least) upgrades the witness to the general lifted picture.
- The steps:
  - equal deficiencies: the flat lift already works;
  - a cut vertex, or a chain of bridges: ranks and deficiencies add, and heights extend;
  - cycles: explicit polygon coordinates with independent hinges;
  - chains of degree-2 bodies: compare with the graph without the chain, using the ear rank formula. A long chain spans all screws via an explicit hexagon. Chains of 3 or 4 compare with x₂ suppressed and gain the missing dimension by re-inserting x₂. Chains of 1 or 2 need deficiency conditions and a joint choice of picture and heights;
  - contraction of a rigid set W that is additive in the planar deficiency: shrink W to a point along a curve of pictures. Additivity keeps the space of heights from jumping at the limit. At the limit the rows split block-triangularly into G[W] and the contraction G/W.
- **The case analysis.** If none of the first five rows applies, the graph is sparse (no planar-rigid set). It then has at least four bodies of degree 2, so chains exist. If no chain step applies, a counting argument with the planar singleton value s(X) finds an additive rigid set.

**The third claim.** Lifted pictures can't give it: in K₂,₃ every nondegenerate realization puts the three degree-2 points on a line, which a general picture never does. So there is a separate induction:
- The nondegenerate realizations form a Zariski-open set of a polynomial parametrization (points as triple cross-products of panel normals, and panels of low-degree bodies as cross-products of points). So "at the deficiency rank" is a generic property once it holds at one realization.
- The steps:
  - small graphs, the triangle, and disconnected graphs;
  - a cut edge: realize each side together with the other end, choose auxiliary planes, and glue by a projective map;
  - a degree-1 body;
  - no planar-rigid set: a general lifted picture with pairwise distinct panels is nondegenerate;
  - otherwise, a structure lemma gives a pendant triangle (added through a cut vertex), or a degree-2 body with non-adjacent ends of degree at least 3 whose removal keeps the deficiency. That body is put on the meet of its neighbours' panels, off the line through their points; the ear gains 6.

**What changes in dimension d.**
- Hinges become (d−2)-flats, and each panel carries a (d−3)-flat.
- From d = 4 the polarity no longer maps hinges to hinges, so lifted points (now with d−2 heights) are read as panel normals.
- The reduction is the same with D = C(d+1,2).
- The induction keeps rows 1–5 and the chain steps of length 3 or more, with ranges set by D. The 1- and 2-chain steps fail, because two 3-dimensional subspaces need not meet. They are replaced by embedding dimension 3 (when def₃ = def_d) and by an edge count that forces a long chain or an additive set.
- Claim (c) lifts three-dimensional nondegenerate realizations by extra heights. The degree-2 step needs lifts to extend; this holds because x lies in a minimal planar-rigid set, on which every lift is trivial.

## 9. Overall judgment

Yes, the described reader can follow the chapter start to finish. They will come away knowing why the theorem is true: why the reduction is shaped as it is, why lifted pictures realize the pencil condition for free, what the heights have to accomplish, and why claim (c) needs its own induction. The examples are unusually well chosen. Every number I checked is right, and the computer test of the main proposition on eighteen graphs matched in every case.

What stands most in the way:
1. the opening proof that runs through dimension d and the exchanged nondegeneracy before either is defined;
2. the steady stream of cross-chapter pointers, notes on the Lean formalization, and comparisons with Katoh and Tanigawa's numbering inside the main line;
3. the switching between the point form and the normal (polar) form;
4. the two short-chain sketches, where the text leaves the genericity-in-families argument, and in the 2-chain case even what is assumed, for the reader to reconstruct.

None of these hides an error I could find. Each one costs a careful reader a re-read.
