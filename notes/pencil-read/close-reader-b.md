# Cold-reader report on `pencil-theorem.tex`

The chapter is correct as far as I could check and can be followed start to finish by the intended reader. I found no false statement. I found one step I could not reconstruct (the chain of two), a few imprecisions, and several places where the exposition gets in the way.

## 1. What I read, and how carefully

I read all 3723 lines in order and looked at all eleven figures (one zoomed).

**Re-derived by hand, in full:**
- The rank bound (l.66–69) and the four rank facts as far as they can be checked without their proofs. I re-proved the ear formula (l.433–445) from the motion count, and the deficiency bound along an ear (l.447–451).
- All of §3: cycle count, two bodies, triangle, cross-incidences, K4 and its 4-cycles, the list of minimal spanning subgraphs of K4, K_{2,3}.
- §4: the lifting lemma, F(q) ≅ L(q), the flat rank theorem, the lower bound, the theta graph and the fold, and the Cramer sketch for "one lifted picture suffices".
- §5: all five cases of the reduction and the move lemma.
- §6: scheme, equal deficiencies, cut vertex, chain of bridges, cycle, the polygons lemma (every ψ value and determinant), the long chain, the chain bound, the degree-two count, and the (1,3,3) theta example.
- §7: the parametrization, the cut-edge step including the choice of τ, τ′ and g, the degree-one, pendant-triangle and degree-two steps, the affine-independence argument without a planar-rigid set, and K_{2,3}.
- §8: the "deficiency stops changing" lemma, the flat rank in dimension d, the count of edges (l.3225–3230), the codimension C(d−1,2), and the d+κ table.

**Computed** (exact rational arithmetic, scratch file since deleted):
- Polygon lines independent for n = 3,…,6 over ℚ and mod 2, 3, 5, 7.
- Theta graph: def₃ = 0, def₂ = 1, flat rank 29, fold rank 30, det(p_a, p_3, p_4, p_b) = −1, flat 4-cycle rank 17.
- K4 rank 18 and its 4-cycle 17; K_{2,3} rank 24 and both deficiencies 0.
- (1,3,3) theta: def₃ = 0, def₂ = 1. Cycle deficiencies for m = 3,…,8.
- Prism: def₂ = def₃ = 0.

Every number in the chapter that I checked is right.

**Reconstructed from the sketch, with effort:**
- The contraction. I re-derived the M(t) equation at l.1690, the description of ker M(0), both dimension bounds, and the final transfer.
- Chains with k = 3, 4.
- The additive-set theorem: both "consequences" and the s(W) ≤ s(X) argument.
- The good-ear lemma.
- The insertion for k = 2, by a first-order calculation in each of the cases of the missing line.

**Taken on trust:**
- Every `\cref` outside the file, and all KT page and lemma numbers.
- The historical attributions of §9.
- "W₀∖{x} is rigid" (l.2827).
- The parameters exhibited by the "generic-steer" lemma (l.2645–2647).
- "d-rigid and additive in the plane" from the count (l.3232–3238).
- The "exactly when it has one in dimension three" claim (l.3013–3016).

**Where attention ran thin:** §8 from l.3263 to l.3380 (the three-interior-body step in dimension d, and the lifts). I checked its arithmetic but did not reconstruct its arguments.

## 2. Where I lost the thread, most serious first

1. **The chain of two, l.2068–2075.** "Take a lifted picture of that graph from the step with one interior body … at which it and G[V₁] have their deficiency ranks." I cannot see why the suppressed graph G′ has its deficiency rank at the same lifted picture as G[V₁]. Details in §4.
2. **§8, l.3277–3296.** The paragraph on three interior bodies in dimension d is unreadable cold. "This holds at a general picture, as dim ρ is then at most that dimension" has two unclear referents. The case split is given after the conclusion it supports. κ is used before one knows why Π_a ∩ Π_b matters.
3. **The proof environment at l.178–209.** It sits directly after the theorem and deduces the theorem from a d-dimensional statement, with "exchanged" nondegeneracy and "lifted points serve as normal vectors", none of which is yet defined. A first-time reader concludes that the chapter's proof is somewhere else. Only at l.280–304 does one learn that §§5–7 are the proof in dimension three.
4. **The set W, l.2307–2316.** "In the other cases", "in the second and third, when def₃(G) = 0, … or the body removed", "in the second case with def₃(G) > 0 no body is avoided". I had to draw a table of three cases by two signs of def₃ to see which W and which x is meant in each cell.
5. **The k = 3 sketch, l.2010–2017.** "Then x₂ goes at p_{x₁}" reads as a degenerate, non-admissible placement. One has to infer that it is only the witness for a polynomial non-vanishing. The sentence at l.2045–2048 that explains this comes too late and is too terse.
6. **The polar-form caveat.** It recurs at l.190–198, 480–488, 781–791, 1430–1436, 1613–1616, 2911–2926 and 3645–3654. Each time I had to re-check which reading was in force. In dimension three the reader needs it once, at the contraction.

## 3. Terms and symbols used before definition, or never defined

- **"extensor"** (l.2941, 2960, 3152): never defined here. Only the label `def:extensor` appears, at l.320.
- **"minimal graph"** (KT's; l.644, 1367–1370, 2408, 3405, 3415): never defined. l.644 lets one guess "edge-minimal for its deficiency".
- **"ear"** in the lemma title at l.433: never defined. The object is later called a chain; only the dictionary at l.3707 connects them.
- **D**: used at l.187 and defined at l.352.
- **"general for G"** (l.2107–2108, 2121): informal, never tied to the scheme's polynomials.
- **"flat split"** (l.3540, 3577): a later-chapter term used without gloss.
- **"grade"** (l.3665): undefined.
- **"nonparallel"** (l.114–116): the phrase "the points with last coordinate 1, no two of them are parallel" reads as if points were parallel.

Overloaded letters, none fatal:
- **s**: span dimension (l.496), number of split parts (l.1229), the function s(X) (l.2250), the parameter of U(G) (l.2489).
- **S**: motions; the sets S_j (l.1546); the set S in (ii) (l.2978); the structure S_G.
- **t**: hinge scalars, curve parameter, number of edges into a set (l.2328), a vector of K⁴ (l.2483).
- **ζ, ψ, φ**: a coordinate and maps in §§4 and 6, then a lift and linear forms in §8 (l.3308–3312).
- **x, y, z**: bodies of K_{2,3}, and also coordinates and heights (l.665 ff., 2423).
- **ℓ**: a line, and a bound on chain length (l.3210).
- **E**: a polynomial (§7), and the edge set.
- **R_W, R′, R₁**: a matrix and two polynomials.

## 4. Steps I could not reconstruct; statements that are imprecise

I verified nothing to be false.

**Could not reconstruct**

- **l.2068–2075, chain of two.** By the ear formula, when G[V₁] is at its deficiency rank, G′ is at its own exactly when dim(ρ+Λ′) = 2 + def₃(G[V₁]) − def₃(G′).
  - This is automatic when def₃(G[V₁]) ≤ def₃(G′), which is the extra hypothesis of the one-body step (l.2097).
  - The row for k = 2 (l.2170–2172) does not ask it, and I see no reason it follows.
  - Otherwise ρ must contribute. The family (q′, λ) of l.2113–2123 only reaches heights in span(z₀, z₁), so "the proposition holds at G′" does not obviously give a member of that family at which G′ has its rank.
  - Either a hypothesis is missing from the sketch, or an argument is.

**Imprecise, or with a reason missing**

- **l.964–965.** "The rank does not drop when the normals move to a general point" needs the hinges of the Katoh–Tanigawa plane framework to be determined by the normals, that is, adjacent lines distinct. That is the simple-graph (nonparallel) form of their theorem. The text cites only the rank.
- **l.2111–2112.** "δ_{z₀}, which is not constant" is asserted without reason. It follows because δ ranges over a space of dimension at least two and the constants are one-dimensional, but that fact is stated only at l.2124–2127, after it is used.
- **l.2119–2123.** λ does nothing visible: scaling a height keeps the rank and the incidences. I do not see why the conditions are "polynomial in (q′, λ)" and not in q′ alone.
- **l.628–630.** "Three lines of a plane have independent Plücker vectors unless they pass through one point" needs "distinct".
- **l.2138.** "The four chain rows exclude each other" is true of one chain, not of a graph, which can have chains of several lengths. The table is read per graph, in order.
- **l.2141–2142.** "As shown after the table" is done only for k = 1 (l.2203–2207). For k = 2 nothing is shown; see the first item.
- **l.2296–2298.** "When def₃(G) = 0, removing a body x … leaves a set whose partition into single bodies has value at most zero." The value is at most −2 whatever def₃(G) is. The condition belongs to the choice of W, not to this sentence.
- **l.2823.** "The same count gives a pendant triangle" is a different count. One removes both bodies of degree two and uses s(W₀∖{x,x′}) = s(W₀) ≤ 0 together with minimality.
- **l.463–464.** The block-triangular bound is restricted to panel-hinge frameworks, although l.1361–1362 says a bound of the same kind holds for every body-hinge framework. The restriction looks like an artefact, and it forces the detour at l.1363–1365.
- **l.274–276.** The second necessary condition (no triangle with two bodies of degree at least three) is used at l.2647 and l.2804 and never argued. It takes three lines from the cross-incidences. The first condition is argued, at l.593–597.

## 5. Inconsistencies

- **l.1342–1349.** "The induction is `thm:pencil-reduction`", and then "no result of the later chapters states the reduction with its hypothesis". The table at l.3583–3585 again places "the induction" in a later chapter. I cannot tell which is meant.
- **Figure `pencil-contraction-curve` (l.1754–1763).** The prism appears only in the caption. The prism has def₂ = def₃ = 0 (computed), so the case analysis settles it by "equal deficiencies" and never contracts it. The step is legitimate there, since the triangle is planar-rigid, but the figure illustrates the contraction at a graph where the proof does not use it. The "small arrows" are barely visible at print size; I had to zoom.
- **l.190 against l.213–214.** The d-dimensional theorem gives (b) "in the first form". The Lean statement joins (b) "in the second form". Both are reconciled by the polarity, but the reader meets them twenty lines apart with no comment.
- **"rigid".** Defined for sets at l.366–368 and again for subgraphs at l.383–385.
- **Katoh–Tanigawa's case split.** Told at l.1367–1378, l.2389–2412 and l.3398–3415, in slightly different words each time.

All other figures agree with text and captions. I checked the theta picture's coordinates against the drawing, the K4 labelling, K_{2,3} and the reduction cases.

## 6. The chapter as a whole

**Opening.** It says what is proved. How it is proved comes only at l.280–304, after the theorem, a pointer-proof, a Lean note and six italic paragraphs. "The plan of the proof" should come before the examples of use, and the pointer-proof should move to §8.

**Order.** The order of sections is right. The examples before the lifting are what make the reduction and claim (c) intelligible.

**In the main line but belonging in remarks or later:**
- The Lean note (l.211–218).
- "Where the cases are proved" (l.1342–1365).
- The provenance sentences after each result ("This is …, in the polar form; its proof finds a maximal minor …", for example l.1852–1859 and l.2586–2605).
- The "deficiency stops changing" lemma, proved in full at l.3024–3053 and then declared unused, while steps that are used are only sketched.
- "Another route" (l.2900–2905).
- The scene-analysis paragraph at l.811–828, which duplicates §9.

**Missing:**
- A definition of "minimal".
- The argument for the triangle condition.
- One worked graph for the contraction that the case analysis actually contracts. The (1,3,3) theta at l.2351–2387 does this in prose and deserves the figure.
- The row of the table that the §4 theta graph takes. I worked it out: the chain a–1–b, with k = 1.

**§9.** The attributions are specific and properly hedged ("as far as we have found"). I can tell whose each part is. The guide table and dictionary look sufficient to enter the later chapters, though I cannot test that. "Extensor" and "grade" should be in the dictionary.

## 7. Questions for the authors

1. In the chain of two, why does G′ have its deficiency rank where G[V₁] does? Is def₃(G[V₁]) ≤ def₃(G′) implied by the row?
2. What is λ for at l.2119–2123?
3. Is the block-triangular bound really limited to panel-hinge frameworks?
4. Which result is "the reduction" in the later chapters (l.1342–1349)?
5. Do the two necessary conditions suffice on any natural class? You say the question is open; is there a smallest undecided graph?
6. Is the restriction 4 ≤ d ≤ 6 of the three-body step ever felt, given that it is used only at d = 4?
7. Is anything known over finite fields that are large relative to the graph?

## 8. The theorem and its proof, as I understood them

**Theorem.** Give each body a point and a plane through it, and require every hinge at the body to pass through the point and lie in the plane. Even so, every multigraph reaches the generic body-hinge rank 6(|V|−1) − def₃. For simple graphs this can be done with adjacent points distinct (equivalently, by polarity, adjacent panels distinct). If a simple graph admits a "nondegenerate" such realization at all, it admits one at that rank.

**Why it is not Katoh–Tanigawa plus an afterthought.** An edge now forces each end's point into the other end's panel. So one cannot realize a spanning subgraph and add edges: no rank-18 realization of a 4-cycle extends to K4.

**Reduction.** Induct over all multigraphs.
- A loop costs nothing.
- Two bodies are done by hand.
- Across a cut of at most one edge, realize the sides, move one side by a projective map so the two cross-incidences hold, and use rank ≥ r₁ + r₂ + 5.
- For parallel edges, contract the pair, then give both ends the same point and panel and two distinct hinges, which forces equal screws.
- What remains is a simple two-edge-connected graph, realized whole.

**Lifted pictures.** Put the bodies at general points of the plane and lift by heights so that each closed neighbourhood is coplanar. The planes are the panels, and the lines through lifted points are the hinges.
- Admissible heights form a linear space L(q), of dimension 3 + def₂(G) at a general picture. The lower bound is a partition count. The upper bound comes from Katoh–Tanigawa in the plane, read as a framework of lines.
- At height zero the motions are L(q) plus three in-plane dimensions, so the flat picture is short by def₂ − def₃. General heights must recover that.
- Since rank is semicontinuous and heights can be continued polynomially in the picture, one good lifted picture at a picture of minimal dim L suffices.

**Induction on the number of bodies.**
- Bridges and cut vertices glue the sides; heights extend affinely across.
- Cycles and chains with at least five interior bodies are placed on an explicit hexagon whose six lines span all screws.
- If def₂ = def₃, the flat picture works.
- A planar-rigid or "additive" rigid set W is shrunk to a point along a curve. In the limit the outside rows become a lifted picture of G/W, while a magnified frame keeps G[W]. The inequality def₂(G[W]) + def₂(G/W) ≤ def₂(G) is exactly what stops the solution space jumping at t = 0, so a good limit solution continues to t ≠ 0.
- Shorter chains gain the one missing dimension by reinserting a suppressed body on a line through a neighbour's point (k = 3, 4), or by moving the chain inside π_a and π_b (k = 2). For k = 1 the picture point is chosen together with the heights.
- A sparsity count shows that if nothing else applies, an additive set exists.

**Claim (c).** General lifted pictures can be degenerate: K_{2,3} needs three collinear points. So nondegenerate realizations are parametrized polynomially (points as meets of three planes, panels of low-degree bodies as joins of three points), and one inducts again.
- The steps are: disjoint union, cut edge (each side keeps the edge, then is re-glued by a projective map), pendant vertex, lifted picture when there is no planar-rigid set (then all panels are distinct), pendant triangle, and a degree-two body placed on the line π_a ∩ π_b.
- A polynomial E on the smaller realization guarantees that the bodies can be put back.

**Dimension d.**
- Lifted points become panel normals, since polarity no longer preserves hinges. There are d−2 heights, each in the same L(q), and D = C(d+1,2) replaces 6.
- The reduction needs dim(Π_u ∩ Π_v) ≥ 2 as an extra condition.
- The chain steps at k = 1, 2 fail, because two 3-spaces need not meet. They are replaced by embedding the d = 3 result when def₃ = def_d, and by an edge count that forces either a longer chain or a contractible set.
- Claim (c) keeps the three-dimensional parametrization and adds "lifts"; the degree-two step needs every lift of a minimal planar-rigid set minus x to be trivial.

## 9. Overall judgment

Yes: the reader described can follow the chapter and comes away knowing why the theorem is true. The examples, the flat rank, the reduction, the cut vertex, the cycle, the long chain and all of §7 are complete and checkable, and I checked them. The contraction sketch is good enough to rebuild.

What stands most in the way:

1. **The chain-of-two sketch**, which as written has a hole or a missing hypothesis.
2. **Bookkeeping in the main line**: cross-references, Lean notes, "in the polar form", and three retellings of the Katoh–Tanigawa case split. This buries the mathematics, worst in §6 and at the head of §2.
3. **The pointer-proof directly after the theorem**, which tells the reader the wrong thing about where the proof is.
4. **Two passages too compressed to read cold**: the choice of W (l.2307–2336), and the three-body step in dimension d (l.3263–3296).

Fix the first, move the second and third out of the main line, and expand the fourth by a paragraph each. The chapter then stands by itself.

The only file in the directory I wrote to was a scratch script and one cropped image, both deleted; the directory holds only `pencil-theorem.tex` and `figures/` again.
