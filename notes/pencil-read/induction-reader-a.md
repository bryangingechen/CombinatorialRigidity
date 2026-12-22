**Verdict.** I read both chapters in full and found nothing false. My complaints are about order, notation, a few steps that rest on lemmas from chapters I do not have, and an overview that no longer matches the two chapters in several places.

`T:` stands for `pencil-theorem.tex`. Project instructions and a git status appeared in my context. I did not use them, and I opened only the five files. My scratch computations are in the `scratch` subfolder of my folder.

## 1. Where I lost the thread

**First chapter**

- **I:66–79, "part (1) of a step".** This is cited as "a picture as in part (1) of a step for …" at I:178, 814, 1031, 1479, 1975 and 2647. It is an unnumbered item in prose, and it silently carries the polynomial r′. I went back to it every time. A named definition would have saved this.
- **I:476–484, "The unknowns z_c at c ∈ W and h_v at v ∈ N[W] are those of the lifting system at q(t) before this homothety".**
  - I could not tell in which direction the homothety is applied.
  - The passage does not say where a body w outside W sits when seen from N[W]. The overview does (T:1849–1866), at (q_r + (q_w − q_r)/t, z_w/t).
  - I had to work out h ↦ h − (1−t)h(q_r) and the resulting equations myself.
- **I:528, "The equations of M(t) at two bodies of W do not depend on t".** This means the equations indexed by a pair (v, w) with both in W. I first read it as a claim about two particular bodies.
- **I:537–539, "and at all bodies v of W with one and the same function".** G/W has only the body r left from W. The sentence compares a function on G/W with conditions indexed by bodies of G, and does not say so.
- **I:1029–1035.** This unnumbered paragraph contains a real lemma: G[V_1] keeps its deficiency rank at general heights of G when k ≥ 2. It is later cited as "the paragraph after" (I:1494) and "the property of general heights that follows from" (I:1980).
- **I:1631–1636, "Putting x_2 back".** The roles of y, y′ and R are fixed in prose before the lemma, then used 420 lines later as "with the space R described before it" (I:2058–2059).
- **I:1693–1699, "follow the form to first order".**
  - I did not see what lem:pencil-d-kernel-curve was for until the end of the proof of lem:pencil-d-stars-four.
  - The missing sentence is the idea itself: the radical of a form that vanishes on ρ + Λ″ contains y_1 and y_3, the first-order variation adds y_4, and then it grows to everything.
  - At d = 3, k = 4 a two-line tetrahedron argument does the job. The text says so only at I:2981–2989.
- **I:2499–2522.** p becomes the picture point of x_1. G′, until now "any smaller graph", becomes G[V_1] (I:2522).

**Second chapter**

- **C:77–84, "satisfy all the conditions in (1) but perhaps the last … The other conditions say that …".** I read this three times to see which conditions are kept while k is maximised.
- **C:297, "A maximal set that is rigid in dimension d satisfies this inequality."** No reason is given. The reason is in lem:deficiency-core-bound-d, which I do not have. The same gap returns at C:327–331, which is the heart of the subsection.
- **C:411–418.** It is not clear here why def_3(G) > 0 matters in dimension d. That appears only at C:895–902.
- **C:545–561.** Three nested notions: a chain "meets the condition of its row", a step "applies", and the hypotheses of the step's theorem. I needed two readings, and the case k = 1, where condition and hypotheses differ, is what makes it hard.

## 2. Terms and symbols used before, or without, a definition I could find

**Words**

- **"additive"** has two meanings.
  - At I:353–355, 604 and 786 it is the inequality alone.
  - At C:274 an "additive set" also includes rigidity, properness and the no-two-neighbours condition.
  - At C:283 "the planar deficiency is additive at W" is the inequality again. At T:1761 "additive" is everything.
- **"smaller than"** (I:56) secretly includes simple, connected and minimum degree two. So "They have fewer bodies than G, and … they are always smaller than G" (I:62–63) reads as a tautology until one goes back.
- **"suppressed"** is used at I:1114 and defined at I:1512.
- **"lifting planes"** appears at I:2099. I found the reference for it only at about I:2205.
- **"the incidence"** (I:2504, title at I:2575) is never defined.
- **"lifts to full rank"** means "has the deficiency rank". For a rigidity theorist "full rank" suggests D(|V| − 1).
- **"general lifted picture"** is defined as a quantifier at I:1938 but had been used more loosely before.

**Letters**

- **G′** is any smaller graph (I:61), G with the ends identified (I:2329), or G[V_1] (I:2522).
- **r** is the contracted body (I:351), a polynomial (r′, r_i, r_1) or the rank n − m (I:1721).
- **p** is a polynomial (I:717), a fixed vector p_0, p_1, p_2 (I:1235), the picture point of x_1 (I:2499), a lifted point p_a or p_b, a vector of K⁴ (I:2723), the number of pieces (C:812) or a path length p_1 ≤ p_2 ≤ p_3 (C:1002).
- **Y** is a polygon, a parameter space (I:1703) or a rigid set (C:305).
- **N** is N[v], a rank (I:808), min(m, D) (I:1409) or a number of rows (I:1704).
- **M** is M(t), M(y) or the map of a linear change (I:1268).
- **y** is a height, a height of G[W], or a placement of a chain.
- **Subscripts.** s_3 is the *planar* count (D = 3), while def_3 and v_3 are in dimension three (d = 3). Then s_6 is D = 6. I had to translate at C:436–440 and C:694.
- **Lifted points** are b_v, n⁰_v, p_a, p_b and y_i. With an end called b one gets "b_b" (I:2784).
- **∨ and ∧** are both used for the same product (I:1548–1552, I:2999). The explanation is in the overview's dictionary (T:4048).

**Labels from chapters I do not have that actually stopped me**

- lem:deficiency-core-bound-d, lem:deficiency-additive-core, lem:deficiency-add-body
- lem:deficiency-merge-rigid, lem:deficiency-two-body-chain, lem:deficiency-one-body-chain
- lem:deficiency-tight-rigid, lem:deficiency-tight-part, lem:deficiency-ear-merge
- lem:deficiency-singleton-bound, lem:deficiency-sparse

The combinatorial content of "Additive sets", and of the search in dimension three, rests on these. I rebuilt them from the overview's sketch (T:2460–2572). One citation surprised me: lem:deficiency-additive-core(1) at I:2359, for "P has the same value after a and b are identified".

## 3. Steps I could not reconstruct

There is no step I finally failed on. These I had to supply myself, and I believe all of them.

- **C:327–331, a maximal rigid set W has s(W) ≤ s(X) for all X ⊇ W.** I used the overview's argument (T:2482–2493, 2558–2568) and checked that it works for general d.
- **C:677–682, "So a and b lie in a rigid set Y ⊆ V_1".**
  - Some partition of V_1 with a and b in one part Z has planar value above s(V_1) − 2, and its value is at most s(V_1) − s(Z). So s(Z) = 1.
  - Here one needs that a and b are *not adjacent*, to exclude Z = {a, b} with one edge. The hypothesis is stated in the case, but the text does not say that this is where it is used.
- **C:684–688, "So s(Y) ≤ 1, and Y is rigid, as G is sparse".**
  - As phrased, this suggests that s ≤ 1 is enough. A single edge has s = 1 and def_3 = 1.
  - One needs at least three bodies, which holds here (|Y| = 4). I assume the cited lemma has that hypothesis.
- **C:622–632, the condition at k = 1 gives the three hypotheses of the step.** I found that s(Z) ≥ 2 for every Z ⊆ V_1 containing a and b, because Z ∪ {x_1} is sparse. For the third hypothesis one adds x_1 to the part of a and b.
- **I:642–652.** The chain of inequalities closes only by comparison with the lower bound just before it. This is fine, but it took me a moment to see that additivity is thereby forced to be an equality.

## 4. Anything false or inconsistent

**False: nothing found.** The computations below are exact, modulo a large prime unless a small field is named. All passed.

- **The seven theta graphs (C:1020–1041).** The values of def_2 are as in the table, and def_3 = def_4 = def_5 = 0. The general lifted rank is the deficiency rank at d = 3 and 4.
- **The case analysis**, on 82 sparse 2-connected graphs with up to 10 bodies (the larger families sampled).
  - In dimension three, either a chain meets its row or an additive set exists.
  - The k = 1 condition always gave the three hypotheses.
  - The chain count held for (D, ℓ) = (6,1), (10,2) and (15,3).
  - The chain-or-additive-set theorem held at d = 4 and 5.
- **The explicit polygons (I:3024–3027)** for n = 3, …, 6, over F_2, F_3, F_5, F_7 and a large prime.
- **Cycles** with m ≤ D + 3 bodies at d = 3 and 4.
- **The placement with two interior bodies** in the hard case (I:2847–2849).
- **The bound dim ρ ≤ dim E when dim E ≤ 2**, on nine small graphs. This is a weak test, as ρ was 0 in almost all the cases that count.

By hand I checked the rank and deficiency counts, the lemmas on ker M(0), the chain bound, polygon insertion, both star lemmas, the glued-ends lemma, the flag and incidence lemmas, the polygon table, the edge counts, and that the case lists are exhaustive.

**Inconsistencies**

1. **T:2495–2572 against C:650–699 (sure).** The overview splits the search for an additive set by def_3(G) = 0 or > 0, with a two-column table. The chapter's proof is uniform and has no split. Only the note at C:700–711 mentions one, as the formalization's. T:3690–3692, "It enters only in the search for an additive set", is likewise not true of the chapter's proof at d = 3.
2. **T:3494–3498 against I:2402–2412 (sure).** The overview says the three-body step "is proved for 4 ≤ d ≤ 6" and that d = 3 has a different argument. The theorem is stated and proved for 3 ≤ d ≤ 6, by one argument.
3. **T:2279–2284 against I:2843–2853 (sure).** The overview moves both x_1 and x_2, "each on a line through the old point". The chapter keeps one body at y and puts the other at p_b + tu or p_a + tu, which is not on a line through y. Both constructions work, but they are different.
4. **T:3988–3989, "Two arguments of this chapter are carried out differently there" (sure).** The chains with two, three and four interior bodies, the additive set and the polygons also differ. The chapter says so itself for three and four (I:2981–3002).
5. **The overview's dictionary, T:4055–4110 (sure for these two chapters).** It gives "a graph satisfying the standing hypotheses" and "the general configuration of G attains", and cites definitions of the first chapter for them. The chapters say "graphs of the induction" and "lifts to full rank". "Pencil hub", "target" and def(G̃) do not occur in them either, and "configuration" survives only in a label.
6. **Letters (sure).** The graph with x_2 suppressed is G′ in the overview (T:2247) and G″ in the chapter, where G′ is G[V_1] at I:2522. "Chain of bridges" has become "path of bridges", and the overview's λ and m pieces are ℓ and p pieces.
7. **"by at least two" (T:2239–2240) against "by two" (I:2526).** Both are true. It is exactly two.
8. **C:16–18 and C:34–36.** Both lists of the first cases omit the case of equal deficiencies, which is treated in that subsection (C:138) and has its own row in the table.
9. **I:2715–2717.** lem:pencil-join-flat is announced as what "remains" for the count with one and two interior bodies. It is used only for the polygons (I:3030).
10. **Unused conclusions (fairly sure).** lem:pencil-d-maximal-rigid-core(1) is used only in a note (C:705). The conclusion "y_1 and y_3 are linearly independent" in the two star lemmas (I:1762, 2118) is not used by the theorems.
11. **C:775–777 and T:3437–3441 (sure).** The reason given for not having the one- and two-body steps in higher dimensions starts "from d = 5 on". At d = 4 two three-dimensional subspaces of K⁵ always meet, so d = 4 is left unexplained.

## 5. What I would ask the authors

- **Do cases (1) and (3) of the additive-set theorem (C:676–698) occur?** The examples show only case (2). I found that they do:
  - *Case (1).* A 4-cycle with a chain of two interior bodies between each pair of opposite bodies: 8 bodies, 10 edges, def_2 = 1, def_3 = 0, general lifted rank 42.
  - *Case (3).* Three copies of K_4 minus an edge, joined in a ring by single edges at their degree-two vertices, with every edge then subdivided once: 30 bodies, 36 edges, def_3 = 0, general lifted rank 174.
  - No chain meets its row in either graph. The first is worth a place in the text.
- What goes wrong with one or two interior bodies at d = 4?
- The proof at I:642–652 forces equality in the additivity condition. Why not say that it is always an equality, or that only "≤" needs checking?
- For three interior bodies and d ≥ 7 (I:2465–2469), is there a candidate counterexample to putting x_2 back, or is it simply open?
- Are the planar condition at k = 2 and the deficiency condition at k = 1 necessary for those steps, or do they come from the method?
- Is the first-order lemma needed at all at d = 3? If not, why not give the simple argument first?
- Does the contraction step need G two-edge-connected, or only that r has degree at least two in G/W?

## 6. My summary

*Written from my own notes of the read, and then checked against the statements.*

**The theorem.** Let K be infinite and d ≥ 2, and let G be a simple connected graph in which every body has degree at least two. Take a general picture q of G in the plane. A height z is a lifting of q if at every body v the lifted points of v and its neighbours lie on one plane. These heights form a space L(q), of dimension 3 + def_2(G) at a general picture. Choose d − 2 general heights in L(q). Each body then has a point in K^{d+1}, used as the normal of its panel. The theorem says that the resulting panel-hinge framework has the largest rank the graph allows, D(|V| − 1) − def_d(G), with D = d(d+1)/2. For d = 2 there are no heights, and this is the known statement in the plane.

**The induction.** It is on the number of bodies, with d fixed. Every step has the same form. Certain graphs with fewer bodies have the deficiency rank at general lifted pictures. One then finds a single regular picture of G, with heights in L(q), at which G has its deficiency rank. One is enough: L(q) has constant dimension near a regular picture, so its elements extend polynomially, and the rank can only go up at general points.

**The steps**

- *Equal deficiencies.* If def_2(G) = def_d(G), all heights zero already work. No smaller graph is used.
- *A cut vertex, or a path of bridges.* G has two sides. Heights on them fit together after an affine function is added on one side, and ranks and deficiencies add. The path is taken whole, because otherwise a side would have a body of degree one.
- *A contraction.*
  - *What it takes:* a set W that is rigid in dimension d, such that no outside body has two neighbours in W, and def_2(G[W]) + def_2(G/W) ≤ def_2(G). It uses G[W] and G/W. If W is already rigid in the plane, G/W is enough.
  - *How it works:* W is shrunk to one body r along a curve q(t). In rescaled unknowns the lifting conditions form a linear system M(t) that still makes sense at t = 0. Additivity says that its kernel does not jump at 0, and that every lifting of G[W] occurs there. So a solution at t = 0 that is good for G[W] and for G/W extends to t ≠ 0, and the rank of G is at least the sum.
- *A cycle.* The bodies are put on a closed polygon with at most D vertices whose joins are independent.
- *A chain.*
  - *The bound to prove.* The chain has k interior bodies, and G[V_1] is the rest of G. Let ρ be the space of relative screws of the two ends in G[V_1], and Λ the span of the k + 1 joins along the chain. The step amounts to a lower bound for dim(ρ + Λ), k + 1 + def_d(G[V_1]) − def_d(G), when that is at most D.
  - *k ≥ D − 1.* The joins alone can span everything, and only G[V_1] is used.
  - *4 ≤ k ≤ D − 2.* One also uses G″, in which x_2 is suppressed. It gives the bound up to one dimension. That dimension is gained by putting x_2 on a line through the point of x_1 or x_3. This fails only if ρ + Λ″ contains all lines through both points. At a general placement it is then everything, because a form that vanishes on it would, to first order, have a radical that keeps growing.
  - *k = 3, for 3 ≤ d ≤ 6.* The points of x_1 and x_3 are confined to the planes Π_a and Π_b of the ends. If d + dim(Π_a ∩ Π_b) ≤ 6 the same argument works. Otherwise the lifting planes of the two ends differ in at most two parameters. This forces dim ρ ≤ 2, and ρ + Λ″ is too small to contain all lines through both points.
  - *k = 2, only at d = 3.* The ends must not be adjacent, and an edge ab must lower the planar deficiency of G[V_1] by two. Then p_a is off Π_b and p_b is off Π_a, and the planes meet in a line through the point y of x_1 in G″. The point y, a direction u of that line, p_a and p_b form a tetrahedron. If ρ + Λ″ is not everything, it misses one of the six edge lines, and x_1 and x_2 are placed accordingly.
  - *k = 1, only at d = 3.* One assumes in addition def_3(G[V_1]) ≤ def_3(G). The point of x_1 must lie on both planes, so its picture point and the height are chosen together. Two independent joins then suffice.

**Why some step always applies.** First remove graphs with bridges or cut vertices, cycles, graphs with equal deficiencies, and graphs with a planar-rigid set. What is left is sparse, 2(edges) < 3(bodies − 1) on every set of at least two bodies. It has at least four bodies of degree two, and each lies on a chain whose ends have degree at least three.

*Dimension three.* A chain with k ≥ 3 always gives a step. So suppose that all chains have one or two interior bodies, and that none meets its condition. Then there is a rigid set that misses some body x of degree two, in one of three ways:

1. A chain with two interior bodies and non-adjacent ends fails its condition, so its ends lie in a rigid set.
2. Such a chain has adjacent ends, and it forms a rigid 4-cycle.
3. All chains have one interior body, and an edge count leaves too many edges after x is removed.

A maximal rigid set that avoids x contains at most one neighbour of x, because otherwise x would be a chain with k = 1 that meets its condition. It is additive, and we contract it.

*Dimension d ≥ 4.* The steps with one and two interior bodies are not available. The theorem in dimension three is used instead: if def_3(G) = def_d(G), a good lifted picture for d = 3 is good for d. If the two differ, let ℓ = 2 at d = 4 and ℓ = 3 for d ≥ 5. Either some chain has more than ℓ interior bodies, and there is a step for it. Or all chains are short, and counting edges along them gives a set that is additive in dimension d. When every chain has one interior body, this last part uses def_3(G) > 0, which holds because def_3(G) ≠ def_d(G).

So the case k = 3 is needed only at d = 3 and 4. The step with three interior bodies is proved up to d = 6, more than the theorem needs.

## 7. Structure

- **The division between the chapters is right for me:** steps first, then the proof that one always applies.
- **Order within the first chapter (opinion).** The contraction (I:348–950) is 600 lines long and sits between the cut vertex and the chains. The cut vertex and the chains share one idea, that restriction of heights is onto. The contraction shares little with either, and it is the step used last. I would have liked it after the chains.
- **The best part** is the opening of the chains, with the chain bound. I always knew what was left to prove.
- **Told twice**
  - The set-ups of the proofs of the two star lemmas (I:1767–1790, I:2123–2146) are nearly the same.
  - So are the closing paragraphs "The lifted picture of G" (I:2018–2039, I:2928–2951).
  - The first five cases are told at C:31–162, C:729–742, C:935–956 and again in the overview.
  - The remark that the neighbours of x_2 are not adjacent comes three times (C:255–258, 616–618, 966–969).
  - thm:pencil-step-induction (C:572) says little beyond the table it refers to.
- **Too short.** The reason why a maximal rigid set is additive (C:297, C:327–331). One paragraph like T:2482–2493 would do.
- **Too long for this reader.** The notes that give the formalization's alternative count or proof (I:1281–1291, I:1585–1608, C:838–854).
- **True and clear, but badly placed**
  - lem:pencil-join-flat (I:2719) belongs with the polygons.
  - lem:pencil-d-core-positive-deficiency (C:415) is used in the text's proofs only for d ≥ 4.
  - The simple arguments at d = 3 for k = 4 and k = 3 (I:2981–3002) come after the hard general ones. I needed them before.
- **A subsection whose purpose I could not state after its first paragraph:** "Dimension three" (I:2954). It opens as a comparison with the overview and ends with a lemma on explicit polygons that no proof in the chapter needs. For all the others I could.

## 8. Where a figure would have helped

The four that matter most:

1. **Two interior bodies (I:2826–2867).** The planes Π_a and Π_b meeting in a line, y and the direction u on it, p_a and p_b off it, the tetrahedron, and the new positions of x_1 and x_2 in each case. I drew this, and could not follow the case list without it.
2. **One interior body (I:2491–2511).** The picture plane with q_a, q_b and the line h_a = h_b, the picture point of x_1 on that line, and how the line moves when the height changes. This is the reason for choosing point and height together.
3. **Putting x_2 back (I:1631–1636 and after).** y_1 and y_3 with all lines through each, the join y_1 ∨ y_3 of G″, and x moving on a line through y_1. It would also show what the bad case is.
4. **The three cases of the additive-set theorem (C:676–698), as graphs.** The 4-cycle with two crossing chains for case (1), a 4-cycle on a chain with adjacent ends for case (2), and the ring of 30 bodies for case (3), each with the rigid set shaded and x marked.

I also wished for these, less strongly:

- Inserting a vertex into a closed polygon, and a long chain laid on the polygon (I:1141–1151, 1465–1474).
- A graph cut into its pieces (C:796–819).
- The ends a and b glued together, with the part that contains them (I:2327–2379).
- The magnified view from W that gives M(t) (I:476–484).

The chapters refer to only two of the overview's figures (I:223, I:378). A reference to fig:pencil-chain-suppression near I:1516 would have helped me and costs nothing.