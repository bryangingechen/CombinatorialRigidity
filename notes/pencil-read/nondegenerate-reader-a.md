# Cold read of the chapter "Nondegenerate realizations at the deficiency rank"

Read in full, in order, after sections 1 to 4, "Nondegenerate realizations" and "Every dimension" of the overview. `N:` is the chapter, `T:` the overview.

**Overall.** I could rebuild every proof. I found no error in the main theorem. I found one group of false remarks about d = 3 (4.1), one overstated sentence (4.2), and some smaller points. My main trouble as a reader was the change of role from point to normal vector, the name "nondegenerate lifts of full rank", and the hypotheses of the transfer lemma.

**What I computed** (exact arithmetic modulo a large prime, random parameters):

- All 253 simple two-edge-connected graphs on 4 to 9 bodies that satisfy the two necessary conditions. Each has a nondegenerate realization. For every planar-rigid set W_0 with the fewest bodies and every x of degree two in it, the pendant-triangle case or (i)–(iii) of N:1037 holds, and in the second case all lifts on X are trivial, as N:1292 says.
- For the 78 of them with at most 8 bodies: (iv) of N:1037 at d = 3, 4, and random lifts reach t_d(G) at d = 3, 4 (also at d = 5 up to 7 bodies).
- The inequality def_2(G') ≤ def_2(G) − 1 of N:877, for all pairs u, w in graphs of minimum degree two on at most 6 bodies that satisfy the necessary conditions and have no planar-rigid set.

No failures.

## 1. Where I lost the thread

1. **N:264–314, points become normal vectors.** The text says "We add coordinates to the points", and then N:304 takes the rank of "the panel-hinge framework C on G with normals b". So p_v is now a normal vector. In the running text the only hint is a subordinate clause at N:312, "which is the polar of the panel-hinge framework with normals p". The clear statement is in a formalization note (N:69–79), which a mathematician skips. I had to go back to T:3131–3143 and to the lemma "Nondegeneracy in dimension three" in `pencil-realizations.tex`. Missing: one sentence before the definition at N:291 saying that from here the points of dimension three are read as normals, why, and that the rank does not change.

2. **N:323, "nondegenerate in dimension d", read at d = 3.** There (b, Π) is the same pair (p, π), but p is now a family of normals. So "(p, π) is nondegenerate" and "(p, π) is nondegenerate in dimension three" are about two polar realizations written with the same letters. The chapter never says that "nondegenerate realization" without a dimension always means the version by points at d = 3.

3. **N:331, "we have p_w ∈ π_v (Lemma, at d = 3)".** This is just the displayed incidence N:55, which the definition of a lift already assumes. The citation is to the dimension-d lemma about normals, so I stopped to look for something more.

4. **N:392–405 with N:957–966.** "If G lifts to full rank in dimension d, then G has nondegenerate lifts of full rank in dimension d." I had to reread this. The first phrase is about lifted pictures, the second about lifts of a realization. In the second, "nondegenerate" belongs to the realization and not to the lifts, and "full rank" is the deficiency rank.

5. **N:396, "homogeneous in each p_v".** No reason is given. N:407 explains only why Q is in the points and not in μ. The reason, that Q ≠ 0 must survive rescaling so that it is an open condition of the kind in N:201, appears only by use at N:565.

6. **N:539–545, hypothesis (a) of the transfer lemma.** The clause "and π_v = π'_v at every body v of degree at least two in H" looks arbitrary. It makes sense only after N:562 ("in no condition of nondegeneracy for H") and after the two places where a panel is changed (N:710, N:779). One sentence before the lemma would do.

7. **N:580, "At d = 3 there are no lifts, condition (b) holds trivially".** I stopped here, because (b) does not mention d. See 4.1.

8. **N:657–700, the cut edge.** I had to list what goes where: v ends with the panel τ and not its panel in G_1, u keeps π_u, g takes τ' to π_u and π'_v to τ. It is correct, but four planes and two lines are introduced in ten lines.

9. **N:1257–1281, choosing the n_y.** One y can lie in O_v for two bodies v. The next paragraph says "We choose the n_y with y ∈ O_v one after the other", as if the choice were made anew at each v. The sentence "it is enough to satisfy it at one v at a time" does cover this, but I needed a second reading to see that the choices at different v need not agree.

## 2. Terms and symbols without a definition I could find

- **"planar-rigid"**: used in the introduction (N:28, N:29), defined only at N:844. I knew it from the overview.
- **"planar value"** (N:879, N:889, N:1107): defined only in the overview (T:425–428).
- **"planar singleton value" s** (N:886, N:1063): refers to a section I do not have. The value for a set Y, 3(|Y| − 1) − 2e(Y), is never written in the chapter. `pencil-cases.tex` defines s, but not under this name. The proof at N:1061 is a computation with s throughout, so the formula should be there.
- **The lemma cited at N:720, N:978, N:1267, N:1420, N:1443** (finitely many open conditions that can each be met on a linear space can be met together): used five times, never put into words. I inferred it from T:3357–3359.
- **"regular"** (N:968): the definition is cited only at N:1025.
- **"chain of G on V(G) ∖ {x}"** (N:1125): refers to a definition I do not have.
- **"hinge-coplanar realization"** (N:1562): not explained here.
- **"pendant triangle"** (N:1034): in this chapter only a lemma title.
- **Overloaded letters.**
  - Y is a set of bodies (N:844, N:1075, N:1109) and then a graph (N:1204, N:1305).
  - In (B) at N:1075, y is a body that is *not* in Y.
  - N is a span at N:668, beside N[v] and N_{≥3}[v].
  - P is a partition and a two-dimensional space (N:666).
  - t is a number of edges, a point of Γ_X, and t_d is the deficiency rank.
  - (i)–(iii) are both the conditions of nondegeneracy and the properties of W_0. The proof at N:1100–1117 uses the second meaning and the next lemma (N:1161–1163) the first.
- **"map"**: "the map of every lift … is the restriction of the map of a lift" (N:547) is hard to parse. The overview says that these maps are heights over the points p (T:3551). That word would help.

## 3. Steps I could not reconstruct

None remained open. These cost work or rest on something I could not see:

- **N:1119–1121**, "As s(X) = 1 and s(Y) ≥ 1 for every Y ⊆ X with |Y| ≥ 2, we have def_3(G[X]) = 0". As written this is false for a single edge, where s = 1 and def_3 = 1. It is true here because G[X] has minimum degree two, so |X| ≥ 3, and then I could prove it by a count. The cited lemma presumably has that hypothesis. The sentence should mention it.
- **N:628**, "The ranks add", for two sides with *no* common body, cites the lemma that the overview states for a common body (T:472–484). The claim is obvious; I am unsure that the citation fits.
- **N:621**, a citation for the fact that the constant motions form a space of dimension D. The fact is trivial, and the citation made me look for more.
- **N:898–900**, fixing q_x to pass from a general picture of G' to one of G. Correct, after a moment.
- I believe the rank and deficiency lemmas whose statements I lacked. They match the overview's versions wherever I could compare.

## 4. Anything false or inconsistent

1. **The hypotheses on lifts are not empty at d = 3 (certain).** N:580 says "At d = 3 there are no lifts, condition (b) holds trivially". N:1579–1582 says "The hypotheses on lifts are then empty: (b) in [the transfer lemma], and the condition φ_a(p_x) = φ_b(p_x)". But the space L(p, π) of N:272 does not depend on d. What is empty at d = 3 is the *family* of d − 3 lifts. Both hypotheses are stated for every lift, and they can fail.
   - Counterexample: the overview's theta graph, paths a1b, a2b, a34b, with x = 1. Then H is a 5-cycle and def_3(H) = def_3(G) = 0. At a general nondegenerate realization the lifts of H have dimension 5 and those of G dimension 4 (computed), so some lift of H has φ_a(p_x) ≠ φ_b(p_x).
   - So the transfer lemma and the lemma at N:1143, as stated, have a hypothesis at d = 3 that is not needed and not automatic. The claim at N:1582 that the proof at d = 3 does not need the lemmas at N:1232 and N:1292 is true only if the hypotheses are required for d ≥ 4 only. The theorem is not affected, as N:1292 holds in every dimension. N:1140 ("no lift is taken, and the condition is not needed") is the correct wording.

2. **"and lifted pictures do not help" (N:1031–1032) is too strong (certain).** Take two triangles with one common body c. All of G is planar-rigid, but its flat picture over a general picture is nondegenerate (only c has degree at least three) and has rank 24, the deficiency rank. The correct statement, that condition (ii) fails when two bodies of W of degree at least three lie in one closed neighbourhood, is at N:1633 and T:3008.

3. **Realizations chapter against this one (fairly sure).** `pencil-realizations.tex`, line 505, after the definition in dimension d: "The induction for claim (c) chooses the normals and the flats at a general point of a space of parameters". This chapter does that only in dimension three, and T:3541 says that the proof does not parametrize the realizations in dimension d.

4. **The introduction, N:23–24 (minor):** "shows that one choice of lifts at the deficiency rank is enough". The lemma needs it at a realization whose space of lifts is smallest. T:3574 says this correctly.

5. **"a body c of degree at least four" in the pendant triangle lemma (N:804).** I find no use of it. Degree at least three seems enough for the proof. Not an error.

6. **A redundant hypothesis.** The lemma at N:957 assumes "If G lifts to full rank in dimension d", but N:840 has just said that every such G does. I looked for a graph where it fails.

I checked, and found right: the parametrization and its three parts; the choice of basis vectors at N:246–259; the dimension counts at N:425 and N:1316–1322; the arithmetic at N:727–738, N:793–796, N:832 and N:1193; (A), (B) and (i)–(iv) of N:1037; property (∗) at N:1433 for two and for three subspaces; the nine-body example (planar value 0, nondegenerate, rank 48 at d = 3).

**The list of cases (N:1480–1525) is exhaustive.** Disconnected graphs, graphs with a cut edge (both sides at least two bodies, or a body of degree one), and two-edge-connected graphs on three bodies are all covered. On four or more bodies the split is by planar-rigid sets, and the graph lemma covers the second half. Every smaller graph is nonempty, smaller, and has a nondegenerate realization.

## 5. What I would ask the authors

1. Can you show one graph where a lift of G − x does not extend? The theta graph of the overview does it. It would explain why x is taken in a planar-rigid set, which is the main new idea from d = 4 on.
2. Can you work K_{2,3} at d = 4? H is a 4-cycle, all its lifts are trivial, and the rank is 40. The chapter has no example with an actual lift.
3. Why does c need degree at least four?
4. What is the last lemma (N:1679) for? Nothing uses it. I expected it in the cut edge step, where g moves one side, but the transfer lemma avoids it there.
5. Is the first subsection needed by someone who has read the overview's version in full?
6. Do the two necessary conditions suffice for two-edge-connected graphs? They did for all those on 4 to 9 bodies.

## 6. My summary

*Written before checking back.*

**Theorem.** Let K be infinite, d ≥ 3, G simple. If G has a pencil realization that is nondegenerate in dimension d, it has one of rank D(|V| − 1) − def_d(G).

**Reduction to dimension three.** A general linear map K^{d+1} → K^4 takes a realization that is nondegenerate in dimension d to one in dimension three, and zero lifts go back. So the hypothesis does not depend on d. In dimension three the nondegenerate realizations have a polynomial parametrization: choose the panels of the bodies of degree at least three; each point is the meet of three planes; each remaining panel is the plane through three points. So "general nondegenerate realization" makes sense, and finitely many open conditions that can each be met can be met together.

**What a lift is for.** The parametrization is not available in dimension d. Instead one keeps (p, π) in K^4 and adds d − 3 coordinates. A lift is a function ζ on the bodies that agrees on each closed neighbourhood with a linear form on the panel. So the neighbourhood still spans three dimensions, and the result, read with points as normals, is a nondegenerate realization in dimension d. The space of lifts is the kernel of a matrix that is polynomial in the points. If one realization with a smallest space of lifts has a family at the deficiency rank, a general one does.

**The induction** is on the number of bodies, for fixed d. The statement is that a general nondegenerate realization in dimension three has d − 3 lifts that reach the rank. A step takes a smaller H. It needs (a) that a general realization of H extends to G, and (b) that lifts of H extend to G. Then H has its rank inside a general realization of G, and one counts the rest.

- Few bodies, triangle: every family of lifts works. Disconnected: ranks and deficiencies add.
- Cut edge: both sides get the whole edge and are glued by a linear map. The rank is at least the sum minus D − 1.
- Body of degree one: rank + (D − 1). Pendant triangle: rank + 2D. Lifts extend by the form of the neighbour.
- No planar-rigid set: the general lifted picture has the rank by the earlier induction. Joining a new body to u and w lowers def_2, so u and w have different panels for some height, and the lifted picture of the first height is nondegenerate. The other d − 3 heights are lifts.
- Body x of degree two with neighbours a, b of degree at least three: p_x goes on the line π_a ∩ π_b, off the line p_a p_b. The rank rises by at least D. A lift of H extends only if φ_a and φ_b agree at p_x.

**Why some case applies.** Otherwise G is two-edge-connected with a planar-rigid set. Take a smallest one, W_0. By counting, and since a closed neighbourhood has at most three bodies of degree at least three and no triangle has two, W_0 contains a body of degree two. It is in a pendant triangle, or it is an x as above whose removal does not raise the deficiency.

**Why the lifts agree at p_x.** The rest X of W_0 has planar deficiency one, so over a general picture its lifts have dimension 4, as many as the trivial ones. A body outside W_0 has at most two neighbours in X, so general points on X extend to G. So all lifts on X are trivial there, and φ_a and φ_b come from one form on K^4.

**Dimension three.** No lifts are chosen, so (b) and the triviality on X are not needed.

*Checked back: I found nothing to correct. The summary leaves out that the polynomial Q of N:392 must be homogeneous in each point.*

## 7. Structure

**Order.** Right for me: parametrization, lifts, steps, theorem. Two changes would help:

- The equivalence of nondegeneracy in dimension d and in dimension three (N:1382) comes at the end. The introduction moves from a hypothesis in dimension d (N:6) to realizations in dimension three (N:16) without saying that the graphs are the same. One sentence there would be enough.
- The subsection "A body of degree two in a planar-rigid set" is three things: a graph lemma, the step, and the triviality of lifts. Its first paragraph (N:1031–1035) announces only the first, so I could not have said from it what more than half of the subsection is for. The good paragraph at N:1134–1141 is what I wanted at the start. All other subsections have a clear purpose from the first paragraph.

**Told twice.**

- The parametrization (N:81–176, T:2709–2752), general realizations (N:178–208, T:2754–2777), the cut edge (N:657–700, T:2893–2920), when a lifted picture is nondegenerate (N:932–955, T:2974–2994) and the graph lemma (N:1061–1098, T:3029–3057) are in the overview at nearly the same length. The chapter does not tell its reader which parts are new. New for me were the lifts, the transfer lemma, the two lemmas on X, the step without a planar-rigid set as far as lifts go, and N:1382. A sentence in the introduction naming these would let a reader of the overview go fast through the rest.
- The remark on d = 3 comes four times (N:311, N:580, N:1140, N:1575).

**Too short.** The transfer lemma, the centre of the method, has no motivation for its clauses. The definition at N:392 needs a sentence on its name and on homogeneity. **Too long.** Nothing seriously. The last lemma (N:1679) could go. The remark on Whiteley's scenes is well placed, as optional.

**Badly placed, though true and clear.** The formalization note at N:69 holds mathematics that the reader needs.

## 8. Where a figure would have helped

These are the places where I had to build a picture in my head to follow the text. The first four matter most, in this order.

1. **The sets around W_0** (N:1042–1059, N:1223–1290). W_0 as a region with x at its edge, joined to a and b; X the rest; a body y outside joined to v and w in X; T_v and O_v marked at v. I needed this picture through two whole proofs.
2. **The cut edge** (N:657–700). Left, the line p'_u p'_v with the planes τ' and π'_v through it. Right, the line p_u p_v with π_u and τ. An arrow g, with τ' ↦ π_u and π'_v ↦ τ. The overview's reduction figure shows a cut edge only as a graph.
3. **What it means for a lift to extend to x** (N:1134–1141). The panels π_a and π_b meeting in the line ℓ, the point p_x on ℓ, and the forms φ_a and φ_b as heights over the two panels: once with different values over p_x, once as restrictions of one form. The overview's K_{2,3} figure has the planes and ℓ, but not the values.
4. **Three subspaces of B, at d = 4** (N:1425–1457). In projective terms, three lines L_1, L_2, L_3 in 3-space, not in one plane, with a general point μ_i on each. (∗) then says that each line and the points on the other two span the space. I understood (∗) only in this form.

Also useful, less important:

5. The nine-body example (N:1636–1648): the graph, and three planes with two points on each of their three lines of intersection.
6. The coordinate tetrahedron for N:246–259, with the panels of v, u, w as faces and their points as vertices.
7. A small tower for N:985–1001: picture, first height, realization in K^4, the other heights as lifts, K^{d+1}.
