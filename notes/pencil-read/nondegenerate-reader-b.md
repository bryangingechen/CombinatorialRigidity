# Second read of `pencil-nondegenerate.tex` against the six rounds

Places are `N:line` for the chapter and `T:line` for the overview `pencil-theorem.tex`. "On the line" is plainly against a round or rule; "near" is in its neighbourhood.

## 0. Verdict in brief

**The mathematics holds up.** I followed every proof by hand and found no false lemma. The false sentences are in the connecting prose, and most concern what happens at d = 3.

- **Taken in:** Round 3 in its literal form ("mutually incident" is used correctly, and no cross-incidences). Round 6 in its commonest form ("asks" does not occur). Most of Round 2: the opening gives the order of the subsections, and most lemmas have a lead-in.
- **Not taken in:** Round 1. The induction appears only at N:1474, in words, with a base case in the fifth row of the table. Round 4: none of the three formalization notes gives a reason. Round 5: one lemma and several hypotheses are used by nothing.
- **Partly taken in:** Round 6, where 11 places remain, four of them "the form serves at u".
- **The most serious single point:** the chapter says that at d = 3 the hypotheses on lifts "hold trivially" or are "empty". As the two lemmas are stated, that is false (section 2, item 1).
- **The most serious omission:** nondegeneracy conditions (i) to (iii) are cited by number throughout and never stated in the chapter.

## 1. Round by round

### Round 1: base cases first, sizes in symbols

On the line (3):
- N:1480-1511, the table of the induction. The row "two-edge-connected, no planar-rigid set" has "none" under "Smaller graphs". So it is a base case, and it stands fifth, after three steps. The exemplar's table has its base cases first.
- N:1475 "We argue by strong induction on the number of bodies." There is no |V(G)|, and nothing says that the smaller graphs are smaller. At a cut edge this needs an argument: G[V_1 ∪ {v}] has |V_1| + 1 < |V(G)| bodies only because |V_2| ≥ 2. The table has that condition (N:1493) without saying what it is for. The overview does say it (T:2880).
- N:24-29 "The next three have the steps of the induction." At most two bodies, the triangle, and the graphs with no planar-rigid set are base cases, but all are called steps. The reader is not told which cases use a smaller graph.

Near (2):
- N:516-520. The subsection "From smaller graphs to G" opens with the graphs that have no smaller graph.
- N:588-601. One lemma joins a base case (part 1) and a step (part 2).

### Round 2: where a section is going, where a thing is used

On the line (3):
- N:45-50. The first subsection has no opening paragraph. It starts "A nondegenerate realization is determined by its points and its panels", and says neither what it is for nor which later statement uses it.
- N:752-761 and N:1158-1160. The realization (p^0, π^0) and the polynomial E_Z are defined in running text in one subsection. Three proofs use them, one in a later subsection, which recalls them only by "be as in" a whole subsection.
- N:1676-1699, "The lifts of a transformed realization". It closes the chapter after the remarks. The opener of its subsection (N:1570-1573) does not mention it, and no use is named. There is none (Round 5).

Near (4):
- N:265-270, the opener of "Lifts". It motivates the definition but does not name the two results that the subsection is for.
- N:1031-1035, the opener of "A body of degree two in a planar-rigid set". It announces the search for the body x. It does not announce the condition on lifts, which takes the second half of the subsection.
- N:1377-1380, the opener of "The theorem in every dimension". It introduces the first lemma only, not the induction.
- N:217, the lemma on nondegenerate realizations of a subgraph. It stands two subsections ahead of its only use (N:753). Its lead-in names "the steps of the induction", not the use.

Behind these: the reader first learns why these cases are all the cases at N:1513, after all the lemmas. The exemplar states the induction first.

### Round 3: obscure terms and missing words

On the line (5):
- N:52 onwards. "by condition (i)", "By condition (ii)" (N:82), "By condition (iii)" (N:84), and so on to the last subsection. The chapter never says what the three conditions are. N:48 only cites the definition in another chapter. This is the omission a reader will feel most.
- N:818 and N:1174 "condition (iii) is empty"; N:1580 "The hypotheses on lifts are then empty". A condition is not empty. The overview writes "vacuous" (T:3117).
- N:702 "The hypotheses of the transfer." Nothing in the text is called a transfer. The word is only in a label.

Near (7):
- N:392-395 "has nondegenerate lifts of full rank". The realization is nondegenerate, not the lifts, and the rank is of a family of lifts.
- Sentences too short to parse at first reading: N:344 "So it has its rank."; N:951 "So their lifted points are, which is (iii)."; N:1104 "the other bodies of X have theirs by (A)"; N:1115 "if it has another one"; N:1409 "the vectors p_w are linearly independent as they are"; N:1420 "this is clear, and so it is for (2)".

"The form ψ_u serves at u" belongs here too. I count it under Round 6.

### Round 4: a formalization note is prose, with its reason

On the line (3, all the notes of the chapter):
- N:69-79. It says that most of the chapter is formalized for the polars, and which two lemmas are not. It does not say why.
- N:506-511. It says that one dimension is used in place of another that differs by |V(G)|. No reason is given. Deleting it would lose little.
- N:1366-1372. It starts with the formalization, not with what the proof does. "its general statement includes it" is not understandable, as the reader has seen no general statement. Its content is that the text's argument is simpler than the formal one ("The proof above does not need it"). By "The simpler argument wins" that is a finding to schedule, not a note.

### Round 5: statements nobody uses, hypotheses to clean up

On the line (4):
- N:1679-1699. The lemma on transformed realizations is cited nowhere, in this chapter or in the five others I have.
- N:963 "If G lifts to full rank in dimension d". The other hypotheses of the lemma already imply it, by the theorem that N:841 cites ("Every simple connected graph of minimum degree at least two lifts to full rank", K infinite). The one application (N:1519-1521) supplies it from that theorem.
- N:1590 "bodies of degree at least three ... that have three common neighbours". Three common neighbours give degree at least three.
- N:1235 "have the properties (i) to (iv)". The proof uses (i) and (iii). I found no use of (ii) or (iv).

Near (4):
- N:804 "a body c of degree at least four". The proof uses degree at least three only (condition (iii) does not apply at c).
- N:544 "at every body v of degree at least two in H". The panel of a body of degree two is in no condition for H either, so "at least three" would do, and the lemma would be stronger.
- N:1392-1394 "It is the embedding of (p, π) in dimension d". The proof does not use it (also section 2, item 7).
- N:552-556, the polynomial R "in the values of d - 3 maps". This says that a property holds at a general family of lifts, a notion the lifting chapter already has for heights.

### Round 6: objects do not act

On the line (11):
- N:407 "a step of the induction reads the polynomial of a smaller graph"
- N:517 "A step takes a smaller graph H ..., and finds a nondegenerate realization"
- N:715 "The forms of the bodies of V_1 still serve."
- N:788 "The form ψ_u serves at u and at v"
- N:822 "The form ψ_c serves at c, x_1 and x_2"
- N:873 "the closed neighbourhoods of u and of w in G', which gain x"
- N:1032 "lifted pictures do not help"
- N:1180 "an extension of φ_y to K^4 serves"
- N:1369 "The proof above does not need it"
- N:1476 "the smaller graphs that the lemma needs"
- N:1583 "the proof at d = 3 does not need ..., and uses of ... only"

Near (9): N:135 "The parametrization reaches"; N:215 "such a body loses no neighbour"; N:310 "The new coordinates stand before"; N:520 "A count of ranks then gives G its deficiency rank"; N:605 "the polynomial Q = 1 will do"; N:905 "do not fill L_G(q)"; N:1139 "The next lemma assumes"; N:1301 "as [the lemma] assumes"; N:1611 "why lifted pictures fail there".

## 2. False or inconsistent sentences

1. **N:580 "At d = 3 there are no lifts, condition (b) holds trivially"; N:1579-1582 "The hypotheses on lifts are then empty: (b) ..., and the condition φ_a(p_x) = φ_b(p_x)"; N:1582-1584 "So the proof at d = 3 does not need" two lemmas.** False as stated; sure.
   - A lift (N:277) is defined for a realization in K^4, with no d in it. Condition (b) (N:546) and the condition at N:1151-1154 speak of every lift, so they say the same thing at every d. Only the family of d - 3 lifts is empty at d = 3.
   - Counterexample: let G be a 6-cycle with opposite bodies a and b, and a body x joined to both, with H = G - x. At a random nondegenerate realization (exact arithmetic modulo a prime) the lifts of the restriction to H have dimension 6. Those that extend to G have dimension 5. So (b) and the condition at x both fail, while G has its deficiency rank 36.
   - What is true is that the proofs do not use the two hypotheses at d = 3. But the lemma at N:1143 is stated for d ≥ 3 with the hypothesis, so applying it at d = 3 does require N:1292. N:1140 "the condition is not needed" has the same defect, and so has T:3099-3104.
2. **N:1031-1032 "Over a general picture all bodies of a planar-rigid set W have one panel ..., and lifted pictures do not help."** The second half is false in general; sure. Take two triangles with one common body. Each triangle is planar-rigid, but only one body has degree at least three. So the flat picture over a general picture is nondegenerate, and it has the deficiency rank 24 (checked). N:1633 and T:3008 have the correct condition: two bodies of W of degree at least three in one closed neighbourhood.
3. **N:909 "If all panels are distinct, then condition (ii) of nondegeneracy holds."** False without |N_{≥3}[v]| ≤ 3, which the lemma has as a hypothesis (N:926); sure. Four normals at one closed neighbourhood lie in a three-dimensional space and are never independent.
4. **N:349 "It is at most t_d(G), as every hinge is nonzero".** The rank was defined (N:294) for any p and π with the incidences, not only for nondegenerate realizations. Two adjacent bodies with one point have a zero hinge, and rank 6 > 5 at d = 3. True for nondegenerate realizations, which the paragraph does not say; sure, small.
5. **N:1218 "show that for general parameters the points extend to a realization of G", and the title at N:1232.** The lemma gives only a point μ of Γ(G), which need not lie in U(G), so it need not give a realization. The later proof (N:1351-1357) handles this correctly. Fairly sure.
6. **N:331 cites the incidence lemma "at d = 3" for p_w ∈ π_v.** That lemma is about normals b_w and subspaces Π_v. In this chapter p_v is a point and π_v a panel, and the fact is the chapter's own display at N:57. A remnant of the polar convention; sure, small.
7. **N:1392 "It is the embedding of (p, π) in dimension d".** The embedding lemma is about normals and subspaces, so it embeds the polar of (p, π); sure, small.
8. **N:840-843.** The theorem cited needs K infinite. The paragraph does not say so, and the chapter fixes only "K is a field" (N:34); sure, small.
9. **K_{2,3} is planar-rigid: a circular reference.** N:1609 says the overview "shows" it. T:3009-3011 cites the paragraph at N:1606 for it, and T:3106 only asserts it. Neither proves it. It is true: I computed def_2 = 0 over all partitions. An argument is available from the example on K_{2,3} in the lifting chapter with the theorem on dim L(q). Sure.
10. **N:23 "one choice of lifts at the deficiency rank is enough".** The lemma also requires that the space of lifts be as small as possible at that realization (N:438), as N:410 says. Fairly sure; an opening may simplify.
11. **N:628** cites the rank lemma at a cut vertex for two disjoint sides. As the overview restates it (T:472), the two sides share one body. Unsure, as I do not have the original.
12. **N:351-353** says the entries of the rigidity matrix are polynomials in the normals. The lifting chapter says, in its proof that one lifted picture suffices, that the polynomial rows span the row space only where the extensors are nonzero. Unsure; the conclusion is right for nondegenerate realizations.

Two gaps rather than errors:
- N:861 claims that a general picture is admissible, and the proof does not mention it.
- N:1523-1525 checks one hypothesis of the lemma on a body of degree two, but not def_d(H) ≤ def_d(G) or the degrees of a and b. These are (iv) and (i) of the structure lemma.

**Disagreements with the overview:**
- T:3817 sends the reader to the subsection "Lifts" for the failure of Whiteley's correspondence. It is in the last remark of the last subsection (N:1668-1673). I believe the chapter.
- T:3942 describes the lemma at N:217 as "that the missing bodies can be put back". The lemma says that some realization of G restricts to a nondegenerate one. I believe the chapter.
- T:2720 has a parameter vector only at the bodies of degree at least three; N:105 has one at every body. Harmless.

**Checked and found right:**
- By hand: the counts at N:727-738, 793-796, 828-833, 877-892, 1191-1198 and 1636-1648.
- By enumeration: the structure lemma (N:1037) on the 41 labelled graphs with four to six bodies, listed with degrees in increasing order, that satisfy its hypotheses, with (iv) at d = 3, 4, 5.
- By computation: K_{2,3} has its deficiency rank through random lifts at d = 3, 4, 5.

## 3. The writing rules

- **Objects that act:** the full list is under Round 6 (11 on the line, 9 near).
- **One symbol for two things (B).** On the line, 4:
  - Y is a set of bodies at N:1064-1120 and the graph G[X] at N:1204-1336, in one subsection.
  - μ is a point of Γ(G) everywhere, and μ_1, μ_2, μ_3 are vectors of L_1, L_2, L_3 at N:1435-1456.
  - t is the deficiency rank t_d, a number of edges (N:1066, 1130) and a point of Γ_X (N:1224).
  - (i) to (iii) are the conditions of nondegeneracy, and (i) to (iv) the properties of the structure lemma (N:1050-1058). N:1270 and N:1276 cite the second kind, N:1161-1181 the first.
  - Near, 4: L(q) and L_w (N:1426); b_b for the normal of the body b (N:1188); h as a coordinate (N:986) beside the functions h_v; N as a span (N:668) beside N[v].
- **A term or symbol not explained where it is first used (E, F).** On the line, 2: "Let s be the planar singleton value" at N:886 and at N:1063, with a reference and no gloss. What s is comes in passing at N:890. Near, 2: "planar-rigid set" at N:28, explained at N:843; "regular" at N:968.
- **A device in a statement (E, Terminology).** On the line, 2: N:120-123 "every member of the neighbourhood has a fixed place among the three factors. The first three auxiliary vectors of v are for the three places in p_v ..."; repeated at N:1229. The order changes the product only by a sign. The overview says "completed to three by auxiliary vectors" and no more.
- **A role clause in a statement (B).** On the line, 1: N:1301 "as [the lemma] assumes".
- **Comments on d = 3 spread over the chapter (C, Where a proof ends).** On the line, 3: N:311-314, N:580-582, N:1140-1141, although the last subsection has a paragraph for them.
- **A sketch that repeats the proofs after it (F, Once).** On the line, 1: N:1202-1221 (section 4).
- **The text describes itself (F).** On the line, 1: N:582-586 "In the proofs below, (a) and (b) are the two hypotheses of the lemma, and we show (b) by ...". Near, 2: N:187 "We use this notion in two ways"; N:407, on why Q is in the points and not in the parameters.
- **One idea per sentence (A).** On the line, 4: N:539-545 (about 70 words, with four conditions), N:582-586, N:747-750, N:550-556.
- **A citation that does not fit (C).** On the line, 1: N:621-622 cites a lemma for the fact that the constant motions form a space of dimension D. By its label that lemma is about something else, and the fact needs no citation.

## 4. Told twice, or shaped like the formal proof

**Within the chapter**
- The argument that all lifts on X are trivial, and the condition at p_x:
  - The condition φ_a(p_x) = φ_b(p_x) is told at N:1134-1141, 1151-1154, 1205-1207, 1299-1302 and 1359-1363.
  - The count of dimensions is told at N:1207-1212 and N:1316-1336.
  - Choosing the panel of an outside body after the points of X is told at N:1219-1221 and N:1257-1281.
- That there are no lifts at d = 3: N:311, 580, 1140, 1575-1585.
- That lifted pictures fail at K_{2,3}: N:12-14 and N:1606-1611. The general reason: N:1031 and N:1613-1634.
- That a set N_{≥3}[v] with three members contains v: N:952 and N:1341, with the same reason.

**With the overview, at the same level of detail**
- The parametrization: N:81-176 and T:2709-2752.
- General nondegenerate realizations: N:178-208 and T:2754-2777.
- The gluing at a cut edge: N:657-700 and T:2893-2920, nearly step for step. This is the longest repetition.
- Independence of three panels: N:932-955 and T:2976-2993.
- The body of degree one, the pendant triangle, the body of degree two: part (a) of each proof and T:2941-2957, 3059-3072, 3074-3099.
- The structure lemma up to (i): N:1062-1098 and T:3029-3050.
- K_{2,3}: N:1587-1611 and T:777-787, 2648-2652.

What the chapter adds to these is the lifts: part (b) of each step, and the rank in dimension d. That is hard to see, because each proof tells the d = 3 part again in full first.

**Shaped like the formal proof**
- The fixed places (N:120-123, 1229) and the hypothesis "If G lifts to full rank" (N:963).
- N:105 "a vector m_v ∈ K^4 ... at every body v". It is used only at bodies of degree at least three. Γ_X (N:1224) has the vectors only where they are used, so the two parameter spaces follow different conventions.
- The polynomials E and R in the lemma at N:532, where the text has the word "general".
- The redundant or unused hypotheses at N:1590, N:1235 and N:544, and the unused lemma at N:1679.
- N:1312, the bound |X| + 4 on the extended lifts. The next paragraph turns it back into "the lifts have dimension at most four", which is what the reader wants.

## 5. Order and proportion

- **Openers.** The subsections "From smaller graphs to G", "Without a planar-rigid set" and "Dimension three, examples and remarks" say what they are for (the last omits its last lemma). "Nondegenerate realizations in dimension three" does not. "Lifts", "A body of degree two" and "The theorem in every dimension" do so in part.
- **In the wrong place.** The division into cases (N:1475-1525) comes last, and it is what explains the three subsections before it. E_Z (N:752-761) is in running text, though three lemmas rest on it. The lemma on transformed realizations is among the remarks.
- **Too long.** The subsection on a body of degree two is about 345 lines and does three things: a lemma on graphs, the step, and the triviality of the lifts. The proof at a cut edge is about 90 lines, half of it in the overview. The sketch at N:1202-1221 is too long for a lead-in.
- **Too short.** The recall of nondegeneracy at N:48-54, which omits the three conditions. The last paragraph of the proof of part (1), N:1521-1525.
- **A lemma inside a remark.** The first paragraph of N:1613-1631 is a statement with a full proof, and N:1031 relies on it.
- The opening of the chapter is of the right length, and each of its sentences does work.

## 6. Counts

| | on the line | near |
|---|---|---|
| Round 1, base cases and sizes | 3 | 2 |
| Round 2, where it is used | 3 | 4 |
| Round 3, obscure or missing words | 5 | 7 |
| Round 4, notes | 3 | 0 |
| Round 5, unused statements and hypotheses | 4 | 4 |
| Round 6, objects that act | 11 | 9 |
| **Rounds, total** | **29** | **26** |
| B, one symbol for two things | 4 | 4 |
| B, role clause in a statement | 1 | 0 |
| E and F, term not explained at first use | 2 | 2 |
| E, a device in a statement | 2 | 0 |
| C, comments on d = 3 spread out | 3 | 0 |
| C, a citation that does not fit | 1 | 0 |
| F, once | 1 | 0 |
| F, the text describes itself | 1 | 2 |
| A, one idea per sentence | 4 | 0 |
| **Rules, total** | **19** | **8** |

Section 2 has 12 items: eight I am sure of (1 to 4 and 6 to 9, of which 4 and 6 to 8 are small), two fairly sure (5, 10) and two unsure (11, 12). A few places appear under more than one heading in the text; each is counted once in the table.

## 7. Figures, in order of importance

1. **The minimal planar-rigid set (at N:1037 or N:1202).** Two drawings of graphs. Left: W_0 is a triangle, pendant at a body of degree at least four. Right: W_0 with x, its neighbours a and b, the rest X shaded, and outside bodies y, each with at most two neighbours in X. The second half of the subsection depends on this picture, and the overview has none for the structure lemma.
2. **The gluing at a cut edge (at N:657).** The line p_u p_v with the planes π_u and τ through it, the line p'_u p'_v with τ' and π'_v, and the map g between them. Four planes and two choices are hard to hold in words. The overview's figures at a cut are of graphs only.
3. **The cases of the induction (at N:1475, or earlier).** A small graph for each row, base cases first. It would do for claim (c) what the overview's figure of the reduction does for claims (a) and (b).
4. **The nine-body example (at N:1636).** Three planes meeting in a point, with two bodies on each of the three lines where two of them meet, and c_1, c_2, c_3 each in one plane. It shows a nondegenerate realization that no lifted picture over a general picture gives, in a graph where no two bodies have three common neighbours.
5. **A lift at the body x (at N:1134).** The line where π_a and π_b meet, the point p_x on it, and the two values φ_a(p_x) and φ_b(p_x) above it, equal or not. Useful but harder to draw, as the new coordinate is a fourth dimension.
