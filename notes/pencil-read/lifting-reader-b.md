# Second read: `pencil-lifting.tex` (reader B)

The reader's report on `pencil-lifting.tex`. I read all 2,600 lines in order. My scratch scripts are in `scratch/`; no other file was changed.

# 0. Verdict in brief

- **Taken in:** round 6 (objects do not act) largely, with 7 plain lapses in 2,600 lines. Round 2 is mostly in: every subsection opens in three sentences or fewer and says what it is for. Round 3's term is not broken, as neither "cross-incidence" nor any variant occurs.
- **Half taken in:** round 1 (several letters stand for two things) and round 4 (one note has no reason, one repeats an earlier note).
- **Not taken in:** round 5. Three proofs are longer than an argument that the text itself, or the overview, already contains. Some clauses of statements look as though they are there because the formal proof has them.
- **The largest fault is under no round.** The chapter says things two to five times, and it interrupts its main line with comparisons to the literature, about 130 lines in 14 places outside the last subsection. It has 2,600 lines, against 725 and 1,006 for the two accepted chapters.
- **The mathematics is sound where I tested it.** One sentence is false as written (1021-1022), and one is false on its natural reading (88-89).

# 1. Round by round

## Round 1: base cases first; sizes and objects in symbols

There is no induction here, so the first half does not apply.

On the line (a symbol used for two things):
- **1948-1949**, "of dimension $v + 3f - i$, for $v$ points, $f$ faces and $i$ incidences". In this chapter $v$ is a body, $f$ a polynomial and $i$ the index of a height. The same count is written $|V| + 3|F| - |R|$ at 1500-1502.
- **221, 559-563, 2180**, coefficients $a^i, c^i, e^i$, $e_v$, and "$z_w = a x_w + c y_w + e$". $e$ is an edge everywhere else. The same coefficients are $\alpha, \beta, \gamma$ at 934, 2118 and 2215.
- **230 and 2184 against 1805**: $n^1$ is a vector orthogonal to $\Pi_v$, and then a family of normals. $n_v$ is a normal vector of a panel at 2099, and $n = |V(G)|$ at 2426, where the rest of the chapter writes $|V(G)|$.
- **923 against 1566**: $T$ is a matrix acting on heights, then a map from the bodies to $\bigwedge^2 K^{d+1}$.

Near the line:
- **849-857**: the map $* \circ \bigwedge^2 g \circ *^{-1}$ is referred to four times as "this one map" or "it". It has a letter ($\psi$) only when $g = \iota$, at 976.
- "whose bodies all have degree at least two" occurs 11 times (16, 347, 482, 494, 1722, 1864, 1980, 2195, 2300, 2409, 2427), beside $|N[v]| \ge 3$ six times. It could be one term.
- **2299-2300**, "six bodies and seven edges".
- **2369**, "at most the number of bodies".

## Round 2: where each section is going

On the line:
- **1091-1197**, pencil realizations in dimension two and `lem:pencil-d-embed-realization`. The subsection's opener (825-834) does not mention them, and no result of this chapter uses the lemma. The text names claim (c) as the user. It is about pencil realizations, in a subsection titled "Linear maps of the lifted points".
- **1553-1668**, the flat split. The opener of its subsection (1285-1299) does not mention these 116 lines. Within the chapter they only prove the flat rank a second time.
- **121-138**, "The globally affine heights". Nothing before or after says what the lemma is for, and no proof in the chapter cites it.

Near the line:
- **787-820**, `lem:pencil-lifted-fibre-intersection`. The lead-in names its use, but nothing in this chapter uses it.
- **825-834** gives the invariance under a change of heights with no use. The use appears only at 911-916.
- **1237**, "The hypothesis of the last lemma of the subsection is that". The paragraph does not say that this lemma is the first of the three cases, although the other two are marked as "second" and "third".

## Round 3: a sentence the reader cannot follow; a term for a property

On the line:
- **277-278**, "That $\phi$ is injective on $\Pi_v$ says that the plane $\Pi_v$ is not vertical." $\phi$ is defined only inside the preceding proof, which the web page folds away. "Vertical" is not defined in $K^{d+1}$.
- **476-477**, "the definition then holds with no picture to check". What is meant is that $f$ can vanish at every picture.
- **1936-1941**, "it alone does not give the dimension. As Whiteley notes, the results on frameworks assume that any two bars can, generically, have different directions …". It is not said which results, or why this blocks the inference.
- **2542-2545**, "In the same way the coordinates $x$, $y$ and $1$ are globally affine heights, so each coordinate of a lifted point …". The sentence before is about Crapo and Ryan forgetting functions, and "in the same way" has nothing to refer to.

Near the line:
- **1440-1443**, "is his reduced plate framework …, with two bars read as one pin". This is unintelligible before 2561-2569.
- **359-360**, "a lifted picture is the flat one displaced along a motion".
- **1664-1666**, part (1) "is Whiteley's description of plates in a plane". How it is so is said only at 2584-2593.
- **2537-2539**, "the preimage of the picture of highest rank in which no closed neighbourhood rises in rank".
- **816-820**, "The proofs use this of the space of pictures … They do not use it of the set of all the lifted pictures".
- "The statement" serves as the name of a property about 15 times (26, 419-428, 466-516, 538, 810-812, 1671, 1971, 2192-2196). "A case of this statement" and "the three cases of the statement" have to be decoded. The PI's remedy in round 3 was a term for the property.

## Round 4: a formalization note is prose, with its reason

On the line:
- **1429-1435**, "Its proof constructs the identification of the statement … and does not state it." No reason is given, and the rule calls that a finding. The formal statement is weaker than the lemma in the text.
- **501-511** explains again the artifact of 183-192, the two definitions at $d = 3$. Its reason is circular: the second exists "because the results that are proved at $d = 3$ only are stated with it".

Near the line:
- **183-192**: the same circular reason.
- **365-415**: 50 lines and several departures. It leans on things the reader meets much later: the lifting system (550), $F(q)$ (1319), $C'$ (2064) and `lem:pencil-jj-chart` (1754).
- **1188-1197**: the second departure, "It is stated a second time", has no reason.
- **1839-1851** repeats 405-409.

The note at 1480-1495 is a good one.

## Round 5: drop what nothing uses; the simpler argument wins

On the line:
- **859-901**, `lem:pencil-d-rank-collineation`. The lead-in (845-854) already proves the invariance: all extensors are mapped by one invertible linear map, so the rank is unchanged. The proof instead goes through $C(gx, gy) = \det(g)\,\Lambda_{\hat g}(C(x, y))$ and an unnumbered "formula displayed after" another definition. No use of the lemma in the files I have needs that formula. (The formula is true.)
- **1777-1837**, `lem:pencil-jj-chart`. A shorter proof works.
  - Take $n^1$ with $s_1 s_3 \neq 0$, and set $f(q) = s_1\bigl((c_v (q_v, 1))_v\bigr)$. Then $f(q') = s_1(n^1) \neq 0$.
  - Where $f(q) \neq 0$, the framework with normals $c_v(q_v, 1)$ has rank at least $N$. Its extensors are $c_u c_v$ times those of the planar framework, so the motions are the same, even where an extensor is zero.
  - This removes $s_2$ (1796-1803) and the second use of `lem:rank-polynomial-of-le-finrank` (1827-1836). I am sure of it, and I checked the equality of ranks on two graphs.
- **2096-2126**, `lem:pencil-config-distinct-realization`. $n_v$ is built from a $4 \times 4$ determinant, and the proof shows again that the lifted points of $N[v]$ lie in a plane. That is `lem:pencil-d-condition-linear`, which it does not cite. Any normal vector of $\Pi_v$ would do, and the overview's proof (858-865 there) is eight lines.
- **299-301**, "So if $\operatorname{rank}(q, z) = \dots$, it is at the deficiency rank." This is the definition restated. The source comment shows that it is there for a pin.

Near the line:
- **1513-1551 and 1650-1662**: two complete proofs of the flat rank.
- **229-232**: the clause on the vectors $n^i$. In this chapter only the comparison at 2184 uses it.
- **1022-1023 and 1035**: "for every injective linear map of the screw spaces". Every use here is for the screw embedding.

## Round 6: objects do not act

On the line, 7 places:
- 352, heights "make up the difference"
- 413, "a lemma that counts bodies assumes one"
- 589, "They write the plane of a face as". "They" is grammatically the equations.
- 957-958, "$T$ also mixes them"
- 1670-1671, "The flat lifted picture gives the second of the three cases of the statement that were announced"
- 1930-1931, "the proof moves points"
- 2509, "Read as planes, the lifted points give Whiteley's polar reading"

Near the line, 14 places:
- 5, "A picture $q$ places each body"
- 6, "heights lift the body"
- 145, "heights, which lift each body"
- 381, "an equation that makes each of them zero"
- 478, "The lemmas … assume"
- 817-819, "The proofs use this of"
- 1937, "the results on frameworks assume"
- 2239, "what a zero height adds"
- 2289-2292, the subsection "works out … bounds … relates"
- 2489-2491, a scene "lifts each point … and gives each face a plane"
- 2517, "each panel turns"
- 2532, "a plane picture … leads to equations"
- 2539, "no closed neighbourhood rises in rank"
- 2562, "the reduction turns the equations … into one bar"

"The induction proves/shows/uses" (15, 352, 419, 480, 832, 2003) is not counted, as the accepted realizations chapter has the same usage.

# 2. False or inconsistent sentences

1. **1021-1022**, "The rank of the first follows from the injectivity of $\psi$ alone". False: $G$ must also be connected, as the lemma then says. On two bodies with no edge both ranks are zero, while the formula would add $(D - D') > 0$. Sure.
2. **88-89**, "For a simple graph the second condition is that every body has degree at least two." It follows a definition with exactly two conditions, whose second is that the points of $N[v]$ do not lie on one line, and read that way it is false. It is meant of the second half of the preceding sentence. Sure that it misleads.
3. **140-141 against the overview, 3729-3730.** Here scenes with all faces in one plane are "the trivial scenes~[Definition 2.3]". There they are "the flat scenes", with the same citation. One name is not the source's. I cannot say which. Sure of the conflict.
4. **1036-1041**, a "body-hinge framework" with an element "which may be zero", and with elements $\psi(C_e)$ for an arbitrary injective $\psi$. In `pencil-realizations.tex` (43-48) a framework has a flat $A_e$ at each edge, and its extensor is nonzero. The lemma uses the formal definition without saying so. Sure.
5. **2012-2013**, "The hypothesis of [the corollary] does not depend on the dimension." The corollary has $d \ge 2$, and at $d = 2$ its hypothesis always holds, as 1998 says. It is true from $d = 3$ on, which is what the remark proves. Sure, minor.
6. **2457-2461**, $\operatorname{def}_2 = 0$ for $K_4$ and $K_{2,3}$ "as the partition into singletons has value …". One partition gives a lower bound on a maximum, not its value. The conclusions are right (I checked all partitions). Sure.
7. **2435-2439**, "the lifted pictures over a general picture $q$ … have $2n + \dim L(q)$ parameters … two for each point of the picture". Over one $q$ they have $\dim L(q)$. The $2n$ counts a varying $q$. Fairly sure.
8. **2434**, "The counts below compare the two", molecular frameworks and pencil realizations. The counts are of all families of points, lifted pictures and coplanar families. Pencil realizations are not counted. Fairly sure.
9. **484-485**, each case "is at the end of one of the next three subsections". `cor:pencil-d-jj-flat` is followed by a paragraph and a remark, about 40 lines. Sure, minor.
10. **33-34**, the last subsection "has an example and remarks". It also has a lemma and a corollary (2375, 2405). Sure, minor.
11. **732-733**, in a lemma for $d \ge 2$, cites the proof of a lemma stated for $d \ge 3$. The step holds at $d = 2$. Sure, harmless.
12. **Names.** "Flat lifted picture" becomes "flat picture" at 2252 and 2266. The overview's dictionary (4082-4084) says that the later chapters call these "a configuration; the flat configuration", which this chapter does not. The fault there is the overview's.

**Checked and correct:**
- By exact computation: the theta graph ($\operatorname{def}_3 = 0$, $\operatorname{def}_2 = 1$, $\dim L(q) = 4$, planar rank 14, flat rank 29, fold 30, $4$-cycle 18); the deficiencies of $C_5$, $C_7$, $K_4$ and $K_{2,3}$; the flat rank at $d = 2, 3, 4$ on four graphs; the determinant formula for $C(gx, gy)$ on random examples; the invariance under change of heights at $d = 4$ on one example.
- By hand: the polynomial section, the rank under an injective map, the flat split, the remark on equal deficiencies, and the counts at 2436-2476.

I could not check page references to the literature.

# 3. The writing rules

**B, statements** (8 on the line):
- Two definitions carry claims and have proofs: 550-583 (the lifting system) and 962-992 (the embedding). The two accepted chapters have no such definition.
- Four statements are too long or contain constructions: 215-235, 1123-1148, 1584-1605, 2094-2109. The worst is `lem:pencil-d-embed-realization`, 26 lines with an "in particular" that repeats its hypotheses.
- Two statements quantify over a "nonzero polynomial $f$" where the text has the word "general": 1764-1776 and 1863-1873. The overview's version (1134-1137 there) says "a general picture". The first half of 674-681 is near the line.

**F, the text describes itself** (7 on the line, 3 near):
- On the line: 484-486; 496-499 ("The statement is defined here, before these subsections, because"); 1093-1094 ("We state this from $d' = 2$ too, and first say"); 1670-1671; 1971-1972 ("were announced after"); 2273-2274; 2427-2428 ("made by hand, and are not formalized", formalization talk outside a note).
- Near: 810-812, 1237, 2477-2478.

**F, a lead-in restates its node** (3 on the line, 1 near): 466-470 repeats the definition just given; 513-516 repeats 426-429 and the lemma that follows; 2369-2373. Near: 1445-1451.

**F, one level of roadmap; no sketch that the proof repeats** (1 on the line): 1736-1751 against 1778-1825.

**E, used before it is introduced** (3 on the line, besides $\phi$ at 277):
- The proof at 879 cites `lem:pencil-d-embedding-join`, which comes at 995.
- "The flat rank" is used at 831 and defined at 1510.
- "The flat lifted picture" is used at 492 and defined at 1286.

Near: three places depend on the inside of another proof (732-733, 749-750, 1569-1570).

**A, vocabulary** (1): 2274, "which is a node of that chapter", is dependency-graph language.

**A, answers to questions not asked** (5, near): 817-820; 1934 ("Jackson and Jordán do not speak of scenes"); 2208-2209; 2477-2478; 1667 with 2598-2599 ("not in his account").

**A, one idea per sentence.** By a rough count, 31 of about 930 sentences exceed 40 words, twice to three times the rate of the accepted chapters. The worst are 1944-1949, 1482-1487, 2141-2145 and 2509-2515.

**F, the main line first.** Comparisons with the literature interrupt it at 113-119, 140-143, 199-204, 277-280, 585-590, 656-668, 906-909, 954-958, 1111-1113, 1369-1380, 1437-1443, 1498-1505, 1664-1668 and 1909-1956. The rule sends such facts to one remark at the end, and the chapter already has two remarks there on the same sources.

**Objects that act:** the full list is under round 6.

# 4. Told twice, or shaped like the formal proof

**Told more than once in the chapter:**
1. The shortfall $\operatorname{def}_2(G) - \operatorname{def}_d(G)$ of the flat picture: 346-353, 1726-1732, 1958-1972, 2265-2270.
2. The definition of the planar framework: 169-174, 1290-1293, 1382-1384, 1391-1393, 1772-1775. The recall at 1382 stands directly before the lemma that repeats it. Its rank $3|V(G)| - \dim L(q)$: 1293, 1403, 1536, 1735, 1890.
3. The argument for the upper bound: 1736-1751 and the proof 1778-1825. "General position" is defined in both (1744-1745, 1782-1785).
4. The incidence structure of bodies and closed neighbourhoods: 114-116, 585-587, 662-663, 1440-1442, 2487-2489. It has its name $S_G$ only at the last.
5. Whiteley's plates: 1437-1443 and 2557-2577; 1664-1668 and 2579-2599. "The kernel of part (2), and the lemma in higher dimension, are not in his account" stands almost word for word in both.
6. The independence of two lifted points, the same proof twice: 304-308 and 2082-2087.
7. The lifted points of $N[v]$ lie in a plane when $z \in L(q)$: 258-262 and 2117-2126.
8. The functions $h_v$ of a height form a family of $F(q)$: 1312-1316 and 1355-1358.
9. What a motion is: 1023-1026, 1301-1304, 1564-1567, 1821-1823.
10. That one lifted picture suffices: 423-426, 496-499, 538-541, 787.
11. That the statement gives a pencil realization: 426-429, 513-516, and the lemma.
12. $C(gx, gy)$ as the image under one map: 845-852, 878-880, 1010-1014.
13. The relabelling of edges: 405-409 and 1839-1846. The two definitions at $d = 3$: 183-192 and 501-511.
14. That the heights determine the affine functions, credited to the same page of Whiteley: 580-582 and 1376-1377.

**Told in the overview already:** the theta graph (2295-2350, overview 1194-1241, with the same numbers and nearly the same sentences); "Why lifted pictures" (324-363, overview 949-977); `lem:pencil-lifted-lose-nothing` restated in full (2277-2285, overview 876-892); most of the source comparisons (overview 3716-3811).

**Statements or clauses that nothing in the chapter uses** (later chapters, which I do not have, may use some):
- `lem:pencil-lifting-space-affine` (121). Its last claim also follows from `lem:pencil-lifting-space-deficiency`.
- The first formula of `lem:pencil-d-rank-collineation` (866-871).
- The last sentence of `lem:pencil-d-config-realization` (299-301).
- The vectors $n^i$ (229-232), except at 2184.
- "Let $d', d \ge 1$" (997): nothing uses dimension one. The first statement of that lemma is, in its proof's own words, "the definition of the map".
- An arbitrary injective $\psi$, and elements "which may be zero" (1035-1041).
- `lem:pencil-d-embed-realization` (1118), above all its "in particular".
- Parts (1) and (2) of the flat split, except for the second proof of the flat rank.
- The second equivalence in `cor:pencil-d-flat-lifted-rank` (1686-1688).
- "with equality if and only if every height lies in $L(q)$" (2381-2382), a tautology. That lemma and `cor:pencil-deficiency-count` serve only the remark on counts.

# 5. Order and proportion

| Subsection | Lines | Remarks |
|---|---|---|
| Lifted pictures | 371 | Opens well. The main definition, the lifted picture, comes at 148 after a lemma that nothing needs. The remark "Why lifted pictures" comes after the work and cites results of three later subsections. The note of 50 lines is too long and too early. |
| The general lifted picture | 403 | Opens well, the best argued. 480-499 is a second roadmap. The last lemma belongs with its users. |
| Linear maps of the lifted points | 458 | Two chapters' worth. Its line is: invariance, the embedding, zero heights, the case $\operatorname{def}_{d'} = \operatorname{def}_d$. Dimension two and `lem:pencil-d-embed-realization` (107 lines) are off it. |
| The flat lifted picture | 434 | The opener is three sentences but very dense. The line is clear up to the flat rank. The flat split then stands between the theorem and its corollary. |
| The dimension of the lifting space | 321 | 48 lines of history (1909-1956) separate the theorem from its corollary, longer than either proof there. |
| Dimension three | 244 | The right place, as in the exemplar. The bullets are too long: "The flat lifted picture" has 27 lines and restates a corollary that has no counterpart in the overview. |
| Examples and remarks | 313 | Too long for a subsection that "no later proof uses". The theta graph repeats the overview. The $7$-cycle (2352-2366) sits in an example titled for the theta graph. The two remarks on scenes and plates are 114 lines. |

The chapter's opening is a true roadmap, of about the exemplar's length. Its first paragraph could lose the description of a picture.

# 6. Counts

| | On the line | Near |
|---|---|---|
| Round 1 | 4 | 4 |
| Round 2 | 3 | 3 |
| Round 3 | 4 | 6 |
| Round 4 | 2 | 4 |
| Round 5 | 4 | 3 |
| Round 6 | 7 | 14 |
| A, vocabulary and questions not asked | 1 | 5 |
| B, statements | 8 | 1 |
| E, used before introduced | 3 | 3 |
| F, text about itself | 7 | 3 |
| F, lead-in or sketch repeats | 4 | 1 |
| F, told more than once in the chapter | 14 facts | |
| F, told in the overview already | 4 | |
| F, literature off the main line | 14 places | |

Section 2 has 12 entries: one false sentence, one false on its natural reading, ten smaller. Some places are counted under two headings (1670, 2274, 2427, 1736-1751).

# 7. Figures, in order of importance

The chapter has none of its own. It only points to the overview's theta graph.

1. **The planar framework of a picture** (at 1386). Left, a picture $q$ of a small graph. Right, the line with normal $(q_v, 1)$ for each body, and the hinge of each edge where two lines meet. One edge is marked with the condition that $h_u - h_v$ vanishes at $q_u$ and $q_v$. The fourth and fifth subsections rest on this object, and no figure of the overview shows it.
2. **One lifted picture suffices** (at 714). A schematic: the space of pictures as a base, the space $L(q)$ over each point, a regular $q_0$ with $z_0$, the section $\hat z(q)$ through it, and a picture at which $\dim L(q)$ jumps. It would explain "regular" at a glance.
3. **The ranks as bars** (at 1958). For the theta graph at $d = 3$: planar rank 14, plus 15 for the zero height, flat rank 29, deficiency rank 30, with the gap $\operatorname{def}_2 - \operatorname{def}_3 = 1$ marked. Beside it, the $7$-cycle at $d = 3$ and $d = 4$.
4. **The polar form at $d = 3$** (at 2147 or 2515). The panels $p_v^{\perp}$ meeting the plane $\zeta = 0$ in fixed lines, and turning about them as the heights change. The section by that plane is figure 1. The overview's lifted-picture figure shows only the form with points.
