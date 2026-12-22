I read both chapters in full, in order, against the six rounds and the writing rules. No chapter file was changed; two small check scripts are in the `scratch` subfolder of my folder. I read the overview (`pencil-theorem.tex`) only at 370–556, 801–1330, 1564–2643 and 3126–4116, and did not open `pencil-realizations.tex`.

## 0. Verdict in brief

- The mathematics is sound. I found no false theorem and no false proof step.
- **Round 4** (notes as prose) is taken in for most notes. Five of the 14 still break it.
- **Round 3** (obscure sentences) is largely taken in; the worst case is one phrase used as an undefined term in six places.
- **Round 2** (where things go) is taken in for most subsection openings, but two lemmas sit in the wrong subsection.
- **Round 1** is not taken in. The induction is never stated with its base cases first, and the rows that use no smaller graph stand third and fourth in the table.
- **Round 5** is half taken in. One hypothesis repeated in five places is redundant, one lemma has a hypothesis its proof never uses, and several clauses serve only the formal proof.
- **Round 6** (objects do not act) is not taken in: 22 places on the line.
- The most serious inconsistency is the word "additive", which has two meanings.

## 1. Round by round

### Round 1: base cases first, sizes in symbols, numbered cases

On the line:
- **I:39–48.** The subsection is titled "The induction" but does not state it. The accepted chapter states its induction in its first subsection as a theorem with base cases (1), (2) and steps (3), (4). Here the statement comes only at C:572.
- **C:572–594**, "The induction in dimension three". The theorem has no base cases, and no sentence says which rows are base cases.
- **C:508–513**, "every body has degree two … none" and "$\operatorname{def}_2(G) = \operatorname{def}_3(G)$ … none". These two rows use no smaller graph, yet stand after the bridge and the cut vertex. Neither depends on an earlier row failing: C:120 assumes only a simple connected graph whose bodies all have degree two, and equal deficiencies suffice for `cor:pencil-d-jj-flat`.
- **C:936–948.** The list in the proof for $d \ge 4$ has the same order.

Near the line:
- The steps have no numbers and are cited by description: "the row with $k = 1$" (C:666), "The first five rows" (C:729), "the step of the last row" (C:750).
- Sizes in words where a symbol is at hand (12 places):
  - I:62 "They have fewer bodies than $G$"; I:1112; I:1513.
  - C:94; C:253 "Both graphs have fewer bodies"; C:264; C:367; C:447 "with the fewest bodies"; C:613; C:672; C:765; C:891.
  - "Smaller than" is defined at I:56 with $|V(G')| < |V(G)|$, so its uses are fine.

### Round 2: where a section is going, where a lemma is used

On the line:
- **I:2715–2743**, `lem:pencil-join-flat`.
  - It is introduced by "It remains to count, with the joins of points of $K^4$", in the subsection on one or two interior bodies. No proof there uses it; its only use is I:3030, in the next subsection.
  - The sentence after it (I:2742, "At lifted points the second vector depends only on the picture") serves nothing.
- **I:1610–1629**, `lem:pencil-d-form-radical`. It sits in the subsection on four or more interior bodies, but its only use is I:2180, at three. Its lead-in says so: "which we use at a chain with three interior bodies".
- **The order of the steps.** I has cut vertex, bridges, contraction, cycle, long chain, four, three, one, two. The table in C has bridges, cut vertex, cycle, equal deficiencies, contraction, $k \ge 5$, $k = 3, 4$, $k = 2$, $k = 1$, contraction. No reason is given for the difference.

Near the line:
- I:3014 `lem:pencil-chain-span-certificates` is used by no proof of either chapter, only by remarks (I:2980, I:3056) and the overview.
- C:16–17 and C:34–36 announce four first cases. Later there are "the first five cases" (C:596, C:760). The fifth, equal deficiencies, is only a paragraph at C:138.
- C:906–910 gives an incomplete reason for a separate analysis at $d = 3$ (see section 2).

### Round 3: obscure sentences, bad terms

On the line:
- **"a picture as in part~(1) of a step for …"** is used as a term in six places: I:178, 814, 1031, 1479, 1974, 2647. It refers to an item of a list in running text (I:66–79), which never names the property.
- **I:47–48**, "why a subgraph of $G$ has at $(q, z)$ its rank at the restriction of $z$ to its bodies". I could not parse this before reading the lemma.
- **"meets the condition of its row"**: C:546–549, and the titles C:601 and C:641 ("An additive set when no chain meets its condition"), and C:667. These statements cannot be read without the table, so they fail the standalone test.
- **C:392–393**, "An edge at two bodies of degree two would join them. So the two edges at each of the $m$ bodies … are $2m$ distinct edges". The first sentence is a truism; the hypothesis it needs (no two such bodies are adjacent) is not mentioned.

Near the line:
- I:1980–1983 "This is the property of general heights that follows from …" and I:1494 "(the paragraph after …)". A fact two proofs use exists only in running text, I:1029–1035.
- I:537–539 "has the same property at each neighbour $v$ of $W$, and at all bodies $v$ of $W$ with one and the same function".
- I:2961–2963 "those of that subsection, where the proposition holds at $G$ when $G$ lifts to full rank".
- C:79–81 "The other conditions say that the path is a chain of $G$ on $V_1 \cup V_2$ … from $V_1$ to $V_2$". Not needed, and odd, as a chain on $V_1 \cup V_2$ has no direction.
- "everything" for $\bigwedge^2 K^{d+1}$: I:1543, 1611, 1694, 1788, 2144, 2190.
- I:1668 "every $t \neq 0$ will do".
- Long phrases repeated instead of a term:
  - "simple connected graph(s) of minimum degree at least two" occurs 16 times in I and 25 in C, although I:50 defines "graphs of the induction".
  - "ends have degree at least three" occurs 22 times in C, and two proofs redefine "chain" to avoid it (C:651, C:888).

"Mutually incident" and its relatives do not occur.

### Round 4: the 14 formalization notes

On the line:
- **C:563–570.** It never says what the definition above it does and gives no reason. "is then for a property $\mathcal P$ whose graphs lift to full rank" is close to unreadable.
- **I:2283–2294.** Two routes, no reason for the second. Its mathematics is correct.
- **I:198–212.** An inventory of which statement exists in which form. It does not say why the contraction at one height "has a proof of its own", and the last sentence is not about the formalization.
- **I:1585–1608.** 23 lines with a complete second proof. The basis argument in the text is simpler, and the stated reason ("no basis that contains $y$ and $y'$ is needed") is weak. By the PI's rule the simpler argument wins, so this is a finding about the formal proof.
- **C:700–711.** The formal proof takes four routes where the text has one paragraph. The reason explains why two of the lemmas exist, not why they are used here. Same finding.

Near the line:
- I:1281–1291: the formal route is again longer than the text's, with a weak reason.
- I:2042–2053: "So a proof that uses the lemma can name them" has an unclear "them", and the last sentence starts a second topic.
- C:459–467: no reason for stating the hypothesis as sparsity.

Fine: I:1319, 1355, 1864, 2703; C:245, 838.

### Round 5: unused or redundant hypotheses and statements

On the line:
- **"whose ends are not adjacent" is redundant**: I:2478, 2621, 2764, 2876, and the table row C:527.
  - It follows from $\operatorname{def}_2(G[V_1]; a, b) + 2 \le \operatorname{def}_2(G[V_1])$.
  - Proof: let $P$ attain $\operatorname{def}_2(G[V_1])$, and let $ab$ be an edge. If $a$, $b$ are in different parts, merge the two parts. With $e \ge 1$ edges between them the value changes by $-3 + 2e \ge -1$. So the merged deficiency is at least $\operatorname{def}_2(G[V_1]) - 1$, against the condition.
  - I also checked all 549 labelled simple graphs on two to five bodies that contain the edge: no counterexample. Sure.
- **I:2808–2809**, "on each of which the first, the second and the last coordinate are linearly independent". The proof of `lem:pencil-insertion-two` (I:2821–2868) never uses this. Sure.
- **C:308–309**, part (1) of `lem:pencil-d-maximal-rigid-core`. No proof in the text uses it, only the note at C:705.
- **C:304 and C:340**, "Let $d \ge 2$". At $d = 2$ both lemmas are vacuous, because a set rigid in dimension two is planar-rigid and the hypothesis excludes those.
- **I:115–116 and 136**, part (3) of `lem:pencil-d-lifting-restrict`. Its whole proof is "The coordinates of $z'$ are among those of $z$".
- **C:882–884**, "$= 0$, and every chain … has one interior body". The only use (C:978) needs just $\operatorname{def}_3(G) = \operatorname{def}_d(G)$.

Near the line:
- I:394 "for some $d \ge 1$": vacuous at $d = 1$.
- C:312 and C:344 "that avoids $x$", "that avoids $x_1$": no use needs it.
- C:790 "$\le -(\ell + 1)$": only $s_D(V_1) \le 0$ is used.
- I:1191 and I:1297 "at least four elements": every use has $K$ infinite.

### Round 6: objects do not act

On the line (22 places, full list):

| Place | Quotation |
|---|---|
| I:19 | "The third contracts a rigid set of bodies, and finds the lifted picture" |
| I:43 | "a step finds one lifted picture" |
| I:47 | "how they find $(q, z)$" |
| I:61 | "that a step assumes to lift to full rank" |
| I:139 | "The second part also needs heights" |
| I:472 | "$q(0)$ puts every body of $W$ at $q_r$" |
| I:695 | "every body of the rigid subgraph gets the panel" |
| I:920 | "the step assumes only that $G/W$ lifts" |
| I:2099 | "the lifting planes of $G[V_1]$ show that" |
| I:2334 | "the other bodies keep their degrees" |
| I:2507 | "this step also assumes" |
| I:2613 | "the conditions on the picture that a step needs" |
| C:18 | "the third finds in them, by counting edges, the sets" |
| C:24 | "The last follows the theta graphs through the steps" |
| C:36 | "This subsection finds in $G$ the two sides" |
| C:238 | "The bodies $u$ and $w$ have lost the neighbour $v$" |
| C:249 | "the lemma does not assume that there is a label" |
| C:263 | "This subsection finds such a set" |
| C:485 | "the graphs that the step assumes to lift" |
| C:621 | "Then the step assumes that" |
| C:764 | "a count of edges finds a chain" |
| C:1012 | "then the step also assumes" |

Near the line (32 places):
- "settle(s)": I:13, C:10, C:22, C:484.
- "shrinks", "go", "stay(s)", "jump": I:20, 376, 382, 655, 738, 1794, 2149.
- I:22 "reduces each step"; I:87 "the two show"; I:955 "extends … computes … reduces".
- I:1036 "the value at $x_1$ has to agree"; I:1326 and I:2612 "serves"; I:1334 "closes up".
- I:2503 "could fall below"; I:2505 "avoid the zero set"; I:3001 "argues from this hyperplane".
- C:4 and C:19 "completes"; C:28 "the field enters".
- Paths and edges that stay, leave or go (standard usage): C:70, 88, 234, 328.
- C:709 "rests on"; C:857 "the absence … gives"; C:860 "allows"; C:862 "is of no use".

## 2. False or inconsistent sentences

**No false theorem or proof step found.**

What I checked:
- *By exact computation:* the seven theta graphs (C:1018–1064): $\operatorname{def}_2$, $\operatorname{def}_3$, $\operatorname{def}_4$, the chain conditions, the absence of planar-rigid sets at the last four. All agree. Also the explicit polygons for $n = 3, 4, 5, 6$ (I:3024–3054): independent, with minors $\pm 1$.
- *By hand:* the other proofs of both chapters, including the contraction system, the chain bound, the star and radical lemmas, all four cases of I:2821–2868, and the piece count C:795–837.
- Results cited from chapters I do not have were taken as stated.

**Inconsistent:**
1. **"Additive" has two meanings** (sure).
   - I:354–359 and I:786: "$W$ is *additive*, that is," the inequality alone.
   - C:273–280: an "additive set" is rigid, has no outside body adjacent to two of its bodies, and satisfies the inequality. C:282 then calls the inequality "additive at $W$".
   - Overview 1760, "We call such a set $W$ additive", means the whole triple. I would follow C.
2. **One object, two names** (sure).
   - I says "a set of planar deficiency zero" (I:923) and never "planar-rigid"; C uses "planar-rigid" 32 times, and the overview uses it too.
   - "Path of bridges" in both chapters, but "chain of bridges" at I:2968 and in the overview (1736, 2361).
   - Lifted points of the ends: $b_a$, $b_b$ at I:2784 (the second with $b$ a body), $p_a$, $p_b$ at I:2078, 2415, 2798.
   - Edges between parts: $d(P)$ at I:2486, $d_G(P)$ at I:2364 and C:439.
3. **What a step is** (sure). I:9–14 and C:7–10 separate the steps from "two results" of the lifting chapter, one of them equal deficiencies. The table C:512 and C:734 ("the step of the fourth row") call that result a step.
4. **C:906–910, incomplete reason** (sure). It explains the separate analysis at $d = 3$ by case (1) with two interior bodies. Case (3) is not settled at $d = 3$ either: there $\operatorname{def}_3 = \operatorname{def}_d$ is empty, and the step at one interior body also has a condition.
5. **C:769–777, incomplete reason** (sure). It explains why the one- and two-body steps fail only "from $d = 5$ on". Nothing is said about $d = 4$, where the count also replaces them.
6. **I:2985–2987** (minor). "these four vectors are linearly independent, as $y_3$ can be any point" also needs $y_1$, $y_4$, $p_b$ independent. That is true at a general placement but not said.

**Overview against the chapters.** I believe the chapters in each case.
- Overview 3495–3498: the step at three interior bodies "is proved for $4 \le d \le 6$", with a different argument at $d = 3$. The theorem at I:2405 has $3 \le d \le 6$ and one proof.
- Overview 2495–2572 finds the additive set by the formalization's route, with a table by $\operatorname{def}_3(G) = 0$ or $> 0$. C:650–699 does it in one paragraph.
- Overview 4080–4090 lists vocabulary the chapters no longer use: "configuration", "standing hypotheses", "attains".
- Notation: the overview has $G'$, $\Lambda'$ (2247, 2265) for $G''$, $\Lambda''$, and $\lambda$, $m$ (3449–3466) for $\ell$, $p$.
- Overview 2046 requires $k \ge 1$ in a chain; `def:open-ear` (I:964) has $k \ge 0$.

## 3. The writing rules

**A.** Objects that act: full list under round 6.

**B, statements and definitions:**
- C:479–555, a definition of about 75 lines with a table, notation and two defined phrases.
- I:1944–1970, a lemma statement of seven sentences and a display.
- I:1557, $\operatorname{star}(y)$ is defined inside a lemma statement, and later statements cite the lemma for it (I:1654, I:2121).
- I:54–55, a definition contains a consequence and its proof ("as $v$ has at least two neighbours").
- One symbol for several things (11 symbols). Worst four:
  - $G'$: a smaller graph (I:61), a subgraph (I:92), the graph with $a$ and $b$ identified (I:2329), $G[V_1]$ (I:2522), $H[V_1]$ (I:2641).
  - $M$: the lifting system $M(t)$ (I:379), a matrix $M(y)$ (I:1704), a map of $H$ (I:1269).
  - $Y$: a polygon (I:1131), a vector space (I:1703, 2124), a rigid set (C:305).
  - $r$: a body (I:351), a polynomial (I:115), a rank (I:1727).
  - Also $g$, $\mu$, $N$, $H$, $p$, $m$, $P$ (a partition, and a linear map at I:1596).

**C, proofs:**
- Near-verbatim duplicate proofs: listed in section 4.
- C:134–135 "In other words, $G$ consists of a chain on $\{a, b\}$ … and one edge" comes after the proof has ended.

**E, terms:**
- "Additive set" is a term of five statements (C:309, 345, 420, 648, 881) but is defined only in running prose, C:273–280, and cited by section number.
- "Planar-rigid" is defined twice: C:35 and inside a lemma at C:147.
- "planes $\Pi_a$ and $\Pi_b$" at I:2095, in dimensions three to six; the word is explained only at I:2494, for $d = 3$. Near the line; an earlier chapter may define it.
- Unanchored "This is …" (4): I:365, 656, 741, 3059.

**F, openings and main line:**
- Openings far over three sentences (3): I:2473–2533 (about 60 lines, sketching both proofs before the first lemma), I:350–389, I:1509–1546. Near: C:760–777.
- Asides off the main line (4): I:2185–2195 "The condition $d + \kappa \le 6$ cannot be dropped", I:2465–2469 on $d \ge 7$, I:342–346, I:991–993.

## 4. Told twice, or shaped like the formal proof

**Within and between the two chapters:**
- I:1767–1790 and I:2123–2146: the set-up of $F(y)$, $M(y)$, $\mu$, $\nu$, $\varphi_0$, almost word for word.
- I:2018–2030 and I:2932–2943: the passage to a general placement, with the count before it (I:2008–2016, I:2911–2926).
- C:729–742 and C:936–956: the first five cases, argued twice.
- C:392–400 and C:426–430: $5|E(G)| \ge 6|V(G)|$ derived twice. Stated in the lemma, it would be needed once.
- C:255, 616 and 967: why the neighbours of $x_2$ are not adjacent, three times.
- The definition of suppressing $x_2$ is repeated at I:1511, 1952, 2068, 2407, 2881 and C:221, 258, 494.
- $s_D(X)$ is defined at C:287 and again inside statements at C:349, C:381 and C:792.

**With the overview:**
- The explicit polygons, proved in full in both (overview 1961–2024, I:3014–3054).
- The contraction: overview 1742–1921, I:365–386, then the proof.
- One and two interior bodies: overview 2227–2330, I:2491–2533, then the proofs.
- The table (overview 2354–2394, C:496–544) and the edge count (overview 3443–3487, C:795–866).
- Close to verbatim: "the chain is taken whole" (overview 1727, I:342), three-dimensional subspaces (overview 3438, C:774), Katoh and Tanigawa's vertex of degree two (overview 2436, C:406).
- The theta graphs (1,3,3) and (2,2,3) (overview 2587–2636, C:1053–1064), and the range of the step at three (overview 3489–3500, I:2465, C:860).

**Shaped like the formal proof:**
- `def:pencil-step-applies` with "applies", "uses" and "meets the condition of its row", then `thm:pencil-step-induction`. Its part (1) has the proof "This is the theorem in the second column of the table" (C:590). For $d \ge 4$ the same analysis is a plain numbered list without this apparatus (C:935–982), which shows the apparatus is not needed.
- The unused clauses and hypotheses under round 5, above all I:2808, C:308 and C:304/340.

## 5. Order and proportion

- **Division between the chapters:** right in principle: the steps, then the case analysis. What falls between them is the statement of the induction. It is announced at I:39 and appears at C:572, for $d = 3$ only.
- **Proportion:** I has 3,060 lines, C has 1,070.
  - The heaviest parts of I are the contraction (about 600 lines), four or more interior bodies (about 585) and one or two interior bodies (about 480).
  - The last has an opening out of proportion to its proofs.
- **Wrong place:** `lem:pencil-join-flat` and `lem:pencil-d-form-radical` (round 2). The polygon lemma at the end of I serves only the overview and a remark.
- **Openings:** every subsection says what it is for, and those of C are good apart from C:760. The three long ones in I say it, but bury it.
- **C, dimensions three and four and up:** two analyses share five cases and most of their wording. This is the main avoidable length in C.
- **Examples (C:994):** well placed and correct. The opening "show which steps and which cases occur" is slightly too strong, as no theta graph has a bridge or a cut vertex or is a cycle.

## 6. Counts

By place. Longer passages count once, and repeated standing phrases are not counted.

| | On the line | Near the line |
|---|---|---|
| Round 1 | 4 | 13 |
| Round 2 | 3 | 3 |
| Round 3 | 12 (4 findings) | 12 |
| Round 4 | 5 notes | 3 notes |
| Round 5 | 11 (6 findings) | 6 |
| Round 6 / rule A | 22 | 32 |
| Rule B | 4 places, 11 reused symbols | – |
| Rule C | 5 duplicated arguments, 1 overrun | – |
| Rule E | 6 | 1 |
| Rule F | 3 openings, 4 asides | 1 |
| Inconsistencies (section 2) | 5, and 5 with the overview | 1 |

## 7. Figures, in order of importance

Neither chapter has a figure of its own. I cites two from the overview (I:223, I:378).

1. **Two interior bodies at $d = 3$** (at I:2796). The planes $\Pi_a$ and $\Pi_b$ meeting in a line through $y$, the direction $u$ on it, $p_a$ and $p_b$ each off the other plane, and the new points $y_1$, $y_2$ in one of the four cases. The proof is a picture put into words.
2. **Putting $x_2$ back** (at I:1631). The points $y_1$ and $y_3$, some lines through each, and $x$ on a line through $y_1$; the chain before and after.
3. **A long chain on a closed polygon** (at I:1329). $V_1$ at one vertex, $x_1$ and $x_k$ at the vertices next to it, several consecutive bodies at one vertex.
4. **One interior body** (at I:2491). The graphs of $h_a$ and $h_b$ over the picture plane, the line where they agree, and the point $p$ of $x_1$ on it.
5. **The pieces of a graph** (at C:795). Bodies of degree at least three, the chains and edges between them, one chain marked as the one removed.

The overview's existing `fig:pencil-chain-suppression` shows exactly what I:1509–1520 defines, but is not cited there.