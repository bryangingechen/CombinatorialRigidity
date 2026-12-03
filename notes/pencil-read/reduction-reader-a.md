# Cold read of `pencil-reduction.tex` ("The reduction over all multigraphs"), reader A

The reader: a rigidity theorist who knows body-hinge and panel-hinge frameworks, Tay–Whiteley and the
statement of the molecular conjecture, but not Katoh–Tanigawa's proof. I read the chapter in full,
from start to finish. I looked things up in the overview (`pencil-theorem.tex`) and the preceding
chapter (`pencil-realizations.tex`) only where the chapter cites them. Line numbers refer to the copies
I read. "Overview L*n*" and "prev. L*n*" mean those two files.

**Overall verdict.** I found no mathematical error. Every construction and every count I checked is
correct, by hand and by exact computation (section 4, "Checks made"). The problems are in the
exposition. The worst are a paragraph of conventions near the start that I had to read three times
(L43–55), a count that contradicts an earlier sentence (L57 against L19–20), an example that needs a
detail it does not give (L268–272), and a few citations whose role I could not work out.

---

## 1. Where I lost the thread

1. **L43–55, "One reading changes from §reduction".** This paragraph does three things at once:
   - It says the data are now normals $b_v$ and subspaces $\Pi_v$, "the polars of the panels and of the flats".
   - It says that at $d=3$ the *same* framework is a pencil realization with points $p_v$, with no
     polarity involved (lem. pencil-d-agrees-three).
   - It says the condition of claim (b) changes from distinct points to independent normals, and that the
     two are exchanged *by* polarity.

   In the overview, "reading" means the two readings of a *lifted point* (as the point of a body, or as
   the normal of its panel; overview L932–949, L3059–3071). This paragraph never mentions lifted points,
   so I could not tell which change it meant. I also could not tell whether the realizations built here at
   $d=3$ are the overview's realizations or their polars. The answer comes only later:
   - for the cut, they are the polars (L436–437, and overview L3860–3870);
   - for two bodies, parallel edges and loops, they are the same constructions.

   A sentence saying this up front would have saved me two passes.

2. **L57, "In each of the four constructions".** L19–20 has just said that "Three of the four [cases] are
   explicit constructions". I first read "the four constructions" as the four cases of the induction, and
   that reading makes L57 contradict L19–20. I only resolved it from the preceding chapter (prev.
   L558–561), which lists four hinge-placing situations: two bodies, a cut edge, parallel edges and a loop.
   So "four" here counts the loops and leaves out base case (2). The chapter does not say so.

3. **L259–275, the paragraph on why base case (2) is two-edge-connected.**
   - The paragraph moves from *this* induction ("because of step (3)") to the *other* induction (on lifted
     pictures) without marking the switch. "The step of the induction at it" (L270–271) means the lifted
     induction.
   - To check the example I needed the overview's case table (overview L2287–2325), which the chapter
     cites only as "the table of §induction" (L275), and the example as stated is underspecified (see 4.3).
   - It took me a while to see why this digression is here at all. It motivates why the *later* chapters
     use a larger class of graphs. It is not part of the proof of the lemma that follows.

4. **L317–347, the roles of $g$ and $h$ (a slow spot rather than a lost thread).** In the overview's cut
   step, the projective transformation $g$ acts on points, panels and hinges (overview L1395–1400). Here
   $g$ acts on the normals and on $\Pi_v$, and its inverse transpose $h$ acts on the hinge vectors (and at
   $d=3$ on the points, L345–347). I expected the opposite convention and had to re-derive
   $hx\cdot gy = x\cdot y$ before I trusted the lemma. L371–377 do explain the switch, but only after the
   fact.

5. **L451–452, "The hypothesis of the lemma is a realization of the contraction; of $G$ itself, only the
   two edges are assumed".** I read "only the two edges" as "only that two parallel edges exist". But the
   lemma also assumes that $G$ has at least three bodies (L456). The sentence also does not say what is
   *not* assumed: that $G$ is loopless or two-edge-connected. I had to compare it with the statement to see
   what it meant.

6. **L501–508, the motions of the contraction.** $Z'$ is defined as screw assignments on $V(G)$ that satisfy
   the constraints of $G/\{u,w\}$, and "the body $w$ is on no edge of $G/\{u,w\}$" (L505–506). But L480–481
   say that $G/\{u,w\}$ has $|V(G)|-1$ bodies, so $w$ is not a body of it at all. The phrasing made me
   wonder whether the contraction keeps $w$ as an isolated body, as in a fixed vertex set. That matters for
   the next sentence: "The ranks of the two realizations are $D|V(G)|-\dim Z$ and $D|V(G)|-\dim Z'$" is
   correct, but only after the computation in 3.4, which the text does not give.

---

## 2. Terms and symbols used before their definition, or never defined in the chapter

| Place | Term or symbol | Where it is defined |
|---|---|---|
| L6, L91–92, L262 | *two-edge-connected* | Never defined in the chapter; only cited (def:cut-edges-2ec). The overview defines it at L1284–1286. |
| L33–36 | *panel*, *normal*, *$(d-3)$-flat* (and the convention that a $k$-flat is a subspace of $K^{d+1}$ of dimension $k+1$) | Prev. L47–48 and L61–63; overview L3082–3103. The chapter says "a panel with normal vector $b_v$" but never says that the panel is the hyperplane $b_v^\perp$. |
| L39 | $\operatorname{def}_d(G)$ | Never restated in the chapter. The overview defines it at L406–413. The proofs reason with the *value* of a partition (L200, L207, L474–475), a term defined only in the overview (L413). |
| L60–61 | *extensor*; $C_B$ | Extensor: prev. L49–51. $C_B$ is defined in the same sentence, and in prev. L590–592. |
| L64–66 | *mutually incident* | Defined in the same sentence, and in overview L537–540. Fine. |
| L18, L142, L153, L260–261, L615 | *cut*, *sides of a cut*, an edge *crossing* a set | Used from the overview of the chapter (L18) onward. The meaning (a bipartition $\{V_1,V_2\}$ crossed by at most one edge) is fixed only at L383–384. L260 says "a cut crossed by at most one edge", which implies that a cut in general may be crossed by more; L615 then uses "a cut" with the restriction left implicit. |
| L180–182 | *motion*, *screw assignment* $S$, $S(x)$ | Defined in that sentence, but with a type slip (4.1). The notation $S(x)$ differs from the overview's $S_x$ (overview L396, L1352). |
| L248–252, L285–290 | *lifted picture*, *admissible picture*, *general lifted picture*, *lifted points* | Overview L801–815, L1211–1216 and L3187–3212. The chapter points there, which is fine. It never says what $\Pi_v$ is for a lifted picture; that is in overview L3196–3205. |
| L267–268 | *chain*, *interior bodies*, *bridge* | Chain is defined in the same sentence. Bridge is not defined (standard). The overview's chain rows also require the ends of the chain to have degree at least 3 (overview L2276–2277); the chapter does not say this. |
| L273 | *ear decomposition* | Not defined (standard graph theory). |
| L324, L340 | $\Lambda_h$, *screw map* | def:induced-screw-map, which is in neither of the other files; the overview only mentions it (L920). The proof gives its action on decomposable extensors (L331–332), which is enough. |
| L327 | *rigidity rows* | Prev. L459; def:rigidity-matrix is not in these files. |
| L466 | *minimality* (of KT's graphs) | Overview L711–712. |
| L478 | *rigid subgraph*, *proper* | The overview defines rigid by $\operatorname{def}_3$ (L422, L439–440). Here it is used with $\operatorname{def}_d$ and no remark. |
| L548 | rem:coplanar-conventions | Not in these files. The surrounding sentence makes its content clear. |
| L225–243 | *the formalization* | Not introduced in this chapter. The cold reader meets it in the overview's formalization note (overview L199–220). |
| everywhere | *finite* | The chapter never says that the multigraphs are finite. Strong induction on $|V(G)|$ and the maximum over partitions both presuppose it; overview L46 says it. |

Cited labels that occur in neither the overview nor the preceding chapter:

- lem:case-I-realization-nonsimple
- lem:edge-rows-independent
- lem:pencil-d-lifted-rank-distinct
- lem:rank-parallel-full
- lem:reduction-measure
- lem:relative-deficiency-rank-bound
- lem:theorem-55-base
- lem:two-vertex-zero-dof
- rem:coplanar-conventions

For most of these the sentence around the citation states the content. Three are exceptions:

- **lem:case-I-realization-nonsimple (L467).** I could not place it; see 3.3.
- **lem:relative-deficiency-rank-bound (L234, L425).** The overview cites lem:deficiency-rank-bound for
  what looks like the same bound (overview L68, L1408, L3095). What is "relative" about this one?
- **lem:pencil-d-lifted-rank-distinct (L290).** The overview cites lem:pencil-d-config-realization for
  the same fact (overview L3204–3205).

---

## 3. Steps I could not reconstruct, or reconstructed only with outside work

1. **L268–272, "the step of the induction at it removes the chain".**
   - At $d=3$ I reconstructed it from the overview's table (overview L2287–2325), but only after fixing
     where the chain attaches (see 4.3). With that fixed, rows 1–5 fail: the graph has no cut vertex,
     $\operatorname{def}_2 = 8 \ne \operatorname{def}_3 = 1$, and it has no planar-rigid set. The chain with
     $k = 5$ then triggers the long-chain row, whose smaller graph $G[V_1]$ is two 5-cycles joined by a bridge.
   - In dimension $d\ge4$, which the chapter is about (it cites thm:pencil-d-coverage), I could not confirm
     from these files which step applies. Here $\operatorname{def}_4 = 0 \ne \operatorname{def}_3$, so the
     embedding of dimension three does not apply. Overview L3403–3409 says the step with four or more
     interior bodies is used for $4\le k\le D-2$, but not which smaller graphs it uses at $k=5$. The claim is
     plausible, since that step uses $G[V_1]$, but I could not check it.
2. **L285–286, the hypothesis of thm:pencil-d-coverage.** The proof does not say why a simple two-edge-connected
   graph on at least 3 bodies is connected with every body of degree at least 2. It is easy (overview
   L1286–1289, lem:two-edge-connected-degree), but the chapter does not cite it. L264–265 only implies the
   containment by calling the lifted class "larger".
3. **L466–467, "(lem:case-I-realization-nonsimple is their case)".** I could not tell what "their case" means.
   Is it Katoh–Tanigawa's Lemma 6.2 as formalized for panel-hinge realizations of minimal graphs? What does
   the reader gain from the citation?
4. **L505–508, "The ranks of the two realizations are $D|V(G)|-\dim Z$ and $D|V(G)|-\dim Z'$".** For the
   contraction this needs $Z' = Z''\times(\text{screws at } w)$, so $\dim Z' = \dim Z'' + D$, where $Z''$ is
   the space of motions of the contraction on its own $|V(G)|-1$ bodies. I reconstructed this, but the text
   skips it.
5. **L413–416, lem:block-rank-cut cited for $c\in\{0,1\}$.** The overview states that lemma for a crossing edge
   (overview L474–480). The case $c=0$ is immediate, since the rows of the two sides lie in disjoint columns,
   but it is not the cited statement. Reconstructed.
6. **L481–483, lem:pencil-contraction-deficiency in dimension $d$.** The overview states it for
   $\operatorname{def}_3$ and $\operatorname{def}_2$ (overview L440–445). I re-derived it at general $d$
   directly: merging the parts of $u$ and $w$ lowers $|P|$ by 1 and $d_G(P)$ by at least $m\ge2$, which
   raises the value by at least $D-2>0$. Partitions with $u$ and $w$ together are exactly the partitions of
   $G/\{u,w\}$, with the same values. The step is fine, but nothing in the chapter or the overview states
   the lemma at general $d$.
7. **L204, lem:theorem-55-base.** Its content is not stated anywhere I could see. The fact used,
   $S(u)-S(v)\in KC_1\cap KC_2=0$, is immediate, so this is a dangling citation rather than a gap.

---

## 4. Things I believe are false or misstated

None of these is a mathematical error in a result.

1. **L181 and L566, "$S(x)-S(y)$ in the span of the hinge" / "lies in the span of its hinge".** This is a type
   slip. The hinge is a subspace of $K^{d+1}$ (prev. L47–48), and $S(x)-S(y)$ lives in
   $\bigwedge^{d-1}K^{d+1}$. The intended condition is "a multiple of the extensor $C_e$", which L199 writes
   correctly ($S(u)-S(v)\in KC_1$). Suggested wording: "in the span of the extensor of the hinge".
2. **L57 against L19–20.** "the four constructions" against "Three of the four are explicit constructions",
   as in 1.2. The count is right only if "the four constructions" means two bodies, cut edge, parallel edges
   and loop, which the chapter never says.
3. **L268–272, the two-edge-connected example is underspecified.** "Two cycles of length five, joined by one
   edge and by a chain with five interior bodies" does not say where the chain attaches.
   - If either end of the chain is at an end of the joining edge, that body is a cut vertex. The cut-vertex
     row comes before the chain rows (overview L2295–2297), so the induction does not remove the chain.
   - In that placement the sides of the cut vertex are two-edge-connected, so no bridge appears at this step.
   - The claim holds when both ends of the chain avoid the ends of the joining edge.

   Check (exact rank over a large prime field, random hinges; bodies $c_0$–$c_9$ on the two cycles, joining
   edge $c_0c_5$):
   - Chain from $c_2$ to $c_7$: no cut vertex; generic body-hinge rank gives $\operatorname{def}_2=8$,
     $\operatorname{def}_3=1$, $\operatorname{def}_4=0$. Every set $X$ of at least 2 bodies has
     $3(|X|-1)-2e(X)\ge1$ (all $2^{15}$ subsets enumerated), so there is no planar-rigid set. Deleting the
     chain's interior leaves the bridge $c_0c_5$.
   - Chain from $c_0$ to $c_7$: $c_0$ is a cut vertex.
4. **L451–452, "of $G$ itself, only the two edges are assumed".** The lemma also assumes $|V(G)|\ge3$ (L456),
   which the proof uses at L478 to make $H$ *proper*.
5. **L155–157, "Base case (2) is the hypothesis of rthm:pencil-theorem-reduction".** Not literally. That
   hypothesis is at $d=3$ with distinct points; base case (2) here is in dimension $d$ with independent
   normals. They agree at $d=3$ only through the polarity, which L292–295 does state. "is, at $d=3$ and up
   to polarity, the hypothesis of…" would be accurate.
6. **L409–410, "contains the flats $\Pi^\perp$ of both".** For bodies of $V_2$ the flats are now
   $(g\Pi_w)^\perp$. This is notational only; the same holds for "normals $b$" in general.
7. **L234 and L425 against overview L66–68.** The chapter needs "a framework with nonzero hinges" for the bound
   rank ≤ deficiency rank, citing lem:relative-deficiency-rank-bound. The overview states the bound for
   "every body-hinge framework", citing lem:deficiency-rank-bound. Both are right under their own
   conventions, since the overview's hinges are lines and so nonzero. A reader sees two labels and two
   hypotheses for what looks like one fact.
8. **L465, "KT Lemma 6.2 [p. 673]".** The overview gives the same lemma as "pp. 673–674" (overview L3585). I
   cannot check KT from these files; I flag it only as an inconsistency between the two chapters.

**Checks made.** These were exact computations modulo $2^{61}-1$ with random data. The scripts are deleted.

- **Base case (1), L186–209 and L211–217.** I computed the ranks for $d=3,4,5$ and $m=0,1,2,3$ edges:
  $0$, $D-1$, $D$ and $D$, which equal the deficiency ranks stated at L165.
- **Transport lemma, L321.** I checked $hx\cdot gy=x\cdot y$ for $h=(g^{-1})^T$.
- **Reposition and cut lemmas, L350–425.** I ran the $g$ of L359–363 at $d=4,5,6$, on two sides each of two
  bodies joined by two edges, joined by one cut edge. Before the move $\dim(\Pi_u\cap\Pi_v)$ was 1 at $d=4$
  and 0 at $d=5,6$. After it, $b_u$ and $gb_v$ are independent and both lie in $\Pi_u\cap g\Pi_v$. The moved
  hinges $\Lambda_h(C_B)$ equal $C_{gB}$ up to a scalar. The total rank is $3D-1$, which is the deficiency
  rank: $\operatorname{def}=0+0+D-(D-1)=1$.
- **Parallel-edges lemma, L454–531.** I used a triangle $u,w,x$ with $uw$ doubled, at $d=4$. Realizing
  $G/\{u,w\}$ by base case (1) and extending as at L487–499 gives rank $20=2D$, the deficiency rank.
- **By hand.** I re-derived:
  - the deficiency formula across a cut, L417–419, together with the resulting additivity of deficiency
    ranks, L421–423;
  - $\operatorname{def}_d(G/\{u,w\})=\operatorname{def}_d(G)$;
  - $Z=\{S\in Z':S(w)=S(u)\}$ and $\dim Z=\dim Z'-D$, L510–523;
  - that $G/\{u,w\}$ is loopless, L627–631;
  - that $h$ maps $\Pi_v^\perp$ onto $(g\Pi_v)^\perp$, L335–337;
  - the case split in the proof of the induction theorem, L109–120: exhaustive and exclusive.

  All are correct.

---

## 5. What I would ask the authors

1. Does "the four constructions" (L57) mean two bodies, cut edge, parallel edges and loop? If so, could it
   say so, given L19–20?
2. In the example (L268–272), where do the ends of the chain attach? And in which dimension is "the step of
   the induction at it removes the chain" claimed? If in every $d$, which step applies at $d\ge4$?
3. What does "(lem:case-I-realization-nonsimple is their case)" (L467) refer to, and what is the reader meant
   to take from it?
4. Why do the bound at L234 and L425 (lem:relative-deficiency-rank-bound, with "nonzero hinges") and the
   overview's lem:deficiency-rank-bound differ? Are they the same statement?
5. Is the hypothesis $|V(G)|\ge3$ in the parallel-edges lemma needed for anything other than invoking the
   contraction lemma for a *proper* rigid subgraph? On two bodies the conclusion holds anyway.
6. In the parallel-edges proof, is $w$ a body of $G/\{u,w\}$ (an isolated one) or not? L480–481 and L505–506
   read differently.
7. In L43–55, could you say in one sentence that at $d=3$ the cut construction here is the polar of the
   overview's, while the other three constructions are the same in both forms?
8. Could base case (2) (L285–286) cite why a simple two-edge-connected graph on at least 3 bodies meets the
   hypothesis of thm:pencil-d-coverage (connected, every degree at least 2)?
9. Since this chapter works at general $d$, is lem:pencil-contraction-deficiency stated at general $d$
   somewhere? The overview gives it at $d=3$ and $d=2$.

---

## 6. Summary in my own words

The chapter proves the reduction behind claims (a) and (b) of the pencil realization theorem in every
dimension $d\ge3$, with $D=\binom{d+1}{2}$. A pencil realization in dimension $d$ gives each body a panel,
the hyperplane with normal $b_v$, and a 3-space $\Pi_v\ni b_v$. Every hinge at $v$ lies in the panel and
contains the $(d-3)$-flat $\Pi_v^\perp$. The *deficiency rank* is $D(|V|-1)-\operatorname{def}_d(G)$, which
is the largest possible rank. The final theorem (L586–593) says: over an infinite field, every multigraph
with at least one body has a pencil realization at the deficiency rank, and a simple one has such a
realization with linearly independent normals (distinct panels) at adjacent bodies.

- **Induction principle (L82–122).** Take a property $\mathcal P$. Suppose it holds in two base cases:
  multigraphs on at most two bodies, and simple two-edge-connected graphs on at least three bodies. Suppose
  also that it passes, for graphs on at least three bodies, from all smaller loopless multigraphs to $G$ in
  two steps: $G$ not two-edge-connected, and $G$ two-edge-connected but not simple. Then $\mathcal P$ holds
  for every loopless multigraph. The proof is strong induction on $|V(G)|$; exactly one of the four cases
  applies.
- **Base case (1) (L169–223).**
  - Give both bodies the same normal $b$ and the same $\Pi$. Two distinct 2-planes $B_1,B_2\subset\Pi$
    through $b$ give independent hinges $C_{B_i}$, the extensors of $B_i^\perp$.
  - Counting motions gives rank $0$ with no edge, $D-1$ with one edge, and $D$ with at least two edges (one
    edge gets $C_1$, the rest $C_2$, which forces $S(u)=S(v)$). These match deficiencies $0$ or $D$ (with no
    edge), $1$ and $0$.
  - For a simple graph with one edge, take independent normals in a common $\Pi$ and the hinge
    $C_{\mathrm{span}(b_u,b_v)}$.
- **Base case (2) (L277–298).** This is quoted from the later chapters: the general lifted picture of a
  simple connected graph with every degree at least 2 has the deficiency rank. Over an infinite field one
  lifted picture over an admissible picture attains it. Read with the lifted points as normals, it is a
  pencil realization with independent normals at adjacent bodies. The surrounding text explains why the
  lifted induction needs a class wider than the two-edge-connected graphs: deleting a chain can leave a
  bridge.
- **Moving a realization (L317–348).** Apply $g$ to the normals and to the $\Pi_v$, and the inverse transpose
  $h$ to the hinge vectors. Orthogonality relations, nonzero hinges and independence of normals are all
  preserved. The rank is preserved because $\Lambda_h$ is an invertible map of the screw space.
- **Repositioning (L350–378).** Pick $c\in\Pi_u$ independent of $b_u$ and $c'\in\Pi_v$ independent of $b_v$,
  and take $g$ with $gb_v=c$ and $gc'=b_u$. Then $b_u$ and $gb_v$ are independent and span a 2-plane inside
  $\Pi_u\cap g\Pi_v$, which defines a hinge for the cut edge.
- **Cut (L380–438).** Realize the two sides. If one edge crosses, move side 2 by $g$ and give the edge the
  hinge $C_{\mathrm{span}(b_u,gb_v)}$. For the lower bound: rank ≥ rank of side 1 + rank of side 2 +
  $(D-1)c$, and the deficiency splits as $\operatorname{def}_d(G)=\operatorname{def}_d(G_1)+\operatorname{def}_d(G_2)+D-(D-1)c$.
  Together these give rank ≥ deficiency rank; the general bound gives equality. Independence of normals is
  preserved.
- **Parallel edges (L454–538).**
  - $H=G[\{u,w\}]$ has deficiency 0, because its two-part partition has negative value. So contracting $H$
    preserves $\operatorname{def}_d$.
  - Realize $G/\{u,w\}$, give $w$ the data of $u$, give $e$ the hinge $C_{B_1}$ and the other edges of $H$
    the hinge $C_{B_2}$.
  - Then $Z=\{S\in Z':S(u)=S(w)\}$, so the rank rises by exactly $D$, which matches the deficiency rank.
- **Loops (L553–578).** Give each loop a hinge $C_B$ with $B\subset\Pi_v$ containing $b_v$. Its constraint is
  vacuous and loops never cross a partition, so neither the rank nor the deficiency changes.
- **Theorem (L586–645).** Apply the induction principle to "has a pencil realization at the deficiency rank,
  and one with independent normals if simple". Check each case with its lemma: the sides of a cut are smaller
  and loopless (and simple if $G$ is), and $G/\{u,w\}$ is smaller and loopless. Then add the loops. At $d=3$
  the polarity lemma turns the result into claims (a) and (b) in both forms.
