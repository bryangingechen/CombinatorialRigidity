# Cold read A: `pencil.tex`, `main-component.tex`, `pencil-d.tex`

Reader persona: a rigidity theorist who knows body-hinge and panel-hinge
frameworks, Tay--Whiteley, the deficiency counts and the statement of the
molecular conjecture, but has not studied Katoh--Tanigawa's proof and has
seen no other chapter of the document. Nothing outside the three files was
opened. Places are `file:line` in the reader copies.

## What I actually read

- `pencil.tex` (1,074 lines): all of it, in order.
- `main-component.tex` (4,500 lines): lines 1--2402 with care; 2403--3299
  (the short ear steps) skimmed, statements and step headings only;
  3301--3984 (sparse counts, coverage) with care; 3986--4500
  (nondegeneracy) skimmed.
- `pencil-d.tex` (6,021 lines): 1--1380 read, proofs of the "agrees at
  $d = 3$" lemmas skipped; 1382--1884 skipped after the section intro;
  1885--2190 read; **sequential reading stopped at about `pencil-d.tex:2190`**.
  After that I jumped: section intro at 3163--3206, the coverage
  3649--3830 (read fully), the reduction 3832--4282 (read fully), then only
  the intros and the main definitions of the last three sections (4284--4362,
  4546--4610, 4727--4775, 5027--5053) and the closing statements 5935--6021.

So roughly 60% of the text was read and perhaps 35% was checked line by
line. Parts A and B (at $d = 3$) I can reconstruct. Part C and the
$d \ge 4$ ear steps I know only at the level of their summaries.

## 1. The theorem, in my own words

**What I believe is proved.** Let $K$ be an infinite field, $d \ge 3$,
$D = \binom{d+1}{2}$, and let $G$ be a finite multigraph with at least one
vertex ("body"). Write $\operatorname{def}_d(G) = \max_P\,[D(|P|-1) - (D-1)\,d_G(P)]$
over partitions $P$ of $V(G)$, $d_G(P)$ the number of edges between
different parts (the Katoh--Tanigawa deficiency of $\tilde G$).

1. $G$ has a **pencil realization** in dimension $d$ whose rigidity matrix
   has rank $D(|V(G)|-1) - \operatorname{def}_d(G)$, the largest rank any
   body-hinge realization can have. A pencil realization gives each body a
   hyperplane (its panel) and each edge a nonzero $(d-2)$-extensor (its
   hinge) lying in the panels of both ends, and in addition gives each body a
   $(d-3)$-flat of its panel that every hinge at the body contains. At $d = 3$:
   the hinges at each body are lines in one plane through one point.
2. If $G$ is simple, the realization can be taken **adjacent-distinct**. In
   the form I found clearest (`pencil-d.tex:61-72`, `169-188`): there is a
   genuine panel-hinge framework, adjacent panels distinct, each hinge the
   intersection of its two panels, at the deficiency rank, such that at every
   body $v$ the normals of the panels of $v$ and of all its neighbours span
   only a three-dimensional space. At $d = 3$: on every panel the hinges are
   concurrent.
3. If $G$ is simple and has at least one **nondegenerate** pencil
   realization (adjacent data distinct; independent normals around each
   vertex of degree $\ge 3$; independent points around each vertex of degree
   $\le 2$), then it has a nondegenerate one at the deficiency rank.

The case $d = 3$ is `thm:pencil-realization-theorem` (`pencil.tex:1054`);
the general case is `cor:pencil-d-conditioned-pair` (`pencil-d.tex:6005`).

**How far I had to read.** A rough statement is at `pencil.tex:10-16`. I
could not state it precisely until much later:

- The deficiency is never defined in the three files. The first formula is
  in passing at `main-component.tex:1068` (for $d = 2$), then
  `main-component.tex:3349` and `pencil-d.tex:561`. Until then
  "$\operatorname{def}(\tilde G)$" was a symbol I filled in from memory of KT.
- "Hinge-coplanar panel realization" is defined in another chapter
  (`pencil.tex:427` cites it). I guessed its meaning from
  `pencil.tex:388-394` and `671-676`.
- The plain-geometry reading of claim 2 (a panel-hinge framework whose
  hinges on each panel are concurrent) is only reachable from the polar
  paragraph at `pencil-d.tex:61-72`. Chapter 1 states everything in the dual
  form (distinct points, possibly equal panels) and never says this.

**Still unsure of.**

- Whether my formula for the deficiency and for $\tilde G$ is the document's.
- What "spanning multigraph" (`pencil.tex:10`) and "every multigraph on the
  whole ambient body set" (`pencil.tex:1056`) mean. I read both as artefacts
  of the formalization and ignored them.
- The exact definition of nondegeneracy in dimension $d$: I read
  `pencil-d.tex:4310-4329` once and did not check it against the $d = 3$
  definition.
- Whether "pencil realization" in claim 1 for a non-simple $G$ is a
  framework anyone would call a panel-hinge framework: adjacent panels may
  coincide (they must, for two bodies joined by two edges,
  `pencil.tex:967-969`).
- What claim 3 is for. The text motivates it only as an analogue of KT's
  "nonparallel" (`pencil.tex:893-900`).

## 2. The proof, in my own words

Three parts, A and C both resting on B.

**Part A, the reduction** (`pencil.tex:806-828`, `pencil-d.tex:3832-4282`).
Understood fully. Induction on $(|V|, |E|)$ over all multigraphs, not just
KT's minimal ones, because one cannot add an edge to a pencil realization
for free: a new hinge through both ends' points exists only if each point
lies in the other's panel (`lem:two-pencil-extension-iff`). Cases: a loop
(add any hinge of the pencil, rank and deficiency unchanged); at most two
bodies (by hand); a cut edge (realize the sides, move one side by a
projective map so that the cross-incidences hold, rank and deficiency add);
parallel edges (contract the two-vertex rigid subgraph as in KT Lemma 6.2,
give the two edges two different lines of one pencil); simple and
2-edge-connected on $\ge 3$ bodies (Part B applied to the whole graph, no
induction hypothesis).

**Part B, the main-component induction** (`main-component.tex`, then
`pencil-d.tex:988-3830`). Understood at $d = 3$ in outline and in most
details; at $d \ge 4$ only in outline.

*Setting.* Put each vertex at a point $q_v$ of the plane, lift it to
$p_v = (x_v, y_v, z_v, 1)$, take $p_v$ as concurrency point and
$p_u \vee p_v$ as hinge. This is a pencil realization exactly when each
closed neighbourhood is coplanar, which is linear in the heights: $z$ lies
in the lifting space $L(q)$, the space of scenes over the picture for the
incidence structure whose faces are the closed neighbourhoods. $L(q)$
contains the three-dimensional space of globally affine heights, which do
not change the rank. Claim to prove, for $G$ simple, connected, of minimum
degree $\ge 2$: for general $q$ and general $z \in L(q)$ the rank is the
deficiency rank ("the general configuration attains"). By semicontinuity
one witness over a picture with $\dim L(q)$ minimal suffices
(`lem:pencil-x0-one-witness`).

*Two inputs with no induction.*
(i) The flat configuration $z = 0$ has rank $6|V| - 3 - \dim L(q)$: its
motions split into three "in-plane" dimensions and the families of affine
functions $(h_v)$ with $h_u - h_v$ vanishing at $q_u, q_v$ on each edge,
which is $L(q)$ again.
(ii) $\dim L(q) = 3 + \operatorname{def}_2(G)$ for general $q$: lower bound
by a partition count, upper bound from the $d = 2$ case of KT Theorem 5.6
(over $\mathbb{R}$ this is Jackson--Jordán's pin-collinear theorem).
So the flat configuration misses the target by exactly
$\operatorname{def}_2(G) - \operatorname{def}_3(G)$, and when the two
deficiencies agree we are done. This was the moment the proof made sense
to me: the heights exist to recover that gap.

*Steps, each from zero, one or two graphs with fewer vertices.* All have the
same shape: choose a general picture, find a height in $L_G(q)$ meeting two
Zariski-open conditions, then a rank-addition lemma plus a deficiency count.

- Cut vertex; chain of bridges: heights of each side extend, ranks and
  deficiencies add.
- Cycle; open ear with $\ge 5$ interior vertices: the ear rank formula
  $\operatorname{rank} G = \operatorname{rank} G[V_1] + 5(k+1) + \dim(\rho + \Lambda) - 6$,
  and six ear hinges made independent by an explicit hexagon.
- Open ear with 3 or 4 interior vertices: compare with the graph with $x_2$
  split off, then re-insert $x_2$ on a line through a neighbour's point to
  gain one dimension of $\rho + \Lambda$. I followed the plan
  (`main-component.tex:2426-2443`) but did not check the proofs.
- Open ear with 1 or 2 interior vertices, ends non-adjacent, under a
  condition on merged planar deficiencies: skimmed. My understanding (partly
  a guess): the deficiency condition makes "$p_b$ on the plane of $a$" and
  "$p_a$ on the plane of $b$" independent conditions, so generically both
  fail, the two end planes meet in a line, and $x_1$ is placed on it.
- Contraction of a proper vertex set $W$ that is rigid at $d = 3$ and
  "additive" ($\operatorname{def}_2(G[W]) + \operatorname{def}_2(G/W) \le \operatorname{def}_2(G)$):
  KT's Lemma 6.3 on configurations. Shrink $W$ to a point along a curve
  $q(t)$, rescale the heights on $W$ by $1/t$, show the solution space of
  the rescaled system does not jump at $t = 0$ (additivity is exactly what
  makes the dimension count close), pick a solution at $t = 0$ that is good
  for both $G[W]$ and $G/W$, and move to small $t \ne 0$. I checked this
  argument with pencil and paper and believe it.

*Coverage* (`main-component.tex:3539-3984`, table at 3573). Test in order:
not 2-edge-connected; cut vertex; cycle; equal deficiencies; a planar-rigid
set (contract a maximal one). If all fail, $G$ is 2-connected and sparse
($2G$ is $(3,4)$-sparse), has at least four vertices of degree two, and they
lie on chains. A "usable" chain gives an ear step; if none is usable, a
count produces an additive core (`thm:pencil-x0-theorem-s`). I followed the
table completely and the proof of the last row about half: it leans on three
lemmas that live in `pencil-d.tex`.

*Dimension $d \ge 4$.* Same picture in the plane, $d - 2$ heights each in
$L(q)$. First five cases as before. Then, if
$\operatorname{def}_3 = \operatorname{def}_d$, append zero heights to the
$d = 3$ result. Otherwise an edge count along chains
(`lem:pencil-d-chain-count`) shows that short chains force a core, so only
ear steps with $k \ge 3$ (at $d = 4$) or $k \ge 4$ ($d \ge 5$) are needed.
Those ear steps (`pencil-d.tex:2070-3648`, about 1,600 lines) I did not read.

**Part C, the generic conjunct** (`pencil-d.tex:4284-6001`). Only from
summaries. The configurations of B are useless here when there is a
planar-rigid set: over a general picture the panels of all its vertices
coincide ($K_{2,3}$: `main-component.tex:4039-4108`). So: a separate
induction on $|V|$ over simple nondegeneracy-feasible graphs; a polynomial
parametrization of all nondegenerate realizations at $d = 3$; "lifts" to
dimension $d$ by $d - 3$ extra coordinates; easy cases (small, disconnected,
cut edge, degree one, pendant triangle); with no planar-rigid set use B;
otherwise remove a degree-two vertex $x$ of a minimal planar-rigid set whose
neighbours have degree $\ge 3$ and put it back on the line where the
neighbours' panels meet. Why this extension keeps the rank, and what
"the rest of $W_0$ lifts only trivially" buys, I cannot say.

## 3. Where I lost the thread

In reading order.

1. `pencil.tex:1-47`. Eleven `\cref`s to other chapters in the first 20
   lines; "hinge-coplanar model", "deficiency rank", "conditioned pair",
   "nonparallel" before any definition. Readable only because I know the area.
2. `pencil.tex:49-383`, the road map: 335 lines before the first
   definition. Fine to line 157. From **159 I was reading words**: "standing
   hypotheses", "lifting space", "main picture", "additive core", "chain",
   "usable", "$k \ge 5$" with $k$ never introduced (`182`), $D$ never
   introduced (`302`). **Skimmed 179-246 and all of the "six observations"
   298-383.** I returned to the road map after finishing
   `main-component.tex`, and then it was an accurate and useful summary. It
   is a summary for someone who has read the proof, placed where it is read
   by someone who has not.
3. `pencil.tex:448-666`, polarity and cycles: announced as unused
   (`42-47`), so skipped on the main pass. The cycle proof (`624-646`) is
   index bookkeeping.
4. `pencil.tex:725-734`: the proof of an obvious converse is routed through
   "the converse of the point-pair proportionality of
   `lem:case-III-claim612-line-in-panel-union`". Lost, did not matter.
5. `pencil.tex:765-780`, $K_4$ and its 4-cycle: the claim "rank 14 plus the
   span of its four hinges" is unsupported at that point (it is the ear rank
   formula of `main-component.tex:2318`). More important, the paragraph
   shows that no deficiency-rank realization of the 4-cycle extends to
   $K_4$, and leaves the reader wondering how $K_4$ is realized at all. I
   had to work out for myself that the flat configuration (four coplanar
   points, all panels equal) has rank 18 while its 4-cycle has rank 17.
6. `pencil.tex:993-1011`: conditioned pair "at $d$" with a note that the
   realizations stay at $k = 2$ and "the formalization calls $d$ $n$".
   Three letters for one thing; here $k$ is a grade, in the road map it was
   a number of interior vertices.
7. `pencil.tex:1054-1074`: the main theorem's proof is two forward
   references to the last page of chapter 3. At the end of chapter 1 nothing
   has been proved toward it.
8. `main-component.tex:23-101`: thirteen bullets of notation, including
   $(\star)$, $\rho$, $\Lambda$ and "flat coordinates", before any
   definition. Skipped; it worked later as a glossary.
9. `main-component.tex:346-367`: the rank of a configuration is defined via
   the panel-hinge framework "whose panel normal at each body $v$ is $p_v$",
   i.e. the polar. Re-read twice. From here on "point" and "normal" swap
   meanings depending on the paragraph.
10. `main-component.tex:1103-1122`: the flat rank at $d = 3$ is proved by
    citing the theorem in every dimension, 5,000 lines ahead, and mentions
    $W'$, $\pi$ and $\bigwedge^2\pi$ before any of them is defined
    (`2207`, `pencil-d.tex:1179`). I took it on trust from the idea paragraph
    at `901-923`.
11. `main-component.tex:1780-1812`, the rescaled lifting system: slowed to
    a crawl; the weights are stated before their meaning. Recovered with the
    paragraph at `1793-1812` and a hand check.
12. **`main-component.tex:2426`: started skimming for real.** The plan of
    the 3- and 4-vertex ear steps is 18 dense lines, then five lemmas of
    line geometry, then "ear data", then proofs in which the configuration is
    chosen in "two stages" and "a general ear datum twice". Proofs
    `2714-2900` read as headings only. Lean identifiers in the running proof
    (`2721`, `2745`, `2788`, `2844`, `2872`, `2876`, `2882`) did not help.
13. `main-component.tex:2936-3299`: skimmed. In
    `lem:pencil-insertion-two` the sentence "and of $p_a \vee u_0$ for the
    same curve with the two planes exchanged" (`3227-3229`) lost me.
14. `main-component.tex:3899-3952`, proof of the last row of the coverage:
    half-followed. Three of its lemmas are in `pencil-d.tex`
    (`lem:pencil-d-maximal-rigid-core`, `-chain-core`,
    `-core-positive-deficiency`), so the $d = 3$ chapter does not close.
15. `main-component.tex:4110-4244`: a 135-line remark about "a more general
    fact, which no proof uses". Skipped after its first paragraph.
16. `pencil-d.tex:98-130`: a third convention. Now $b_v$ is called the
    normal, $\Pi_v$ is a three-dimensional subspace containing it, and the
    hinge passes through $\Pi_v^\perp$. Correct, but I needed
    `lem:pencil-d-agrees-three` to connect it to chapter 1.
17. `pencil-d.tex:763-781`: a theorem for $\operatorname{def}_2(G) \le 3$
    that the later coverage supersedes. I do not know why it is there.
18. `pencil-d.tex:1382`: skipped the cut/bridge/contraction sections in
    every dimension (500 lines announced as the $d = 3$ proofs with $D$ for 6).
19. **`pencil-d.tex:2190`: stopped reading in order.** The intro to the
    ear steps in every dimension introduces annihilators, radicals of forms
    and "moving points along lines to first order", for a 1,100-line section
    whose main results are a step "with four or more interior bodies" and one
    "with three, in dimensions four to six". After 9,000 lines I had no
    stamina for a third version of the hardest step.
20. `pencil-d.tex:4284-5934`, Part C: intros only. A real reader who cares
    about claim 3 would start fresh here; one who does not would stop.

## 4. Terms used before, or without, definition

"Standard" = standard in rigidity theory; "KT" = Katoh--Tanigawa's usage;
"own" = this text's coinage.

| Term or symbol | First use | Defined | Kind |
|---|---|---|---|
| hinge-coplanar model / realization | `pencil.tex:5` | never (other chapter) | own |
| $\operatorname{def}(\tilde G)$, $\tilde G$ | `pencil.tex:12` | never; formula in passing `main-component.tex:1068` | KT |
| deficiency rank | `pencil.tex:13` | `pencil.tex:793` | own name for KT's bound |
| spanning multigraph | `pencil.tex:10` | never | unclear |
| nondegenerate, nondegeneracy-feasible | `pencil.tex:15`, `58` | `pencil.tex:908` | own |
| conditioned pair | `pencil.tex:34` | `pencil.tex:993` | own |
| adjacent-distinct | `pencil.tex:57` | `pencil.tex:971` | own |
| minimal $k$-dof-graph | `pencil.tex:65` | never | KT |
| scene, incidence structure, picture | `pencil.tex:79` | `main-component.tex:183-207` | standard (scene analysis) |
| lifting space $L(q)$ | `pencil.tex:83` | `main-component.tex:248` | own name |
| pin-collinear | `pencil.tex:91` | `main-component.tex:1059`, `1188` | Jackson--Jordán |
| cross-incidences | `pencil.tex:141` | `pencil.tex:684` | own |
| standing hypotheses | `pencil.tex:168` | there, in passing; `main-component.tex:1474` | own |
| "attains", "has its target" | `pencil.tex:167` (implicit), `354` | `main-component.tex:33-42`, `346` | own |
| open ear, interior bodies, $k$ | `pencil.tex:182` | `main-component.tex:2078` | standard, but $k$ unintroduced |
| planar-rigid, planar deficiency $\operatorname{def}_2$ | `pencil.tex:186` | there | own |
| additive core | `pencil.tex:188` | there, tersely; `main-component.tex:61-70` | own |
| chain; usable chain | `pencil.tex:192`; `main-component.tex:2930` | `main-component.tex:3714`; `3813` | own |
| structural coverage | `pencil.tex:193` | `main-component.tex:77-81` | own |
| main picture | `pencil.tex:210` | there; `main-component.tex:607` | own |
| splitting off | `pencil.tex:224` | never (other chapter) | KT, standard |
| sparse | `pencil.tex:235` | there | standard idea, own normalization |
| pencil hub | `pencil.tex:260` | there; `pencil.tex:910` | own |
| pendant triangle | `pencil.tex:254` | `main-component.tex:4009` | own |
| $D$ | `pencil.tex:302` | `pencil.tex:967` ("$D = 6$"), `1008` | KT |
| flat split | `pencil.tex:316` | `pencil-d.tex:1189` | own |
| panel-support extensor $C(v_0, v_1)$ | `pencil.tex:469` | never (other chapter) | own |
| contragredient | `pencil.tex:855` | there | standard |
| closed (hub-)neighbourhood | `pencil.tex:557` | `pencil.tex:911-914` | standard / own |
| "pins", `fmlnote` | `pencil.tex:924` | never | formalization jargon |
| ambient body set, edge labels | `pencil.tex:1056`; `main-component.tex:284`, `412` | never | formalization jargon |
| main component, $X_0$ | `pencil.tex:1043` | `main-component.tex:623` | own |
| merged deficiency $\operatorname{def}(G; a, b)$ | `main-component.tex:16` | gloss at `2946` | own |
| value, singleton value $s_D$, $s$ | `main-component.tex:71` | there; `3308-3316` | own |
| relative screws $\rho$ | `main-component.tex:85` | gloss at `2097` | KT-style |
| $(\star)$ | `main-component.tex:87` | `2414` | own |
| flat coordinates $(\sigma, \tau)$ | `main-component.tex:98` | `2207`, `2462` | own |
| tight set | `main-component.tex:3332` | there | standard idea |
| ear data, base data | `main-component.tex:2451` | `2642` | own |
| star of a point | `main-component.tex:2515` | there | own |
| core in dimension $d$ | `main-component.tex:3900` | `pencil-d.tex:893` | own |
| lift, lift space, trivial lift | `pencil.tex:119`, `251` | `pencil-d.tex:4727` | own |
| complement isomorphism $*$ | `pencil-d.tex:425` | never (other chapter) | own |

**Overloaded symbols.** These cost me more than the missing definitions.

- $q$: a concurrency point in $K^4$ (`pencil.tex:399`, `430`), then a
  planar picture $V \to K^2$ (from `pencil.tex:160`).
- "point" and "normal": $n_v$ normal and $q_v$ point in chapter 1; in
  chapter 2 the "panel normals" of the rank are the points $p_v$ and $n_v$ is
  the "plane normal"; in chapter 3 $b_v$ is "the normal", also called "the
  point".
- $k$: grade of extensors ($d = k + 1$) and number of interior ear vertices.
- $\rho$: relative screws, and a restriction map in the contraction
  (`main-component.tex:94`, `1833`).
- $W$: contracted vertex set; the span $\rho + {}$hinges in the ear steps
  (`2426`); span of height classes (`pencil.tex:333`); $W'$, $W_\Pi$ (`2211`).
- $D$: screw dimension; the polynomial of `lem:pencil-polynomial-section`;
  a linear map (`3057`).
- $\sigma$: index set (`746`), flat coordinate, map of affine heights
  (`pencil-d.tex:326`), a scalar (`main-component.tex:3216`), a segment
  (`pencil-d.tex:1953`).
- $P$: partition, polynomial, the framework $P_q$, a property.
- $h$: affine functions $h_v$; contragredient; hubs $h_1, h_2, h_3$ (`4189`).
- $s$: singleton value; ear datum; a picture (`4135`); a scalar.
- $L$: lifting space; a generic linear space; lengths $L_j$.
- "core": the contracted set, explicitly not the 2-core (`main-component.tex:67`).
- "generic": defined to mean "nondegenerate at the deficiency rank"
  (`pencil.tex:950-959`), against the reader's instinct.

## 5. Steps I could not reconstruct

1. `pencil.tex:769`: "A pencil realization of the 4-cycle has rank 14 plus
   the dimension of the span of its four hinges." True by the cycle count at
   `main-component.tex:2318`, but not derivable where it stands.
2. `main-component.tex:1276-1291` (`lem:pencil-jj-chart`): rests on
   KT Theorem 5.6 at $d = 2$ over an arbitrary infinite field
   (`thm:theorem-55-6-rows`, another chapter). I cannot tell whether KT's
   own argument covers $d = 2$, or an arbitrary field, or whether this is
   the document's extension. Everything in Part B hangs on this equality.
3. `main-component.tex:1103-1122`: the flat rank; the actual proof is in
   chapter 3 and uses the embedding rank lemma `lem:screw-embedding-rank`. I
   believe it from the heuristic.
4. The external rank lemmas: `lem:block-rank-ear`, `lem:block-rank-two-cut`,
   `lem:block-rank-contract`, `lem:block-rank-cut-vertex`,
   `lem:deficiency-ear`, `lem:splitoff-deficiency-reuse`,
   `lem:splitoff-deficiency-merged`, `lem:relative-deficiency-rank-bound`,
   `lem:separated-partition-value`. Statements are paraphrased well enough to
   use; none can be checked. The ear formula in particular
   (`main-component.tex:2101-2112`) carries four steps.
5. `main-component.tex:2833-2876`: the case split on $\rho$ in the
   three-vertex ear. I see what is claimed, not why a general ear datum can
   satisfy $\langle c, y_1 \vee y_3\rangle \ne 0$ together with the other
   open conditions (they live on different parameter spaces at that point).
6. `main-component.tex:3216-3230`: the choice of $u$ and $\sigma$ in
   `lem:pencil-insertion-two`.
7. `main-component.tex:3922-3934`: "A rigid set gives a core": why a
   degree-two $x$ has at most one neighbour in every rigid set avoiding it. I
   followed the two sub-cases without seeing that they are exhaustive.
8. `lem:deficiency-singleton-bound` (`main-component.tex:3380-3389`): the
   proof is three sentences on an external splitting lemma, with an induction
   whose order (second statement first) I had to untangle.
9. Everything in `pencil-d.tex:2190-3648` and `4365-5934`: not attempted.
   In particular I cannot reconstruct why the three-vertex ear step holds
   only "in dimensions four to six", or the key lemma of Part C
   (`lem:pencil-d-ear-free`).

## 6. What helped

- `pencil.tex:1022-1040`: the six-sentence description of lifting a planar
  picture. This is the idea of the whole proof and it is clear. It should be
  on page one.
- `pencil.tex:671-684` and `736-750`: why adding an edge is not free for
  pencils, and what that forces. Good motivation for departing from KT.
- `pencil.tex:961-969`, `983-991`: the two-bodies-two-edges and $K_4$
  examples showing that neither hypothesis of claim 3 can be dropped.
- `main-component.tex:164-207`: the scene-analysis framing, with exact
  pointers to Whiteley and Sugihara. For a reader from rigidity theory this
  buys instant orientation.
- `main-component.tex:792-846`, the theta-graph example: by far the most
  useful passage. Numbers, a picture one can draw, the "fold", flat rank 29
  against target 30. I would have liked it 700 lines earlier and with a figure.
- `main-component.tex:901-923`: the idea of the flat rank.
- `main-component.tex:1415-1456`: "the picture, the height, the count".
  After this every step had a shape I could hang details on.
- `main-component.tex:1670-1737`: the prose plan of the contraction step
  before its lemmas. Long, but it let me check the proof.
- `main-component.tex:3324-3352`: sparsity as absence of planar-rigid sets,
  and the identity $v_3(P) = 2v_2(P) - d_G(P)$. Short lemmas after it, each
  checkable in a minute.
- `main-component.tex:3573-3618`: the table of cases. The single most
  efficient object in 11,600 lines.
- `main-component.tex:4060-4108`: $K_{2,3}$, explaining why Part C exists.
- `pencil-d.tex:61-72`: the polar description; the first place I understood
  the theorem geometrically in every dimension.
- `pencil-d.tex:1888-1908` and `3791-3811`: plain statements of where the
  dimension enters and why the short-chain steps are not extended.
- The constant, precise comparison with KT (which lemma plays which role)
  and the candour about what is new (`pencil.tex:128-136`).

## 7. What I would ask the authors

1. What is the theorem for? Is the pencil class a known open question (a
   strengthening of the molecular conjecture someone asked for), a model of
   planar atoms, or a by-product? Chapter 1 never says why coplanar and
   concurrent is worth 200 pages.
2. Is the $d = 2$ case of KT Theorem 5.6 over every infinite field proved
   in your earlier chapters, and by KT's argument? Is there no circularity
   with the present chapters?
3. For simple $G$, is the clean statement "a panel-hinge framework with
   adjacent panels distinct in which the hinges on each panel form a pencil"
   correct? If so, why is chapter 1 written in the dual form with points
   distinct and panels possibly equal?
4. For non-simple $G$ the panels of parallel-edge neighbours must coincide.
   Do you regard that as a panel-hinge realization? What does the theorem
   say to someone who insists on distinct adjacent panels?
5. Why is claim 3 wanted, and why exactly these three nondegeneracy
   conditions? Is there a characterization of nondegeneracy-feasible graphs,
   or only the two necessary conditions of `lem:pencil-feasible-hub-conditions`?
6. In the $K_4$ discussion (`pencil.tex:765-780`), can you say outright
   that $K_4$ is realized by the flat configuration and that its 4-cycle then
   has rank 17?
7. The proof needs neither induction on $d$ nor, apparently, the $d = 3$
   short-ear steps in higher dimension. Is the $d = 3$ case genuinely the
   hardest? Would a reader lose anything by reading only $d = 3$?
8. Why is the three-vertex ear step in dimension $d$ restricted to
   $4 \le d \le 6$, when only $d = 4$ is used?
9. `thm:pencil-d-deficiency-two-le-three`: is it used anywhere?
10. Is there an example where the additive-core contraction is really
    needed, i.e. a graph that reaches the last row of the table? The text
    gives one in a remark (`main-component.tex:2931-2933`, theta with paths
    1, 3, 3); walking it through the last row would help.
11. Over a finite field the definition of "attains" is vacuous
    (`main-component.tex:382-385`). Do you expect the theorem to fail there?
12. Could the main-component statement be phrased without "general
    configuration attains", e.g. "there exist a picture and heights with..."?
    The quantifier structure of `def:pencil-x0-attains` is needed for the
    induction but is heavy as a headline.

## 8. Overall

Would a rigidity theorist get through this? **Not as it stands.** The
mathematics I checked is careful and I found no error. The local writing is
plain and the comparisons with KT, Whiteley and Jackson--Jordán are exact.
But the text is organized for a reader who already holds the proof (or for a
formalization, whose structure it mirrors), and it is about 11,600 lines
with no figure. A motivated specialist will understand the theorem and the
idea of Part B from `pencil.tex:1013-1052` plus `main-component.tex:152-1634`,
will take the ear steps on trust, and will stop somewhere in
`pencil-d.tex`. I stopped reading in order at `pencil-d.tex:2190` and never
read Part C.

The changes that would help most:

1. **State the theorem on page one, self-contained, in geometric
   language.** Define the deficiency, $D$, and a pencil realization in a few
   lines; give the $d = 3$ statement first; say what is new against KT and
   why anyone wants it. Give the simple-graph form as "a panel-hinge
   framework whose hinges on each panel are concurrent". Remove "spanning"
   and "ambient body set" from the statement.
2. **Move and shrink the road map.** Keep one page up front: the three
   parts, the lifting idea (`pencil.tex:1022-1040`), the gap
   $\operatorname{def}_2 - \operatorname{def}_3$, and the table of cases.
   Put the present 335-line road map, especially the "six observations",
   after the $d = 3$ proof, where it works well as a summary. Lead with the
   theta example and a figure of the fold.
3. **Fix the conventions once.** One table: point, panel, normal, polar,
   and which of $q, p, n, b, \Pi$ is which in each chapter; then do not call
   $p_v$ a "panel normal". Free $q$, $k$, $\rho$, $W$, $D$, $\sigma$ from
   double duty.
4. **Reorder so each chapter closes.** Part A is easy and complete in
   itself: prove it in chapter 1 instead of 9,000 lines later. Make the
   $d = 3$ chapter self-contained (flat split and the three core lemmas are
   currently in `pencil-d.tex`). Then write the general-$d$ chapter as a
   list of differences, not a restatement: about half of
   `pencil-d.tex:1-1880` repeats chapter 2 with "in every dimension"
   appended.
5. **Separate the mathematics from the formalization and from the
   asides.** Lean identifiers inside proofs, "pins", notes on edge labels and
   ambient sets, and the lemmas about relabelling edges belong in an appendix
   or margin. So do the results declared unused: the polarity and cycle
   sections of chapter 1, the closed ear, `rem:pencil-jj-count`,
   `rem:pencil-x0-flatness` (135 lines), `thm:pencil-d-deficiency-two-le-three`.
   Add figures: the lifted picture, an ear with $x_2$ re-inserted, the
   contraction curve, $K_{2,3}$.
