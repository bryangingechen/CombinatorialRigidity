# Objects that act, in `pencil-theorem.tex` (Phase 45d, item 20, 2026-12-17)

The sentences of the overview, `blueprint/src/chapter/pencil-theorem.tex`, in which a
mathematical object acted, each rewritten by `blueprint/AUTHORING.md` principle A, *Objects do
not act*, and re-derived from its mathematics: what the hypothesis is, which lemma gives what.
The pattern is `pencil-reduction.tex` and the overview's "The reduction", which the sixth round
had already reworded and which this item does not touch. No statement's mathematics changed, and
no label, pin or `\uses`. Neither `pencil-reduction.tex` nor `pencil-realizations.tex` tells the
same thing as a changed sentence, so neither is edited. The PI has not read these sentences.

**Counts** (`grep -cE` on the chapter, before at `4b1102b2` and after this commit). "Ask",
"asks", "asked": 53 to 1, of which 52 to 0 with an object as the subject (the one left is "The
author asked"); among them "ask(s) nothing", 8 to 0. "Keep", "keeps", "kept": 35 to 4 (left: "is
kept" of an edge in the definition of contraction, Whiteley's "He keeps", and two of "we keep").
"Need(s)" other than "need not": 11 to 4 (left: three of "we need", and "not needed" in a
table). "Carry" other than "carry out": 6 to 0, and "carry out" 6 to 5 (the contraction that
"carries out" a lemma of Katoh and Tanigawa). "Serve": 3 to 0. "The step assumes": 3 to 0.
"Reach(es)": 5 to 2 (left: a framework that reaches a rank). "Preserve(s)" rose from 1 to 20.
The changes are listed below at 105 places, by subsection in the order of the chapter; a place is
one sentence, or two or three adjacent sentences rewritten together.

**What was swept.** The verbs of principle A's list with an object, a condition, a statement, a
step, a proof or a chapter as the subject: ask, need, keep, take in the sense of receive or
choose, choose, leave in the sense of hand over; with them "carries", "serves", "works in" and
"sees", which the FRICTION entry names, and principle A's two tells of an abstract subject, "the
proof reaches" and "the step assumes". A map that keeps a rank or incidence now preserves it, as
principle A has it. Where the subject should be a person, it is "we", as in the exemplar. A
sentence of the same paragraph whose subject did the same kind of thing ("the step compares",
"each step names", "the conditions read both sides") was rewritten with it.

**What was left, and why.** Uses where the subject is a person (the author, Whiteley, Katoh and
Tanigawa, "we"). The verbs that principle A allows: a map takes, a function takes a value, a lemma
gives or derives, a step removes, contracts or applies, a condition requires, "need not". Idioms
that are not an action: "take the place of", "take finitely many values". "Leaves" for what an
operation produces ("deleting one of its edges leaves a path"), as an operation removes or
contracts. "Carry out" of a chapter or a proof, which says that it proves. Not on principle A's
list, and left for the PI's read: a step or a proof that "places", "moves", "splits on", "finds",
"settles", "exhibits", "enters" or "counts" (for instance "the step places $x_1$ and $x_3$", "the
scheme does not find the height"); "this chapter reads the lifted point $p_v$ as its point" at the
opening of "Every dimension" (principle F, rule (3), on a "reading", not this rule); Whiteley's
proof that "begins by observing"; and "the count would allow a larger $\lambda$".

**The marks.** "Content changed" marks a sentence whose content changed, not only its wording,
with the reason; "Removed" a sentence cut as redundant. Eight places carry a mark. The other 97
say what they said, in other words.

## The sentences

### Opening

- Before: This chapter asks for both at once.
  After: In this chapter we require both at once.
- Before: \Cref{sec:pencil-theorem-examples} works through the smallest examples. They show what the
  pencil condition asks, and why the proof takes the shape it does.
  After: \Cref{sec:pencil-theorem-examples} treats the smallest examples. They show what the pencil
  condition requires, and why the proof has the form it has.

### The theorem

- Before: Indeed, the motions that are constant on each part of a partition $P$ form a space of
  dimension at least $6|P| - 5\,d_G(P)$, since an edge between two parts asks five linear conditions
  of them.
  After: Indeed, the motions that are constant on each part of a partition $P$ form a space of
  dimension at least $6|P| - 5\,d_G(P)$, since the condition at an edge between two parts is five
  linear equations in the screws of those parts.
- Before: It keeps the rank, as does every linear automorphism of $\bigwedge^2 K^4$ applied to the
  Pl\"ucker vectors of the hinges (\cref{lem:screw-map-rows}).
  After: It preserves the rank, as does every linear automorphism of $\bigwedge^2 K^4$ applied to
  the Pl\"ucker vectors of the hinges (\cref{lem:screw-map-rows}).
- Before: A pencil realization asks for both properties at once.
  After: A pencil realization has both properties at once.
- **Content changed (an ambiguity).** "The condition" could be read as the whole pencil condition,
  which also has content at a body with at most two hinges (they must lie in its panel). The new
  sentence names the requirement of a common point, and says why it is no further condition there: a
  common point of the hinges can be taken as $p_v$.
  Before: At a body with at most two hinges the point asks nothing that the panel does not, since
  two lines in a plane always meet. So the condition has content only at the bodies with at least
  three hinges, which in a simple graph are the bodies of degree at least three.
  After: At a body with at most two hinges, any hinges in the panel have a common point, since two
  lines in a plane always meet, and we can take it as $p_v$. So the requirement that the hinges at a
  body pass through one point is a further condition only at the bodies with at least three hinges,
  which in a simple graph are the bodies of degree at least three.
- Before: At $d = 3$ the polarity exchanges the points and the panels of a pencil realization and
  keeps its rank, which gives the two forms of (b) (\cref{lem:pencil-d-rank-agrees-three}) and claim
  (c) as stated here (\cref{lem:pencil-d-nondegenerate-three}).
  After: At $d = 3$ the polarity exchanges the points and the panels of a pencil realization and
  preserves its rank, which gives the two forms of (b) (\cref{lem:pencil-d-rank-agrees-three}) and
  claim (c) as stated here (\cref{lem:pencil-d-nondegenerate-three}).
- Before: Its definitions take the dimension of the deficiency as an argument of their own, which
  the theorem takes to be three (\cref{fmlnote:pencil-claims}).
  After: Its definitions take the dimension of the deficiency as an argument of their own, and in
  the theorem that argument is three (\cref{fmlnote:pencil-claims}).
- **Content changed (made precise).** "They cannot be met" named the two incidences of one added
  edge. What `sec:pencil-theorem-examples` shows at $K_4$ is that no realization of a $4$-cycle at
  its deficiency rank has both pairs of opposite bodies mutually incident, that is, the incidences
  of both added edges (its minimal spanning subgraphs of the same deficiency are the $4$-cycles).
  The new sentence says that.
  Before: It cannot follow Katoh and Tanigawa, who realize a smaller spanning subgraph and add the
  remaining edges: an added edge asks two incidences of the realization it is added to, and at $K_4$
  they cannot be met (\cref{sec:pencil-theorem-examples}).
  After: It cannot follow Katoh and Tanigawa, who realize a smaller spanning subgraph and add the
  remaining edges. An edge $uv$ can be added to a realization only if $p_u \in \pi_v$ and $p_v \in
  \pi_u$. At $K_4$ no realization of the subgraph at its deficiency rank has these incidences for
  both edges that are added (\cref{sec:pencil-theorem-examples}).
- Before: \emph{The two forms of (b).} The polarity takes a pencil realization to a pencil
  realization with the points and the panels exchanged (\cref{lem:pencil-self-dual}), and it keeps
  the rank (\cref{lem:screw-map-rows}).
  After: \emph{The two forms of (b).} The polarity takes a pencil realization to a pencil
  realization with the points and the panels exchanged (\cref{lem:pencil-self-dual}), and it
  preserves the rank (\cref{lem:screw-map-rows}).
- Before: As far as we have found, no earlier source asks for hinges that are coplanar and
  concurrent at once (\cref{sec:pencil-theorem-sources}).
  After: As far as we have found, no earlier source considers hinges that are coplanar and
  concurrent at once (\cref{sec:pencil-theorem-sources}).
- Before: The reply first set out what it took their proof to need, as a method for showing that a
  rank reached at a general point is already reached on a subvariety: a formula for the rank to be
  reached; an induction on graphs under which the condition that defines the subvariety is kept,
  which it called the real obstacle, and which the panels pass because their condition is ``per-body
  and local''; a step that undoes a contraction within the subvariety without loss of rank; and the
  irreducibility of the subvariety, so that one realization at the rank gives a general one.
  After: In the reply, Claude first set out what it took their proof to require, as a method for
  showing that a rank reached at a general point is already reached on a subvariety: a formula for
  the rank to be reached; an induction on graphs under which the condition that defines the
  subvariety is preserved, which it called the real obstacle, and under which the panel condition is
  preserved because it is ``per-body and local''; a step that undoes a contraction within the
  subvariety without loss of rank; and the irreducibility of the subvariety, so that one realization
  at the rank gives a general one.
- **Content changed (made precise).** A condition does not keep a rank; what was known is that the
  deficiency rank is reached under each of the two conditions (KT's theorem for panels, and its
  polar for molecular frameworks, as `sec:pencil-theorem-statement` says).
  Before: The condition is the meet of the two conditions already known to keep the rank, each the
  polar of the other, so that the class is closed under the polarity. It is a condition on each body
  separately, as the panel condition is, which is what the induction asks.
  After: The condition is the meet of two conditions under which the deficiency rank was already
  known to be reached, each the polar of the other, so that the class is closed under the polarity.
  It is a condition on each body separately, as the panel condition is, which is what the induction
  requires.
- Before: But their induction does not carry the pencil condition as it stands: the edge that they
  add to a realized subgraph asks two incidences that the realization need not have, as at $K_4$
  (\cref{sec:pencil-theorem-examples}), and the proof below is by another induction, on lifted
  pictures.
  After: But their induction does not preserve the pencil condition as it stands. The edge that they
  add to a realized subgraph has a hinge only if the point of each end lies in the panel of the
  other. The realization need not have these two incidences, as at $K_4$ (\cref{sec:pencil-theorem-
  examples}). The proof below is by another induction, on lifted pictures.

### Preliminaries

- Before: \emph{The polarity.} The map $x \mapsto x^{\perp}$ takes points to planes and planes to
  points, and it keeps incidence: $p$ lies in $n^{\perp}$ exactly when $n$ lies in $p^{\perp}$.
  After: \emph{The polarity.} The map $x \mapsto x^{\perp}$ takes points to planes and planes to
  points, and it preserves incidence: $p$ lies in $n^{\perp}$ exactly when $n$ lies in $p^{\perp}$.
- Before: It keeps the rank of a body-hinge framework whose hinges it maps (\cref{lem:screw-map-
  rows}), as a correlation, a map of projective space that takes points to planes and keeps
  incidence, keeps the motions of a body-hinge framework~\cite[\S3.6, p.~68]{crapoWhiteley1982}.
  After: It preserves the rank of a body-hinge framework whose hinges it maps (\cref{lem:screw-map-
  rows}), as a correlation, a map of projective space that takes points to planes and preserves
  incidence, preserves the motions of a body-hinge framework~\cite[\S3.6, p.~68]{crapoWhiteley1982}.
- Before: The proof chooses its realizations in this way, which is why it asks $K$ to be infinite.
  After: We choose the realizations of the proof in this way, which is why $K$ must be infinite.

### Examples

- Before: The smallest multigraphs show what the pencil condition asks.
  After: The smallest multigraphs show what the pencil condition requires.
- Before: \emph{Two bodies joined by two edges.} A pencil realization at rank six needs two
  different hinges, as shown after \cref{thm:pencil-realization-theorem}.
  After: \emph{Two bodies joined by two edges.} A pencil realization at rank six has two different
  hinges, as shown after \cref{thm:pencil-realization-theorem}.
- Before: Its proof takes the panels of adjacent bodies distinct, and each hinge the line where they
  meet.
  After: In its proof the panels of adjacent bodies are distinct, and each hinge is the line where
  they meet.
- Before: A panel-hinge framework asks no such thing of its hinges.
  After: In a panel-hinge framework the only condition on the hinge of an edge is that it lie in the
  panels of the two ends.
- Before: Every body has degree three, so condition (ii) at a body asks four panels that all contain
  its point to be independent, against the bound above.
  After: Every body has degree three, so condition (ii) at a body $v$ requires the panels of $v$ and
  its three neighbours to be independent. These four panels all contain $p_v$, so by the bound above
  at most three of them are independent.

### Lifting pictures

- Before: That is no restriction: a projective transformation, which keeps the rank, takes every
  pencil realization that could be one of a lifted picture to one.
  After: That is no restriction: a projective transformation, which preserves the rank, takes every
  pencil realization that could be one of a lifted picture to one.
- Before: That framework is the image of the framework with the hinges $p_u \wedge p_v$ under the
  invertible map of the screw space that $g$ induces (\cref{def:induced-screw-map}), which keeps the
  rank (\cref{lem:screw-map-rows}).
  After: That framework is the image of the framework with the hinges $p_u \wedge p_v$ under the
  invertible map of the screw space that $g$ induces (\cref{def:induced-screw-map}), which preserves
  the rank (\cref{lem:screw-map-rows}).
- Before: Up to \cref{sec:pencil-theorem-nondegenerate} this chapter keeps the reading by points and
  computes with the lines through the lifted points.
  After: Up to \cref{sec:pencil-theorem-nondegenerate} the lifted point $p_v$ is the point of $v$ in
  this chapter, and we compute with the lines through the lifted points.
- Before: \Cref{sec:pencil-theorem-every-dimension} takes up the polar form, and \cref{sec:pencil-
  theorem-sources} gives the dictionary.
  After: \Cref{sec:pencil-theorem-every-dimension} treats the polar form, and \cref{sec:pencil-
  theorem-sources} gives the dictionary.
- Before: The collineation $(\xi, \eta, \zeta) \mapsto (\xi, \eta, t\zeta + \alpha\xi + \beta\eta +
  \gamma)$ of space takes the lifted picture $(q, z)$ to $(q, tz + a)$, and it keeps the rank
  (\cref{lem:pencil-rank-scale-shift}).
  After: The collineation $(\xi, \eta, \zeta) \mapsto (\xi, \eta, t\zeta + \alpha\xi + \beta\eta +
  \gamma)$ of space takes the lifted picture $(q, z)$ to $(q, tz + a)$, and it preserves the rank
  (\cref{lem:pencil-rank-scale-shift}).
- Before: These are two linear conditions per edge, and the edges inside a part ask nothing.
  After: These are two linear conditions per edge. At an edge inside a part the condition holds, as
  $h_u = h_v$.
- Before: The closed neighbourhoods of $1$, $2$, $3$ and $4$ have three members, and ask nothing of
  the heights. Those of $a$ and $b$ have four, and each asks one linear condition.
  After: The closed neighbourhoods of $1$, $2$, $3$ and $4$ have three members, whose picture points
  are not on a line, so any heights agree on each of them with an affine function. Those of $a$ and
  $b$ have four, and on each the heights agree with an affine function exactly when one linear
  equation holds.

### The induction on lifted pictures

- Before: When $k$ is one or two, it asks that $a$ and $b$ not be adjacent, together with a
  condition on the deficiencies.
  After: When $k$ is one or two, its hypotheses are also that $a$ and $b$ are not adjacent, and a
  condition on the deficiencies.
- Before: It ends with the case analysis, a graph that reaches its last case, and the correspondence
  with the cases of Katoh and Tanigawa.
  After: It ends with the case analysis, a graph at which only its last case applies, and the
  correspondence with the cases of Katoh and Tanigawa.
- Before: For each smaller graph $G'$ at which the step assumes the proposition, another is the
  polynomial in the pictures of the definition of the general lifted picture of $G'$.
  After: For each smaller graph $G'$ at which the proposition is a hypothesis of the step, another
  is the polynomial in the pictures of the definition of the general lifted picture of $G'$.
- Before: \end{enumerate} The other steps choose the picture and make the count in the same way, and
  find the height in their own ways.
  After: \end{enumerate} In the other steps we choose the picture and make the count in the same
  way, and find the height in other ways.
- Before: The theorem asks $G$ to be two-edge-connected, where the other steps ask a simple
  connected graph whose bodies all have degree at least two. The case analysis below reaches the
  contraction only after the case of a graph that is not two-edge-connected.
  After: In the theorem $G$ is simple and two-edge-connected. In the other steps $G$ is a simple
  connected graph whose bodies all have degree at least two. In the case analysis below, the
  contraction comes after the case of a graph that is not two-edge-connected.
- Before: For $t \in K$, let $q(t)$ keep each body outside $W$ at its point of $q$ and put each body
  $c$ of $W$ at $(1 - t)\,q_r + t\,q_c$ (\cref{fig:pencil-contraction-curve}).
  After: For $t \in K$, let $q(t)$ put each body outside $W$ at its point of $q$, and each body $c$
  of $W$ at $(1 - t)\,q_r + t\,q_c$ (\cref{fig:pencil-contraction-curve}).
- **Content changed (false as worded).** A homothety centred at $(q_r, 0)$ moves every point but its
  centre. The curve applies it to the bodies of $W$ only: the picture points and heights of the
  bodies outside $W$ are the same at every $t$, so their lifted points do not move, which is what
  the next sentence uses.
  Before: The homothety leaves the bodies outside $W$ where they are.
  After: The lifted points of the bodies outside $W$ do not move.
- Before: At a body $v$ whose closed neighbourhood meets $W$, that is, a body of $W$ or a neighbour
  of $W$, the graph of $h_v$ is the panel of $v$ seen in the frame magnified by $1/t$ about $(q_r,
  0)$, the inverse of the homothety, in which each body $c$ of $W$ is at $(q_c, z_c)$ and each body
  $w$ off $W$ at $(q_r + (q_w - q_r)/t,\ z_w/t)$.
  After: At a body $v$ whose closed neighbourhood meets $W$, that is, a body of $W$ or a neighbour
  of $W$, the graph of $h_v$ is the image of the panel of $v$ under the magnification by $1/t$ about
  $(q_r, 0)$, the inverse of the homothety. It takes the lifted point of each body $c$ of $W$ to
  $(q_c, z_c)$, and that of each body $w$ off $W$ to $(q_r + (q_w - q_r)/t,\ z_w/t)$.
- Before: \emph{Additivity.} A solution at $t = 0$ is carried to solutions at nearby $t$, polynomial
  in $t$, by Cramer's rule, as in \cref{rlem:pencil-theorem-one-witness}, provided that the space of
  solutions does not jump at $t = 0$ (\cref{lem:pencil-polynomial-section}). That needs two bounds.
  After: \emph{Additivity.} By Cramer's rule, as in \cref{rlem:pencil-theorem-one-witness}, a
  solution at $t = 0$ extends to solutions at nearby $t$, polynomial in $t$, provided that the space
  of solutions does not jump at $t = 0$ (\cref{lem:pencil-polynomial-section}). Two bounds show that
  it does not.
- Before: \emph{The lifted picture.} At $t = 0$ two conditions are asked of one solution.
  After: \emph{The lifted picture.} At $t = 0$ we need one solution that satisfies two conditions.
- Before: This holds at the solution that comes from a height of $G/W$ at its deficiency rank with
  height zero at $r$, which exists as the proposition holds at $G/W$ and subtracting a constant
  height keeps the rank (\cref{sec:pencil-theorem-lifting}).
  After: This holds at the solution that comes from a height of $G/W$ at its deficiency rank with
  height zero at $r$, which exists as the proposition holds at $G/W$ and subtracting a constant
  height does not change the rank (\cref{sec:pencil-theorem-lifting}).
- Before: Carried along the curve, it satisfies both at all but finitely many $t$, and the count
  gives $G$ the deficiency rank there.
  After: Its extension along the curve satisfies both at all but finitely many $t$, and the count
  gives $G$ the deficiency rank there.
- **Removed (redundant).** The sentences after it already say that over an admissible picture every
  height lies in $L(q)$, and why.
  Before: The heights ask nothing here.
  After: (the sentence is removed)
- Before: The heights come from the following points, which serve the longest chains too.
  After: The heights come from the following points, which we use for the longest chains too.
- **Content changed (a necessity that does not hold in general).** The proof of the height uses $k
  \ge 4$ so that $z^*$ vanishes on the closed neighbourhoods of $a$ and $b$. At $k = 3$, $z^*$ can
  still lie in $L(q)$, for instance when $b$ has one neighbour in $V_1$, as three heights at three
  points not on a line always agree with an affine function. So "need" is now "uses". The second
  half is exact: the edges $x_3 x_4$ and $x_{k-1} x_k$ coincide at $k = 4$.
  Before: The heights need $k \ge 4$, so that $x_2$ and $x_3$ lie in no closed neighbourhood of a
  body of $V_1$; six distinct edges need $k \ge 5$.
  After: The argument for the height uses $k \ge 4$, so that $x_2$ and $x_3$ lie in no closed
  neighbourhood of a body of $V_1$. The six edges are distinct only if $k \ge 5$.
- Before: With two, three or four interior bodies the step compares $G$ with the graph with $x_2$
  suppressed, and gains the one dimension that the chain bound lacks by placing $x_2$. With one, the
  chain bound is easy and the step has to find the height.
  After: With two, three or four interior bodies we compare $G$ with the graph with $x_2$
  suppressed, and obtain by placing $x_2$ the one further dimension that the chain bound requires.
  With one, the chain bound is easy, and the difficulty is the height.
- Before: With three or four interior bodies (\cref{thm:pencil-lifted-open-ear-three},
  \cref{thm:pencil-lifted-open-ear-four}) the step assumes the proposition at $G[V_1]$ and at the
  graph $G''$ obtained by suppressing $x_2$.
  After: With three or four interior bodies (\cref{thm:pencil-lifted-open-ear-three},
  \cref{thm:pencil-lifted-open-ear-four}) the hypotheses of the step include the proposition at
  $G[V_1]$ and at the graph $G''$ obtained by suppressing $x_2$.
- Before: The step keeps its picture and heights on $V_1$, and with them $\rho$ and the panels
  $\pi_a$ and $\pi_b$ of the ends, and moves only the chain. Its bodies can be placed anywhere with
  $x_1$ in $\pi_a$ and the last in $\pi_b$, each with the height that puts it there, as the closed
  neighbourhood of an interior body has three members and asks nothing.
  After: We keep its picture and heights on $V_1$, and with them $\rho$ and the panels $\pi_a$ and
  $\pi_b$ of the ends, and move only the chain. Its bodies can be placed anywhere with $x_1$ in
  $\pi_a$ and the last in $\pi_b$, each with the height that puts it there: the closed neighbourhood
  of an interior body has three members, and any heights at three points whose pictures are not on a
  line agree with an affine function.
- Before: As $\operatorname{def}_3(G'') \le \operatorname{def}_3(G)$, the chain bound asks for at
  most one dimension more than $\rho + \Lambda''$ has.
  After: As $\operatorname{def}_3(G'') \le \operatorname{def}_3(G)$, the right side of the chain
  bound is at most $\dim(\rho + \Lambda'') + 1$.
- Before: The bound then holds wherever $x_2$ is put, even at $p_{x_1}$, where $\rho$ and the hinges
  of the chain span $\rho + \Lambda''$; that placement is not admissible, and serves only as the
  member of the family at which the polynomial of the bound is nonzero. With four interior bodies
  $\rho + \Lambda''$ then contains the six lines through two of $p_{x_1}$, $p_{x_3}$, $p_{x_4}$ and
  $p_b$, which span $\bigwedge^2 K^4$ when these four points are linearly independent, as the step
  arranges (\cref{lem:pencil-tetrahedron}, the case $d = 3$ of KT Lemma~2.1).
  After: The bound then holds wherever $x_2$ is put, even at $p_{x_1}$, where $\rho$ and the hinges
  of the chain span $\rho + \Lambda''$; that placement is not admissible, and we use it only as the
  member of the family at which the polynomial of the bound is nonzero. With four interior bodies
  $\rho + \Lambda''$ then contains the six lines through two of $p_{x_1}$, $p_{x_3}$, $p_{x_4}$ and
  $p_b$, which span $\bigwedge^2 K^4$ when these four points are linearly independent, which is one
  of the conditions on the placement (\cref{lem:pencil-tetrahedron}, the case $d = 3$ of KT
  Lemma~2.1).
- Before: With one or two interior bodies the ends must not be adjacent, and the step asks a
  condition on the planar deficiency of $G[V_1]$.
  After: With one or two interior bodies the ends must not be adjacent, and a condition on the
  planar deficiency of $G[V_1]$ must hold.
- Before: Both steps ask \[ \operatorname{def}_2(G[V_1]; a, b) + 2 \;\le\;
  After: In both steps the condition is \[ \operatorname{def}_2(G[V_1]; a, b) + 2 \;\le\;
- Before: \] Adding an edge $ab$ to $G[V_1]$ lowers by two the planar value of each partition that
  separates $a$ and $b$, and keeps the others.
  After: \] Adding an edge $ab$ to $G[V_1]$ lowers by two the planar value of each partition that
  separates $a$ and $b$, and does not change the others.
- Before: With two interior bodies (\cref{thm:pencil-lifted-open-ear-two-orbit}) the step also
  assumes the proposition at the graph $G'$ obtained by suppressing $x_2$, whose chain $a - x_1 - b$
  has one interior body. It needs a lifted picture of $G'$ at which four conditions hold: $G'$ and
  $G[V_1]$ have their deficiency ranks, $p_b$ lies off $\pi_a$, and $p_a$ off $\pi_b$.
  After: With two interior bodies (\cref{thm:pencil-lifted-open-ear-two-orbit}) the hypotheses of
  the step also include the proposition at the graph $G'$ obtained by suppressing $x_2$, whose chain
  $a - x_1 - b$ has one interior body. We need a lifted picture of $G'$ at which four conditions
  hold: $G'$ and $G[V_1]$ have their deficiency ranks, $p_b$ lies off $\pi_a$, and $p_a$ off
  $\pi_b$.
- Before: It uses only the proposition at $G[V_1]$ and the planar condition, not the condition on
  $\operatorname{def}_3$ that that step asks (\cref{lem:pencil-one-ear-base}).
  After: It uses only the proposition at $G[V_1]$ and the planar condition, not the condition on
  $\operatorname{def}_3$ among the hypotheses of that step (\cref{lem:pencil-one-ear-base}).
- Before: By the rank along a path at $G'$, as with three interior bodies, the chain bound for $G$
  asks for at most one dimension more than $\rho + \Lambda'$ has.
  After: By the rank along a path at $G'$, as with three interior bodies, the right side of the
  chain bound for $G$ is at most $\dim(\rho + \Lambda') + 1$.
- Before: This holds off the zero set of a polynomial in the placement of the chain that is nonzero
  at that choice, so a general placement keeps it, as with three interior bodies. With one interior
  body (\cref{thm:pencil-lifted-open-ear-one}) the step also asks $\operatorname{def}_3(G[V_1]) \le
  \operatorname{def}_3(G)$. The chain bound then asks only that the two hinges at $x_1$ be
  independent, and they are, as $p_a$, $p_{x_1}$ and $p_b$ are not on a line.
  After: This holds off the zero set of a polynomial in the placement of the chain that is nonzero
  at that choice, so it holds at a general placement, as with three interior bodies. With one
  interior body (\cref{thm:pencil-lifted-open-ear-one}) the hypotheses of the step also include
  $\operatorname{def}_3(G[V_1]) \le \operatorname{def}_3(G)$. The chain bound then holds once the
  two hinges at $x_1$ are independent, and they are, as $p_a$, $p_{x_1}$ and $p_b$ are not on a
  line.
- Before: Multiplying a height by a nonzero scalar keeps the rank, by the collineation of
  \cref{sec:pencil-theorem-lifting}, and keeps the two incidences.
  After: Multiplying a height by a nonzero scalar changes neither the rank, by the collineation of
  \cref{sec:pencil-theorem-lifting}, nor the two incidences.
- Before: The case analysis takes the cases of the following table in order, each assuming that
  those above it fail, and settles each by the step named, with the proposition assumed at the
  graphs of the last column (the first part of \cref{thm:pencil-lifted-coverage}).
  After: In the case analysis we take the cases of the following table in order, each under the
  assumption that those above it fail, and settle each by the step named, with the proposition
  assumed at the graphs of the last column (the first part of \cref{thm:pencil-lifted-coverage}).
- Before: The condition of a chain row can be weaker than the hypotheses of its step, as at $k = 1$,
  where the row asks one equality of deficiencies and the step three conditions. Once the first five
  rows fail, the condition of each chain row implies the hypotheses of its step: at $k \ge 3$ the
  step asks nothing more, at $k = 2$ the condition is the step's own, and at $k = 1$ this is shown
  after the table.
  After: The condition of a chain row can be weaker than the hypotheses of its step, as at $k = 1$,
  where the condition of the row is one equality of deficiencies and the hypotheses of the step are
  three conditions. Once the first five rows fail, the condition of each chain row implies the
  hypotheses of its step: at $k \ge 3$ the step has no hypothesis on the chain beyond its length, at
  $k = 2$ the condition is the step's own, and at $k = 1$ this is shown after the table.
- Before: A maximal planar-rigid set $W$ is then not all of $V(G)$, and no body outside $W$ has two
  neighbours in it, since adding such a body to $W$ would keep the planar deficiency zero; so the
  step of the fifth row applies (\cref{lem:pencil-lifted-planar-rigid-reduces}).
  After: A maximal planar-rigid set $W$ is then not all of $V(G)$, and no body outside $W$ has two
  neighbours in it, since $W$ with such a body added would again have planar deficiency zero; so the
  step of the fifth row applies (\cref{lem:pencil-lifted-planar-rigid-reduces}).
- Before: When $\operatorname{def}_3(G) > 0$, it takes for $W$ a rigid set of least value $s$ among
  all rigid sets (\cref{lem:pencil-d-core-positive-deficiency}), which is not all of $V(G)$.
  After: When $\operatorname{def}_3(G) > 0$, we take for $W$ a rigid set of least value $s$ among
  all rigid sets (\cref{lem:pencil-d-core-positive-deficiency}), which is not all of $V(G)$.
- Before: The table shows the set $W$ that the proof takes in each case.
  After: The table shows the set $W$ that we take in each case.
- Before: When $\operatorname{def}_3(G) = 0$, avoiding $x$ keeps $W$ from being all of $V(G)$.
  After: When $\operatorname{def}_3(G) = 0$, the set $W$ is not all of $V(G)$, as it avoids $x$.
- Before: \emph{A graph that reaches the last row.} The theta graph of \cref{sec:pencil-theorem-
  lifting} does not.
  After: \emph{A graph at which only the last row applies.} The theta graph of \cref{sec:pencil-
  theorem-lifting} is not one.

### Nondegenerate realizations

- Before: Nor can that induction take the place of the lifted pictures in the reduction, as it
  concerns only the graphs that have a nondegenerate realization. $K_4$ is simple and two-edge-
  connected and has none, and the reduction needs a realization of it at its deficiency rank with
  adjacent points distinct, which its flat picture gives (\cref{sec:pencil-theorem-lifting}). This
  subsection says what the conditions ask, describes the nondegenerate realizations by a polynomial
  parametrization, and then gives the induction step by step.
  After: Nor can that induction take the place of the lifted pictures in the reduction, as it
  concerns only the graphs that have a nondegenerate realization. $K_4$ is simple and two-edge-
  connected and has none, and the reduction uses a realization of it at its deficiency rank with
  adjacent points distinct, which its flat picture gives (\cref{sec:pencil-theorem-lifting}). This
  subsection says what the conditions require, describes the nondegenerate realizations by a
  polynomial parametrization, and then gives the induction step by step.
- Before: \emph{What the conditions ask.} Condition~(i) makes the hinge of each edge the line
  through the points of its ends. The other two ask the points and the panels around each body to be
  as independent as the mutual incidence of adjacent bodies allows (\cref{rlem:pencil-theorem-cross-
  incidences};
  After: \emph{What the conditions require.} Condition~(i) makes the hinge of each edge the line
  through the points of its ends. The other two require the points and the panels around each body
  to be as independent as they can be, given that adjacent bodies are mutually incident
  (\cref{rlem:pencil-theorem-cross-incidences};
- Before: Condition~(ii) asks that much of the panels of the bodies of degree at least three among
  them.
  After: Condition~(ii) requires the panels of the bodies of degree at least three among them to be
  independent.
- Before: A body of degree at least three has four or more of these points, as $G$ is simple, and
  condition~(iii) asks this independence only at the bodies of degree at most two.
  After: A body of degree at least three has four or more of these points, as $G$ is simple, and
  condition~(iii) requires these points to be independent only at the bodies of degree at most two.
- Before: Condition~(ii) is not asked of the panels of the bodies of degree at most two. If it were,
  the triangle would have no nondegenerate realization: by~(iii) its three points are not on a line,
  each of its panels contains all three, as every two of its bodies are mutually incident, and so
  its three panels are one plane.
  After: Condition~(ii) does not concern the panels of the bodies of degree at most two. If it did,
  the triangle would have no nondegenerate realization: by~(iii) its three points are not on a line,
  each of its panels contains all three, as every two of its bodies are mutually incident, and so
  its three panels are one plane.
- Before: In the proof below the conditions do two things.
  After: In the proof below the conditions are used in two ways.
- Before: The induction carries this form of claim~(c).
  After: The induction proves claim~(c) in this form.
- Before: What the steps ask in dimension $d \ge 4$ is left to \cref{sec:pencil-theorem-every-
  dimension}.
  After: \Cref{sec:pencil-theorem-every-dimension} describes the steps in dimension $d \ge 4$.
- Before: \emph{Putting bodies back.} Each of the other steps takes nondegenerate realizations of
  one or two smaller graphs at their deficiency ranks, and builds one of $G$ by putting back the
  bodies that are missing.
  After: \emph{Putting bodies back.} In each of the other steps we take nondegenerate realizations
  of one or two smaller graphs at their deficiency ranks, and build one of $G$ by putting back the
  bodies that are missing.
- Before: A body of degree three in $G$ can have degree two in $H$, and then condition~(ii) for $G$
  asks for independent panels at it and at its neighbours where the conditions for $H$ do not. So
  each step names a polynomial $g$ in the vectors of the bodies of $H$ under which the missing
  bodies can be put back, nonzero at the restriction to $H$ of some nondegenerate realization of $G$
  whose restriction is nondegenerate.
  After: A body of degree three in $G$ can have degree two in $H$. Its panel is then among those
  that condition~(ii) for $G$ requires to be independent, at the body and at its neighbours, but not
  among those of condition~(ii) for $H$. So in each step we name a polynomial $g$ in the vectors of
  the bodies of $H$ under which the missing bodies can be put back, nonzero at the restriction to
  $H$ of some nondegenerate realization of $G$ whose restriction is nondegenerate.
- Before: Indeed, no body of $H$ then loses a neighbour of degree at least three, so every condition
  of nondegeneracy for $H$ follows from one for $G$, with one exception: condition~(iii) at a body
  $v$ of degree at least three in $G$ and two in $H$, which asks the points of $v$ and of its two
  neighbours $w_1$ and $w_2$ in $H$ to be independent.
  After: Indeed, no body of $H$ then loses a neighbour of degree at least three, so every condition
  of nondegeneracy for $H$ follows from one for $G$, with one exception: condition~(iii) at a body
  $v$ of degree at least three in $G$ and two in $H$, which requires the points of $v$ and of its
  two neighbours $w_1$ and $w_2$ in $H$ to be independent.
- Before: The polynomial $g$ is the one that the first hypothesis of \cref{lem:pencil-d-lift-
  transfer} asks for, at $d = 3$.
  After: The polynomial $g$ is the one in the first hypothesis of \cref{lem:pencil-d-lift-transfer},
  at $d = 3$.
- Before: The conditions for $G$ at $u$ and at $v$ read both sides: the panels of condition~(ii) at
  $u$ include that of $v$ when $v$ has degree at least three.
  After: The conditions for $G$ at $u$ and at $v$ involve both sides: the panels of condition~(ii)
  at $u$ include that of $v$ when $v$ has degree at least three.
- **Content changed (made precise).** "Keeps" named no comparison. What holds, and what the sentence
  uses, is that each body of $V_i$ has in $G_i$ its closed neighbourhood and degree in $G$.
  Before: Each body keeps its closed neighbourhood and its degree, so every condition for $G$ holds
  as in one of the two realizations, except condition~(ii) at $u$ when $v$ has degree at least
  three, and at $v$ when $u$ has. These hold by the choice of $\tau$ and $\tau'$, as $g$ keeps
  independence. By the rank at a cut edge (\cref{rlem:pencil-theorem-cut-edge}), the rank of $G$ is
  at least those of $G[V_1]$ and $G[V_2]$ plus five, and $g$ keeps the rank (\cref{lem:screw-map-
  rows}).
  After: Each body of $V_i$ has the same closed neighbourhood and degree in $G_i$ as in $G$, so
  every condition for $G$ holds as in one of the two realizations, except condition~(ii) at $u$ when
  $v$ has degree at least three, and at $v$ when $u$ has. These hold by the choice of $\tau$ and
  $\tau'$, as $g$ preserves independence. By the rank at a cut edge (\cref{rlem:pencil-theorem-cut-
  edge}), the rank of $G$ is at least those of $G[V_1]$ and $G[V_2]$ plus five, and $g$ preserves
  the rank (\cref{lem:screw-map-rows}).
- Before: Here each side keeps the edge $uv$, so that the realization of each side carries the
  points of both of its ends, and the conditions at $u$ and $v$ can be met.
  After: Here each side contains the edge $uv$, so that the realization of each side has the points
  of both of its ends, and the conditions at $u$ and $v$ can be met.
- Before: So at most three bodies of degree at least three are among a body $v$ and its neighbours
  (\cref{lem:pencil-feasible-hub-conditions}), and condition~(ii) at $v$ asks for at most three
  panels. It asks for three only when $v$ has degree at least three, as a body of degree two has two
  neighbours, and they are then those of $v$ and of two of its neighbours $w_1$ and $w_2$.
  After: So at most three bodies of degree at least three are among a body $v$ and its neighbours
  (\cref{lem:pencil-feasible-hub-conditions}), and condition~(ii) at $v$ is a condition on at most
  three panels. There are three only when $v$ has degree at least three, as a body of degree two has
  two neighbours, and they are then the panels of $v$ and of two of its neighbours $w_1$ and $w_2$.
- Before: Its proof takes a planar-rigid set $W_0$ with as few bodies as possible (\cref{lem:pencil-
  rigid-good-ear}).
  After: In its proof $W_0$ is a planar-rigid set with as few bodies as possible (\cref{lem:pencil-
  rigid-good-ear}).
- **Content changed (made precise).** Condition (ii) at $x_i$ is not vacuous: it concerns the one
  panel of $c$, and one panel is independent. So it holds.
  Before: The incidences hold, (i) and (iii) hold on the triangle $c\,x_1 x_2$, condition~(ii) at
  $x_i$ asks nothing, as $c$ is the only body of degree at least three among $x_i$ and its
  neighbours, and the other conditions hold as $g \neq 0$ or as for $H$.
  After: The incidences hold, (i) and (iii) hold on the triangle $c\,x_1 x_2$, condition~(ii) at
  $x_i$ holds, as $c$ is the only body of degree at least three among $x_i$ and its neighbours, and
  the other conditions hold as $g \neq 0$ or as for $H$.
- Before: \Cref{sec:pencil-d} takes $x$ in it also for a condition on lifts that it needs from $d =
  4$ on (\cref{lem:pencil-d-ear-free}), which \cref{sec:pencil-theorem-every-dimension} describes.
  After: In \cref{sec:pencil-d}, $x$ is taken in it also for a condition on lifts that the step uses
  from $d = 4$ on (\cref{lem:pencil-d-ear-free}), which \cref{sec:pencil-theorem-every-dimension}
  describes.
- Before: Its bodies have degree two, so condition~(ii) asks nothing of it, but for $K_{2,3}$ it
  asks $\pi_a \neq \pi_b$ at $x$.
  After: Its bodies have degree two, so condition~(ii) is vacuous for it, but for $K_{2,3}$ it
  requires $\pi_a \neq \pi_b$ at $x$.

### Every dimension

- Before: At $d = 3$ the polarity exchanges the two readings and keeps the rank (\cref{lem:pencil-
  config-point-join-rank}).
  After: At $d = 3$ the polarity exchanges the two readings and preserves the rank
  (\cref{lem:pencil-config-point-join-rank}).
- Before: Claim (b) has this form only: from $d = 4$ on the polarity does not exchange points and
  panels, and in every dimension the lifted points of \cref{sec:pencil-theorem-lifting} serve as the
  normal vectors of the panels.
  After: Claim (b) has this form only: from $d = 4$ on the polarity does not exchange points and
  panels, and in every dimension the lifted points of \cref{sec:pencil-theorem-lifting} are the
  normal vectors of the panels.
- Before: The polarity exchanges the points and the panels of a pencil realization and keeps its
  rank.
  After: The polarity exchanges the points and the panels of a pencil realization and preserves its
  rank.
- Before: An edge between two parts of a partition asks $D - 1$ conditions, and a cut edge adds $D -
  1$ to the rank (\cref{lem:block-rank-cut}).
  After: The condition at an edge between two parts of a partition is $D - 1$ linear equations, and
  a cut edge adds $D - 1$ to the rank (\cref{lem:block-rank-cut}).
- Before: The case analysis that shows that some step always applies takes the first five rows of
  the table of \cref{sec:pencil-theorem-induction} in the same order.
  After: The case analysis that shows that some step always applies begins with the first five rows
  of the table of \cref{sec:pencil-theorem-induction}, in the same order.
- Before: The proof does not use the lemma: the case analysis asks whether the two deficiencies are
  equal, whatever the reason.
  After: The proof does not use the lemma: in the case analysis the condition is that the two
  deficiencies are equal, whatever the reason.
- Before: So $V_1$ contains a set rigid in dimension $d$ (\cref{lem:deficiency-sparse}), and when
  the chain has at least two interior bodies, $G$ has a set that is rigid in dimension $d$ and
  additive in the plane, as the contraction asks (\cref{lem:pencil-d-chain-core}).
  After: So $V_1$ contains a set rigid in dimension $d$ (\cref{lem:deficiency-sparse}), and when the
  chain has at least two interior bodies, $G$ has a set that is rigid in dimension $d$ and additive
  in the plane, as in the hypotheses of the contraction (\cref{lem:pencil-d-chain-core}).
- Before: The proof takes $\lambda = 2$ at $d = 4$, where $D = 10$, and $\lambda = 3$ from $d = 5$
  on, where $D \ge 15$.
  After: The proof uses $\lambda = 2$ at $d = 4$, where $D = 10$, and $\lambda = 3$ from $d = 5$ on,
  where $D \ge 15$.
- Before: It keeps the parametrization in dimension three, and lifts (\cref{sec:pencil-d-lift}).
  After: It uses the parametrization in dimension three instead, and lifts (\cref{sec:pencil-d-
  lift}).
- Before: Besides the condition of \cref{sec:pencil-theorem-nondegenerate} under which the missing
  bodies can be put back, it needs the lifts of $H$ to extend to $G$ (\cref{lem:pencil-d-lift-
  transfer}).
  After: Besides the condition of \cref{sec:pencil-theorem-nondegenerate} under which the missing
  bodies can be put back, the lifts of $H$ must extend to $G$ (\cref{lem:pencil-d-lift-transfer}).
- Before: So a lift of $H$ extends only if $\varphi_a(p_x) = \varphi_b(p_x)$, one linear condition,
  and the step asks it of every lift of $H$ (\cref{lem:pencil-d-lift-ear}).
  After: So a lift of $H$ extends only if $\varphi_a(p_x) = \varphi_b(p_x)$, one linear condition,
  and the hypothesis of the step is that it holds for every lift of $H$ (\cref{lem:pencil-d-lift-
  ear}).

### Classical and new; where the details are

- Before: No step asks whether the deficiency is zero or positive, the condition that separates
  their last two cases.
  After: Whether the deficiency is zero or positive, the condition that separates their last two
  cases, is not a hypothesis of any step.
- Before: That a correlation keeps the motions of a body-hinge framework is Crapo and
  Whiteley's~\cite[\S3.6, p.~68]{crapoWhiteley1982}, and Katoh and Tanigawa note that the polarity
  takes panel-hinge frameworks to molecular ones (KT pp.~650 and~671).
  After: That a correlation preserves the motions of a body-hinge framework is Crapo and
  Whiteley's~\cite[\S3.6, p.~68]{crapoWhiteley1982}, and Katoh and Tanigawa note that the polarity
  takes panel-hinge frameworks to molecular ones (KT pp.~650 and~671).
- Before: \emph{Lifting pictures.} The second part of the proof works in the setting of scene
  analysis (\cref{sec:pencil-theorem-lifting}).
  After: \emph{Lifting pictures.} The setting of the second part of the proof is that of scene
  analysis (\cref{sec:pencil-theorem-lifting}).
- Before: No source that we have read asks that the hinges at a body be both coplanar and
  concurrent, so the class of pencil realizations is new, and so is the theorem. So are the
  reduction, an induction over every loopless multigraph, although its cases at a cut and at
  parallel edges follow Katoh and Tanigawa; the steps of the induction on lifted pictures and its
  case analysis, although the contraction carries out Katoh and Tanigawa's Lemma~6.3; and the
  induction for claim (c).
  After: No source that we have read considers hinges at a body that are both coplanar and
  concurrent, so the class of pencil realizations is new, and so is the theorem. So are the
  reduction, an induction over every loopless multigraph, although its cases at a cut and at
  parallel edges follow Katoh and Tanigawa; the steps of the induction on lifted pictures and its
  case analysis, although the contraction is that of Katoh and Tanigawa's Lemma~6.3; and the
  induction for claim (c).
- Before: The sources above work over the real numbers.
  After: The sources above state their results over the real numbers.
- Before: \Cref{thm:pencil-d-realization-theorem} assembles them. It takes the case of a simple two-
  edge-connected graph from \cref{lem:pencil-d-distinct-statement}, where \cref{rthm:pencil-theorem-
  reduction} assumes it.
  After: \Cref{thm:pencil-d-realization-theorem} is proved from them. In its proof the case of a
  simple two-edge-connected graph is \cref{lem:pencil-d-distinct-statement}, where in
  \cref{rthm:pencil-theorem-reduction} it is the hypothesis.
- Before: In dimension three each of these cases is the polar of the one argued in \cref{sec:pencil-
  theorem-reduction}, as the polarity exchanges the points and the panels of a pencil realization
  and keeps its rank (\cref{lem:pencil-self-dual}, \cref{lem:screw-map-rows}).
  After: In dimension three each of these cases is the polar of the one argued in \cref{sec:pencil-
  theorem-reduction}, as the polarity exchanges the points and the panels of a pencil realization
  and preserves its rank (\cref{lem:pencil-self-dual}, \cref{lem:screw-map-rows}).
- Before: The induction for claim (c) in \cref{sec:pencil-d-generic} carries the statement that a
  general lift of a general nondegenerate realization in dimension three has the deficiency rank in
  dimension $d$ (\cref{def:pencil-d-nondeg-lift-rank}).
  After: The induction for claim (c) in \cref{sec:pencil-d-generic} proves the statement that a
  general lift of a general nondegenerate realization in dimension three has the deficiency rank in
  dimension $d$ (\cref{def:pencil-d-nondeg-lift-rank}).
- Before: The later chapters therefore prove claim (c) by the one induction for every dimension, and
  keep this route as the remark after \cref{thm:pencil-d-generic}.
  After: The later chapters therefore prove claim (c) by the one induction for every dimension, and
  give this route in the remark after \cref{thm:pencil-d-generic}.
- Before: \emph{The two forms in the later chapters.} In dimension three this chapter reads the
  lifted point $p_v$ as the point of $v$, and computes with the lines through the lifted points.
  \Cref{sec:main-component} and \cref{sec:pencil-d} work in the polar form throughout, $d = 3$
  included.
  After: \emph{The two forms in the later chapters.} In dimension three the lifted point $p_v$ is
  the point of $v$ in this chapter, and we compute with the lines through the lifted points.
  \Cref{sec:main-component} and \cref{sec:pencil-d} use the polar form throughout, $d = 3$ included.
