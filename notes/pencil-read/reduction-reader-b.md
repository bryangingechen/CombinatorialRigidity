# `pencil-reduction.tex`: second read against the six rounds (reader B)

## What was read

- `exemplar-rounds.md`, whole.
- `pencil-reduction.tex`, whole (645 lines), twice.
- `pencil-realizations.tex`, whole (996 lines), for section 3.
- `pencil-theorem.tex` only where the chapter cites it: lines 1-1025 (statement, preliminaries,
  examples, the start of lifting), 1204-1275, 1277-1700 (the reduction, the head of the induction),
  2255-2375 (the table), 3052-3350 (every dimension), 3547-4006 (sources).

Nothing else was opened. Line numbers are those of `pencil-reduction.tex` unless a file is named.
Quotes are verbatim, with source line breaks joined.

**Breaks** means the sentence does what the round's rule forbids. **Near** means the reader of
that round would probably stop at it, but it can be defended.

Not checkable from these files: every citation into an earlier chapter (`lem:theorem-55-base`,
`lem:rank-parallel-full`, `lem:two-vertex-zero-dof`, `lem:edge-rows-independent`,
`lem:block-rank-cut`, "the first part of" `lem:cut-edge-decomposition`,
`lem:relative-deficiency-rank-bound`, `lem:reduction-measure`, `rem:coplanar-conventions`,
`lem:screw-map-rows`, `def:induced-screw-map`, `lem:case-I-realization-nonsimple`) and into a
later one (`thm:pencil-d-coverage`, `lem:pencil-d-lifted-rank-distinct`).

## Counts

| Heading | Breaks | Near |
|---|---|---|
| 1. Round 1 (base cases first, sizes in symbols) | 2 | 3 |
| 1. Round 2 (where each part is going) | 1 | 2 |
| 1. Round 3 (terms, sentences missing words) | 3 | 10 |
| 1. Round 4 (a note is prose) | 0 | 2 |
| 1. Round 5 (nothing unused, nothing Lean-only) | 1 | 6 |
| 1. Round 6 (objects do not act) | 0 | 5 |
| 2. Same family, not named by the rounds | 8 findings | |
| 3. Citations of the preceding chapter | 7 findings (0 wrong part numbers, 3 stale names or lemmas, 4 stale pointers) | |

No sentence states false mathematics. Three are loose: 74-76 (Round 1, N3), the example at 268-271
(Round 2, B1), and 451-452, which misdescribes the lemma's hypothesis (Round 3, B1).

---

## 1. Round by round

### Round 1: base cases first; sizes by symbols

The statement of `thm:pencil-reduction` (82-104), the table (130-151), the order of the
subsections and the order of the final proof (603-640) all follow the rule. What is left is in the
proofs and in the statements that the theorem is applied to.

**B1 (breaks). "Smaller" is said in words wherever the induction is used.** The rule the round
made was that "smaller" is said by `|V(G)|`. Items (3) and (4) do so
(`$1 \le |V(H)| < |V(G)|$`, 96 and 100). The theorem's own proof and both steps of its application
go back to words, so the reader has to match the two by eye.

- 106-108: `Let $G$ be loopless with at least one body, and suppose that $\mathcal P$ holds for every loopless multigraph with at least one body and fewer bodies than $G$.`
- 612-616: `Let $G$ be not two-edge-connected, with at least three bodies, and suppose that every loopless multigraph with at least one body and fewer bodies than $G$ has $\mathcal P$. The two sides of a cut have at least one body and fewer bodies than $G$, and they are loopless, and simple when $G$ is.`
- 622-625: `Let $G$ be two-edge-connected and not simple, with at least three bodies, and suppose that every loopless multigraph with at least one body and fewer bodies than $G$ has $\mathcal P$.`

Shows the fault: "suppose that `$\mathcal P$` holds for every loopless multigraph `$H$` with
`$1 \le |V(H)| < |V(G)|$`. Each side `$G[V_i]$` is loopless with `$1 \le |V_i| < |V(G)|$`."

**B2 (breaks, the letter of the rule). The case split in the proof puts base case (2) last.**
111-118 list the cases in the order (1), (3), (4), (2):

- 114: `\item $G$ is not two-edge-connected. Then step~(3) applies.`
- 115-116: `\item $G$ is two-edge-connected and not simple. Then step~(4) applies.`
- 117-118: `\item $G$ is two-edge-connected and simple. Then base case~(2) applies.`

This is the one place in the chapter where a base case comes after the steps. The overview's proof
has the same order (`pencil-theorem.tex` 1336-1339). Moving the third inner item to the front costs
nothing.

**N1 (near). The statements that the cases are checked against give sizes in words.** Items (1) to
(4) say `$1 \le |V(G)| \le 2$` and `$|V(G)| \ge 3$`; the conclusion and every lemma that discharges
an item do not.

- 102-103: `Then $\mathcal P$ holds for every loopless multigraph with at least one body.`
- 171: `Every loopless multigraph with one or two bodies has a pencil realization at the deficiency rank in dimension $d$`
- 279-280: `Every simple two-edge-connected multigraph on at least three bodies has a pencil realization at the deficiency rank in dimension $d$`
- 456-457: `let $G$ be a multigraph on at least three bodies in which at least two edges join two bodies $u \neq w$`
- 588-589: `Every multigraph with at least one body has a pencil realization at the deficiency rank in dimension $d$`

**N2 (near). The number of edges gets its symbol after the case split that it would have named.**
The PI's first comment asked for symbols for the number of edges too.

- 195, 198, 203: `With no edge, the rank is zero.` / `With one edge, give it the hinge $C_1$.` / `With $m \ge 2$ edges, give one the hinge $C_1$ and the others $C_2$.` The symbol `$m$` exists only in the third case. The overview's proof of the same case uses `$m = 0$`, `$m = 1$`, `$m \ge 2$` (`pencil-theorem.tex` 1346-1353).
- 394-397, then 413: `If no edge crosses, this realizes $G$.` / `Suppose that one edge $e$ crosses` and, sixteen lines later, `Let $c \in \{0, 1\}$ be the number of edges crossing $V_1$.`
- 457, then 472: `at least two edges join two bodies` in the statement, `the $m \ge 2$ edges joining $u$ and $w$` in the proof.

**N3 (near, and loose). 74-76:** `The second is not a small graph: it is a simple two-edge-connected graph on any number of bodies, to which neither step applies.` Item (2) has `$|V(G)| \ge 3$`. "On any number `$|V(G)| \ge 3$` of bodies" is both the symbol and the truth.

### Round 2: a reader can tell where each part is going

The chapter's opening, the paragraph `The step uses two lemmas.` (311-315), and the first sentence
of each subsection do what the round asked. Three places do not.

**B1 (breaks). The second paragraph of base case (2), 259-275.** It opens with its point for two
sentences:

- 259-262: `Base case~(2) is for two-edge-connected graphs because of step~(3). That step applies to every multigraph on at least three bodies with a cut crossed by at most one edge, and a multigraph with no such cut is two-edge-connected, by definition (\cref{def:cut-edges-2ec}).`

and then changes subject twice, to the class of graphs of another chapter's induction and to ear
decompositions:

- 262-266: `The induction on lifted pictures is over a larger class, the simple connected graphs whose bodies all have degree at least two (\cref{thm:pencil-d-coverage}), because the two-edge-connected graphs are not closed under its steps.`
- 272-275: `The induction is not one along an ear decomposition either: removing a chain is one kind of step among several, beside the contractions and the steps at a cut vertex and at a chain of bridges (the table of \cref{sec:pencil-theorem-induction}).`

Nothing in this chapter uses the rest of the paragraph (262-275): the lemma that follows cites the
result and no more. The reader cannot tell, when the paragraph turns at 262, whether the lemma needs it.
"Either" answers a question that no sentence of the chapter asks. "Bridge", "chain of bridges" and
"ear decomposition" are not defined in this chapter (the first two are the overview's, 1646-1651).
This is the paragraph the PI put off at the fifth round ("easier to evaluate after you make the
proposed edits"), and the rounds file records no later word on it. The first two sentences belong
here; the rest belongs in the overview's subsection on the induction, if anywhere.

One precision gap in its example, 268-271: `Take two cycles of length five, joined by one edge and by a chain with five interior bodies. This graph is two-edge-connected, and the step of the induction at it removes the chain.` This holds when the edge and the chain attach at different bodies of each cycle. If they attach at one body of a cycle, that body is a cut vertex, and by the overview's table (2292-2297) the cut-vertex row applies before any chain row.

**N1 (near). The third preliminary paragraph, 57-67, does not say what it is for, and its count is
wrong against the chapter's own.**

- 19-20: `Three of the four are explicit constructions, given here in full.`
- 57-58: `In each of the four constructions, the hinge of an edge $uv$ lies in the panels of $u$ and $v$ and contains the flats of both.`

"The four" is the four cases everywhere else in the chapter (also 256: `the one case of the four`).
So the reader counts three constructions at 19 and is told of four at 57. The four meant are
probably those the preceding chapter lists (`pencil-realizations.tex` 558-561: two bodies, the edge
across a cut, parallel edges, a loop). The paragraph is where the notation `$C_B$` of every proof is
set up, and the opening's plan (12-29) does not announce it or the two paragraphs before it.

**N2 (near). The proof of base case (2) does not say why the cited theorem applies.**

- 285-286: `The general lifted picture of such a multigraph has the deficiency rank in dimension $d$ (\cref{thm:pencil-d-coverage}).`

The class of that theorem is given at 264-265 as the simple connected graphs whose bodies all have
degree at least two. That a two-edge-connected graph on at least three bodies is one of them is
said only by the word "larger" (264), inside the paragraph of B1. The overview says it in a clause
and cites `lem:two-edge-connected-degree` (`pencil-theorem.tex` 1286-1289, 1500-1502). This is the
one hook between this chapter and the later ones, so the reader should not have to supply it.

### Round 3: coined or undefined terms; sentences missing words

"Mutually incident" is used as the round settled it (64-67, 376, 433), and "cross-incidences"
survives only in two labels of the overview.

**B1 (breaks). 451-452:** `The hypothesis of the lemma is a realization of the contraction; of $G$ itself, only the two edges are assumed.`
The second clause is missing words ("assumed" of two edges), and it misdescribes the statement,
which also assumes at least three bodies (456). It reads as a note on how the hypothesis was
trimmed. What it means: "The lemma assumes a realization of the contraction. Of `$G$` it assumes
only that `$|V(G)| \ge 3$` and that at least two edges join `$u$` and `$w$`: not that `$G$` is
loopless or two-edge-connected."

**B2 (breaks). 464-467:** `The construction is that of KT Lemma~6.2~\cite[p.~673]{katohTanigawa2011}, here for pencil realizations and without minimality (\cref{lem:case-I-realization-nonsimple} is their case).`
"Minimality" is not defined in this chapter (the overview defines a minimal graph at 711-712).
"Is their case" cannot be parsed without opening the cited lemma: it seems to mean that the earlier
chapter's lemma is Katoh and Tanigawa's Lemma 6.2 as they state it.

**B3 (breaks). 43:** `One reading changes from \cref{sec:pencil-theorem-reduction}.`
"Reading" has not been introduced in this chapter, and the sentence does not say what was read how
in the overview. See also 2.3 and 3.1: the other two chapters call this a *form* of claim (b).

**N1 (near). 7-8:** `Each case of the reduction is a lemma of its own, with the count of its rank in full.`
A case has no rank. "...and the rank of the realization that it builds is computed in full." It is
also not so for base case (2), as 20-24 then say.

**N2 (near). 20-24:** `The exception is the simple two-edge-connected graph. Its proof is the induction on lifted pictures (\cref{sec:pencil-theorem-induction}), the subject of the later chapters, and its subsection only derives from their results the statement that the reduction uses.`
"Its proof" and "its subsection" are a graph's. "The exception is base case (2). It is proved by..."

**N3 (near). `$\tilde G$` is undefined. 418-420:** `(the first part of \cref{lem:cut-edge-decomposition}, which writes $\operatorname{def}(\tilde G)$ for $\operatorname{def}_d(G)$)`.
The overview explains the symbol once (411-413). Here it appears in the middle of a count. If the
translation is needed it belongs in the paragraph `Throughout` (31), with what `$\tilde G$` is.

**N4 (near). "Value" of a partition, and the deficiency as a maximum, are used undefined.**
200-201: `The partition into singletons has value $D - (D - 1) = 1$, so the deficiency is $1$, and the deficiency rank is $D - 1$.`
Also 196-197, 207, 474-475. The first citation of `def:D-deficiency` is at 476. "Value" is defined
only in the overview (413). One sentence in `Throughout` would cover all four places.

**N5 (near). "Cut", "side" and "crosses" are never defined, and "two-edge-connected" only by
citation (92).** The nearest thing to a definition is inside the paragraph of 1.2 B1 (260-262).

- 382-384: `let $G$ be a multigraph that is not two-edge-connected, so that at most one edge crosses some nonempty proper subset $V_1 \subsetneq V(G)$` (an edge crosses a subset; "nonempty proper" and `$\subsetneq$` say one thing twice).
- 394-395: `If no edge crosses, this realizes $G$.` (crosses what).
- 615: `The two sides of a cut have at least one body` (which cut: one crossed by at most one edge, which exists because `$G$` is not two-edge-connected; the proof does not say so).

The overview restates the definition of two-edge-connected in one sentence where its reduction
opens (1283-1286). This chapter's subsection on the induction could do the same.

**N6 (near). 323-326:** `the framework on $G$ with the hinges $\Lambda_h(C_e)$ (\cref{def:induced-screw-map})`.
The symbol is given by a citation alone. Its name, "the screw map", comes in the proof (340).

**N7 (near). 226-227:** `The formalization finds the same ranks and deficiencies, by a different argument at two steps.`
In this chapter a step is step (3) or step (4). "At two points."

**N8 (near). 561-563:** `Give a loop of $L$ at a body $v$ the hinge $C_B$ of \cref{lem:pencil-d-two-pencil-extension}, with $u = v$ and a two-dimensional subspace $B$ of $\Pi_v$ containing $b_v$.`
`$u$` is a letter of the cited lemma's statement, in another chapter.

**N9 (near). `$G$` is not introduced in two statements.** 555: `Let $d \ge 3$, and let $L$ be a set of loops of $G$.` 321-323: `Let a pencil realization of $G$ in dimension $d$ (\cref{def:pencil-d-realization}) have hinges $C_e$, normals $b_v$ and subspaces $\Pi_v$.` Every other statement says "let `$G$` be a multigraph".

**N10 (near). Small ones.** 414-416: `the rank of $G$ is at least the sum of the ranks of $G[V_1]$ and $G[V_2]$ and $(D - 1)c$` ("and ... and"; 422-423 has it right: "the sum of ..., plus"). 612: `Let $G$ be not two-edge-connected`. 373 `the cut step` and 436 `the cut case` for what the chapter otherwise calls step (3).

### Round 4: a formalization note is prose

The chapter has one note (225-243). It is prose: for each of the two places it says what the proof
above does, what the formalization does, and gives the formalization's argument with its citations.
No slot, no frame. Two things sit near the line.

**N1 (near).** Its opening sentence, quoted at 1.3 N7 ("at two steps").

**N2 (near, and a matter for the pattern).** The note records two places where the text has the
shorter argument and the formalization a longer one, and gives no reason why the two differ:

- 229-230: `With one edge, the proof above computes the rank from the motions. The formalization bounds it on both sides instead.`
- 237-239: `With $m \ge 2$ edges, the proof above computes the deficiency from the partition into singletons. The formalization uses two of the edges instead.`

The fifth round's rule is that the simpler argument wins unless there is a good reason. By that rule
this note is either a debt (the formalization should follow the text, and the note goes) or it is
missing its reason. A later chapter that copies it will learn to write the difference down and not
to remove it.

Also of this family, outside a note: the parenthesis at 418-420 (1.3 N3) is a remark on another
chapter's notation, set in the body of a proof.

### Round 5: nothing unused; nothing that needs the Lean

The lemma on moving one side has one statement, and the chapter uses all of it (399-406). The
clause on independent normals in `lem:pencil-d-projective-transport` (327-328) is used at 403-404.

**B1 (breaks). The rank count of step (4), 501-508 and 521-523, shows the formalization's carrier
and is longer than the overview's.**

- 502-508: `Let $Z$ be the space of motions of the realization of $G$, and $Z'$ the space of the screw assignments on $V(G)$ that satisfy the hinge constraints of the realization of $G/\{u, w\}$ (\cref{def:hinge-constraint}). The body $w$ is on no edge of $G/\{u, w\}$, so none of these constraints involves $S(w)$. The ranks of the two realizations are $D|V(G)| - \dim Z$ and $D|V(G)| - \dim Z'$ (\cref{def:rigidity-matrix}).`
- 521-523: `The map $S \mapsto S(w) - S(u)$ takes $Z'$ onto the space of screws, of dimension $D$, since $S(w)$ is free in $Z'$, and its kernel is $Z$.`

Twenty lines earlier the reader was told (480-481) `It has $|V(G)| - 1$ bodies (\cref{lem:reduction-measure})`. By the chapter's own definition (179-180) the rank of the realization of `$G/\{u, w\}$` is then `$D(|V(G)| - 1)$` minus the dimension of its space of motions. The formula `$D|V(G)| - \dim Z'$` is right, but only because `$Z'$` is taken on `$V(G)$` with `$S(w)$` free, and the citation of the definition does not give it. "The body `$w$` is on no edge of `$G/\{u, w\}$`" treats `$w$` as a body of the contraction that is kept without edges. That is a sentence for someone who knows how the contraction is carried in the Lean. The overview makes the same count in two sentences, with `$w$` gone (`pencil-theorem.tex` 1433-1440): a motion of `$G$` has `$S_u = S_w$`, so restriction to the bodies other than `$w$` is a bijection onto the motions of the contraction, the two spaces have one dimension, and `$G$` has one body more. The fifth round's second rule (the simpler argument wins) was made about this very proof; the proof now argues by motions, as asked, but through the device and not through the restriction.

**N1 (near). 325-326:** `is a pencil realization of $G$ in dimension $d$, whose rigidity rows span a space of the same dimension.` The paragraph that announces the lemma says `a pencil realization of the same rank` (312-313). The statement has the wording of the definition's formal form.

**N2 (near). The parallel-edges lemma is more general than its one use, and the proof pays for it.** It is applied once, to a loopless `$G$` (622-633). The statement allows loops, so the proof carries 472-474 `among them $e$ and $f$, and the loops of $G$ at $u$ and at $w$, if there are any`, 490-491 `every other edge of $H$, $f$ among them`, and 512-514 `The hinge constraint of an edge of $H$ holds for $S$, as both of its ends are $u$ or $w$`. The sentence at 451-452 (1.3 B1) is there to tell the reader about this generality.

**N3 (near). 627-631:** `It is loopless: an edge of $G$ that does not join $u$ and $w$ has an end $x$ outside $\{u, w\}$, which is also an end of it in the contraction. Its other end is distinct from $x$ in $G$, and in the contraction it is the same body or $u$, so it is still distinct from $x$.`
This is the third time the fact is given (153-155: `in step~(4) every edge between $u$ and $w$ is contracted, so that none becomes a loop`; 446-447: `it is loopless when $G$ is`), and the only time it takes four lines. It follows the ends of an edge one at a time, as a formal proof would. The clause at 153-155 is the whole argument.

**N4 (near). A lemma is cited for a count.** 480-481: `It has $|V(G)| - 1$ bodies (\cref{lem:reduction-measure})`, one line after `with the end $w$ replaced by $u$`.

**N5 (near). 366-369:** `So the span of $b_u$ and $g b_v$ is a two-dimensional subspace of $\Pi_u \cap g\Pi_v$, and it defines the hinge of the cut edge (\cref{lem:pencil-d-two-pencil-extension}).` The statement has no cut and no edge. The sentence reads as a remnant of the second statement dropped at the fifth round; the cut lemma says the same at 404-407, where it is used.

**N6 (near). One fact, two citations.** 204: `Every motion has $S(u) = S(v)$ (\cref{lem:theorem-55-base})`. 510-511: `Every $S \in Z$ has $S(u) = S(w)$, as the hinges of $e$ and $f$ are linearly independent (\cref{lem:rank-parallel-full}).` Both say that two independent hinges between two bodies give them one screw. I could not open either lemma; one of the two citations is probably the right one for both places.

### Round 6: objects do not act

No sentence of the kind the PI quoted is left. "The loops" (542-551) is clean: every verb there has
"we", a passive, or a condition that holds. Maps take and exchange, hinges lie in and pass through,
edges join: those are the defined senses. What sits near the line is one family, in which a piece of
the text is the agent.

**N1 (near). A subsection applies and adds.** 26-29: `The last subsection applies the theorem to the four lemmas and adds the loops (\cref{thm:pencil-d-realization-theorem}).`

**N2 (near). An application realizes.** 582-584: `It remains to apply the induction (\cref{thm:pencil-reduction}) to the lemmas of its four cases, which realizes every loopless multigraph, and then to add the loops (\cref{lem:pencil-d-loop-case}).` Also, an induction is applied to a property and not to lemmas. "It remains to check the four cases of `thm` for this property, by the four lemmas, and then to add the loops."

**N3 (near). A lemma gives a graph a realization.** 617-618: `Then \cref{lem:pencil-d-cut-case} gives $G$ a realization at the deficiency rank`; the same at 604, 608, 632, 638, and 166-167, 313-314. The reworded overview writes "By ..., `$G$` has ..." in the same places (`pencil-theorem.tex` 1404-1407, 1502-1505).

**N4 (near). A step removes.** 266-268: `One of them removes the interior bodies of a chain, a path whose interior bodies have degree two, and the graph that is left can have a bridge.` 270-271: `the step of the induction at it removes the chain`.

**N5 (near). A lemma writes; a formalization finds.** 419-420 `which writes`; 226 `The formalization finds`, 230 `The formalization bounds it`, 238 `The formalization uses two of the edges`. The preceding chapter's notes, written after the round, use the same idiom ("The formalization states", "proves"), so this one seems to be accepted.

---

## 2. Same family, not named by the six rounds

**2.1 The same sentence twice.** Four pairs, each within sixty lines.

- 375-377 `There the incidences $g b_v \in \Pi_u$ and $b_u \in g\Pi_v$ mean that $u$ and $v$ are mutually incident after the move.` and 431-433 `the incidences $g b_v \in \Pi_u$ and $b_u \in g\Pi_v$ mean that $u$ and $v$ are mutually incident after the move`. The first is in the proof of a lemma that has no bodies `$u$` and `$v$`.
- 548-550 `Both ends of a loop are in one part of every partition, so a loop is never among the edges that join different parts.` and 568-570 `Both ends of a loop are in one part of every partition, so the edges that join different parts of a partition are the same in $G$ and in $G - L$.`
- 403-404 `Its normals are independent at every pair of adjacent bodies where they were.` and 427-429 `If both given realizations have independent normals at adjacent bodies, so does the moved realization of $G[V_2]$`. The first comes before the paragraph headed `Independent normals`.
- The looplessness of the contraction, three times (1.5 N3).

**2.2 An opener that gives the whole proof.** Round 2 asked each subsection to open with what its case uses and builds. "The loops" opens (546-551) with every step of the proof that follows (565-572), in the same words. The lemma's proof then has nothing new but the choice of the hinge. The opener of step (4) (447-450) does the same more briefly. An opener can say what is built and from what, and leave the argument to the proof.

**2.3 A paragraph whose point comes fourth: 43-55.** It opens `One reading changes from \cref{sec:pencil-theorem-reduction}.` and says what changes only at 49-52: `The condition of \cref{sec:pencil-theorem-reduction} that adjacent bodies have distinct points is replaced here by the condition that they have linearly independent normals, that is, distinct panels`. The two sentences between are about something that does not change (one framework, described by subspaces or by points). The PI read this paragraph at the fifth round and the rounds file records no verdict. Point first: "This chapter proves claim (b) in the form with linearly independent normals at adjacent bodies (`def`); the overview argues the form with distinct points. At `$d = 3$` the two forms are equivalent (`lem`)."

**2.4 A proof step in the closing remark: 574-577.** `At $d = 3$ the hinge is a line of the panel through the point of $v$. In dimension $d$ it is a $(d-2)$-flat of the panel that contains the $(d-3)$-flat $\Pi_v^{\perp}$. Such flats exist, as $\Pi_v$ has dimension three.` The last sentence is what the proof needed at 562-563, where a two-dimensional subspace `$B$` of `$\Pi_v$` containing `$b_v$` is taken with no word on why there is one. Base case (1) gives the reason where it is used (188-190).

**2.5 The closing paragraph "At `$d = 3$`" is inside each proof and is not proof.** It is promised at 54-55 and ends all eight proofs after the induction's own (219-222, 292-297, 345-347, 371-377, 431-437, 533-537, 574-577, 642-644). Being inside the proof, it has drawn in other things: notes on where a lemma is used (373-377), a repeated sentence (2.1), a proof step (2.4), and in three places a last sentence that is about dimension `$d$` and not `$d = 3$` (221-222, 536-537, 575-577). The reader of a proof expects its last sentence to finish the argument. After the proof, as the preceding chapter places its comparisons (`pencil-realizations.tex` 234-238, 411-414), the paragraph could not collect these.

**2.6 Sentences about the text's past or about a question from off the page.** 272-275 ("either": 1.2 B1). 451-452 (1.3 B1). 43 ("changes"). 466-467 ("here ... without minimality": 1.3 B2). 66-67: `(\cref{rlem:pencil-theorem-cross-incidences}; the term is defined in \cref{sec:pencil-theorem-prelim})`, a pointer to a definition that the same sentence has just given in full.

**2.7 Places are named by position.** The subsections have no labels, so the chapter refers to them as "the next four subsections", "the next subsection", "the last subsection" (15-29), and 543-545: `In the theorem of the next subsection, $G - L$ is realized first, for the set $L$ of loops of $G$, and in the lemma here each loop of $L$ is given a hinge at its body.` The theorem and the lemma have labels and can be cited. The preceding chapter labels its subsections.

**2.8 One thing under two names, and declarations repeated.**

- The cut edge is `$uv$` at 304 and `$e$` at 397. The generic body is `$v$` at 373-375 (`the normals $b_v$ and the subspaces $\Pi_v = p_v^{\perp}$`, in a lemma where `$v$` is one fixed end) and `$w$` at 403 and 431.
- 207 `$D - (D - 1)m$` and 475 `$D - m(D - 1)$`.
- 277 title `A simple two-edge-connected graph`, 279-280 statement `simple two-edge-connected multigraph`.
- "Hinge" is used for the extensor: 190-193 `Their hinges $C_1 = C_{B_1}$ and $C_2 = C_{B_2}$ lie in the panel of $b$, pass through $\Pi^{\perp}$, and are linearly independent`; 414 `Every hinge is nonzero`. The preceding chapter keeps the hinge (a flat) and its extensor apart in its definitions (47-53, 115-122).
- After `Throughout, $K$ is a field, $d \ge 3$ and $D = \binom{d+1}{2}$` (31), every statement says `Let $d \ge 3$` (171, 279, 319, 352, 382, 456, 555, 588) and three proofs say `Let $D = \binom{d+1}{2}$` (178, 392, 467-468). Each statement carries its own binder, as a formal declaration does.
- 152-159 is three unrelated remarks in one paragraph: the smaller multigraphs are loopless; base case (2) is the overview's hypothesis; where the comparison with Katoh and Tanigawa is.

---

## 3. Citations of the preceding chapter, `pencil-realizations.tex`

Checked and matching: `def:pencil-d-realization` as summarized at 33-37; `def:pencil-d-rank-hypothesis` (39-41, and each later use); `def:pencil-d-distinct-realization`, with the phrase "linearly independent normals at adjacent bodies" as that definition has it (51-52, 174-175, 281-282, 388-389, 591-592); `lem:pencil-d-rank-agrees-three` at 294 and 644; the wording of "mutually incident" (64-66 against `pencil-realizations.tex` 80-83); the symbols `$b_v$`, `$\Pi_v$`, `$C_B$`, `$C_e$`, `$S(u)$`, and the verbs "lies in the panel" and "passes through". **No part number is cited wrongly, because none is cited.**

**3.1 "Reading" where the preceding chapter (and the overview) now say "form". Line 43:** `One reading changes from \cref{sec:pencil-theorem-reduction}.` The preceding chapter has a subsection "The deficiency rank, and the two forms of claim (b)" and says there (441-445) that the first form, linearly independent normals at adjacent bodies, is the one that "the reduction and the induction on lifted pictures prove". It keeps "read" for the lifted point of a body (75-79), which three of this chapter's four cases do not have. The overview speaks of "the first form of claim (b)" for this chapter (3850-3852). So the word for what changes here is "form", and the preceding chapter has already said which form this chapter proves.

**3.2 The definition at `$d = 3$` has a name now. Lines 46-48:** `At $d = 3$ the flat $\Pi_v^{\perp}$ is a point $p_v$ of the panel $\pi_v$ of $v$, and the realization is a pencil realization as in \cref{sec:pencil-theorem-statement} (\cref{lem:pencil-d-agrees-three}).` The preceding chapter calls it a *pencil realization with points* (`def:pencil-panel-realization`, 181-192), and `lem:pencil-d-agrees-three` is stated with that name (208-220). The chapter under read never uses the name. The same holds at 292-294, where "those with distinct points at adjacent bodies" are, in the preceding chapter's terms, pencil realizations with points at the deficiency rank with distinct points at adjacent bodies (`def:pencil-distinct-realization`).

**3.3 The lemma cited for the polarity is the equivalence, not the polarity. Lines 52-54:** `At $d = 3$ the polarity exchanges the two conditions and preserves the rank (\cref{lem:pencil-d-rank-agrees-three}).` In the preceding chapter the polarity is `lem:pencil-self-dual` (373-381), and that the polar has the same rank is the sentence after it (411-413, by `lem:screw-map-rows`). `lem:pencil-d-rank-agrees-three` (522-532) says that a multigraph has a realization of one kind exactly when it has one of the other; the polarity is in its proof. The preceding chapter also now tells apart two relations at `$d = 3$` (67-79): one framework with two descriptions, and the polarity, which gives another framework. The paragraph 43-55 passes from the first (45-48) to the second (52-54) without saying so. (Also "preserves the rank" here, "keeps the rank" in the overview, "has the same rank" in the preceding chapter.)

**3.4 `lem:pencil-d-two-pencil-extension` has three parts, and is cited seven times with none.** The preceding chapter says which the reduction uses (567-569): "The reduction uses parts (1) and (3) of the lemma". By site: 63 all three; 193 parts (1) and (3); 216 part (1); 369 part (1); 407 part (1); 494 parts (1) and (3); 562 part (1). The one use of part (2) is uncited: 304-307, `a hinge for $uv$ corresponds to a two-dimensional subspace of $\Pi_u \cap \Pi_v$ that contains $b_u$ and $b_v$, and there need not be one` (it is the reason for the move, not a step, so the preceding chapter's sentence still holds).

**3.5 "The four constructions" (57) are listed in the preceding chapter and not here.** `pencil-realizations.tex` 558-561: "the edges of a multigraph on two bodies, the edge across a cut, parallel edges, and a loop". Against this chapter's own 19-20 see 1.2 N1.

**3.6 Pointers that pass over the preceding chapter.** The chapter never cites `sec:pencil-realization` or any of its subsections, though that chapter now comes just before it and cites this one by section twice (30, 558).

- 31-33: `We use the pencil realizations in dimension $d$ of \cref{sec:pencil-theorem-every-dimension}.` They are now defined in `sec:pencil-d-realization`.
- 66-67: `the term is defined in \cref{sec:pencil-theorem-prelim}`. It is now also defined in the preceding chapter's opening (80-83), which calls part (2) at `$d = 3$` "the lemma on mutually incident bodies" (570-571).
- 57-63 restates what `sec:pencil-extension` proves, and cites the lemma but not the subsection whose first paragraph describes this chapter's use of it.

**3.7 "Deficiency rank" is defined with emphasis in both chapters** (here 37-41, there 451-453), and the two are not quite one definition: there `def:pencil-d-rank-hypothesis` defines what it is for *a multigraph* to have a pencil realization at the deficiency rank; here 39-41 `a pencil realization at the deficiency rank is one of this rank` makes it a property of a realization. Both uses occur below (124-125 the first, 483-484 the second). Harmless, but one of the two paragraphs should defer to the other.

---

## 4. Judgment

The chapter's frame is sound and is what a later chapter should copy: the induction stated as a theorem with its base cases first, the table, one subsection for each case in the theorem's order, and the short paragraph that names the lemmas a step uses. A later chapter should not copy what has grown around the proofs: the closing "At `$d = 3$`" paragraph placed inside each proof (it has collected a repeated sentence, notes on use and one proof step), the opener that tells the whole proof before the lemma (the loops), and a formalization note that records that the Lean argues differently without a reason, which the fifth round's rule would settle in the Lean. It should not copy the rank count of step (4), where a space of screw assignments on `$V(G)$` stands in for the contraction's motions and the overview's two sentences would do. And it should not copy the return to words: after the theorem says "smaller" by `$|V(H)| < |V(G)|$`, its proof, the statements of the lemmas and the whole application say it by "fewer bodies" and "at least three bodies". The opening paragraphs (31-67) need one pass against the rewritten preceding chapter before anything is modelled on them: "form" for "reading", the name "pencil realization with points", part numbers, and which four constructions are meant.
