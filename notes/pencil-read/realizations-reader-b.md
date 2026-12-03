# Second read of `pencil-realizations.tex` (reader B)

Read against `exemplar-rounds.md` and `pencil-reduction.tex`, with `pencil-theorem.tex` consulted
where the chapter cites it. Line numbers are those of `pencil-realizations.tex` unless a file is
named. Quotes are the source text, joined across line breaks.

## Verdict in brief

The chapter has taken in rounds 1, 2 and 6 of the exemplar: there is no induction to misorder, every
subsection opens with what it is for and who uses it, and almost no object acts. "Mutually incident"
is used as the PI settled it, everywhere. What is left is the matter of rounds 3 and 5.

- **Round 3.** Three words carry more than one meaning each: "form" (five senses), "polar" (three,
  and used 260 lines before it is defined), and the coined kind-name "pencil realization with
  points". The chapter's first paragraph depends on the first of them and cannot be parsed at its
  last sentence (lines 12 to 18).
- **Round 5.** Several statements and clauses are in the shape of the Lean and nothing in the
  chapter uses them. Most have one root: the two incidence relations ("lies in the panel", "passes
  through") are defined on extensors by the existence of a factorization, as the Lean has them, and
  not on hinges as subspaces, which is how the chapter's own prose argues (lines 153 to 156).
- **Four sentences are not true as written** (lines 9 to 12, 20 to 21, 29 to 30, 252 to 254).

Counts are at the end.

---

## 1. Round by round

### Round 1. An induction states its base cases first; sizes in symbols

The chapter has no induction, so the rule in its first sense has nothing to break. Two places are in
its family.

**1.1 (near the line), lines 383 to 390.** The proof of `lem:pencil-self-dual` announces "two facts",
does not label them, splits on $C = 0$, and then says "both cases":

> "If $C = 0$, then $*C = 0$, which lies in every panel and passes through every vector. Let
> $C \neq 0$. In both cases $C = v_0 \vee v_1$ for two vectors $v_0$ and $v_1$, which are linearly
> independent as $C \neq 0$. In the first case $x$ lies in their span, and in the second they lie in
> $x^{\perp}$."

The reader has just been given the cases $C = 0$ and $C \neq 0$ and reads "both cases" as those. The
cases meant are the two facts of lines 384 to 386. Labelling the facts (a) and (b) where they are
stated, as the exemplar numbers its cases, removes it.

**1.2 (near the line), lines 744 to 746 against 841 to 845, and 787 to 789, 701.** Sizes are in words
in the one subsection where two definitions must be compared term by term. Condition (ii) with
points is in words:

> "(ii) at every body $v$, the normals $n_w$ of the bodies $w$ of degree at least three in the closed
> neighbourhood of $v$ are linearly independent;"

and condition (ii) in dimension $d$ is in symbols, with a set $S$ and the bound $4 - |S|$. The lemma
that follows from them is in words throughout: "at most three bodies of the closed neighbourhood of
$v$ have degree at least three" (787 to 789). "Closed neighbourhood" occurs 32 times and "degree at
least three" 12 times, with no symbol for either. The PI's "Both here and throughout perhaps"
applies: a symbol for the closed neighbourhood and for its bodies of degree at least three would let
(ii) be stated the same way in both definitions.

### Round 2. A reader can tell where each section is going

What passes: all six subsections open with what they define or prove and with who uses it (88 to 99,
348 to 358, 438 to 449, 558 to 572, 721 to 734, 940 to 951). Lines 353 to 358 ("The lemma is used
twice. … No step of the inductions uses it.") and 567 to 572 are as good as anything in the exemplar.

**2.1 (breaks), lines 20 to 21.** The sentence that should give the chapter its order:

> "The chapter is in the order in which \cref{sec:pencil-theorem} uses its results."

It is not in that order. In the overview, nondegeneracy is defined in the statement subsection
(`pencil-theorem.tex` 153 to 166), before the polarity; the cycles come before the lemma on mutually
incident bodies (589 against 612); and the definitions in dimension $d$ come last (3098). Here
nondegeneracy is fifth, after the polarity; the cycles are sixth, after the lemma on mutually
incident bodies; and the definitions in dimension $d$ are first. "Its results" is also ambiguous
between the chapter and the overview. The exemplar's "The chapter is in the order of the induction" names an order the reader
already holds; this sentence fills the same slot with an order that is not there. The true order is
one of dependence (definitions, the polarity, then each comparison that needs it, the example last),
and saying that would serve.

**2.2 (breaks), lines 240 to 277.** `rem:pencil-d-strongest` opens with no sentence before it. It
follows "In particular the two descriptions have the same rank." (238) and begins:

> "Consider the conditions that the hinges at each body lie in a common flat and contain a common
> flat."

The subsection's opening (88 to 99) does not announce it. Its subject, why the definition is this
one, was begun at 161 to 174 and is resumed here 70 lines and one lemma later. In this chapter only
the note at 197 to 198 cites it.

**2.3 (breaks), lines 878 to 886.**

> "Each of the three conditions is \emph{open}: there are finitely many polynomials in the
> coordinates of the normals and of bases of the subspaces such that the condition holds exactly
> where at least one of them is nonzero."

A term is defined and a fact proved, and the chapter does not say what uses either. Nothing in the
chapter does. (The sentence is also loose: "bases of the subspaces" does not say whether of $\Pi_w$
or of $\Pi_w^{\perp}$, and the bases used four lines on are those of $\Pi_w^{\perp}$.)

**2.4 (near the line), lines 687 to 705.** `lem:pencil-closed-nbhd-det` has a lead-in that says where
it is used ("\Cref{rem:pencil-parameter-count} uses it"), but neither the subsection's opening (558
to 572) nor the order paragraph (27 to 31) mentions it, and the subsection's title does not cover
it. Its only user is a remark of another chapter.

**2.5 (near the line), lines 416 to 434.** The paragraph on Whiteley's sheetworks sits between the
lemma and the next subsection. Its purpose is given only as "\Cref{sec:pencil-theorem-sources}
compares the lemma with …", and its point is its last two sentences (431 to 434).

**2.6 (near the line), lines 279 to 309 against 484 to 510.** The lemma "Realizations with
independent adjacent normals" is in the first subsection, 200 lines before the definition
"Independent normals at adjacent bodies" and the paragraph that draws its consequence (506 to 510).
The topic is treated in two places, as the two moving lemmas were in the exemplar before round 2.

**2.7 (near the line), line 161.** "The subspaces $\Pi_v$ are part of the data." opens a paragraph
whose purpose the reader learns at its last sentence (see 2E below).

### Round 3. Coined or undefined terms; sentences missing words or not parseable

What passes: "mutually incident" is an adjective of two bodies at every use (80 to 83, 286, 570, 656,
682, 710, 772, 793), and "cross-incidences" appears nowhere in the text.

**3.1 (breaks), "form".** The word has five senses, and the opening paragraph uses two of them in
consecutive sentences.

- The $d = 3$ reading of a definition in dimension $d$: "with the definition of
  \cref{sec:pencil-theorem-statement} as its form at $d = 3$" (11 to 12); "in the form of
  \cref{sec:pencil-theorem-statement}" (64); "in the form of claim (c) and in dimension $d$" (32).
- The pair (definition in dimension $d$, definition with points): "And the comparisons of the two
  forms at $d = 3$ are proved." (12); "The two forms are related in two different ways." (67);
  "compares the two forms at $d = 3$" (33 to 34).
- The pair (independent normals, distinct points): "The two forms of claim (b) are equivalent" (15);
  441 to 447; the subsection title at 436.
- "In the polar form" (566).
- "in the form with distinct panels at adjacent bodies" (945 to 946).

Line 11 says the statement's definition *is* the form at $d = 3$; line 12 says the two forms at
$d = 3$ are *compared*. The lemma titled "The two forms in dimension three" (522) then proves one
equivalence in the second sense, by "It is one framework" (537), and one in the third, by the polar.
The distinction the reader needs (one framework with two descriptions, against a second framework
that is its polar) is stated once, at 67 to 75, in the middle of a paragraph on symbols.

**3.2 (breaks), lines 16 to 18.**

> "The nondegenerate realizations of claim (c) are the polars of those of the theorem in every
> dimension at $d = 3$ (\cref{lem:pencil-d-nondegenerate-three})."

"The theorem in every dimension" is a name, with no reference at this first use, and "in every
dimension at $d = 3$" reads as a contradiction. This is the sentence of the chapter closest to the
PI's "I don't understand this sentence". A replacement that shows the fault: "At $d = 3$ the
nondegenerate realizations of claim (c) are the polars of the nondegenerate realizations in
dimension three (\cref{def:pencil-d-nondegenerate})." The name recurs at 357, 449, 732 and 931; only
931 gives its reference.

**3.3 (breaks), line 360.**

> "The polarity exchanges hinges only at $d = 3$, as Tay and Whiteley observe"

Words are missing: exchanges hinges with what? The overview has the sentence whole: "only in
$3$-space does projective duality take a hinge structure to a hinge structure"
(`pencil-theorem.tex` 3619 to 3620). Here: "The polarity takes hinges to hinges only at $d = 3$".

**3.4 (breaks), "pencil realization with points" (22 uses).** The kind-name is coined at 183 to 184
with its two halves apart ("A \emph{pencil realization} of a multigraph $G$ \emph{with points}"),
and "with" is also the chapter's ordinary word for naming the data. So the term cannot be told from
the phrase:

> "it has a \emph{pencil realization with points at the deficiency rank}" (462 to 463)

> "exactly when it has a pencil realization with points at the deficiency rank with distinct points
> at adjacent bodies" (529 to 531)

> "let a pencil realization of $G$ with points $p$ be given" (695)

> "exactly when it is a pencil realization with normals $b_v$, for some points" (218 to 219)

In the first the points seem to be at the deficiency rank; the second has "with points … with
distinct points"; in the third "with points $p$" is the kind and the data at once; in the fourth the
kind is to be inferred from "for some points". This is the PI's "still feels obscure … Can we come
up with a better term" of round 3.

**3.5 (breaks), "polar".** Used at 150 ("We describe a pencil realization by its polar"), defined at
411 ("We call the realization of the lemma the \emph{polar} of the given one"). Between and after,
it has three senses: the orthogonal of a subspace (151 to 156, 237, 371); a way of describing a
realization in dimension $d$ that is not itself a realization ("its polar" at 150, "the polar form"
at 566); and the polar realization at $d = 3$ (411 on, 543, 895). At 821 the reader cannot tell
which is meant (3.6).

**3.6 (breaks), lines 821 to 823.**

> "They are the conditions (i) to (iii) on the polar of the realization at $d = 3$, whose points are
> the vectors $b_v$ and whose panels are the planes $\Pi_v$."

The subject is the conditions in dimension $d$; the predicate is a statement at $d = 3$. "At
$d = 3$" hangs, and "polar" is in the third sense one paragraph after a definition list in the
first. A replacement that shows the fault: "They are chosen so that at $d = 3$ they are conditions
(i) to (iii) of \cref{def:pencil-nondegenerate} for the polar realization, whose points are the
vectors $b_v$ and whose panels are the planes $\Pi_v$ (\cref{lem:pencil-d-nondegenerate-three})."

**3.7 (breaks), lines 404 to 406 and 317 to 319.** Two pronouns with the wrong nearest antecedent.

> "The extensor $C_e$ passes through $p_v$, so $*C_e$ lies in the panel with normal $p_v$. It lies
> in the panel with normal $n_v$, so $*C_e$ passes through $n_v$."

"It" is $C_e$, and reads as $*C_e$. ("The extensor $C_e$ also lies in the panel with normal $n_v$,
so …".)

> "This gives (1), as $u$ and $v$ lie in the closed neighbourhoods of both. Its hinges at the edges
> are those of the panel-hinge framework, so its rows are too."

"Its" is the framework of (1), last named six lines up in the statement.

**3.8 (breaks), lines 439 to 440.**

> "This subsection defines the rank of their statements, in dimension $d$, and the condition of
> claim (b) in its two forms."

Statements have no rank. Meant: the rank that their statements name, the deficiency rank.

**3.9 (near the line), lines 297 and 366 to 370.** "The panel-support extensor $C(b_u, b_v)$" is used
in a lemma's statement at 297 with a reference and no gloss; what it is (the extensor of a basis of
$b_u^{\perp} \cap b_v^{\perp}$) is said 70 lines later, at 368 to 370. And $C(b_u, b_v)$ is never
related to the $C_B$ of `lem:pencil-d-two-pencil-extension`, though it is $C_B$ for $B$ the span of
$b_u$ and $b_v$ up to a scalar: "a nonzero multiple of $C(b_u, b_v)$" (305 to 306) and "a nonzero
multiple of $C_B$" (601) are two notations for one statement.

**3.10 (near the line), lines 127 and 184.** "A hinge-coplanar panel realization" is an earlier
chapter's term, cited and not glossed. Both definitions of the chapter are stated as it "together
with" further data, and what a pencil realization consists of is said after the definition, at 136
to 140 ("So a pencil realization in dimension $d$ consists of …"). That unpacking is the readable
definition.

**3.11 (near the line), "degree" (744 to 748, 787 to 789).** Not defined for a multigraph. With
parallel edges allowed, the reader cannot tell whether it counts edges or neighbours, and lines 764
to 766 ("unless $v$ has two distinct neighbours") depend on which.

**3.12 (near the line), line 771.** "Conditions (ii) and (iii) can hold only for few bodies" does
not say what the paragraph then shows (each can be asked of at most three bodies of a closed
neighbourhood).

**3.13 (near the line), lines 687 to 688.** "The first of these two statements is an equation on the
points wherever a closed neighbourhood has four members." The two statements are the two halves of
the sentence before, and "is an equation on the points" is short for "gives an equation that the
points satisfy".

**3.14 (near the line), lines 864 to 866.** "so the subspaces of four of them would meet in the
nonzero vector $b_v$, against (ii)" omits "of degree at least three", which is what (ii) is about;
the next sentence supplies it.

**3.15 (near the line), lines 555 and 586.** The title "A hinge in two pencils" uses "pencil" as a
noun for the hinges allowed at one body. The text never does: its one use is "a pencil of lines
through a point in a plane" (157 to 158).

**3.16 (near the line), line 28.** "once its two ends have their panels and flats": the flat of a
body is introduced at 142 to 145. The paragraphs on conventions (38 to 83) give the panel and
$\Pi_v$ and not the flat, where the exemplar's gives it (`pencil-reduction.tex` 35 to 36).

**3.17 (near the line), lines 103 to 104 and 315.** "Containing a flat is the dual condition." is
loose (dual in what sense is not said). "its span contains $\Pi_v^{\perp}$" (315): an extensor has
no span; the span of its vectors is meant.

**3.18 (near the line), lines 168 to 170.** "Two bodies joined by two edges have a realization of
rank $D$ only with such edges: in two distinct panels both hinges are the flat where the panels
meet". "In two distinct panels" stands for "if the two bodies have distinct panels".

**3.19 (near the line), terms from elsewhere with a reference only.** "lifted point" (75 to 77),
"infinitesimally rigid" (958), "rigidity rows" (459). Each passes for a reader who has the overview
open.

### Round 4. A formalization note is prose, not a slot

None of the four notes (194 to 199, 335 to 343, 468 to 482, 664 to 675) is a filled frame; each can
be read. Three sit near the line, and the fault of three of the four is in what they report (round
5).

**4.1 (near the line), lines 664 to 675.** Seven short declaratives, one fact of the Lean each. The
first has no referent for its object:

> "The formalization proves the statement at $d = 3$ twice."

Which statement is learned from the next sentence. "It says that" (672 to 673) refers to "one half
of the second theorem". Of the four notes this is the nearest to the note of round 4.

**4.2 (near the line), lines 335 to 343.** "also at the labels that are not edges of $G$" (for
"including"), and the last sentence, "With it every hinge is nonzero, as a hinge-coplanar panel
realization requires", needs the Lean to follow: a reader of the text has no hinge at a non-edge.

**4.3 (near the line), lines 195 against 480.** "The formalization states this definition in every
dimension $d$" and, of the definitions at the deficiency rank, "The definitions with points are
stated at $d = 3$, for every $d'$". Different definitions are meant, and the reader has to work that
out.

### Round 5. Statements that nothing uses; sentences for a reader who knows the Lean

**5.1 (breaks), lines 118 to 122 and 386 to 387.**

> "The zero extensor is the extensor of every linearly dependent family of $d - 1$ vectors, so it
> passes through every subspace of dimension at most $d - 2$. The definitions below therefore
> require separately that the extensor of a hinge be nonzero."

By lines 47 to 51 a hinge is a $(d-2)$-flat and its extensor is "a nonzero element of the screw
space", so in the text a hinge has no zero extensor. The paragraph is about the Lean, where a
framework assigns any element of the exterior power. And the definitions below do not visibly
require it: "nonzero" is not in `def:pencil-d-realization`, and comes in through "hinge-coplanar
panel realization". The same holds of "If $C = 0$, then $*C = 0$, which lies in every panel and
passes through every vector." (386 to 387), a case the lemma never meets.

**5.2 (breaks), lines 283 to 285, 303 to 307, 329 to 330, 677 to 680.** Part (2) of
`lem:pencil-d-point-configuration` states, under the hypothesis of independent normals, an incidence
that the text says three times does not need it:

> "The second part includes an incidence that holds in every pencil realization, whatever its
> normals" (283 to 285)

> "This part does not use the independence of $b_u$ and $b_v$." (329 to 330)

> "In dimension $d$ it gives $b_u \in \Pi_v$ and $b_v \in \Pi_u$ at adjacent bodies $u$ and $v$, the
> incidence of the second part of \cref{lem:pencil-d-point-configuration}." (678 to 680)

So the fact is proved twice, its general form has no number, and its numbered form has a hypothesis
that the lemma's own lead-in disowns. This is the packaging of the Lean. See also 2F below.

**5.3 (breaks), lines 300 to 302.**

> "Its rigidity matrix (\cref{def:rigidity-matrix}) has the rows of the panel-hinge framework on $G$
> with normals $b$ (\cref{def:panel-hinge-framework})."

Nothing in the chapter uses the clause, the chapter does not say what does, and "the panel-hinge
framework on $G$ with normals $b$" is not glossed.

**5.4 (breaks), lines 383 to 399 against 153 to 156.** The proof of `lem:pencil-self-dual` takes 17
lines of factorizations ($v_0 \vee v_1$, $w_0 \vee w_1$, a zero case). The chapter has the argument
in two lines already, in dimension $d$:

> "A hinge at $v$ is a subspace $A$ of dimension $d - 1$ with
> $\Pi_v^{\perp} \subseteq A \subseteq b_v^{\perp}$, and its polar $A^{\perp}$ is a line with
> $b_v \in A^{\perp} \subseteq \Pi_v$." (153 to 156)

With "So $*$ takes the extensor of a line to the extensor of the polar line" (370 to 371), the lemma
is this sentence at $d = 3$. The proof follows the Lean where the text has the simpler argument,
which is the case of the PI's "the simpler argument wins".

**5.5 (breaks), lines 664 to 675.** The note reports a duplicate: the statement at $d = 3$ is proved
twice, the second proof "does not use part (2)", and "The proofs of the later chapters use one half
of the second theorem", a half that is one line (an extensor in $n^{\perp}$ through $p$ has
$p \cdot n = 0$, as 203 to 205 already argue). By the PI's answer in round 5 this is a statement to
drop or to schedule, not one to describe.

**5.6 (breaks), lines 265 to 277 with 194 to 198.** The second paragraph of the remark is about "the
condition of \cref{def:pencil-panel-realization} read in dimension $d$". That definition says "Let
$d = 3$"; only the formalization reads it in dimension $d$, and "Every result uses it at $d = 3$"
(196). So the paragraph and its example in $K^5$ serve a generality of the Lean that nothing uses.
The paragraph also stops before its point: "and no line lies in all three" (275 to 276) is not
followed by what that shows.

**5.7 (breaks, or near: the PI's test was whether the exposition uses it), lines 953 to 959.**
`lem:cycle-pencil-realization`: "No later proof uses the lemma." (949). The overview cites it once
(`pencil-theorem.tex` 589). Its statement is in the Lean's terms and not the chapter's: "that is
infinitesimally rigid" (958), turned into "the deficiency rank" only after the proof (987 to 988);
"in the form with distinct panels at adjacent bodies" (945 to 946) is in the lead-in and not in the
statement. And the lead-in says the count holds for $m \le 6$ while the lemma has $3 \le m \le 4$,
with no word on why it stops at four.

**5.8 (near the line), lines 468 to 482.** The note describes an argument $d'$ and ends "Every
theorem takes $d' = d$". A generality that no theorem uses.

**5.9 (near the line), lines 210 to 211 and 225 to 226.** `lem:pencil-d-agrees-three` lets
$p_v \in K^4$ be zero ("So $\Pi_v$ is three-dimensional exactly when $p_v \neq 0$"), though
$x^{\perp}$ was defined for nonzero $x$ only (42 to 43). The equivalence carries the side conditions
of two Lean structures; a reader would take $p_v \neq 0$.

**5.10 (near the line), line 785.** "Let $G$ be a finite multigraph": the one place the chapter says
"finite", in a lemma that needs it no more than the others.

**5.11 (near the line), line 379.** "the framework on $G$ with the hinges $*C_e$
(\cref{thm:projective-invariance})": the reader cannot tell what a theorem is cited for in the
middle of a construction. (The exemplar cites a definition at the same place,
`pencil-reduction.tex` 324.)

**5.12 (near the line), lines 459 to 460, 464 to 465, 753, 852 to 853.** "whose rigidity rows span a
space of dimension …" for "of rank …", four times, after "The rank of the realization is the rank of
its body-hinge framework" (141 to 142). The exemplar has the phrase once.

**5.13 (near the line), lines 145 to 148.** "The definition can also be read at $d = 2$. …" Nothing
uses it, and "Throughout … $d \ge 3$" (38).

**5.14 (near the line), lines 701 to 704.** "there is a nonzero polynomial in the coordinates of the
vectors $p_w$ that vanishes at the points of every pencil realization of $G$ with points": the
existence statement of the Lean, after the determinant has already been displayed.

**5.15 (near the line), lines 862 to 863 and 413 to 414.** "and write $(b, \Pi)$ for it": the
notation does not occur again in the chapter. "The polar of the polar has the normals and the points
of the given realization.": nothing uses it.

### Round 6. Objects do not act

The chapter is close to clean; the exemplar's rewording has been followed.

**6.1 (breaks), lines 875 to 876.**

> "so a bound of that size would exclude every edge between two such bodies from $d = 4$ on."

A bound excludes edges. ("Under a bound of that size no nondegenerate realization could have two
adjacent bodies of degree at least three, from $d = 4$ on.") The overview has the like, "a bound
that fell with $d$ would exclude them" (`pencil-theorem.tex` 3137 to 3138).

**6.2 (breaks), lines 341 to 342.** "as a hinge-coplanar panel realization requires": the definition
requires, not the realization.

**6.3 (near the line), "says" with a condition or an incidence as subject.** "At $d = 3$ it says
that adjacent bodies are mutually incident" (286); "Then it says that the three points do not lie on
a line" (765 to 766); "condition (ii) … says that the normals …" (921 to 922); "It says that a
nonzero extensor …" (672 to 673). The idiom is common, but the exemplar as signed off has no "says"
at all.

**6.4 (near the line), "gives" and "exchanges" with a structure as subject.** "A body-hinge
framework on $G$ gives each edge $e$ the extensor $C_e$" (52 to 53); "how a lifted picture gives a
pencil realization" (282 to 283); "A jointed sheetwork gives each sheet a plane" (419 to 420); "Its
polar exchanges the sheets and the joints" (421 to 422). In the exemplar the subjects of "gives" are
lemmas and a table.

**6.5 (near the line), line 252.** "Such realizations do not reach the deficiency rank". The
exemplar does not use "reach".

**6.6 (near the line), lines 34 and 944 to 945.** "The last realizes the cycles"; "The lemma of this
subsection realizes the two shortest cycles". A subsection and a lemma realize. (The exemplar has
"we realize", and once "which realizes" of an application.)

---

## 2. The same family, not named in the six rounds

### 2A. Sentences not true as written

- **Lines 252 to 254.** "Such realizations do not reach the deficiency rank
  $D(|V(G)| - 1) - \operatorname{def}_d(G)$". False as a general statement: the text itself gives
  the rank $(D-1)(|V(G)| - 1)$, "less than the deficiency rank whenever
  $\operatorname{def}_d(G) < |V(G)| - 1$" (259 to 261), and a tree has
  $\operatorname{def}_d = |V(G)| - 1$. The qualification comes seven lines after the claim.
- **Lines 29 to 30.** "Every case of the reduction uses this description". Base case (2) does not
  (`pencil-reduction.tex` 284 to 298). The exemplar says "In each of the four constructions" (57),
  and this chapter says it rightly at 558: "In each construction of the reduction".
- **Lines 9 to 12.** "Each definition is given in every dimension $d \ge 3$ …, with the definition
  of \cref{sec:pencil-theorem-statement} as its form at $d = 3$." True of the pencil realization.
  Not true of nondegeneracy, whose definition in dimension $d$ at $d = 3$ is the statement's with
  the points and the panels exchanged, as lines 16 to 18 then say.
- **Lines 20 to 21.** The order sentence (2.1).
- **Line 60 (near).** "The symbols are those of \cref{sec:pencil-theorem}." The sections that this
  chapter details write $a \wedge b$, $y_1 \wedge \cdots \wedge y_{d-1}$ and "Plücker vector"
  (`pencil-theorem.tex` 52, 371, 3085); this chapter writes $x_1 \vee \cdots \vee x_{d-1}$ and
  "extensor", and $S(u)$ for the overview's $S_u$.

### 2B. One thing said several times

- "A nonzero extensor determines the span of its vectors … (the argument of
  \cref{lem:decomposable-extensor-span-unique}, with $d - 1$ vectors in place of two)": 115 to 117,
  321 to 323, 626 to 629. The fact is used three times and stated nowhere as a result. A reader will
  ask where it is proved.
- One framework with two descriptions at $d = 3$: 67 to 72, 93 to 94, 176 to 179, 234 to 238.
- Two bodies joined by two edges, worked out afresh each time: 168 to 170, 261 to 263, 516 to 520.
- "A loop is an edge whose two ends are one body, so a multigraph with a loop has …": 504 to 506 and
  760 to 762, word for word, and again at 857 to 858.
- Two lines of a plane meet: 949, 974 to 975, and "Indeed" at 975 to 977.

### 2C. Passages that defend the definitions against alternatives

Four passages argue against a definition that the reader has not proposed. They read as the history
of how the definitions were chosen.

- 170 to 174: "A weaker definition would require only that the normals of each closed neighbourhood
  lie in a three-dimensional subspace."
- 240 to 277: the remark on weaker and stronger conditions.
- 512 to 520: "Neither of the two conditions is part of the definition of a pencil realization, for
  two reasons."
- 871 to 876: "The bound $4 - |S|$ does not depend on $d$. … a bound of that size would exclude …".

Each is sound; the first and the last do not say why anyone would want the alternative. In the
source, and not in the rendered text, the comments at 829 to 832 and 888 name a workbook, a
"candidate C2-same" and "the PI's choice after session 1".

### 2D. Sentences about the text

- 416 to 419: "\Cref{sec:pencil-theorem-sources} compares the lemma with Whiteley's jointed
  sheetworks … The comparison is as follows."
- 988 to 990: "The proof of \cref{lem:cycle-normals} takes the normals to be standard basis
  vectors".
- 75 to 79: "In \cref{sec:pencil-theorem} the lifted point of a body is read … In the later chapters
  it is read as …". Needed, but it is about three texts, and it is where the chapter's main
  distinction is lodged (2E).

### 2E. Paragraphs whose point comes last, or in the middle

- **60 to 83.** The paragraph opens "The symbols are those of \cref{sec:pencil-theorem}." Its point
  is at 67: "The two forms are related in two different ways. First, one framework has both
  descriptions … Second, the polarity takes a pencil realization … to another framework". It ends,
  with no break, on the definition of "mutually incident" (80 to 83). Three subjects, and the one
  the whole chapter turns on is second.
- **161 to 174.** Opens "The subspaces $\Pi_v$ are part of the data." What that means (the flats
  cannot be recovered from the normals when panels coincide) is to be assembled from the example in
  the last sentence. "Part of the data" is the Lean's way of speaking.
- **265 to 277.** The point is never stated (5.6).
- **416 to 434.** The point is the last two sentences.

### 2F. Order of the formalization, not of the argument

- The fact the chapter uses most, that adjacent bodies of a pencil realization are mutually
  incident, has no number. It is in prose at 677 to 685, cited ahead of itself as
  "(\cref{sec:pencil-extension})" at 287 and 425, by its subsection again at 776, and as
  "\cref{lem:pencil-d-two-pencil-extension} at $d = 3$" at 710 and 794. Its form in dimension $d$ is
  a clause of a lemma about independent normals (5.2).
- The first subsection runs definition, definition, definition, lemma, remark, lemma. The remark
  separates `lem:pencil-d-agrees-three` from its neighbours and is cut off from 161 to 174, which
  began its subject.

### 2G. Symbols used for two things

- $v_0, v_1$ and $w_0, w_1$ are vectors at 366 to 399, in a proof that then says "Let $v$ be an end
  of an edge $e$" (404); $v_0, \dots, v_{m-1}$ are bodies at 961 and $w_1, \dots, w_4$ bodies at
  696.
- $S$ is a screw assignment at 257 and a set of bodies at 825 and 841.
- The vector that spans $\Pi_v^{\perp}$ is $p_v$ at 71 and 210 to 211 ("$\Pi_v = p_v^{\perp}$") and
  $n_v$ at 550 and 891 to 892 ("$\Pi_v = n_v^{\perp}$"). The polarity is why, but the lemma at 889
  does not say so, and a reader who has learned $\Pi_v = p_v^{\perp}$ stops there.
- $C(b_u, b_v)$ and $C_B$ (3.9).
- $e_0, e_1$ are basis vectors at 339, in a sentence about edges and edge labels.

### 2H. Smaller quirks

- "at $d = 3$" (35 times) and "in dimension three" (20 times) fall in one clause: "So at $d = 3$ a
  pencil realization in dimension three and a pencil realization with points are one framework"
  (234 to 235); "Let $d = 3$. A multigraph has a pencil realization at the deficiency rank in
  dimension three" (524 to 525).
- Parts of a lemma are "the first part", "the second part" at 282 to 283 and 680, and "part (2)",
  "parts (1) and (3)" at 567 to 569 and 677.
- `lem:pencil-feasible-hub-conditions` (785) has no "Let $d = 3$", where every other lemma at
  $d = 3$ has (210, 375, 524, 695, 891, 955).
- Five of the six subsections signpost in one frame: "This subsection defines" (88), "proves" (350),
  "defines" (439), "describes" (563), "defines" (722).

---

## 3. Departures from the exemplar's shape

| Element | Exemplar | This chapter | A fault? |
|---|---|---|---|
| Opening | "gives the details of … It adds two things." | The same frame (4 to 18) | The frame fits less well. Its first "thing" is not true of every definition (2A), and its second is the sentence of 3.2. |
| Order paragraph | "in the order of the induction", an order the reader holds | "in the order in which \cref{sec:pencil-theorem} uses its results" (20 to 21) | Yes (2.1). The frame was kept and the content is not true. |
| "Throughout" | 11 lines; defines the deficiency rank | 21 lines (38 to 58); does not, though the remark uses "the deficiency rank" at 252, 200 lines before 452 | Small. |
| The change of reading | Its own paragraph, opening "One reading changes from …" | Inside the paragraph on symbols (67 to 79) | Yes. This is the chapter's main distinction. |
| A table | Case, lemma, smaller multigraphs | None | Reads as a gap. Three descriptions run through the chapter ($(b, \Pi)$ in dimension $d$; normals and points of the same framework at $d = 3$; the polar), and four notions each have a version in each (realization, at the deficiency rank, the condition of (b), nondegenerate). A table of these, with the lemma that relates each pair, would do here what the table of cases does there, and would settle "form". |
| Subsection openings | Open on the mathematics ("In step~(3) we realize …") | Open on the text ("This subsection defines …"), five of six | Not in itself. Each does say where its results are used, which is what round 2 asked. |
| Formalization notes | One, on how two steps of a proof differ, built as "the proof above … The formalization … instead" | Four, none on a proof; each on a statement that the Lean has more generally, or twice | The prose is not the fault. The content is: three of four record something that nothing uses (5.5, 5.6, 5.8). |
| "At $d = 3$" closings | Every proof of a case ends with one, and the opening says so (54 to 55) | One of the two proofs in dimension $d$ (648 to 662). Elsewhere the reading at $d = 3$ is before the statement (286 to 287, 820 to 827), after it (234 to 238, 677 to 685, 930 to 932), or the statement is at $d = 3$ | Not a fault, given the subject. But the chapter does not say which results are in dimension $d$ and which at $d = 3$ only, and the reader meets "Let $d = 3$" nine times without having been told. |
| A remark | None | One, 38 lines, in the first subsection | See 2.2. |
| The end | The theorem | An example that "no later proof uses", ending on "At $m = 4$ the point of $v_i$ is $e_{i+2}$" | Acknowledged in the text (35 to 36, 949). The PI may still ask (5.7). |

---

## 4. Judgment

The PI's rounds would be shorter here than on the exemplar, perhaps two or three in place of six:
rounds 1, 2 and 6 have little left to find and no note is a slot, and what remains is the matter of
rounds 3 and 5, the two that took a second exchange on the exemplar. The first comment would be on
the first paragraph, at lines 12 to 18, and it would be round 3's "I don't understand this
sentence", of "the polars of those of the theorem in every dimension at $d = 3$", with the question
behind it of what "the two forms" are. The next would be on "pencil realization with points at the
deficiency rank with distinct points", and then round 5's question of why the cycles lemma, the
statement proved twice and the zero extensor are in the text when nothing uses them. Moving lines 67
to 79 into the opening as a paragraph of their own, with a table of the three descriptions, would
answer the first two before they are asked.

---

## Counts

| Heading | Breaks | Near the line |
|---|---|---|
| Round 1 (base cases, symbols) | 0 | 2 |
| Round 2 (where it is used) | 3 | 4 |
| Round 3 (terms, missing words) | 8 | 11 |
| Round 4 (notes are prose) | 0 | 3 |
| Round 5 (nothing uses it; the Lean) | 7 | 8 |
| Round 6 (objects do not act) | 2 | 4 |
| **Section 1 in all** | **20** | **32** |

Section 2: 8 groups, 32 places (5 sentences not true as written, one of them also 2.1; 5 repeated
things; 4 defended alternatives; 3 sentences about the text; 4 buried points; 2 of order; 5 of
symbols, one of them also 3.9; 4 smaller quirks). Section 3: 10 elements compared, 4 read as faults
(the order paragraph, the change of reading, the missing table, the content of the notes).
