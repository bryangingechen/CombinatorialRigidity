# The realizations chapter: a third reader, for organization (Phase 45d, 32 (e), 2026-12-18)

A cold read of `blueprint/src/chapter/pencil-realizations.tex` at `d1bf00d6`, commissioned at the
PI's read of the opening and the first subsection (`item30-the-pi-read.md`, *The realizations
chapter's opening and first subsection*). The reader was given the chapter, the overview's four
sections that it details, and Katoh and Tanigawa 2011 and Jackson and Jordán 2010 for calibration.
It was not given the PI's words, the coordinator's diagnosis, `blueprint/AUTHORING.md`, the other
notes or the git history, and it was asked for organization, emphasis, proportion and notation, not
for compliance with the writing rules. The report is as returned, but for the local path of its
scratch copy of the rewrite.

Reader's report on blueprint/src/chapter/pencil-realizations.tex (read-only; nothing in the
repository was touched; both reference PDFs were readable).

## 1. Where I stalled, lines 1 to 420

- **4–15.** The chapter is introduced by pointing at three sections of another chapter and listing
  four items of equal weight. The one structural fact I needed is squeezed into "each definition in
  dimension d is compared with that of ...": every notion exists twice, once in dimension d (normals
  b_v and planes Π_v, the form that is proved) and once at d = 3 (normals and points, the form of
  the theorem). "Compared" does not say with what outcome. I learned the outcome (two pairs are
  literally the same thing, two are exchanged by the polarity) only from the table at 1367–1404.
- **17–46.** One 30-line paragraph with 13 cross-references walks through six subsections at uniform
  weight. By "the fifth subsection ends with an equation on the points of a closed neighbourhood,
  which Remark ... uses" I was retaining nothing. "The subsections are in the order of dependence"
  tells me how the file is sorted, not how the mathematics is organized. At 34–35 "their normals and
  subspaces" uses "subspaces" as a name before anything has been called that.
- **48–52.** The conventions omit what I needed next: the projective dictionary in dimension d (a
  k-flat is a (k+1)-dimensional subspace), the polar, the symbol ∨. These arrive one at a time in
  running text at 74, 79–80, 91–92 and 132–137.
- **57–71.** A third roadmap of the same subsection (after 17–23 and the overview). Seventy-one
  lines in there is still no mathematics. I cannot use "the two necessary conditions of a
  nondegenerate realization use it" at this point.
- **73–86.** I re-read 81–86. Line 73 says a hinge is a flat with a nonzero extensor. Lines 81–86
  say a framework "has an element C_e of the screw space at each edge", which "can be zero in the
  panel-hinge frameworks of the earlier chapters". So is a framework a family of flats or of
  vectors, and what is a hinge with zero extensor? "Panel-hinge framework" here also does not match
  the overview's (a plane at each body containing its hinges). At 79–81 I am told ∨ is the
  overview's ∧, the first of several notation changes against the overview (S(u) for S_u at 188;
  n_v; b_v).
- **88–89.** A one-sentence paragraph makes "hinge" mean both the flat and its extensor. From here
  on I had to decide at each occurrence which was meant ("the extensor C_e of the hinge of every
  edge", "a hinge is nonzero", "a nonzero extensor determines its hinge").
- **91–103.** "An extensor lies in the panel with normal n" is defined before "panel" is.
  "Hinge-coplanar panel realization" is new to me and is not tied to the term I know (it is Katoh
  and Tanigawa's panel-hinge framework with the panels chosen). I now hold three near-identical
  names. I could not tell why incidence of a flat with a hyperplane is defined through
  factorizations of an element of an exterior power.
- **105–118.** A displayed definition of "C passes through A". I stopped to work out that it says
  "the hinge contains A". I could not tell why this is the first displayed definition when its twin
  ("lies in the panel") was a clause of prose.
- **120–131.** This paragraph tells me the two phrases just defined mean "hinge ⊆ n^⊥" and "A ⊆
  hinge", then discusses the zero extensor, which I was not thinking about. "The definitions below
  require it through that definition" took two readings.
- **132–139.** "The common subspace ... is the polar Π_v^⊥ of a three-dimensional subspace Π_v": why
  name the flat by its polar? The reason comes only at 173–183. Also, in Katoh–Tanigawa (p. 668) and
  Jackson–Jordán (p. 584) Π is the panel, and I read Π_v as the panel for several lines.
- **141–156.** The definition is one seven-line sentence assembled from two terms defined elsewhere,
  with "at each body v" twice and v rebound as "each end v of e". I could not see the condition
  without going back to 96–100 and 112–117.
- **158–171.** 158–166 restates the definition unfolded, which is the definition I wanted. Then d =
  2 (166–171), although d ≥ 3 throughout. "Dimension two is in the range of the embedding of a lower
  dimension" is unintelligible without a lemma of a later chapter.
- **173–183.** This is where I understood the definition: Π_v^⊥ ⊆ A ⊆ b_v^⊥, and on polars b_v ∈ A^⊥
  ⊆ Π_v, a pencil of lines through a point in a plane. It is the third paragraph after the
  definition and is offered as a "description". The hinge gets a letter here for the first time. b_v
  is "the normal" at 159 and "the point" at 179; Π_v is "a three-dimensional subspace" at 160 and
  "the plane" at 179.
- **185–195.** Motions and rank interrupt the passage from the definition to its d = 3 case. Z(G, C)
  and R(G, C) are introduced and never used again in the chapter. The last sentence says nothing.
- **197–217.** A second displayed definition, almost word for word the first. I compared them line
  by line to find the three differences. Both are called "pencil realization", so at d = 3 there are
  "a pencil realization in dimension three" and "a pencil realization", officially different until
  237.
- **219–235.** The formalization note separates the definition from the sentence at 228 whose "then"
  refers to it. 228–235 mixes the picture (one good sentence), a fine point about bodies with no
  edge, and "which is why the two definitions have one name".
- **237–270.** The lemma's statement cost the most effort in the subsection, and its content is
  (p^⊥)^⊥ = Kp. I had to keep apart "pencil realization in dimension d with normals b_v and
  subspaces Π_v" and "pencil realization with normals b_v and points p_v" (the normal was n_v thirty
  lines earlier). The "Consequently" sentence is the same statement with "some". 268–270 says it a
  third time. Lead-in, lemma, proof and afterword take 43 lines.
- **272–297.** Degree, N[v] and N_{≥3}[v] as a displayed definition, a sentence that adjacency is
  symmetric, and nine lines on bodies of infinite degree. Nothing uses degree or N_{≥3} until 1135.
- **299–305.** "Whatever their normals": I do not know what this excludes.
- **307–344.** The lemma is clear, and it is the first result of the chapter. Nothing marks it as
  the fact the examples, the necessary conditions and the two-pencil lemma rest on; it has the same
  weight as the lemma at 237. The proof takes 20 lines for "Π_v^⊥ ⊆ A_e ⊆ b_w^⊥, so b_w ∈ Π_v".
- **356–417.** A paragraph announces a remark, summarizes it and says no proof uses it. The remark
  is then 56 lines, the longest item of the subsection, and is three remarks. Its first sentences
  (364–367) needed two readings. The subsection ends on a counterexample to a definition nobody
  proposed.

Fine as written: the statement at 307–323, the sentence at 346–348 (the picture that matters, placed
as a trailing remark), and the content of 173–183.

## 2. Classification, lines 54 to 420

- 57–71 paragraph: cut; two sentences suffice.
- 73–86: main line as a conventions paragraph of about 8 lines; the clause on zero C_e goes to the
  formalization note.
- 88–89: cut; give the flat a symbol instead.
- 91–103: compress to one sentence (the hinges at v lie in b_v^⊥, Katoh and Tanigawa's panel-hinge
  framework).
- 105–118, definition "extensor through a subspace": a paper would not display it or have it; it is
  how the encoding states an inclusion. Formalization note.
- 120–131: cut from the main line; "a nonzero extensor determines its hinge" is one clause of the
  conventions, the rest is formalization note.
- 132–139: main line (conventions), three lines and one display.
- 141–156, definition in every dimension: main line, displayed, in the unfolded form of 158–166.
- 158–166: merge into the definition. 166–171 (d = 2): cut; one sentence where the embedding lemma
  is stated.
- 173–183: main line; move to directly after the definition.
- 185–195: compress to two sentences before the definition; drop Z and R.
- 197–200: main line as is.
- 202–217, definition by points: compress. One sentence would do; a short display is defensible
  because the theorem is stated in these terms.
- 219–226 note: aside, keep.
- 228–235: first sentence main line; the body with no edge is a footnote; last sentence cut.
- 237–266, lemma and proof: compress to two sentences; a paper would not display it. Katoh and
  Tanigawa's analogue (framework versus the map c, p. 668) is one "Conversely" sentence.
- 268–270: cut.
- 272–275 and 277–285, definition of closed neighbourhoods: not displayed in a paper; N[v] is one
  clause of the conventions, and degree and N_{≥3}[v] move to the nondegeneracy subsection with the
  note at 289–297.
- 287: cut.
- 299–305: compress to one sentence ("mutually incident" is already in the overview).
- 307–323, mutual incidence: main line, displayed, this size. Proof 324–344: compress to three
  lines.
- 346–348: main line; promote.
- 350–354 note: aside.
- 356–360: cut.
- 362–417 remark: aside, 10 to 15 lines among remarks at the end of the chapter; the rank
  computation at 377–387 is one sentence.

About 75 of the 364 lines are main line at their present size.

## 3. The causes

Yardstick. Katoh–Tanigawa define a framework in one sentence, a motion in one sentence with one
displayed condition, and rigidity in one sentence (§2.3, p. 653). A panel-hinge framework takes two
sentences and a parenthesis, nonparallel one sentence and a footnote, the parametrization by normals
one paragraph (§5.1, p. 668). Jackson–Jordán define a framework and its motions in two sentences
(§3.3, p. 578), "hinge-coplanar" in one (p. 583), "non-degenerate" in one and a panel-and-hinge
framework in four (§7, p. 584). Neither paper has a displayed definition; side points are footnotes.
Every recurring object has a symbol (p(e), C(p(e)), R(G,p), Z(G,p), Π_{G,p}(v), c(v)), and the
symbols are used. Each class is defined once, in the language of flats and hyperplanes.

1. **The text describes the encoding and then translates back to the object (organization).** The
   object is a flat A_e with Π_v^⊥ ⊆ A_e ⊆ b_v^⊥. The text defines conditions on an element C_e that
   may be zero (88–89, 93–95, 105–118), spends 120–131 undoing that, states the definition through
   those terms (141–156), restates it (158–166), and reaches the inclusion as commentary at 176.
   Proofs re-extract the flat each time (329–331, 478–480, 989–994). The unit of exposition is the
   Lean declaration: the node at 105 exists because a predicate does, the "Consequently" clause and
   the d = 2 sentence because a second and third pin do, and five notes list "the pins, in order".
2. **Two vocabularies are kept apart and compared concept by concept (organization).** Dimension d
   with (b, Π) and d = 3 with (n, p) each get a definition under one name, then a lemma that they
   agree (202–270). The pattern repeats for the deficiency rank (571–591), claim (b) (615–638,
   756–794) and nondegeneracy (1121–1352). The dictionary appears only as the last thing in the
   chapter. So at every sentence I must know which vocabulary I am in and which letter is the
   normal.
3. **Emphasis is flat and proportion is inverted (proportion).** In 54–417 the unused remark has 62
   lines with its announcement, the tautological lemma 43, the notes 22. The formula that is the
   definition has one line inside a commentary paragraph, and the picture at 346–348 three. There
   are 58 lines of roadmap before the first definition. Asides sit in the main line (d = 2, bodies
   without edges, the zero extensor, other chapters' notation). "No proof uses" occurs four times in
   the chapter.
4. **Words where formulas belong; symbols introduced and not used; letters that change role
   (notation).** "Passes through" and "lies in the panel with normal" occur 48 times for two
   inclusions. "With normals ... and subspaces/points ..." occurs 30 times. Properties are 15-word
   phrases. The hinge as a flat has no symbol. Meanwhile Z(G,C) and R(G,C) are never used, (C, b, Π)
   twice, π_v four times. The normal is b_v (141), n_v (202), b_v again (243); at 1311 n_v spans the
   flat. Π_v is the panel's letter in both source papers and in the project's own earlier definition
   of a panel-hinge framework.
5. **Dependency order instead of topical order, in self-contained nodes (organization and voice).**
   Three statements about the hinge of one edge sit in subsections 1, 3 and 5 (307, 671, 906 and
   965), and 1049–1055 then derives the first two from the third. Each environment restates its
   context ("Let d ≥ 3" or "Let d = 3" 19 times; N[v] re-explained at 318 and 685). There are 48
   cross-references in 54–418, one per 60 words. The connective prose is about the document ("the
   subsection closes with", "the next lemma shows") rather than about what matters.

## 4. The opening, and the chapter's organization

After one reading of 1–52 I know that the chapter details three overview sections, that it has six
subsections, that things are defined "in dimension d" and at d = 3 and "compared", and a list of
lemma numbers. I do not know what the object is, why there are two versions, how the comparisons
come out, which results the later chapters use, or the conventions.

An opening should say, in this order:

1. The object, in one display: hinges A_e, normals b_v, planes Π_v ∋ b_v, with Π_v^⊥ ⊆ A_e ⊆ b_v^⊥;
   on polars, lines through the point b_v in the plane Π_v; at d = 3, Π_v = p_v^⊥ gives the
   definition of the theorem.
2. Why two forms, and the table of 1367–1404 moved here, with the sentence that this is how the
   theorem follows from the theorem in every dimension.
3. The facts the later chapters use and where: mutual incidence (examples, necessary conditions),
   the hinges available to an edge (the reduction), hinges determined by independent normals (lifted
   pictures), openness of nondegeneracy (claim (c)).
4. One sentence on what is optional.
5. The conventions gathered: K, d, D, flats, polars and their three properties, ∨, S(u), N[v],
   def_d.

I would regroup by topic. This order is still an order of dependence.

1. **Pencil realizations in dimension d.** Conventions, the definition as two inclusions, the polar
   form, the points at d = 3. (Now 73–270.)
2. **The hinge of an edge.** One proposition: for given (b_u, Π_u) and (b_v, Π_v) the possible
   hinges are the B^⊥ for lines B with b_u, b_v ∈ B ⊆ Π_u ∩ Π_v, distinct B giving independent
   extensors. Corollaries: mutual incidence and the picture of 346–348; the existence criterion;
   with independent normals the hinge is b_u^⊥ ∩ b_v^⊥, and conversely (b, Π) with the incidences is
   a realization. (Now 299–348, 648–742 and 868–1055.)
3. **Properties of a realization.** The deficiency rank, distinct adjacent panels, nondegeneracy in
   dimension d, its openness, the bound |N_{≥3}[v]| ≤ 3. (Now 566–646 and 1212–1296.)
4. **Dimension three.** The polarity lemma; distinct panels against distinct points; nondegeneracy
   against that of claim (c); the two necessary conditions; the theorem from the theorem in every
   dimension. (Now 419–525, 756–794, 1121–1210, 1298–1404.)
5. **Examples and remarks, not used later.** The cycles, the determinant relation, stronger and
   weaker conditions, Whiteley's sheetworks. (Now 356–417, 527–545, 796–866, 1057–1095.)

Reasons: the hinge facts are stated once; the comparison of d with 3 happens once, after the objects
exist; the reader can see what may be skipped. I would not put d = 3 first, as the overview has done
that.

## 5. Notation

To introduce (none clashes with either chapter unless noted):

- **A_e for the hinge as a flat**, C_e its extensor. Both conditions become Π_v^⊥ ⊆ A_e ⊆ b_v^⊥, and
  "passes through" and "lies in the panel" disappear from the mathematics. A is already the ad hoc
  letter for a hinge at 174, 330, 478 and 991, and is unused in the overview.
- **Use the triples.** (C, b, Π) in dimension d and (C, n, p) at d = 3, with the standing
  identification Π_v = p_v^⊥, and the polar written (∗C, p, n); ∗ is the chapter's own symbol (452).
  The lemma at 457 becomes "(C, n, p) is a pencil realization, so (∗C, p, n) is one, of the same
  rank".
- **A noun for Π_v.** "The plane of v", "normals and planes"; the overview already says "the plane
  Π_v" (its 3165, 3261, 3410). Add one sentence that Π_v is not the panel, which Katoh–Tanigawa
  write Π_{G,p}(v).
- **Adjectives on a realization, not predicates on G:** "at the deficiency rank", "with distinct
  adjacent panels", "with distinct adjacent points" (the overview's wording), each defined in one
  sentence.
- **Two names for the two nondegeneracies.** At d = 3 they are different conditions on one object,
  told apart only by "in dimension d" with d = 3 (1104–1106). I suggest "nondegenerate" for claim
  (c) and "polar-nondegenerate" for the condition on (b, Π).
- **Fixed letters.** At d = 3 always (n; p) for the realization in hand and (p; n) for its polar; in
  dimension d always (b; Π). The lemma at 1303 would use (b, p), not (b, n).
- **One convention for projective words** (k-flat; a point x means Kx), stated once.
- A symbol for the deficiency rank is optional. r_d(G) is free as written, but the overview uses a
  bare r locally (its 3266, 3494).

Not worth it as used: Z(G, C) and R(G, C) (189–195); π_v, unless it becomes the panel b_v^⊥ in every
dimension, as the overview has it at d = 3; N_{≥3}[v] at 283, 850 lines before its first use. The
two notices that the overview writes ∧ and S_u (79–80, 188–189) are a cost each time; one convention
across both chapters would be better.

## 6. Rewrite of lines 54 to 271

```latex
\subsection{The definition of a pencil realization}
\label{sec:pencil-d-realization}

We define pencil realizations in dimension $d$, the form in which the
later chapters prove the theorem, and check that at $d = 3$ they are
the pencil realizations of \cref{sec:pencil-theorem-statement}.

\emph{Flats and polars.} A \emph{$k$-flat} is a subspace of $K^{d+1}$
of dimension $k + 1$: points, lines, planes and hyperplanes are the
flats with $k = 0$, $1$, $2$ and $d - 1$. For a subspace $A$ of
$K^{d+1}$, the \emph{polar} $A^{\perp}$ is the space of the vectors
orthogonal to every vector of $A$, and $x^{\perp} = (Kx)^{\perp}$ for a
vector $x$. The dot product is nondegenerate, so
\[
  \dim A^{\perp} = d + 1 - \dim A, \qquad
  (A^{\perp})^{\perp} = A, \qquad
  A \subseteq B \iff B^{\perp} \subseteq A^{\perp}.
\]
The polar of a point is a hyperplane, that of a $(d-2)$-flat is a line,
and that of a $(d-3)$-flat is a plane.

\emph{Frameworks.} A body-hinge framework on $G$ in dimension $d$ gives
each edge $e$ a \emph{hinge} $A_e$, a $(d-2)$-flat. Its \emph{extensor}
is $C_e = x_1 \vee \cdots \vee x_{d-1}$ for a basis
$x_1, \dots, x_{d-1}$ of $A_e$ (\cref{def:extensor}), a nonzero element
of the screw space $\bigwedge^{d-1} K^{d+1}$, which has dimension $D$.
Here $\vee$ is the product that \cref{sec:pencil-theorem} writes
$\wedge$, and at $d = 3$ the extensor of a line is its Pl\"ucker
vector. The hinge determines $C_e$ up to a nonzero scalar, and $C_e$
determines the hinge (\cref{lem:decomposable-extensor-span-unique}). A
\emph{motion} is a map $S$ from the bodies to the screw space with
$S(u) - S(v) \in K C_e$ at every edge $e$ with ends $u$ and $v$
(\cref{def:hinge-constraint}), and the \emph{rank} of the framework is
$D|V(G)|$ minus the dimension of the space of motions
(\cref{def:rigidity-matrix}). We write $C$ for the framework.

\begin{definition}[Pencil realization]
  \label{def:pencil-d-realization}
  A \emph{pencil realization} of a multigraph $G$ in dimension $d$ is a
  triple $(C, b, \Pi)$: a body-hinge framework $C$ on $G$, with hinges
  $A_e$, a nonzero vector $b_v \in K^{d+1}$ at each body $v$, and a
  three-dimensional subspace $\Pi_v$ of $K^{d+1}$ at each body $v$,
  such that $b_v \in \Pi_v$ at every body $v$, and
  \[
    \Pi_v^{\perp} \;\subseteq\; A_e \;\subseteq\; b_v^{\perp}
    \qquad \text{at every edge $e$ and each end $v$ of $e$.}
  \]
  The hyperplane $b_v^{\perp}$ is the \emph{panel} of $v$, and $b_v$ is
  its \emph{normal}. The $(d-3)$-flat $\Pi_v^{\perp}$ is the \emph{flat}
  of $v$, and $\Pi_v$ is the \emph{plane} of $v$. The \emph{rank} of
  $(C, b, \Pi)$ is the rank of $C$.
\end{definition}

So every hinge at $v$ lies in the panel of $v$ and contains the flat of
$v$, and the flat lies in the panel, as $b_v \in \Pi_v$. The second
inclusion alone says that the framework is a panel-hinge framework in
the sense of Katoh and Tanigawa, with a panel chosen at each body
(\cref{def:coplanar-panel-realization}). On polars the two inclusions
read
\[
  b_v \;\in\; A_e^{\perp} \;\subseteq\; \Pi_v :
\]
the polars of the hinges at $v$ are lines through the point $b_v$ in
the plane $\Pi_v$, a pencil of lines, in every dimension. This is the
\emph{polar form} of the realization, and the reason why we record the
panel by its normal and the flat by its polar: the later chapters
choose the points $b_v$ and the planes $\Pi_v$, and build the hinges
from them (\cref{sec:pencil-theorem-every-dimension}). From $d = 4$ on
the lines $A_e^{\perp}$ are not hinges, so the polar form is not a
framework. The plane $\Pi_v$ is not the panel of $v$, which Katoh and
Tanigawa write $\Pi_{G,p}(v)$.

Let $d = 3$. Every three-dimensional subspace of $K^4$ is $p^{\perp}$
for a nonzero vector $p$, unique up to a scalar. Then
$(p^{\perp})^{\perp} = Kp$, and $b \in p^{\perp}$ exactly when
$p \cdot b = 0$. So with $\Pi_v = p_v^{\perp}$ the flat of $v$ is the
point $p_v$, and \cref{def:pencil-d-realization} becomes the definition
of \cref{sec:pencil-theorem-statement}, in which
\cref{thm:pencil-realization-theorem} is stated.

\begin{definition}[Pencil realization in dimension three, by points]
  \label{def:pencil-panel-realization}
  Let $d = 3$. A \emph{pencil realization} of a multigraph $G$
  \emph{with normals $n_v$ and points $p_v$} is a triple $(C, n, p)$: a
  body-hinge framework $C$ on $G$, with hinges $A_e$, and nonzero
  vectors $n_v, p_v \in K^4$ at each body $v$, such that
  $p_v \cdot n_v = 0$ at every body $v$, and
  \[
    p_v \;\in\; A_e \;\subseteq\; n_v^{\perp}
    \qquad \text{at every edge $e$ and each end $v$ of $e$.}
  \]
  The plane $\pi_v = n_v^{\perp}$ is the \emph{panel} of $v$, and $p_v$
  is its \emph{point}.
\end{definition}

Every hinge at $v$ is a line through the point $p_v$ in the panel
$\pi_v$ (\cref{fig:pencil}). By the paragraph before the definition,
for nonzero vectors $p_v$ the triple $(C, n, p)$ is a pencil
realization with normals $n$ and points $p$ exactly when $(C, n, \Pi)$,
with $\Pi_v = p_v^{\perp}$, is a pencil realization in dimension three,
and every pencil realization in dimension three is of this form
(\cref{lem:pencil-d-agrees-three}). It is one framework, with one rank,
and at $d = 3$ we use the two notations for it without comment. At a
body with an edge, the incidence $p_v \cdot n_v = 0$ follows from the
two inclusions. We require it at every body, so that the normals and
the points have symmetric roles under the polarity
(\cref{sec:pencil-duality}).

\begin{fmlnote}
  The formalization records a framework by the elements $C_e$ of the
  screw space, and does not require them to be nonzero. It states
  $A_e \subseteq b_v^{\perp}$ as: $C_e$ is $x_1 \vee \cdots \vee
  x_{d-1}$ for vectors $x_i$ of $b_v^{\perp}$
  (\cref{def:genuine-hinge-realization}). It states
  $\Pi_v^{\perp} \subseteq A_e$ as: $C_e$ is $x_1 \vee \cdots \vee
  x_{d-1}$ for vectors $x_i$ whose span contains $\Pi_v^{\perp}$
  (\cref{def:extensor-through-flat}). With $C_e \neq 0$ these are the
  two inclusions, as a nonzero extensor determines the span of its
  factors. The zero extensor satisfies both for every $b_v$ and
  $\Pi_v$, so $C_e \neq 0$ is required as well. The two definitions are
  two predicates. The second is stated in every dimension $d$, with
  $n_v$ and $p_v$ in $K^{d+1}$, and every result uses it at $d = 3$;
  from $d = 4$ on its condition is weaker than that of
  \cref{def:pencil-d-realization} (\cref{rem:pencil-d-strongest}).
\end{fmlnote}
```

Why the restated definitions are equivalent: a nonzero C_e with a factorization in b_v^⊥ is the
extensor of a (d−2)-flat A_e ⊆ b_v^⊥; a nonzero extensor determines the span of its factors (the
lemma cited at 123), so a factorization whose span contains Π_v^⊥ (or p_v) has span A_e; conversely
a basis of A_e witnesses both of the chapter's conditions and gives C_e ≠ 0. The chapter states this
equivalence itself at 120–125. The data are the same: a family of nonzero extensors C_e, with A_e
the flat each determines.

Kept displayed: the two definitions of a pencil realization (labels def:pencil-d-realization and
def:pencil-panel-realization). Folded into prose:

- def:extensor-through-flat, into the formalization note.
- lem:pencil-d-agrees-three: its proof is the paragraph "Let d = 3 ...", its two statements the
  sentence after the second definition.

Cut: the d = 2 sentence, Z and R, and lines 88–89. Both folded labels are still cited and carry Lean
pins, so if the dependency graph needs them as environments they can stand as bare statements after
the note, at a cost of about 20 lines. In my outline the first two paragraphs (28 lines) would move
to the chapter's opening.

Line count: 218 before (200 without the 18 lines of \lean, \leanok and \uses, which the rewrite
omits), 125 after (108 without the formalization note). Words: 1731 before, 1009 after.

## 7. The same problems after line 420

1. **547–646.** Three displayed definitions for three adjectives, each phrased as a property of G,
   the first with a clause per vocabulary and a 21-line note (593–613) on a dimension argument d′ of
   the formalization. The mathematical content is one sentence.
2. **648–670, 871–904, 1049–1055.** Commentary on a lemma before its statement ("By part (2) ...",
   "Part (1) gives ..." precede the lemma at 671). The description of the hinges of an edge is given
   in prose twice (871–891, 893–904) before the two lemmas state it, and again after (1022–1024,
   1049–1055). The sentence that at d = 3 this is the lemma on mutually incident bodies occurs at
   36–38, 885–888 and 1022–1024.
3. **419–545.** The polarity subsection opens with 17 lines on which proofs use the lemma, through
   which comparison, and which do not. The lemma is 7 lines. It is followed by a 20-line note and 19
   lines on Whiteley's sheetworks, a different structure, in the main line.
4. **1104–1106 and 1298–1322.** "Nondegenerate" and "nondegenerate in dimension d" at d = 3 are
   different conditions with almost one name. The lemma at 1303 writes n_v for the vector spanning
   the flat, so "normals n and points b" reverses the roles the letters had at 202 and 243, and
   1298–1301 exists only to explain the letter.
5. **1367–1404, with 796–866 and 1057–1095.** The table is the chapter's organizing fact and is its
   last item. Two displayed lemmas with proofs (the cycles, 71 lines; four vectors in a
   three-dimensional space, 39 lines) are each announced with "no proof uses the lemma".
