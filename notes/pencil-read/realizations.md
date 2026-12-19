# The reads of the realizations chapter, merged (Phase 45d, item 11; 2026-12-03)

Three reports on `blueprint/src/chapter/pencil-realizations.tex` as it stood at `db7746ce` (item 5),
banked unchanged: `realizations-reader-a.md` (the cold reader of design doc §4, an Opus agent, given
the reader copies of the chapter and of `pencil-theorem.tex` and nothing else),
`realizations-reader-b.md` (a Mythos agent, given also `pencil-reduction.tex` and
`exemplar-rounds.md`, who read for what the PI's six rounds found) and
`realizations-lean-audit.md` (a read-only Opus recon: each node's statement against the bodies and
signatures of its pins). None could write in the repository; the coordinator placed the three
files. **The two readers' places are lines of the reader copy** (996 lines;
`python3 notes/pencil-read/reader_copy.py OUTDIR blueprint/src/chapter/pencil-realizations.tex`
at `db7746ce` regenerates it). A reader's line `n` is source line `n` up to 107; after that the
`\lean`, `\leanok` and `\uses` lines of each node drop out, and the offset grows from 5 (reader
108) to 110 (reader 961 on). The fixes below move the source further, so this file names places
by subsection and node.

This file is the builder's merge. A report is evidence about the text, not instructions. Each
finding was checked against the text, and against the Lean, the earlier chapters or the source
where it turns on one of them (named in the entry), before it was acted on. Each is **fixed**
(where) or **recorded** (why, and for whom). References are to the reports: "A 4.1" is reader A's
section 4, item 1; "A Q3" its question 3; "B 3.4" reader B's round 3, item 4; "B 2A" its section
2, group A; "B §3" its table of departures.

## How far they got, and where they agree

Both readers read the whole chapter. A re-derived every proof and checked eight computations
numerically (the two facts of `lem:pencil-self-dual`, the cycles at `n_i = e_i`, the planes of
`K⁵`, the rank `(D − 1)(|V| − 1)`, the meet `max(0, 5 − d)`, both halves of the two necessary
conditions, the path on three bodies); all came out right. Its summary (A §6) is correct, checked
against the chapter. The audit found 15 of 17 nodes faithful to their pins, no failure of the
honesty gate, and no pin that assumes `K` infinite. **One sentence of the chapter was false as
mathematics** (F1); two more were false about the formalization (N1, N3) and four about the text
(F2 to F5). Where the two readers agree: the false sentence of the remark (A 4.1, B 2A); the order
sentence (A 4.4, B 2.1); "every case of the reduction" (A 4.3, B 2A); the paragraph on the two
comparisons at `d = 3` (A 1.1, B 3.1, B §4), which B expects to be the PI's first comment; `C(x, y)`
and the other terms of earlier chapters (A 2.1 to 2.3, B 3.9, 3.10); "polar" in several senses
(A 2.6, B 3.5); the degree in a multigraph (A 2.5, B 3.11); the incidence stated under a
hypothesis that its own lead-in disowns (A 4.2, B 5.2); the lemma on closed neighbourhoods and the
cycles, whose use neither could see (A 1.4, A Q3, B 2.4, B 5.7).

## Not true as written

- **F1. "Such realizations do not reach the deficiency rank"** (`rem:pencil-d-strongest`; A 1.3,
  4.1; B 2A, 6.5). Checked: the remark's own count gives the rank `(D − 1)(|V(G)| − 1)` when all
  hinges are one flat, and a tree has `def_d = |V(G)| − 1` (the partition into singletons has
  value `D(n − 1) − (D − 1)(n − 1)`, and no partition of a connected graph does better), so for a
  tree that is the deficiency rank. **Fixed**: "does not in general have the deficiency rank",
  the count, then "the deficiency rank only when `def_d(G) = |V(G)| − 1`, as for a tree".
- **F2. "The chapter is in the order in which the overview uses its results"** (the opening;
  A 4.4, B 2.1, B §3). Checked against `pencil-theorem.tex`: there nondegeneracy precedes the
  polarity, and the cycles the lemma on mutually incident bodies. **Fixed**: "in the order of
  dependence: no proof uses a subsection after its own", with each subsection's content.
- **F3. "Every case of the reduction uses this description"** (the opening; A 4.3, B 2A). Base
  case (2) gives no edge a hinge. **Fixed**: "each construction of the reduction", as the
  subsection itself and the exemplar say.
- **F4. "Each definition … with the definition of the statement as its form at `d = 3`"** (the
  opening; B 2A, 3.1, 3.2). True of the pencil realization, not of the condition of claim (b) or
  of nondegeneracy, which at `d = 3` are the statement's with the points and the panels
  exchanged. **Fixed**: the first paragraph now says which comparison is which, and no longer
  has "the polars of those of the theorem in every dimension at `d = 3`".
- **F5. "The induction that proves claim (c) is in the later chapters
  (`sec:pencil-theorem-nondegenerate`)"** (A 4.5): the reference is to the overview. **Fixed**:
  sketched there, its details in the later chapters.
- **F6. "The symbols are those of the overview"** (B 2A; A 2.4). The overview writes `∧`,
  "Plücker vector" and `S_u`; the chapter `∨`, "extensor" and `S(u)`. **Fixed**: the notation
  paragraphs say each difference. The overview itself wrote `p_u ∨ p_v` and "joins" in one proof
  (of `lem:pencil-lifted-lose-nothing`); **fixed there** to `∧`, and its paragraph on the later
  chapters' notation now has a sentence on `∨`, "extensor" and `S(u)`.

## The two comparisons at `d = 3`, and the words for them

- **T1. The paragraph "the two forms are related in two different ways"** (A 1.1; B 3.1, 2E,
  §3, §4). It was the middle of a paragraph that opened on symbols and closed on "mutually
  incident". **Fixed**: its own paragraph in the opening, after the notation. It names the data
  of the two definitions, then the two comparisons: one framework with two descriptions
  (`lem:pencil-d-agrees-three`), and a second framework, the polar (`lem:pencil-self-dual`). **A
  table** follows, as B §3 asks: four rows (a pencil realization, at the deficiency rank, the
  condition of claim (b), nondegenerate), the definition in dimension `d`, the definition with
  points, and the lemma that compares the two. Then one sentence on which statements are at
  `d = 3` (B §3, "the reader meets 'Let `d = 3`' nine times without having been told"). The
  change of reading of the lifted point is the next paragraph, as in the exemplar (B 2D).
- **T2. "form", in five senses** (B 3.1). **Fixed**: the word is now used for two things, both
  the overview's: the two forms of claim (b), and the polar form. The other three uses are
  "definition" or "description". The lemma titled "The two forms in dimension three"
  (`lem:pencil-d-rank-agrees-three`), which proves one equivalence of each kind, is retitled
  "Claims (a) and (b) in dimension three". The overview's "the two forms of claims (b) and (c)"
  is now "the two forms of claim (b) and the two definitions of nondegeneracy".
- **T3. "polar", in three senses, used 260 lines before its definition** (A 2.6; B 3.5, 3.6).
  **Fixed**: the notation paragraph defines the polar of a subspace; "polar form" is defined
  where the pencils of lines are found (after `def:pencil-d-realization`), with the sentence that
  from `d = 4` on it is not a framework; the polar of a realization, after `lem:pencil-self-dual`,
  is said to have the polars of the given hinges. "We describe a pencil realization by its
  polar" and "in the polar form, these are the lines" are reworded.
- **T4. "pencil realization with points"** (B 3.4). The definition had the term in two halves,
  and "with" also names the data. **Fixed in wording**: one unbroken term in the definition and
  where the opening introduces it; a statement writes the kind and then the data ("a pencil
  realization with points, with normals `n_v` and points `p_v`"); the four sentences B quotes
  are recast ("…with points, at the deficiency rank, with distinct points at adjacent bodies").
  **The term itself is the PI's** (P1).
- **T5. Terms of earlier chapters with a reference and no gloss** (A 2.1, 2.2, 2.3, Q1; B 3.9,
  3.10, 5.3). Checked in `panel-layer.tex`: `C(n_1, n_2) = *(n_1 ∨ n_2)`, zero exactly when the
  two are dependent, and for independent ones the extensor of a basis of `n_1^⊥ ∩ n_2^⊥`; a
  hinge-coplanar panel realization is a framework with a nonzero normal at each body and a
  nonzero hinge at each edge in the panels of its ends; the panel-hinge framework with normals
  `n` has the hinges `C(n_u, n_v)`. **Fixed**: the last notation paragraph defines the three,
  with the value of `C` at dependent vectors, which the cycle's proof uses (A 2.2).
- **T6. The degree in a multigraph** (A 2.5, Q5; B 3.11; audit, node 13). Checked: the pin
  `Graph.PencilHub` is `3 ≤ G.degree v`, and `Graph.degree` sums the incidences, a loop twice.
  **Fixed** in the notation paragraph and in the overview, before its definition of
  nondegeneracy.
- **T7. `C(b_u, b_v)` against `C_B`** (B 3.9, 2G). **Fixed**: the paragraph after the lemma on a
  hinge in two pencils says that for independent normals `B` is their span and `C_B` a nonzero
  multiple of `C(b_u, b_v)`.
- **T8. The flat of a body, used in the order paragraph before the text has it** (B 3.16).
  **Fixed**: the order paragraph says "normals and subspaces"; the comparison paragraph defines
  the flat.
- **T9. "A hinge in two pencils": "pencil" as a noun the text never uses** (B 3.15). **Fixed**:
  the subsection's opening finds the two pencils of lines in the polar form, and a hinge of the
  edge is a line of both.
- **T10. Symbols used for two things** (B 2G). **Fixed**: the vectors of the proof of
  `lem:pencil-self-dual` are `y_1, y_2, z_1, z_2`, no longer `v_0, v_1, w_0, w_1` beside bodies
  `v, w`; a lead-in before `lem:pencil-d-nondegenerate-three` says why `Π_v = n_v^⊥` there,
  where the reader has learned `Π_v = p_v^⊥` (also A 1.5); the paragraph before
  `def:pencil-d-nondegenerate` writes `m_w` for the vectors of its last sentence, which were
  `n_w` in a second sense; the formalization note no longer writes `e_0, e_1` for vectors in a
  sentence about edges. `S` for a screw assignment and for a set of bodies: P7.

## Where a result is used

- **U1. `rem:pencil-d-strongest` opens with no sentence before it** (B 2.2, 2E; A 1.3).
  **Fixed**: the subsection's opening announces it, a lead-in says what it shows and that no
  proof uses it, and its second paragraph now ends on its point (three hinges at `d = 4` in a
  panel and through a point with no common line). Whether it stays: P5.
- **U2. `lem:pencil-closed-nbhd-det`** (A 1.4, Q4; B 2.4, 3.13; A 4.6). Its lead-in named a
  remark of another chapter and not what the remark concludes. Checked in `main-component.tex`:
  `rem:pencil-parameter-count` uses it to say that a general molecular framework is not a pencil
  realization. **Fixed**: the opening's order paragraph and the subsection's opening name the
  lemma; the lead-in says what the remark concludes, has "at least four members", and says that
  no proof uses the lemma. Where the node lives: P5.
- **U3. The conditions are open: what uses it, and in which coordinates** (A 3.3, 4.8, Q8;
  B 2.3). Checked in `pencil-d.tex`: `lem:pencil-d-steer` cites "the remarks after
  `def:pencil-d-nondegenerate`" for the openness of its set of parameters, and its subspaces are
  `n_v^⊥`, given by the vector that spans the flat. **Fixed**: "open in the normals and the
  flats", bases of the flats `Π_w^⊥` in both sentences, and the use; the subsection's opening
  announces it.
- **U4. The clause on the rows of the panel-hinge framework** (B 5.3; audit, node 5). Checked:
  the pin states that the two row spaces are equal, and `def:pencil-d-configuration` defines the
  rank of a lifted picture as that of the panel-hinge framework. **Fixed**: the statement says
  that the hinges are those of the panel-hinge framework and that the rows span the same space;
  the lead-in says what uses it. In the text the two are one framework; only the formalization
  has two (P5 (f)).
- **U5. The Whiteley paragraph** (B 2.5, 2D, 2E; A Q10). **Fixed**: it opens on its point, and
  "the comparison is as follows" is gone. The three pointers were checked in the PDF
  (`whiteley1987`, pp. 344–345): the quotation is verbatim, Definition 4.1 asks `P^i ∧ p_j = 0`
  at each incident pair, which the text paraphrases, and Definition 4.3 and Theorem 4.1 are as
  cited.
- **U6. "The subspaces `Π_v` are part of the data"** (A 1.2; B 2.7, 2E, 3.18, 2C). The claim of
  the paragraph was to be assembled from its last sentence. **Fixed**: it opens "The subspaces
  cannot be left out of the definition", says that only they restrict a hinge in a common panel
  and that such edges cannot be avoided, and gives the weaker definition as the one that agrees
  with ours at independent normals.
- **U7. The cycles** (A Q3; B 5.7, 6.6). Checked: `lem:cycle-normals` has `3 ≤ m ≤ d + 1`, with
  `n_i = e_i`. **Fixed**: the lead-in says why the lemma has at most four bodies and that it
  does not treat five and six. Whether the lemma stays, and in which terms: P5.

## Sentences

- **W1. "The polarity exchanges hinges only at `d = 3`"** (B 3.3): "takes hinges to hinges".
- **W2. Two pronouns** (B 3.7) in the proofs of `lem:pencil-self-dual` ("It lies in the panel")
  and `lem:pencil-d-point-configuration` ("Its hinges"): each has its noun.
- **W3. "The rank of their statements"** (B 3.8); **"Conditions (ii) and (iii) can hold only for
  few bodies"** (A 4.7, B 3.12); **"an equation on the points wherever … four members"** (A 4.6,
  B 3.13); **"the subspaces of four of them"**, without "of degree at least three" (B 3.14);
  **"Containing a flat is the dual condition"** and "its span" of an extensor (B 3.17); **"in
  two distinct panels"** (B 3.18): each reworded to say what was meant.
- **W4. The dimension-`d` conditions "are the conditions (i) to (iii) on the polar of the
  realization at `d = 3`"** (B 3.6; A 1.5): "They are chosen so that at `d = 3` they are
  conditions (i) to (iii) for the polar realization", with the lemma.
- **W5. "Both cases" after a split on `C = 0`** (B 1.1): the two facts are (a) and (b).
- **W6. One thing said several times** (B 2B). "A nonzero extensor determines the span of its
  vectors (the argument of … with `d − 1` vectors in place of two)", three times: **stated once**
  in the notation paragraph, "a nonzero extensor determines its hinge", and used by that name (a
  node for it: P8; also A 3.1). One framework with two descriptions, four times: the sentence
  after `lem:pencil-d-agrees-three` is cut to what is new. Two bodies joined by two edges,
  worked out three times: the third refers to the first. The loop, three times word for word:
  once, and "by (i)" after. Two lines of a plane meet, three times: once, in the proof.
- **W7. "At `d = 3`" and "in dimension three" in one clause; "the first part" and "part (2)";
  no "Let `d = 3`" in `lem:pencil-feasible-hub-conditions`** (B 2H). **Fixed**: after "Let
  `d = 3`" a statement says "in dimension `d`"; parts are "part (1)", "part (2)"; the lemma opens
  "Let `d = 3`".
- **W8. "Whose rigidity rows span a space of dimension", four times** (B 5.12). **Fixed**: the
  notation paragraph says that the rank is that of the rigidity matrix, and the four
  definitions say "of rank".
- **W9. `x^⊥` was defined for nonzero `x`, and `lem:pencil-d-agrees-three` takes any `p_v`**
  (B 5.9; audit, node 4). **Fixed**: `x^⊥` is defined for every vector. The statement keeps
  `p_v` arbitrary, as its pin does (P5 (f)).
- **W10. `thm:projective-invariance` cited in the middle of a construction** (A 3.4, Q7;
  B 5.11). Checked: the theorem's first pin is the framework with the hinges `ΛC_e`. **Fixed**:
  "which is the framework of [the theorem] for the automorphism `*`".
- **W11. "(b, Π)", which does not recur in the chapter** (B 5.15): "as the later chapters do"
  (checked: `pencil-d.tex` writes `(b^0, Π^0)`).
- **W12. Two passages that defend a definition without saying why one would want the other**
  (B 2C, the first and the last). **Fixed**: the definition by the normals alone is the one
  that agrees with ours at independent normals; the bound that falls with `d` is the dimension
  in which two general subspaces meet.

## Objects that act

**Fixed**, each sentence re-derived (B 6.1 to 6.6): "a bound of that size would exclude every
edge" (and the overview's "a bound that fell with `d` would exclude them", in both: "under a
bound that fell with `d`, no nondegenerate realization would have two adjacent bodies of degree at
least three"); "as a hinge-coplanar panel realization requires" (the definition requires); "it
says", four times of a condition or an incidence ("is that"); "a framework gives each edge", "a
lifted picture gives", "a sheetwork gives", "its polar exchanges" (what is true of each); "do not
reach" (F1); "the last realizes", "the lemma realizes" ("in the last we realize", "the lemma
gives"). Also "which the chapter keeps apart", written and removed in this commit.

## The formalization notes and the pins (the audit)

- **N1. `fmlnote:pencil-claims`, "Every theorem takes `d' = d`": false** (audit, fix 1; B 4.3,
  5.8). Checked: `hasGradedPencilRealization_of_le` (`Grade/Embedding.lean`, pinned at
  `lem:pencil-d-embed-realization`) keeps the deficiency index `n` while the grade goes from
  `k'` to `k`; the main theorems are at `n = k + 1` (`pencilClaims_of_nonempty` is
  `PencilClaims K 3 G`). **Fixed**: the main theorems are stated with `d' = d`; the embedding of
  a lower dimension is stated for every `d'`; the comparisons at `d = 3` are formalized for
  every `d'`. The two notes no longer both say "this definition … in every dimension" of
  different definitions.
- **N2. `lem:cycle-pencil-realization`, "infinitesimally rigid"** (audit, fix 2; B 5.7).
  Checked: the pin concludes `F.IsInfinitesimallyRigidOn V(G)`. **Fixed**: "infinitesimally
  rigid on `V(G)`: every motion of it has the same screw at all the bodies of `G`", in the
  statement, the proof's last sentence and the sentence after it. Not left for item 6's note.
- **N3. The note after `lem:pencil-d-two-pencil-extension`, "proves the statement at `d = 3`
  twice"** (audit, fix 3; B 4.1, 5.5). Checked in `Grade/TwoPencil.lean` and
  `Pencil/Statement.lean`: the general part (2) is `exists_eq_smul_perpExtensor` and
  `exists_extensor_two_pencils_iff_grade`, which at grade 2 still conclude membership and a
  bound on a dimension; the clause at `d = 3` is `exists_extensor_two_pencils_iff`, proved
  directly from its two halves; nothing formal derives the second from the first, and neither
  general theorem has a caller. **Fixed**: the note says first what the proof above does (it
  derives the clause from part (2)), then that the formalization proves both and derives
  neither from the other, then each half and who uses it. The duplicate is S22, the PI's (P4).
- **N4. The pin that item 5's merge lost** (audit, "The four drops"). `exists_extensor_two_pencils`
  was the pin of `lem:two-pencil-extension` and is called by `Nonvacuity.lean` and `Pair.lean`.
  **Fixed**: it is pinned on `lem:pencil-d-two-pencil-extension`, as decision 1 keeps both pins
  on one node; its docstring already names that node. Its callers are witnesses and an example,
  outside every main result's closure, so `blueprint-deps.py` counts it a dead pin, the
  chapter's ninth. S22 of design doc §6 is corrected. How a merge can lose a pin unseen is an
  entry of `notes/FRICTION.md`.
- **N5. The note after `lem:pencil-d-point-configuration`** (B 4.2, 6.2, 2G): "including the
  labels", and why every hinge must be nonzero, said before the patch.
- **N6. The zero extensor** (B 5.1). The paragraph after `def:extensor-through-flat` is not about
  the Lean alone (J2). What was wrong was the opening, which made every extensor of a hinge
  nonzero, and "the definitions below require separately", which they do only through another
  definition. **Fixed**: the notation paragraph says that `C_e` can be zero in a panel-hinge
  framework and is nonzero in a pencil realization; the paragraph says where the requirement is
  made. The zero case in the proof of `lem:pencil-self-dual` goes with P3.

## Checked, and not a fault

- **C1.** "On two bodies … the two ends have the same subspace" (A 3.2, Q6): true in every
  dimension, by the proof of `lem:pencil-d-base-case`, which the reader did not have. The
  sentence now cites the three lemmas.
- **C2.** Pointers to other chapters that a reader of two files cannot follow (A 2.7): pointers;
  the one that carried a lemma's whole purpose is U2.
- **C3.** "lifted point", "infinitesimally rigid", "rigidity rows" with a reference only
  (B 3.19): B's own verdict is that each passes; the third is gone (W8).
- **C4.** Five of six subsections open "This subsection defines" (B 2H, §3): each says where its
  result is used, which is what round 2 asked; B does not call it a fault.
- **C5.** "The polar of the polar has the normals and the points of the given realization"
  (B 5.15): kept; a reader expects to be told that the polar taken twice gives back the
  realization.
- **C6.** The source comments that name a workbook (A's aside; B 2C): not rendered. Left for the
  close (item 13).
- **C7.** The audit's notes on nodes 9 and 16: two nodes for the two forms of claim (b) is the
  entry of *Blockers* already; `b_v ≠ 0`, which the Lean does not use, makes the text claim
  less.

## Judged wrong

- **J1. "A generality that no theorem uses"** (B 5.8, of the argument `d'`). The embedding lemma
  uses it (N1). The reader took it from the note's own last sentence, which was the false one.
- **J2. "The paragraph is about the Lean"** (B 5.1, of the zero extensor). The blueprint's own
  definitions admit it: `def:extensor` allows the zero product, as KT do, and the panel-hinge
  frameworks of the earlier chapters have degenerate hinges with `C(p(e)) = 0`
  (`def:panel-hinge-framework`). The chapter cites both. The fault was the chapter's opening
  (N6).
- **J3. "Nothing uses it"** (B 5.13, of the reading at `d = 2`; B 2.3 and 5.3, of the openness
  and of the rows clause, as far as they suggest removal). `lem:pencil-d-embed-realization` is
  stated for `2 ≤ d' ≤ d`, so the reading at `d = 2` is in a later statement's range; the
  openness and the rows clause are used by `lem:pencil-d-steer` and by the rank of a lifted
  picture. Each lacked its pointer, which is fixed (U3, U4, and a sentence at `d = 2`). The pin
  of the comparison at `d = 2` is dead, which is P5 (c).
- **J4. "A statement to drop or to schedule"** (B 5.5, of the theorem at `d = 3`). Its existence
  half has two callers, the formalized examples, so it is not to drop as a whole; S22 has the
  account.

## For the PI (recorded, not done)

Each changes the set of nodes, a statement, a pinned passage or a term, or replaces a proof where
the Lean has the longer one. They are in `notes/pencil-read/item21-for-the-pi.md`
(from `notes/Phase45d.md` *Blockers*), for item 21's stop.

- **P1. The term "pencil realization with points"** (B 3.4). The wording is fixed (T4); whether
  the kind keeps this name is the PI's, as "mutually incident" was.
- **P2. Mutual incidence at adjacent bodies has no numbered statement** (A 4.2, Q2; B 5.2, 2F).
  Part (2) of `lem:pencil-d-point-configuration` states `b_w ∈ Π_v` under independent normals,
  and its pin and its proof need none; the general fact is prose after
  `lem:pencil-d-two-pencil-extension`, cited from five places by its subsection or as that lemma
  "at `d = 3`". The commentary no longer claims more than the statement. To choose: restate part (2), or give the incidence a
  lemma.
- **P3. The proof of `lem:pencil-self-dual`** (B 5.4, 5.1; principle D). The text, as the Lean
  (two transport lemmas, each with a zero case), factors `C = y_1 ∨ y_2` and `*C = z_1 ∨ z_2`.
  The chapter's polar form gives the lemma in two lines for hinges as subspaces: a hinge `A` at
  `v` has `Kp_v ⊆ A ⊆ n_v^⊥`, so its polar has `Kn_v ⊆ A^⊥ ⊆ p_v^⊥`, and `*` takes the extensor
  of a line to that of its polar. Behind it is B's root finding: "lies in the panel" and "passes
  through" are defined on extensors by a factorization, as the Lean has them, and the prose
  argues with subspaces. S24 of design doc §6.
- **P4. S22** (B 5.5; audit): the clause at `d = 3` proved beside the general part (2). The note
  is rewritten (N3) and the pin restored (N4).
- **P5. Pinned material that no proof uses** (B's round-five list; A Q3, Q4, Q9), six places:
  (a) `lem:cycle-pencil-realization` (no later proof; stops at four bodies; concludes rigidity
  on `V(G)` where the chapter speaks of the deficiency rank); (b) `lem:pencil-closed-nbhd-det`,
  used only by a remark of another chapter, and its second sentence, the polynomial (B 5.14,
  2.4); (c) the reading at `d = 2` after `def:pencil-d-realization`, whose pin is dead (B 5.13);
  (d) the second paragraph of `rem:pencil-d-strongest`, on a definition that only the
  formalization reads in dimension `d` (B 5.6; A Q9); (e) the remark itself and the passage on
  why neither condition of claim (b) is in the definition (B 2C); (f) two statements in the
  Lean's shape: `p_v = 0` allowed in `lem:pencil-d-agrees-three` (B 5.9), and the rows clause of
  `lem:pencil-d-point-configuration`, which in the text compares a framework with itself
  (B 5.3). Nine of the chapter's 51 pins are outside every main result's closure
  (`scripts/blueprint-deps.py --chapter pencil-realizations`), the restored one among them.
- **P6. Order within the chapter** (B 2.6, 2F, §3): `lem:pencil-d-point-configuration` is in the
  first subsection, 200 lines before `def:pencil-d-distinct-realization`, whose realizations it
  describes; the remark stands between `lem:pencil-d-agrees-three` and it; the chapter ends on an
  example.
- **P7. Symbols** (B 1.2, 2G): one for the closed neighbourhood and one for its bodies of degree
  at least three, so that condition (ii) reads alike in the two definitions (B counted 32 and 12
  uses in words; the overview has them in words too); `S` for a screw assignment and for a set of
  bodies.
- **P8. A lemma for "a nonzero extensor determines its hinge"** in every dimension (A 3.1,
  B 2B): the text cites the lemma for two vectors and says that its argument applies; the Lean
  has the general fact (`span_range_eq_of_extensor_eq_grade`), with no node.

## For later builders

- **L1. Item 6's note on the ambient sets** takes: "finite" in `lem:pencil-feasible-hub-conditions`
  (`[Finite α]`, as the lemma counts; B 5.10; audit, node 14); "at least four members", counted
  by `ncard` (audit, node 12); `|V(G)|` in the definitions of the rank for an infinite `G`
  (audit, nits).
- **L2. Item 12's table of labels**: the third subsection has no `\label` (A's aside); no
  reference wants one yet.
- **L3. What the reads found most, for the builders of items 6, 7 and 9.** (1) A kind-name is
  one unbroken phrase, and not built with a word that also names data. (2) A word with a
  standard sense ("polar", "form", "pencil") is defined in the notation paragraph in the sense
  the chapter uses, once. (3) Every term or symbol of an earlier chapter that a statement uses
  is glossed in the notation paragraph, with its value in the degenerate case. (4) Where
  several definitions run in parallel, a table of them with the lemma that relates each pair.
  (5) A lemma whose user is in another chapter says what that user concludes. (6) A sentence
  about what "every theorem" or "every case" does is checked against all of them. (7) A fact
  used three times is stated once and named. (8) At a merge, the set of pinned names is
  compared before and after, and each name that goes is accounted for.

## Counts

By report, with a finding that is fixed in wording and has a structural half for the PI counted
once, as "fixed, half for the PI".

| Report | Findings | Fixed | Fixed, half for the PI | For the PI | Not a fault | For a later item |
|---|---|---|---|---|---|---|
| Reader A (24 items, 10 questions, 2 asides) | 36 | 25 | 5 | 2 | 3 | 1 |
| Reader B, section 1 (the six rounds) | 52 | 36 | 10 | 4 | 1 | 1 |
| Reader B, section 2 (eight groups) | 32 | 25 | 1 | 5 | 1 | 0 |
| Reader B, section 3 (ten elements) | 10 | 7 | 1 | 1 | 1 | 0 |
| The audit (3 fixes, the lost pin, 5 nits, S22) | 10 | 7 | 0 | 0 | 0 | 3 |

Reader A: half for the PI are 1.4, 3.1, 4.2, Q3, Q4; for the PI, Q2 and Q9; not a fault, 2.7,
Q10 and the source comments; later, the missing label. Reader B, section 1: half for the PI are
2.4, 3.4, 5.1, 5.2, 5.3, 5.5, 5.6, 5.7, 5.9, 5.13; for the PI, 1.2, 2.6, 5.4, 5.14; not a fault,
3.19; later, 5.10. Section 2: half for the PI, the fact said three times; for the PI, two of the
four defended definitions, both places of 2F, and `S`; not a fault, the signpost frame. Section 3:
for the PI, the chapter's end; half, the content of the notes; not a fault, the subsection
openings. Four of the findings counted as fixed rest on a judgment that the reader's reason was
wrong (J1 to J4): the sentence was fixed, not removed.

## The second version (item 26, 2026-12-08)

The PI answered P1 to P8 at item 21's stop (`item21-for-the-pi.md`, the bullet "Eight things from
the reads of the realizations chapter"). Item 26 applied parts 1, 2, 3, 5, 6 and 7 in one commit
(P4 is item 24's trial, and P8 was item 27), with the pattern as the stop changed it, which is
the coordinator's reading. No Lean changed. One node is new, no label is renamed, and the pinned
names are the 51 of the parent, one of them now on two nodes (P2). Places are by subsection and
node. "The builder's call" marks a wording or a place that the entry left open.

- **P1 (6.1). One name.** The term is gone from the chapter (29 uses at the parent, counted with
  the line breaks removed; the PI's entry has 20). At `d = 3` both
  definitions define a "pencil realization", and a statement gives the data: "with normals `b_v`
  and subspaces `Π_v`" or "with normals `n_v` and points `p_v`"; an existence statement says
  "given by its normals and points". `def:pencil-panel-realization` stays a node, retitled
  "Pencil realization in dimension three, by points", and `lem:pencil-d-agrees-three` is "The two
  definitions in dimension three" (the builder's call). The notes that the PI asked for: the
  opening's paragraph on the two comparisons; a sentence before `lem:pencil-d-agrees-three`;
  after the two forms of claim (b), that at `d = 3` they are two conditions on one realization;
  at nondegeneracy, where the second definition's term is now "nondegenerate in dimension `d`",
  at `d = 3` too (the builder's call; the overview says "in the exchanged sense"); and the
  formalization note after the definition by points, which says that there are two predicates.
  `def:pencil-d-rank-hypothesis` keeps its clause at `d = 3` (decision 1) as a gloss, "for a
  pencil realization given by its normals and points, this is the rank `6(|V(G)| − 1) −
  def_3(G)`", and the sentence after it says that the condition is one. The first subsection
  is "The definition of a pencil realization" (the builder's call, by *Titles and the
  dimension*).
- **P2 (6.2). The lemma.** `lem:pencil-d-mutual-incidence`, "Mutual incidence at adjacent
  bodies": `b_w ∈ Π_v` for every `w ∈ N[v]`, and at `d = 3` the mutual incidence of adjacent
  bodies. It follows `lem:pencil-d-agrees-three` (the builder's call: its clause at `d = 3` is
  stated with points, so it comes after both definitions and their comparison). Its proof is
  the pin's, by the hinge as a subspace. Part (2) of `lem:pencil-d-point-configuration` keeps its
  claim on the extensor. The chapter cites the new lemma in eleven places, where it cited the
  fifth subsection, the lemma on a hinge in two pencils "at `d = 3`" or part (2), or gave no
  citation. Re-aimed with them: four places of the overview (after its lemma on mutually incident bodies, the proof of
  `lem:pencil-lifted-lose-nothing`, the paragraph on dimension `d`, one row of "Where the details
  are") and two proofs of `pencil-d.tex`. `lem:pencil-closed-nbhd-det` stays at the close of the
  fifth subsection, where the PI saw it (P5 (b)), with its lead-in re-aimed.
  **Three things here are for item 22, as they need a docstring changed** (the work log's entry
  has them): the pin `HasPencilPlaneRealization.normal_mem_plane_of_mem_closedNbhd` is on the new
  node and still on `lem:pencil-d-point-configuration`, which no longer states it; the `d = 3`
  clause has no pin of its own; and the Lean derives the incidence at `d = 3` from a fact pinned
  on the lemma on a hinge in two pencils, so the two proofs that cite the new lemma for it keep
  that lemma in their `\uses`.
- **P3 (6.3). The polarity lemma's proof** is by the hinge as a subspace: `K p_v ⊆ A ⊆ n_v^⊥`,
  so `K n_v ⊆ A^⊥ ⊆ p_v^⊥`, and `*C_e` is the extensor of `A^⊥`. A formalization note follows
  the paragraph on the polar: what the proof does, what the formalization does (two statements
  on an element of the screw space, each proved from one product, the zero element included),
  and why (the formalization has no hinge as a subspace: both conditions are on a product of
  vectors). The three pins stay, for item 25. The proof's `\uses` gains
  `lem:decomposable-extensor-span-unique`, which the Lean does not use there.
- **P5 (6.5).** Rows (a), (b), (c) and (e) are kept. (d) The remark's second paragraph: "One of
  them requires only a common point, as at `d = 3`: the hinges at each body lie in its panel and
  pass through one point of it", with the example in `K⁵`; **"requires" where the recommendation
  had "asking"** (principle A; the builder's call). The note after the definition by points
  keeps its sentence on `d ≥ 4`. (f) `p_v` is nonzero in `lem:pencil-d-agrees-three`; part (1)
  of `lem:pencil-d-point-configuration` says "the panel-hinge framework", and the note beside it
  has the rows clause, in the three parts of *A note's reason*. The five lines of TeX comments
  are gone.
- **P6 (6.6). The three moves.** The subsections are: the definition; the polarity; the
  deficiency rank and the two forms of claim (b); the cycles; a hinge in two pencils;
  nondegenerate realizations. (1) `lem:pencil-d-point-configuration`, with its lead-in and its
  note, follows the two definitions of the third subsection; the passage on dependent normals
  follows its note, joined to the paragraph on why neither condition is in the definition. (2)
  `rem:pencil-d-strongest` closes the first subsection; the passage on the definition by the
  normals alone is its third paragraph, and now cites the new lemma for "every pencil
  realization is one". (3) The cycles are the fourth subsection. Two bodies joined by two edges
  are counted once, in the remark, and the third subsection refers to it.
  **The check, on the tree**: no proof cites or `\uses` a node of a later subsection. What
  points forward: three statements `\uses{def:pencil-nondegenerate}`, where `Graph.closedNbhd`
  is pinned (two did before; `notes/FRICTION.md` has the entry); the remark's third paragraph
  cites `lem:pencil-d-point-configuration`; `fmlnote:pencil-claims` lists the two definitions of
  nondegeneracy; and openers say where a result is used.
- **P7 (6.7). The symbols.** `N[v]` and `N_{≥3}[v]` are defined in "Throughout", until item 10
  defines them in the overview, and as a gloss in `def:pencil-nondegenerate`, which pins their
  Lean (the builder's call). They are in the statements, the conditions (ii) and (iii) of both
  definitions and the proofs; "closed neighbourhood" in words stays in titles, in openers and
  where a statement glosses the symbol. The set of bodies is `T` wherever it was `S`, and `S` is
  a motion.
- **The pattern** (the coordinator's reading). "Let `d ≥ 3`" in the six statements in dimension
  `d` that lacked it. "Hinge" for its extensor is said once, in the notation. `def_d` is glossed
  there, as the exemplar does. The paragraph "At `d = 3`" follows the proof of the lemma on a
  hinge in two pencils, before its note; the clause of part (2) at `d = 3` is proved inside, as
  the statement claims it. The new lemma has such a paragraph too. Sizes are in symbols where a
  sentence is matched against a statement (`|N_{≥3}[v]| ≤ 3`, `|N[v]| ≥ 4`).
- **Not changed.** The note after `lem:pencil-d-two-pencil-extension` gives no reason for the
  second proof at `d = 3`: the PI's answer on S22 gives it one only if item 24's trial does not
  land. L1's three points wait for item 6's note. **For the PI's read (item 30)**: whether
  `lem:pencil-closed-nbhd-det` should follow the new lemma, of which it is now a consequence;
  its Lean reaches the fifth subsection's node until item 22 moves a pin.

`scripts/blueprint-deps.py`, against the parent: 757 nodes for 756 and 1234 pins for 1233 (1219
distinct in both); no new missing edge; eleven more implied edges; seven more `\uses` with no
Lean basis, which are the new lemma's clause at `d = 3` (two), the citations of the new lemma
where the Lean derives the incidence at `d = 3` another way (four) and the polarity proof's use
of the span lemma (one).

## The pins (item 33, 2026-12-17)

The PI, 2026-12-17: "Let's fix all of them." The rule is `blueprint/AUTHORING.md` principle D: one
name to a node ideally, two or three each with a one-clause role, and four or more a node that
bundles results, to split or to trim by leaving helpers unpinned. Each node's statement and proof
were read against the bodies and statements of its pins. **A helper**, here, is a name the reader
need not open: a step of the Lean's route that the statement does not state, or the existence
form of a defined predicate that the node does not define. **A name stays pinned when another
node's `\uses` rests on it**, measured by unpinning it and running `scripts/blueprint-deps.py`
(the builder's criterion; it decided two of the nodes below). No node is split, no statement or
label changed, and each trimmed node's formalization note ends with its pins' roles, in the form
the blueprint already uses ("The three pins are, in order, …"; `deficiency.tex`, `meet.tex`,
`main-component.tex`). Pins per node, before and after: 8 and 8, 6 and 6, 5 and 3, 4 and 3, 4
and 3, 4 and 3 (the chapter's 53 to 48).

- **`lem:pencil-d-mutual-incidence`, 4 to 3.** Unpinned: the half-step
  `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`. The text proves the clause at
  `d = 3` from the statement in dimension `d`, through `lem:pencil-d-agrees-three`; only the
  formal proof (`dotProduct_point_eq_zero_of_mem_closedNbhd`) takes the half-step. Kept: the
  statement in dimension `d`, the incidence `p_v · n_u = 0` at an edge `uv`, and the form for
  every `w ∈ N[v]`, the proof's last step, which other proofs cite. A new note, after the
  paragraph that follows the proof, gives the roles. The half-step's docstring now calls it the
  step at `d = 3` of the formal proof (check 9). **One `\uses` goes with it**: the proof of
  `lem:pencil-d-two-pencil-extension` named this node only because its pin
  `exists_extensor_two_pencils_iff` used the half-step while it was pinned here (item 22's
  message); unpinned, the edge has no Lean basis, and that proof's prose does not cite the lemma.
- **`lem:pencil-d-point-configuration`, 4 to 3.** Unpinned: `PanelHingeFramework.toPatchedBodyHinge`,
  the second framework of the node's note, which is in the statement of part (1)'s pin, one link
  away. Kept: part (1), part (2), and `span_rigidityRows_toPatchedBodyHinge`, the equal rows that
  the note gives as the reason the second framework may stand for the first. Unpinned, the
  statement's `\uses{def:rigidity-matrix}` lost its Lean basis (measured), and part (1)'s pin
  would state a fact of another framework with nothing on the node to give its rank. The roles
  are the note's last sentence; the pins are reordered to part (1), part (2), the rows.
- **`def:pencil-d-nondegenerate`, 4 to 3.** Unpinned: `GradedPencilNondegFeasible`, "`G` has a
  realization nondegenerate in dimension `d`", which the definition does not define (the
  lemma at `d = 3` states it). Kept: the three conditions, on the normals and subspaces alone;
  the nondegenerate realization; the one at the deficiency rank. A new note gives the roles; the
  docstring is reworded (check 9).
- **`lem:pencil-d-nondegenerate-three`, 5 to 3.** Unpinned: `finrank_iInf_dotPerp_add_card_le_iff`
  and `pencilNondegConditions_dotPerp_iff`, the two steps of the proof's second paragraph (the
  dimension of an intersection of orthogonals; the conditions without the realization), which no
  sentence of the statement states. Kept: the equivalence and its two consequences. The equal
  ranks of the first statement are `lem:screw-map-rows`'s, which the new note says. The second
  step's docstring now says "a step of" (check 9). Five lift lemmas of `pencil-d.tex`
  (`lem:pencil-d-lift-cut-edge`, `-ear`, `-no-rigid`, `-pendant`, `-pendant-triangle`) called
  that step, so their `\uses` of the node is now reached only through another pinned node
  ("transitive").
- **`lem:pencil-d-two-pencil-extension`, 8: left as it is, for the PI.** Helpers:
  `exists_extensor_eq_perpExtensor` (that `C_B` is the extensor of a basis of `B^⊥`, the bridge
  from the definition to the text's description, which every part's proof uses) and
  `exists_extensor_two_pencils` (the forward half of `exists_extensor_two_pencils_iff`, which the
  formalized examples call). Six names stay, the definition of `C_B` (`perpExtensor`) and five
  theorems, each a part of the statement: part (1) `perpExtensor_two_pencils`; part (2)'s first
  claim `exists_eq_smul_perpExtensor`, its second `exists_extensor_two_pencils_iff_grade` and its
  clause at `d = 3` `exists_extensor_two_pencils_iff`; part (3)
  `linearIndependent_perpExtensor_pair`. **The proposal**: two nodes. (a)
  `lem:pencil-d-two-pencil-extension` keeps `C_B` and parts (1) and (3), numbered (1) and (2):
  what the reduction uses, as its six citations in `pencil-reduction.tex` (the base case, the cut
  edge, the parallel edges, the loops) and the subsection's opener say. Pins `perpExtensor`,
  `perpExtensor_two_pencils`, `linearIndependent_perpExtensor_pair`. (b) A new
  `lem:pencil-d-two-pencil-hinges`, "Every hinge in two pencils", after (a) and using it: part (2)
  with its clause at `d = 3`. Pins `exists_eq_smul_perpExtensor`,
  `exists_extensor_two_pencils_iff_grade`, `exists_extensor_two_pencils_iff`. Re-aimed at (b): the
  title of `rlem:pencil-theorem-cross-incidences` and the existence criterion in the paragraph in
  dimension `d` of `pencil-theorem.tex`, and here the sentences that name part (2); the note
  after the node goes with (b). The two helpers unpinned, the
  docstrings of the theorems re-aimed (check 9).
- **`def:pencil-nondegenerate`, 6: left as it is, for the PI.** Helpers: `Graph.PencilHub` (the
  predicate "degree at least three", which the text does not name, and which `closedHubNbhd`
  reaches) and `PencilNondegFeasible` ("`G` has a nondegenerate pencil realization", which the
  definition does not define; the hypothesis of `lem:pencil-feasible-hub-conditions`). Four
  names stay, each a part of the statement: `N[v]` (`Graph.closedNbhd`), `N_{≥3}[v]`
  (`Graph.closedHubNbhd`), nondegenerate (`IsNondegPencilRealization`) and at the deficiency rank
  (`HasNondegPencilRealization`). The statement defines the two symbols, and
  `def:pencil-d-nondegenerate` takes them "as in" this node. Measured: with the two neighbourhoods
  unpinned, ten nodes' `\uses{def:pencil-nondegenerate}` have no Lean basis
  (`cor:pencil-deficiency-count`, `def:pencil-admissible-picture`, `def:pencil-d-nondegenerate`,
  `def:pencil-lifted-hypotheses`, `lem:pencil-closed-nbhd-det`, `lem:pencil-d-good-ear`,
  `lem:pencil-d-mutual-incidence`, `lem:pencil-d-point-configuration`,
  `lem:pencil-lifting-space-dim-le`, `lem:pencil-rigid-good-ear`). **The proposal**, the fix of
  the open `[blueprint]` entry of `notes/FRICTION.md` on the closed neighbourhood: a new
  definition node `def:pencil-closed-nbhd`, "Closed neighbourhoods", for `N[v]` and `N_{≥3}[v]`,
  pinned to `Graph.closedNbhd` and `Graph.closedHubNbhd`, where the symbols are defined (the
  overview's preliminaries once item 10 moves them, or meanwhile the sentence of "Throughout"
  here); the ten `\uses` re-aimed at it; this node keeps `IsNondegPencilRealization` and
  `HasNondegPencilRealization`, the two helpers unpinned, their docstrings re-aimed. Of the
  chapter's edges that point forward, it removes the three (`lem:pencil-d-mutual-incidence`,
  `lem:pencil-d-point-configuration`, `lem:pencil-closed-nbhd-det`).

`scripts/blueprint-deps.py`, against the parent: 1230 pins for 1235; nodes with four or more, 38
for 42; no new missing edge (26 and 26), so none points forward; `\uses` with no Lean basis 177
and 177; reached only through another pinned node, 109 for 104 (the five lift lemmas); the built
graph 1689 edges for 1686, as the dropped `\uses` was an edge of its transitive reduction. The
docstring-label report is 0 before and after.

## The splits (item 34, 2026-12-17)

The PI, 2026-12-17: "The suggested splits look reasonable." Both splits are made as *The pins*
proposes them, with no label renamed and no Lean statement or proof changed. The builder's calls
are marked (call).

- **`lem:pencil-d-two-pencil-extension`, 8 pins to 3, and `lem:pencil-d-two-pencil-hinges`, 3.**
  The first keeps `C_B` and parts (1) and (3), now (1) and (2); the second, "Every hinge in two
  pencils", right after it, takes part (2) with its clause at `d = 3`, its statement taking `C_B`
  "as in" the first. Unpinned: `exists_extensor_eq_perpExtensor` and `exists_extensor_two_pencils`.
  The proof splits with the statement. The old proof of part (3) said "by the argument of (2)";
  it now says the argument (call): a nonzero multiple of `C_B` is the extensor of a basis of
  `B^⊥`, and a nonzero extensor determines the span of its vectors. The paragraph after the old
  proof is split (call): its sentences on the lines through `p_v` and part (3) follow the first
  lemma, with `Π_v = p_v^⊥` now stated; the one on mutual incidence follows the second. The note
  goes with the second, re-read: "part (2)" becomes "the second statement", one "asks" becomes
  "requires", and it ends with the roles of the three pins. The first gets a note of its roles
  (call: item 33's form for a node of three pins).
- **Its citations.** In `pencil-theorem.tex`, the title of `rlem:pencil-theorem-cross-incidences`
  and the existence criterion of the paragraph in dimension `d` cite the second. In this chapter,
  the subsection's opener names the two lemmas, the reduction's use of the first and what the
  second shows, and the paragraph on every edge of a pencil realization cites the second. The six
  citations of `pencil-reduction.tex` are of parts (1) and (3), by content and not by number, and
  stay on the first; none said "part (3)". The chapter's opening is left for 32 (d). `\uses`:
  the second's statement uses the first, `def:genuine-hinge-realization` and
  `def:extensor-through-flat`; both proofs use `def:extensor` and
  `lem:decomposable-extensor-span-unique`; the reduction's four proofs reach the first and not
  the second (measured), so they keep their edge.
- **`def:pencil-closed-nbhd`, "Closed neighbourhoods", 2 pins**: `Graph.closedNbhd`,
  `Graph.closedHubNbhd`. It stands before `lem:pencil-d-mutual-incidence`, the first statement
  that uses `N[v]` (`N_{≥3}[v]` comes first in `def:pencil-nondegenerate`), after a lead-in
  sentence, and the subsection's opener names it. "Throughout" no longer glosses the two symbols,
  as the node precedes every use outside the opening's roadmap; its sentence on the degree stays,
  as a convention of the chapter (call). The sentence that `w ∈ N[v]` exactly when `v ∈ N[w]`
  follows the definition. **The definition-faithfulness audit found one divergence**, and the
  node's note gives it (call): the degree of the formalization is a natural number, zero at a body
  where infinitely many edges meet, which is then not in `N_{≥3}[v]`; the two agree on a finite
  multigraph. The note ends with the roles of the two pins.
- **`def:pencil-nondegenerate`, 6 pins to 2** (`IsNondegPencilRealization`,
  `HasNondegPencilRealization`), with `Graph.PencilHub` and `PencilNondegFeasible` unpinned. It
  and `def:pencil-d-nondegenerate` take the symbols "as in" the new node, and both `\uses` it.
  The ten `\uses` of *The pins* are re-aimed at the new node. None keeps
  `def:pencil-nondegenerate` (call): the good-ear lemmas state the two consequences of
  nondegeneracy as hypotheses, not nondegeneracy, and `def:pencil-d-nondegenerate` uses the
  symbols, not the definition at `d = 3`. Two `\cref`s of `main-component.tex` that cited the
  definition for a closed neighbourhood, in `def:pencil-admissible-picture` and in the proof on
  two hubs, cite the new node. Measured: no `\uses` rests on the two unpinned names (the good-ear
  lemmas reach the new node through `closedHubNbhd` in their hypotheses, and
  `lem:pencil-feasible-hub-conditions` reaches the definition through the body of
  `PencilNondegFeasible`).
- **One edge added** (call): `lem:pencil-d-chain-count` takes `\uses{def:D-deficiency}`. Its pin
  reaches `Graph.partitionDef`, and the deficiency was its ancestor only through
  `def:pencil-lifted-hypotheses` and `def:pencil-nondegenerate`; with that edge gone,
  `scripts/blueprint-deps.py` reported two missing edges, which this one closes.
- **Lean, docstrings only** (check 9): in `Grade/TwoPencil.lean` the module docstring, the
  section header and the leads of the three moved theorems and of `exists_extensor_two_pencils`
  name the second node, and `linearIndependent_perpExtensor_pair` says part (2); in
  `Statement.lean` three docstrings name the second node for the half at `d = 3`; in
  `Motive.lean` the module docstring, the section docstring and the leads of the two
  neighbourhoods name the new node, `Graph.PencilHub` is "the degree condition of `N_{≥3}[v]`"
  of it and `PencilNondegFeasible` "the existence form of" `def:pencil-nondegenerate`.

`scripts/blueprint-deps.py`, against the parent: nodes 757 to 759 (the chapter 18 to 20); pins
1230 to 1226 (the chapter 48 to 44); nodes with four or more 38 to 36 (the chapter 2 to 0);
missing edges 26 and 26, `\uses` with no Lean basis 177 and 177, reached only through another
pinned node 109 and 109, each list the same edge for edge; the built graph 1689 to 1707 edges.
In document order the `\uses` edges that point forward are 71 to 68: the three named in *The
pins* are gone, and none is new; the realizations chapter has none. The docstring-label report
is 0 before and after.

## The opening by principle F (item 32 (d), 2026-12-18)

The opening of the second version (lines 1 to 201 at `ed08d0ab`) is rewritten by
`blueprint/AUTHORING.md` principle F, *The opening, and where the rest goes*, as the sample was
(`reduction.md`, *The opening by principle F*), with the lessons of the PI's read of the sample (the
same file, *The PI's read of the paragraphs*) and the symbols of 2026-12-18 at the definitions (the
same file, *Symbols*). The first subsection is at source line 54, where it was at 202, after 395
words, where there were 1,688 (`wc -w` of the lines between the label and the first subsection; the
sample has 332): the purpose 91 (158), the order of the subsections 260 (228) and four sentences of
conventions 44 (the rest was 1,302, the table among it). In the print build the opening is 28 lines
and the sample's 23, of a page of about 46 (counted on the built pages; the builder's call 8). The
chapter is 1,404 lines, where it was 1,440: the first subsection 365 (308), the polarity 128 (122),
the third 249 (239), the last 308 (269), the other two as they were. No statement's claim, pin,
label or `\uses` changed, and no proof. `notes/pencil-read/envdiff.py`, against the parent: two
environments changed, `def:pencil-d-realization` by one sentence, the notation, and
`rem:pencil-d-strongest` by a `\cref`. No place of `pencil-reduction.tex` changed.
`scripts/blueprint-deps.py`, against the parent: the same report line for line, but for this
chapter's line numbers (759 nodes, 1226 pins, 26 missing edges, 177 `\uses` with no Lean basis, 109
reached only through another pinned node, 1707 edges built). Places are by subsection, with the
lines of the new file. "The builder's call" marks what the rule or the hand-off left open.

**Where each sentence of the old opening went.**

- **The purpose** (lines 4 to 15). "It adds two things." is folded into the sentence it
  introduced. The four sentences that gave each comparison at `d = 3` with its lemma are now in
  the next paragraph, each at its subsection, which had told the same without the lemmas. The
  two forms of claim (b) are named there by their conditions, not by "first" and "second". One
  sentence is new, as rule (1) asks what uses the chapter: by the comparisons the overview's
  theorem follows from the theorem in every dimension (`cor:pencil-d-claims`).
- **The order of the subsections** (17 to 46): as it was, with the four lemmas, and one new
  sentence, that the chapter ends with a table of the four comparisons.
- **The conventions** (48 to 52), one paragraph: the field, `d` and `D`; that no result requires
  `K` to be infinite; a multigraph and its bodies; and a pointer to `sec:pencil-theorem-prelim`
  for `def_d(G)`. The sentences that defined `d_G(P)` and `def_d`, with `def(G̃)`, are cut, as in
  the sample: the preliminaries have them, and the chapter does not use `d_G(P)`.
- **To the first subsection, three paragraphs before `def:extensor-through-flat`** (73 to 103).
  (1) The hinge of an edge as a `(d - 2)`-flat, its extensor, the screw space and `D`, `∨` for
  the overview's `∧` and the Plücker vector, the element `C_e` of a body-hinge framework, and
  that it can be zero in a panel-hinge framework and is nonzero in every pencil realization: as
  written, but "the hinge of an edge", and "of the earlier chapters", with the definition's
  `\cref`, for "defined below". (2) "Hinge" for its extensor, a paragraph of its own. (3) `x^⊥`,
  "lies in the panel", a hinge-coplanar panel realization and the panel of a body, as written.
  The three sentences that stood before the definition ("The hinges at a body of a pencil
  realization lie in its panel and contain its flat …") are now the last two of (3), which do
  not say "flat" before it is defined.
- **To the first subsection, the paragraph after `def:extensor-through-flat`** (120 to 130):
  "A nonzero extensor determines its hinge" had no citation there; it takes the opening's
  statement of `lem:decomposable-extensor-span-unique`.
- **To the first subsection, a paragraph before `def:pencil-d-realization`** (132 to 139): the
  polar `A^⊥` of a subspace, its dimension, `(A^⊥)^⊥ = A` and the reversal of inclusions, as
  written, and one new sentence, that the definition gives the common subspace of the hinges at
  a body as a polar.
- **To the first subsection, after the definition** (158 to 171, and 185 to 195): "the *flat*
  of `v`" is defined where the paragraph already derived it. The motions and the rank are a
  paragraph of their own, after the one on the polar form: a motion as a screw assignment, with
  the overview's `S_u`, and the rank, with the notation (below). It replaces "The rank of the
  realization is the rank of its body-hinge framework."
- **To the lead-in of `def:pencil-closed-nbhd`** (272 to 275): the degree of a body, as written
  (item 34 had left it in "Throughout").
- **To the lead-in of `lem:pencil-d-mutual-incidence`** (299 to 305): "mutually incident", as
  written.
- **To the polarity subsection, its third paragraph** (444 to 455): the panel-support extensor
  `C(x, y)`, zero for dependent vectors and otherwise the extensor of a basis of `x^⊥ ∩ y^⊥`, as
  written, before the sentence on `*`, which now says that `*` is the complement isomorphism at
  `d = 3`. The paragraph was the second half of the one before it.
- **To the third subsection** (566, and 648 to 669): `\emph` on "deficiency rank" at the sentence
  that already gave it with its bound; the panel-hinge framework with normals `n_v`, as written,
  in the lead-in of `lem:pencil-d-point-configuration`, which is now two paragraphs; and after
  the sentence on the lifted points, the relation that the opening told as a "reading": in the
  overview the lifted point of a body is its point `p_v`, here its normal `b_v`, and at `d = 3`
  the hinges of each of the two frameworks are the polars of those of the other, with the same
  rank (`lem:pencil-config-point-join-rank`, which the overview cites for it).
- **To the end of the chapter** (1367 to 1404): the table, as it was, after three sentences on
  its rows (the first two rows, the same frameworks; the last two, two conditions on one
  realization, exchanged by the polarity), rewritten from the paragraph that preceded it.
- **Cut, as said where it is used.** The paragraph on the two comparisons, but for those three
  sentences: the normals, the panel and the subspace `Π_v` of a body (the definition and the
  paragraph after it); `p_v`, `π_v` and `n_v` (the definition by points); that the two
  definitions describe the same frameworks, with one name (the lead-in of
  `lem:pencil-d-agrees-three` and the paragraph after it); the polar and its rank (after
  `lem:pencil-self-dual`); the two names of each pair (the definitions, and the last
  subsection's opener). "So its polar is a line" (the paragraph on the polar form). "The
  extensor of a linearly dependent family of vectors is zero" (the paragraph after
  `def:extensor-through-flat`). The bound of the rank by the deficiency rank (the third
  subsection's second paragraph).
- **Cut, as a sentence about the text or a "reading"** (rule (3)): "A statement about a pencil
  realization given by its normals and points is at `d = 3`, and opens by saying so …", the two
  sentences the PI quoted; "a statement gives the data of the realization: its normals and
  subspaces, or its normals and points"; "The definitions in dimension `d` are compared … in two
  different ways"; "One reading changes between … and the later chapters", whose fact is in the
  third subsection.
- **Reworded outside the opening**, three places: "The same definition can be made at `d = 2`",
  for "can also be read at"; the remark's "deficiency rank" cites
  `sec:pencil-theorem-every-dimension`, as the term is now defined after it; and the lead-in of
  `lem:pencil-d-point-configuration` names its realizations by their condition, independent
  normals at adjacent bodies, where it said "of the first form".

**The notation.** `def:pencil-d-realization` ends "We write it `(C, b, Π)`", and the paragraph
after it uses the triple. The paragraph on the motions writes `Z(G, C)` for the space of
motions and `R(G, C)` for the rigidity matrix, with `rank R(G, C) = D|V(G)| - dim Z(G, C)`
(`def:rigidity-matrix`), and the rank of a pencil realization is that of its body-hinge
framework, `rank R(G, C)` for `(C, b, Π)`. The letters are the reduction chapter's, whose two
recalls (after its induction's proof, and in base case (1)) are correct as they stand.

**The builder's calls, for the PI's read.**

1. *The table is kept, at the end of the chapter.* Rule (2) puts a comparison after the
   definitions it compares, and the last of them is in the last subsection. The other course is
   to cut it, as each of its rows is told in its subsection.
2. *The subsections' first paragraphs are not recast.* The six openers "This subsection
   defines, proves, describes …" say what the subsection proves and what uses it, which
   principle F asks of a first paragraph (*Where it is used*) and rule (1) of an opening; "a
   section proves, states or treats" is among the verbs of principle A; and the opener of
   Katoh and Tanigawa's §4 that the rule quotes is of this kind. None has a sentence on how
   statements are worded, or a "reading". The sample left its own as signed off, and the PI has
   read none of these.
3. *The roadmap names terms that it does not define*, as in the sample: a term is recalled at
   its first use after the opening.
4. *The first subsection takes most of the moves*, and is 57 lines longer: it is where the
   definitions first use the hinge, its extensor, the panel and the polar.
5. *`C(x, y)` is defined in the polarity subsection*, in dimension `d`, as its first use is
   there, at `d = 3`; the third subsection recalls it with its `\cref`.
6. *The relation between the overview's lifted points and the later chapters'* is one sentence
   pair where this chapter names lifted points, as the sample has it after base case (2).
7. *The notation is at the definitions only.* The statements and proofs of the chapter name a
   realization by its data in words, "with normals `b_v` and subspaces `Π_v`", as item 26 wrote
   them after the PI's answer 6.1 (one name). A pass like the sample's six places is not made
   here, and the definition by points has no triple (`(C, n, p)`, with `(*C, p, n)` for its
   polar, would be the one).
8. *The opening is five print lines longer than the sample's*, and over the half page of the
   rule's test. Its conventions are as short as the sample's; the order of the subsections is
   longer, with six subsections and the lemma of each. The purpose's list of four things (the
   definitions, the polarity, the mutual incidence, the lemma on a hinge) is told again in that
   order, and could go.

**Seen, and not changed**, for the PI's read of the chapter (item 30): `C` alone is one extensor
in `def:extensor-through-flat`, `lem:pencil-d-two-pencil-hinges`, the remark and the note of the
polarity lemma, and the family of the `C_e` in `(C, b, Π)`; "the first form" stands in the third
subsection, which defines the two forms in its opener, and at the cycles beside its condition;
the fifth subsection's opener lists the four constructions of the reduction that use it.

## The rebuild, (a): the opening and the definition (item 35 (a), 2026-12-18)

The opening and the first subsection are written anew on the coordinator's sample
(`realizations-sample-32e.tex`), by `blueprint/AUTHORING.md` principle F, *The main line*. Lines 1
to 205 of the file replace lines 1 to 417 at `921a1bae`, and the chapter is 1,269 lines, where it
was 1,404. The opening is 183 words (395); the first subsection is 179 lines and 1,338 words (364
and 2,922). In the print build the definition is 32 lines below the chapter's title. The account
is of nodes, pins and statements, as rule (4) has it, and not of sentences. Subsections (2) to (5)
are the old text in the old order, so the opening describes an outline that (b) to (e) make.

**The main line of the first subsection**, in its order: a hinge is a subspace `A_e` with an
extensor `C_e`, and a framework `C` has motions `Z(G, C)` and a rank; the definition, `(C, b, Π)`
with `Π_v^⊥ ⊆ A_e ⊆ b_v^⊥`; the panel, the normal and the flat of a body; the polar form,
`b_v ∈ A_e^⊥ ⊆ Π_v`; at `d = 3` the flat is a point `p_v`, in three sentences; and, until (b),
that adjacent bodies are mutually incident. Off it: one formalization note, and one remark.

**Where the nodes and the pins went.**

- **`def:extensor-through-flat` is gone**, folded into the note after `def:pencil-d-realization`.
  Of its three pins, `ExtensorThroughSubspace` is pinned at `def:pencil-d-realization` and
  `ExtensorThroughPoint` at `def:pencil-panel-realization`, each the form in which that
  definition's formalization states an inclusion. `extensorThroughSubspace_span_singleton_iff` is
  unpinned, a step of the formal proof of `lem:pencil-d-agrees-three`.
- **`def:pencil-d-realization`**, titled "Pencil realization", is stated on the hinges: a
  body-hinge framework `C` with hinges `A_e`, a nonzero `b_v` and a three-dimensional
  `Π_v ∋ b_v` at each body, and the two inclusions at each end of each edge. Pins:
  `HasPencilPlaneRealization`, `ExtensorThroughSubspace`, `dotPerp`. Unpinned:
  `exists_hasPencilPlaneRealization_one_iff`, dimension two, whose sentences are cut here (the
  opening of `pencil-d.tex` tells the case; *For the later commits*). `\uses`:
  `def:coplanar-panel-realization`, `def:hinge-constraint`, `def:extensor`.
- **The restated definition against the Lean** (the definition-faithfulness gate), read on the
  bodies of `HasPencilPlaneRealization`, `HasCoplanarPanelRealization`, `ExtensorInPanel`,
  `ExtensorThroughSubspace` and `dotPerp`. At an end `v` of an edge `e` of `G` the Lean has
  `C_e ≠ 0`, `C_e` the extensor of `d - 1` vectors of `b_v^⊥`, and `C_e` the extensor of `d - 1`
  vectors whose span contains `Π_v^⊥`. The vectors of a nonzero extensor are independent, and all
  its families span one subspace (`lem:decomposable-extensor-span-unique`), which is `A_e`; a basis
  of an `A_e` between the flat and the panel gives the three back. The Lean diverges at two
  places, and the note has both: `C_e` can be zero in a framework, and zero would satisfy the two
  products (a basis of `Π_v^⊥`, of dimension `d - 2`, and the zero vector); `C_e ≠ 0` is required
  at every edge label, an edge of `G` or not. The second was in the old statement through
  `def:coplanar-panel-realization`, whose note has it.
- **`def:pencil-panel-realization` and `lem:pencil-d-agrees-three` open the second subsection**,
  `sec:pencil-duality`, now titled "Dimension three", with the definition's note; the text on
  the polarity follows them as it was. The definition is stated on the hinges, as
  `p_v ∈ A_e ⊆ n_v^⊥`, with the triple `(C, n, p)`, and it keeps "with normals `n_v` and points
  `p_v`", which the later subsections use until they are rebuilt. The lemma is stated with the
  triples and says "in dimension three" (the PI's side note of 32 (e)); its proof no longer cites
  the folded node.
- **`def:pencil-closed-nbhd`**: the statement as it was. **`lem:pencil-d-mutual-incidence`** stays
  in the first subsection until (b): its statement takes `(C, b, Π)`, and its clause at `d = 3`
  is in the letters `b` and `p`; the proof is the two inclusions and their polars. The picture
  that follows it (the panels of the bodies of `N[v]` contain `p_v`) is kept.
- **`rem:pencil-d-strongest`**, "Why a `(d-3)`-flat", is 20 lines for 56: the one-parameter
  family, the larger common flat with its rank, and the example in `K^5`. Cut: two bodies joined
  by two edges, and the paragraph on the definition by the normals alone.
- **Three sentences that listed pins in order** (the notes of `def:pencil-closed-nbhd` and of
  `lem:pencil-d-mutual-incidence`, the second of which is gone) are source comments above the
  `\lean` lines, as principle D has it on trial; the four nodes written here each have one.

**The sixteen mentions of the folded node.** Eight were in the lines rewritten. Of the other
eight: three `\uses` are dropped (the proofs of `lem:pencil-self-dual` and of
`lem:cycle-pencil-realization`, the statement of `lem:pencil-d-two-pencil-extension`), as each
node already uses the definition that pins the predicate, and the statement of
`lem:pencil-d-two-pencil-hinges` takes the two definitions in its place. The proof of
`lem:pencil-self-dual` takes `K p_v ⊆ A ⊆ n_v^⊥` from the definition, in two sentences where it
derived it from the extensor, and its note cites the two definitions' notes. The cycle's proof
says that the hinges contain `p_i`. Part (1) of `lem:pencil-d-two-pencil-extension` says what
"passes through" means there and cites the definition's note. In `pencil-theorem.tex` one cell of
the table of "Where the details are" names `sec:pencil-duality` for the definitions at `d = 3`.

**Cut from the first subsection**, by rule (1): its roadmap; "hinge" for its extensor; "lies in
the panel" and "passes through" as terms, with the paragraph on the zero extensor (the note has
the fact); the sentences on `d = 2`; that `w ∈ N[v]` exactly when `v ∈ N[w]`; the lead-in that
defined "mutually incident" a second time; the announcement of the remark.

**Lean, docstrings only** (`lint.sh` check 9, 0 before and after): the nine mentions of the
folded label, in the module docstrings of `Pencil/Statement.lean` and `Grade/Realization.lean`
and the leads of `ExtensorThroughPoint`, `ExtensorThroughSubspace` and
`extensorThroughSubspace_span_singleton_iff`, name the definition that states the inclusion, or
"a step of `lem:pencil-d-agrees-three`"; the two docstrings on dimension two say where it is told.
`scripts/blueprint-deps.py`, against the parent: nodes 759 to 758, pins 1226 to 1224, missing
edges 26 and 26, `\uses` with no Lean basis 177 and 177, reached only through another pinned
node 109 and 109, pins that nothing reaches 221 to 220 (the one on dimension two).

**The builder's calls, for the PI's read.**

1. *The first paragraph does not say that the conditions of claims (b) and (c) are on the
   normals*, as the sample did: in dimension `d` the second condition of nondegeneracy is on the
   subspaces `Π_w`. It says that at `d = 3` the theorem in dimension `d` gives the overview's, by
   the polarity.
2. *The roadmap is the approved outline's*, not the sample's, and names the second subsection by
   "the panels and the flats of its two ends".
3. *`Π_v` has no noun*: "the plane `Π_v`" in the polar form only, as in the sample and the
   overview, and "subspace" in the definition. The reader's "the plane of `v`" is not taken, as
   at `d = 3` the panel of `v` is a plane too. Open with the PI (`item30-the-pi-read.md`).
4. *The letters*: `b` is the normal wherever the realization is `(C, b, Π)`, the three sentences
   at `d = 3` and the lemma's clause among them; `n` and `p` are those of `(C, n, p)`.
5. *The subsection opens with flats and polars*, one sentence on `k`-flats where the sample had
   "We use the setting of …" (the reader's part 4, item 5).
6. *`Z(G, C)` and `R(G, C)` are kept*, for the rank (the PI's symbols of 2026-12-18; the reader
   would drop them).
7. *The note's last sentence*, on every edge label, is new here.
8. *The picture after the lemma is kept*, which the sample cut and the reader's part 2 promotes.

**For the later commits.**

- *"Passes through" and "lies in the panel"* stand in the subsections not yet rebuilt, 9 and 10
  times after line 206, with no definition in the chapter; each goes with its subsection.
- *The clauses at `d = 3`* of `lem:pencil-d-mutual-incidence` and
  `lem:pencil-d-two-pencil-hinges` are pinned on the predicate by points, whose node now opens
  "Dimension three". So the first lemma's `\uses` of `def:pencil-panel-realization` and its
  proof's of `lem:pencil-d-agrees-three` point forward in the file, and will in the outline. (b)
  decides: the clauses go to subsection (4) with their pins, or the edges stay.
- *The second subsection* is the two moved nodes and then the old text on the polarity, whose
  opener still says "This subsection proves"; (d) writes it.
- *Item 6*: the definition is stated from `d = 3`, and `lem:pencil-d-embed-realization` takes
  `2 ≤ d'`. The sentence on dimension two goes to that lemma, with
  `exists_hasPencilPlaneRealization_one_iff` if the node has room for a pin.

## The rebuild, (b): the hinge of an edge (item 35 (b), 2026-12-19)

Subsection (2) is written anew, by `blueprint/AUTHORING.md` principle F, *The main line*, on the
first subsection as the pattern. `sec:pencil-extension` keeps its label, is titled "The hinge of an
edge" and follows "The definition". It is 260 lines and 1,801 words, and a new lemma of "Dimension
three" has 56 lines and 382 words more, where the old text had 344 lines and 2,635 words in three
places (mutual incidence in the first subsection, the lemma on independent normals in the
subsection on claim (b), and the old `sec:pencil-extension`). The chapter is 1,239 lines for 1,269.
The account is of nodes, pins and statements.

**The main line**, in its order: the hinges that an edge `uv` can have are the flats `A` with
`Π_u^⊥ + Π_v^⊥ ⊆ A ⊆ b_u^⊥ ∩ b_v^⊥`, the polars of the lines through `b_u` and `b_v` in
`Π_u ∩ Π_v`; different lines have linearly independent extensors, which the reduction uses; there
is such a hinge exactly when `b_u, b_v ∈ Π_u ∩ Π_v` and `dim(Π_u ∩ Π_v) ≥ 2`, with where each case
of the reduction has this; so `b_w ∈ Π_v` for every `w ∈ N[v]` in a pencil realization; and where
the normals are independent at adjacent bodies the hinge is `b_u^⊥ ∩ b_v^⊥`, so that `b` and `Π`
determine the realization, the panel-hinge framework. Off it: two formalization notes, both moved
with their nodes.

**The clauses at `d = 3`, decided first: one new node of subsection (4).**
`lem:pencil-mutually-incident`, "Mutually incident bodies", follows `lem:pencil-d-agrees-three`. It
states for a pencil realization `(C, n, p)` that `p_v · n_w = 0` for every `w ∈ N[v]`, and for two
bodies that a line `A` with `p_u, p_v ∈ A ⊆ n_u^⊥ ∩ n_v^⊥` exists exactly when they are mutually
incident. It has the three pins of the two clauses (`dotProduct_point_eq_zero_of_mem_closedNbhd`,
`dotProduct_point_eq_zero_of_isLink`, `exists_extensor_two_pencils_iff`). The reasons: the pins are
on the definition by points, which is in (4), so the two lemmas of (2) no longer have a `\uses`
that points forward; the statements of (2) are in dimension `d` alone, with a sentence at `d = 3`
after two of them (the PI's point of 32 (e), that the sentences at `d = 3` interrupt); and the
overview's restated lemma, `rlem:pencil-theorem-cross-incidences`, now names a node that states it.
Its proof is direct for part (1) and for the incidences of part (2), as the Lean's is, and uses
`lem:pencil-d-two-pencil-hinges` with `Π = p^⊥` for the line. So the old note of
`lem:pencil-d-two-pencil-hinges`, on what the formalization derives and what it proves directly, is
gone with the departure it described.

**Where the nodes and the pins went.**

- **`lem:pencil-d-two-pencil-extension`**, "A hinge in two pencils": `C_B` is the extensor of the
  flat `B^⊥`; part (1) is `Π_u^⊥ + Π_v^⊥ ⊆ B^⊥ ⊆ b_u^⊥ ∩ b_v^⊥` for `b_u, b_v ∈ B ⊆ Π_u ∩ Π_v`;
  part (2) as it was. Three pins as before. Against the Lean (`perpExtensor_two_pencils`): `C_B`
  is nonzero, the extensor of vectors orthogonal to both normals, and of vectors whose span
  contains each `Π^⊥`; as the vectors of `C_B` span `B^⊥`, these are the inclusions, by the note
  after `def:pencil-d-realization`. The sentence that listed its pins is a source comment.
- **`lem:pencil-d-two-pencil-hinges`**, "Every hinge in two pencils": every flat `A` with the
  inclusions is `B^⊥` for such a `B`, with extensor a nonzero multiple of `C_B`; and the criterion
  for one to exist. Two pins (`exists_eq_smul_perpExtensor`,
  `exists_extensor_two_pencils_iff_grade`), the third moved with its clause. Its `\uses` loses
  `def:pencil-panel-realization`.
- **`def:pencil-closed-nbhd`**, with its note: moved from (1), as it was.
- **`lem:pencil-d-mutual-incidence`**, titled "The incidence at adjacent bodies": `b_w ∈ Π_v` for
  every `w ∈ N[v]`, one pin (`normal_mem_plane_of_mem_closedNbhd`). Its proof's `\uses` loses
  `lem:pencil-d-agrees-three`, an edge with no Lean basis.
- **`lem:pencil-d-point-configuration`**: moved from the subsection on claim (b). Stated with the
  triple: in part (1) `C` is the panel-hinge framework, with `A_e = b_u^⊥ ∩ b_v^⊥` and
  `C_e = C(b_u, b_v)`; in part (2) every pencil realization `(C, b, Π)` has that hinge, and `C_e` a
  nonzero multiple of `C(b_u, b_v)`. The parts keep their order, as proofs of `pencil-d.tex` cite
  part (1). Three pins as before. Its note says "an element of the screw space" where it said
  "a hinge", cites the definition's note for the labels that are not edges, and no longer lists
  the pins.

**Citations of the two lemmas at `d = 3`, now of the new node.** In this chapter: the paragraph on
Whiteley's sheetworks, the lead-in and the proof of `lem:pencil-closed-nbhd-det`, the paragraph
before `lem:pencil-feasible-hub-conditions` and its proof. In `pencil-theorem.tex`: the title of
`rlem:pencil-theorem-cross-incidences`, the sentence after its proof, the proof of
`lem:pencil-lifted-lose-nothing`, where the panel contains the points of a closed neighbourhood,
and one cell of "Where the details are"; the next cell names
`sec:pencil-extension` for both statements in dimension `d`. In `main-component.tex`: one `\uses`. In `pencil-d.tex`: the proof of `lem:pencil-d-steer`, at a
realization in dimension three, whose formal proof reaches the incidence by points. The citations
in dimension `d` stand: two proofs of `pencil-d.tex`, and two places of the overview's section on
every dimension.

**`pencil-reduction.tex`, four proofs**, which cite `lem:pencil-d-two-pencil-extension` (base case
(1), the cut, parallel edges, the loops): each says that the flat `B^⊥` lies in the panels and
contains the flats, and that the extensors `C_B` are linearly independent, where it said that the
extensors "lie in the panel" and "pass through" a flat. The PI has not read them.

**Cut**, by rule (1): the subsection's roadmap of its two lemmas and of the lemma on the
determinant; the paragraph at `d = 3` after the first lemma; the second description of the hinges
before the lemmas; that the lifted point of a body is its point in the overview and its normal
here, with the polar frameworks at `d = 3` (the reduction chapter says it at base case (2)); that
only the subspaces restrict the hinge of an edge with dependent normals, in one clause now.

**Lean, docstrings only** (`lint.sh` check 9, 0 before and after): the nine mentions of the two
clauses, in `Pencil/Motive.lean`, `Pencil/Statement.lean` and `Grade/TwoPencil.lean`, name
`lem:pencil-mutually-incident` and its part. `scripts/blueprint-deps.py`, against the parent: nodes
758 to 759, pins 1224 and 1224, missing edges 26 and 26, `\uses` with no Lean basis 177 to 176
(the edge from `lem:pencil-d-mutual-incidence` to `lem:pencil-d-agrees-three`), reached only through
another pinned node 109 and 109, pins that nothing reaches 220 and 220.

**The builder's calls, for the PI's read.**

1. *The clauses at `d = 3` are a node of (4), with a new label*, where the hand-off left two ways
   (the clauses and their pins to (4), or the edges kept). No label is renamed.
2. *Two lemmas on the hinge of an edge, not one proposition.* In the text's objects the first part
   of each is one line, and the two are converses. One node would have five pins, where principle D
   allows three, and the PI approved the split (item 34).
3. *The titles.* "The incidence at adjacent bodies" in dimension `d`, where the statement is
   `b_w ∈ Π_v`; "Mutually incident bodies" at `d = 3`, the overview's term. The sentence at `d = 3`
   after the first has the term in italics, with what it means.
4. *The proof at `d = 3` is the Lean's*: direct for the incidences, by the lemma in dimension `d`
   for the line. The text of (a) derived the incidence from the statement in dimension `d`; the
   direct proof is two lines, and no note is then needed.
5. *The parts of `lem:pencil-d-point-configuration` keep their order*, the realization first and
   then that every realization has these hinges, although the text before the lemma has the hinge
   first.
6. *The panel-support extensor and the panel-hinge framework are introduced before that lemma*,
   their first use in the new order, and the paragraph on the polarity of extensors, later in the
   file, recalls `C(y_1, y_2)` where it defined it.
7. *Where the reduction has the two conditions* is a paragraph after the second lemma, with the
   remark on `d = 3` and `d ≥ 4` in two sentences, where the old text had 12 lines before the
   lemmas.
8. *`lem:pencil-closed-nbhd-det` stands after the cycles*, in their subsection, until (e); its
   lead-in says "Adjacent bodies are mutually incident" where it said "By the incidence".

**For the later commits.**

- *(c)*: `def:pencil-closed-nbhd` is in (2), and `N_{≥3}[v]` is first used in (3). The clause at
  `d = 3` of `def:pencil-d-rank-hypothesis` has the pin `HasPencilRealization`, on the definition by
  points; (c) decides it as (b) decided its two. The subsection on claim (b) still has, after its
  three definitions, the paragraph "Neither of the two conditions is part of the definition".
- *(d)*: the lead-in and the paragraph after `lem:pencil-mutually-incident` are (b)'s, written to
  stand between old text. The polarity lemma and its note say "hinges `C_e`" at three places (the
  PI's question of 35 (a)). "Passes through" and "lies in the panel" stand in that note and in the
  cycle's proof.
- *(e)*: `lem:pencil-closed-nbhd-det`, and `rem:pencil-d-strongest`, which ends (1).

## The rebuild, (c): the three kinds of realization in dimension `d` (item 35 (c), 2026-12-19)

Subsection (3), "The deficiency rank, distinct panels and nondegeneracy", is written anew and
follows "The hinge of an edge". It takes the label `sec:pencil-nondegenerate`, whose old subsection
it replaces for dimension `d` (the two citations of `pencil-d.tex` are of the definition in
dimension `d`). It is 164 lines and 1,188 words, where its nodes had 133 lines and 905 words in two
subsections; the text that explains each definition is new or moved up. The chapter is 1,258
lines, as the old subsections keep the nodes of (4) until (d). No Lean file changes.

**The main line**, in its order: the deficiency rank bounds the rank of a pencil realization, and a
realization is at the deficiency rank when it has that rank; a realization has linearly
independent normals at adjacent bodies, that is, distinct panels, and then `b` and `Π` determine
it; no multigraph with a loop has one, and two bodies joined by two edges have none at the
deficiency rank, which is why claim (b) is about simple graphs; the three conditions of
nondegeneracy in dimension `d`, read in the polar form; `|N_{≥3}[v]| ≤ 3`; the conditions are
open. Off it: one formalization note, and one remark, on the bound `4 - |T|`.

**The clause at `d = 3` of `def:pencil-d-rank-hypothesis`, decided first: the pin stays, and the
clause goes to the note.** The predicate by points, `HasPencilRealization`, is the Lean's second
predicate for one object, which rule (2) of *The main line* puts in a formalization note. So the
statement is in dimension `d` alone, and `fmlnote:pencil-claims` says that the formalization states
the definition a second time for a realization `(C, n, p)`, with the lemma that the two agree.
Moving the pin to a node of (4), as (b) moved its three, would leave without a Lean basis the edges
of the nodes of the old chapters that use this definition for the predicate by points. So one
`\uses` of (3) points forward, to `def:pencil-panel-realization`.

**Where the nodes and the pins went.** Each definition is an adjective on a realization
`(C, b, Π)`, where it was a statement about `G`; the pins are as they were, and
`fmlnote:pencil-claims` says that in the formalization the three are statements about `G` (that it
has a realization at the deficiency rank, one that also has independent normals, one that is also
nondegenerate).

- **`def:pencil-d-rank-hypothesis`**: "at the deficiency rank" if
  `rank R(G, C) = D(|V(G)| - 1) - def_d(G)`. Two pins. Against the Lean
  (`HasGradedPencilRealization`): some framework, normals and subspaces form a pencil realization
  whose rows span a space of that dimension, with the dimension of the deficiency an argument of
  its own, which the note has.
- **`fmlnote:pencil-claims`**, 18 lines for 21: the three statements about `G`; the argument `d'`,
  with the theorems at `d' = d` and the embedding as the reason; the second statement at `d = 3`.
  Cut: the list of the four definitions that have the argument, and that the comparisons at `d = 3`
  are formalized for every `d'`.
- **`def:pencil-d-distinct-realization`**: "linearly independent normals at adjacent bodies". One
  pin, which also requires the deficiency rank (the note).
- **`def:pencil-d-nondegenerate`**: conditions (i) to (iii) as they were, for `(C, b, Π)`. Three
  pins; the note that listed them is a source comment. Its last sentence, on a multigraph that has
  one at the deficiency rank, is cut, as "at the deficiency rank" is now defined for a
  realization.

**What the old subsections keep, for (d).** "The two forms of claim (b)", with a four-sentence
opener: `def:pencil-distinct-realization`, two paragraphs and `lem:pencil-d-rank-agrees-three`.
"Nondegenerate realizations in dimension three": `def:pencil-nondegenerate`,
`lem:pencil-feasible-hub-conditions`, the paragraph on how the conditions in dimension `d` were
chosen, `lem:pencil-d-nondegenerate-three` and the table. Neither has a label. Six sentences of
them are reworded to cite (3) (the two openers, the paragraph "Neither of the two conditions", the
paragraph on how the conditions were chosen, and two sentences of the opener of the text on the
polarity).

`scripts/blueprint-deps.py`, against the parent: every count as it was (nodes 759, pins 1224,
missing edges 26, `\uses` with no Lean basis 176, reached only through another pinned node 109,
pins that nothing reaches 220).

**The builder's calls, for the PI's read.**

1. *The definitions are adjectives on a realization*, as the cold reader proposed (part 5) and as
   the reduction chapter's opening has them, so that "a pencil realization at the deficiency rank
   with linearly independent normals at adjacent bodies" is read from two definitions.
2. *The pin by points stays at `def:pencil-d-rank-hypothesis`*, with the clause in the note; (b)
   moved its clauses to a node of (4).
3. *`sec:pencil-nondegenerate` is the label of (3).*
4. *"Nondegenerate in dimension `d`" is kept.* The reader's two names for the two nondegeneracies
   are open with the PI; a paragraph at `d = 3` says why the words "in dimension `d`" are there.
5. *Why claim (b) is about simple graphs* (two bodies joined by two edges) follows the second
   definition, in dimension `d`, moved up from the paragraph "Neither of the two conditions".
6. *The bound `4 - |T|`* is a remark at the end of (3); the overview tells the same.
7. *Conditions (ii) and (iii) are read in the polar form* (two of the planes meet in at most a
   line, three in at most a point, four in no point; three points not on a line), new sentences.
8. *`(b, Π)` for a nondegenerate realization* is kept, "as the later chapters do".

**For the later commits.**

- *(d)*: the two old subsections above; `lem:pencil-d-rank-agrees-three` and the definitions by
  points still say "given by its normals and points", and three statements name
  `def:pencil-d-rank-hypothesis` for a realization by points; the table of the four comparisons.
  Four module docstrings name a subsection for nodes that have moved (`Pencil/Statement.lean`,
  `Pencil/Motive.lean`, `Grade/Nondegenerate.lean`, `Grade/TwoPencil.lean`); they are set right in
  one commit when (d) and (e) have placed the nodes.
- *(e)*: the remark on the bound `4 - |T|`, with `rem:pencil-d-strongest`.

## The rebuild, (d): dimension three (item 35 (d), 2026-12-19)

Subsection (4), `sec:pencil-duality`, is complete. Its first three nodes were written by (a) and
(b). The rest is written anew: the polarity, the two forms of claim (b), nondegeneracy by points
with its two necessary conditions, and the comparison with nondegeneracy in dimension three. It is
423 lines and 2,933 words, where the old text had 553 lines in three subsections, and the chapter is
1,131 lines for 1,258. The two old subsections without labels are gone. Text only: no Lean file,
pin or label changes.

**The main line**, in its order: a pencil realization at `d = 3` is `(C, n, p)`, one object with
`(C, n, p^⊥)`; adjacent bodies are mutually incident; the polarity takes `(C, n, p)` to
`(*C, p, n)`, of the same rank; so a multigraph has a realization at the deficiency rank with
distinct panels at adjacent bodies exactly when it has one with distinct points; a realization is
nondegenerate under conditions (i) to (iii) on its points and normals, and a multigraph with one
satisfies two conditions on its bodies of degree at least three; `(C, n, p^⊥)` is nondegenerate in
dimension three exactly when its polar is nondegenerate; so the three claims of the theorem at
`d = 3` follow from those in every dimension. Off it: two formalization notes.

**Where the nodes and the pins went.** Every node keeps its label and its pins. The statements take
the triples, `(C, n, p)` for a realization and `(*C, p, n)` for its polar.

- **`lem:pencil-self-dual`**: "`(*C, p, n)` is a pencil realization of `G`, with hinges
  `A_e^⊥`", where it said "the framework on `G` with the hinges `*C_e`". Its note is 10 lines for
  20, and says what the proof does, what the formalization does, and why. These are the three
  places of the PI's question at 35 (a), where the old text called `C_e` a hinge.
- **`def:pencil-distinct-realization`** and **`def:pencil-nondegenerate`** are adjectives on a
  realization `(C, n, p)`, as the definitions of (3) are; the second loses its last sentence, on a
  multigraph that has one at the deficiency rank. `fmlnote:pencil-claims`, in (3), says that the
  two are statements about `G` in the formalization, as its three are. The first takes
  `\uses{def:pencil-panel-realization}`, which its statement cites.
- **`lem:pencil-d-rank-agrees-three`**: both statements and both pins, with the triples.
- **`lem:pencil-feasible-hub-conditions`**: as it was; its proof opens "Let `(C, n, p)` be a
  nondegenerate realization".
- **`lem:pencil-d-nondegenerate-three`** is stated for a pencil realization `(C, n, p)`:
  `(C, n, Π)` with `Π_v = p_v^⊥` is nondegenerate in dimension three exactly when the polar
  `(*C, p, n)` is nondegenerate. The old statement wrote `Π_v = n_v^⊥` with normals `b`, so that
  `n` was the point (the cold reader's part 7, item 4). Against the Lean
  (`isNondegPencilPlaneRealization_two_iff`): its normals `b` and vectors `n` are the text's `n`
  and `p`. The proof's last paragraph gives the two statements about `G` in both directions, the
  converse from the conditions alone, as the Lean has it. The note that listed its pins is a source
  comment.

**Moved out, for (e)**: the paragraph on Whiteley's jointed sheetworks, which now follows
`lem:pencil-closed-nbhd-det`, with "of the same kind as `lem:pencil-self-dual`".

**Cut**, by rule (1): the opener of the text on the polarity, 17 lines on which proofs use the
lemma; "The polar of the polar has the normals and the points of the given realization"; the
paragraph "Neither of the two conditions is part of the definition" (subsection (3) has why claim
(b) is about simple graphs); the two openers of the old subsections; the lead-in that explained the
letter `n` of the old comparison lemma; the table of the four comparisons, for a closing paragraph
of four sentences on how each claim at `d = 3` follows. In `pencil-theorem.tex`, the cell of "Where
the details are" for dimension three names `sec:pencil-duality` alone.

`scripts/blueprint-deps.py`, against the parent: nodes 759, pins 1224, missing edges 26, `\uses`
with no Lean basis 176, reached only through another pinned node 109, pins that nothing reaches
220, each as it was.

**The builder's calls, for the PI's read.**

1. *The table of the four comparisons is cut* (the work log left it to the PI). With the triples,
   two of its rows compare one object with itself, and the closing paragraph has the other two.
2. *`lem:pencil-d-rank-agrees-three` keeps its first statement*, on claim (a), which in the text's
   objects is one framework with one rank; the formalization has two predicates there, and its
   first pin is their equivalence.
3. *The letters*: `(C, n, p)` and `(*C, p, n)` at `d = 3`, in every statement of (4); `(C, b, Π)`
   only where a realization in dimension three is compared.
4. *The definitions by points are adjectives on a realization*, as in (3).
5. *The opening of (4) has a third sentence*, on what the subsection derives; the PI read the first
   two.
6. *One sentence says why the polarity is at `d = 3` only* (Tay and Whiteley), in the paragraph
   before the lemma, where it was a paragraph of its own.
7. *The paragraph before the two necessary conditions is kept at ten lines*: it is why condition
   (iii) is for bodies of degree at most two.
8. *"The path on three bodies"*, the example that (i) and (ii) do not imply (iii), is kept in the
   main text.

**For the later commits.**

- *(e)*: the subsection on the cycles, with `lem:pencil-closed-nbhd-det` and the paragraph on the
  sheetworks after it; `rem:pencil-d-strongest`, which ends (1); the remark on the bound `4 - |T|`,
  which ends (3). The cycle lemma says "given by its normals and points", and its lead-in "the
  first form of claim (b)".
- *The docstrings*: four module docstrings name a subsection for nodes that have moved, and the
  lead of `HasNondegPencilRealization` names "its last sentence" of a definition that has lost it.

## The rebuild, (e): examples and remarks (item 35 (e), 2026-12-19)

Subsection (5) is written anew. `sec:pencil-cycle` keeps its label and is titled "Examples and
remarks": 123 lines and 904 words for 133 lines. With it every subsection of the chapter is
rebuilt: 1,121 lines and 7,959 words, where item 26's second version had 1,404 and 10,528. By
subsection: the opening and (1), lines 1 to 144; (2), 146 to 405; (3), 407 to 573; (4), 575 to 997;
(5), 999 to 1,121. Text only: no Lean file, pin or label changes.

**The main line**, in its order: no later proof uses the subsection; the triangle and the 4-cycle
have pencil realizations at the deficiency rank, with the standard basis vectors as normals; the
points of a closed neighbourhood lie in one plane, so four of them have determinant zero, and a
general molecular framework on a graph with a body of degree at least three is not a pencil
realization; one remark, on Whiteley's jointed sheetworks.

**Where the nodes and the pins went.** `lem:cycle-pencil-realization` (one pin) and
`lem:pencil-closed-nbhd-det` (two pins, their order now a source comment) are as they were, stated
with the triple `(C, n, p)`. The cycle's proof gives each edge the hinge `n_i^⊥ ∩ n_{i+1}^⊥`, where
it said that the extensor "lies in the panels of both of its ends". The paragraph on the sheetworks
is a remark without a label, 16 lines for 20.

**Cut**, by rule (1): "No later proof uses the lemma", said of each lemma, for one sentence in the
opener; that the lemma does not treat the cycles on five and six bodies; "the first form of claim
(b)"; that a framework whose motions are constant has rank `6(m - 1)`, now in the lead-in; two
sentences of the sheetworks paragraph (the incidence of the polar sheetwork, and that the theorem
is on statics, said once now).

`scripts/blueprint-deps.py`, against the parent: every count as it was.

**The builder's calls, for the PI's read.**

1. *The two remarks stay where they are*: `rem:pencil-d-strongest` at the end of (1), where the PI
   read it, and the remark on the bound `4 - |T|` at the end of (3). The outline of 32 (e) had the
   first in (5); rule (1) of *The main line* has one remark at the end of a subsection, and each
   answers a question that its definition raises.
2. *The title is "Examples and remarks"*, under the old label.
3. *The lemma on the determinant stays a lemma*, with its two pins, and its lead-in says what it is
   for: a general molecular framework is not a pencil realization.
4. *The sheetworks are a remark.*
5. *`def:pencil-panel-realization` still has "with normals `n_v` and points `p_v`" in italics*, as
   the PI read it at (a); no text of the chapter uses the phrase now.

**For the docstring commit**: the module docstrings of `Pencil/Statement.lean`, `Pencil/Motive.lean`,
`Grade/Nondegenerate.lean` and `Grade/TwoPencil.lean` name a subsection for nodes that have moved,
and the lead of `HasNondegPencilRealization` names "its last sentence" of a definition that has
lost it.

**The docstrings, landed 2026-12-19** (a Lean commit, docstrings only; `lint.sh` check 9 at 0 before
and after). The module docstrings of `Pencil/Statement.lean`, `Pencil/Motive.lean`,
`Grade/Nondegenerate.lean` and `Grade/Realization.lean` name the subsection or the node where each
of their statements now is. `Grade/TwoPencil.lean`, named above, needed no change: both of its
lemmas are in `sec:pencil-extension`, and (b) had set its clause right. Two leads are corrected:
`HasNondegPencilRealization` named "its last sentence" of `def:pencil-nondegenerate`, which (d) cut,
and `HasDistinctPencilRealization` named two reasons that "the chapter gives after
`def:pencil-distinct-realization`", of which the chapter now gives one, in (3).

**The PI's read of (b) to (e), 2026-12-19: passed.** The twenty-nine calls of (b) to (e) stand as
built; the PI's words are in `item30-the-pi-read.md`, *The rebuild's other four subsections*.
