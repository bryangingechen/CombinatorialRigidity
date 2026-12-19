# The reads of the reduction chapter, merged (Phase 45d, item 11; 2026-12-03)

Two reports on `blueprint/src/chapter/pencil-reduction.tex` as it stood at `db7746ce` (unchanged
since the PI signed it off as the exemplar on 2026-12-02), banked unchanged:
`reduction-reader-a.md` (the cold reader of design doc §4, an Opus agent, given the reader copies
of the chapter, of `pencil-theorem.tex` and of `pencil-realizations.tex`) and
`reduction-reader-b.md` (a Mythos agent, given also `exemplar-rounds.md`, who read for what the
PI's six rounds found). Neither could write in the repository; the coordinator placed both files.
**The readers' places are lines of the reader copy** (645 lines; `python3
notes/pencil-read/reader_copy.py OUTDIR blueprint/src/chapter/pencil-reduction.tex` at `db7746ce`
regenerates it). A reader's line `n` is source line `n` up to 83; after that the `\lean`,
`\leanok` and `\uses` lines of each node drop out, and the offset grows from 3 (reader 84) to 55
(reader 645). This file names places by subsection and node. Both readers consulted the
realizations chapter as it stood at `db7746ce`, before `3f496ad4` rewrote its opening, so each
finding about that chapter was checked against it as it is now.

**The boundary.** The PI signed this chapter off as the exemplar. So this commit changes it only
where a sentence is false or wrong in type as written, where it contradicts itself, or where it is
stale against the realizations chapter as it now is (a name, a label, a part of a lemma, a symbol,
a term the two chapters now use differently): the work log's *Hand-off*. Everything else is
recorded for the PI (P1 to P10), for item 21's stop. A report is evidence about the text, not
instructions: each finding was checked against the text, and against the Lean, the earlier
chapters, the source or a command where it turns on one (named in the entry). References: "A 4.1"
is reader A's section 4, item 1; "A Q3" its question 3; "A §2" its table of terms; "B R3 N2"
reader B's round 3, its second "near" (B1 a "breaks"); "B 2.4" its section 2, item 4; "B 3.1" its
section 3, item 1.

## How far they got, and where they agree

Both read the whole chapter, B twice. Neither found a false statement of mathematics in a result.
A re-derived the proofs and checked numerically, modulo a large prime with random data: the ranks
of base case (1) at `d = 3, 4, 5` with no edge to three edges, the transport identity, the move
and the cut at `d = 4, 5, 6`, the parallel-edges construction at `d = 4`; and by hand the
deficiency across a cut, the contraction's deficiency, `Z` against `Z′`, the contraction
loopless, `h` on the flats and the case split. All came out right. A's summary (A §6) is correct,
checked against the chapter. Where the two agree: "the four constructions" against "three of the
four" (A 1.2, 4.2; B R2 N1, 3.5); the example in the paragraph on why two-edge-connected, which
does not say where the chain attaches (A 4.3; B R2 B1); the sentence on the hypothesis of the
parallel-edges lemma, which leaves out the three bodies (A 1.5, 4.4; B R3 B1); the paragraph on
the change of reading (A 1.1; B R3 B3, 2.3, 3.1 to 3.3); the count of step (4) through screw
assignments on `V(G)` (A 1.6, 3.4; B R5 B1); "is their case" (A 3.3; B R3 B2); why base case (2)
meets the hypothesis of the theorem it cites (A 3.2; B R2 N2; J1); and the terms of earlier
chapters given by a citation only (A §2; B R3 N3 to N6).

## Fixed: false, wrong in type, contradicting itself, or stale

Ten places in nine entries. Each fix is a clause or a sentence; nothing else in the chapter moved.

- **F1. "`S(x) − S(y)` in the span of the hinge"** (the proof of `lem:pencil-d-base-case`) **and
  "lies in the span of its hinge"** (the proof of `lem:pencil-d-loop-case`; A 4.1). Wrong in type.
  Checked: the realizations chapter defines a hinge as a `(d − 2)`-flat, a subspace of `K^{d+1}`,
  and a motion by "`S(u) − S(v)` is a multiple of `C_e`" (its notation paragraph, since
  `3f496ad4`); `S` takes values in the screw space. The base case's own third item writes
  `S(u) − S(v) ∈ K C_1`. **Fixed**: "a multiple of the extensor `C_e` of the hinge of every edge
  `e` with ends `x` and `y`", and at the loop "is a multiple of `C_B`".
- **F2. "In each of the four constructions"** (the preliminaries) **against "Three of the four are
  explicit constructions"** (the opening; A 1.2, 4.2, Q1; B R2 N1, 3.5). Everywhere else in the
  chapter "the four" are the four cases. The four meant are those the realizations chapter lists
  (`sec:pencil-extension`: on two bodies, across a cut, at parallel edges, at a loop). **Fixed**:
  "In each construction of this chapter, on two bodies, across a cut, at parallel edges and at a
  loop,".
- **F3. The example of the paragraph on why two-edge-connected** (A 4.3, 1.3, Q2; B R2 B1).
  Checked with the committed command behind it (the work log's *Current state*: `printf
  'Nhc?HC@@K??@?@??__G\n' | PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --g6
  --show 2`). Its graph has 15 bodies and 17 edges: the cycles `0-1-2-3-4` and `5-6-7-8-9`, the
  edge `2-7`, and the chain `0-10-11-12-13-14-5`. So the ends of the chain (0 and 5) are bodies of
  the cycles other than the ends of the edge (2 and 7). The script puts the graph in its class C
  (the first five rows of the `d = 3` table fail) and not in its residual; the chain has five
  interior bodies. With an end of the chain at an end of the edge, that body is a cut vertex, and
  the cut-vertex row comes first (A, checked by hand). **Fixed**: the clause "the ends of the chain
  being bodies of the cycles other than the ends of the edge". The rest of the paragraph, and the
  dimension of the claim, are P1.
- **F4. "Of `G` itself, only the two edges are assumed"** (the opening of step (4); A 1.5, 4.4;
  B R3 B1). False: the statement also assumes at least three bodies, and so does the pin
  (`hasGradedPencilRealization_of_parallel`, `hV : 3 ≤ V(G).ncard`). **Fixed**: "only the two
  edges and at least three bodies are assumed". Whether the hypothesis is needed (A Q5): P7.
- **F5. "Base case (2) is the hypothesis of `rthm:pencil-theorem-reduction`"** (the paragraph
  after the table; A 4.5). False in dimension `d ≥ 4`; and at `d = 3` that hypothesis is the
  second form of claim (b), base case (2) its first. **Fixed**: "At `d = 3` and in the second form
  of claim (b), base case (2) is the hypothesis of …". The proof of
  `lem:pencil-d-distinct-statement` already says how the two meet.
- **F6. "Contains the flats `Π^⊥` of both"** (the proof of `lem:pencil-d-cut-case`; A 4.6). After
  the move the flats of the bodies of `V_2` are `(gΠ_w)^⊥`, and the proof wrote `Π` for the
  subspaces before the move. **Fixed**: "contains the flats of both".
- **F7. "Each case of the reduction is a lemma of its own, with the count of its rank in full"**
  (the opening; B R3 N1), against the next paragraph, by which base case (2) only derives its
  statement from the later chapters. **Fixed**: "and the rank of each construction is counted in
  full".
- **F8. "A simple two-edge-connected graph on any number of bodies"** (the lead-in of the
  induction; B R1 N3), against item (2) of the theorem, `|V(G)| ≥ 3`. **Fixed**: "on any number
  `|V(G)| ≥ 3` of bodies".
- **F9. The paragraph on the change of reading, in the realizations chapter's terms** (A 1.1;
  B R3 B3, 3.1, 3.2, 3.6). Checked against the realizations chapter as it now is. Its opening has
  a paragraph "One reading changes between `sec:pencil-theorem` and the later chapters", on the
  lifted point, read at `d = 3` as the point and in the later chapters as the normal. It calls the
  two conditions of claim (b) its first form (independent normals) and its second (distinct
  points). And a realization described at `d = 3` by normals and points is a "pencil realization
  with points", one unbroken term since its T4. This chapter's paragraph opened with the same phrase
  and never said what is read, called the two forms "conditions", and wrote "a pencil realization
  as in `sec:pencil-theorem-statement`". **Fixed**: the opener names the reading ("the lifted point
  of a body is read as its normal, not as its point") and cites the realizations chapter, which
  the chapter now cites for the first time (B 3.6; the three pointers B lists are true and stay);
  "a pencil realization with points"; "The second form of claim (b) in
  `sec:pencil-theorem-reduction`, …, is replaced here by the first, …"; "exchanges the two forms".
  The paragraph's order (B 2.3) is P8. The proof of `lem:pencil-d-distinct-statement` ("to those
  with distinct points at adjacent bodies", B 3.2's second place) uses no name, and stays.

## Checked, and not a fault

- **C1.** `g` and `h` (A 1.4): the statement of `lem:pencil-d-projective-transport` says which map
  acts on what, and its closing says that at `d = 3` the points move by `h`, as the hinges do. A
  calls it a slow spot.
- **C2.** `lem:relative-deficiency-rank-bound`, where the overview cites `lem:deficiency-rank-bound`
  (A §2, 4.7, Q4). Checked in `deficiency.tex`: the first, for screw assignments on a set
  `B ⊇ V(G)`, is the second at `B = V(G)`; both ask nonzero hinges at the edges that are not loops.
  Two labels for one bound in two chapters, both true.
- **C3.** `lem:pencil-d-lifted-rank-distinct`, where the overview cites
  `lem:pencil-d-config-realization` (A §2). Checked in `pencil-d.tex`: the first is the statement
  the proof uses (a general lifted picture at the deficiency rank gives a realization with
  independent normals at adjacent bodies), and its proof uses the second.
- **C4.** The content of `lem:theorem-55-base` (A 3.7): stated in `panel-layer.tex`, a file the
  reader did not have.
- **C5.** KT Lemma 6.2 at "p. 673", where the overview has "pp. 673–674" (A 4.8). Checked in the
  PDF: the statement and the construction (6.2) are on p. 673, and the proof ends on p. 674. The
  chapter cites the construction, the overview the lemma.
- **C6.** "With `u = v`" in the proof of `lem:pencil-d-loop-case` (B R3 N8): it names the instance
  of the cited lemma, both ends `v`.
- **C7.** A lemma cited for a count (B R5 N4): `lem:reduction-measure` states it, and the pin uses
  it.
- **C8.** One fact, two citations (B R5 N6). Checked: `lem:theorem-55-base` is stated for the
  motions of a framework, as base case (1) uses it, and `lem:rank-parallel-full` for the screw
  assignments that satisfy the constraints at two edges, as step (4) uses it. Each is true at its
  site.
- **C9.** "The formalization finds" (B R6 N5): B's own verdict is that the idiom is accepted, and
  the realizations chapter's notes use it.
- **C10.** The citation for the polarity (B 3.3), checked against the realizations chapter as it
  now is: its table cites `lem:pencil-d-rank-agrees-three` for the two forms "exchanged by the
  polarity", and that lemma's proof is the polarity. At `db7746ce`, which B read, the chapter cited
  it for the equivalence alone.
- **C11.** No part of `lem:pencil-d-two-pencil-extension` is cited (B 3.4). A citation of the whole
  lemma is true at each site, and the realizations chapter says which parts the reduction uses.
  B found no part number cited wrongly.
- **C12.** "Deficiency rank" defined in both chapters (B 3.7): one definition, there of what a
  multigraph has, here of a realization of it.

## Judged wrong

- **J1. "The proof of base case (2) does not say why the cited theorem applies"** (A 3.2, Q8;
  B R2 N2). `thm:pencil-d-coverage` (`pencil-d.tex`) states the case: "In particular, so does that
  of every simple 2-edge-connected graph on at least three bodies", with a pin of its own
  (`Graph.HasLiftedRankGrade.of_twoEdgeConnected`). Neither reader had that file.
- **J2. "`lem:block-rank-cut` is stated for a crossing edge, not for `c = 0`"** (A 3.5). It is
  stated for a set `C` of at most one crossing edge (`rigidity-matrix.tex`), `|C| = 0` included.
- **J3. "`lem:pencil-contraction-deficiency` is stated at `d = 3` and `d = 2` only"** (A 3.6,
  Q9). It is stated for every `D ≥ 2` (`molecular-induction.tex`); the overview restates it at
  `D = 6` and `D = 3`.

## For the PI (recorded, not done)

Each is a rule of the six rounds applied further than the PI applied it, a proof told more
simply, a question of a term or of structure, or a formalization note that records a longer Lean
argument. They are the last bullet of `notes/pencil-read/item21-for-the-pi.md`, for item 21.

- **P1. The paragraph on why two-edge-connected** (A 1.3, 3.1, Q2; B R2 B1, 2.6). The PI put it
  off at the fifth round ("OK, I think this will be easier to evaluate after you make the proposed
  edits", `exemplar-rounds.md`), and it has had no word since. Its example now says where the
  chain attaches (F3). Left: (a) it turns from this induction to the induction on lifted pictures
  and to ear decompositions, which nothing in the chapter uses (B: its first two sentences belong
  here, the rest in the overview's subsection on the induction); (b) the dimension of its claim:
  the command checks the `d = 3` table; at `d ≥ 4` the graph has `def_4 = 0 ≠ def_3 = 1` (A), and
  which step applies there is unchecked, while the paragraph cites `thm:pencil-d-coverage` in
  dimension `d`; (c) "bridge", "chain of bridges" and "ear decomposition" are not defined in the
  chapter. "Ear decomposition" is also one of *Blockers*' three points the sign-off did not speak
  to.
- **P2. The count of step (4)** (A 1.6, 3.4, Q6; B R5 B1). The proof compares motions as screw
  assignments on `V(G)`, with `S(w)` free in `Z′`, and "the body `w` is on no edge of
  `G/{u, w}`" reads as if `w` were a body of the contraction. The overview argues by restriction
  to the bodies other than `w`, in two sentences. A proof told more simply; whether the Lean
  (item 17's `finrank_span_rigidityRows_eq_add_of_identify`) then follows the text is principle
  D's question.
- **P3. The base case's formalization note** (B R4 N2; R3 N7, the same as R4 N1). It records two
  places where the Lean argues longer than the text, and gives no reason. By principle D a
  finding: S25 of design doc §6, with both arguments named. The note is principle D's pattern of a
  note in prose (item 15), so a change of it changes the pattern. Its "at two steps", where the
  chapter's steps are (3) and (4), goes with it.
- **P4. The closings "At `d = 3`" inside each proof** (B 2.5, 2.4, 2.1, R5 N5). B would put them
  after the proof, as the realizations chapter places its comparisons. They have drawn in notes on
  use (in the proof of the move, "defines the hinge of the cut edge", in a lemma with no cut), a
  sentence repeated at the cut, and a step of the loops' proof that the proof itself skips (that
  such a `B` exists, as `Π_v` has dimension three). Their shape is one of *Blockers*' three points.
- **P5. The rules of the rounds applied further** (B R1 B1, B2, N1, N2; R3 N2, N9, N10; R6 N1 to
  N4). "Fewer bodies than `G`" in words in the theorem's proof and in the application, where the
  items say `|V(H)| < |V(G)|`, and sizes in words in the lemmas' statements; the proof's case
  split lists base case (2) last; `m` named only for `m ≥ 2`; "its proof" and "its subsection" of
  a graph; `G` not introduced in two statements (`lem:pencil-d-loop-case`,
  `lem:pencil-d-projective-transport`); "the cut step", "the cut case"; a subsection, an
  application, a lemma and a step as agents (round 6, all "near").
- **P6. Terms of earlier chapters given by a citation and no gloss** (A §2; B R3 N3 to N6):
  two-edge-connected (cited; the overview defines it), cut, side and crossing; the value of a
  partition and `def_d`; `def(G̃)`; `Λ_h` and the screw map; minimality; the panel as `b_v^⊥`;
  that multigraphs are finite. The realizations merge's L3 (3) asks this of a later chapter's
  notation paragraph; the exemplar does not do it.
- **P7. Statements and proofs that carry more than their use** (B R5 N1, N2, N3; A Q5). The
  parallel-edges lemma admits loops and is applied once, to a loopless `G`; whether its
  `|V(G)| ≥ 3` is needed beyond making `H` proper (A); the contraction's looplessness is told three
  times, the third in four lines; `lem:pencil-d-projective-transport` says "whose rigidity rows
  span a space of the same dimension", where its lead-in says "of the same rank", as the
  realizations chapter now does (its W8).
- **P8. Repetition and the order of paragraphs** (B 2.1, 2.2, 2.3; A Q7). Four pairs of the same
  sentence within sixty lines; the loops' opener gives the whole proof; the paragraph on the
  reading states its point fourth (its terms are fixed, F9; its order is the one the PI read at
  the fifth round); a sentence saying that at `d = 3` the cut is the polar of the overview's
  construction and the other three are the same (A).
- **P9. Wording that needs another chapter** (A 3.3, Q3; B R3 B2, 2.6). "Here for pencil
  realizations and without minimality (`lem:case-I-realization-nonsimple` is their case)":
  checked, that lemma is KT Lemma 6.2 for minimal `k`-dof-graphs and panel realizations.
  Sentences about the text's past ("of `G` itself, only … are assumed"; "either"). "The term is
  defined in `sec:pencil-theorem-prelim`" after the sentence that defines it.
- **P10. Names and places** (B 2.7, 2.8). The subsections have no labels and are named by position
  (item 12's table). One thing under two names: the cut edge `uv` and `e`; the generic body `v`
  and `w`; `D − (D − 1)m` and `D − m(D − 1)`; "graph" in a title, "multigraph" in its statement.
  "Hinge" for its extensor ("give `e` the hinge `C_B`", "the hinges are linearly independent"),
  where the realizations chapter's definitions keep the two apart, though it too writes "with
  hinges `C_e`" in `lem:pencil-self-dual`. "Let `d ≥ 3`" in every statement after "Throughout".
  Three unrelated remarks in the paragraph after the table.

## For later builders

- **L1.** Nothing here changes the pattern until the PI has answered P1 to P10. What B would have
  a later chapter copy, and what not, is B §4. *The PI answered on 2026-12-08, and item 28
  applied the answers: the last section of this file.*

## Counts

| Report | Findings | Fixed | Fixed, half for the PI | For the PI | Not a fault | Judged wrong |
|---|---|---|---|---|---|---|
| Reader A (6 lost threads, the table of terms and its 3 citations, 7 steps, 8 misstatements, 9 questions) | 34 | 9 | 4 | 9 | 7 | 5 |
| Reader B, section 1 (the six rounds: 5, 3, 13, 2, 7, 5) | 35 | 4 | 2 | 24 | 4 | 1 |
| Reader B, section 2 (eight items) | 8 | 0 | 0 | 8 | 0 | 0 |
| Reader B, section 3 (seven citations of the realizations chapter) | 7 | 4 | 0 | 0 | 3 | 0 |

Reader A: fixed 1.2, 1.5, 4.1 to 4.6, Q1; half for the PI 1.1, 1.3, 3.1, Q2; for the PI 1.6, the
table of terms, the citation of `lem:case-I-realization-nonsimple`, 3.3, 3.4, Q3, Q5, Q6, Q7; not
a fault 1.4, the two other citations, 3.7, 4.7, 4.8, Q4; judged wrong 3.2, 3.5, 3.6, Q8, Q9.
Reader B, section 1: fixed R1 N3, R3 B1, B3, N1; half R2 B1, N1; not a fault R3 N8, R5 N4, N6,
R6 N5; judged wrong R2 N2; the rest for the PI. Section 3: fixed 3.1, 3.2, 3.5, 3.6; not a fault
3.3, 3.4, 3.7.

## The second version (item 28, 2026-12-08)

The PI answered P1 to P10 at item 21's stop (`item21-for-the-pi.md`, the bullet "Ten things from
the reads of the reduction chapter", parts 1 to 10), and item 28 applied the answers in one
commit, with part 1 of the realizations chapter's list where it names this chapter (6.1). No pin,
label or `\uses` changed, and no Lean. Places are by subsection and node. "The builder's call"
marks a wording or a place that the entry left open.

- **P1.** The paragraph on why two-edge-connected is its first two sentences. The rest is cut,
  for item 10 to move as written (`notes/Phase45d.md`, item 10, has the commit and the lines).
- **P2.** "The rank" in the proof of `lem:pencil-d-nonsimple-case` is told by restriction to the
  bodies other than `w` and by extension, as the overview tells it. A formalization note after
  the proof says what the formalization does (motions on one fixed set of bodies, the screw at
  `w` arbitrary, the map `S ↦ S(w) − S(u)`) and why. It cites
  `sec:molecular-rigidity-matrix-blocks` for the fixed set. The pointer to item 6's note on the
  ambient sets is a debt (the work log, item 6).
  *The coordinator's read (2026-12-08)*: the note is eight sentences, where the recommendation
  the PI accepted at 7.2 said "a formalization note of one or two sentences"; it has the three
  parts of *A note's reason*, one idea to a sentence. Its length is for the PI's read (item 30).
- **P3.** The note after `lem:pencil-d-base-case`: "in two places"; its second sentence is the
  reason; each place ends with the other proof that uses the same Lean lemma
  (`lem:pencil-d-lift-small`, `lem:pencil-d-nonsimple-case`; the calls are in
  `Grade/LiftSmall.lean` and `Grade/Arms.lean`).
- **P4.** The eight paragraphs "At `d = 3`" follow their proofs, before a formalization note
  where there is one (the builder's call), and the opening says so. Of what they had collected:
  the loops' step is in its proof; "defines the hinge of the cut edge" is cut from the proof of
  the move; the three sentences on dimension `d` are one sentence of the preliminaries, on `B`
  as a line and the hinge as its polar (the builder's call).
- **P5.** Symbols in the proof of `thm:pencil-reduction` and in its conclusion, in the
  application, and in the statements of the base case, the two-edge-connected case and the
  parallel edges; `m` in the base case and its note, `c` from the start of the cut's proof. The
  main theorem's statement and the paragraph on the loops keep "at least one body", as the
  overview's theorem has it (the builder's call). Base case (2) is first in the case split, here
  and in the overview. `G` is introduced in the two statements. "Step (3)" for "the cut step".
  The two sentences of call A: "In the last subsection we apply the theorem to pencil
  realizations, with the four lemmas as its four cases, and add the loops"; "to the property
  that the four lemmas prove in its four cases".
- **P6.** In "Throughout": finite; the panel as `b_v^⊥`; the value of a partition and `def_d`,
  with `def(G̃)` there and no longer in the cut's proof (the builder's call: every cited lemma on
  the deficiency writes it); cut, side, crossing, two-edge-connected. At its one use: the screw
  map, in the statement of `lem:pencil-d-projective-transport`; a minimal graph, in the proof of
  step (4).
- **P7.** `lem:pencil-d-nonsimple-case` is stated for a loopless `G` with `|V(G)| ≥ 3` and
  `m ≥ 2` edges between `u` and `w`, and its proof has no loops. The contraction's looplessness
  is told once, in the theorem's proof; the sentence after the table and the clause of step
  (4)'s opener are cut. "Of the same rank" in `lem:pencil-d-projective-transport`.
- **P8.** Each of the four pairs is told once (mutual incidence after the cut's proof; the ends
  of a loop in the loops' proof; independent normals under their heading; the looplessness as in
  P7). The loops' opener says what is built. The paragraph on the reading opens with the form of
  claim (b). Reader A's sentence on the polar is two sentences there, **and corrected**: the
  constructions across a cut and, with independent normals, on two bodies joined by one edge
  are the polars of the overview's; in the others the two ends of an edge have one point and one
  panel. "The other three are the same" (A Q7, P8) is not true of two bodies joined by one edge,
  where the overview has distinct points in one panel. With it the paragraph after the cut's
  proof lost "This is the cut case of … with the points and the panels exchanged", said once, up
  front (the builder's call).
- **P9.** "Katoh and Tanigawa state that lemma for panel-hinge realizations of minimal graphs,
  the graphs in which deleting any edge raises the deficiency
  (`lem:case-I-realization-nonsimple`)": the statement checked in the PDF, p. 673; the gloss is
  the overview's. The sentence on what the lemma assumes of `G`, "either", and the pointer after
  the definition of "mutually incident" are gone.
- **P10.** The cut edge is `e`; the letter `v` is not a generic body where it is an end; one
  form `D − (D − 1)m`; "graph" for a simple one in item (2) and in the lemma, with a gloss in
  "Throughout". "Hinge" for its extensor is said once, in "Throughout". "Let `d ≥ 3`" stays in
  every statement. The subsections' labels wait for item 12's table.
- **6.1.** "A pencil realization in dimension `d` is a pencil realization as
  `sec:pencil-theorem-statement` defines it, with the points `p_v`."

With them `blueprint/AUTHORING.md` has four rules, each with the PI's words or their date:
*Sizes in symbols* (principle B), *Where a proof ends* (C), *A note's reason* (D), *Titles and the
dimension* (E).

## The opening by principle F (item 32 (b), 2026-12-08)

The opening of the second version (lines 1 to 100 at `d23fdba5`) is rewritten by
`blueprint/AUTHORING.md` principle F, *The opening, and where the rest goes*, as the sample for
the PI (`item30-the-pi-read.md`). The first subsection is at source line 44, where it was at
101, after 332 words, where there were 848: the purpose (121 words), the order of the
subsections (164, as signed off) and three sentences of conventions (47). The chapter is 733
lines, where it was 737, and "The induction" 128, where it was 94. No statement, pin, label or
`\uses` changed. Places are by subsection. "The builder's call" marks what the rule or the
hand-off left open.

- **The purpose.** "It adds two things." is folded into the sentence it introduced. Two
  sentences are new, as rule (1) asks what the chapter proves and what uses it: the result in
  words (`thm:pencil-d-realization-theorem`), and its use (`cor:pencil-d-claims`, and at
  `d = 3` the overview's theorem).
- **The order of the subsections**: unchanged.
- **The conventions**, one paragraph: the field, `d` and `D`, a multigraph and a simple graph,
  and a pointer to `sec:pencil-theorem-prelim` for `def_d(G)` and the value of a partition. The
  three sentences that defined `d_G(P)`, the value and `def_d`, with `def(G̃)`, are cut: the
  preliminaries have the last two, with the same parenthesis on `def(G̃)`, and the chapter
  does not use `d_G(P)` again.
- **To "The induction", a paragraph of its own before the theorem**: a cut, its sides,
  "crosses" and two-edge-connected, as written.
- **To "The induction", the paragraph after the theorem's proof, which states the property**:
  the pencil realizations in dimension `d`, with `b_v`, the panel, `Π_v` and the flat; the
  deficiency rank; and "that is, distinct panels", with `def:pencil-d-distinct-realization`.
  The sentences on the table are now a paragraph of their own.
- **To "The induction", the paragraph after the table**, where one sentence already compared
  base case (2) with the overview: the two forms of claim (b) and the polarity; at `d = 3` the
  flat as a point `p_v`, with `lem:pencil-d-agrees-three`; the two sentences on which
  constructions are the polars of the overview's. The symbol `π_v` is dropped from them, as the
  chapter does not use it.
- **To "Base case (1)", a second paragraph before the lemma**: the subspace `B`, the hinge as
  its polar, `C_B` and `lem:pencil-d-two-pencil-extension`, as written; and "hinge" for its
  extensor, said once, here, before the proof that first uses it (the PI's call B of item 21
  had it in "Throughout", where the rule no longer puts a gloss).
- **To "Step (3)", the last sentence of its first paragraph**: at `d = 3` two bodies have such
  a subspace exactly when they are mutually incident, with the gloss and
  `rlem:pencil-theorem-cross-incidences`.
- **Cut, as a "reading" or a sentence about the text** (rule (3)): "Correspondingly, the lifted
  point of a body is read here as its normal, and in … as its point", whose fact is in base
  case (2), in its proof and in the paragraph after it (the opening's pointer to
  `sec:pencil-realization` goes with it); "The statements below are about the normals `b_v` and
  the subspaces `Π_v`, which are the polars of the panels and of the flats", whose fact is in
  the recalled definition (`b_v^⊥` is the panel, `Π_v^⊥` the flat); "A paragraph on the
  construction at `d = 3` follows the proof of each case."
- **Two "readings" outside the opening, reworded** (the builder's call: the hand-off names the
  opening). After base case (2): "the lifted points are the points of the bodies from the
  start", for "are read as". After `lem:pencil-d-cut-reposition`: "the vectors `b_u` and `b_v`
  span points of projective 3-space and `Π_u` and `Π_v` are planes through them, and for these
  points and planes the statement is that of", for "read with `b_u` and `b_v` as points and
  `Π_u` and `Π_v` as planes through them, the statement is that of".
- **Left, outside the opening**: "The four subsections that follow prove the lemmas in the
  order of the table", a sentence about the text that the opening's second paragraph also
  says; it was in the signed-off text.

**The builder's calls, for the PI's read of the sample.** (1) The roadmap names terms that it
does not define (two-edge-connected, the deficiency rank): a term is recalled at its first use
after the opening. (2) A family of terms moves together, to a paragraph between the
subsection's first paragraph and the theorem that states its cases by them; the first paragraph
is as signed off, and says "two-edge-connected" before that paragraph. (3) The relation with
the overview at `d = 3` is one paragraph, after the property and the table, and not a sentence
at each construction. (4) Three of the five moves are to "The induction", which is 34 lines
longer for them.

**For the builders that copy the sample.** A pointer to `sec:pencil-theorem-prelim` covers
`def_d(G)`, the value of a partition, rigid sets, contraction and "mutually incident". It does
not cover a cut, its sides and "crosses" (the overview defines none of them),
"two-edge-connected" (defined in the overview's subsection on the reduction), the deficiency
rank in dimension `d` (in its subsection on every dimension; its first subsection has `d = 3`)
or `d_G(P)` (its first subsection).

## The PI's read of the paragraphs (32 (c), 2026-12-18)

The PI's words: `item30-the-pi-read.md`, *The paragraphs of the sample*. Four places, by the
lines the PI read, rewritten in one commit; no statement, pin, label or `\uses` changed.

- **The two forms of claim (b)** (151 to 169, after the table). "First form" and "second form"
  had no gloss or pointer in the chapter. The paragraph now opens with the case `d = 3`, says
  that the overview's theorem states claim (b) in two equivalent forms, distinct panels and
  distinct points, and names each form by its condition, not its ordinal.
- **The hinge and its polar** (180 to 193, base case (1)). The list of constructions is cut. The
  hinge of an edge is defined first (the PI's follow-up: of an edge, as every use is), a
  subspace of dimension `d - 1` with its extensor, with a pointer to the realizations chapter; then the conditions at an edge as one chain of inclusions; then its
  polar `B`, by reversing them, and `C_B`. The abuse of "hinge" for its extensor is a paragraph
  of its own, after the definition.
- **"From the start"** (after base case (2)). Now said: in the overview the lifted point of a body
  is its point, here its normal, so there a lifted picture has distinct points without the
  polarity.
- **The move at `d = 3`** (after `lem:pencil-d-cut-reposition`). One sentence: the lemma is the
  overview's, with `b_u`, `b_v`, `Π_u`, `Π_v` in place of `p_u`, `p_v`, `π_u`, `π_v`. The
  sentence on the polars is cut, as the paragraph after the table and the one after the cut
  lemma say it.

**For 32 (d) and the builders that copy the sample**: a variant named by an ordinal ("the first
form") is named by its condition where the chapter uses it, or glossed with its pointer there; a
definition comes before the abuse of notation that follows it, which is said in its own
sentences; a term used only of one kind of object is defined of it ("the hinge of an edge"); a general fact is stated once, without the list of the places it applies; no idiom
("from the start") stands for a mathematical relation; a comparison with the overview's statement
is one sentence, "at `d = 3` this is …, with … in place of …".

## Symbols (2026-12-18)

The PI's words: `item30-the-pi-read.md`, *Symbols*. The notation, in six places; no statement's
claim, pin, label or `\uses` changed.

- **The property** ("The induction"): a pencil realization of `G` is written `(C, b, Π)`, and its
  rank is `rank R(G, C)`, the rigidity matrix of `def:rigidity-matrix` with the hinges `C_e`.
- **Base case (1)**: `Z(G, C)` for the motions, with `rank R(G, C) = D|V(G)| - dim Z(G, C)`; the
  constant normal and subspace are `b_0` and `Π_0`, as `b` and `Π` now name the maps.
- **The moving lemma**: `(C, b, Π)` goes to `(Λ_h C, gb, gΠ)`, with equal ranks; `Λ_h` is
  defined before the claim.
- **The cut**: `(C^i, b^i, Π^i)` on `G[V_i]`; `g` is the identity when `c = 0`, so the two cases
  share one construction; the rank bound is a display.
- **Parallel edges**: `(C', b', Π')` on the contraction; the bijection is
  `S ↦ S|_{V(G)∖{w}}` from `Z(G, C)` onto `Z(G/{u, w}, C')`, in the proof and its note.
- **The loops**: `(C', b, Π)` on `G - L`, with `Z(G, C) = Z(G - L, C')`.

Kept in words: "at the deficiency rank" (a defined term, matched against claim (a)), the
statements' claims, and the openers.

## The hinge, said once (2026-12-18)

The PI's question at the read of 35 (a), and the choice of two (`item30-the-pi-read.md`, *The
rebuild's first part*). Two places of the exemplar are rewritten, and the PI has read neither.

- **After the induction's proof**, the paragraph that recalls a pencil realization `(C, b, Π)`: the
  hinge of an edge `e` is a `(d-2)`-flat `A_e`, a subspace of dimension `d - 1`, and `C_e` is the
  extensor of a basis of it (`sec:pencil-d-realization`). The convention follows there, before its
  first use, "the body-hinge framework with the hinges `C_e`": "We also say hinge for the extensor
  of a hinge. So we give an edge the hinge `C_e`, and a hinge is nonzero, or two hinges are linearly
  independent, when their extensors are." It no longer says "as in `sec:pencil-realization`".
- **Base case (1)**, the paragraph before `lem:pencil-d-base-case`: it no longer defines the hinge a
  second time, nor its extensor, and its second paragraph, the convention, is gone. It opens "The
  hinge `A` of an edge `uv` lies in the panels of `u` and `v` and contains their flats", and
  `C_B` is "determined up to a nonzero scalar" where it is introduced. The PI's wording of 32 (c),
  that a hinge is the hinge of an edge, is kept at both places.

Seen, and left for 35 (b), which restates `lem:pencil-d-two-pencil-extension`: four proofs say that
an extensor "lies in the panel" and "passes through" a flat, terms that the realizations chapter has
not defined since 35 (a).

## Dimension three, a subsection (item 36, 2026-12-19)

The PI's point at the read of the reduction chapter (`item30-the-pi-read.md`, *The rest of the
reduction chapter*): the comments at `d = 3` in a subsection of their own, as in the realizations
chapter. The chapter has a new last subsection, "Dimension three", of 75 lines and 627 words,
written by principle F, *The main line*; the ten places it gathers had 57 lines. The chapter is 761
lines for 744. No node, pin, label or `\uses` changes (`scripts/blueprint-deps.py`: 759 nodes and
1224 pins, as before). The PI has read none of it as it stands.

**The main line**, in its order: at `d = 3` the flat of a body is a point, `(C, b, Π)` is the
realization `(C, b, p)` of the overview, and a hinge is a line in the panels of its ends through
their points; the theorem gives claim (a), and claim (b) with distinct panels, and the polarity
gives the form with distinct points; what each case of the induction is at `d = 3`, a list in the
order of the theorem; the overview's reduction proves the form with distinct points, and its
constructions at a cut and on two bodies joined by one edge are the polars of the chapter's.

**Where the ten places went.**

- The paragraph of "The induction" (22 lines): what a realization is at `d = 3`, to the opener;
  the two forms of claim (b), to the second paragraph; the comparison with the overview's
  constructions, to the last paragraph; base case (2) as the hypothesis, to that case's item. Its
  last sentence, on Katoh and Tanigawa's cases, is not about `d = 3` and stays after the table.
- The sentence of the opener of step (3), and the paragraphs after the proofs of the two base
  cases, of the lemmas on moving a realization and on the cut, of parallel edges and of the loops:
  one item of the list to a case. The paragraph after the lemma on moving one side, that it is
  `rlem:pencil-theorem-move` with the letters exchanged, is in the last paragraph. The paragraph
  after the theorem is in the second paragraph.
- The opening's paragraph on the order of the subsections names the new one, in one sentence, and
  "In the last subsection we apply the theorem" is "We then apply the theorem".

**New sentences**, each derived from the proof it describes.

- In base case (1), the realization with independent normals at `d = 3`: distinct panels and one
  point `p`, as `Π_u = Π_v = Π_0 = p^⊥`; the hinge is `B^⊥ = b_u^⊥ ∩ b_v^⊥`, the line where the
  panels meet, and it contains `Π_0^⊥ = Kp`.
- In the last paragraph, what the overview's two polar constructions are: distinct points, and the
  hinge the line through them, which lies in both panels (the proof of
  `rthm:pencil-theorem-reduction`, its cases "At most two bodies" at `m = 1` and "A cut").

**The coordinator's calls, for the PI's read.**

1. *The subsection is the chapter's last*, after "The theorem": its second paragraph is what the
   theorem gives at `d = 3`. In the realizations chapter "Dimension three" is the fourth of five.
2. *A list by case*, in the order of the induction, where the realizations chapter's subsection
   has nodes and paragraphs: here every comment belongs to one case.
3. *Mutual incidence cites `lem:pencil-mutually-incident`*, the node of the realizations chapter
   that states it since 35 (b), where the sentence cited the overview's restated lemma. The item
   says that the edge "can be given a hinge exactly when" its ends are mutually incident, where
   the sentence spoke of the subspace `B`; part (2) of that lemma is this statement.
4. *The letters*: `(C, b, p)`, as `lem:pencil-d-agrees-three` and the closing paragraph of the
   realizations chapter's "Dimension three" have it; `π_u` and `π_v` for the overview's lemma only.
5. *The subsection has no label*, as the chapter's other subsections have none (item 12).
6. *The rule* is principle C's *Where a proof ends*, changed in place: comments at several proofs
   go together in a subsection on that setting, and a single one follows its proof.
