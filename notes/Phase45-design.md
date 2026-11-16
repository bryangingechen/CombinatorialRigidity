# Phase 45 — PENCIL-READ: design (cross-phase plan)

**Status:** in progress, opened 2026-11-15 with the PI. Sub-lettered. **45a** PAPER
(`notes/Phase45a.md`) is open: one new chapter that a rigidity theorist reads start to finish.
**REBUILD**, the three detail chapters rebuilt against it, is not open; it is re-scoped with the PI
once PAPER has been read. No main result's statement changes.

This file is the phase's entry point: the target (§0), the PI's decisions (§1, verbatim), the
diagnosis at the open (§2), the layers by stable code (§3), the test of the result (§4), the
proposed outline and glossary of the new chapter (§5), the simplifications found on the way (§6) and the
open questions (§7).

## 0. Target

The proof of the pencil realization theorem, explained so that a mathematician working in rigidity
theory can follow it. Phases 40 (round 3), 43d and 44 rewrote sentences, added a road map and
cited the sources, inside a structure that follows the order of the formalization. This phase
changes the structure. Existing text may be cut and rewritten freely (the PI, §1).

## 1. The PI's decisions (verbatim)

- **The request (2026-11-15).** "In the last phase I believe we better contextualized the proof of
  the pencil conjecture, but reading over it I think the exposition is still difficult to follow
  overall. Can we start a phase to make things more clear. To my eye, I don't think we're achieving
  the goal of being understandable to mathematicians working in rigidity theory as is our goal. I
  don't mind if we have to sacrifice a lot of the existing text and do big rewrites."
- **D1, the architecture (2026-11-15).** Asked how the exposition should be restructured, among "New
  paper-style chapter (Recommended)", "Rebuild the three in place" and "Both, in sequence", the PI
  chose **"Both, in sequence"**: "Write the paper-style chapter first, then rebuild the three detail
  chapters against it. The most work; the second half can be re-scoped after the new chapter is
  read."
- **D2, the dimension (2026-11-15).** Asked which dimension should carry the exposition, the PI
  chose **"d = 3 first (Recommended)"**: "Tell the whole story in 3-space, where a pencil is lines
  through a point in a plane and everything can be drawn. Then one section says what changes in
  dimension d (several heights instead of one, longer chains, the lift)."
- **D3, the latitude (2026-11-15).** Asked how far the phase may change the blueprint's nodes and
  the Lean, among "Nodes and Lean names (Recommended)", "Nodes only, no Lean" and "Prose and order
  only", the PI answered: "Let's aim at 1, but if we discover simplifications during the exposition
  I want to know about them." Option 1 read: "Blueprint nodes may be merged, moved, restated in
  geometric language or dropped from the blueprint when they are formalization plumbing (the Lean
  stays). Lean declarations may be renamed where a coined name leaks into the exposition (the x0
  names, 'conditioned pair', 'attains'). No proofs change."
- **D4, the reader (2026-11-15).** Asked who the assumed reader is, the PI chose **"Rigidity
  theorist, self-contained (Recommended)"**: "Knows body-hinge and panel-hinge frameworks,
  Tay-Whiteley and the statement of the molecular conjecture, but has not studied Katoh-Tanigawa's
  proof or the earlier chapters. The exposition gets a short preliminaries section (deficiency, the
  rank count, hinges as lines) and cites the rest."

- **The answers at slice 2's stop (2026-11-15).** To §7's Q1–Q8, put with their proposals, the PI
  answered: "Q1-Q2: Yes, that sounds good.
  Q3: Let's go with your new proposal.
  Q4: As I recall, this was actually proposed by Claude (possibly Fable 5?) when I asked something
  like what natural directions we might explore now that the molecular theorem was formalized. So
  perhaps we should dig up those notes / session log and write something based on that.
  Q5: Can you explain in more detail? I'm not sure I remember the context here.
  Q6: These might be good questions to come back to after Phase 45 is done.
  Q7: Yes, that sounds good.
  Q8: We can leave this. It's OK to have more general forms of lemmas as it tells us a little bit
  more about what's true here."
  The "new proposal" of Q3 was the coordinator's, made after §5.4's page estimates, in these
  words: "the real choice is whether the contraction gets its 3–4 pages in full, or its idea and a
  figure with the computation pointed at. I'd lean to the second and to arguing the long chain in
  full instead, since it is cheap and it is where both cold readers stopped. On the sub-question
  I'd follow the Lean's induction, since the shorter route saves nothing."

What follows from them, as the coordinator reads them: no main result's statement changes, and no
Lean proof changes on this phase's own initiative. A simplification found while writing is recorded
in §6 and reported to the PI at the next stop; it is acted on only at the PI's word.

## 2. The diagnosis at the open

One read by the coordinator on 2026-11-15, as a reader from rigidity theory: `pencil.tex` whole, and
the openings of `main-component.tex` and `pencil-d.tex`. It is one reader's, and that reader knows
the project; §4's cold reads are the check on it. Six findings.

1. **The theorem is not stated plainly at the start.** Its node is the last of `pencil.tex`, stated
   through "the conditioned pair" at "every multigraph on the whole ambient body set". The chapter's
   opening gives it by reference to `thm:theorem-55-6-multigraph`.
2. **The road map precedes every definition.** `sec:pencil-roadmap` is about 330 source lines. It
   uses some twenty terms before the reader meets them (standing hypotheses, main picture, additive
   core, attains, coverage, pencil hub, conjunct, planar-rigid), and does four jobs at once: the
   statement, the literature, the outline and the comparison with Katoh and Tanigawa.
3. **The three chapters follow the order of the work.** `pencil.tex` (dimension three, the
   reduction), `main-component.tex` (dimension three, the induction), `pencil-d.tex` (each of them
   again, "in every dimension"): about 13,000 source lines and 233 environments, each idea twice.
4. **No figure, and one worked example.** No chapter of the blueprint has a figure. The reader has
   nothing to look at for a pencil, the cross-incidences, `K₄`, `K₂,₃` or a lifted picture.
5. **Statements are in the formalization's language.** Screw elements of `⋀²K⁴`, incidences as dot
   products, an induction principle over "a property `P` closed under five cases", where the
   geometry is lines through a point in a plane. Coined terms carry the argument: conditioned pair,
   conjunct, attains, target, standing hypotheses, structural coverage, pencil hub, main component
   (which the proof never forms), and `x0` in every label.
6. **Side material sits in the main line.** The polarity, the cycles on three and four bodies, the
   formalization notes and the history of the sources interrupt the proof.

**The baseline cold reads (45a slice 1) confirmed all six**, each reported by both readers, and
added nine findings, F1–F9 of `notes/pencil-read/baseline.md`. The four that shape the plan: the
`d = 3` theorem has no closed proof in any contiguous part of the text (F1); the prerequisites
(the deficiency, `D`, a hinge-coplanar realization, the rank-addition lemmas) are never stated in
these chapters (F2); point and normal change places from chapter to chapter (F3); and the
statement a panel-hinge reader would quote is never made (F5). Both readers stated the theorem
and outlined Parts A and B at `d = 3` correctly, found no mathematical error, stopped reading in
order inside `pencil-d.tex`, and said a rigidity theorist would not get through. Both found the
road map unreadable where it stands and the best summary in the text once `main-component.tex`
had been read.

The earlier rounds' register (`blueprint/AUTHORING.md`, principles A–F) is not the trouble and
stays. Its audience clause changes with D4 (the open commit edits it).

## 3. The layers, by stable code

- **PAPER** (45a, open; `notes/Phase45a.md`). One new chapter, provisionally
  `chapter/pencil-theorem.tex`, placed before `pencil.tex`. It is read from start to finish: the
  theorem in plain words, the preliminaries of D4, examples with figures, the lifting idea, the
  proof in dimension three with its main steps argued and the rest sketched, one section on every
  dimension, what is classical and what is new, and a guide to the detail chapters. It replaced the
  road map `sec:pencil-roadmap` in slice 7, its content absorbed or dropped (§5.15). Its close
  cold reads are banked and their findings fixed or recorded (§5.16); the stop with the PI is
  next. Slices in the work log.
- **REBUILD** (not open). The three detail chapters rebuilt against PAPER: one order, each idea
  once where the mathematics allows, statements in geometric language, nodes merged, moved or
  dropped under D3, the coined names renamed in the blueprint and in the Lean. Its plan is written
  at its open, from PAPER's final outline, the cold reads of §4 and §6's list. Not planned further
  here, by D1.

## 4. The test of the result

"Understandable to a rigidity theorist" is tested by **cold reads**, not by the writer's own
re-read. A cold reader is a fresh agent given only the rendered text and the reader of D4 as its
brief: no project notes, no Lean, no earlier conversation. It reports, with places: where it lost
the thread, each term used before its definition, each step it could not reconstruct, what it would
ask the authors, and a summary of the theorem and the proof in its own words. The summary is
compared with the mathematics: a wrong summary is a finding against the text.

- **Baseline** (45a, slice 1): two cold reads of the three chapters as they stand, entering at
  `pencil.tex`. Banked in `notes/pencil-read/`. They check §2 and give PAPER its list.
- **At a section** (45a, as written): the writer does not read its own section cold. One cold read
  per two or three sections, of the chapter so far.
- **At PAPER's close**: two cold reads of the whole new chapter by readers that saw no draft.
  The PI reads it too; REBUILD is scoped from all three.

A cold reader's report is evidence about the text, not instructions for the phase.

## 5. The new chapter: outline and glossary (45a slice 2; proposed, not approved)

Written 2026-11-15 for the PI's stop. Nothing below is decided: the three choices it rests on are
§7's Q1–Q3, and no section is written before the PI's answer.

**What this outline was checked against, and what it was not.** Slice 2 was to read the three
chapters whole; one sitting did not hold them. Read: `pencil.tex` whole, proofs included;
`main-component.tex` from its opening through the contraction step (to `def:open-ear`), every
statement and all prose outside proofs, no proof; the statements of its coverage nodes
(`def:pencil-x0-reduces`, the usable chains, `thm:pencil-x0-theorem-s`, `thm:pencil-x0-coverage`);
`pencil-d.tex`'s opening, its core definitions, the statement and the last page of the proof of
`thm:pencil-d-open-ear-three`, the end of the proof of `thm:pencil-d-coverage`, and the remark
before `cor:pencil-d-conditioned-pair`. **Known by section headings and node titles only**: the
ears and the cycle of `main-component.tex`, its partition estimates and its nondegeneracy
section, and the rest of `pencil-d.tex`. An outline entry that rests on titles alone is marked
*unchecked*. The slice that writes a section reads its sources whole first (work log).

### 5.1 One convention for point and panel, one symbol per object (F3, F4)

The chapter speaks of dimension three in one picture, the lifted one, and never of normals.

- A body `v` has a **point** `p_v` and a **panel** `π_v`, a plane through `p_v`. The **hinge** of an
  edge `uv` is a line. A pencil realization: every hinge at `v` passes through `p_v` and lies in
  `π_v`. This is `fig:pencil` with `q_v` renamed `p_v`.
- A **picture** is `q`, with `q_v` a point of the plane; a **height** is `z`; the lifted point is
  `p_v = (q_v, z_v)`. The letter `q` is a picture and nothing else.
- **The panel form** is the polar framework: body `v` gets the plane polar to `p_v`, and the point
  polar to `π_v`. It is described once (outline 2) and used in the statement of the theorem (Q2).
  The formalization computes ranks in the panel form, with `p_v` as a panel normal
  (`def:pencil-x0-attains`); the chapter says so in one sentence and computes with the lines
  `p_u ∨ p_v` (`lem:pencil-config-point-join-rank`).
- In dimension `d` the polarity no longer takes hinges to hinges (`sec:pencil-duality`), so the
  lifted points are panel normals there and cannot be read as points. Outline 8 says this in its
  first paragraph; it is the one place the convention changes, and F3's friction came from changing
  it silently.
- Symbols: `d` the dimension and `D = binom(d+1, 2)`, no grade `k`; `m` the number of interior
  bodies of a chain (the text's `k`); `W` a set of bodies to contract and nothing else (the span
  of heights is not named); `P` a partition only (polynomials are "a nonzero polynomial");
  `h_v` the affine function whose graph is `π_v`; `L(q)` the lifting space, `Aff(q)` its affine
  part; `def_2`, `def_3`, `def_d`. Not used: `ρ`, `σ`, `τ`, `Λ`, `s`, `(⋆)`, `ℓ_0`, `U`, `X_0`.
- **General** means off the zero set of a nonzero polynomial, as the text has it, and is said once.
  **Generic** is not used for a property (the text's "generic pencil realization").

### 5.2 Glossary: each coined term, replaced or kept

| Term in the three chapters | In the new chapter | Where |
|---|---|---|
| conditioned pair | dropped; the theorem has claims (a), (b), (c) | 1 |
| conjunct; the generic conjunct | "claim"; "claim (c)" | 1, 7 |
| target, has its target | "the deficiency rank", defined with its formula | 2 |
| the general configuration attains | no predicate. Proposition B: "the general lifted picture of `G` has the deficiency rank"; in the steps, "B holds at `G`" | 4, 6 |
| attaining height, attaining configuration | dropped | – |
| standing hypotheses | written out in Proposition B: simple, connected, every body of degree at least two | 4 |
| structural coverage | "some step always applies" (a lemma with a table of cases) | 6 |
| reduces to (`def:pencil-x0-reduces`) | dropped; the table of cases | 6 |
| pencil hub | "a body of degree at least three" | 7 |
| closed hub-neighbourhood | written out where claim (c) is defined | 7 |
| main component, pencil configuration space | dropped | – |
| main picture | "a general picture", with the property used: `dim L(q) = 3 + def_2(G)` | 4 |
| configuration | "lifted picture" (a picture with heights in `L(q)`) | 4 |
| flat configuration | "the flat picture": all heights zero | 4 |
| core, additive core | no noun. "A rigid set `W` that is additive": `def_2(G[W]) + def_2(G/W) ≤ def_2(G)` | 6 |
| planar-rigid, planar deficiency | **kept**, defined: `def_2`, and `def_2(G[W]) = 0` | 2 |
| lifting space, scene, lifting | **kept** (the sources' words), defined | 4 |
| lifting planes `F(q)` | "the panels of a scene" | 4 |
| cross-incidences | **kept**, defined by a figure | 3 |
| chain; open ear | **chain** kept, defined; "ear" not used | 6 |
| usable chain | dropped; the conditions are in the table | 6 |
| value, singleton value of a partition | dropped; the deficiency is a maximum over partitions | 2 |
| adjacent-distinct | written out: "adjacent panels distinct" (or points, Q2) | 1 |
| nondegenerate | **kept**, defined in plain words | 7 |
| nondegeneracy-feasible | "has a nondegenerate pencil realization" | 1, 7 |
| generic pencil realization | "a nondegenerate one at the deficiency rank" | 1, 7 |
| Parts A, B, C | "the reduction", "lifted pictures", "nondegenerate realizations", by section | 5–7 |
| spanning, ambient body set, edge labels, pins | not in the chapter (reader B, Q8) | – |
| `x0` in labels and names | not visible in the chapter; renamed in REBUILD (D3) | – |

### 5.3 The outline

Each section: what it states, the node behind each statement, what is argued in full, its
figures, and the readers' questions it answers (A n, B n: the reports' §7).

1. **The theorem.** Body-hinge frameworks in 3-space and the deficiency rank
   `6(|V| − 1) − def(G)`, the deficiency written out. Katoh and Tanigawa: every graph has a
   panel-hinge realization at that rank; its polar is a molecular one. A pencil asks both at once.
   **Theorem 1**, in three claims with no coined word (form: Q2): over an infinite field, (a) every
   multigraph has a pencil realization at the deficiency rank; (b) if it is simple, one with
   adjacent panels distinct, each hinge the line where its two panels meet; (c) if it has a
   nondegenerate pencil realization at all, one at the deficiency rank. Then: why (b) fails for
   parallel edges (two bodies, two edges: rank 5 against 6); what the theorem implies; why
   pencils, and what (c) is for (Q4, Q5: the text does not say, and the writer cannot supply
   it). A paragraph on the plan of the proof, by section.
   *Nodes*: `thm:pencil-realization-theorem` (moves here, Q1); `lem:pencil-self-dual` and
   `lem:pencil-d-rank-agrees-three` for the two forms. *Figures*: `fig:pencil`; one edge in both
   forms. *Answers*: A1, A3, A4, B1, B2, B8.
2. **Preliminaries.** Stated, not proved, each with its node in the earlier chapters and its
   source: screws and the rank of a body-hinge framework; a hinge as a line and its extensor;
   the deficiency `def_d` as a maximum over partitions, `def_2 ≥ def_3`
   (`lem:deficiency-antitone`), rigid and planar-rigid sets; contraction and splitting off; the two
   rank-addition facts the steps use (a cut vertex, a bridge); the polarity in one paragraph;
   "general". The convention of §5.1. *Nodes*: `def:D-deficiency`, `def:rigid-subgraph`,
   `def:rigid-contraction`, `def:graph-operations`, `lem:block-rank-cut-vertex`,
   `lem:block-rank-cut`, `lem:polarity-join`. *Answers*: F2, A11 (one sentence: the method needs
   general position; no claim about finite fields, Q6).
3. **Examples.** Two bodies and two edges. The triangle (`lem:cycle-pencil-realization`). The
   two cross-incidences an edge asks of its ends (`lem:two-pencil-extension-iff`), argued in full
   in the language of points and planes. `K₄` and its 4-cycle: no realization of the 4-cycle at
   its rank admits the diagonals (the paragraph of `sec:pencil-reduction`, with its count
   supported), and how `K₄` is realized, by a flat picture (*unchecked*: reader A's rank 17 for
   the 4-cycle in it). `K₂,₃`, to return in 7. *Figures*: cross-incidences; `K₄` and the 4-cycle;
   `K₂,₃`. *Answers*: F9, A6.
4. **Lifting pictures.** A picture, heights, the closed neighbourhoods coplanar, the lifting space
   `L(q)` and `Aff(q)`; a lifted picture is a pencil realization with adjacent points distinct
   (`lem:pencil-config-distinct-realization`, `lem:pencil-condition-linear`), argued in full.
   The sources in scene analysis, in one paragraph (Phase 44's account, cut to what the reader
   needs here; the rest in 9). The theta example with the fold (`ex:pencil-theta`). The flat
   picture and its rank `6|V| − 3 − dim L(q)` (`thm:pencil-flat-rank`), argued in full at `d = 3`:
   the screws of the lines of the plane are the affine functions, and the hinges glue the rest
   (`lem:pencil-flat-split`, *unchecked*: its proof is in `pencil-d.tex`, not read).
   `dim L(q) = 3 + def_2(G)` at a general picture (`thm:pencil-jj-equality`): the lower bound
   argued (`lem:pencil-lifting-space-deficiency`), the upper bound from Katoh and Tanigawa's
   theorem in the plane (`thm:theorem-55-6-rows`, `lem:pencil-jj-chart`), with one sentence on
   where that is proved and why it is not circular (*unchecked* beyond the direction of the
   citations). The gap `def_2 − def_3` that the heights must recover, and **Proposition B**
   (`thm:pencil-x0-coverage`): at a simple connected graph with every degree at least two, the
   general lifted picture has the deficiency rank. One lifted picture at that rank suffices
   (`lem:pencil-x0-one-witness`), stated with its reason in two sentences.
   *Figures*: a lifted picture; the fold. *Answers*: F7, A2, A12, B3.
5. **The reduction.** Why the induction runs over every multigraph (3's `K₄`). The four cases
   that are not Proposition B, each in a paragraph with its figure: a loop, at most two bodies, a
   cut edge (one side moved by a projective map so that the cross-incidences hold,
   `lem:pencil-cut-nondegeneracy`), parallel edges (contracted, KT Lemma 6.2). What is left is a
   simple two-edge-connected graph, which is B's. *Nodes*: `thm:pencil-reduction`,
   `lem:pencil-d-loop-case`, `-base-case`, `-cut-case`, `-nonsimple-case`,
   `lem:pencil-d-distinct-statement`. Argued in full: the cut edge. The four case proofs are
   *unchecked* (titles only). *Figure*: the four cases.
6. **The induction on lifted pictures.** The scheme every step follows: the picture, the height,
   the count (`sec:main-component-cut`). The steps, each with a figure: equal deficiencies
   (`cor:pencil-jj-flat`, from 4); a cut vertex (`thm:pencil-x0-cut`) and a chain of bridges
   (`thm:pencil-x0-bridge`); a cycle (`thm:pencil-x0-cycle`); the contraction of a planar-rigid
   set or of an additive rigid set (`thm:pencil-x0-contract-additive`,
   `cor:pencil-x0-contract-rigid`; KT Lemma 6.3); a chain, by its number of interior bodies
   (`thm:pencil-x0-open-ear`, `-four`, `-three`, `-two-orbit`, `-one`). **Argued in full**: the cut
   vertex, as the model of the scheme, and the contraction, as the step with a new idea (the
   picture shrinks `W` along a curve; additivity is what keeps the space of heights from jumping
   at the end of the curve). **Sketched, with pointers**: the cycle and the chains (*unchecked*:
   titles only, so the sketch is written from a full read in slice 5). Then "some step always
   applies": the table of cases (`def:pencil-x0-reduces`, the readers' "most efficient object"),
   the count of bodies of degree two (`lem:pencil-x0-sparse-count`) stated, the last case
   (`thm:pencil-x0-theorem-s`) stated and cited. One graph walked through the last row of the
   table (the theta graph with paths 1, 3, 3 of `rem:pencil-x0-theta`; *unchecked*).
   The correspondence with Katoh and Tanigawa's three cases, in a paragraph.
   *Answers*: A10, B5, and F1 with 4, 5 and 7: these sections are the closed proof at `d = 3`.
7. **Nondegenerate realizations.** The definition in plain words, and why these conditions: the
   forced incidences bound what can be independent (`def:pencil-nondegenerate` and the paragraph
   after it). `K₄` has none; `K₂,₃` has one, but no general lifted picture is one
   (`lem:pencil-x0-two-hubs-obstruction`), so claim (c) needs its own induction. Its shape at
   `d = 3` (form: Q3), in the source's order (`thm:pencil-d-generic`, checked in §5.4): at most
   two bodies; disconnected; a cut edge with at least two bodies on each side, else a body of
   degree one; a triangle; with no planar-rigid set, Proposition B together with heights whose
   planes are pairwise distinct (`lem:pencil-x0-planes-separate`, `lem:pencil-x0-conjunct-three`);
   otherwise `lem:pencil-d-good-ear`, whose two outcomes are a pendant triangle or a body of
   degree two with both neighbours of degree at least three. *Figure*: `K₂,₃`. *Answers*: A5, B6,
   B7 in part (Q5).
8. **Every dimension.** First paragraph: the lifted points become panel normals (§5.1). What a
   pencil is in dimension `d` (`def:pencil-d-realization`); `d − 2` heights, each in `L(q)`; the
   theorem (`cor:pencil-d-conditioned-pair`). What changes, from the text's "the dimension enters
   in three places" (checked in §5.4): the case of equal deficiencies reads `def_2 = def_d`;
   dimension three embeds where `def_3 = def_d`; a chain with more than `ℓ` interior bodies
   (`ℓ = 2` at `d = 4`, `3` from `d = 5`) is settled by an ear step in dimension `d`, and when
   every chain is short the edge count finds a set to contract or shows `def_3 = def_d = 0`
   (`thm:pencil-d-chain-or-core`); the ranges of the ear steps depend on `d`; the lift of a
   nondegenerate realization for claim (c). No induction on `d`. *Answers*: A7 (in part: Q6), A8.
9. **Classical and new; where the details are.** Phase 44's account of the sources, moved here
   from the road map and shortened; the list of what is new. A table from each section and step of
   this chapter to its section of the detail chapters. *Answers*: B4.

**What a reader of dimension three takes from `pencil-d.tex` today (F1)**: the flat split and the
flat rank (`lem:pencil-flat-split`, `thm:pencil-d-flat-rank`), the four cases of the reduction
(`sec:pencil-d-reduction`), the partition lemmas behind `thm:pencil-x0-theorem-s`
(`sec:pencil-d-deficiency`), all of claim (c), and the comparison
`lem:pencil-d-rank-agrees-three`. The new chapter argues the first two at `d = 3` in its own text;
the nodes stay where they are until REBUILD.

**Figures** (TikZ, by `blueprint/RENDERING.md` *Figures*), eleven: a pencil (exists); one edge in
both forms; the cross-incidences; `K₄` and its 4-cycle; a lifted picture; the fold of the theta
graph; the four cases of the reduction; a cut vertex and a chain of bridges; the contraction
curve; a chain and its suppression; `K₂,₃`. The table of cases is a table.

**Raw material kept** (`baseline.md`, *What worked*): the lifting paragraph (to 4, first), the
theta example, the scheme of picture, height and count, the plan of the contraction, the table of
cases, `K₂,₃`, the comparison with Katoh and Tanigawa's cases, "the dimension enters in three
places".

### 5.4 The unchecked entries, checked (a read-only recon, 2026-11-15, after slice 2)

A second reader read what slice 2 had not, proofs included: the cycle, the chains, the partition
estimates, the coverage's proof and the nondegeneracy section of `main-component.tex`; the flat
split and flat rank, the reduction, `sec:pencil-d-deficiency` and the proof of
`thm:pencil-d-generic` in `pencil-d.tex`. Outline 7 and 8 above were wrong or imprecise and are
corrected in place; the coordinator re-read both passages. The rest is the recon's, and each
writing slice still reads its sources. Still unread: the ear and contraction steps at `d ≥ 4`,
`sec:pencil-d-nondegenerate` and `sec:pencil-d-carrier`.

- **Confirmed**: outline 5's four cases; outline 6's cycle and chain sketches (the cycle is "an
  edge with an open ear" whose ends have degree two, not a chain, so it needs its own phrasing
  once "ear" is dropped); the theta graph with paths 1, 3, 3 goes through the table's last row.
- **Outline 2 needs four rank facts, not two**: besides the cut vertex and the bridge, the ear
  formula (`lem:block-rank-ear`, used by the cycle and every chain) and the contraction bound
  (`lem:block-rank-contract`, KT eq. 6.3); the long chain also uses `lem:deficiency-ear`.
- **Outline 3, the 4-cycle in the flat picture of `K₄` has rank 17**: with no three of the four
  points collinear every height is admissible on `C₄`, `dim L(q) = 4`, and
  `thm:pencil-flat-rank` gives `24 − 3 − 4`. For `K₄`, `dim L(q) = 3` and the rank is 18.
- **Outline 4, the flat rank**: the argument by the flat split is complete at `d = 3`, but
  `lem:pencil-flat-split` is not the formalized route (no node reaches it; the formal proof goes
  through `lem:pencil-lifting-planes-motions` and `lem:pencil-d-embed-config-rank`). The chapter
  says which it argues.
- **Outline 4, the planar input is not circular**: `thm:theorem-55-6-rows` (`panel-layer.tex`,
  stated for `d ≥ 2`, from `thm:theorem-55`) is reached from the pencil chapters only through
  `lem:pencil-jj-chart`, and no pencil node is in its closure.
- **Outline 6, the contraction, more exactly**: each body of `W` moves to `q_r` along a segment;
  what must not jump is the kernel of the rescaled lifting system at the end, and additivity
  bounds it by `3 + def_2(G)`, meeting the lower bound, and makes the heights on `W` fill the
  lifting space of `G[W]`.
- **F1, two more formal dependencies at `d = 3`**: the flat rank's proof uses
  `lem:pencil-d-embed-config-rank`, and Proposition B reaches claim (b) through
  `lem:pencil-d-distinct-statement` and `thm:pencil-d-coverage`.
- **For Q3, lengths** (the recon's estimates): the contraction argued in full is three to four
  pages (a 100-line proof, six lemmas, the polynomial section and the rank bound), so slice 2's
  reason "each is short in dimension three" does not hold for it. The long chain is about a page
  (a 40-line proof) and needs the ear formula, `lem:deficiency-ear` and a 6×6 minor that the
  source asserts without displaying. For claim (c) the two routes are about the same length
  once written out (about 900 source lines either way at `d = 3`, where everything about lifts is
  vacuous); the difference is packaging.

### 5.5 As written: sections 1–3 (45a slice 3, 2026-11-15)

`blueprint/src/chapter/pencil-theorem.tex`. Where the text departs from §5.3, for the PI at the
next stop:

- **The figure "one edge in both forms" is the triangle in both forms** (`fig:pencil-triangle`):
  three points in one panel, and its polar, three panels through one point. It shows an edge in
  both forms, and also how the forms differ (every panel equal in one, every point in the other).
- **"Nondegenerate" is defined in section 1**, in plain words, since claim (c) uses it (principle
  E's backward test). Outline 7 keeps the reasons for the three conditions.
- **Section 2 recalls two facts more**: the deficiency at a cut vertex
  (`lem:deficiency-cut-vertex`), in one display with the rank there, and that contracting a rigid
  set keeps `def_3` (`lem:pencil-contraction-deficiency`).
- **Section 3 argues `K₄` without the flat rank of outline 4**: rank 18 by a three-line motion
  argument, and the 4-cycle's 17 by the count `5m − 6 + s` for a cycle, which section 3 states
  once and uses for two bodies, the triangle and the 4-cycle.
- **The plan paragraph of section 1** points at the detail chapters; slices 4–7 re-aim each of its
  parts as the sections exist.
- **Q4, the record.** The question was queued on 2026-07-23 by commit `d7a3ba86` (co-authored by
  Claude Fable 5), "after a discussion of which other subvarieties of body-hinge (and bar-joint)
  realization spaces the formalized Katoh-Tanigawa template might reach". Its planning note,
  `notes/Pencil.md` at that commit (now the pointer `notes/pencil/scope.md`), gives the panel and
  molecular positions, their intersection, and the molecular reading: every atom's bonds coplanar.
  The chapter's "Why pencils" paragraph is written from it and says the question arose in this
  project. It names no one; no chapter names Claude (a search of the chapters finds only a file
  path in `retrospective.tex`). **For the PI:** whether, and how, the chapter credits the
  discussion.

### 5.6 As written: section 4 (45a slice 4, 2026-11-15)

`sec:pencil-theorem-lifting`, with `fig:pencil-lifted-picture` (one body of degree three, its
heights and its panel) and `fig:pencil-theta-fold` (the picture beside the fold). Where the text
departs from outline 4, for the PI at the next stop:

- **The order.** The lifting lemma, scene analysis, the flat rank, the lower bound and the
  dimension of `L(q)`, the theta graph, then the proposition and the one-witness lemma. The theta
  graph follows the dimension because it uses the lower bound and the flat rank.
- **The fold's rank is argued by hand.** The fold's four points `a, 1, b, 2` span space, so the
  4-cycle `a1b2` is rigid, and the ear formula adds 12 for the path `a34b`. `ex:pencil-theta` says
  only "a direct computation"; `notes/scripts/scenes/example.py theta` agrees (flat 29, fold 30).
  The flat 4-cycle's rank 17 ties the example to `K₄`'s 4-cycle in section 3. *For REBUILD*: the
  detail chapter's example can take this argument.
- **The lower bound is argued on `F(q)`**, a partition count on the panels, not through the plane
  framework as in `lem:pencil-lifting-space-deficiency`'s proof. The same count.
- **The flat rank is argued by the flat split at `d = 3`**; the text names the formal route
  (§5.4).
- **Proposition B** is the restated proposition "The general lifted picture"
  (`rprop:pencil-theorem-lifting`), cited by its number, as a restated statement shares the theorem
  counter. The phrase "the general lifted picture of `G` has rank `r`" is defined just before it,
  as `def:pencil-x0-attains` in words. The one-witness lemma asks `dim L(q₀) = 3 + def₂(G)`, which
  is the least value by the lower bound and the dimension; "main picture" is not used.
- **`K₄` is said to be a flat picture** in one sentence (F9).
- **Corrections to sections 1–3** (the coordinator's check of slice 3): Tay and Whiteley's theorem
  cites `cor:bodyhinge-generic-tree-packing` for the spanning-tree form over every infinite field
  and `thm:body-hinge-tay` for the form over the reals; the polarity paragraph cites
  `lem:polarity-join` and `lem:screw-map-rows` over `K`, and `lem:panel-hinge-dual-molecular` only
  over the reals; the cycles' sentence says what `lem:cycle-pencil-realization` states, and that
  its proof takes adjacent panels distinct.
- **Two corrections by the coordinator after the slice** (its check against the sources): an
  admissible picture exists only when every body has degree at least two
  (`def:pencil-admissible-picture` asks three independent points in each closed neighbourhood),
  where the text had said a general picture of any simple graph is admissible; and the theta
  graph's picture is over `ℚ`, as in `ex:pencil-theta` (in characteristic two it puts the adjacent
  bodies `1` and `b` at one point).
- **The cold reads of the new chapter** (§7, settled earlier) get the stripped source, as at the
  baseline, and the figures as images rendered from the committed PDFs: the figures now carry
  content that the source does not show.

### 5.7 The cold read of sections 1–4 (2026-11-15)

One fresh reader, at `18fbecd3`; the report and the merged findings are
`notes/pencil-read/sections-1-4-reader.md` and `sections-1-4.md`. It found one false statement
(claim (b) "fails for multigraphs with parallel edges"; the doubled triangle satisfies it) and no
error in a proof, and judged the four sections readable start to finish. Fixed in the text and
figures: F1–F15 there. Where the text now departs from the outline, for the PI:

- **The theorem's proof states the theorem in every dimension in brief** (what a pencil
  realization in dimension `d` is, that the theorem there gives adjacent panels distinct, and its
  nondegeneracy at `d = 3`), since the proof uses it. Outline 8 still states it in full.
- **`K₂,₃`'s explicit realization is shown at the deficiency rank 24** (section 3), where the text
  had invoked claim (c). Outline 7's point stands: no general lifted picture is nondegenerate.
- **The two figures of crossing panels are drawn as folds**, one panel upright and one level.

For the PI at the next stop, beside §5.5 and §5.6: S5 (§6); the reader's claim that the
restriction to lifted pictures loses nothing, with the builder's unformalized check
(`sections-1-4.md` R2), and whether section 4 should say so; and one more question for after the
phase (§7, Q6's list).

### 5.8 As written: section 5 (45a slice 5, first half, 2026-11-15)

`sec:pencil-theorem-reduction`, with `fig:pencil-reduction-cases`. Read first, proofs included:
`sec:pencil-reduction` and `sec:pencil-d-reduction` whole, and KT pp. 671–674. Slice 5 is split
in two: outline 6 is the next commit, as its sources are a sitting of their own (work log).
Where the text departs from outline 5, for the PI at the next stop:

- **The reduction is a restated theorem whose hypothesis is the last case**
  (`rthm:pencil-theorem-reduction`). No node states that form, as
  `thm:pencil-d-realization-theorem` discharges the case at once by
  `lem:pencil-d-distinct-statement`; the text says so.
- **All four cases are argued**, each in a paragraph, not only the cut edge; the move at a cut
  edge is a restated lemma with its proof (`rlem:pencil-theorem-move`, the form of
  `lem:pencil-cut-nondegeneracy`). The deficiency at a cut and at parallel edges is argued too.
- **The cases are argued in the second form of (b)**, adjacent points distinct, which section 4's
  proposition gives. The formal case lemmas are in the first form; the text says that at `d = 3`
  each is the polar of the text's case, and which cases read the same in both forms.
- **The rank at parallel edges is argued by motions** (`S_u = S_w`), where
  `lem:pencil-d-nonsimple-case` uses the block-triangular count (`lem:rigidityRows-splice-rank-add`,
  for every body-hinge framework). Section 2's restated bound `rlem:pencil-theorem-contract`,
  panel-hinge as proved, does not apply there, the two panels coinciding; the text says so.
- **"Two-edge-connected" is defined here**, at its first formal use; sections 1, 3 and 4 use it in
  its standard sense before.
- **R3** (`notes/pencil-read/sections-1-4.md`): a paragraph says why the proof does not realize a
  smaller graph below its deficiency rank in general. It is the writer's account of the proof's
  design, not a theorem: the induction's statement is about the smaller graph alone, and the
  lifted pictures realize the larger graph whole, with every cross-incidence built in.
- **The figure is combinatorial**, the four cases as graphs, (iv) showing a third parallel edge
  become a loop; the geometry of the cut edge after the move is `fig:pencil-cross-incidences`.
- **Katoh and Tanigawa's cases**: one paragraph maps the cut and the parallel edges to KT Lemmas 6.1
  and 6.2 and their case list (p. 671). The rest of the correspondence is outline 6's.
- **Pointers re-aimed** at the new section: the chapter's opening, section 1's plan, section 3's
  last `K₄` paragraph, and the paragraph after the proposition. Those to `sec:main-component` wait
  for outline 6, as does the new section's last sentence.

### 5.9 As written: section 6, first part (45a slice 5, second half, 2026-11-15)

`sec:pencil-theorem-induction`, with `fig:pencil-cut-bridges` and `fig:pencil-contraction-curve`.
Read first, proofs included: `main-component.tex` from `sec:main-component-cut` through
`sec:main-component-coverage`, its opening, and the road map's paragraph on Katoh and Tanigawa's
cases; KT pp. 673–675. Outline 6 did not fit one sitting and is landing in two parts. Where the
first part departs from outline 6, for the PI at the next stop:

- **What it holds**: the list of steps and the induction, the scheme, equal deficiencies, the cut
  vertex in full (a restated theorem with its proof), the chain of bridges (a paragraph with its
  count), and the contraction (a restated theorem, the planar-rigid case in prose, and its proof in
  outline). It ended with a pointer paragraph to the subsections of `main-component.tex` that the
  second part replaced (§5.10): the cycle, the chains, the table of cases, the theta graph and the
  correspondence with Katoh and Tanigawa's cases.
- **"The proposition holds at `G`"** stands for "the general lifted picture of `G` has the
  deficiency rank" (the glossary's "B holds at `G`"; the chapter never names the proposition B).
- **The contraction gets more than its idea**: five short paragraphs (the count, the curve, the
  heights along the curve, additivity, the lifted picture), each pointing at its lemma; the rescaled
  system's equations and the polynomial section are pointed at, not written out. It is the one step
  computed in the polar form, as the block-triangular bound is stated for panel-hinge frameworks (S5).
- **Its figure is a prism** whose triangle `W` is contracted, so `W` is planar-rigid and `G/W` is
  `K₄`; the caption claims no more.
- **The coordinator's correction to section 2**, made here: the contraction is of a subgraph `H`
  (`G/E(H)`, deleting the edges of `H` only), `G/W` that of `G[W]`; rigid and proper subgraphs
  are defined; and section 5's parallel-edge case names its subgraph and why it is proper and rigid.
- **KT's pages**: Lemma 6.3 is on pp. 674–675 and eq. (6.3) on p. 673, checked in the PDF.
- **Pointers re-aimed** at the new section: the chapter's opening (one sentence added), section 1's
  plan, section 2's paragraph on the rank facts, the paragraph after the proposition, and section
  5's paragraph on Katoh and Tanigawa's cases and its last sentence.

### 5.10 As written: section 6, second part (45a slice 5, completed, 2026-11-15)

The rest of `sec:pencil-theorem-induction`, with `fig:pencil-chain-suppression`. Read first, proofs
included: `main-component.tex` from `sec:main-component-chain` through `sec:main-component-coverage`,
the core lemmas of `sec:pencil-d-deficiency`, the deficiency lemmas they cite, the road map's
paragraphs on Katoh and Tanigawa's cases, and KT pp. 663–667 and 671–680. Section 6 now closes
claims (a) and (b) at `d = 3`, with the contraction, the shorter chains and the last case cited.
Where it departs from outline 6, for the PI at the next stop:

- **The closed polygons are argued by hand** (`rlem:pencil-theorem-polygons`, the restated
  `lem:pencil-chain-span-certificates`), for `n = 3, …, 6`, as the coordinator asked: the six
  lines named, the three in the plane `ζ = 0` named, and the map `ψ(u ∧ w) = ζ(u) w̄ − ζ(w) ū`
  (the source's `σ` of `lem:pencil-join-flat`, renamed by §5.1). Checked twice: by hand, and
  against the Lean proof `linearIndependent_flat_hexagon`, whose six flat-coordinate vectors are
  the text's values of `ψ` and of the cross product, the same block-triangular argument. The
  three planar lines are written as products in pairs of `Y_0`, `Y_5` and the point at infinity
  `(1, 1, 0, 0)`, so that no unproved fact about lines of a plane is used.
- **The cycle is argued, not sketched**: with the polygons it is a paragraph.
- **The long chain is a restated theorem with its proof** (`rthm:pencil-theorem-long-chain`), Q3.
  The chain bound, the source's `(⋆)`, is named in words. The shorter chains are four paragraphs
  of sketch, each pointing at its step; the merged deficiency is defined there.
- **The table has ten rows**, the source's with the chain rows reordered (`k ≥ 5` first); "usable"
  is not used ("a chain row applies"). Sparsity is defined with the planar value written out, as
  the chapter's `s` is already the span of a cycle's hinges (§5.1 bars it besides). The count of
  bodies of degree two is a restated lemma with its two-line proof; the last case is a restated
  theorem (`rthm:pencil-theorem-additive-set`) with a sketch of its proof.
- **The theta graph with paths 1, 3, 3**: sparsity checked by hand (no triangle, and at most one
  cycle once a body is removed); `W` the 4-cycle, `G/W` the triangle; ranks 18 + 12 = 30.
- **Katoh and Tanigawa's cases are named by their lemmas** (6.1; 6.2, 6.3, 6.5; 6.8; 6.10, all
  checked in the PDF), not by the road map's "Cases (I)–(III)", which a search of the published
  text does not find. Lemma 6.5 and Lemma 4.6 at `d = 3` are added to the road map's account.
- **Pointers re-aimed**: the subsection's opening paragraph now lists what it holds; the pointer
  paragraph "The other steps" is gone.

### 5.11 As written: section 7 (45a slice 6, first commit, 2026-11-16)

`sec:pencil-theorem-nondegenerate`, no new figure (`fig:pencil-k23` serves the ear step). Read
first, proofs included: `main-component.tex` `sec:main-component-statements`; `pencil-d.tex`
`sec:pencil-d-nondegenerate`, `sec:pencil-d-lift` and `sec:pencil-d-generic`, at `d = 3`, with the
d-dimensional definitions they use (`def:pencil-d-realization` through
`lem:pencil-d-rank-agrees-three`); `def:pencil-nondegenerate` and its paragraphs in `pencil.tex`.
Outline 8 did not fit the sitting and is the next commit. Where section 7 departs from outline 7,
for the PI at the next stop:

- **The form.** The source's realizations `(b^0, Π^0)` at `d = 3`, read through the polarity
  (`lem:pencil-d-nondegenerate-three`), are the chapter's points and panels; the text says so once,
  and that the lemmas of `sec:main-component-statements` it cites are in the chapter's form.
  Unlike sections 4–6, nothing here is computed in the polar form.
- **Why (i)–(iii)** (R1 of `notes/pencil-read/sections-1-4.md`): what each asks, from the paragraph
  after `def:pencil-nondegenerate`; one observation of the writer's, checked by hand: asked of every
  body, (ii) would exclude the triangle (its panels are forced equal); and what the proof uses them
  for (the parametrization, and the steps' constructions). No claim about why the definition was
  chosen.
- **The induction statement at `d = 3`** is "a general nondegenerate realization has the deficiency
  rank", with "general" defined through the parametrization of `lem:pencil-d-steer` (a polynomial
  in the parameters, nonzero somewhere on `U(G)`). One realization at the rank makes a general one,
  by a minor read at the parameters, so no homogeneous component is needed (the source's
  `def:pencil-d-lift-attains` uses one, as its polynomial is in the points). The text says the two
  statements agree at `d = 3` (`lem:pencil-d-lift-one-witness`) and leaves the lifts out.
- **The ear step at `d = 3` uses only `def_3(G − x) ≤ def_3(G)`** of the minimal planar-rigid set,
  as the remark after `thm:pencil-d-generic` says; `lem:pencil-d-ear-free` is named as what `d ≥ 4`
  needs. The source's proof of `thm:pencil-d-generic` uses it at every `d`, `d = 3` included: the
  text describes the mathematics at `d = 3`, and says the lifts are left out.
- **The glue at a cut edge** is the source's map (`lem:pencil-d-lift-cut-edge`, there by dual
  bases), described geometrically: two points and two planes through their line sent to two points
  and two planes, argued in three sentences.
- **Argued**: every step, each with its construction and count; the structure lemma is a restated
  lemma with its proof sketched (`rlem:pencil-theorem-good-ear`). **Added**: `K₂,₃` walked through
  the ear step from the 4-cycle, the source's own example (`sec:main-component-statements`).
- **Q3's sub-question**: the remark's route in one sentence at the end ("Another route").
- **Pointers re-aimed** at the new section: the chapter's opening, section 1's plan (was
  `thm:pencil-d-generic`), and section 3's last `K₂,₃` paragraph.

### 5.12 As written: section 8 (45a slice 6, second commit, 2026-11-16)

`sec:pencil-theorem-every-dimension`, no figure. Read first, proofs included: `pencil-d.tex`
`sec:pencil-d-realization` through `sec:pencil-d-chains`, `sec:pencil-d-coverage`,
`sec:pencil-d-reduction`, `sec:pencil-d-nondegenerate` and `sec:pencil-d-lift` whole; of
`sec:pencil-d-short` and `sec:pencil-d-long` the openings, every statement, the proofs of
`lem:pencil-d-planes-meet` and `thm:pencil-d-open-ear-three`, and each proof's paragraph on where
`d` enters; of `sec:pencil-d-generic` the opening, the statements, and the proofs of
`lem:pencil-d-lift-no-rigid`, `-lift-ear`, `-ear-free` and `thm:pencil-d-generic`; the road map's
paragraphs on dimension `d`. *Not read*: the other proofs of `sec:pencil-d-short` and
`sec:pencil-d-long` (the stars, the insertion, the ear data, the polygons), and those of the lift
steps at a cut edge, a pendant body and a pendant triangle, of `lem:pencil-d-good-ear` and of
`lem:pencil-d-ear-extend`. Outline 8 matched the sources; where the text departs from it, for the
PI at the next stop:

- **The first paragraph** says the convention change: in dimension `d` the lifted point is the
  normal of the panel, and the plane through a closed neighbourhood's lifted points is the polar of
  the `(d − 3)`-flat that the hinges contain; at `d = 3` the polarity exchanges the readings. The
  second recalls section 1's brief statement in a sentence.
- **The theorem** is a restated theorem (`rthm:pencil-theorem-every-dimension`) in the panel form,
  after pencil realizations and nondegeneracy in dimension `d` are defined in plain words. The text
  adds that claim (c)'s hypothesis does not depend on `d` (`lem:pencil-d-nondegenerate-feasible`)
  and why the bound `4 − |S|` is the same in every dimension.
- **`lem:deficiency-stable`** is a restated lemma with its proof, right after the theorem (Q7). The
  text says that no step of the proof uses it.
- **The reduction** gets a paragraph, which outline 8 lacked: from `d = 4` on a hinge at an edge
  also needs the planes of its ends to meet in dimension two
  (`lem:pencil-d-two-pencil-extension`), and the move at a cut edge is a linear map of `K^{d+1}`.
- **The steps** get one paragraph on what changes in all of them (tuples of heights, the counts
  with `D`, the polygons built vertex by vertex, the contraction rigid at `D` and additive in the
  plane). Then the source's three places (`thm:pencil-d-coverage`): equal deficiencies, the same
  graphs in every dimension (`rem:pencil-d-flat-class`); the embedding, why the steps at chains
  of one and two are not extended, and the edge count **argued by hand** (the source's segments
  named "pieces"; checked against `lem:pencil-d-chain-count`'s proof); the ranges, with the step at
  three interior bodies stated for `4 ≤ d ≤ 6` and used at `d = 4` (S2, Q8), and why its argument
  stops at `d ≥ 7` (the case `r = 3`, where `κ = 0`).
- **Claim (c)**: the lifts in the chapter's form (`p_v`, `π_v` are `b^0_v`, `Π^0_v`), the trivial
  lifts, and why `x` lies in a minimal planar-rigid set, argued at a lifted picture of `G[X]`
  (`L(q)` and `Aff(q) + Kz` both of dimension four), with `lem:pencil-d-ear-free` for a general
  realization. Then one paragraph: no part is an induction on `d` (the road map's).
- **Q6** (§7): the text says only what the count shows (`ℓ = 1` alone at `d = 3`, and the chain
  steps of one and two used from `d = 4` on only through the embedding).
- **The coordinator's correction to section 7**, made: "condition (ii) asks for at most three
  panels" now says it holds because `G` has a nondegenerate realization
  (`lem:pencil-feasible-hub-conditions`).
- **Pointers** to the new section: the chapter's opening, section 1's proof and plan, and section
  7's two sentences on the lifts.
- **No simplification found** (§6).

### 5.13 The cold read of sections 5–8 (2026-11-16)

One fresh reader, at `b74c7c83`; the report and the merged findings are
`notes/pencil-read/sections-5-8-reader.md` and `sections-5-8.md`. It found nothing false in the
mathematics, one gap in a justification (condition (iii) when bodies are put back) and one claim
stated without its hypothesis (three interior bodies at `d = 3`, true at general points of the
chain), and judged sections 5 and 7 checkable line by line, section 6 in half and section 8 an
overview. Each mathematical finding was checked against the sources first. Fixed: F1–F12 there.
Where the text now departs from the outline (and from Q3's line between argued and sketched), for
the PI:

- **The last case is sketched with its key steps proved**, where outline 6 had it stated and cited:
  the count (the singleton value and why a part bounds a partition), the two consequences argued
  (a least value gives additivity; a set above a rigid set with no smaller value between is
  rigid), the rigid set in three cases, and why the chosen set has the least value. About a page.
- **The contraction's rescaled system is written out**: its unknowns, its two frames and its one
  changed equation (Q3 had the computation pointed at); the lemmas' proofs stay pointed at.
- **The shorter chains get their key arguments**: three interior bodies at `d = 3` with the
  argument on `ρ` and the hypothesis "at general points of the chain"; two interior bodies with the
  four lines of the tetrahedron; one interior body with the explicit family of heights that keeps
  the picture general.
- **"Value" and "planar value" are defined in the preliminaries**; "suppressed" and "pendant
  triangle" at first use.
- **Two departures from §5.1 by earlier slices repaired**: `W` as a span (section 4, now `Σ`), `P`
  as a polynomial (section 6, now `Δ`).

For the PI at the next stop, beside §5.5–§5.12: the symbols overloaded across sections and the
translations to the detail chapters' notation that sections 6–8 still make in place
(`sections-5-8.md` F11, F12; outline 9's guide is where the translations would go); S6 (§6).

### 5.14 As written: section 9 (45a slice 7, first commit, 2026-11-16)

`sec:pencil-theorem-sources`, no figure, two tables. Read first: the road map whole; Phase 44's
account (`notes/PencilScenes.md`, `notes/Phase44.md`, ROADMAP §44, `notes/pencil-scenes/lineage.md`
Q3); the passages of the three chapters that carry the sources (`main-component.tex`'s carrier, flat
rank, dimension and two remarks; `pencil.tex`'s pencil realizations and polarity; `pencil-d.tex`'s
carrier, flat rank and lifts); sections 1–8 for their attributions and pointers. KT Theorem 4.9
read in the PDF (pp. 666–667). By the coordinator's scope pin the road map stays and no reference
to it is re-aimed: that is the next commit. Where the text departs from outline 9, for the PI:

- **The account is the road map's, regrouped by source**: Katoh and Tanigawa; pencils and the
  polarity; lifting pictures; the dimension of the lifting space; several heights and the lifts;
  what is new. Every attribution is one the blueprint already carries, checked in Phase 44 or by
  slices 3–6; no new page or section pointer but KT Theorem 4.9's. Phase 44's qualifications are
  carried: oriented polyhedra (Whiteley 1982), normal motions only (Whiteley 1984 §5.1), "not
  found stated" (the self-duality, the count's least value), over the reals, the correspondence not
  extending to the lifts, and "as far as we have found" on what is new.
- **Added beyond the road map**: the Katoh–Tanigawa paragraph gathers what sections 2, 5 and 6
  attribute (two rank facts; Lemmas 4.5–4.6, 6.1–6.3, 6.5, 6.8, 6.10; Theorem 4.9, from the road
  map); one paragraph on `rem:pencil-maxwell-cremona`, Phase 44's addition; Edmonds and Rota for the
  second derivation, as `rem:pencil-jj-count` has them.
- **The guide is a table with two columns of places**, dimension three and every dimension, so
  that B4 (a path through the proof at `d = 3`) has its answer: the text names what the `d = 3`
  proof takes from `pencil-d.tex` (§5.3's F1 list) and marks the steps the chapter sketches.
- **The dictionary** (`sections-5-8.md` F12): a paragraph on the two forms and each chapter's
  symbols, and a table of fifteen terms. The in-place translations of sections 6–8 stay (PI).
- **The road map's paragraph on how the parts depend on one another** is absorbed here.
- **Pointers**: the chapter's opening names section 9, and section 4's paragraph on scene analysis
  points at it.
- **For the next commit**, the writer's check of the road map against sections 1–9, not
  exhaustive: three of its points are not in the new chapter. The second observation (a lifted
  picture `(q, tz)` displaces the flat picture along a motion); the third in dimension `d` (the
  rank depends on `q` and the span of the heights' classes modulo `Aff(q)`, of dimension at most
  `min(d − 2, def₂)`); and "nor can C take the place of B in A" (`K₄`). The next commit absorbs or
  drops each, and says which.
- **No simplification found** (§6).

### 5.15 As done: the road map removed (45a slice 7, second commit, 2026-11-16)

`sec:pencil-roadmap` deleted: 336 source lines of `pencil.tex`, holding one label and no node or
pin (checked in the block before deleting). Read first: the road map whole, the three
introductions, `intro.tex`'s passages on the pencil chapters, and sections 1 and 4–9 of the new
chapter against the road map, paragraph by paragraph; KT Lemma 4.6's proof in the PDF
(pp. 664–665). No node added or removed, no statement changed, no Lean touched.

- **The ten references, re-aimed.** `pencil-theorem.tex` 2: the opening's sentence that set the
  road map beside the chapter now says the later chapters carry out the whole proof; *Why pencils*
  → `-sources`. `pencil.tex` 3: its introduction's sentence announcing the road map goes; the
  counterparts of KT Theorem 4.9's steps → `-induction`; where the lifting enters the proof →
  `-lifting` and `-reduction`. `pencil-d.tex` 2: its introduction → the new chapter and
  `-every-dimension`, its sources → `-sources`; why no chain step at one or two interior bodies
  from `d = 4` on → `-every-dimension`. `main-component.tex` 1 → `-lifting`, `-induction`,
  `-reduction`. `intro.tex` 2 (below). **Prose mentions with no label**, four: `pencil.tex`'s "the
  road map names the classical sources" (→ `-sources`) and "as the road map explains at `K₂,₃`"
  (→ `-nondegenerate`); `main-component.tex`'s "the road map names their sources" (→ `-sources`);
  `intro.tex`'s Phase-44 sentence (→ `-sources`). No Lean docstring names the road map, by label
  or by either prose stem.
- **The introductions.** Each now points at the new chapter first and says what it gives in full,
  in which order. `pencil.tex`: the three chapters give the whole proof in another order
  (dimension three first, the reduction before the induction that settles its last case, then
  everything in every dimension); this one the definitions, the polarity, the cross-incidences
  and the reduction's induction. `main-component.tex`: section 4's proposition, whose proof
  section 6 tells; every step in full, in the polar form, and the lemmas section 7 uses.
  `pencil-d.tex`: section 8 is the overview; the full proof in every dimension, whose case
  `d = 3` gives the theorem. `intro.tex`: the new chapter first in the overview and in the list
  of where the theorem lives; Phase 45's sentence says the chapter replaces the road map and the
  three chapters are still to be rebuilt. The rest of each introduction is REBUILD's.
- **Survives as written**: the theorem in every dimension (sections 1, 8); the three parts and how
  they depend on one another (1, 9); the classical sources and what is new (4, 9); the reduction
  against KT Theorem 4.9 and Lemmas 6.1–6.2 (5); the steps, the table, the last case, KT's cases
  against the chain steps and the zero-or-positive split (6); the sparse count against KT Lemmas
  4.5–4.6 (6); claim (c), `K₂,₃` and the two hubs (7); the dimension's three places, the
  embedding, the chain count, the lifts and `W₀` (8); the observations on the gap, bodies of
  degree two, planar-rigid sets and room in larger dimensions (4, 6, 7, 8).
- **Absorbed, seven** (§5.14's three, and four this check found). (1) A lifted picture displaces
  the flat picture along a motion → section 4, after the flat rank, "over the reals" kept; the
  road map's "adjacent panels meet in their hinge" is written "the hinge lies in both panels", as
  adjacent panels may coincide. (2) The rank depends only on `q` and the span of the heights'
  classes modulo `Aff(q)`, of dimension at most `min(d − 2, def₂)` → section 8, at a general
  picture where the road map said a main picture (the same pictures for this bound). (3) "Nor can
  C take the place of B in A" (`K₄`) → section 7's first paragraph. (4) Whiteley 1982 p. 14,
  lifting as an infinitesimal motion of the panel structure on the flat projection, which only
  the road map carried → section 9. (5) "A choice of proof, not one forced by an example" →
  section 8, *No induction on d*. (6) The count in dimension `d ≥ 4` as in KT's proof of Lemma
  4.6, where no proper rigid subgraph gives a long chain → section 8 (checked: the proof counts
  vertices of degree two along maximal chains, (4.6)–(4.7)). (7) W89 Theorem 3.1's p. 84 →
  section 9.
- **Dropped on purpose, for the PI.** (a) The framing "in the manner of KT's road map of their own
  proof (KT §1.1, pp. 649–650)", which described the road map itself; section 1's plan and
  section 5's account of KT's cases stand in its place. (b) The names Parts A, B and C, and the
  coined terms used before their definitions; section 9's dictionary translates those the detail
  chapters keep. (c) The form of `rem:pencil-x0-flatness` at every main picture: section 7 states
  it at a general picture and cites the remark, which keeps the stronger form. (d) "The conditions
  that cut out `L(q)` sit at the pencil hubs": sections 4 and 6 say that a closed neighbourhood
  of three members asks nothing, not the sentence on hubs. (e) "The additive cores found with no
  planar-rigid set are not planar-rigid": immediate from section 6's hypothesis.
- **Notes left as history, unedited**: the records of closed phases and their recons
  (`notes/Phase43-design.md`, `Phase43d.md`, `Phase44.md`, `PencilNatural.md`, `PencilScenes.md`,
  the `pencil-scenes/` ledgers and refs, whose rows give the road map's line numbers as of Phase
  44), `BlueprintExposition.md`'s Phase-43d section, ROADMAP §43 and this doc's §2. Reworded as
  live text: §3's line on PAPER, the work log and ROADMAP §45.
- **No simplification found** (§6).

### 5.16 The close cold reads of the whole chapter (45a slice 8, 2026-11-16)

Two fresh readers that saw no draft, an Opus agent (A) and a Mythos agent (B), read the chapter at
`ed265713` from the stripped source and the figures; the reports and their merge are
`notes/pencil-read/close-reader-a.md`, `close-reader-b.md` and `close.md`. Neither found anything
false; both judge that D4's reader can follow the chapter and comes away knowing why the theorem
is true. The one step neither could reconstruct, the chain with two interior bodies, was a sketch
that dropped the source's argument, not a gap in the source: the source applies the one-body
construction to the suppressed graph at a picture also general for it, and two open sets of
heights meet (`close.md` M1, checked against the node, its proof and its Lean statement). Fixed
with it: the table's chain rows against their steps, the one-body step's order of argument and its
scalar, the "at most zero" count, the pendant-triangle count, the block-triangular bound said to
hold for every body-hinge framework (S5 kept as the form proved), the upper bound on `dim L(q)`, the
coverage's two parts, the reduction's induction principle, KT Theorem 4.9 against the proof of KT
Theorem 5.5 in section 9 (PDF, pp. 649–650, 666–667, 671), the three-body steps at `d = 3` and in
dimension `d`, the second necessary condition argued, a table of the additive-set cases, the theta
graph walked to its row, terms, one local symbol, and the contraction figure's arrowheads (rebuilt).
Where the text now departs from the outline: the second necessary condition is argued in section 3
(outline 7 had it stated); "Rank along an ear" is "Rank along a path", as §5.2 drops "ear"; section
9 names the outer cases of KT's proof of Theorem 5.5, where the road map named Theorem 4.9.

**For the PI, in one pass** (these change the outline or §1, §5.1, §5.3, §7; `close.md` P1–P8;
both readers unless marked):

- **P1.** The pointer-proof after the theorem: replace it by pointers to sections 5–8 (A) or move
  it to section 8 (B), and put the plan of the proof before what the theorem gives (B). Both
  readers' first structural complaint.
- **P2.** Out of the main line: the Lean note, the "This is `\cref{…}`" provenance sentences,
  "Where the cases are proved", "Another route"; A also *Why pencils*' first sentence, the flat
  rank's other proof, the polygons lemma's later proof, section 7's paragraph on the lifts.
- **P3.** Katoh and Tanigawa's cases told three times, in sections 5, 6 and 9 (B; A: the two
  comparisons belong in section 9).
- **P4.** Section 4's scene-analysis paragraph duplicates section 9 (B only).
- **P5.** The polar form said once; sections 6–8 still translate in place (with `sections-5-8.md`
  F12).
- **P6.** The deficiency-stable lemma proved though no step uses it (B only; Q7 kept the node).
- **P7.** The contraction figure shows the prism, which the case analysis settles by equal
  deficiencies and never contracts; B suggests the `(1, 3, 3)` theta graph (B only).
- **P8.** Symbols overloaded across sections, and the point names that change between chapters
  (both, different lists; with `sections-5-8.md` F11).

For REBUILD, recorded: why `d + κ ≤ 6` is the threshold (A's Q6, `lem:pencil-d-stars-three`);
`pencil.tex`'s "outer induction of KT Theorem 4.9", to align with section 9. **No new
simplification** (§6); both readers flagged S5's second half.

## 6. Simplifications found on the way

Each entry: what, where, how sure, and whether the PI has seen it. Reported at the next stop (§1).

- **S1. `thm:pencil-d-deficiency-two-le-three`**: **done, 45a (2026-11-15).** A theorem for graphs
  of small planar deficiency that the later coverage supersedes (reader A, question 9; ROADMAP §42
  says the coverage "subsumes Tier 0"). Checked: no node's `\uses` named it, its one `\cref` was its
  section's introduction, its proof was the coverage at `d = 3` plus the embedding, and its two Lean
  declarations had no caller but each other. The PI's adjudication, verbatim: "Yes, let's get rid
  of thm:pencil-d-deficiency-two-le-three, assuming there's no expository value or independent
  mathematical interest in keeping it around."
  The coordinator's read of the proviso (the coordinator's, not the PI's): the theorem is
  `thm:pencil-d-coverage` restricted to planar deficiency at most three, and its one idea (appending
  zero heights, the deficiency then no longer changing) lives in the lemmas it cited, which stay.
  Deleted: the node and its proof; `Graph.x0AttainsGrade_of_deficiency_two_le_three` and
  `Graph.hasGradedDistinctPencilRealization_of_deficiency_two_le_three`, which were all of
  `Grade/Stable.lean` (the file and its import go); the sentence of the subsection introduction
  that announced it is now one that says what the lemmas do. `notes/pencil-natural/N1Spike.lean`
  imported the file for its consumer analysis only and used nothing from it; the import is dropped
  and its comment says so. (The spike fails with the same 20 errors before and after, identifiers
  Phase 43 deleted: not touched here.) Closed phases' logs, the attack history and the cold
  readers' banked reports still name the theorem, as history.
- **S4. Left with no user by S1 (unadjudicated; §7 Q7).** `lem:deficiency-stable` ("the
  deficiency stops changing": `def_{d'}(G) = def_d(G)` for `d' ≤ d` once
  `def_2(G) + 3 ≤ binom(d'+1, 2)`) has no `\uses` edge from any node and one prose `\cref` (in
  `rem:pencil-d-flat-class`, "as in the proof of"); its two pins
  `Graph.Connected.deficiency_eq_of_deficiency_two_add_three_le` and
  `Graph.Connected.deficiency_eq_of_two_add_deficiency_two_le` (`Deficiency/Corank.lean`) have no
  caller but each other. *Checked in slice 2*: `scripts/blueprint-deps.py --label` reports both as
  dead pins, outside every main result's closure, and a search of the Lean tree finds no other
  use. The other four candidates keep users: `lem:pencil-d-x0-attains-of-le`, `-attains-three`,
  `-attains-distinct` and `lem:pencil-d-embed-config-rank`.
  **Recommendation: keep it, and move the node to the deficiency chapter in REBUILD.** It is a
  statement about the deficiency alone, about thirty lines of Lean in the deficiency's own file,
  and it is the fact a reader of outline 8 wants first: for each graph only finitely many
  dimensions differ, and the gap `def_2 − def_d` is the whole story. The coordinator's read of
  S1's proviso also leaned on it ("the deficiency then no longer changing ... lives in the lemmas
  it cited, which stay"). The alternative, by S1's own test: delete the node and the two
  theorems, and write the one clause the remark borrows (`d_G(P) ≥ |P| − 1` at a connected graph)
  into the remark. Nothing formal is lost either way.
- **S2. The ear step with three interior bodies in dimension `d`** (`thm:pencil-d-open-ear-three`)
  is stated for `4 ≤ d ≤ 6`, and the coverage uses it only at `d = 4` (reader A, question 8).
  *Checked in slice 2, in part.* The coverage's proof confirms the use: "If `k = 3`, then
  `ℓ = 2`, so `d = 4`"; from `d = 5` the count settles chains of three. In the step's own proof
  the range costs one sentence: the three dimensions enter together through the bound
  `d + κ ≤ 6` of `lem:pencil-d-stars-three`, where `κ` is 1 at `d = 4` and 0 at `d = 5, 6`.
  So restricting the theorem to `d = 4` would shorten nothing in it. *Unchecked*: whether
  `lem:pencil-d-stars-three`, `lem:pencil-d-glued-ends` and `lem:pencil-d-planes-meet` shorten at
  `d = 4` alone (their proofs were not read). **Recommendation: leave the Lean and the node as
  they are; the new chapter mentions the step at `d = 4` only (outline 8).** The alternative, a
  check of the three lemmas at `d = 4`, belongs to REBUILD's open if the PI wants it.
- **S3. The third claim at `d = 3`** has a proof of a dozen lines in the remark after
  `thm:pencil-d-generic`, beside the lift machinery of Part C that proves it in every dimension
  (reader B, 15 and §6). Not a simplification of the Lean, by Phase 43's LIFT3; a fact about what
  the new chapter should show. Named in slice 1's report.
- **S5. Two rank facts carry hypotheses the mathematics does not need** (the cold read of
  sections 1–4, 4.4; checked 2026-11-15, not yet seen by the PI). `lem:deficiency-cut-vertex`
  asks a multigraph without loops, but a loop never joins two parts of a partition, so the
  deficiency adds at a cut vertex with loops too. `lem:block-rank-contract` is stated for
  panel-hinge frameworks, but its proof (the rows of the edges of `G[W]` vanish outside the
  columns of `W`) holds for every body-hinge framework. The proof uses each only in the stated
  case, and the new chapter restates each as proved, saying so. *For REBUILD*: state both in
  general, if the PI wants it; nothing downstream changes. Both close cold readers flagged the
  second as vestigial (§5.16); the chapter now gives its one-line argument for every body-hinge
  framework beside the restated form.
- **S6. A one-line proof of `lem:deficiency-singleton-bound`** (found writing the fix of the cold
  read of sections 5–8, F1; checked by hand 2026-11-16, not yet seen by the PI). Splitting a part
  `Y` of a partition into single bodies adds `|Y| − 1` parts and `e(Y)` edges between parts, so it
  raises the value by `s_D(Y)`. Hence the value of a partition `P` is `s_D(V(G))` minus the sum of
  `s_D(Y)` over its parts, and the lemma (the value plus `s_D(Z)` is at most `s_D(V(G))` when every
  set outside the part `Z` has `s_D ≥ 0`) follows at once. The node's proof splits at `Z` by
  `lem:separated-partition-value` and inducts on the bodies. The new chapter uses the identity
  (section 6). *Unchecked*: whether the Lean proof shortens. *For REBUILD*: the identity as the
  node's proof, if the PI wants it.

Phase 44 left two candidates on record, not this phase's findings: the `x0` in names and
labels (D3 now covers the names) and the six duplications between `MainComponent/` and `Grade/`
(`notes/pencil-scenes/simplify-ii.md`), which REBUILD's open should weigh.

## 7. Open questions, for the PI at slice 2's stop

**Answered 2026-11-15, all but Q5** (the PI's words: §1). As the coordinator reads them:
- **Q1, Q2: as proposed.** The main theorem's node moves to the new chapter; the panel form leads.
  *Done in slice 3*, with Q1's unchecked typesetting settled: restated statements
  (`blueprint/AUTHORING.md` *Restated statements*).
- **Q3: the coordinator's second proposal.** In full: the cross-incidences, a lifted picture being
  a pencil realization, the flat rank at `d = 3`, the lower bound on `dim L(q)`, the cut-edge case,
  the cut-vertex step and the long chain. The contraction: its idea and a figure, the computation
  pointed at. Claim (c) at `d = 3`: the induction the Lean follows.
- **Q4: a task for slice 3.** The pencil question came from an answer to the PI's question about
  natural directions after the molecular theorem. Find that record (start at the open of Phase 39
  and `notes/pencil/`; the session logs are outside the repository) and write the motivation from
  it, cited as the project's own. *Done in slice 3*: §5.5.
- **Q5: as proposed** (the PI, 2026-11-15, after the coordinator's account of claim (c): "OK, what
  we have for Q5 sounds reasonable. How difficult would a characterization be? It seems like a
  missing piece for the story?"). The chapter says what claim (c) is the counterpart of, gives the
  two necessary conditions and calls the characterization open. The characterization itself joins
  Q6's list below.
- **Q6: deferred to after Phase 45**, as questions for the mathematics and not for this text:
  whether dimension three is the hardest case, and whether the theorem fails over finite fields.
  The chapter says what the proof shows and no more. They are listed at REBUILD's open for the
  PI to place.
  **A third, from Q5**: which graphs have a nondegenerate pencil realization. Known: every closed
  hub-neighbourhood has at most three members and no triangle has two hubs
  (`lem:pencil-feasible-hub-conditions`). *Unchecked, the coordinator's estimate*: whether the
  two conditions suffice is the first thing to test, by exact computation on small graphs, before
  any proof is tried.
  **A fourth, from the cold read of sections 1–4** (its Q5): which multigraphs satisfy claim (b).
  Known: every simple graph does; the triangle with one edge doubled does; two bodies joined by
  two edges do not (section 1 of the new chapter).
  **From the close cold reads** (`notes/pencil-read/close.md`; not answered in 45a): A's Q5 and
  B's Q5, whether the two necessary conditions suffice and which graph is the smallest undecided
  one, join the third. B's Q7, the theorem over finite fields large relative to the graph, joins
  Q6's second. B's Q6, whether the range `4 ≤ d ≤ 6` of the three-body step is ever felt, is Q8's,
  which the PI answered. **A fifth**, A's Q7: can claim (b) be strengthened, for some class of
  graphs, to adjacent bodies with both distinct points and distinct panels? Known: a simple
  two-edge-connected graph on at least four bodies with no planar-rigid set has a lifted picture
  at the deficiency rank with all its panels distinct (section 7 of the new chapter,
  `lem:pencil-x0-planes-separate`). The class beyond is open.
- **Q7: keep `lem:deficiency-stable`**; REBUILD moves it to the deficiency chapter (S4 closed).
- **Q8: leave the range `4 ≤ d ≤ 6`** (S2 closed), the more general form being of interest.

The questions as put:

Each has a proposal, its reasons and the alternative. None is decided. A one-line answer to each
is enough for slice 3 to start.

- **Q1. Where the nodes live.** *Proposal*: one node moves in PAPER,
  `thm:pencil-realization-theorem`, to the new chapter's first section, restated in three plain
  claims with its two pins unchanged. Every other statement of the new chapter is prose that
  names the node of the detail chapter behind it; no label or pin is duplicated, and the capstone
  in every dimension (`cor:pencil-d-conditioned-pair`) and Proposition B
  (`thm:pencil-x0-coverage`) stay where they are until REBUILD. *Reasons*: a chapter whose headline
  is a pointer to a later page repeats finding 1 of §2; moving more now would have REBUILD move
  it again. *Alternative*: no node moves in PAPER and the new chapter is prose throughout, which
  touches no label and needs no `verify.sh`. *Unchecked*: how a displayed statement that is not a
  node should be typeset so that the dependency graph does not show it as an unformalized node;
  slice 3 settles it before writing one.
- **Q2. Which form of the statement leads** (F5). *Proposal*: the panel form. Claim (b) reads:
  a simple graph has a panel-hinge framework at the deficiency rank with adjacent panels
  distinct, each hinge the line where its two panels meet, and the hinges on each panel
  concurrent. The form with distinct points follows in one sentence, by the polarity. *Reasons*:
  it is the statement D4's reader would quote, and both cold readers wrote it unprompted; it is
  the counterpart of Katoh and Tanigawa's nonparallel realizations; it is the form that holds
  word for word in every dimension. It is formalized: the case `d = 3` of
  `cor:pencil-d-conditioned-pair`, equivalent to the pinned form by
  `lem:pencil-d-rank-agrees-three`. *Alternative*: lead with distinct points, as `pencil.tex`
  and the pinned theorem have it, and as the proof at `d = 3` works. Either way the proof
  sections use points (§5.1), so the cost of the proposal is one polarity between statement and
  proof, said once.
- **Q3. How much is argued in full.** *Proposal* (§5.3): in full, the cross-incidences, a lifted
  picture being a pencil realization, the flat rank at `d = 3`, the lower bound on `dim L(q)`,
  the cut-edge case, the cut-vertex step and the contraction step. Sketched with pointers: the
  cycle, the chains, the last case of the table, the cases of claim (c), everything in dimension
  `d`. *Reasons*: the first group is where the ideas are and each is short in dimension three; the
  chains are where both readers stopped, and are computation. *Alternative*: also argue one chain
  step in full (the long chain, `thm:pencil-x0-open-ear`), at a cost the writer cannot estimate
  before reading it. *Since checked* (§5.4): the long chain is about a page, and the
  contraction in full is three to four pages.
  **A sub-question, S3**: for claim (c) at `d = 3`, show the induction the Lean follows (the lift,
  which at `d = 3` is the realization itself) or the shorter route of the remark before
  `cor:pencil-d-conditioned-pair`, which is not what is formalized? *Proposal*: the Lean's
  induction, specialized; the remark's route in one sentence. *Since checked* (§5.4): about the same length.
- **Q4. Why pencils** (A1, B2). The three chapters do not say why hinges both coplanar and
  concurrent are worth asking for, beyond "the panel is the plane of an atom's bonds and the
  point is the atom's centre". No other chapter uses the theorem. The writer cannot supply the
  motivation. *Proposal*: the PI gives two or three sentences, or says that the molecular reading
  is the motivation and the chapter should say so plainly and stop.
- **Q5. What claim (c) is for** (A5, B6, B7). The text gives it as the counterpart of Katoh and
  Tanigawa's nonparallel realizations and shows that neither of its hypotheses can be dropped. It
  does not say what fails without it, and gives two necessary conditions for a graph to have a
  nondegenerate realization, no characterization. *Proposal*: the chapter says exactly that, in
  those words, and that a characterization is open; the PI corrects if more is known.
- **Q6. Two things the chapter should not guess** (A7, A11). Whether dimension three is the
  hardest case (the proof suggests it: the count that settles chains needs `3(ℓ + 1) ≤ D`), and
  whether the theorem is expected to fail over finite fields. *Proposal*: say what the proof
  shows and make no claim beyond it.
- **Q7. S4** (§6): keep `lem:deficiency-stable` and its two theorems, or delete them.
  *Recommendation*: keep.
- **Q8. S2** (§6): leave the ear step with three interior bodies stated for `4 ≤ d ≤ 6`.
  *Recommendation*: leave.

Settled earlier, kept for the record:

- **Figures** (slice 1's spike). A figure is a TikZ file in `blueprint/src/figures/`, built by
  `build.sh` there to a PDF for print and an SVG for the web, all three committed
  (`blueprint/RENDERING.md` *Figures*). The first, `fig:pencil`, is in `pencil.tex`.
- **The cold readers read stripped source, not rendered pages.** Good enough for the baseline;
  whether the reads of the new chapter should use the PDF is slice 4's to decide. *Decided in
  slice 4* (§5.6): the stripped source, with the figures as images.
