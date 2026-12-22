# Phase 45 — PENCIL-READ: design (cross-phase plan)

**Status:** in progress, opened 2026-11-15 with the PI. Sub-lettered. **45a** PAPER
(`notes/Phase45a.md`) closed 2026-11-18 at its stop with the PI: one new chapter that a rigidity
theorist reads start to finish. The rebuild of the three detail chapters against it is split.
**45b** GROUNDWORK (`notes/Phase45b.md`), opened 2026-11-18 with the PI, is its mechanical part
and runs without the PI: the renames, the changes agreed at 45a's close and an inventory (§8).
**45c** MERGE (`notes/Phase45c.md`), opened and closed 2026-11-18, made the Lean changes the PI
approved at 45b's close, without the PI (§9.2). **45d** RESTRUCTURE (`notes/Phase45d.md`), the
three chapters rebuilt as five, opened 2026-11-18 with the PI; it was scoped at 45b's close
(§9.3) with two stops, and has three since 2026-12-03. No main result's statement changes.

This file is the phase's entry point: the target (§0), the PI's decisions (§1, verbatim), the
diagnosis at the open (§2), the layers by stable code (§3), the test of the result (§4), the
proposed outline and glossary of the new chapter (§5), the simplifications found on the way (§6),
the open questions (§7), the plan of 45b with its rename table (§8) and the rest of the rebuild,
MERGE and RESTRUCTURE (§9).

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

- **The answers at 45a's close (2026-11-18).** The eight structural items of the close cold reads
  (§5.16, P1–P8) and the items held from earlier slices were put one at a time, each with a
  recommendation (§5.17 says what each was and what was done). The PI's words:
  - P1: "Let's go with your recommendation."
  - P2: "1+2 OK, those sound reasonable. 3. Why did we have this alternative route? Is it just
    historical? Is there anything interesting mathematically about it? 4. Let's go with your
    recommendation here too." Then, on the alternative route: "Let's reduce it to a few sentences
    with the motivation you gave (the comparison to KT's proof, the fact that it's a historical
    route, avoiding pictures). Maybe we should even point to a commit where that proof was
    formalized for reference."
  - P3: "Yes, let's just tell it once."
  - P4: "Yes, let's trim it."
  - P5, after asking whether the formalization uses both forms and whether the later chapters still
    cover the panel form: "Yes, let's go with that. If we're not already clear about the divergence
    from the formalization here we should be sure to do so up front."
  - P6: "Yes, let's go as recommended here."
  - P7: "Yes, let's redraw the figure."
  - P8: "Let's go as recommended."
  - S2, S5, S6: "I agree on S5 and S6. Let's also put the S2 check in REBUILD, though we may end up
    keeping it as it gives some more information."
  - The remark that lifted pictures lose nothing: "Let's include the remark. It seems like
    something we could formalize quickly later too so let's also mark it for REBUILD."
  - The credit: "Regarding credit, I would actually go beyond one sentence here: I think it's
    genuinely notable that Claude Fable came up with the question here so in my opinion it'd be
    appropriate for Claude to summarize or try to reconstruct the reasons why this question was
    chosen. If I recall correctly, in that session, there was some nice text about why this
    direction was appealing, so maybe you could quote from that as well? I'll leave this to your
    best judgment here."
  - The quoted word the lint banned, and the rest: "Let's allow strata here. I don't remember why
    we banned the word but it seems like avoiding it could potentially making the text more awkward
    in other places. The other decisions seem fine as is. No need for a summary of departures.
    Let's proceed with scoping REBUILD and finishing out the phase."

- **The rebuild's open (2026-11-18).** The PI: "Let's work on opening 45b, REBUILD. I think I may
  want to split this into multiple subphases; the first one should be mechanical work that can be
  done independent of the PI." Asked which work packages go into 45b, among "A. Renames
  (Recommended)", "B. Items you already agreed (Recommended)", "C. Inventory for the restructure
  (Recommended)" and "D. Merge the Lean duplications", the PI chose **A, B and C** (§8.1 has each
  package as it was put). Asked how the table of new names should be settled, among "Approve it in
  this session (Recommended)", "Coordinator decides" and "A stop inside 45b", the PI chose
  **"Approve it in this session"**. Shown the table of §8.2, the PI chose **"Approve as shown"**.

- **The answers at 45b's close (2026-11-18).** Ten decisions were put one at a time, each with a
  recommendation (§9 says what each was and what follows from it). The PI's words:
  - 1 (the node table's Q1): "Yes, as recommended."
  - 2 (Q2), first: "Why does the every dimension step only need 3 <= d <= 6? And does the
    4 <= d <= 6 have a nice geometric interpretation that can be illustrated in d=3? Or does the
    d=3 proof generalize?" Then: "So we really just need an argument for d=3 and d=4 here,
    everything else is already covered?" Then: "I think I'd like to go with Yes, one argument. For
    the exposition, is there a need maybe for some illustrations in this part of the proof? I'm not
    sure we should design those now, but maybe as another followup phase we could consider it."
  - 3 (Q3): "Yes, let's go with this as is."
  - 4 (Q4): "Yes, let's move these all. For the orphans, I guess they'll go in their own section
    with a pointer back to what relies on them?"
  - 5 (Q5): "Can we go through the items in 5c in more detail?" Then, on the revised
    recommendations: "OK, let's go with your recommendations now."
  - 6 (Q6, S11, S12 and the leads that do not hold): "Yes, please proceed."
  - 7 (the labels that read badly): "Yes, option 2 seems reasonable."
  - 8 (the items of §5.17 that 45b left): "Yes, let's continue."
  - 9 (the open questions of §7): "Let's go with your recommendations."
  - 10 (RESTRUCTURE's scope and split): "Let's put the two queued phases before ORIGAMI. The other
    suggestions look good."

- **RESTRUCTURE's open (2026-11-18).** The PI: "We've just finished Phase 45b. Is there anything
  we should discuss before opening 45c?" The coordinator answered that 45c had closed and the next
  open was RESTRUCTURE, 45d, and put six points with defaults: hold the push of master until
  RESTRUCTURE closes or its first stop; keep the queue row attended; S18 and S19 at the first stop,
  or approved now as a Lean prelude; the two one-declaration Lean files folded in the slice that
  rebuilds their chapter; what the first stop judges; the new arc in the work log, not here. The
  PI: "OK, we'll hold the push, keep the row attended, take S18 and S19 as written and open 45d.
  We can fold the near-empty lean files in too." The coordinator's read of "as written" (the
  coordinator's, not the PI's): S18 and S19 are put at the first stop, as §9.3 has them, and are
  not approved yet.

- **The push released (2026-12-21, 45d at item 6's group 6).** The PI: "I'm considering pushing
  now, is there anything we should fit in quickly before I do so?" The coordinator answered that
  every gate was green at HEAD, and that the push had been held until RESTRUCTURE's close: the
  published blueprint would show `pencil-d.tex` and `pencil-theorem.tex` beside the rebuilt
  chapters, and `pencil-lifting.tex` without its last two subsections. The PI: "OK, let's do that
  docs commit and then push."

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

- **PAPER** (45a, closed 2026-11-18; `notes/Phase45a.md`). One new chapter,
  `chapter/pencil-theorem.tex`, placed before `pencil.tex` and read from start to finish: the
  theorem in plain words, the preliminaries of D4, examples with figures, the lifting idea, the
  proof in dimension three with its main steps argued and the rest sketched, one section on every
  dimension, what is classical and what is new, and a guide to the detail chapters. It replaced the
  road map `sec:pencil-roadmap` (§5.15). Its close cold reads found nothing false (§5.16), and the
  PI settled their structural items at the stop (§5.17).
- **GROUNDWORK** (45b, opened and closed 2026-11-18; `notes/Phase45b.md`). The part of the rebuild
  that needs no decision of the PI: the coined names out of the Lean and the labels, the changes
  the PI agreed at 45a's close, and a read-only inventory of the three chapters. Plan: §8. Its
  close, a stop, settled the rest of the rebuild in ten decisions (§9).
- **MERGE** (45c, opened 2026-11-18; `notes/Phase45c.md`). The Lean changes the PI approved at 45b's close, each
  with a compiled witness: the `d = 3` steps and lemmas derived from their every-dimension forms,
  the three-body step's range widened to `3 ≤ d ≤ 6`, the Lean this leaves without a caller or a
  node deleted, and the small removals. Runs without the PI. Scope: §9.2.
- **RESTRUCTURE** (45d, opened 2026-11-18; `notes/Phase45d.md`). The three detail chapters rebuilt against PAPER as five,
  in the order of its sections, each result once: nodes merged, moved or dropped by the node
  table as the PI answered it, statements in the new chapter's symbols and the terms of §5.2, the
  new chapter's edits, then one table of labels and file names for the PI. Three stops with the
  PI (two at its open). Scope: §9.3.
- **Queued behind Phase 45, ahead of ORIGAMI** (the PI, §1; ROADMAP's queue): figures for the
  chain steps, and a research phase on which graphs have a nondegenerate pencil realization (§9.4).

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
  *Corrected at 45b's close*: the chapter as written does use `ρ`, `Λ` and `τ` (the chain steps of
  its section 6 and section 7); for the rebuild the rule is what `pencil-theorem.tex` uses, not
  this list (§9.1, item 8).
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
| cross-incidences | **replaced** (the PI, 2026-11-24; `notes/pencil-read/exemplar-rounds.md`): two bodies are "mutually incident", defined in the notation paragraph of the preliminaries | 3 |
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

The theorem's node `thm:pencil-realization-theorem` moved to the new chapter, pins and `\uses`
unchanged; the preliminaries and the examples written, `K₄` argued without the flat rank (rank 18
by a motion argument, its 4-cycle's 17 by the count `5m − 6 + s`). Q4's record: commit `d7a3ba86`
and its planning note, from which the chapter's account of where the question came from is now
written (§5.17).

### 5.6 As written: section 4 (45a slice 4, 2026-11-15)

Lifting pictures, with two figures. Argued in full: the lifting lemma, the flat rank, the lower
bound on `dim L(q)` (on `F(q)`, a partition count on the panels), the fold's rank. Sketched: the
upper bound and the one-witness lemma. Proposition B is the restated proposition
`rprop:pencil-theorem-lifting`. *For REBUILD*: `ex:pencil-theta` says only "a direct computation"
for the fold's rank; the detail chapter can take the chapter's argument (the fold's four points
`a, 1, b, 2` span space, so the 4-cycle `a1b2` is rigid, and the path formula adds 12 for `a34b`;
`notes/scripts/scenes/example.py theta` agrees, flat 29, fold 30).

### 5.7 The cold read of sections 1–4 (2026-11-15)

One false statement fixed, with fourteen other findings; seven recorded for later slices or the
PI. Report and merge: `notes/pencil-read/sections-1-4.md`. Its R2, whether lifted pictures lose
anything, is answered in the chapter since §5.17.

### 5.8 As written: section 5 (45a slice 5, first half, 2026-11-15)

The reduction is a restated theorem whose hypothesis is the last case
(`rthm:pencil-theorem-reduction`); its four other cases are argued, with
`fig:pencil-reduction-cases`. Where the later chapters prove the cases is in section 9 since
§5.17.

### 5.9 As written: section 6, first part (45a slice 5, second half, 2026-11-15)

The scheme of a step, the cut vertex in full, the chain of bridges, and the contraction in
outline with its figure. The contraction was first told in the polar form, as the block-triangular
bound is stated for panel-hinge frameworks (S5); it is told with points since §5.17.

### 5.10 As written: section 6, second part (45a slice 5, completed, 2026-11-15)

The cycle; the closed polygons argued by hand, checked against the Lean proof; the long chain a
restated theorem with its proof; the shorter chains sketched; the table of cases, the last case
and a theta graph that reaches it. The comparison with Katoh and Tanigawa's cases is in section 9
since §5.17.

### 5.11 As written: section 7 (45a slice 6, first commit, 2026-11-16)

Claim (c) at `d = 3` in the chapter's form: why (i)–(iii), the parametrization
(`lem:pencil-d-steer`), the induction step by step, `K₂,₃`. The step at a body of degree two uses
only that removing it does not raise the deficiency.

### 5.12 As written: section 8 (45a slice 6, second commit, 2026-11-16)

The theorem in dimension `d` restated in the panel form; the deficiency that stops changing
(`lem:deficiency-stable`, Q7); where the dimension enters the reduction, the induction on lifted
pictures (the source's three places) and claim (c)'s lifts; the step at three interior bodies for
`4 ≤ d ≤ 6`, used at `d = 4` (Q8, S2).

### 5.13 The cold read of sections 5–8 (2026-11-16)

Nothing false; one gap in a justification and one claim missing its hypothesis, both fixed. Report
and merge: `notes/pencil-read/sections-5-8.md`. Its F11 (symbols) and F12 (the polar form) were
settled at the close (§5.17, P8 and P5).

### 5.14 As written: section 9 (45a slice 7, first commit, 2026-11-16)

Section 9: what is classical and whose, what is new as far as found, a table of where each part
is proved at `d = 3` and in every dimension, and a dictionary of the later chapters' terms. Every
attribution is one the blueprint already carried (Phase 44); only KT Theorem 4.9's pages were
newly read.

### 5.15 As done: the road map removed (45a slice 7, second commit, 2026-11-16)

`sec:pencil-roadmap` removed once the chapter was complete; its ten references and four prose
mentions re-aimed at sections of the new chapter; seven of its points absorbed into sections 4, 7,
8 and 9, five dropped on purpose (the list is in this file at commit `ed265713`; the PI took it as
read, §1). The three chapters' introductions and `intro.tex` point at the new chapter first. *For
REBUILD*: the rest of each introduction.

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

**For the PI** were eight structural items (`close.md` P1–P8). All were settled at the stop
(§5.17).

### 5.17 The stop with the PI (45a's close, 2026-11-18)

The PI's answers are in §1, verbatim. What each item was, and what was done to
`chapter/pencil-theorem.tex` in the close commit:

- **P1, the proof under the theorem.** It is now six sentences that say where the claims are
  argued. Its derivation from the theorem in every dimension is in section 8 ("The theorem at
  `d = 3`"). "The plan of the proof" follows the theorem and its Lean note directly.
- **P2, formalization and provenance out of the main line.** The "This is `\cref{…}`" sentence
  after each restated statement became a reference in the statement's title (plastex renders it
  as a link); a qualifier the reader needs stays as prose. The Lean note stays. "Where the cases
  are proved" and three proof comparisons moved to section 9. "Another route" became section 9's
  "An earlier proof of claim (c)": the first proof, by an induction that places bodies as Katoh
  and Tanigawa's does and uses no lifted picture, with its last formalized state linked (commit
  `9c68719e`, the open of Phase 43b).
- **P3, Katoh and Tanigawa's cases** are told once, in section 9; sections 5 and 6 point there.
- **P4, section 4's scene-analysis paragraph** keeps `S_G` and the identification with its
  scenes; its sources moved to section 9.
- **P5, the polar form.** The formalization proves everything in the panel form, `d = 3`
  included, and states the pinned `d = 3` theorem with points; the chapter argues with points by
  §5.1. The Lean note now says so up front, section 4 says once that every result cited from the
  later chapters is in the polar form, and the other mentions are gone. The contraction is told
  with points: the bound holds for every body-hinge framework, and at `t = 0` every body of `W`
  is at the point of `r`. *Checked by the coordinator from the sketch, not against
  `sec:main-component-contract` line by line.*
- **P6, `lem:deficiency-stable`** is restated without its proof, at section 8's embedding step,
  with its consequence: at planar deficiency at most three the embedding gives every dimension.
- **P7, the contraction figure** shows the theta graph with paths of one, three and three edges,
  the graph section 6 follows to the last row, contracted at its 4-cycle.
- **P8, symbols.** Renamed where two meanings met in one argument: the edge count `t` is `j`, the
  vector `t` of section 7 is `ν`, section 7's parameter `s` is `μ`, its polynomial `E` is `g`,
  the polynomials `R′`, `R₁` are `f′`, `f₁`, section 8's bound `ℓ` is `λ`. Reuse across distant
  sections stays.
- **S5** (§6): the block-triangular bound is restated for every body-hinge framework, with its
  proof. **Lifted pictures lose nothing**: a remark in section 4, argued, marked as not
  formalized. **Where the question came from**: a paragraph of section 1, with the passage of the
  conversation of 23 July 2026 in which Claude Fable 5 posed it, quoted from the session's local
  transcript, the reasons given, what the planning note added (commit `d7a3ba86`), and how the
  expectation fared. **`lint.sh`** no longer bans "stratum" and "strata" (`AUTHORING.md`'s
  dictionary keeps the process sense out by eye).

**For REBUILD, the inputs from 45a** (with §6's list and the candidates Phase 44 left, §6's last
paragraph):

1. The point names that change between chapters: `q_v` is a point of a body in `sec:pencil` and a
   picture point here; `p_v` and `b_v` swap roles (P8; both close readers).
2. `lem:block-rank-contract` for every body-hinge framework, and `lem:deficiency-cut-vertex` with
   loops allowed, as nodes and in Lean (S5).
3. The identity behind `lem:deficiency-singleton-bound` as its proof; the Lean only if it shortens
   (S6).
4. Whether `lem:pencil-d-stars-three`, `lem:pencil-d-glued-ends` and `lem:pencil-d-planes-meet`
   shorten at `d = 4` alone (S2). The PI: the wider range may be kept, as it says more.
5. A node and a Lean proof for "lifted pictures lose nothing" (the PI: quick to formalize).
6. `lem:deficiency-stable` moves to the deficiency chapter (Q7).
7. Why `d + κ ≤ 6` is the threshold, said with `lem:pencil-d-stars-three` (reader A's Q6).
8. `pencil.tex`'s "outer induction of KT Theorem 4.9", to agree with section 9 (the outer cases of
   the proof of KT Theorem 5.5).
9. `ex:pencil-theta`'s rank of the fold, argued as the chapter argues it (§5.6).
10. The rest of the three chapters' introductions (§5.15).
11. The open mathematical questions of §7, for the PI to place.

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
  check of the three lemmas at `d = 4`, belongs to REBUILD's open if the PI wants it. **The PI,
  2026-11-18: the check goes to REBUILD; the range may be kept, as it says more (§1, §5.17).**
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
  second as vestigial (§5.16). **The PI agreed, 2026-11-18**: the chapter restates the second for
  every body-hinge framework, with its proof, and both generalizations go to REBUILD (§5.17).
- **S6. A one-line proof of `lem:deficiency-singleton-bound`** (found writing the fix of the cold
  read of sections 5–8, F1; checked by hand 2026-11-16, not yet seen by the PI). Splitting a part
  `Y` of a partition into single bodies adds `|Y| − 1` parts and `e(Y)` edges between parts, so it
  raises the value by `s_D(Y)`. Hence the value of a partition `P` is `s_D(V(G))` minus the sum of
  `s_D(Y)` over its parts, and the lemma (the value plus `s_D(Z)` is at most `s_D(V(G))` when every
  set outside the part `Z` has `s_D ≥ 0`) follows at once. The node's proof splits at `Z` by
  `lem:separated-partition-value` and inducts on the bodies. The new chapter uses the identity
  (section 6). *Unchecked*: whether the Lean proof shortens. *For REBUILD*: the identity as the
  node's proof, if the PI wants it. **The PI agreed, 2026-11-18** (§5.17).

From 45b's slice 7 (`notes/pencil-read/rebuild/slice7-short-long-contract.md`, findings 1, 2, 4, 5
and 12; each not yet seen by the PI):
- **S7.** The cycle, long-chain and four-body chain steps at `d = 3` are the `m = 1` cases of their
  every-dimension forms, with the same hypotheses (compiled; witness banked in
  `notes/pencil-read/rebuild/`). Priced in slice 8: about 960 Lean lines net, 1270 if the helper
  nodes' pins go too.
- **S8.** The three-body chain step holds at `d = 3` by stars-three alone, as `κ ≤ 3` gives `d + κ ≤ 6`
  (compiled; banked). So its range could be `3 ≤ d ≤ 6`, and the pairing argument becomes a second proof.
  Priced in slice 8: ten Lean lines to widen the range in place; with S7, about 1750 to 2270 lines
  go, as the shared `d = 3` factoring goes with both; what it loses is the formalized pairing proof.
- **S9.** The perfect pairing paragraph of `sec:pencil-d-short` and the first sentences of parts (2) and (3)
  of `lem:pencil-d-two-stars` are used by no proof, and their two pins are dead (read).
- **S10.** "The edges are distinct" in `lem:pencil-d-polygon-collapse` follows from the independence of
  their joins; its pin is dead (read).
- **S11.** The pin of `thm:pencil-lifted-contract-additive` asks connectivity and degree at least two
  beside two-edge-connectivity, which implies both at two or more bodies (read; the Lean change unchecked).

From 45b's slice 8 (`notes/pencil-read/rebuild/slice8-s2-duplications.md`; each not yet seen by the
PI). S2 itself: the range `4 ≤ d ≤ 6` costs nothing in the three lemmas, so a `d = 4` statement
saves nothing (checked against the Lean; finding 1).
- **S12.** `lem:pencil-d-planes-meet`'s equality is used only as `≤`; so stated, about 44 Lean lines
  and the hypothesis `a ≠ b` go (compiled). Recommendation: keep the equality.
- **S13.** Two `d = 3` flat corollaries are one-line cases of the every-dimension ones, about 15 lines
  (compiled; lead 3).
- **S14.** `Graph.hasLiftedRank_of_exists` is `Graph.hasLiftedRankGrade_of_exists` at `m = 1`, about 75
  lines, the theorem moving after `Grade/Witness.lean` (compiled; lead 5).
- **S15.** The `d = 3` collineation and scale-and-shift lemmas are the grade ones at `k = 2` and
  `m = 1`, about 10 lines each (compiled).
- **S16.** Three dead pins: `Graph.HasLiftedRank.of_closedEar` (`thm:pencil-lifted-closed-ear`) and
  the transport half of `lem:pencil-d-lift-realization` (blueprint-deps).

From 45b's slice 9 (`notes/pencil-read/rebuild/slice9-node-table.md`; not yet seen by the PI). Its
six questions are proposals for RESTRUCTURE's blueprint; Q1 and Q2 are S7 and S8 put as a policy.
- **S17.** Dead pins across the three chapters: 27 environments carry 44 (of 437), nine have no
  live pin, among them all five pins of `lem:pencil-d-condition-linear` and of
  `lem:pencil-flat-split` (blueprint-deps). The table keeps three of the nine as exposition (its Q5).

**Adjudicated by the PI at 45b's close, 2026-11-18** (§1; what follows from each, §9.1): S7, S8,
S13, S14 and S15 adopted, with their Lean; S9 in part (the `⋀^{d−1}` paragraphs and the injectivity
go, the description of the annihilator stays, the radical bound becomes its own lemma); S10 (the
separate argument and its Lean go, "distinct" stays as a consequence); S11 (the node restated, the
Lean if the edit is contained); S12 not adopted, the equality stays; S16 in part
(`thm:pencil-lifted-closed-ear` and its Lean go, the transport half of
`lem:pencil-d-lift-realization` stays, marked as unused); S17 as the table proposes.

From MERGE (45c; `notes/Phase45c.md`; each not yet seen by the PI, for RESTRUCTURE's first stop):
- **S18.** The standing hypotheses are built from simplicity and two-edge-connectivity inline at
  four places: the two contraction theorems since item 15, `Graph.HasLiftedRankGrade.of_twoEdgeConnected`
  and the proof in `Grade/Generic.lean`. One lemma would package them (the open entry of
  `notes/FRICTION.md`, which names it). About five lines at each site (read; not compiled). Landed in 45d (item 3); the FRICTION entry is
  resolved.
- **S19.** The two contraction corollaries (`cor:pencil-lifted-contract-rigid`,
  `cor:pencil-d-contract-rigid`) still ask the standing hypotheses beside two-edge-connectivity,
  which the theorem they call no longer does (read; the Lean change unchecked). Landed in 45d
  (item 3): they take `G.Simple`; the proofs used it alone.

From RESTRUCTURE's first stop (45d), each adjudicated by the PI on 2026-12-02
(`notes/pencil-read/exemplar-rounds.md`, the fifth round):
- **S20.** The second statement of `lem:pencil-d-cut-reposition`, the move for points and planes
  at `d = 3`, pinned two declarations that nothing called; the first statement, read at `d = 3`
  for points and planes, is the overview's move. Adopted: the statement, its two pins and the Lean
  are gone.
- **S21.** The parallel-edges lemma (`lem:pencil-d-nonsimple-case`) assumed the property at every
  loopless multigraph with fewer bodies and used it at the contraction alone; and its rank
  followed the block-triangular count of KT eqs. (6.3) to (6.5), where the overview's argument by
  motions is eight lines and gives equality. Adopted, the Lean with the prose: 45d's item 17.

From RESTRUCTURE's item 5 (45d, the realizations chapter, 2026-12-03; each not yet seen by the
PI, for item 21's stop):
- **S22.** The `d = 3` biconditional on a hinge in two pencils, `exists_extensor_two_pencils_iff`
  (`Pencil/Statement.lean`), is part (2) of `lem:pencil-d-two-pencil-extension` at `d = 3` with
  `Π = p^⊥` (`exists_extensor_two_pencils_iff_grade`), proved a second time by a dimension count
  in `K⁴`. It has no caller, and it and the every-dimension part (2) are outside every main
  result's closure. Its forward half, `exists_extensor_two_pencils` (about 85 lines with its
  docstring), is called by the witnesses of `Nonvacuity.lean` and `Pair.lean`. It would follow
  from the every-dimension biconditional where the normal of `u` is nonzero, which the `d = 3`
  statement does not assume. The half the proofs use,
  `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`, stays. Read, not compiled:
  whether a derivation shortens the file is unchecked. *Corrected 2026-12-03 (item 11, from the
  audit `notes/pencil-read/realizations-lean-audit.md`)*: the forward half was the pin of
  `lem:two-pencil-extension`, and item 5's merge left it pinned by no node, which its commit
  message did not report. It is pinned again, on `lem:pencil-d-two-pencil-extension` (decision 1:
  both pins on one node). And "proved a second time" is exact only of the mathematics: the Lean
  has one proof of the `d = 3` statement and one of the general part (2), and derives neither from
  the other; the node's note now says so. Tried in work log item 24 (2026-12-08) and landed: the
  forward half is derived, with the normal of `u` nonzero in place of the point, and moved with
  the biconditional to `Grade/TwoPencil.lean`; its proof went from 60 lines to 10. Since work log
  item 34 (2026-12-17), part (2) with its clause at `d = 3` is `lem:pencil-d-two-pencil-hinges`,
  and the forward half is unpinned (principle D).
- **S23.** `exists_coplanarPanelRealization_cycle` (`Pencil/Statement.lean`, six lines) has
  neither a caller nor a node since item 5 dropped `lem:cycle-coplanar-realization` (the table's
  fate). Decision 5 (a) of §9.1 deletes such Lean; item 5 left it, as the work log has a dropped
  node's Lean stay. Checked by a search of the Lean tree. Deleted in work log item 23 (2026-12-08).

From item 11's merge of the reads of the realizations chapter (45d, 2026-12-03;
`notes/pencil-read/realizations.md`, P3; not yet seen by the PI, for item 21's stop):
- **S24.** The polarity lemma (`lem:pencil-self-dual`) is proved, in the text and in the Lean, by
  factoring an extensor and its image (`extensorInPanel_screwComplementIso_of_extensorThroughPoint`
  and its twin, `Pencil/Statement.lean`, about 70 lines with their docstrings, each with a zero case). The chapter's
  polar form gives it in two lines for a hinge as a subspace `A`: `Kp_v ⊆ A ⊆ n_v^⊥` exactly when
  `Kn_v ⊆ A^⊥ ⊆ p_v^⊥`, and `*` takes the extensor of a line to that of its polar. By principle D
  the simpler argument wins unless there is a reason. The reason there may be: "lies in the panel"
  and "passes through" are defined on extensors by a factorization, zero included, and both
  transport lemmas are stated for every extensor. Read, not compiled: whether the Lean shortens is
  unchecked. Tried in work log item 25 (2026-12-08), by the PI's test, and landed: stated for
  `C ≠ 0`, with the shared step a lemma of its own, the three lemmas went from 97 lines to 75.

From item 11's merge of the reads of the reduction chapter (45d, 2026-12-03;
`notes/pencil-read/reduction.md`, P3; not yet seen by the PI, for item 21's stop):
- **S25.** The note after `lem:pencil-d-base-case` records two places where the Lean argues
  longer than the text, and gives no reason. With one edge the text counts motions
  (`dim Z = D + 1`); the Lean bounds the rank below by the `D − 1` independent rows of an edge
  (`lem:edge-rows-independent`) and above by the deficiency rank
  (`lem:relative-deficiency-rank-bound`), through `finrank_span_rigidityRows_of_single_edge`
  (`AlgebraicInduction/GenericityDevice.lean`). With `m ≥ 2` edges the text takes the deficiency
  from the partition into singletons (value `D − (D − 1)m < 0`); the Lean takes it from two of the
  edges (`Graph.isKDof_zero_of_vertexSet_eq_pair`, `lem:two-vertex-zero-dof`), further edges not
  raising it. By principle D the simpler argument wins unless there is a reason. One there may be
  at one edge: the lemma used has another caller (`Grade/LiftSmall.lean`). None was seen at two
  edges. The note is principle D's pattern of a note in prose (item 15), so a change of it changes
  the pattern. Read, not compiled: whether the Lean shortens is unchecked.

From item 21's stop (45d, 2026-12-08; the PI's words in
`notes/pencil-read/item21-for-the-pi.md`). S22: a trial (work log item 24), passed 2026-12-08. S23: deleted
(item 23). S24: the text's proof shortened (item 26), and a trial for the Lean (item 25). S25:
the Lean kept, with its reason in the note (item 28). The incidence lemma of item 19: adopted
(item 22). New at the stop:
- **S26.** `lem:deficiency-singleton-bound` (`Induction/SparseDeficiency.lean`:
  `partitionDef_le_partitionDef_id` and `partitionDef_add_partitionDef_induce_id_le`, 30 and 23
  lines, their first nine shared). The text proves `def(P) = s(V(G)) − Σ s(Y)` over the parts,
  in eight lines; the Lean splits off one part (`partitionDef_split_of_sides`) and inducts on
  the number of bodies, as a partition is a labelling `f : α → α`, with no family of parts to
  sum over. Read, not compiled. The PI: a trial, with the reusable lemmas that the text's
  argument lacks landed first (item 29). Tried and landed 2026-12-08: the identity is a sum
  over the labels on `V(G)`, and the two theorems follow from it in 18 lines, 31 with the
  identity. It lacked a count of a finite set by the fibres of a map (the mirror, 8 lines) and
  a count of the edges across a labeling by the parts of a coarser one
  (`Molecular/Deficiency.lean`, 29 lines). That the second is not counted is item 29's reading
  of the PI's test; counted, the result is 60 lines (the work log's *Blockers*).

Phase 44 left two candidates on record, not this phase's findings: the `x0` in names and
labels (D3 now covers the names) and the six duplications between `MainComponent/` and `Grade/`
(`notes/pencil-scenes/simplify-ii.md`), which REBUILD's open should weigh. Slice 8 verified or
refuted each of the seven leads there (its report's table): 1, 3 and 5 hold, 2 was done in Phase
44, 4 holds in part, 6 and 7 do not.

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

## 8. GROUNDWORK (45b): the plan and the rename table

Written at 45b's open, 2026-11-18. The work log and the slices are `notes/Phase45b.md`.

### 8.1 The packages, as put to the PI

- **A. Renames** (chosen). "The coined names out of the Lean and the labels: X0Attains,
  X0AttainsGrade, IsX0Graph, X0Reduces, X0Below, IsMainPicture, PencilHub, the conditioned pair,
  and the 44 `x0` labels with their ~500 references. About 52 Lean files; no proof changes. File,
  directory and section-label names (MainComponent/, sec:main-component-*) wait for the
  restructure." The approved table (§8.2) keeps `PencilHub`.
- **B. Items you already agreed** (chosen). §5.17's items 2, 3, 5, 6, 8 and 9.
- **C. Inventory for the restructure** (chosen). "Read-only work whose output is what you scope
  the next sub-phase from: the long proofs of sec:pencil-d-short and -long read whole; the
  contraction told with points checked against sec:main-component-contract; the S2 check at
  d = 4; the seven duplication leads between MainComponent/ and Grade/ verified; and a
  node-by-node table of the three chapters (keep, merge with its d = 3 or every-d twin, move,
  drop as plumbing)."
- **D. Merge the Lean duplications** (not chosen). The leads are verified in C and the list goes
  to the PI at 45b's close.

### 8.2 The rename table (approved by the PI, 2026-11-18)

The rule: a Lean name takes the new chapter's word where the chapter has one, and a short
descriptive name where the chapter writes the notion out. Counts are of declarations in
`Molecular/Molecule/Pencil/` at the open, by `grep` on declaration heads; each line carries its
dependent lemma names with it (`x0Attains_of_exists` → `hasLiftedRank_of_exists`).

| Now | New | What it says | Declarations |
|---|---|---|---|
| `Graph.X0Attains` | `Graph.HasLiftedRank` | the general lifted picture of `G` has the deficiency rank | about 30 |
| `Graph.X0AttainsGrade` | `Graph.HasLiftedRankGrade` | the same with `m` heights | about 20 |
| `LiftAttains` | `HasNondegLiftRank` | a general lift of a general nondegenerate realization has the deficiency rank | 14 |
| `Graph.IsX0Graph` | `Graph.SimpleConnectedTwoLeDegree` | simple, connected, every degree at least two (its three fields) | about 40 |
| `Graph.X0Reduces` | `Graph.StepApplies` | the table of cases: some step of the induction applies | about 12 |
| `Graph.X0Below` | `Graph.FewerBodies` | satisfies the hypotheses and has fewer bodies | 4 |
| `Graph.IsMainPicture` | `Graph.IsMinLiftingPicture` | admissible, with `dim L(q)` least | 7 |
| `HasGenericPencilRealization`, `HasGradedGenericPencilRealization` | `HasNondegPencilRealization`, `HasGradedNondegPencilRealization` | a nondegenerate realization at the deficiency rank | 5 |
| `PencilPair`, `Graph.graded_pencil_conditioned_pair` | `PencilClaims`, `Graph.graded_pencil_claims` | claims (b) and (c) together | 3, and two witnesses in `Nonvacuity.lean` |

**Kept, on purpose.** `PencilNondegFeasible` (a nondegenerate realization exists, with no rank;
it keeps its name so that it is not confused with `HasNondegPencilRealization`). `PencilHub`,
`closedHubNbhd` and the hub lemmas (37): the prose writes "a body of degree at least three", the
Lean needs a short predicate, and the name is not in the text. The "core" names (14), the ear
names (212; `IsOpenEar` is the usual ear) and the "Config" names (64): none appears in the
rebuilt prose. File and directory names and the `sec:main-component-*` labels: RESTRUCTURE's.

**Labels.**
- `pencil-x0-` → `pencil-lifted-` across the 44 labels that carry it, except those read by
  meaning: `def:pencil-x0-attains` → `def:pencil-lifted-rank`, `def:pencil-d-x0-attains` →
  `def:pencil-d-lifted-rank`, `def:pencil-x0-standing` → `def:pencil-lifted-hypotheses`,
  `def:pencil-x0-reduces` → `def:pencil-step-applies`, `thm:pencil-x0-reduction-attains` →
  `thm:pencil-step-induction` (both nodes dropped at item 11, 2026-12-22).
- `-attains` → `-lifted-rank` in the other labels (`cor:pencil-flat-attains`,
  `cor:pencil-d-flat-attains`, the `lem:pencil-d-x0-attains-*`); `def:pencil-d-lift-attains` →
  `def:pencil-d-nondeg-lift-rank`.
- `def:pencil-conditioned-pair` → `def:pencil-claims`, and its formalization note and
  `cor:pencil-d-conditioned-pair` likewise; `def:pencil-generic-motive` →
  `def:pencil-nondeg-realization`; `def:pencil-distinct-motive` and its `-d-` form →
  `…-distinct-realization`; `def:pencil-main-picture` → `def:pencil-min-lifting-picture`.
- The slice that renames the labels checks every new label against the existing ones first, and
  writes the full old-to-new list into its script. A collision goes to the PI.

## 9. The rest of the rebuild: MERGE and RESTRUCTURE (settled at 45b's close, 2026-11-18)

The PI's words are §1. This section says what each decision was and what follows from it. The
inputs are 45b's three reports in `notes/pencil-read/rebuild/` (slices 7, 8, 9); "the table" is
slice 9's node table, whose fates read with Q1 to Q4 answered yes, except where 9.1 says otherwise.

### 9.1 The ten decisions

1. **Q1, a `d = 3` result told as its every-dimension node's case: yes, in three parts.** The
   blueprint: all 27 rows merge. The Lean: only the group with compiled witnesses (S7, S13, S14,
   S15), each pinned `d = 3` name kept as a derivation. The sixteen rows compared by statement
   only: both pins on one node, with a note where the `d = 3` Lean is a separate proof; no
   derivation is priced or owed.
2. **Q2, the three-body step: yes, one argument.** `thm:pencil-d-open-ear-three` is stated for
   `3 ≤ d ≤ 6` (ten Lean lines) and the `d = 3` step merges into it; the proof by the pairing of
   lines and its Lean go. The new chapter's section 6 tells the step by the radical argument (a
   nonzero form killing the span has both end panels in its radical); its section 9 says in a few
   sentences that the pairing proof existed and what its idea was, with a link to the last commit
   that formalized it, as for the earlier proof of claim (c). What the PI asked and was told: the
   case analysis calls the step at `d = 3` and `d = 4` only; the bound `d + κ ≤ 6` is where two
   planes, which span at most six dimensions, meet a radical of codimension at least two; the
   bound is sharp for the lemma, and whether the step holds from `d = 7` on is not settled; the
   `d = 3` proof does not generalize as it stands, since the two stars are a hyperplane only at
   `d = 3`. Figures for this part: a later phase (9.4).
3. **Q3, plumbing out of the blueprint: yes, the 25 rows as listed.** The declarations stay,
   unpinned (but see 5). One sentence on `PencilClaims` in the Lean note under the theorem; one
   merged note on the ambient sets of bodies and labels.
4. **Q4, the moves: yes, all 18.** Ten partition lemmas and the note go to a new closing
   subsection of `deficiency.tex`; the one- and two-body chain lemmas get their own subsection
   there, opening with a sentence that names the steps that use them. By
   `slice10_move_deps.py` (output `slice10-move-deps.txt`; a scan of the TeX, to be re-checked with
   `blueprint-deps.py` at each move) three depend on later chapters:
   `lem:pencil-contraction-deficiency` and `lem:deficiency-additive-core` go to
   `molecular-induction.tex`, beside `lem:contract-deficiency-conservation`;
   `lem:deficiency-merge-rigid` follows `lem:partitionDef-merge` (to `jacobs.tex`, or that lemma
   moves with it), and stays in the pencil chapters if neither is clean. The other five rows as the
   table has them.
5. **Q5, dead pins and dead Lean.** (a) Lean left with neither a caller nor a node is deleted: the
   `d = 3` helpers that 1 and 2 orphan (about 520 lines) and `thm:pencil-lifted-closed-ear`'s 109.
   The exception: `lem:pencil-chain-span-certificates` **stays, with its Lean**, as the `d = 3`
   polygons, which the new chapter argues by hand and which hold over every field (the table has
   it dropped under Q1). (b) The three exposition nodes with dead pins stay: the flat split, the
   lifting lemma in dimension `d`, the `K_{2,3}` obstruction. (c) S9: the paragraph on the pairing
   with `⋀^{d−1}` and the closing paragraph of the proof go, and so does the first sentence of
   part (3) with `dualMap_exteriorPower_map_mkQ_injective`; the first sentence of part (2) stays
   with its Lean (a form killing both stars depends only on the projection from the line); the
   radical bound becomes its own lemma. S10: the statement keeps "distinct" as a consequence of
   the independent joins; the separate argument and `polygonCollapseEdge_injective` go. S16: the
   transport half of `lem:pencil-d-lift-realization` stays, with its Lean, marked in the node as
   used by no later proof.
6. **Q6 and the small ones: as recommended.** Two new nodes, no Lean change: the differences
   `h_b − h_a` as a definition before glued ends and planes meet; the step both short-chain
   theorems share (`Graph.HasLiftedRankGrade.of_openEar_splitOff_of_base`). S11: the contraction
   theorem's node drops connectivity and degree two; the Lean drops them if a builder finds the
   edit contained, and otherwise the node says so. S12: the equality of planes-meet stays. Leads 1,
   4, 6 and 7 of `simplify-ii.md`: no merge; each `d = 3` map of lead 1 gets a docstring line
   naming its twin.
7. **Labels: one table at RESTRUCTURE's end,** approved by the PI and applied by a committed
   script, as in 45b's slice 2: the labels 45b's rule left reading badly, the `-d-` infix (105
   labels) where the twin is gone, and the `sec:main-component-*` labels with the file and
   directory names. Until then no label is renamed.
8. **The items of §5.17 that 45b left.** Item 1: the rebuilt chapters use the new chapter's
   symbols as `pencil-theorem.tex` uses them (§5.1's list of dropped symbols is corrected there);
   in dimension `d`, its section 8's, with the change of reading said once. Item 7: why
   `d + κ ≤ 6`, in three sentences where the bound first appears (section 6's rewritten paragraph
   and the stars-three node), with what is not known. Item 10: each rebuilt chapter opens with two
   or three sentences naming the section of the new chapter it supports and what it adds.
9. **The open questions of §7 (item 11).** All five to `notes/IdeaBacklog.md`. The third, which
   graphs have a nondegenerate pencil realization, is queued as a research phase (9.4). The third,
   fourth and fifth get a short paragraph of open questions in the new chapter's section 9, written
   in RESTRUCTURE; the first two stay out of the blueprint.
10. **The scope and split: 9.2 to 9.4.**

### 9.2 MERGE (45c, closed 2026-11-18; work log `notes/Phase45c.md`)

The Lean changes of decisions 1, 2, 5 and 6, made without the PI in seventeen commits, each merge
transcribed from a compiled witness banked beside slice 8's report. None needed more than its
witness.

- **Derivations, under their old names, statements and pins**: S7 (`Graph.HasLiftedRank.of_cycle`,
  `.of_openEar`, `.of_openEar_four`), S8 (`Grade/ShortThree.lean` at `1 ≤ m ≤ 4`, then
  `.of_openEar_three`), S13, S14 and S15 (the two flat corollaries,
  `Graph.hasLiftedRank_of_exists`, the collineation and scale-and-shift lemmas).
- **Deleted**, 48 declarations: the helpers those derivations orphaned, the pairing proof of the
  three-body step, the closed-ear step, and the two of S9 and S10. Kept, as decision 5 has them:
  the four polygon certificates and what they use, the three exposition nodes with their Lean, the
  transport half of `lem:pencil-d-lift-realization`.
- **S11 was contained**: both contraction theorems take simplicity and two-edge-connectivity. Lead
  1's three docstring lines landed.
- **Measured**: 2,866 Lean lines deleted and 374 added across 27 files, 2,492 net, against slice
  8's estimate of about 2,270 for S7 and S8 and the open's 2,248 lines of declarations with the
  polygons kept. The 21 main results print the same axioms as at Phase 44's close.
- The blueprint moved the least that kept the gates green; what that left is the list of 9.3.

### 9.3 RESTRUCTURE (45d, opened 2026-11-18; work log `notes/Phase45d.md`)

- **Five detail chapters replace the three**, in the order of the new chapter's sections, each
  named for what it supports: pencil realizations (sections 1 to 3); lifting pictures (section 4
  and section 8's embedding); the reduction (section 5); the induction on lifted pictures
  (section 6; it may split into the steps and the case analysis if it runs long); nondegenerate
  realizations (section 7 and section 8's lifts). The table's "one development" is the outline.
- **One chapter per slice**, the reduction first. Slice 9 compared most twins by statement, so
  each merge starts by reading both proofs; a pair that is not a case stays two nodes and is
  reported to the PI.
- With them: the moves of decision 4, the two new nodes, the new chapter's edits (section 6's
  three-body paragraph, section 8's sentence on the range, section 9's additions, citations
  re-aimed at the merged nodes), and cold reads of what is new prose.
- **What MERGE left** (checked against the tree at 45c's close; `notes/Phase45c.md` *Hand-off*
  has each with its place):
  - Four node pairs whose `d = 3` proof tells an argument the Lean no longer runs: the flat
    corollaries, the one-witness lemma, the collineation and the scale-and-shift lemmas.
  - Four chain-step nodes at `d = 3` whose proof is one sentence, to merge into their
    every-dimension nodes. `MainComponent/Chain.lean` and `MainComponent/Short.lean` hold one
    declaration each; `MainComponent/Lines.lean` keeps the pairing (gone 2026-12-21), the tetrahedron and the
    insertion at two interior bodies (459 lines), and is not one of the nearly empty files.
  - Of decision 5 (c): the radical bound as its own lemma, and the mark on
    `lem:pencil-d-lift-realization`.
  - Sentences that tell the old proofs: the introduction of `sec:pencil-d-short` ("one pairing of
    lines decides"); the new chapter's section 6 on three or four interior bodies, which lost one
    `\cref`; the lead-in before `lem:pencil-insertion`; the two mentions of `4 ≤ d ≤ 6` (the
    proof of `thm:pencil-d-coverage`, the new chapter's section 8, which also calls the `d = 3`
    argument different).
  - Item 7 of decision 8 has more to restore: the proof of `thm:pencil-d-open-ear-three` lost
    its sentences on `d = 7` and on the coverage calling the step only at `d = 4`.
  - Six nodes are gone and two changed their pins: the node table of slice 9 is read with them.
  - S18 and S19 of §6 go to the PI at the first stop.
- **Two stops with the PI**: after the first rebuilt chapter, read as the exemplar for the rest;
  and the close, with the cold reads and the table of decision 7.
- **Changed by the PI on 2026-12-03** (`notes/Phase45d.md` *Decisions*, with the question as it
  was put). A third, short stop: the PI reads the realizations chapter before the three long
  chapters are written. Those three (lifting pictures, the induction, nondegenerate
  realizations) land in several commits each: an opening commit, by one hand, with the
  chapter's opening and each subsection's first paragraph, then one commit to a group of
  subsections. And each chapter is read at its completion, the whole chapter (the PI,
  2026-12-02) and by two readers: the cold reader of §4, and a second given the exemplar and the
  PI's six rounds. The first stop was passed on 2026-12-02.

### 9.4 Queued behind Phase 45, ahead of ORIGAMI

Working codenames, the coordinator's; the PI may rename them.

- **PENCIL-FIGURES.** Figures for the chain steps, drawn against section 6 as RESTRUCTURE leaves
  it. Candidates: the line through `y₁` and `y₃` with the lines through either point; the two end
  panels with the chain's points, meeting in a line at `d = 3`; the first-order move of `y₁` in
  its panel; the projection from that line at `d = 4`.
  *The lifting chapter too* (2026-12-21). The PI, on reading it: "I think a lot of the descriptions
  could benefit from figures, which I guess we're adding later on." Candidates, the coordinator's, in
  the chapter's order: a closed neighbourhood `N[v]` in the picture and its lifted points in the
  plane `Π_v`; the planar framework of a picture, the line of each body with a pin where the lines
  of adjacent bodies meet; the flat lifted picture with a motion normal to its plane; two pictures of
  one graph with lifting spaces of different dimensions; the theta graph of the example, and the
  scene `S_G`. The overview has eleven figures, of which `fig:pencil-lifted-picture` and
  `fig:pencil-theta-fold` are the nearest, and the later chapters have none. The PI settles the
  scope at the open, the other rebuilt chapters included or not.
  The two readers of item 11 (2026-12-21; `notes/pencil-read/lifting-reader-a.md` §8, `-b.md` §7):
  - both: a picture of a small graph beside its planar framework, a line for each body, a pin for each
    edge, at `lem:pencil-lifting-planes-motions`;
  - both: why the one lifted picture is over a regular picture: the pictures as a base, `L(q)` over each,
    a section through one height, and a picture where `dim L(q)` jumps, `K_{2,3}` say, at
    `lem:pencil-d-lifted-one-witness`;
  - both: the polar at `d = 3`: the panels through fixed lines of the plane `ζ = 0`, vertical at zero
    heights and turned about these lines at others, in "Dimension three";
  - both: the ranks as bars, the planar, the flat and the deficiency rank with the two gaps, for the theta
    graph (B), and for the seven-cycle at `d = 3` and `4` (B);
  - A: a diagram of the maps between the motions, `F(q)` and `L(q)`, with the kernel of `⋀²φ` and the
    dimensions, at `lem:pencil-flat-split`;
  - A: the two families of `K_{2,3}` side by side, at `rem:pencil-parameter-count`.
  *The two induction chapters*, by their readers (2026-12-22; `induction-reader-a.md` §8, `-b.md` §7), in
  the order of importance on which both agree at the top:
  - both: two interior bodies at `d = 3`, the planes `Π_a` and `Π_b` meeting in a line through `y`, the
    direction `u` on it, `p_a` and `p_b` off it, and the new points `y_1`, `y_2`, at
    `lem:pencil-insertion-two` (A could not follow the four cases without drawing it);
  - both: putting `x_2` back, the lines through `y_1` and `y_3` and `x` on one of them, at
    `lem:pencil-d-insertion`;
  - both: one interior body, `h_a` and `h_b` over the picture plane, the line where they agree, and the
    point of `x_1` on it, at `lem:pencil-one-ear-incidence`;
  - both: a long chain on a closed polygon, and a vertex inserted into one; the pieces of a graph, at
    `lem:pencil-d-chain-count`;
  - A: the three cases of `thm:pencil-lifted-theorem-s` as graphs, which `rem:pencil-additive-set-cases`
    now describes; the ends glued, at `lem:pencil-d-glued-ends`; the view of the system `M(t)` from `W`.
  *The chapter on nondegenerate realizations*, by its readers (2026-12-22; `nondegenerate-reader-a.md` §8,
  `-b.md` §7), in the order of importance on which both agree at the top:
  - both: the minimal planar-rigid set `W_0` with `x`, `a`, `b`, the rest `X` and an outside body `y` with two
    neighbours in `X`, and beside it (B) the pendant triangle, at `lem:pencil-d-good-ear`;
  - both: the gluing at a cut edge, the two lines with the four planes through them and the map `g`, at
    `lem:pencil-d-lift-cut-edge`;
  - both: a lift at the body `x`, the line where `π_a` and `π_b` meet with `p_x` on it, and the values
    `φ_a(p_x)` and `φ_b(p_x)`, equal or not, at `lem:pencil-d-lift-ear` or `rem:pencil-d-lift-cycle`;
  - both: the nine-body example, three planes with two bodies on each line where two of them meet, at
    `rem:pencil-lifted-flatness`;
  - B: a small graph for each case of the induction, at its table;
  - A: three lines in three-space with a point on each, at `d = 4`, for `lem:pencil-d-nondegenerate-feasible`; the
    coordinate tetrahedron, for `lem:pencil-generic-steer`; and the picture, the first height, the realization in
    `K^4` and the other heights as a tower, for `lem:pencil-d-lift-no-rigid`.
- **PENCIL-NONDEG.** Which graphs have a nondegenerate pencil realization (§7, the third
  question; the PI: "It seems like a missing piece for the story?"). First step: by exact
  computation on small graphs, whether the two necessary conditions of
  `lem:pencil-feasible-hub-conditions` suffice. *Done for the simple two-edge-connected graphs on
  4 to 10 bodies* (2026-12-22, `notes/scripts/natural/nondeg.py`): all 933 that satisfy them have one.
