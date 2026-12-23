# Phase 45 — PENCIL-READ: design (cross-phase plan)

**Status:** ✓ complete, opened 2026-11-15 and closed 2026-12-22, both with the PI. Sub-lettered, all four closed:
**45a** PAPER (`notes/Phase45a.md`), one new chapter that a rigidity theorist reads start to finish; **45b** GROUNDWORK
(`notes/Phase45b.md`), the mechanical part of the rebuild; **45c** MERGE (`notes/Phase45c.md`), its Lean changes; and
**45d** RESTRUCTURE (`notes/Phase45d.md`), the three detail chapters rebuilt as six. No main result's statement changed.

This file is the record of the plan: the target (§0), the PI's decisions (§1, verbatim), the
diagnosis at the open (§2), the layers by stable code (§3), the test of the result (§4), the
outline and glossary of the new chapter (§5), the simplifications found on the way (§6),
the open questions (§7), the plan of 45b with its rename table (§8) and the rest of the rebuild,
MERGE and RESTRUCTURE (§9). **What is still live is §7 and §9.4**, the plan of PENCIL-FIGURES. PENCIL-NONDEG opened first, on
2026-12-22, as Phase 46, and closed 2026-12-23 (`notes/Phase46.md`): its question is answered, in Lean. PENCIL-FIGURES comes after
PENCIL-STEPS (Phase 47) and LIFT-RANK, by the PI's word of 2026-12-23.
At the close §5.3 to §5.17, §6, §8, §9.2 and §9.3 were shortened to verdicts; their full text is this file at commit
`58934279`. Labels in §5 to §9 are those of their dates (`notes/pencil-read/item12-labels.md` has the last renames).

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

- **PAPER** (45a, closed 2026-11-18; `notes/Phase45a.md`). One new chapter, `chapter/pencil-theorem.tex`, read from
  start to finish, in place of the road map `sec:pencil-roadmap`. Its close cold reads found nothing false (§5.16), and
  the PI settled their structural items at the stop (§5.17).
- **GROUNDWORK** (45b, opened and closed 2026-11-18; `notes/Phase45b.md`). The coined names out of the Lean and the
  labels, the changes the PI agreed at 45a's close, and a read-only inventory of the three chapters (§8). Its close, a
  stop, settled the rest of the rebuild in ten decisions (§9.1).
- **MERGE** (45c, opened and closed 2026-11-18; `notes/Phase45c.md`). The Lean changes the PI approved at 45b's close,
  each with a compiled witness (§9.2).
- **RESTRUCTURE** (45d, 2026-11-18 to 2026-12-22; `notes/Phase45d.md`). The three detail chapters rebuilt as six, in the
  order of PAPER's sections, each result once (§9.3).
- **Queued behind Phase 45, ahead of ORIGAMI** (the PI, §1; ROADMAP's queue): PENCIL-FIGURES and PENCIL-NONDEG (§9.4).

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

Written 2026-11-15 for the PI's stop, and answered there (§7). §5.1 and §5.2 are the conventions and the glossary that
the rebuild followed, with the corrections marked in them; the text as it stands is the chapters'.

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

Nine sections: the theorem in three claims; preliminaries; examples; lifting pictures; the reduction; the induction on
lifted pictures; nondegenerate realizations; every dimension; what is classical and new, and where the details are. The
chapter has them, `sec:pencil-theorem-statement` to `sec:pencil-theorem-sources`, with a tenth on two remarks since 45d.
The outline gave for each its nodes, what is argued in full, its figures (eleven) and the readers' questions it answers.
Where the chapter departs from it: §5.16.

### 5.4 The unchecked entries, checked (a read-only recon, 2026-11-15, after slice 2)

The recon confirmed the outline's entries on the reduction, the cycle, the chains and the theta graph, and corrected
those on claim (c) and on every dimension. Its facts are in the chapter: four rank facts are needed and not two; the
4-cycle in the flat picture of `K₄` has rank 17; the planar input is not circular; additivity is what bounds the kernel
at the end of the contraction's curve. Its lengths for Q3 (§7): the contraction in full is three to four pages, the long
chain about one.

### 5.5 As written: sections 1–3 (45a slice 3, 2026-11-15)

The theorem's node `thm:pencil-realization-theorem` moved to the new chapter, pins and `\uses` unchanged. Q4's record is
commit `d7a3ba86` and its planning note.

### 5.6 As written: section 4 (45a slice 4, 2026-11-15)

In full: the lifting lemma, the flat rank, the lower bound on `dim L(q)`, the fold's rank. Sketched: the upper bound and
the one-witness lemma.

### 5.7 The cold read of sections 1–4 (2026-11-15)

One false statement fixed, with fourteen other findings: `notes/pencil-read/sections-1-4.md`.

### 5.8 As written: section 5 (45a slice 5, first half, 2026-11-15)

The reduction is a restated theorem whose hypothesis is the last case; its four other cases are argued.

### 5.9 As written: section 6, first part (45a slice 5, second half, 2026-11-15)

The scheme of a step, the cut vertex in full, the chain of bridges, and the contraction in outline.

### 5.10 As written: section 6, second part (45a slice 5, completed, 2026-11-15)

The cycle, the closed polygons by hand, the long chain with its proof, the shorter chains sketched, the table of cases.

### 5.11 As written: section 7 (45a slice 6, first commit, 2026-11-16)

Claim (c) at `d = 3`: why (i)–(iii), the parametrization, the induction step by step, `K₂,₃`.

### 5.12 As written: section 8 (45a slice 6, second commit, 2026-11-16)

The theorem in dimension `d` in the panel form, and where the dimension enters each part.

### 5.13 The cold read of sections 5–8 (2026-11-16)

Nothing false; one gap and one missing hypothesis, both fixed: `notes/pencil-read/sections-5-8.md`.

### 5.14 As written: section 9 (45a slice 7, first commit, 2026-11-16)

What is classical and whose, what is new, where each part is proved, and a dictionary of the later chapters' terms.

### 5.15 As done: the road map removed (45a slice 7, second commit, 2026-11-16)

`sec:pencil-roadmap` removed, its references re-aimed, seven of its points absorbed and five dropped on purpose (the
list is in this file at commit `ed265713`).

### 5.16 The close cold reads of the whole chapter (45a slice 8, 2026-11-16)

Two fresh readers found nothing false, and judged that D4's reader can follow the chapter:
`notes/pencil-read/close-reader-a.md`, `close-reader-b.md`, merged in `close.md`. Where the text departs from the
outline: the second necessary condition is argued in section 3; "Rank along an ear" is "Rank along a path"; section 9
names the outer cases of KT's proof of Theorem 5.5, where the road map named Theorem 4.9. **For the PI** were eight
structural items, P1–P8, settled at the stop (§5.17).

### 5.17 The stop with the PI (45a's close, 2026-11-18)

The PI's answers are in §1, verbatim. What was done to `chapter/pencil-theorem.tex` in the close commit:

- **P1**: the proof under the theorem says where the claims are argued, and no more.
- **P2**: formalization and provenance out of the main line; the earlier proof of claim (c) told in section 9, with its
  last formalized commit, `9c68719e`.
- **P3**: Katoh and Tanigawa's cases told once, in section 9.
- **P4**: the sources of scene analysis moved to section 9.
- **P5**: the chapter argues with points throughout; the Lean note says up front that the formalization uses panels.
- **P6**: `lem:deficiency-stable` restated at section 8's embedding step.
- **P7**: the contraction figure redrawn at the theta graph.
- **P8**: symbols renamed where two meanings met in one argument.
- **S5** restated in general (§6); a remark that **lifted pictures lose nothing**; a paragraph on **where the question
  came from**; "stratum" and "strata" allowed by `lint.sh`.

**For REBUILD, the inputs from 45a**, all discharged: 2, 3, 5, 6, 8 and 9 by 45b; 4 by 45b's slice 8 and decision 2 of
§9.1; 1, 7 and 10 by decision 8 there, in 45d; 11 by decision 9.

1. The point names that change between chapters.
2. `lem:block-rank-contract` and `lem:deficiency-cut-vertex` in general (S5).
3. The identity behind `lem:deficiency-singleton-bound` as its proof (S6).
4. Whether three lemmas shorten at `d = 4` alone (S2).
5. A node and a Lean proof for "lifted pictures lose nothing".
6. `lem:deficiency-stable` moves to the deficiency chapter (Q7).
7. Why `d + κ ≤ 6` is the threshold.
8. The outer cases of the proof of KT Theorem 5.5, not Theorem 4.9.
9. `ex:pencil-theta`'s rank of the fold, argued.
10. The rest of the three chapters' introductions.
11. The open mathematical questions of §7.

## 6. Simplifications found on the way

Each entry: what it was, and what became of it. Nothing here is open.

- **S1. `thm:pencil-d-deficiency-two-le-three`**: deleted in 45a (2026-11-15), node and Lean (`Grade/Stable.lean`), as a
  case of the coverage that nothing used. The PI's adjudication, verbatim: "Yes, let's get rid
  of thm:pencil-d-deficiency-two-le-three, assuming there's no expository value or independent
  mathematical interest in keeping it around."
- **S4. `lem:deficiency-stable`, left with no user by S1**: kept, and moved to the deficiency chapter (§7, Q7).
- **S2. The step with three interior bodies, stated for `4 ≤ d ≤ 6` and used at `d = 4`**: a statement at `d = 4` saves
  nothing (45b's slice 8). The range is `3 ≤ d ≤ 6` since S8.
- **S3. The third claim at `d = 3` has a short proof without lifts**: a fact for the text, not a change of the Lean. The
  chapter on claim (c) tells it in "Dimension three".
- **S5. Two rank facts with hypotheses they do not need**, `lem:deficiency-cut-vertex` and `lem:block-rank-contract`:
  agreed by the PI 2026-11-18, stated in general in 45b.
- **S6. A one-line proof of `lem:deficiency-singleton-bound`**, by the identity `def(P) = s(V(G)) − Σ s(Y)`: agreed by the
  PI 2026-11-18, in the text since 45b and in the Lean since S26.

From 45b's slices 7 to 9 (`notes/pencil-read/rebuild/`), **adjudicated by the PI at 45b's close, 2026-11-18** (§1; what
follows from each, §9.1):

- **S7.** The cycle, long-chain and four-body steps at `d = 3` as cases of their every-dimension forms: adopted (45c).
- **S8.** The three-body step for `3 ≤ d ≤ 6` by one argument; the pairing proof goes: adopted (45c).
- **S9.** The perfect pairing paragraph and two sentences of `lem:pencil-d-two-stars`: adopted in part.
- **S10.** "The edges are distinct" in `lem:pencil-d-polygon-collapse`: the separate argument and its Lean go.
- **S11.** The contraction theorem without connectivity and degree two: adopted, with its Lean (45c).
- **S12.** `lem:pencil-d-planes-meet` as an inequality: not adopted, the equality stays.
- **S13, S14, S15.** The `d = 3` flat corollaries, the one-witness theorem, and the collineation and scale-and-shift
  lemmas as cases: adopted (45c).
- **S16.** Three dead pins: `thm:pencil-lifted-closed-ear` goes with its Lean; the transport half of
  `lem:pencil-d-lift-realization` stays (`lem:pencil-lift-transport` today).
- **S17.** The dead pins across the three chapters: as slice 9's table proposed.

From 45c, approved by the PI 2026-12-02 and landed in 45d (item 3):

- **S18.** One lemma that packages the standing hypotheses, `Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected`.
- **S19.** The two contraction corollaries take simplicity alone beside two-edge-connectivity.

From 45d's first stop, adjudicated 2026-12-02 (`notes/pencil-read/exemplar-rounds.md`, the fifth round):

- **S20.** The unused second statement of `lem:pencil-d-cut-reposition`: gone, with its Lean.
- **S21.** The parallel-edges lemma assumes only the contraction, and counts motions: adopted, item 17.

From 45d's items 5 and 11, adjudicated 2026-12-08 (`notes/pencil-read/item21-for-the-pi.md`):

- **S22.** `exists_extensor_two_pencils_iff` from the every-dimension biconditional: tried and landed, item 24. Item 5 had
  left its forward half pinned by no node, against its own account (`notes/pencil-read/realizations-lean-audit.md`).
- **S23.** `exists_coplanarPanelRealization_cycle`: deleted, item 23.
- **S24.** A shorter proof of the polarity lemma: in the text by item 26, in the Lean by item 25 (97 lines to 75).
- **S25.** The base case, longer in the Lean than in the text: kept, with its reason in the note, item 28.
- **S26.** The singleton bound in the Lean by S6's identity: tried and landed, item 29; kept by the PI 2026-12-17.

The `x0` in names and labels went in 45b. Of the seven duplication leads of `notes/pencil-scenes/simplify-ii.md`, 1, 3 and
5 hold, 2 was done in Phase 44, 4 holds in part, 6 and 7 do not (45b's slice 8). **What 45d found on the Lean and did
not change** is listed in `notes/pencil-read/unread-by-the-pi.md`.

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
descriptive name where the chapter writes the notion out. Dependent lemma names follow.

| Before | After |
|---|---|
| `Graph.X0Attains` | `Graph.HasLiftedRank` |
| `Graph.X0AttainsGrade` | `Graph.HasLiftedRankGrade` |
| `LiftAttains` | `HasNondegLiftRank` |
| `Graph.IsX0Graph` | `Graph.SimpleConnectedTwoLeDegree` |
| `Graph.X0Reduces` | `Graph.StepApplies` |
| `Graph.X0Below` | `Graph.FewerBodies` |
| `Graph.IsMainPicture` | `Graph.IsMinLiftingPicture` |
| `HasGenericPencilRealization`, `HasGradedGenericPencilRealization` | `HasNondegPencilRealization`, `HasGradedNondegPencilRealization` |
| `PencilPair`, `Graph.graded_pencil_conditioned_pair` | `PencilClaims`, `Graph.graded_pencil_claims` |

**Kept, on purpose**: `PencilNondegFeasible`, `PencilHub`, `closedHubNbhd`, and the "core", ear and "Config" names.

**Labels**: `pencil-x0-` became `pencil-lifted-` across 44 labels but for those read by meaning, and `-attains` became
`-lifted-rank`. The full old-to-new list is `notes/scripts/labels/rename_pencil_labels.py`; 45d renamed many of them again,
by `rename_pencil_labels_45d.py` beside it.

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

The Lean changes of decisions 1, 2, 5 and 6, in seventeen commits, each transcribed from a compiled witness. The `d = 3`
steps and lemmas of S7, S8 and S13 to S15 are derivations, under their old names; 48 declarations are deleted; S11 was
contained. 2,866 Lean lines deleted and 374 added. The 21 main results printed the axioms of Phase 44's close.

### 9.3 RESTRUCTURE (45d, opened 2026-11-18; work log `notes/Phase45d.md`)

- **The plan**: five detail chapters for the three, in the order of the new chapter's sections, one to a slice, the
  reduction first; each merge starts by reading both proofs. **As done**: six, as the induction has two.
- **What MERGE left** is `notes/Phase45c.md` *Hand-off*, (a) to (g); each is discharged, as
  `notes/pencil-read/item13-rows.md` says.
- **The stops with the PI**: after the first rebuilt chapter (passed 2026-12-02); a third, short one, added by the PI on
  2026-12-03, at the realizations chapter; and the close. The PI's words are §1,
  `notes/pencil-read/exemplar-rounds.md`, `decisions-45d.md` and `item21-for-the-pi.md` there.
- **Changed by the PI on 2026-12-03**: the three long chapters land in several commits each, and each chapter is read
  whole at its completion by two readers, the cold reader of §4 and one given the exemplar and the PI's six rounds.

### 9.4 Queued behind Phase 45, ahead of ORIGAMI

Working codenames, the coordinator's; the PI may rename them.

- **PENCIL-FIGURES.** **Its open takes the PI's comments on the text of Phase 45 that the PI had not read at the
  close**, with two open points and the findings on the Lean that Phase 47 leaves: the list is
  `notes/pencil-read/unread-by-the-pi.md`. Its own subject:
  figures for the chain steps, drawn against section 6 as RESTRUCTURE leaves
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
  4 to 10 bodies* (2026-12-22, `notes/scripts/natural/nondeg.py`): all 933 that satisfy them have one. **Answered the same
  day**: they suffice for every finite multigraph without loops (`notes/PencilNondeg.md`), and the PI opened the
  formalization, ahead of PENCIL-FIGURES, as Phase 46.
