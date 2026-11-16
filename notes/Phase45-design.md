# Phase 45 — PENCIL-READ: design (cross-phase plan)

**Status:** in progress, opened 2026-11-15 with the PI. Sub-lettered. **45a** PAPER
(`notes/Phase45a.md`) is open: one new chapter that a rigidity theorist reads start to finish.
**REBUILD**, the three detail chapters rebuilt against it, is not open; it is re-scoped with the PI
once PAPER has been read. No main result's statement changes.

This file is the phase's entry point: the target (§0), the PI's decisions (§1, verbatim), the
diagnosis at the open (§2), the layers by stable code (§3), the test of the result (§4), the
provisional outline of the new chapter (§5), the simplifications found on the way (§6) and the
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
  dimension, what is classical and what is new, and a guide to the detail chapters. It replaces the
  road map `sec:pencil-roadmap`, whose content it absorbs or drops. Slices in the work log.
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

## 5. The new chapter: provisional outline

Provisional: written at the open from one read. Slice 2 of 45a replaces it with an outline checked
against the three chapters whole, and takes it to the PI.

1. **The theorem.** Body-hinge frameworks in 3-space and the rank count; hinges coplanar at each
   body (panel-hinge frameworks, Katoh and Tanigawa's theorem) and hinges concurrent at each body
   (molecular frameworks), exchanged by the polarity; a pencil asks both. The theorem in three
   lettered claims, with no coined predicate. What it implies. A figure of a pencil.
2. **Preliminaries.** The deficiency and the rank it predicts, hinges as lines and their extensors,
   the rank of a realization. Stated, with citations to the earlier chapters and to the sources.
3. **Examples.** Two bodies and two edges; the triangle; `K₄`; `K₂,₃`. The two cross-incidences an
   edge asks of its ends, and why edges cannot be added to a realization of a minimal subgraph (the
   4-cycle in `K₄`). Figures.
4. **Lifting pictures.** A picture in the plane, heights, the closed neighbourhoods coplanar, the
   lifting space; the sources in scene analysis. A worked example. The flat configuration, its rank,
   the dimension of the lifting space, and the gap between the two deficiencies that the heights
   must recover.
5. **The reduction.** Loops, at most two bodies, a cut edge, parallel edges; what is left is a
   simple two-edge-connected graph.
6. **The induction on lifted pictures.** One configuration suffices. The steps, each with a figure:
   a cut vertex, equal deficiencies, a cycle, the contraction of a rigid set, the ears. Why some
   step always applies. Two or three steps argued in full, the others sketched with pointers.
7. **Nondegenerate realizations.** Why they need an argument of their own (`K₂,₃`), and its shape.
8. **Every dimension.** What changes: several heights, longer chains, the lift.
9. **Classical and new; where the details are.** Phase 44's account, shortened, and a table from
   each step to its section of the detail chapters.

What the baseline adds to this outline, for slice 2 to place: one convention for point, panel and
normal, fixed in section 2 and kept (F3); one symbol per object (F4); the statement for simple
graphs in the panel-hinge form, once checked (F5); a paragraph on why pencils, and on what the
third claim is for (F6); where the input from dimension two is proved (F7); how `K₄` is realized
(F9); and a closed proof at `d = 3`, or an exact list of what a `d = 3` reader takes from the
every-dimension chapter (F1). The passages both readers singled out as working (`baseline.md`,
*What worked*) are the chapter's raw material: the lifting paragraph, the theta example, the
scheme of picture, height and count, the table of cases, `K₂,₃`.

Terms the chapter should not need, each to be replaced or defined where it cannot be missed (slice
2 settles the list): conditioned pair, conjunct, attains, target, standing hypotheses, structural
coverage, pencil hub, main component, additive core, value of a partition.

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
- **S4. Left with no user by S1 (unadjudicated; reported, not deleted).** `lem:deficiency-stable`
  has no `\uses` edge from any node now and one prose `\cref` (in `rem:pencil-d-flat-class`, "as in the proof
  of"); its two pins
  `Graph.Connected.deficiency_eq_of_deficiency_two_add_three_le` and
  `Graph.Connected.deficiency_eq_of_two_add_deficiency_two_le` (`Deficiency/Corank.lean`) have no
  caller but each other (the second calls the first). The other four candidates keep users:
  `lem:pencil-d-x0-attains-of-le`, `-attains-three`, `-attains-distinct` and
  `lem:pencil-d-embed-config-rank` are all used by the coverage's chain and, for two, by
  `main-component.tex` and `pencil.tex`.
- **S2. The ear step with three interior bodies in dimension `d`** is stated for `4 ≤ d ≤ 6`, and
  the coverage uses it only at `d = 4` (reader A, question 8). *Unchecked*: whether the statement
  and its proof shorten at `d = 4` alone. Named in slice 1's report.
- **S3. The third claim at `d = 3`** has a proof of a dozen lines in the remark after
  `thm:pencil-d-generic`, beside the lift machinery of Part C that proves it in every dimension
  (reader B, 15 and §6). Not a simplification of the Lean, by Phase 43's LIFT3; a fact about what
  the new chapter should show. Named in slice 1's report.

Phase 44 left two candidates on record, not this phase's findings: the `x0` in names and
labels (D3 now covers the names) and the six duplications between `MainComponent/` and `Grade/`
(`notes/pencil-scenes/simplify-ii.md`), which REBUILD's open should weigh.

## 7. Open questions

- **Where the nodes live.** A new chapter that restates theorems would duplicate labels and pins.
  Default for slice 2 to confirm: the main theorem's node moves to the new chapter; its other
  statements are prose that points at the nodes of the detail chapters.
- **Figures: settled by slice 1's spike.** A figure is a TikZ file in `blueprint/src/figures/`,
  built by `build.sh` there to a PDF for print and an SVG for the web, all three committed
  (`blueprint/RENDERING.md` *Figures*). The first, `fig:pencil`, is in `pencil.tex`.
- **Which form of the statement leads** (F5): distinct points at adjacent bodies, as `pencil.tex`
  has it, or distinct panels, as a panel-hinge reader expects and `pencil-d.tex` has it. Slice 2
  proposes; the PI decides with the outline.
- **The cold readers read stripped source, not rendered pages.** Good enough for the baseline;
  whether the reads of the new chapter should use the PDF is slice 4's to decide.
- **How much of the proof the chapter argues in full.** Slice 2 proposes which steps; the PI
  decides with the outline.
