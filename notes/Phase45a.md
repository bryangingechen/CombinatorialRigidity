# Phase 45a — PAPER: the pencil theorem in one readable chapter (work log)

**Status:** in progress, opened 2026-11-15 with the PI, the first sub-phase of Phase 45
(PENCIL-READ). Slices 1–7 of 8 have landed, and so has slice 8's first commit: two cold reads
of the whole chapter, their findings fixed or recorded. Next: the stop with the PI, which closes
45a; the ROADMAP row flips only after the PI answers. Plan, the PI's words and the outline: `notes/Phase45-design.md`.

## Current state

**Next concrete step: the stop with the PI (Hand-off). Not a commit by a builder.**
Slice 8's first commit banked the two close cold reads (`notes/pencil-read/close-reader-a.md`,
`-b.md`) and their merge (`close.md`). Neither reader found anything false. The chain with two
interior bodies, which neither could reconstruct, was a sketch that dropped the source's argument,
not a gap in the source; the text now gives it (`close.md` M1, design doc §5.16).
`blueprint/src/chapter/pencil-theorem.tex` (`sec:pencil-theorem`, before `pencil.tex`) has nine
sections. Slice 3 landed the theorem, the preliminaries and the examples, with
`thm:pencil-realization-theorem` moved there, pins and `\uses` unchanged (design doc §5.5). Slice 4
landed lifting pictures, `sec:pencil-theorem-lifting`, with two figures, and the coordinator's three
corrections to sections 1–3 (§5.6). A cold read of sections 1–4 found one false statement, fixed
with fourteen other findings, and seven recorded for later slices or the PI
(`notes/pencil-read/sections-1-4.md`; §5.7). Slice 5's first half landed the reduction,
`sec:pencil-theorem-reduction`, with `fig:pencil-reduction-cases` (§5.8). Outline 6,
`sec:pencil-theorem-induction`, landed in two parts with three figures: the scheme, the cut vertex
and the contraction (§5.9); then the cycle, the closed polygons argued by hand, the long chain in
full, the shorter chains sketched, the table of cases, the last case, the theta graph and Katoh
and Tanigawa's cases (§5.10). Slice 6's first commit landed outline 7,
`sec:pencil-theorem-nondegenerate`: why (i)–(iii), the parametrization, and claim (c)'s induction
at `d = 3` step by step, with `K₂,₃` (§5.11). Its second landed outline 8,
`sec:pencil-theorem-every-dimension`: the theorem in dimension `d` restated, the deficiency that
stops changing, and where the dimension enters the reduction, the induction on lifted pictures
(the source's three places) and claim (c)'s lifts; and the coordinator's correction to section 7
(§5.12). A cold read of sections 5–8 found nothing false, one gap in a justification and one
claim missing its hypothesis; both are fixed, as are its other findings where the fix is local,
and the symbols and translations across sections are recorded for the PI
(`notes/pencil-read/sections-5-8.md`; §5.13). Slice 7's first commit landed outline 9,
`sec:pencil-theorem-sources`: what is classical and whose, what is new as far as found, a table of
where each part is proved at `d = 3` and in every dimension, and a dictionary of the later
chapters' terms (§5.14). Its second removed the road map `sec:pencil-roadmap`, re-aimed its ten
references and four prose mentions to sections of the new chapter, pointed the three chapters'
introductions and `intro.tex` at it, and absorbed seven of the road map's points into sections
4, 7, 8 and 9, dropping five on purpose (§5.15). No node was added or removed.

## Architectural choices made up front

- **No main result's statement changes, and no Lean proof.** Lean renames wait for REBUILD. A
  simplification seen while writing goes to the design doc's §6 and to the PI at the next stop.
- **The reader is D4's**: a rigidity theorist who has not studied Katoh and Tanigawa's proof or the
  earlier chapters. Dimension three carries the story (D2).
- **The writer does not test its own text.** Cold reads do (design doc §4), by fresh agents given
  the rendered text and the reader's brief only. Their reports are banked in `notes/pencil-read/`.
- **The road map is replaced, not kept beside the new chapter.** `sec:pencil-roadmap` went in
  slice 7, once the chapter was complete (design doc §5.15).
- **Every figure comes from a committed script**, and both builds render it.
- **The static gates hold per commit**: `blueprint/lint.sh`, and `blueprint/verify.sh` on any
  commit that touches a label, a pin or an edge.

## Lemma checklist

One commit each. Slices 3 onward are provisional until slice 2's outline is approved.

- [x] **1. The baseline** (2026-11-15): two cold reads of the three chapters and their merge in
  `notes/pencil-read/`; the method for figures (`blueprint/RENDERING.md` *Figures*).
- [x] **2. The outline, to the PI (a stop)** (2026-11-15): design doc §5–§7, answered by the PI
  (§1). Re-flagged, not delivered: the three chapters read whole (Hand-off).
- [x] **3. The theorem, the preliminaries and the examples** (outline 1–3; design doc §5.5).
- [x] **4. Lifting pictures** (outline 4; §5.6), and the cold read of sections 1–4, its findings
  fixed or recorded (§5.7; `notes/pencil-read/sections-1-4.md`).
- [x] **5. The reduction and the induction on lifted pictures** (outline 5–6), in three commits
  (§5.8, §5.9, §5.10).
- [x] **6. Nondegenerate realizations and every dimension** (outline 7–8; 2026-11-16): §5.11,
  §5.12. A cold read of 5–8, its findings fixed or recorded (§5.13;
  `notes/pencil-read/sections-5-8.md`).
- [x] **7. Classical and new, and the guide to the details** (outline 9; 2026-11-16). The road map
  `sec:pencil-roadmap` removed, every reference to it re-aimed, and the three chapters'
  introductions and `intro.tex`'s reader path pointed at the new chapter.
  Two commits: outline 9 (§5.14); the removal, the re-aiming, the introductions and the reader
  path, with §5.14's three road-map points absorbed and four more found (§5.15).
- [ ] **8. The close of 45a (a stop).** Two cold reads of the whole chapter by readers that saw no
  draft; their findings fixed or recorded. The chapter and the reports to the PI, with §6's list.
  REBUILD is scoped with the PI from them.
  *Progress (2026-11-16)*: the two cold reads, their findings fixed or recorded (§5.16;
  `notes/pencil-read/close.md`). Remaining: the stop with the PI, and REBUILD scoped there.

## Blockers / open questions

- **The unread sources.** The ears, the cycle, the partition estimates, the coverage's proof and
  the nondegeneracy section of `main-component.tex`, and `pencil-d.tex` beyond its opening,
  were not read in slice 2; a recon has since read them for the outline (design doc §5.4), bar
  the steps at `d ≥ 4`. Each later slice still reads its sources whole before it writes.
- **For the PI at the next stop:** design doc §5.5–§5.14, the departures of sections 1–9 from the
  outline, and §5.15's five road-map points dropped on purpose; S5 and S6 (§6); whether section 4 says that the restriction to lifted pictures loses
  nothing (`notes/pencil-read/sections-1-4.md` R2); the symbols overloaded across sections and
  the translations to the detail chapters' notation made in place (`sections-5-8.md` F11, F12);
  the new question on §7's list; and whether the chapter credits the 2026-07-23 discussion with
  Claude in which the pencil question was posed.
- **Also for the PI, from the close cold reads** (design doc §5.16, `close.md` P1–P8, each with
  the readers who raised it): the pointer-proof after the theorem (both readers' first structural
  complaint); formalization notes, provenance sentences, "Where the cases are proved", the
  comparisons with Katoh and Tanigawa's cases and "Another route" out of the main line; the polar
  form said once; the deficiency-stable lemma's proof; the prism in the contraction figure; the
  symbols across sections. And the close reads' open questions, added to design doc §7.

## Hand-off / next phase

The next step is the stop with the PI, the rest of slice 8; it is the coordinator's, with the PI,
not a builder's commit. Put to the PI: the chapter (`blueprint/src/chapter/pencil-theorem.tex`);
the reports, the two close cold reads and their merge `notes/pencil-read/close.md`, with the
earlier merges `baseline.md`, `sections-1-4.md` and `sections-5-8.md`; design doc §6's list
(S1–S6); and the items under *Blockers*, among them design doc §5.16's eight structural items.
REBUILD is scoped with the PI from them. 45a closes once the PI has answered: only then is the
ROADMAP row flipped and the close checklist run (`PHASE-BOUNDARIES.md`), with any changes the PI
asks for first. Moving the in-place translations of sections 6–8 into section 9's dictionary waits
for the PI (`notes/pencil-read/sections-5-8.md` F12).

Re-flagged from slice 2's item, not delivered: "the three chapters read whole". What was read is
in design doc §5's first paragraph. Slice 4 read its list (the flat split and flat rank, the
lifting space through the dimension of `L(q)`, `ex:pencil-theta`, the one-witness lemma); slice
5 read `sec:pencil-reduction`, `sec:pencil-d-reduction` (§5.8), `main-component.tex` from
`sec:main-component-cut` through its coverage (§5.9, §5.10) and the core lemmas of
`sec:pencil-d-deficiency` (§5.10); slice 6 read `sec:main-component-statements`, the last three
sections of `pencil-d.tex` (§5.11), and the rest of `pencil-d.tex` up to the long proofs of
`sec:pencil-d-short` and `sec:pencil-d-long`, of which it read the statements and the passages
where `d` enters (§5.12 lists what). A correction to the outline goes to the PI at the next stop,
not into the text silently.

## Decisions made during this phase

- **Slice 8, the close cold reads (2026-11-16).** Two readers, Opus and Mythos, banked verbatim
  with their merge `close.md`; each mathematical finding checked against the nodes, their proofs
  and, at the chain of two, the Lean statement. The chain of two was a sketch missing the source's
  argument, not a source gap. Structural items that change the outline or the PI's decisions are
  listed for the PI, not done (design doc §5.16). A restated lemma's title may change to the
  glossary's word ("Rank along a path"); KT Theorem 4.9 is no longer the reduction's counterpart in
  section 9, checked in the PDF.
- **Slice 7, second commit (the road map removed).** Checked paragraph by paragraph against
  sections 1–9 before the deletion. Absorbed: §5.14's three points, and four the check found (a
  page of Whiteley 1982, a qualification on "no induction on `d`", KT Lemma 4.6's proof for the
  count at `d ≥ 4`, a page of W89); five dropped on purpose, for the PI. Each introduction points
  at the new chapter first and says what it gives in full, the rest left to REBUILD. Closed
  phases' notes that name the road map stay as history (design doc §5.15).
- **Slice 7, first commit (outline 9, section 9).** Split from the road map's removal by the
  coordinator's scope pin. The account is the road map's, regrouped by source, every attribution
  one the blueprint already carries (Phase 44, slices 3–6) and each of Phase 44's qualifications
  kept; only KT Theorem 4.9's pages are newly read. The guide is a table of places at `d = 3` and
  in every dimension (B4); the dictionary is a paragraph and a table of terms, the in-place
  translations left where they are (design doc §5.14).
- **The cold read of sections 5–8 (2026-11-16).** Banked verbatim with its merge, as for 1–4;
  each mathematical finding checked against the source's proofs first. The text now sketches the
  last case with its key steps proved, writes out the contraction's system `M(t)`, and gives the
  shorter chains their key arguments (design doc §5.13). A symbol is renamed only within one
  passage; a renaming across sections, or moving the translations to other chapters' notation,
  waits for the PI (`sections-5-8.md` F11, F12).
- **Slice 6, outline 8 (section 8).** The source's form, lifted points as panel normals, said in
  the first paragraph; the theorem in dimension `d` a restated theorem in the panel form;
  `lem:deficiency-stable` restated with its proof (Q7), the text saying no step uses it; the
  reduction's one change added; the three places by the coverage's proof, the edge count argued by
  hand; the step at three interior bodies for `4 ≤ d ≤ 6`, used at `d = 4` (Q8); claim (c)'s lifts
  in the chapter's form. The coordinator's correction to section 7 made (§5.12).
- **Slice 6, outline 7 (section 7).** Claim (c) at `d = 3` in the chapter's form, the source's
  realizations read through the polarity; "general" defined through the parametrization of
  `lem:pencil-d-steer`; every step argued, the lifts left out at `d = 3`; the ear step uses only
  `def_3(G − x) ≤ def_3(G)`, as the source's remark says; R1 answered (§5.11).
- **Slice 5, its last part (outline 6 completed).** The closed polygons argued by hand, the six
  lines and the map `ψ` named, checked against the Lean proof (§5.10); the cycle argued, the long
  chain a restated theorem with its proof, the shorter chains sketched; the table, the count of
  bodies of degree two and the last case restated. KT's cases named by their lemma numbers.
- **Slice 5, earlier parts.** The reduction a restated theorem whose hypothesis is the last case,
  its four other cases argued (§5.8); the scheme, the cut vertex in full, the contraction in
  outline and in the polar form (§5.9). "The proposition holds at `G`" is the phrase for B. A
  contraction is of a subgraph, and `G/W` is that of `G[W]` (the coordinator's correction).
- **The cold read of sections 1–4 (2026-11-15).** The report banked verbatim, the merge beside it
  (`notes/pencil-read/sections-1-4*.md`); each mathematical finding checked before it was acted
  on. A node's hypothesis stronger than the mathematics needs stays in the restated statement,
  which says it is the form proved (S5). Departures: design doc §5.7.
- **Slice 4.** Argued in full: the lifting lemma, the flat rank, the lower bound on `dim L(q)`, the
  fold's rank; sketched: the upper bound and the one-witness lemma. Proposition B is a restated
  proposition. The cold reads get the stripped source and the figures as images (§5.6).
- **Slice 3.** A displayed statement that is not a node is restated (`blueprint/AUTHORING.md`
  *Restated statements*). Q4's record is commit `d7a3ba86` and `notes/Pencil.md` (§5.5).
- **Slice 2.** The outline, the glossary and the questions live in design doc §5 and §7 only.
- **S1 acted on (2026-11-15).** The PI, verbatim: "Yes, let's get rid of
  thm:pencil-d-deficiency-two-le-three, assuming there's no expository value or independent
  mathematical interest in keeping it around." The node, its two declarations and their file
  deleted: the one exception to "no Lean proof changes", by the PI's word. The coordinator's read of the proviso and the details: design doc §6 S1.
- **The open, the codename, slice 1.** The PI's request and four answers: design doc §1, verbatim.
  PENCIL-READ, Phase 45; 45a is PAPER, and REBUILD gets its letter at its open. Cold readers get
  the chapter source with the pins stripped (`notes/pencil-read/reader_copy.py`); figures are TikZ,
  built to committed PDF and SVG.
