# Phase 45a — PAPER: the pencil theorem in one readable chapter (work log)

**Status:** in progress, opened 2026-11-15 with the PI, the first sub-phase of Phase 45
(PENCIL-READ). Slices 1–5 of 8 have landed: the new chapter `pencil-theorem.tex` has its
theorem, preliminaries, examples, lifting pictures, the reduction and the induction, which close
claims (a) and (b) at `d = 3`. Next: slice 6, outline 7 first. Plan, the PI's words and the
outline: `notes/Phase45-design.md`.

## Current state

**Next concrete step: slice 6's first commit, outline 7 (Hand-off).**
`blueprint/src/chapter/pencil-theorem.tex` (`sec:pencil-theorem`, before `pencil.tex`) has six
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
and Tanigawa's cases (§5.10). No node was added. The rest of the outline (7–9) stands as slice 2
left it with §5.4's corrections; each later slice reads its sources whole before it writes.

## Architectural choices made up front

- **No main result's statement changes, and no Lean proof.** Lean renames wait for REBUILD. A
  simplification seen while writing goes to the design doc's §6 and to the PI at the next stop.
- **The reader is D4's**: a rigidity theorist who has not studied Katoh and Tanigawa's proof or the
  earlier chapters. Dimension three carries the story (D2).
- **The writer does not test its own text.** Cold reads do (design doc §4), by fresh agents given
  the rendered text and the reader's brief only. Their reports are banked in `notes/pencil-read/`.
- **The road map is replaced, not kept beside the new chapter.** `sec:pencil-roadmap` goes in the
  slice that completes the chapter; until then the new chapter is built beside it.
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
- [ ] **6. Nondegenerate realizations and every dimension** (outline 7–8). A cold read of 5–8.
- [ ] **7. Classical and new, and the guide to the details** (outline 9). The road map
  `sec:pencil-roadmap` removed, every reference to it re-aimed, and the three chapters'
  introductions and `intro.tex`'s reader path pointed at the new chapter.
- [ ] **8. The close of 45a (a stop).** Two cold reads of the whole chapter by readers that saw no
  draft; their findings fixed or recorded. The chapter and the reports to the PI, with §6's list.
  REBUILD is scoped with the PI from them.

## Blockers / open questions

- **The unread sources.** The ears, the cycle, the partition estimates, the coverage's proof and
  the nondegeneracy section of `main-component.tex`, and `pencil-d.tex` beyond its opening,
  were not read in slice 2; a recon has since read them for the outline (design doc §5.4), bar
  the steps at `d ≥ 4`. Each later slice still reads its sources whole before it writes.
- **For the PI at the next stop:** design doc §5.5–§5.10, the departures of sections 1–6 from the
  outline; S5 (§6); whether section 4 says that the restriction to lifted pictures loses nothing
  (`notes/pencil-read/sections-1-4.md` R2); the new question on §7's list; and whether the chapter
  credits the 2026-07-23 discussion with Claude in which the pencil question was posed.

## Hand-off / next phase

The next commit is slice 6's first: outline 7, nondegenerate realizations, a new subsection after
`sec:pencil-theorem-induction`. Its content is outline 7 (design doc §5.3, as §5.4 corrected it),
less what sections 1 and 3 already hold (the definition; `K₄` has none; `K₂,₃` has one at rank
24, and no general lifted picture of it is one, `lem:pencil-x0-two-hubs-obstruction`: §5.5,
§5.7), which it recalls in a sentence: why the three conditions; then claim (c)'s own induction
at `d = 3` in the source's order (`thm:pencil-d-generic`), by the Lean's route specialized, with
the shorter route of the remark before `cor:pencil-d-conditioned-pair` in one sentence (Q3's
sub-question, §7). Read first, proofs included: `main-component.tex`
`sec:main-component-statements`; `pencil-d.tex` `sec:pencil-d-nondegenerate`, `sec:pencil-d-lift`
and `sec:pencil-d-generic`, at `d = 3`; correct outline 7 where they differ. Whether it fits one
sitting is not known; if not, land the reasons and the induction's first cases first.
Then outline 8, every dimension, in its own commit, and after it the cold read of sections 5–8
(design doc §4). Rate each for Opus: prose that makes mathematical claims.

Re-flagged from slice 2's item, not delivered: "the three chapters read whole". What was read is
in design doc §5's first paragraph. Slice 4 read its list (the flat split and flat rank, the
lifting space through the dimension of `L(q)`, `ex:pencil-theta`, the one-witness lemma); slice
5 read `sec:pencil-reduction`, `sec:pencil-d-reduction` (§5.8), `main-component.tex` from
`sec:main-component-cut` through its coverage (§5.9, §5.10) and the core lemmas of
`sec:pencil-d-deficiency` (§5.10); slice 6 reads its list above and the rest of `pencil-d.tex`. A
correction to the outline goes to the PI at the next stop, not into the text silently.

## Decisions made during this phase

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
