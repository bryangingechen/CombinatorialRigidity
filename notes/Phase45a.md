# Phase 45a — PAPER: the pencil theorem in one readable chapter (work log)

**Status:** in progress, opened 2026-11-15 with the PI, the first sub-phase of Phase 45
(PENCIL-READ). Slices 1–3 of 8 have landed: the new chapter `pencil-theorem.tex` has its theorem,
preliminaries and examples. Next: slice 4, lifting pictures, and a cold read of the chapter so far.
Plan, the PI's words and the outline: `notes/Phase45-design.md`.

## Current state

**Next concrete step: slice 4 (outline 4, lifting pictures), then a cold read of sections 1–4.**
Slice 3 landed `blueprint/src/chapter/pencil-theorem.tex` (`sec:pencil-theorem`), before
`pencil.tex` in `chapter/main.tex`: the theorem, the preliminaries and the examples, with four new
figures. `thm:pencil-realization-theorem` moved there, its pins and `\uses` unchanged, restated in
three claims with the panel form of (b) first; `fig:pencil` moved with it. Where the text departs
from the outline, and the PI's call on crediting the question (Q4): design doc §5.5. The rest of
the outline stands as slice 2 left it with §5.4's corrections. Its read of the sources was partial
(§5, first paragraph), so each later slice reads its sources whole before it writes.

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

- [x] **1. The baseline** (2026-11-15; *Decisions*). Two cold reads of `pencil.tex`, `main-component.tex` and `pencil-d.tex`
  as rendered, entering at `pencil.tex`, on the brief of design doc §4; the reports and a merged
  list of findings in `notes/pencil-read/`; design doc §2 corrected by them. The figure spike: one
  figure from a committed script, rendered by `inv web` and `inv bp`, and the method written into
  `blueprint/RENDERING.md`. The spike's figure need not stay.
- [x] **2. The outline, to the PI (a stop).** The three chapters read whole. The new chapter's
  outline section by section: each statement it makes, the node behind it, which steps are argued
  in full, the list of figures, and the glossary (each coined term replaced or kept, with its
  definition's place). Design doc §5 and §7 rewritten. Simplifications seen so far reported (§6).
  *Landed 2026-11-15, with one clause re-flagged: the three chapters were not read whole
  (Hand-off). The stop with the PI stands.*
- [x] **3. The theorem, the preliminaries and the examples** (outline 1–3), with their figures.
  The chapter joins `chapter/main.tex` before `pencil.tex`. *Landed 2026-11-15 (Decisions; design
  doc §5.5).*
- [ ] **4. Lifting pictures** (outline 4), with the worked example. A cold read of 1–4.
- [ ] **5. The reduction and the induction on lifted pictures** (outline 5–6).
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
- **For the PI at the next stop (slice 4's cold read or slice 8):** design doc §5.5, the departures
  of sections 1–3 from the outline, and whether the chapter credits the 2026-07-23 discussion
  with Claude in which the pencil question was posed.

## Hand-off / next phase

The next commit is slice 4: outline 4, lifting pictures, with its two figures (a lifted picture;
the fold of the theta graph), as the subsection after the examples in `pencil-theorem.tex`. Read
first, proofs included: `lem:pencil-flat-split` and `thm:pencil-d-flat-rank` (`pencil-d.tex`),
`sec:pencil-main-component-route`, and in `main-component.tex` the lifting space,
`thm:pencil-jj-equality`, `lem:pencil-lifting-space-deficiency`, `lem:pencil-jj-chart`,
`ex:pencil-theta` and `lem:pencil-x0-one-witness`. Proposition B is a `restatedproposition` that
names `thm:pencil-x0-coverage` (`blueprint/AUTHORING.md` *Restated statements*). The section
re-aims the second part of section 1's plan paragraph, now a pointer to
`sec:pencil-main-component-route`, at itself. Then the cold read of sections 1–4 (design doc §4),
by a fresh reader given the stripped text of `pencil-theorem.tex` and the brief only; if one
sitting does not hold the section and the read, the read is its own commit. Rate it for Opus:
prose that makes mathematical claims.

Re-flagged from slice 2's item, not delivered: "the three chapters read whole". What was read is
in design doc §5's first paragraph. Slice 4 reads what is listed above; slice 5 reads the
reduction's cases in `pencil-d.tex` and the ears, the estimates and the coverage of
`main-component.tex`, proofs included, and corrects outline 5–6 where they differ; slice 6 reads
the rest of `pencil-d.tex`. A correction to the outline goes to the PI at the next stop, not into
the text silently.

## Decisions made during this phase

- **Slice 3 (2026-11-15).** Q1's typesetting: a displayed statement that is not a node is a
  `restatedtheorem`, `restatedlemma` or `restatedproposition`, which the dep graph does not
  collect (AUTHORING.md *Restated statements*). The theorem node moved with pins and `\uses`
  unchanged; an fmlnote maps the pins' conditioned pair to claims (a)–(c). Q4's record is commit
  `d7a3ba86` and its planning note `notes/Pencil.md` (2026-07-23); "Why pencils" is written from it
  and names no one. Departures from the outline: design doc §5.5.

- **Slice 2 (2026-11-15).** The outline, the glossary and the questions are proposals; design
  doc §5 and §7 hold them, and nothing here repeats them. S4 and S2 were checked against the
  dependency graph (`scripts/blueprint-deps.py --label`): keep `lem:deficiency-stable`, leave the
  three-body ear step's range, both recommendations for the PI. The read was partial and the
  outline says where.

- **S1 acted on (2026-11-15).** The PI, verbatim: "Yes, let's get rid of
  thm:pencil-d-deficiency-two-le-three, assuming there's no expository value or independent
  mathematical interest in keeping it around." The coordinator's read of the proviso (not the PI's):
  the theorem is the coverage restricted to planar deficiency at most three, and its one idea lives
  in lemmas that stay. Checked in doing the work, no reason found to the contrary. Deleted the node,
  the two declarations and the file; `N1Spike.lean`'s import dropped (it used nothing from the
  file). This is the one exception to "no Lean proof changes" above, by the PI's word. Design doc
  §6 S1 and S4.

- **The open (2026-11-15).** The PI's request and four answers are design doc §1, verbatim: both
  the new chapter and the rebuild, in sequence; dimension three first; nodes and Lean names may
  change, simplifications reported; a self-contained text for a rigidity theorist.
- **Codename and letters.** PENCIL-READ, Phase 45, layers PAPER and REBUILD; 45a is PAPER, and
  REBUILD gets its letter at its open.
- **Slice 1.** The readers got the chapter source with the pins stripped
  (`notes/pencil-read/reader_copy.py`), not rendered pages. Figures are TikZ, built to committed
  PDF and SVG (`blueprint/RENDERING.md` *Figures*); `print.tex` loads `graphicx`. The spike's
  figure stayed, at the definition of a pencil realization. The two defects were prose and were
  fixed at once; the readers' other findings wait for the outline.
