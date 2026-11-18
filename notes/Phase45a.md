# Phase 45a — PAPER: the pencil theorem in one readable chapter (work log)

**Status:** closed 2026-11-18, at its stop with the PI; the first sub-phase of Phase 45
(PENCIL-READ). All eight slices landed. The rebuild opened the same day as 45b
(`notes/Phase45b.md`), from design doc §5.17's list. Plan, the PI's words and the outline:
`notes/Phase45-design.md`.

## Current state

**Closed. The work continues in 45b (`notes/Phase45b.md`).**
`blueprint/src/chapter/pencil-theorem.tex` (`sec:pencil-theorem`, before `pencil.tex`) is the new
chapter, in nine sections: the theorem; preliminaries; examples; lifting pictures; the reduction;
the induction on lifted pictures; nondegenerate realizations; every dimension; what is classical
and new, and where the details are. It carries the node `thm:pencil-realization-theorem`, pins and
`\uses` unchanged, and 24 restated statements, each with its source node in its title. It replaced
the road map `sec:pencil-roadmap`. Three cold reads during the writing and two at the close are
banked in `notes/pencil-read/`; the close reads found nothing false (`close.md`). At the stop the
PI settled the readers' eight structural items and the items held from earlier slices, and the
close commit made the changes (design doc §1 for the PI's words, §5.17 for what was done). No node
was added or removed after slice 1, and no Lean changed after S1.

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
- [x] **8. The close of 45a (a stop)** (2026-11-18). Two cold reads of the whole chapter by
  readers that saw no draft, their findings fixed or recorded (§5.16; `notes/pencil-read/close.md`);
  the stop with the PI, item by item, and its changes to the chapter (§5.17).

## Blockers / open questions

None for 45a. The open mathematical questions (which graphs have a nondegenerate pencil
realization, finite fields, whether dimension three is the hardest case, which multigraphs satisfy
claim (b), claim (b) with points and panels both distinct) are design doc §7's, for the PI to
place at REBUILD's open.

## Hand-off / next phase

**Done 2026-11-18: the rebuild opened as 45b, split in two** (`notes/Phase45b.md`; design doc §8).
What follows is the hand-off as 45a left it. The smallest first commit is the open itself: `notes/Phase45b.md` and
REBUILD's plan in the design doc, written from the new chapter as it stands, the five banked cold
reads, design doc §6's list and §5.17's eleven inputs *For REBUILD*. Whether REBUILD is one
sub-phase or several is not known and is the open's first question: it rebuilds `pencil.tex`,
`main-component.tex` and `pencil-d.tex` against the new chapter and renames the coined names in
the blueprint and the Lean (D3), and the Lean changes among §5.17's inputs (items 2, 3, 5) are the
first that Phase 45 makes on purpose.

Two things a REBUILD session should know. The contraction is told with points in the new chapter,
checked from the sketch and not against `sec:main-component-contract` line by line (§5.17, P5):
check it when that section is rebuilt. And slice 2's "the three chapters read whole" was never
delivered in full: the long proofs of `sec:pencil-d-short` and `sec:pencil-d-long` were read for
their statements and the passages where `d` enters only, so REBUILD reads them whole before it
moves them.

## Decisions made during this phase

- **The close (2026-11-18).** The PI's answers: design doc §1, verbatim. What was done: §5.17.
  The chapter argues with points and says once, up front and in section 4, that the formalization
  and the later chapters use the panel form. A restated statement's source node goes in its title.
  `lint.sh` no longer bans "stratum" and "strata". The session log of 2026-07-23 is the source of
  the quoted passage on where the question came from; it is a local transcript, not in the
  repository, and the commit `d7a3ba86` is the public record.
- **Slices 3–8, as written:** design doc §5.5–§5.16, one paragraph each; the cold reads' reports
  and merges are `notes/pencil-read/`. A displayed statement that is not a node is restated
  (`blueprint/AUTHORING.md` *Restated statements*). "The proposition holds at `G`" is the phrase
  for the main proposition. KT Theorem 4.9 is not the reduction's counterpart; the outer cases of
  the proof of KT Theorem 5.5 are (checked in the PDF).
- **Slice 2.** The outline, the glossary and the questions live in design doc §5 and §7 only.
- **S1 acted on (2026-11-15).** The PI, verbatim: "Yes, let's get rid of
  thm:pencil-d-deficiency-two-le-three, assuming there's no expository value or independent
  mathematical interest in keeping it around." The node, its two declarations and their file
  deleted: the one exception to "no Lean proof changes", by the PI's word. The coordinator's read of the proviso and the details: design doc §6 S1.
- **The open, the codename, slice 1.** The PI's request and four answers: design doc §1, verbatim.
  PENCIL-READ, Phase 45; 45a is PAPER, and REBUILD gets its letter at its open. Cold readers get
  the chapter source with the pins stripped (`notes/pencil-read/reader_copy.py`); figures are TikZ,
  built to committed PDF and SVG.
