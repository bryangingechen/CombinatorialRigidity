# Phase 45a — PAPER: the pencil theorem in one readable chapter (work log)

**Status:** in progress, opened 2026-11-15 with the PI, the first sub-phase of Phase 45
(PENCIL-READ). Slice 1 of 8 has landed: the baseline cold reads and the figure method. Next:
slice 2, the outline and glossary, a stop with the PI. Plan, the PI's words and the outline: `notes/Phase45-design.md`.

## Current state

**Next concrete step: slice 2, the outline, which goes to the PI before any section is written.**
Slice 1 landed. Two cold readers confirmed the six findings of the open and added nine
(`notes/pencil-read/baseline.md`, F1–F9); neither got through the text, and neither found a
mathematical error. Figures work in both builds, and the blueprint has its first
(`fig:pencil`, in `pencil.tex`). Two defects the readers found are fixed: `pencil.tex` no longer
says the proof makes no use of the self-duality, and the last paragraph of the proof of
`lem:pencil-insertion-two` is written out. No node, pin, edge or Lean file had changed at that point.
**S1 has since landed** (one commit, the PI's adjudication): `thm:pencil-d-deficiency-two-le-three`,
its two Lean declarations and `Grade/Stable.lean` are deleted (*Decisions*). The next step is
unchanged.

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
- [ ] **2. The outline, to the PI (a stop).** The three chapters read whole. The new chapter's
  outline section by section: each statement it makes, the node behind it, which steps are argued
  in full, the list of figures, and the glossary (each coined term replaced or kept, with its
  definition's place). Design doc §5 and §7 rewritten. Simplifications seen so far reported (§6).
- [ ] **3. The theorem, the preliminaries and the examples** (outline 1–3), with their figures.
  The chapter joins `chapter/main.tex` before `pencil.tex`.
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

- The open questions of design doc §7: where the nodes live, which form of the statement leads,
  and how much is argued in full. Slice 2 answers them with the PI.
- S2 (design doc §6) is unchecked. S1 is done. S4 (design doc §6, new) waits for the PI: after
  S1, `lem:deficiency-stable` and its two Lean theorems in `Deficiency/Corank.lean` have no user.

## Hand-off / next phase

The next commit is slice 2, the outline. Read the three chapters whole first, with
`notes/pencil-read/baseline.md` beside them; the provisional outline (design doc §5) was written
from one partial read. For each section of the new chapter the outline gives: what it states, the
node behind each statement, which steps it argues in full, its figures, and where each of the
readers' questions is answered. It fixes one convention for point, panel and normal, and one
symbol per object (F3, F4). It checks F5's statement against `def:pencil-d-distinct-motive`, and
S1 and S2 against the dependency graph (`scripts/blueprint-deps.py --label`). It rewrites design
doc §5 and §7 and stops: the outline, the glossary and §6's list go to the PI. No section is
written before the PI's answer.

## Decisions made during this phase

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
