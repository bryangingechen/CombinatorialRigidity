# Phase 49 — SPACE-JOINTS: joints and bars on the sphere and in hyperbolic space (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word, beside Phase 48. Commits 1 and 2 of 8 are done. Next concrete task: commit 3,
`SpaceForms/RigidFields.lean`. Plan, statements and credit: `notes/SpaceForms.md`. Summary: ROADMAP §49.

## Current state

The next step is commit 3 (*Hand-off*). The chapter `blueprint/src/chapter/space-forms.tex` (`sec:space-forms`) has all nodes, with statements and
proofs in full; it is the lemma index. In Lean: alternating matrices, in the mirror.

## Checklist (the commits of the plan)

- [x] **1.** The phase opened; the chapter, all nodes red.
- [x] **2.** `homogenize` in `Molecular/Homogenize.lean`; alternating matrices in the mirror, `Mathlib/LinearAlgebra/Matrix/Alternating.lean`:
  `def:alternating-matrix`, `lem:alternating-iff`, `lem:alternating-finrank`, `lem:exists-unique-alternating`, `lem:alternating-hyperplane`,
  and the lemma that `A` is alternating iff `(Matrix.toBilin' A).IsAlt`.
- [ ] **3.** `SpaceForms/RigidFields.lean`: `sec:space-forms-rigid-fields`.
- [ ] **4.** `SpaceForms/Distance.lean`: `sec:space-forms-forms`.
- [ ] **5.** `SpaceForms/Joints.lean`: `sec:space-forms-frameworks`.
- [ ] **6.** `SpaceForms/Framework.lean`: `sec:space-forms-two-meanings` and `sec:space-forms-generic`.
- [ ] **7.** `SpaceForms/Laman.lean`: `sec:space-forms-laman`.
- [ ] **8.** `sec:space-forms-rank`, if short, otherwise a line on why not; the close.

## Blockers / open questions

None.

## Hand-off / next phase

**Next concrete commit: 3.** `SpaceForms/RigidFields.lean`, with the five nodes of `sec:space-forms-rigid-fields` that are red.
After the phase: SPACE-BODIES, not yet planned in detail.

## Decisions made during this phase

- The plan's decisions (a) to (d) hold: `notes/SpaceForms.md`, *Decisions*.
- The chapter stands last among the chapters, after the pencil theorem: its last subsection uses the molecule rank formula, and SPACE-BODIES will use
  the later chapters.
