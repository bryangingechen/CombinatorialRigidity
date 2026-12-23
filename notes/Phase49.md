# Phase 49 — SPACE-JOINTS: joints and bars on the sphere and in hyperbolic space (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word, beside Phase 48. Commit 1 of 8 is done. Next concrete task: commit 2, `homogenize`
in a file of its own and the mirror file on alternating matrices. Plan, statements and credit: `notes/SpaceForms.md`. Summary: ROADMAP §49.

## Current state

The next step is commit 2 (*Hand-off*). The chapter `blueprint/src/chapter/space-forms.tex` (`sec:space-forms`) has all nodes, red, with statements and
proofs in full; it is the lemma index. No Lean yet.

## Checklist (the commits of the plan)

- [x] **1.** The phase opened; the chapter, all nodes red.
- [ ] **2.** `homogenize` in `Molecular/Homogenize.lean`; alternating matrices in the mirror, `Mathlib/LinearAlgebra/Matrix/Alternating.lean`:
  `def:alternating-matrix`, `lem:alternating-iff`, `lem:alternating-finrank`, `lem:exists-unique-alternating`, `lem:alternating-hyperplane`,
  and the lemma that `A` is alternating iff `(Matrix.toBilin' A).IsAlt`.
- [ ] **3.** `SpaceForms/RigidFields.lean`: `sec:space-forms-rigid-fields`.
- [ ] **4.** `SpaceForms/Distance.lean`: `sec:space-forms-forms`.
- [ ] **5.** `SpaceForms/Joints.lean`: `sec:space-forms-frameworks`.
- [ ] **6.** `SpaceForms/Framework.lean`: `sec:space-forms-two-meanings` and `sec:space-forms-generic`.
- [ ] **7.** `SpaceForms/Laman.lean`: `sec:space-forms-laman`.
- [ ] **8.** `sec:space-forms-rank`, if short, otherwise a line on why not; the close.

## Blockers / open questions

- For the coordinator: the bibliography has no titles for Rankine 1863, Liebmann 1920, Sauer 1935 (two papers) and Volkov 1978, as the plan gives
  none. The entries say "Cited after Izmestiev (2009)".

## Hand-off / next phase

**Next concrete commit: 2.** Move `homogenize` with its two `simp` lemmas out of `Molecular/Extensor.lean`, the name and namespace unchanged, and
write the mirror file. Flip the five nodes named in the checklist. After the phase: SPACE-BODIES, not yet planned in detail.

## Decisions made during this phase

- The plan's decisions (a) to (d) hold: `notes/SpaceForms.md`, *Decisions*.
- The chapter stands last among the chapters, after the pencil theorem: its last subsection uses the molecule rank formula, and SPACE-BODIES will use
  the later chapters.
