# Phase 49 — SPACE-JOINTS: joints and bars on the sphere and in hyperbolic space (work log)

**Status:** ✓ complete, opened and closed 2026-12-23 at the PI's word, beside Phase 48. All eight commits of the plan are done. Next of SPACE-FORMS:
SPACE-BODIES, planned in the same note. Plan, statements and credit: `notes/SpaceForms.md`. Summary: ROADMAP §49.

## Current state

All six items of the plan are in Lean, and every node of `blueprint/src/chapter/space-forms.tex` (`sec:space-forms`) is green. The files are
`Mathlib/LinearAlgebra/Matrix/Alternating.lean`, `Molecular/Homogenize.lean` and, in `SpaceForms/`, `RigidFields`, `Distance`, `Joints`, `Framework`,
`Laman` and `GenericRank`. Three rows joined `formalization.yaml`'s main results, with witnesses at `K₂` in `Nonvacuity.lean`.

## Checklist (the commits of the plan)

- [x] **1.** The phase opened; the chapter.
- [x] **2.** `homogenize` in a file of its own; alternating matrices in the mirror.
- [x] **3.** `RigidFields.lean`. **4.** `Distance.lean`. **5.** `Joints.lean`. **6.** `Framework.lean`. **7.** `Laman.lean`.
- [x] **8.** Item 6 was short: `GenericRank.lean`, the generic rank and the squares of graphs; the close.

## Blockers / open questions

None.

## Hand-off / next phase

**Next concrete task: open SPACE-BODIES** as Phase 50, by its plan in `notes/SpaceForms.md` (commit 1 of its table). What it can use:
`Matrix.alternating` with its lemmas; `projectiveMotions` as the pattern of a space of motions without a metric; `formFields` and `rigidFieldEquiv` for the
fields of velocities; `HasEuclideanPartners` for the passage from `S^d` and `H^d` to `ℝ^d`.

## Decisions made during this phase

- The plan's decisions (a) to (d) hold: `notes/SpaceForms.md`, *Decisions*.
- The chapter stands last among the chapters: its last subsection uses the molecule rank formula, and SPACE-BODIES will use the later chapters.
- `S^d` and `H^d` are treated at once by the predicate `HasEuclideanPartners V p X`; a third geometry needs only a proof of it.
- A restriction of a linear equivalence to subspaces: `equivOfMemIff` (FRICTION, the `[idiom]` entry of that name).
