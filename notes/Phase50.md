# Phase 50 — SPACE-BODIES: bodies and hinges on the sphere and in hyperbolic space (work log)

**Status:** in progress, opened 2026-12-23, beside Phase 48. Commits 1 to 4 of 8 are done. Next concrete task: commit 5, `SpaceForms/BodyPosition.lean`.
Plan, statements and credit: `notes/SpaceForms.md`. Summary: ROADMAP §50.

## Current state

The next step is commit 5 (*Hand-off*). The chapter `blueprint/src/chapter/space-bodies.tex` (`sec:space-bodies`) has all nodes with statements and
proofs in full; it is the lemma index. Green so far: `Screws.lean`, the isomorphism of screws and alternating matrices (`screwMatrixEquiv`) and the hinge as a kernel;
`Bodies.lean`, the space of motions without a metric (`projectiveBodyMotions`) and its isomorphism with the library's infinitesimal motions (`screwMotionsEquiv`);
`BodyVelocities.lean`, the motions by velocities (`bodyMotions`, `bodyMotionsIn`), rigidity, and the isomorphisms with the space without a metric.

## Checklist (the commits of the plan)

- [x] **1.** The phase opened; the chapter, all nodes red.
- [x] **2.** `SpaceForms/Screws.lean`: `def:screw-matrix`, `lem:screw-matrix-kernel`, `thm:screw-matrix-equiv`.
- [x] **3.** `SpaceForms/Bodies.lean`: `def:projective-body-motions`, `thm:screw-motions-equiv`.
- [x] **4.** `SpaceForms/BodyVelocities.lean`: the nodes of `sec:space-bodies-definitions` but the flats, `thm:body-motions-form`, `thm:body-motions-euclidean`.
- [ ] **5.** `SpaceForms/BodyPosition.lean`: `def:flat`, `def:flat-in`, `def:body-panels` and `sec:space-bodies-position`.
- [ ] **6.** `SpaceForms/Molecular.lean`: `thm:projective-body-count`, `thm:bodies-euclidean`, `cor:molecular-euclidean`.
- [ ] **7.** `thm:bodies-curved`, `cor:molecular-curved`.
- [ ] **8.** The close, with the rows for `formalization.yaml` and their witnesses.

## Blockers / open questions

None.

## Hand-off / next phase

**Next concrete commit: 5.** Flats, panels and pencils; linear maps on `projectiveBodyMotions`; moving finitely many vectors to points of `K^d`, `S^d` or `H^d`
(`exists_isUnit_mulVec_last_ne_zero` of `Framework.lean` is to be stated for every infinite field); subspaces spanned by their points; flats of `K^d` and subspaces.

## Decisions made during this phase

- The plan's decisions (e) to (h) hold: `notes/SpaceForms.md`, *Decisions*. For (h): "flat of codimension `k`", "has panels" and "has pencils" are defined twice, for affine
  subspaces of `K^d` and for subspaces with a point in a set `X`, in the same words.
- A motion is a family of elements of `rigidFields K d` (or `formFields p X`), so that "moves by a rigid field" is part of the type.
- The matrix of a screw is taken with `x ⬝ Φ(S) y = vol (x ∨ y ∨ S)`. The plan has `y ⬝ Φ(S) x`, which is the negative; nothing depends on the sign.
- `SpaceForms.equivOfMemIff` moved to the mirror, `LinearEquiv.ofMemIff`, as four more isomorphisms use it.
- Flats are asked for only at the edges of `G`: in the lower bound this is the weaker hypothesis, and labels that are no edges carry no hinge.
