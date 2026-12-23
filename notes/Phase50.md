# Phase 50 — SPACE-BODIES: bodies and hinges on the sphere and in hyperbolic space (work log)

**Status:** in progress, opened 2026-12-23, beside Phase 48. Commits 1 to 7 of 8 are done. Next concrete task: commit 8, the close.
Plan, statements and credit: `notes/SpaceForms.md`. Summary: ROADMAP §50.

## Current state

The next step is commit 8 (*Hand-off*). The chapter `blueprint/src/chapter/space-bodies.tex` (`sec:space-bodies`) has all nodes, green, with statements and
proofs in full. The files: `Screws.lean`, the isomorphism of screws and alternating matrices (`screwMatrixEquiv`) and the hinge as a kernel;
`Bodies.lean`, the space of motions without a metric (`projectiveBodyMotions`) and its isomorphism with the library's infinitesimal motions (`screwMotionsEquiv`);
`BodyVelocities.lean`, the motions by velocities (`bodyMotions`, `bodyMotionsIn`), rigidity, and the isomorphisms with the space without a metric;
`BodyPosition.lean`, flats, panels and pencils, and moving a framework into a geometry (`IsMovable`);
`Molecular.lean`, the count without a metric and the theorems in `K^d`; `MolecularCurved.lean`, the theorems on `S^d` and in `H^d`.

## Checklist (the commits of the plan)

- [x] **1.** The phase opened; the chapter, all nodes red.
- [x] **2.** `SpaceForms/Screws.lean`: `def:screw-matrix`, `lem:screw-matrix-kernel`, `thm:screw-matrix-equiv`.
- [x] **3.** `SpaceForms/Bodies.lean`: `def:projective-body-motions`, `thm:screw-motions-equiv`.
- [x] **4.** `SpaceForms/BodyVelocities.lean`: the nodes of `sec:space-bodies-definitions` but the flats, `thm:body-motions-form`, `thm:body-motions-euclidean`.
- [x] **5.** `SpaceForms/BodyPosition.lean`: `def:flat`, `def:flat-in`, `def:body-panels` and `sec:space-bodies-position`.
- [x] **6.** `SpaceForms/Molecular.lean`: `thm:projective-body-count`, `thm:bodies-euclidean`, `cor:molecular-euclidean`.
- [x] **7.** `thm:bodies-curved`, `cor:molecular-curved`.
- [ ] **8.** The close, with the rows for `formalization.yaml` and their witnesses.

## Blockers / open questions

None.

## Hand-off / next phase

**Next concrete commit: 8.** The close, by the checklist of `PHASE-BOUNDARIES.md`: rows for `formalization.yaml` with witnesses in `Nonvacuity.lean` (the triangle, which has
deficiency zero, in each geometry), `#print axioms`, the status pages, and one reading of the chapter.

## The main theorems, checked against their meaning

- `add_deficiency_le_finrank_bodyMotions`: a hinge is a nonempty affine subspace of dimension `d - 2`, given at the edges of `G` only; `Graph.deficiency d` has
  `D = d(d+1)/2` and counts `D - 1` for each edge between two parts. Without edges both sides are `D |α|`.
- `exists_hasPanels_finrank_bodyMotions_eq`: `V(G) = univ`, as a body outside `V(G)` would add `D` motions; the dimension is an equality in `ℤ`; the panel of a body has
  dimension `d - 1` and contains the hinge of every edge at it, at both ends, as `IsLink` is symmetric.
- `exists_hasPencils_finrank_bodyMotions_eq`: the flat `Q a` has dimension `d - 3`, so it is a point for `d = 3`; it lies in the panel, and in the hinge of every edge at `a`.
- `exists_bodyRigid_hasPanels_and_hasPencils`: rigid means that all bodies move by one field in every motion, and not a bound on a dimension.
- `add_deficiency_le_finrank_unitSphere`, `…_hyperboloid`: a hinge is a subspace of dimension `d - 1` of `ℝ^(d+1)` with a point in the geometry, so its points form a flat
  of dimension `d - 2`; for `S²` they are two opposite points. The motions are fields on the points of the geometry, by `formFields` with `p = 1` or `p = lorentz d`.
- `exists_hasPanels_unitSphere`, `…_hyperboloid`, `exists_hasPencils_unitSphere`, `…_hyperboloid`: as in `K^d`; `IsFlatIn` puts a point of the geometry into each panel and each
  flat `Q a`, also at a body without a hinge.
- `exists_bodyRigidIn_unitSphere`, `…_hyperboloid`: rigid as in `K^d`, for the fields of the geometry.

## Decisions made during this phase

- The plan's decisions (e) to (h) hold: `notes/SpaceForms.md`, *Decisions*. For (h): "flat of codimension `k`", "has panels" and "has pencils" are defined twice, for affine
  subspaces of `K^d` and for subspaces with a point in a set `X`, in the same words.
- A motion is a family of elements of `rigidFields K d` (or `formFields p X`), so that "moves by a rigid field" is part of the type.
- The matrix of a screw is taken with `x ⬝ Φ(S) y = vol (x ∨ y ∨ S)`. The plan has `y ⬝ Φ(S) x`, which is the negative; nothing depends on the sign.
- `exists_isUnit_mulVec_last_ne_zero` (`Framework.lean`) is now stated for every infinite field; it was for `ℝ`. For the moves, `K^d` is treated as the set of the vectors
  `(x, 1)`, so that one lemma on moving a framework into a set of points (`IsMovable`) serves the three geometries.
- The theorems on `S^d` and in `H^d` have one proof, for a matrix and a set of points with four properties (`IsSpaceForm`), and are stated for each geometry.
- `SpaceForms.equivOfMemIff` moved to the mirror, `LinearEquiv.ofMemIff`, as four more isomorphisms use it.
- Flats are asked for only at the edges of `G`: in the lower bound this is the weaker hypothesis, and labels that are no edges carry no hinge.
