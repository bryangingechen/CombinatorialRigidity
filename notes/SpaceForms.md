# SPACE-FORMS — rigidity on the sphere and in hyperbolic space (planning note)

**Status:** queued by the PI on 2026-12-23 as a long-term project, beside Phase 48. Two parts, each its own phase: **SPACE-JOINTS**
(joints and bars; closed 2026-12-23 as Phase 49, all six items below, work log `notes/Phase49.md`) and **SPACE-BODIES** (bodies and hinges, the molecular and pencil theorems; to be planned next).

## The idea

Infinitesimal rigidity does not depend on the metric. A framework of joints and bars, or of bodies and hinges, has the same space of motions in Euclidean space, on the
sphere `S^d` and in hyperbolic space `H^d`, if its points are the same points of projective space. So each theorem of the library on generic rigidity
holds in the three geometries, and one lemma carries it over. **All of this is known** (*Whose results*). New is only that it is in Lean.

A geometry is a symmetric invertible matrix `p` of order `d + 1`: `p = 1` is the sphere `x ⬝ p x = 1`, and `p = diag(1, …, 1, -1)` is hyperbolic space, one sheet of
`x ⬝ p x = -1`. The distance of `x` and `y` is a function of `x ⬝ p y`.

## SPACE-JOINTS: the statements

1. **Rigid fields.** The fields of velocities on `K^d` that change no distance to first order are `x ↦ Ω x + t`, with `Ω` alternating. They have dimension `d(d+1)/2`.
2. **Fields that keep a form.** Let `X` span `K^(d+1)`. A family of vectors `v x`, `x ∈ X`, with `v x ⬝ p x = 0` and `v x ⬝ p y + x ⬝ p (v y) = 0` for all `x`, `y` in `X`
   is `x ↦ M x` for exactly one matrix `M` with `p M` alternating. No linearity and no continuity is assumed. The sphere and one sheet of hyperbolic space span.
   A lemma on the derivatives of `arccos` and `arcosh` says why the condition is "no distance changes". (The first condition follows from the second unless `2 = 0`.)
3. **Joints and bars.** The motions of the joints `x v ∈ K^d` are the `u` with `(x a - x b) ⬝ (u a - u b) = 0` for each bar. In the geometry of `p`, joints `y v ∈ K^(d+1)`: `u v ⬝ p (y v) = 0` and
   `u a ⬝ p (y b) + y a ⬝ p (u b) = 0` for each bar. **Theorem:** `u v ↦ p⁻¹ (u v, - u v ⬝ x v)` is an isomorphism from the first space, for the joints `x v`, to the second, for the joints
   `(x v, 1)`, and it takes the motions of the whole space to motions of the whole space. Any field, any points, also infinitely many. Other multiples of `(x v, 1)` give the same dimension; so does
   a projective map of `K^d` that takes no joint to infinity.
   *The proof* goes through a space without a metric: the families `w` with `w v ⬝ y v = 0` and `w a ⬝ y b + w b ⬝ y a = 0`. In the geometry of `p`, `w v = p (u v)`; in
   `K^d`, `w v = (u v, - u v ⬝ x v)`.
4. **The library's frameworks.** The kernel of `SimpleGraph.RigidityMap` is the first space, over `ℝ`. So a graph is generically rigid in `ℝ^d` iff some framework on
  `S^d` has at most `d(d+1)/2` motions, and iff some framework on `H^d` has.
5. **Laman's theorem on `S²` and on `H²`**: a graph on at least two vertices has an infinitesimally rigid framework there iff it contains a Laman graph on all its vertices.
6. If short: the generic rigidity matroid is the same in the three geometries, and the rank of the square of a graph (`d = 3`) holds in `S³` and `H³`.

"Rigid" in 3 and 5 is the strong meaning: every motion of the joints is one of the whole space. The library's `IsInfinitesimallyRigid` bounds the dimension; the two agree
if the vectors `(x v, 1)` span at least a hyperplane, and in the plane for at least two vertices. State this lemma.

## Commits

Folder `CombinatorialRigidity/SpaceForms/`, namespace `CombinatorialRigidity.SpaceForms`. Existing Lean files touched: `Molecular/Extensor.lean` (commit 2) and the
imports. No existing statement changes.

| | commit |
|---|---|
| 1 | Open the phase: the checklist of `PHASE-BOUNDARIES.md`, and the chapter `space-forms.tex` with all nodes red, statements and proofs in full, the credit in its introduction |
| 2 | `homogenize` in a file of its own, so that joints do not import exterior powers; alternating matrices (the mirror, `Mathlib/LinearAlgebra/Matrix/`): the submodule, its dimension, a family with `w i ⬝ x j` alternating is `w i = A (x i)` for one `A`, zero on a hyperplane is zero |
| 3 | `RigidFields.lean`: item 1 |
| 4 | `Distance.lean`: item 2 |
| 5 | `Joints.lean`: item 3 |
| 6 | `Framework.lean`: item 4, and the lemma on the two meanings of "rigid" |
| 7 | `Laman.lean`: item 5 |
| 8 | Item 6 if it is short, otherwise a line on why not; the close |

## Decisions

- **The PI, 2026-12-23**: known theorems on rigidity in space forms go into the library, commit by commit, like any other phase; the prior work is checked with care and cited.
- **Coordinator, the same day**, revisable: (a) alternating matrices are a submodule of our own, `A ∈ alternating` iff `Aᵀ = -A` with zero diagonal, as Mathlib has only
  alternating *forms*; one lemma says that it is
  `(Matrix.toBilin' A).IsAlt`. (b) Fields are given by tangency, with `p` only; the inverse matrix does not occur in a definition. (c) The space without a metric is called `projectiveMotions`.
  (d) Any field where that costs nothing; `ℝ` for `S^d`, `H^d` and the library's frameworks.

## Whose results

Checked on 2026-12-23. *Read* is what the coordinator has opened; *via* is known through the paper named.

- **I. Izmestiev, Projective background of the infinitesimal rigidity of frameworks, Geom. Dedicata 140 (2009), 183–203** (*read*): Theorems 1 and 2, projective
  invariance and the passage to curved space, for frameworks, in every dimension, by statics.
  Our proof is the dual one, by velocities. He sorts out the credit: projective invariance was stated by W. J. M. Rankine, Phil. Mag. (4) 26 (1863), 387–388, and proved
  by H. Liebmann, Münch. Ber. 50 (1920), 197–227 (for the least number of bars), and R. Sauer, Math. Ann. 110 (1935), 464–472, and 111 (1935), 71–82;
  curved space is due to A. V. Pogorelov (Extrinsic Geometry of Convex Surfaces, AMS 1973, for smooth surfaces) and Yu. A. Volkov, Zap. Nauchn. Sem. LOMI 45 (1974), 63–67,
  in Russian (all *via* Izmestiev; Volkov's paper also seen on Math-Net).
- F. V. Saliola, W. Whiteley, Some notes on the equivalence of first-order rigidity in various geometries, arXiv:0709.3354 (2007) (*read*): `S^n`, `H^n` and the exterior
  of the hyperbolic ball, by maps on the velocities.
- I. Izmestiev, Statics and kinematics of frameworks in Euclidean and non-Euclidean geometry, IRMA Lect. Math. Theor. Phys. 29, EMS 2019, 191–233 (*read*): a survey, Theorems A to C.
- That Laman's theorem holds on `S²` and `H²` follows, and is known. The planar theorem: H. Pollaczek-Geiringer (1927), G. Laman (1970), as in the chapter on Laman's theorem.
- For SPACE-BODIES: A. Nixon, B. Schulze, W. Whiteley, Rigidity through a projective lens, Appl. Sci. 11 (2021), 11946 (*read*, Sections 9 and 10): body-hinge frameworks
  and the molecular theorem in every metric, with the reason, not written out.

## SPACE-BODIES (not planned in detail)

The motions of a framework of bodies and hinges are families in the exterior square of the dual of `K^(d+1)`, with jumps in the line of each hinge. No metric occurs, and
a matrix `q` of corank at most one turns them into fields of velocities in its geometry,
the Euclidean one with `q = diag(1, …, 1, 0)`. So the theorems of Tay and Whiteley, of Katoh and Tanigawa and the pencil theorem hold in every geometry, and on the sphere
polarity exchanges panels and atoms.
Known pitfalls: a hinge at infinity has no points in `K^d`, so the bridge to velocities there asks that no hinge is at infinity.
