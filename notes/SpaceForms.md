# SPACE-FORMS — rigidity on the sphere and in hyperbolic space (planning note)

**Status:** queued by the PI on 2026-12-23 as a long-term project, beside Phase 48. Two parts, each its own phase: **SPACE-JOINTS**
(joints and bars; closed 2026-12-23 as Phase 49, all six items below, work log `notes/Phase49.md`) and **SPACE-BODIES** (bodies and hinges, the molecular and pencil theorems; planned below; open as Phase 50, work log `notes/Phase50.md`).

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

## SPACE-BODIES: the statements

`G` is a multigraph on finite types of bodies and hinges, `d ≥ 2`, `D = d(d+1)/2`. Points are vectors of `K^(d+1)`, as in Phase 49. A hinge `e` is a subspace `H e` of dimension `d - 1`;
its points in a geometry are the points of the geometry in it. A body moves by a field of velocities that changes no distance to first order, and the fields of two bodies agree on their hinge.

1. **Screws are alternating matrices.** `S ↦ Φ S` with `y ⬝ (Φ S) x = vol (S ∨ x ∨ y)` is a linear isomorphism from `ScrewSpace K k` to `alternating (Fin (k + 2)) K`. If `C` is the extensor of `k`
   independent vectors, the kernel of `Φ C` is their span, and every alternating matrix that is zero on this span is a multiple of `Φ C`.
   (Complete the vectors to a basis by `u`, `v`: an alternating matrix that is zero on them is determined by `u ⬝ A v`.)
2. **The space without a metric:** families `A a`, `a` a body, of alternating matrices with `A a x = A b x` for each link `e` of `a` and `b` and all `x ∈ H e`. For a framework `F` of the library whose
   extensors at the links are nonzero and decomposable, and `H e` the kernel of `Φ (C e)`, `Φ` at each body is an isomorphism from `F.infinitesimalMotions` to this space.
3. **Velocities.** *In the geometry of `p`, on a set `X` that spans `K^(d+1)`:* families `v a ∈ formFields p X` with `v a = v b` on `X ∩ H e`. If `X ∩ H e` spans `H e` at each link, `formFieldsEquiv` at each
   body is an isomorphism from the space without a metric. *In `K^d`:* a hinge is an affine subspace `ℓ e`, not empty, of dimension `d - 2`; families `v a ∈ rigidFields K d` with `v a = v b` on `ℓ e`; the
   isomorphism is `rigidFieldEquiv` at each body, for `H e` the span of the `(x, 1)`, `x ∈ ℓ e`. In both cases the constant families correspond.
4. **Moving a framework.** An invertible matrix takes `H` to a family with isomorphic motions. For finitely many nonzero vectors `z i` there is one that takes all of them to vectors with last
   coordinate not `0` (Phase 49, over `ℝ`; `K` infinite is enough), and over `ℝ` one that takes all of them to `x` with `x ⬝ (lorentz d) x < 0`. A subspace is spanned by its points on `S^d`; by its points on `H^d`, if it contains such an `x`
   (add small multiples of the other vectors to it); and by the `(x, 1)` in it, if its last coordinate is not `0` throughout.
5. **The theorems**, in `K^d` for every infinite field `K`, and on `S^d` and in `H^d`, for every `G` with at least one body, all bodies in `V(G)`:
   - (a) the motions of every framework have dimension at least `D + def(G̃)`;
   - (b) `d ≥ 2`: some framework in which the hinges of each body lie in one hyperplane has exactly this dimension (Katoh and Tanigawa's Theorem 5.6);
   - (c) `d ≥ 3`: some framework in which, moreover, the hinges of each body contain a common flat of dimension `d - 3` of the hyperplane (the pencil theorem). In `H^d` all these flats have points.
   - So the molecular conjecture holds in the three geometries: if some framework on `G` is rigid, then one with panels is, and for `d ≥ 3` one with pencils.

   The statements in `K^d` say nothing of screws, extensors or matrices: only velocities, affine subspaces and the count. They are the library's main theorems in a form that can be read
   without its definitions, and this is the first gain of the phase.

*Proof of 5.* (a): choose a basis of each `H e`; items 1 to 3 and `BodyHingeFramework.screwDim_add_deficiency_le_finrank_infinitesimalMotions`. (b), (c): `Graph.graded_pencil_realization_theorem` (its case `m = 0` is (b) for `d = 2`, and (c) contains (b) for `d ≥ 3`) gives extensors, normals and
subspaces; the kernels `H e` lie in the hyperplanes and contain the flats, by item 1. Choose a nonzero vector in each `H e` and, for `d ≥ 3`, in each flat, and move all of them (item 4). The hyperplanes move by the inverse transpose.

## SPACE-BODIES: commits

Chapter `space-bodies.tex` (`sec:space-bodies`), after `space-forms.tex`; files in `SpaceForms/`. No existing statement changes.

| | commit |
|---|---|
| 1 | Open the phase: the checklist of `PHASE-BOUNDARIES.md`, and the chapter with all nodes red, statements and proofs in full, the credit in its introduction |
| 2 | `Screws.lean`: item 1 |
| 3 | `Bodies.lean`: item 2 |
| 4 | `BodyVelocities.lean`: item 3 |
| 5 | `BodyPosition.lean`: item 4 |
| 6 | `Molecular.lean`: item 5 in `K^d` |
| 7 | the same file or a second one: item 5 on `S^d` and in `H^d` |
| 8 | The close, with the rows for `formalization.yaml` and their witnesses |

**Decisions** (coordinator, 2026-12-23, revisable): (e) two bodies at each hinge, as everywhere in the library. (f) A framework in a geometry is given by the subspaces `H e`, not by sets of points; the condition that the points span `H e` is a
hypothesis at the links, and it is a lemma for `S^d`. (g) Bodies without a hinge are allowed, with any panel. (h) If a statement of item 5 is shorter with a predicate for "panel" or "pencil", define it once for subspaces and once for `K^d`, with a lemma that they correspond.

**Credit.** That these theorems hold in every metric with the same projective geometry is said by Nixon, Schulze and Whiteley (2021, Section 10), with the reason, not written out. The theorem on general hinges: Tay, and Whiteley, as in the chapter on bodies and
hinges. Panels: conjectured by Tay and Whiteley, proved by Jackson and Jordán for `d = 2` and by Katoh and Tanigawa for all `d`. Pencils: this library. That the motions of a body are the elements of an exterior square, and that a hinge is a line there, is classical (Crapo and Whiteley 1982, as cited in the chapters).

**Known pitfalls:** a hinge at infinity has no points in `K^d`, so the bridge asks that no `H e` is at infinity. `ScrewSpace K k` has `d = k + 1`. The deficiency is taken at `n = d`. In `H^d` the points have last coordinate `> 0`.
