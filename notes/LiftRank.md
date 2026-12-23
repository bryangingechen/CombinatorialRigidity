# LIFT-RANK: does a general lift of a general flat picture have the general rank? (planning note)

**Status:** open since 2026-12-23 as Phase 48 (work log `notes/Phase48.md`), by the PI's word (`notes/Phase47.md`, *Decisions*). Queued by the PI on
2026-12-22. This note has the question, what is proved, and the plan. A research phase, one question in place of two
queued ones: ORIGAMI (`notes/Origami.md`) and IDENT-PANEL (`notes/IdeaBacklog.md`, Tier A). Editing discipline as for phase notes.

**PI, 2026-12-22:** asked "Shall I queue one research phase for the common statement, in place of separate ORIGAMI and IDENT-PANEL
phases? It would start by checking which steps of the pencil proof carry over. I'd put it after PENCIL-FIGURES.", answered: "OK,
thanks. Yes, let's proceed as you suggest."

## 1. The statement

A framework in 3-space has joints, bars and rigid flat bodies, each body on a set of joints. A *picture* `q` puts the joints in the
plane. A *lift* `a` of it gives every joint a height, so that the heights on each body are an affine function of the position.
The lifts of `q` are a vector space `V(q)`, which contains the affine functions, the *flat* lifts.

**The question.** Over an infinite field, does a general lift of a general picture have the rank of the framework with its joints in
general position in space, each body still rigid?

| case | what it is | known |
|---|---|---|
| the closed neighbourhoods of a graph | the lifted form of the pencil theorem (`pencil-lifting.tex`, `pencil-induction.tex`) | proved, Phase 40, and in every dimension, Phase 42 |
| blocks and holes on a sphere | ORIGAMI: generic rigid origami with flat faces | open |
| panels with any number of bodies at a hinge | IDENT-PANEL, Tanigawa's Problem 1 in a stronger form; the picture has hinges in place of joints | plane: mostly known; `d ≥ 3`: open |

**Evidence**: no exception in 19,600 computed cases (`notes/Origami.md`, *A study before the open*). None of them is a proof, and all have
at most 12 joints or bodies.

## 2. What is proved: the motions at a lift, computed in the plane

Let `q` be a picture in which the joints of no body are on one line, `a` a lift, and the characteristic not two. Let `S(q)` be the
self-stresses in the plane of the bars together with all pairs of joints of each body, and for `w` in `S(q)` and lifts `a`, `z` let
`w(a, z) = Σ w_uv (a_u − a_v)(z_u − z_v)`, a symmetric form in `a` and `z`. Then

    dim motions(q, a) = dim (motions of the picture in its plane) + dim {z ∈ V(q) : w(a, z) = 0 for every w ∈ S(q)}.

*Proof.* Write a velocity at a joint as `(u_v, z_v)`, `u_v` in the plane. In a rigid motion of a body the velocity is affine in the
position in space, and that is affine in `q_v` on the body, so `z` is in `V(q)`, and at every pair of the body, as at every bar,
`(q_u − q_v)·(u_u − u_v) = −(a_u − a_v)(z_u − z_v)`. Conversely, let `z` be in `V(q)` and `u` satisfy these equations. On a body the right side
is a quadratic form in `q_u − q_v`, so some affine `u′` satisfies them there; `u − u′` is then a motion in the plane of all pairs of the
body, so it is affine too; and an affine velocity that keeps the distances of joints not on one line is a rigid motion. For a given
`z` the equations are solvable in `u` exactly when every `w ∈ S(q)` vanishes on the right side, and two solutions differ by a motion in
the plane. ∎

The equations and the test by self-stresses are those of the second-order test (R. Connelly, W. Whiteley, Second-order rigidity and prestress
stability for tensegrity frameworks, *SIAM J. Discrete Math.* **9**(3) (1996) 453–491), here for the flat picture as a framework in space:
`w(z, z) = 0` for every `w` is the condition for the heights `z` to extend to second order. The formula has the first-order motions at `a` instead, by
the same form at two arguments. We have not looked for it in the literature.

*Check*: `python3 notes/scripts/lifts/genlift.py {origami,free} --formula --cases 1000 --seed 1`, no disagreement.

Flat lifts are in the kernel for every `a`, as a stress is in equilibrium. A stress of one body alone gives the
zero form on `V(q)`. Scaling `a` changes nothing, so a small lift is as good as a large one.

**The same formula holds for the general framework** (2026-12-23). Let `a` be general heights, not affine on the bodies. The joints are then in general
position in space, and the formula gives the motions of that framework, with the same `S(q)` and the same `V(q)`.

*Proof.* The joints of a body are in general position, so its rigidity is the equations at all its pairs. A motion is thus a pair `(u, z)` that satisfies the
equations at every bar and every such pair, and for a given `z` a solution `u` exists exactly when `w(a, z) = 0` for every `w ∈ S(q)`. It is left to
show that such a `z` is in `V(q)`. Take one body, and the stresses `w` of its own pairs. The heights `z` on the body with `w(a, z) = 0` for all of
these form a space of dimension `6 − 3 = 3`, as the body with its pairs has the six motions of a rigid body in space and three in the plane. It contains the affine
heights, so it is the space of affine heights. ∎

*Check*: the same command with `--general`, no disagreement.

So the two sides of the question are one formula at two kinds of heights. For heights `a` let `M(a)` be the bilinear form `(w, z) ↦ w(a, z)` on
`S(q) × V(q)`. **The question: is the rank of `M(a)` for a general `a` in `V(q)` the same as for general heights `a`?** It cannot be larger. `S(q)` and
`V(q)` are both spaces of the plane, with known counts, and no count in space is needed to compare the two ranks.

*A necessary condition.* Let `a` be general in `V(q)`, and take `w` with `w(a, ·) = 0` on `V(q)` and `z` in `V(q)` with `w'(a, z) = 0` for every `w' ∈ S(q)`.
If the two ranks are equal, then `w(b, z) = 0` for all heights `b`, as otherwise the rank would grow to first order from `a` towards `b`. For `b` in
`V(q)` this holds because `a` is general there. So the content is at heights `b` that are not lifts: `w` must be in equilibrium also with `z` as heights.

## 3. The first questions, in order

0. **One flat body**, with any bars and free joints: is the rank of `M(a)` the same at a general lift as at general heights? This is the smallest case
   for which this note has no proof. Look for it in the literature too: a body with its joints on one plane, and in the plane the case of joints on one line.
   - *As pins.* Take the body as the ground: does a framework of free joints, pinned at general points of one plane, have the rank that it has when
     the pins are general points of space? A projective map takes the plane to infinity. A bar from a joint `v` to the pin `p` then says that the velocity
     of `v` is normal to a vector `n_p`, the same for all joints at `p`.
   - *What is left to show.* Let `a` and `z` be zero on the body, as adding an affine function to either changes nothing. The necessary condition of §2 says that
     `h_p = Σ_v w_vp z_v` is zero at every pin `p`. For an affine function `c`, both `w(c, z)` and, as `a` is general, `w(c′, z)` are zero, where `c′`
     is `c` at the free joints and zero on the body. So `Σ_p h_p c(p) = 0`. With at most three pins in use this gives `h = 0`, and the question is trivial there,
     as three points are always on a plane. With four pins `h` is a multiple of their affine dependence. Is it zero?
   - *Computed*: no exception in 85,000 random graphs with 4 to 16 free joints and 4 to 9 pins (`notes/scripts/lifts/onebody.py`, with
     `--cases 60000 --seed 1`, and with `--cases 25000 --seed 2 --free 8 16 --pins 4 9`).
1. **Which steps of the pencil proof use that the bodies are closed neighbourhoods?** Read `pencil-lifting.tex` and `pencil-induction.tex` with a
   general family of bodies. The flat split (`lem:pencil-flat-split`) and the formula above should be compared: are they one statement?
2. **What is the general rank?** For joints in space with rigid bodies on any sets of joints there is no known count (with bars alone it is
   3-dimensional rigidity). So a proof cannot go through a formula for both sides in general. It could compare the two directly, by a
   deformation or by an induction that treats them alike. For identified hinges Tay's count is available, so that case may be easier.
3. **The formula for hinges**, by hand only: with panels `a_b` and hinges `λ_w` in the flat picture, the condition on `z` is that
   the products of the jumps of `a` and `z` across the hinges close up around every cycle. Write it out and test it as in §2.
4. **Larger and special cases by computer**: 12 to 30 joints; bodies that share three or more joints; pictures that are not general but have more lifts,
   as a cube's.

**Stop rule**: a recon of one or two sessions on questions 0 to 3, read-only, with a verdict: a route to a proof, a proof for identified hinges
only, or neither. No formalization is planned before that.
