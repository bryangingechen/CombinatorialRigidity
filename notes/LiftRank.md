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
| panels with any number of bodies at a hinge | IDENT-PANEL, Tanigawa's Problem 1 in a stronger form; the picture has hinges in place of joints | two panels at each hinge: proved (§2.3); more: open |

**Evidence**: no exception in 19,600 computed cases (`notes/Origami.md`, *A study before the open*), with at most 12 joints or bodies, nor in those of §2. The case of two panels
at each hinge is proved (§2.3).

## 2. What is proved: the motions at a lift, computed in the plane

Every body has at least three joints. Let `q` be a picture in which the joints of no body are on one line, `a` a lift, and the characteristic not two. Let `S(q)` be the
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
The condition is not sufficient: it excludes only a growth of first order.

The results of §§2.1 to 2.3 are from the first study (2026-12-23, `cloud/48-study`, `6d7dad1b`) and the coordinator, who has checked each proof below. Field:
infinite, of characteristic not two.

### 2.1 One flat body

*As pins.* Take the body as the ground: does a framework of `n` free joints, pinned at general points of one plane `P`, have the rank that it has when the
pins are general points of space? A projective map takes the plane to infinity. A bar from a joint `v` to the pin `p` then says that the velocity `m_v` is
normal to a vector `n_p`, the same for all joints at `p`. We say that the bars are *independent in space*, or *at the plane*, if their equations are, for pins
of the one kind or the other. At the plane implies in space. We also allow pins in general position off `P`. A *smallest example* is a set of `3n` bars,
independent in space and not at the plane, with `n` least; if there is an exception at all, there is one of these, as bars can be added (below).

**A smallest example has at least eight free joints, at most two pins at each, at least five bars at every one and exactly five at eight or more; and at least
four pins of `P` with two or more bars.**

*Proof.* *Adding bars.* All bars between free joints and to three pins (new ones if need be) have rank `3n` in both cases, as three points are always on a
plane. So bars that are independent in space extend to `3n`.
*Pins.* A joint with three pins is fixed: take it away and make it a pin off `P`. *A pin with one bar* does not matter: move it along the line of the bar to
`P`, and the equation changes by a factor. If at most three pins have two or more bars, take `P` through these, with all pins general in space, and move the
others to `P`. So the ranks agree then.
*Three or four bars at `v`.* `G − v` is independent in space, so also at the plane, as `n` is least. With three bars `v` can be put back in both cases. With
four, `G − v` has a one-dimensional space of motions in both cases. In space some two neighbours of `v` change their distance in it, as otherwise the four
bars at `v` would go to one rigid body and be dependent. So `G − v` with a bar at this pair is independent in space, hence at the plane, and the pair changes
its distance at the plane too. At most three neighbours are pins, as four bars to pins are dependent, so `x_v = Σ w_a a` for unique `w_a` with sum one, over
the neighbours `a`. The motion extends to `v` exactly when `Σ_{a<b} w_a w_b ℓ_ab = 0`, for `ℓ_ab = (a − b)·(ȧ − ḃ)`. As some `ℓ_ab` is not zero, this fails at
a general `x_v`, and the bars are independent at the plane, a contradiction.
*The count.* Let `d_v ≥ 5` be the number of bars at `v`. Counting the `3n` bars by their free ends gives `Σ_v (6 − d_v) = ` the number of bars to pins, at
least eight, and `6 − d_v ≤ 1`. ∎

**So the ranks agree in these cases:**
- at most three pins have two or more bars;
- every nonempty set of free joints has a joint with at most four bars to the set and the pins (the step at `v`, repeated);
- at most nine free joints, in characteristic 0: `smallbody.py` lists all 5,340 frameworks with eight that pass the conditions above and all 1,537,861 with
  nine, and finds no difference. (Independence at the plane is proved by a determinant modulo a prime; that the other 2,729 are dependent in space too rests
  on three random placements each.)
- the free part consists of rigid bodies joined by bars to each other and to the pins, where each end of a bar on a free body is a general point of it, used
  by no other bar. *Proof.* The equation of a bar between two bodies is a general decomposable element of `⋀²K⁴`, and that of a bar to the pin `p` one of `K⁴
  ∧ p`. Minors are linear in each row, and the decomposable elements span. So the rank is that of independent general elements of these subspaces, `min_F |E ∖
  F| + dim Σ_{e ∈ F} A_e` (Lovász; Tanigawa, arXiv:1010.5699, Theorem 2.1). The dimensions need of the pins at a connected part only `dim Σ_p K⁴ ∧ p`, which
  is 0, 3, 5, 6 for none, one, two, or three or more not on a line, coplanar or not. ∎ With free joints this fails, as all bars at `v` pass through `v`.

**In the plane, with the pins on one line, the ranks always agree**, by the same induction: a joint with at most three bars can be put back, and `Σ (4 − d_v)`
is the number of bars to pins, so there is one. In dimension `d` the step works up to `d + 1` bars and the count gives a joint with at most `2d − 1`. These
agree only for `d ≤ 2`.

**At a joint `v` with five bars** `G − v` has a two-dimensional space `M` of motions. Let `Σ δ_a a = 0`, `Σ δ_a = 0` be the affine dependence of the five
neighbours; no `δ_a` is zero. In a smallest example the bars at `v` are dependent at the plane for every position of `v`, and so one of these holds there:
- (i) `Σ δ_a ȧ = 0` and `Σ δ_a (a·ȧ) = 0` for every motion in `M`; or
- (ii) three neighbours are rigid to each other in `G − v`, so are the other two, `b` and `b′`, and `ℓ_ab′ = κ ℓ_ab` for the three `a` and all motions in `M`,
  with one constant `κ ≠ 0`.

*Proof.* For `m ∈ M` let `q_m(w) = Σ_{a<b} w_a w_b ℓ_ab` and `L_m(x) = x·Σδ_a ȧ − Σδ_a(a·ȧ)`. Then `q_m(δ) = 0`, and `m` extends to `v` at `x` exactly when
`L_m(x) = 0` and `q_m(w) = 0`, for one `w` with `Σ w_a = 1`, `Σ w_a a = x`, which can be chosen affine in `x`. For a basis of `M` the bars are dependent for
every `x` when `Q₁L₂ = Q₂L₁`. If both `L` are zero, this is (i). If they are proportional, some motion has `L = 0` and `Q = 0`, so it keeps all ten distances;
by minimality some motion does so in space, and extends to `v` there, a contradiction. Otherwise `L₁`, `L₂` are coprime and `Q_i = N L_i`, so all `q_m` vanish
on one hyperplane `h = 0` of `K⁵` with `h(δ) ≠ 0`, and `q_m = h λ_m`. There are no squares in `q_m`, so `λ_m` is zero where `h` is not. So the neighbours fall
into two sets, `ℓ_ab = 0` within each. As `Σ δ_b λ_{m,b} = 0` and `m ↦ λ_m` is injective, the set where `h = 0` has at least three members. If it has four,
they are rigid to each other at the plane, so in space, where four bars from `v` to them are dependent. If it has three, this is (ii). ∎

**Where it stops.** Minimality gives which sets of pairs `ab` are independent on `M`, and (i) is a linear relation between the `ℓ_ab` with coefficients that
depend on the positions. The same happens at a pin of `P` with two bars, to `v₁` and `v₂`: in a smallest example `G` without the pin has a two-dimensional
space of motions at the plane, with `m_{v₂} = γ m_{v₁}` for all of them, one scalar `γ`. *Can two free joints have this at the plane, in a graph with `3n − 2` bars that is
independent in space?* This is the smallest open form; a no would leave only examples with four pins of three bars, so `n ≥ 12`. More on the routes that were
tried (a pin moved to the plane, a joint moved to its neighbour, the ideal of the brackets of four pins, spanning trees), and a proof that the velocities
`m_v` of a smallest example are not on one line, are in the study's report, part 2.

*Computed*, with no exception: 85,000 random graphs with 4 to 16 free joints and 4 to 9 pins, 37,000 with 8 to 20 free joints, `3n` bars and at least five at
every free joint (`onebody.py`, `--five`), and 5,852 with eight to 18 built from `K_{4,6}`, `K_{5,5}`, bananas and the like that pass the conditions above
(`pieces.py`).

### 2.2 Any family of flat bodies

**What every lift puts on one plane is rigid.** *Let `A` be a set of at least four joints such that over a general picture every lift is affine on `A`. Then
the joints of `A` are rigid to each other in the general framework.*

*Proof.* Take four joints of `A`, `p` general in space, `m` a motion of the general framework, and `m_a = Ba + b` the affine map that agrees with it on the
four. Project along a direction `c`. The function `c·m` is affine on every body over the projected picture, which is general, so it is a lift, so it is affine
on the four joints there. Their projections have one affine dependence `Σ δ_a = 0`, `Σ δ_a a = c` (up to a factor), so `0 = Σ δ_a (c·m_a) = c·Bc`. This holds
for all general `c`, so `B` is skew, and `m` is a rigid motion on the four. ∎ (`forced.py`: 4,754 such sets of four, all rigid.)

**Two reductions.** *Take an exception with the fewest joints, and delete the bars that are redundant in the general framework. Then a joint in no body has at
least five bars, and a joint in exactly one body at least two.*

*Proof.* Let `v` be in no body. Then a general lift is a general lift of `G − v` with `v` anywhere. With at most three bars they count in both cases. With
four, some two neighbours change their distance in `G − v` in the general framework, hence at the lift, by minimality. If the four neighbours are not on one
plane at the lift, the step of §2.1 applies. If they are, every lift puts them there, so they are rigid to each other in the general framework, and the four
bars are dependent, a contradiction. Now let `v` be in the body `B` only. With no bar it can go. With one bar, to `u`: `u` is not rigid to `B` in the
framework without `v`, in general, hence at the lift by minimality, and it is off the plane of `B` there, as otherwise it would be rigid to `B` in general. So
some motion moves `u` against `B`, by `r ≠ 0`, and `(x − u)·r ≠ 0` for some `x` on the plane of `B`. So the bar counts in both cases. ∎

What is left are joints in two or more bodies, where taking a joint away changes `V`, and the two obstacles of §2.1.

**The proof of the pencil theorem does not carry over**, for two reasons (the table is in the study's report, part 3). There is no general rank to aim at, as
with joints it contains the rigidity of bar frameworks in 3-space. And there need be no small piece to take away: a sparse graph has bodies of degree two, and
a family of flat bodies has nothing in their place. What does carry over: regular pictures, the rank of the flat picture, gluing at a cut, and long chains.
`lem:pencil-flat-split` is a part of the formula of §2: its count at `a = 0`, and the kernel at every lift.

### 2.3 Panels at hinges

*Setting.* A hinge `h` has a line `λ_h = 0` in the flat picture, `λ_h` an affine function on the plane, and any number of panels. A lift gives each panel `b`
an affine function `a_b`, with `a_b − a_{b′}` a multiple of `λ_h` for `b`, `b′` at `h`. The affine functions are a `K³`; `V` is the space of lifts.

**The formula.** The motions of the framework at `a` are the pairs `(z, P)`, with `z ∈ V` and a vector `P_b ∈ K³` for each panel, such that `P_b − P_{b′} =
(z_b − z_{b′}) × a_h` for `b`, `b′` at `h`, with `a_h` the function `a_b` of any panel at `h`. So `dim motions = 3 + dim {z ∈ V : such a P exists}` for a
connected structure.
*Proof.* The vertical velocity of a screw is an affine function `z` of the position in the plane, and its horizontal velocity at height zero is a rigid motion
`P` of the plane; both are a `K³`. The screws of the rotations about the line over `λ = 0` at height `a` are the multiples of `(λ, λ × a)`. ∎ The same holds
for hinges at any heights `a_h`, which are general lines of space, with the same `V`. So the question is again about one form at two kinds of heights.
(`hingeform.py`: 7,000 structures, right in all, and no difference of the ranks.)

**With at most two panels at each hinge the answer is yes** (2026-12-23, the coordinator; no second reader yet). *Let the lines `λ_h` be general and `a` a
general lift. Then the panel framework has the rank of the general body-hinge framework of the graph `G`, `6(|V| − 1) − def₃(G)`.*

*Proof.* By the count for bodies pinned in the plane, `dim V = 3 + def₂(G)`. Put two panels in one class if every lift gives them the same plane, and let `G′`
be the graph of the classes. All lifts of `G` are lifts of `G′`, so `def₂(G′) = def₂(G)`. Let `Q` be a partition of `G′` of largest planar value. The lifts
that are constant on the parts of `Q` have dimension at least `3|Q| − 2e(Q) = 3 + def₂(G′)`, so they are all lifts. So `Q` has single classes only, and `dim V
= 3|V(G′)| − 2|E(G′)|`. So the pairs `(λ, a)` over general `λ`, each `λ_h` up to a factor, have dimension `3|V(G′)|`. As `a_b ≠ a_{b′}` at every edge of `G′`,
`a` determines `λ`. So a general lift is a general point `a` of `(K³)^{V(G′)}`: its panels, one for each class, are general planes, and `G′` is simple. By the
theorem of Katoh and Tanigawa at general panels (`thm:panel-generic-rank`) they have `6 + def₃(G′)` motions. The value of the partition of `G` into classes is
`def₂(G′) = def₂(G)`, the largest, so each class has planar deficiency zero, or it could be refined. So by the formula at a flat lift each class is rigid with
its panels on one plane. So the lift has `6 + def₃(G′)` motions. This is at most `6 + def₃(G)`, the number of the general framework, as `G′` comes from a
partition of `G`, and no lift has fewer. ∎

**With more panels at a hinge** the same argument, with the count for identified hinges (Tay; Tanigawa, Corollary 5.1), would leave the structures where no
two panels coincide and the hinges are independent conditions: a general lift is then a general configuration of points `a_b` in space with the panels of each
hinge on one line. *To check*: the count in the plane. For these the question is Tanigawa's Problem 1. For `B` the set of panels and `|h|` the number of
panels at `h`, they have `Σ_h |h| ≤ 2 Σ_h (|h| − 1) ≤ 3|B| − 4` if some lift is not flat, so some panel has at most two hinges, as in the proof of Katoh and
Tanigawa.

A motion with `z = a` exists exactly when `Σ a_i × a_{i+1} = 0` around every cycle of panels. So if `dim V = 4`, where `a` is the only lift up to flat ones
and scaling, the framework is rigid as soon as one closed polygon of panels has a vector area that is not zero. This is the first case with content.

## 3. What is left

The verdict of the first study: no route to a proof of the whole statement, no counterexample, and proofs in the cases above.

1. **Panels at hinges, any number at each** (Tanigawa's Problem 1). The best next target: both ranks have counts, and the case of two panels is a theorem.
   First the case `dim V = 4`; then a panel with two hinges, where one takes the panel away and compares.
2. **One flat body**: the pin with two bars (§2.1, *Where it stops*). The case with one pin at every free joint is a question that Jackson, Nixon and Tanigawa
   pose (§4).
3. **Many flat bodies**, with ORIGAMI as a case: joints in two or more bodies. No approach yet.

**Stop rule**: a recon of one or two sessions, read-only, with a verdict. The first was on 2026-12-23. No formalization is planned before a verdict.

## 4. Literature

Read by the study; the statements marked * were compared with the paper by the coordinator.

- * Y. Eftekhari, B. Jackson, A. Nixon, B. Schulze, S. Tanigawa, W. Whiteley, Point-hyperplane frameworks, slider joints, and rigidity preserving
  transformations, arXiv:1703.06844. Corollary 2.4, every `d`: a graph has a rigid realization with a given set of joints on a hyperplane if and only if it
  has one as a point-hyperplane framework, with these joints as the hyperplanes. Theorem 4.1 has a count for given normals at `d = 2`. For `d ≥ 3` it has no
  count.
- * B. Jackson, A. Nixon, S. Tanigawa, An improved bound for the rigidity of linearly constrained frameworks, arXiv:2005.11051. Theorem 3.2: with at least
  `⌊d/2⌋` general linear constraints at every joint, a count. §4, question 1: to extend it to constraints that are not general, open for `d ≥ 3`. §2.1 with
  one pin at every joint is a case.
- * J. Cruickshank, H. Guler, B. Jackson, A. Nixon, Rigidity of linearly constrained frameworks, arXiv:1804.00411. §6, remark 3: the same question, for given
  directions in dimension `d ≥ 3`, is open.
- N. Katoh, S. Tanigawa, arXiv:1109.0787, Theorem 6.3: a count for body-bar frameworks with bodies pinned at given points, in which coplanar pins cost
  nothing. The fourth case of §2.1 is of this kind.
- * S. Tanigawa, arXiv:1010.5699, Corollary 5.1 (Tay) and Problem 1, which he calls unsolved even in the plane.

No theorem on bar frameworks in 3-space with given coplanar pins was found.
