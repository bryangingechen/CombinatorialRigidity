# Study of LIFT-RANK (Phase 48, item 1)

## Verdict

**None for the whole statement, and none for one flat body in general. No counterexample.** What was found:

1. One flat body is **proved** in four cases (part 2): at most three pins with two or more bars; every set of free joints has a joint with at most four
   bars; the free part consists of rigid bodies whose bars have ends of their own; at most nine free joints (proof and an exhaustive computation).
2. For **any** family of flat bodies, two reductions are proved (part 3): a smallest exception has at least five bars at every joint in no body, and at least
   two at every joint in exactly one body. They rest on a new lemma: joints that every lift puts on one plane are rigid to each other in the general framework.
3. The formula of §2 holds for panels at hinges, proved and tested (part 4). There the general rank has a count, so that case is the best next target.
4. The obstacle: at a joint with five bars, or a pin with two, a *sum* of products of smaller determinants must not vanish. Induction gives which terms
   are zero, not their proportions. The smallest form is at the end of part 2. A close question is posed as open in the literature (JNT below).

Labels: **[P]** proved here, **[R]** read in a source, **[C]** computed, **[E]** only expected. All proofs are for an infinite field `K` of characteristic not two.

---

## Part 1. Check of §2 and §2.1

**The formula of §2 is correct [P].** I derived it again, step by step. On a body `a_u − a_v = α·(q_u − q_v)` and `z_u − z_v = ζ·(q_u − q_v)`, so the right side is
`−xᵀαζᵀx` at `x = q_u − q_v`, and `u′(q) = −½(αζᵀ + ζαᵀ)q` solves it. This is where characteristic two is excluded. An affine velocity that keeps the distances of three
joints not on a line agrees there with a rigid motion, and so at all joints of the body, as these are coplanar. The form for general heights is
correct too, and so is the comparison of the ranks of `M(a)`, since `S(q)` and `V(q)` are the same on both sides.

**The reduction of §2.1 to five bars is correct [P]**, and so are the formula for `ℓ_ab` and the count. **I found no false statement.** Missing or worth adding:

| place | what is missing |
|---|---|
| §2 | Every body has at least three joints. A body with exactly three may be replaced by three bars: flatness says nothing there. |
| §2, *necessary condition* | It is necessary only. `w(b, z) = 0` on the two kernels excludes growth of the rank to first order from `a`, not to higher order. |
| §2.1, count | "Six motions" needs `n ≥ 3` free joints. For `n ≤ 2`, five bars at a joint would mean four bars to pins there, which are dependent. |
| §2.1, five bars | The case that one motion of `M` keeps *all* ten distances of the five neighbours is not named. Minimality excludes it (below). |
| §2.1, (ii) | `κ = 0` and `κ = ∞` (four neighbours rigid to each other) are excluded by minimality in the same way. |
| §2.1, five bars | The proof needs all five `δ_a ≠ 0`. True: at most three neighbours are pins, so no four neighbours are coplanar. |
| §2.1 | "At least six joints with five bars" can be improved to **eight** (part 2, A). |

**Proof of "(i) or (ii)" in full [P].** Let `M` be the two-dimensional space of motions of `G − v`. For `m ∈ M` put `q_m(w) = Σ_{a<b} w_a w_b ℓ_ab(m)`, a quadratic form on
`K⁵`. Direct computation gives, with `s = Σ w_a`, `q_m(w) = s Σ w_a a·ȧ − (Σ w_a a)·(Σ w_a ȧ)`. So `q_m(δ) = 0`, and for `Σ w_a = 1`, `Σ w_a a = x` the polar form is
`B_m(w, δ) = −L_m(x)`, where `L_m(x) = x·Σδ_aȧ − Σδ_a a·ȧ`. The motion `m` extends to `v` at `x` exactly when `q_m(w(x)) = 0` and `L_m(x) = 0`, where `w(x)` is one
choice, affine in `x`. For a basis `m₁, m₂` write `Q_i`, `L_i`. The bars at `v` are dependent for every `x` exactly when `Q₁L₂ = Q₂L₁` as polynomials.

- `L₁ = L₂ = 0`: this is (i).
- `L₁, L₂` proportional, not both zero. Change the basis so that `L₂ = 0 ≠ L₁`. Then `Q₂ = 0`, so `q_{m₂} = 0` on all `w`, and `m₂` keeps all ten distances. The ten pairs have
  rank at most one on `M` at the plane, so also in space by minimality. Then some motion in space keeps the five neighbours rigid and extends to `v`: a contradiction.
- `L₁, L₂` not proportional. Two affine functions that are not proportional are coprime, so `Q_i = N L_i` with one polynomial `N` of degree at most one. With `w′(x) = w(x) + N(x)δ`,
  `q_m(w′(x)) = 0` for all `m` and `x`. So all `q_m` vanish on one hyperplane `h = 0` of `K⁵` with `h(δ) ≠ 0`, and `q_m = h λ_m`. The form has no squares, so
  `h_a λ_{m,a} = 0`. Let `A = {a : h_a ≠ 0}`. Then `ℓ_ab = 0` inside `A` and inside its complement, and `ℓ_ab = h_a λ_{m,b}` for `a ∈ A`, `b ∉ A`. From `q_m(δ) = 0`,
  `Σ_{b∉A} δ_b λ_{m,b} = 0`. As `m ↦ λ_m` is injective on the two-dimensional `M` and all `δ_b ≠ 0`, the complement has at least three elements. So `|A|` is 1 or 2. `|A| = 2` is
  (ii). `|A| = 1` has four neighbours rigid to each other at the plane, hence in space, where four bars from `v` to them are dependent: a contradiction. ∎

---

## Part 2. One flat body

Setting as in §2.1: `n` free joints, pins on a plane `P`, the body is the ground. "In space" means general pins, "at the plane" general pins of `P`. A *smallest example* is a set
of `3n` bars, independent in space and dependent at the plane, with `n` least. It is useful to **allow further pins in general position**, off `P`. All of §2.1 stays true with
them, and a joint with three pins can then be removed too: it is fixed, so it becomes a general pin. So in a smallest example **every free joint has at most two pins [P]**.

### In the plane, with the pins on one line [P]

The same induction proves everything there, without a known count. Let `2n` bars be independent for general pins and dependent for pins on a line, `n` least. If `d_v` is the number of
bars at `v`, then `Σ(4 − d_v)` is the number of bars to pins. It is at least three when `n ≥ 2`, as the free joints alone have three motions. So some joint has at most three bars (for `n = 1` it has two).
With two bars it can be put back, as it is not on the line of its two neighbours. With three, `G − v` has one motion, some two neighbours change their distance in it in general position, hence on the line by
minimality. At most two neighbours are pins, so the three neighbours are not collinear, and `Σ w_a w_b ℓ_ab ≠ 0` at a general `x_v`. ∎

In dimension `d` the step works for joints with at most `d + 1` bars, and the count gives one with at most `2d − 1`. **These agree only for `d ≤ 2`.** That is the whole difference between the plane and space.
A count for the plane is [R] Theorem 4.1 of Eftekhari et al. below.

### A. At most three pins with two or more bars [P]

*Then the ranks agree, for any bars.* Take all pins general in space, and a general plane `P` through the at most three pins with two or more bars. A pin `p` with one bar, to `v`, can be moved along the line `vp` to `P`: the row of
the bar only changes by a factor. The new pins are general on `P`. ∎

So a smallest example has at least four pins of `P` with at least two bars each. Hence at least eight bars go to pins, and as `Σ(6 − d_v)` is that number and each term is at most one, **`n ≥ 8`, and at least
eight joints have exactly five bars**.

### B. Few bars [P]

If every nonempty set `X` of free joints has a joint with at most four bars to `X` and the pins, the ranks agree. This is the step of §2.1, repeated: after the reduction to independent bars, a joint with at most two bars is trivial.

### C. Free rigid bodies [P]

*Let the free part consist of rigid bodies `C_1, …, C_k`, joined to each other and to the pins by bars, where each end of a bar on some `C_i` is a general point of `C_i` used by no other bar. Pins may have any number of bars.
Then the rank at the plane is the rank in space.*

*Proof.* Write points as vectors of `K⁴`. The row of a bar between `C_i` and `C_j` is `(x ∧ y) ⊗ (e_i − e_j)`, a general decomposable element of `A = ⋀²K⁴ ⊗ (e_i − e_j)`. That of a bar from `C_i` to the pin `p` is
`(x ∧ p) ⊗ e_i`, a general element of `A = (K⁴ ∧ p) ⊗ e_i`. Every minor is linear in each row, and the decomposable elements span `⋀²K⁴`. So the rank is that of independent general elements of the subspaces, which by Lovász's theorem
([R], Tanigawa, Theorem 2.1) is `min_F |E ∖ F| + dim Σ_{e∈F} A_e`. The bars of `F` between bodies split the bodies into components `Y`, and the sum has dimension `Σ_Y (6(|Y| − 1) + s_Y)`, where
`s_Y = dim Σ_p K⁴ ∧ p` over the pins `p` that `F` joins to `Y`. That is 0, 3, 5, 6 for zero, one, two, or at least three pins not on a line. **It is the same whether the pins are coplanar or not.** ∎

A theorem of the same kind, for given pins, is [R] Katoh and Tanigawa, Theorem 6.3 (below). The proof fails for free *joints*: the bars at `v` all pass through `v`, so they are not independent general elements.

### D. At most nine free joints [P and C]

By A and §2.1 a smallest example with `n = 8` has five bars at every joint and four pins with two bars each. With `n = 9` it has nine bars to pins and five at every joint, or eight bars to pins, one joint with six
bars and eight with five. The pins have degrees 2,2,2,2 or 3,2,2,2 or 2,2,2,2,1. (A ninth pin bar that goes to a pin off `P` is covered, as in A.) `study/smallbody.py` lists all these frameworks: all graphs of the free joints up to
isomorphism, and all ways to join the pins, at most two at a joint.

| command | graphs | frameworks | independent at the plane | dependent in space too | differ |
|---|---|---|---|---|---|
| `python3 study/smallbody.py 8` | 252 | 5,340 | 5,330 | 10 | 0 |
| `python3 study/smallbody.py 9 --part i/16`, `i = 0..15`, summed | 16,640 | 1,537,861 | 1,535,142 | 2,719 | 0 |

A nonzero determinant modulo `2³¹ − 1` is a proof of independence in characteristic 0. "Dependent in space too" is by random placements (three each), so it has a negligible, not a zero, chance of error. With that proviso **the statement holds
for one flat body with at most nine free joints, in characteristic 0**. The enumeration was checked against the known numbers of graphs on 6 and 7 vertices (156 and 1,044) and of 4-regular graphs on 8 vertices (6).

### E. The velocities in a smallest example are not on one line [P]

This uses that the *free* joints are general, which §2.1 does not exploit. Put `P` at infinity; a bar from `v` to the pin `p` says `n_p·m_v = 0`. Let `R(p)` be the matrix, `w` a dependence of its rows and `m` a motion, both rational in the positions.
Differentiating `w R m = 0` gives `w R′ m = 0` for every change of the positions, as `wR = 0` and `Rm = 0`. For a move of the free joint `v` this says

    Σ_u w_uv (m_v − m_u) = 0   (sum over the free neighbours u of v).        (*)

So **`w` is in equilibrium also with the velocities as positions**. A move of a pin on `P` gives `Σ_v w_vp m_v = 0` at every pin `p`.

*Claim: in a smallest example the vectors `m_v` do not all lie on one affine line.* Suppose `m_v = a + s_v b`. If all `s_v` are equal, `m` is a translation orthogonal to at least four general `n_p`, so zero. Let `E′` be the bars between free joints with
`s_u ≠ s_v`. They are orthogonal to `b`.
1. If `w = 0` on `E′`, then `w` lives on the classes of equal `s`, and one class with its pins is a smaller example. So `w ≠ 0` somewhere on `E′`. By (*) each joint on a bar of `E′` with `w ≠ 0` is on another, so these bars contain a cycle. The bars of a cycle
   of length at least four span `K³` at general positions, but all are in `b^⊥`. So it is a triangle `v₁v₂v₃`. Any other bar has a direction outside the plane of the triangle. So `E′` is this triangle.
2. A smallest example is connected, so without the triangle it has three pieces `X_1, X_2, X_3`, each moving by a translation `m_i = a + s_i b`, at most one of them zero. Let `f_i` be the dimension of the motions of `X_i` with its pins, the same in space and at the plane, as `X_i` is smaller. As
   `3n − 3` bars are in the pieces, `f_1 + f_2 + f_3 = 3`. If `m_i ≠ 0`, the pins of `X_i` have normals orthogonal to `m_i`, so there are at most two, and `f_i ≥ 1`. So `(f_i)` is `(1,1,1)`, or `(1,2,0)` up to order with `m_3 = 0`.
3. At the plane each piece can be translated without a change of its motions. So `x = v₁ − v₂` and `y = v₂ − v₃` are general and independent of them. If a nonzero motion of `X_i` fixed `v_i` at the plane, one would in space (tie `v_i` to three new
   pins), and all bars would be dependent in space. So the motions of `X_i` embed in the velocities at `v_i`.
   - `(1,2,0)`: the bar `v₃v₁` kills the motion of `X_1`, whose velocity `c_1` has `(x + y)·c_1 ≠ 0`. The other two kill the plane of velocities at `v₂`. Independent, a contradiction.
   - `(1,1,1)`, with velocities `c_1, c_2, c_3`: the determinant is `(c₁x)(c₂y)(c₃(x+y)) − (c₂x)(c₃y)(c₁(x+y))`. Its terms of degree (2,1) are `(c₁x)[(c₃x)(c₂y) − (c₂x)(c₃y)]` and of degree (1,2) are
     `(c₃y)[(c₁x)(c₂y) − (c₂x)(c₁y)]`. It vanishes only if the `c_i` are parallel. Two pieces with `m_i ≠ 0` have exactly two pins each and `c_i ∥ n_p × n_{p′}`, so they have the same two pins `p, p′`. For the third piece the bars `v₃p`, `v₃p′` are
     redundant at the plane, hence in space, so in space `v₃` moves as in the rotation about the line `pp′`, like `v₁` and `v₂`. Scaled to one rotation, these motions keep the triangle, and the bars are dependent in space. A contradiction. ∎

So the matrix of the stress `w` on the free joints has a kernel of dimension at least three. If the `m_v` lie on a plane, the projection of the free graph along the normal has a motion in the plane; I expect that this can be excluded too [E]. If they
span `K³` I have no argument.

### Where each route stops

- **Conditions (i) and (ii).** Write `ℓ ∧ ℓ′` for the determinant of two linear functions on `M`. Then `ℓ_ab ∧ ℓ_cd` is, up to a common factor, the determinant of the smaller framework `G − v + ab + cd`, and by minimality it is zero at the plane exactly when it is zero
  in space. On the line through `a` and `b` the determinant `D(x)` of `G` with `v` at `x` is `s(1−s) ℓ_ab ∧ L(x)`, up to a sign, and `L(a) = −Σ_c δ_c ℓ_ac`. So (i) says `Σ_c δ_c ℓ_ac = 0` for every `a`: *a linear relation with coefficients that depend on positions*.
  Minimality knows the matroid of the `ℓ_ab` on `M`, not such a relation. **This is where the induction stops**, and the choice among the eight joints with five bars does not help, as nothing links the conditions at two joints.
- **Pins to the plane one at a time.** As a function of one pin `x`, the others on `P`, the determinant `D(x)` has degree equal to the number of bars at `x`. Failure means `D = π·e`, with `π` the equation of `P`. One bar: impossible (A). **Two bars, to `v₁` and `v₂` [P]:** with `P` at infinity,
  `D` at the normal `y` is `yᵀAy` for a matrix `A` of rank at most two, so `A` is skew. That says: *`G` without this pin has a two-dimensional space of motions, and `m_{v₂} = γ m_{v₁}` for all of them, with one scalar `γ`.* In characteristic 0, `dv₂ = γ dv₁` along the flex gives `dγ ∧ dv₁ = 0`, and as `dv₁` has two independent components, `γ` and `v₂ − γv₁` are constant along it. So a point of the
  line `v₁v₂` is fixed (or the segment moves by translations): a "hidden pin" on that line. I found no way to exclude it. In terms of minors, `D(+v₁e₁+v₁e₂)·D(+v₂e₁+v₂e₂) = D(+v₁e₁+v₂e₂)²` for two other pins `e₁, e₂`, so unless `γ` is constant a determinant of a general framework has
  a repeated factor. Repeated factors do occur: `K_{4,6}` ([R] below).
- **A joint moved to a neighbour (vertex splitting backwards) [P].** Let `uv` be a bar, `v` free, with exactly two common neighbours `a, b` of `u` and `v` (if `u` is a pin, the other pins at `v` count as common neighbours). If the contraction `G/uv` is independent in space, it is so at the plane, and then so is
  `G`: put `v` at `u + εd`; at `ε → 0` the bars `uv, va, vb` give `v̇ = u̇`, and the rest is `G/uv`. So in a smallest example each such contraction is dependent in space. For a joint with five bars, one to the pin `p` and four to `u_1, …, u_4`, the first coefficient at `v → p` is
  `Σ_{i<j} ± [d, p − u_k, p − u_l] r_i ∧ r_j`, where `r_i` is the change of the distance `pu_i`. Again a sum whose terms alone are known. It stops at the same place.
- **The ideal of brackets of four pins.** Let `m = 4`. Failure is `D = [1234]·E`. In the standard monomials, with the pins first, failure means that every tableau of `D` starts with a row of four pins. That is a restatement; I found no property of `D` that forbids it.
  **It cannot be forbidden by general facts on pure conditions**: that of `K_{4,6}` is divisible by the square of the bracket of its four joints of degree six ([R] below; [C], `python3 study/pieces.py --control`: rank 24 in general, 22 with these four coplanar). It is no exception to our statement, as its other joints would have four pins.
- **The sum over spanning trees.** With heights, `D = Σ_T ± D₂(E ∖ T) Π_{uv∈T}(z_u − z_v)`, over the spanning trees `T` of the graph with all pins joined to one vertex, `D₂` the determinant in the plane. With widely different heights of the free joints the leading term does not see the heights of
  the pins. If a leading coefficient is nonzero, the case is proved. But it is a signed sum of `D₂`'s, and it could vanish for every order of the joints. No progress beyond the lifts formula.

**The smallest open form.** *`G′` has `3n − 2` bars, independent in space, with pins on the plane at infinity. Can two free joints have `m_{v₂} = γ m_{v₁}` for all its motions, these being two-dimensional at `v₁`, with all free joints general?* A "no" removes every pin with two bars. Then a
smallest example has at least four pins with three bars, so `n ≥ 12`.

### Literature

| source | what it has | read |
|---|---|---|
| Eftekhari, Jackson, Nixon, Schulze, Tanigawa, Whiteley, [arXiv:1703.06844](https://arxiv.org/pdf/1703.06844) | **Corollary 2.4**, every `d`: `G` has an infinitesimally rigid realisation in `Rᵈ` with the joints of `X` on a hyperplane iff it has one as a point-hyperplane framework with `X` as the hyperplanes. **Theorem 2.5**: a count for this at `d = 2`. **Theorem 4.1**, `d = 2`: with given normals `a_i` and fixed lines, `G` is minimally rigid iff `\|E\| = 2\|V_P\|` and `\|F\| ≤ 2ν(F) − 3 + min{3, 2a(F)}`, with `ν(F)` the number of points in `F` and `a(F)` the dimension of the span of the normals in `F`. This is our question in the plane. Nothing for `d ≥ 3` beyond the correspondence | statements and the text around them |
| Jackson, Nixon, Tanigawa, *An improved bound for the rigidity of linearly constrained frameworks*, [arXiv:2005.11051](https://arxiv.org/pdf/2005.11051) ("JNT") | **Theorem 3.2**: if every vertex has at least `⌊d/2⌋` loops (general linear constraints), then `G` is independent in `Rᵈ` iff it is `d`-sparse and has no `K_{d+2}`. **Open question 1 (§4)**: extend this to constraints that are not general. Our case, with one pin at each free joint, is that question at `d = 3` for general normals with repetitions | whole paper |
| Cruickshank, Guler, Jackson, Nixon, [arXiv:1804.00411](https://arxiv.org/pdf/1804.00411) | **Theorem 1.2**: a count for general constraints, `d ≥ max{2t, t(t−1)}`. **Theorem 5.1**: body-bar frameworks with point constraints of *given* directions. **Remark 3 of §6**: for bar-joint frameworks with given directions the case `d ≥ 3` is open | theorems, §5, §6 |
| Katoh, Tanigawa, [arXiv:1109.0787](https://arxiv.org/pdf/1109.0787) | **Theorem 6.3**: a body-bar framework with bodies pinned at *given* points `p°` can be rigid iff `\|δ_G(P)\| ≥ D\|P\| − Σ_X Σ_{i=1}^{d_X+1}(d − i + 1)` for every partition `P`, over the `X ∈ P` with pins, `d_X` the dimension of the affine span of the pins in `X`. At `d = 3` the inner sum is 6 for `d_X = 2` and for `d_X = 3`: coplanar pins cost nothing. **Theorem 7.6**: bar-joint-slider frameworks with given directions, `d = 2` | these statements only |
| Tanigawa, [arXiv:1010.5699](https://arxiv.org/pdf/1010.5699) | Theorem 2.1 (Lovász), Theorem 4.12, Corollary 5.1 (Tay), Problem 1 | these statements and the proof of Corollary 5.1 |
| [arXiv:2502.15410](https://arxiv.org/pdf/2502.15410), §6 | the pure condition of `K_{4,6}` in 3-space has a factor for "the smaller part of the bipartition becoming coplanar", which "appears as a square", with two independent stresses; credited there to White and Whiteley | that passage only |
| Cruickshank, Jackson, Tanigawa, [arXiv:2002.08680](https://arxiv.org/pdf/2002.08680) | **Theorem 1.2**: a vertex split keeps global rigidity if the new graph has an infinitesimally rigid realisation with the two vertices coincident. No statement on coplanar joints seen | introduction only |

Not opened: Jackson and Jordán on three collinear points and on coincident points; Whiteley on coning and on vertex splitting (the splitting step above is proved directly). No theorem on coplanar pins of a bar-joint framework in 3-space was found.

---

## Part 3. Many bodies

### A lemma: what is forced to be flat is rigid [P]

*Let `A` be a set of at least four joints such that, over a general picture, every lift in `V(q)` is affine on `A`. Then in the general framework the joints of `A` are rigid to each other.*

*Proof.* It is enough to take four joints. Let `p` be general in space, `m` a motion of the general framework (with any bars), and let `m_a = B a + b` be the affine map that agrees with `m` on the four joints, which are not coplanar. Let `c` be a direction with `c·c ≠ 0`. The projection along `c` is a general
picture `q_c`, and by the proof of §2 with `c` as the vertical direction the function `c·m` is in `V(q_c)`. So it is affine on `A` over `q_c`: `Σ δ_a c·m_a = 0`, where `Σ δ_a = 0` and `Σ δ_a a = c` (this is the dependence of the four projected points). So `c·Bc = 0`. This holds for six directions `c` in general position, so `B`
is skew, and `m` is a rigid motion on `A`. ∎

[C] `python3 study/forced.py --cases 150 --seed 1`: 4,754 forced sets of four joints, none of them flexible in space. Of the 9,339 sets that are not forced, 4,581 are rigid in space.

*Use.* It rules out the most natural counterexample: bodies that force four joints onto a plane although these are not rigid, with a `K_{4,6}` on them. For hinges the same argument says: if every lift gives two panels the same plane, they are rigid to each other in the general framework (part 4). For graphs
that is the fact that a planar-rigid set is rigid.

### Two reductions for any family of flat bodies [P]

*Take a family with a general lift of smaller rank than the general framework, with the fewest joints. Bars that are redundant in the general framework can be deleted. Then (a) a joint in no body has at least five bars; (b) a joint in exactly one body has at least two bars.* By part 1, bodies have at least four joints.

*Proof.* (a) Let `v` have at most four bars. Then `V` for the family is `V` for `G − v` with a free height at `v`. So a general lift restricts to one, and `v` is at a general point of space. For at most three bars, `v` adds the same number in both cases, as its neighbours are not on a line. With four, some two neighbours change their distance in
`G − v` in the general framework, hence at the lift, by minimality for `G − v` with that bar. If the four neighbours are affinely independent at the lift, the argument of §2.1 applies. If not, every lift is affine on them, so by the lemma they are rigid to each other in the general framework, and four bars from `v` to them are dependent there: a contradiction.

(b) No bars: `v` can be deleted. One bar `vu`, with `v` in the body `B`: delete `v` from `B`. For a motion `m` let `r_m` be the velocity of `B` at the point `u`, less that of `u`. For `v` at a point `x` of `B` the bar changes by `(x − u)·r_m`, as `(x − u)·(ω × (x − u)) = 0`. In the general framework some `r_m ≠ 0`. So `u` is not rigid to `B` there, hence
not at the lift (minimality, with three bars from `u` to `B`). And `u` is off the plane of `B`, as otherwise the lemma would make it rigid to `B`. So the vectors `x − u`, for `x` in the plane of `B`, span `K³`, and some `(x − u)·r_m ≠ 0`: the bar counts in both cases. ∎

What is left are joints in two or more bodies, where taking a joint away changes `V`, and the two obstacles of part 2.

### The steps of the pencil proof

Read: the overview in `pencil-theorem.tex`, "Lifting pictures" and "The induction on lifted pictures", in full; the statements of `pencil-lifting.tex` and `pencil-induction.tex`, and the proofs around the flat split. The last column is by hand.

| step | what it uses | any family of bodies? | smallest failure |
|---|---|---|---|
| regular pictures, polynomial section, one lifted picture suffices | `z_w = h_B(q_w)` is linear in `(z, h)`, with coefficients polynomial in `q` | yes | – |
| the flat rank | the joints of a body are not on a line | yes: `dim motions(q, 0)` = motions in the plane + `dim V(q)`, §2 at `a = 0` | – |
| `dim L(q) = 3 + def₂(G)` | Katoh–Tanigawa in the plane, bodies = vertices | not in this form. The dimension of `V(q)` has Whiteley's count of 1989 (`notes/IdeaBacklog.md`, *Picture matroid*; not opened here) | – |
| the general rank is `6(\|V\|−1) − def₃` | Tay's count for hinges | **no**: with joints it contains 3-dimensional bar-joint rigidity | the double banana (8 joints), where the count of edges fails |
| equal deficiencies | the flat picture already has the general rank | yes, as: if `M(a) = 0` at general heights, the lift is enough | – |
| cut vertex | the sides share a body, heights extend by its affine function | yes, for two sides that share one body, or one joint | sides sharing three joints not in one body: the ranks of the sides do not give the rank of the union |
| path of bridges | the same, each hinge adds five | yes, for chains of hinges | – |
| contraction of a rigid set `W` | no body outside meets `W` twice; the bodies of `W` that stick out become one flat body; `dim V` does not jump | only with these three as hypotheses | one body and one joint with two bars to it: shrinking the body makes the bars equal |
| chains with at least five interior bodies | a body with three joints is always flat; six independent hinges | yes, any structure at the ends | – |
| chains with one to four | the same, and Tay's count for `G`, `G″` and `G[V₁]` | **not as written**: the bounds on `ρ + Λ″` come from the count. A direct comparison needs the statement for `G[V₁]` with its end bodies welded together, which is not a family of flat bodies | – |
| some step always applies | a sparse graph has bodies of degree two | **no** | with one flat body: four pins with two bars each and eight joints with five bars (part 2, D) |

**So the induction does not carry over, for two reasons: there is no general rank to aim at, and there need be no small piece to remove.** Genericity, gluing and the flat rank do carry over.

### Is `lem:pencil-flat-split` the formula of §2? [P]

Not one statement, but the first is part of the second. Let `G` be connected, the bodies the closed neighbourhoods, and `S` a motion of the lifted picture. Bodies `u, v` that are adjacent share the joints `u` and `v`, and all bodies at the joint `v` are `v` and its neighbours. So the motions of the hinges and of the joints and bodies are the same space. The flat
split sends `S` to its vertical part `h ∈ F(q) ≅ V(q)`, and says: (2) the kernel has dimension three, for every lift; (1) at `a = 0` the map is onto. §2 has (2) as "motions of the picture in its plane", and at `a = 0`, where `M(0) = 0`, it is (1). **What §2 adds is the image at every other lift**: `{z : w(a, z) = 0 for all w ∈ S(q)}`.

---

## Part 4. Panels and hinges

*Setting.* `𝒜` is the space of affine functions on the plane, of dimension three. Each hinge `h` has a general line `λ_h = 0`, `λ_h ∈ 𝒜`, and any number of panels. A lift gives each panel `b` an `a_b ∈ 𝒜` with `a_b − a_{b′} ∈ ⟨λ_h⟩` for `b, b′` at `h`. `V` is the space of lifts. The hinge in space is the line over `λ_h = 0` at height `a_b`, for
any `b` at `h`. For `x, y ∈ 𝒜` let `x × y ∈ ⋀²𝒜` be the wedge product, and identify `⋀²𝒜` with the rigid motions of the plane.

**Formula [P].** For `z ∈ V` choose `z_h` and numbers `μ_bh` with `z_b = z_h + μ_bh λ_h` for `b` at `h`. Let `S` be the space of families `ψ_bh ∈ (⋀²𝒜)*`, one for each incidence, with `Σ_h ψ_bh = 0` at every panel and `Σ_b ψ_bh = 0` at every hinge. Let `a_h` be `a_b` for one `b` at `h`, and

    ψ(a, z) = Σ_{b at h} ψ_bh(μ_bh λ_h × a_h).

If the structure is connected, `dim motions = 3 + dim {z ∈ V : ψ(a, z) = 0 for all ψ ∈ S}`.

*Proof.* A screw is a pair `(z, P)`: its vertical velocity `z ∈ 𝒜`, which does not depend on the height, and its horizontal velocity `P` on the plane at height zero, a rigid motion of the plane. At height `ζ` the horizontal velocity is `P − ζ∇z`. The rotations about the line over `λ = 0` at height `a` are those with zero velocity on it. So `z = μλ`, and
`P = μ a ∇λ` on the line `λ = 0`. The plane motion with this value on the line is `P = μ (a∇λ − λ∇a)`, whose derivative is skew. It is bilinear and alternating in `(λ, a)`, so `P = μ λ × a` when `x ∧ y ∈ ⋀²𝒜` is identified with the plane motion `y∇x − x∇y`. So a motion is a family `(z_b, P_b)` with `z ∈ V` and `P_b − P_{b′} = (μ_bh − μ_{b′h}) λ_h × a_h`. For a given `z` such `P` exist exactly
when `μ_bh λ_h × a_h` is a difference `P_b − P_h` on the incidence graph, that is, when all `ψ ∈ S` vanish on it. Two solutions differ by a constant. The choices of `z_h` and of `a_h` modulo `λ_h` do not matter, by `Σ_b ψ_bh = 0` and `λ_h × λ_h = 0`. ∎

*It is symmetric in `a` and `z` on `V` [P].* With `a_b = a_h + s_bh λ_h`, `z_b × a_b − z_h × a_h = μ_bh λ_h × a_h − s_bh λ_h × z_h`. The left side is a difference, so all `ψ` vanish on it.

**The general framework [P].** For hinges over the same lines at arbitrary heights `a_h ∈ 𝒜/⟨λ_h⟩`, which are general lines of space, the same proof gives the same formula, with the same `S` and `V`. It is simpler than in §2: `z ∈ V` is immediate. So the question is again whether the rank of one form is the same for `(a_h)` from `V` and for all `(a_h)`.
**The form is thus the same as in §2, with the products of jumps `μ_bh λ_h × a_h` in place of `(a_u − a_v)(z_u − z_v)`.** Characteristic two does no harm here.

[C] `python3 study/hingeform.py --cases 1000 --seed 1`, and `--cases 3000` with seeds 21 and 22: 7,000 structures with up to nine panels, 5,748 of them with a hinge on three or more. The formula is right in all, at lifts and at general heights. The ranks of the two kinds never differ; in 372 cases the flat picture has a smaller rank.

**A caution [P].** "General lines `λ_h` in the picture, then a general lift" is not "general panels". Three panels in a triangle over three general lines have only flat lifts, while three general panels have hinges over three concurrent lines. A yes for lifts gives a yes for Problem 1 of Tanigawa, as it gives one rigid realization. For two panels at each hinge, Katoh and Tanigawa's theorem
does not contain the statement for lifts as it stands.

**Is a proof by a count possible?** Yes in principle, unlike for joints.
- The general rank: Tay's count ([R] Tanigawa, Corollary 5.1: `(D−1)∘G` has a subset `I` with `|I| = D|B| + (D−1)|H| − D` and `|F| ≤ D|B(F)| + (D−1)|H(F)| − D` for every nonempty `F ⊆ I`; its proof goes through Theorem 4.12, a rank formula).
- `dim V`: the condition on `V` is that of motions of bodies in the plane pinned at general points `λ_h`, so `dim V = 3 + δ₂`, where `δ₂` is the number of internal motions of that structure. It is the same count at `D = 3`, where Corollary 5.1 is stated for general `D`, but Theorem 4.12 assumes `d ≥ 3`; I did not check the planar case.
- With `δ₃` the number of internal motions of the general framework, the target is **`rank M(a) = δ₂ − δ₃` for a general lift `a`**. "At most" is clear. By the forced-flat lemma, panels that coincide in all lifts are rigid to each other in space, so they can be treated as one body.

*First steps.* (1) `δ₂ = δ₃`: nothing to prove. (2) **`δ₂ = 1`, `δ₃ = 0`**: there is one lift `a` modulo the flat ones, and the claim is `ψ(a, a) ≠ 0` for some `ψ ∈ S`: one fold, not rigid only if stretching the heights is a first-order flex. This is the smallest case with content, and it is a statement on one vector. I did not prove it. (3) The induction of the pencil proof, with
panels as bodies: cuts and the contraction of a rigid set carry over in outline [E]; at panels with two hinges a panel is no longer free, as two general lines are not coplanar, so the chain steps must be redone as in Katoh and Tanigawa.

---

## Part 5. Search by structure

`study/pieces.py` builds frameworks with one flat body from one to four pieces: `K_{4,6}`, `K_{5,5}`, `K_{4,5}`, `K_{3,6}`, `K_{4,4}`, bananas, octahedra, `K_4`, with up to four pins as their vertices, and shared joints. It keeps bars that are independent in space and adds bars at the joints with the fewest until there are `3n`.

| commands | tries | with `3n` bars independent in space | with five bars everywhere and four pins with two | differ |
|---|---|---|---|---|
| `--cases 12000 --seed s --free 8 12`, `s = 1, 2, 3`, and `--cases 12000 --seed s --free 12 18`, `s = 11, 12, 13`; 4 to 6 pins | 72,000 | 68,022 | 5,852 | **0** |

Only the 5,852 can be smallest examples. So this is weak evidence for large structures. I left this part here.

Why `K_{4,6}` does not give an exception [P]: with its small side `A` coplanar, its stresses are `δ_a ε_b`, for the affine dependences `δ` of `A` and `ε` of the other side. They need all four bars from `b` to `A`. If `A` is in a flat body, the four bars at `b` are dependent in space already. If `A` is forced onto a plane by bodies, it is rigid by the lemma of part 3, and
the same holds.

---

## What I would do with one more session

1. **Hinges, `δ₂ = 1` and `δ₃ = 0`** (part 4). It is small and concrete, both ranks have counts, and Problem 1 is a known open question. If it falls, set up the induction on `δ₂ − δ₃` with the contraction step.
2. **One pin at each free joint** (part 2). Then a smallest example has a 4-regular graph on the free joints. This is JNT's open question at `d = 3` for general normals with repetitions; the count to aim at is `|F| ≤ 2|X| − 3`, `2|X| − 1`, `2|X|` for joints `X` that use one, two, or more pins, without `K_5` [E]. Their proof exchanges
   circuits after doubling one constraint. Doubling a whole pin is the natural change.
3. **The hidden pin** (`m_{v₂} = γ m_{v₁}`), by (*) and the case that the velocities lie on a plane.
4. For Lean, if wanted: the formula of §2, the forced-flat lemma and case A are short and need no count.
