---
layout: home
title: Combinatorial Rigidity
---

> **⚠️ Caution:** This is an ongoing **experiment** in autoformalization
> using LLMs. I (Bryan) have not yet fully vetted the prose or Lean code,
> so take everything you read here with a grain of salt.

A Lean 4 / mathlib4 formalization of combinatorial rigidity theory. It
began with [**Laman's theorem**](https://en.wikipedia.org/wiki/Laman_graph)
(Pollaczek-Geiringer 1927, Laman 1970) on rigid graphs in the plane. It
now covers Tay's body-bar theorem, the Tay–Whiteley body-hinge theorem,
Katoh–Tanigawa's 2011 proof of the **molecular conjecture** with its
application to molecules, and a strengthening of the molecular conjecture
that appears to be new, the **pencil realization theorem**, now proved in
every dimension. The development carries no `sorry`s.

## The pencil realization theorem

A body-hinge framework in space is a set of rigid bodies joined in pairs by
hinge lines. Katoh and Tanigawa proved Tay and Whiteley's molecular
conjecture in a rank form: a graph's generic body-hinge rank is already
attained when the hinges at each body lie in a common plane, the body's
panel. Dually, it is attained when the hinges at each body pass through a
common point. The pencil realization theorem asks for both at once. Each
body gets a panel and a point of that panel, and every hinge at the body
lies in the panel and passes through the point, so the hinges at a body
form a *pencil* of lines. In the molecular reading, the panel is the plane
of an atom's bonds and the point is the atom's centre.

> **Theorem.** Over every infinite field, every multigraph $G$ with at
> least one body has a pencil realization of rank
> $6(|V(G)| - 1) - \operatorname{def}(\tilde G)$, the rank of a generic
> body-hinge realization of $G$. If $G$ is simple, the points of adjacent
> bodies can be chosen distinct. A simple $G$ has a nondegenerate pencil
> realization of that rank if and only if every body of degree at least
> three has at most two neighbours of degree at least three, and no
> triangle contains two bodies of degree at least three.

The question was posed and proved by this project in 2026 (phases 39–40);
we know of no earlier statement of it. In Lean,
`CombinatorialRigidity.Molecular.pencil_realization_theorem` states it for
a multigraph on the whole body set, and `pencilClaims_of_nonempty` for every
multigraph with at least one body. The proof is outlined
[below](#how-the-pencil-realization-theorem-is-proved), and given in full
in the [blueprint]({{ '/blueprint/' | relative_url }}).

In projective $d$-space the hinges are $(d-2)$-flats, and the hinges at a
body form a pencil when they lie in a hyperplane, the body's panel, and
contain a common $(d-3)$-flat of it; at $d = 3$ this is the pencil above.
Phase 42 (closed 2026-11-05) proved the theorem in every dimension
$d \ge 3$: over every infinite field, every multigraph $G$ with at least
one body has a pencil realization of rank
$D(|V(G)| - 1) - \operatorname{def}(\tilde G)$, where $D = \binom{d+1}{2}$,
the rank of a generic body-hinge realization of $G$. If $G$ is simple,
adjacent bodies can be given distinct panels, and $G$ has a nondegenerate
pencil realization of that rank if and only if it satisfies the same two
conditions as at $d = 3$
(`Graph.graded_pencil_claims`). A pencil realization is in
particular a panel realization, so this strengthens Katoh and Tanigawa's
rank form of the molecular conjecture in every dimension.

## Resources

- [Blueprint (web)]({{ '/blueprint/' | relative_url }})
- [Blueprint (PDF)]({{ '/blueprint.pdf' | relative_url }})
- [Dependency graph]({{ '/blueprint/dep_graph_document.html' | relative_url }})
- [API documentation]({{ '/docs/' | relative_url }})
- [Upstreaming dashboard]({{ '/upstreaming/' | relative_url }})
- [GitHub repository](https://github.com/bryangingechen/CombinatorialRigidity)

## Project status

The development proceeded in four arcs, followed by further phases that
strengthen their results (the full plan is in
[`ROADMAP.md`](https://github.com/bryangingechen/CombinatorialRigidity/blob/master/ROADMAP.md)):

- **Laman's theorem** (phases 1–6) — for $n \ge 2$, a graph is generically
  rigid in the plane if and only if it contains a spanning subgraph with
  $2n - 3$ edges in which every subgraph on $k \ge 2$ vertices has at most
  $2k - 3$ edges; both directions, via the Henneberg route.
- **Rigidity matroid & sparsity decision** (phases 7–11) — the planar
  rigidity matroid as a mathlib `Matroid`, and an executable,
  certificate-carrying `(k, ℓ)`-pebble game (`Decidable` instances plus a
  `lake exe pebble-game` CLI).
- **Body-bar & body-hinge rigidity** (phases 12–16) — local matroid-union
  machinery (ported from `apnelson1/Matroid`), Tay's body-bar theorem
  (Tay 1984 / Whiteley 1988), and Tay and Whiteley's body-hinge theorem,
  proved with each hinge replaced by a bundle of bars.
- **The molecular conjecture** (phases 17–26) — Katoh–Tanigawa 2011's
  proof of the panel-hinge Tay–Whiteley conjecture together with its
  molecule application, the project's largest single undertaking.

All four arcs — phases 1–26 — are complete and carry no `sorry`s, and the
main results of every blueprint chapter are formalized: Laman's theorem
[`SimpleGraph.isGenericallyRigid_two_iff_exists_isLaman_le`](https://github.com/bryangingechen/CombinatorialRigidity/blob/master/CombinatorialRigidity/LamanTheorem.lean)
in both directions, Tay and Whiteley's body-hinge theorem for frameworks
whose hinges are bundles of bars (for frameworks with hinges, at generic
hinge positions, see phase 34 below), and the molecular-conjecture
program end-to-end. **Theorem 5.5** (the realization theorem, for every
deficiency `k` and with nondegenerate hinges; its induction has four
cases, of which Katoh–Tanigawa call Case III, `k=0` with no proper rigid
subgraph, the most difficult) and **Theorem 5.6** (every simple spanning
multigraph realizes the deficiency rank, reconciling the rigidity-matrix
rank with the combinatorial deficiency) hold at every dimension `d ≥ 2`,
and the
**molecular conjecture itself** — Katoh–Tanigawa's Conjecture 1.2, for
simple graphs: such a graph can be realized as an infinitesimally rigid
body-hinge framework iff it can be realized as an infinitesimally rigid
panel-hinge framework — is a theorem of the development
(`PanelHingeFramework.molecular_conjecture`). In the plane, where each hinge
is a pin joining two bodies and each panel is a line, the molecular
conjecture is Jackson–Jordán's 2008 theorem on pin-collinear body-and-pin
frameworks; the development proves it over every infinite field, by
Katoh–Tanigawa's argument (phase 40). The formal framework records a pair of bodies per edge, and
the pair is the edge's own ends (phase 41), so each hinge is the meet of
the panels of its edge's own ends. Theorems 5.5 and
5.6 give each simple graph they cover a realization with nonparallel
panels, as in Katoh–Tanigawa's Theorem 5.5, so the hinge of every edge
is nondegenerate; Theorem 5.6 and the molecular conjecture hold for
simple graphs on one body or more, and both sides of the conjecture ask
for a nondegenerate hinge at every edge. The multigraph forms (phase 35,
below) place each hinge in the panels of its edge's own ends. On top of these results sits the molecule application: the
generic bar-joint rigidity matroid in dimension three, in
linear-matroid form (phase 24); projective invariance plus the
molecule modelling equivalence — the chain identifying bar-joint motions
of the square graph `G²` with molecular and panel-hinge motions of `G`
(phase 25); and the capstone **molecule rank formula**
`r(G²) = 3|V| − 6 − def(G̃)` for a graph of minimum degree at least two
(Jackson–Jordán 2008, Katoh–Tanigawa Corollary 5.7;
`SimpleGraph.molecule_rank_formula`, phase 26) — the combinatorial
flexibility count for a molecule modelled on `G`.

Beyond the four arcs, phase 32 (closed 2026-07-16) added two further
results of Jackson–Jordán 2008 on squares of graphs: **Jacobs'
conjecture** (`G²` is independent in the 3-D generic rigidity matroid
iff it satisfies the 3-D Laman counting condition; Jackson and Jordán
derive it from the rank formula, so it is unconditional now that the
rank formula is a theorem; `SimpleGraph.jacobs`) and the **degree-1 rank
formula** (the explicit `r(G²)` for connected graphs with degree-1
vertices, by reduction to the two-core, so that the rank formula, applied
to the two-core, determines `r(G²)` for every graph;
`SimpleGraph.degree_one_rank`). Phase 33 (closed 2026-07-17)
generalized the Katoh–Tanigawa chain from the real numbers to an
arbitrary **infinite field of any characteristic**: Theorems 5.5 and
5.6 and the molecular conjecture itself are now proved over any
infinite field, with the original real-number statements as the
special case — a level of generality that appears to be new. (The
molecule application, three-dimensional physical geometry, stays over
the reals.) Phase 34 (closed 2026-07-18) upgraded the
existence-of-realization theorems to their **generic form** ("almost
all realizations attain the generic rank"), following Jackson–Jordán
2010's coordinate approach: every bar-joint realization of `G²` at a
generic placement realizes the molecule rank formula and is rigid
whenever `5G` packs six edge-disjoint spanning trees; Tay's body-bar
theorem holds at every generic choice of bar endpoints; and the
body-hinge theorem holds at every generic choice of hinge positions,
with the non-generic parameter choices confined to the zero set of a
single nonzero polynomial in each case. As restated in phase 41, the
generic body-hinge theorem holds for every multigraph on one body or
more, parallel edges and loops allowed, and its panel-hinge companion
for every simple graph on one body or more, the simple minimal
`k`-dof-graphs included (a single edge, a tree, a triangle); neither
assumes anything of the edge labels. On a simple graph each panel-hinge
framework whose panel normals are generic attains the deficiency rank.
The body-hinge theorem also holds at Katoh–Tanigawa's own notion of
genericity, at every choice of hinge positions at which the rows of
every set of edges have maximum rank over the choices with
nondegenerate hinges; every generic choice above is one.
Phase 35 (closed 2026-07-18)
recovered the **full multigraph strength** of Theorem 5.6 and of the
molecular conjecture itself, which the development above proves for
simple graphs: stating the panel side in Katoh–Tanigawa's own
hinge-coplanar model — each hinge required only to *lie in* a panel at
each endpoint body, rather than being the intersection of the two
panels — both results hold with parallel edges admitted
(`Molecular.molecular_conjecture_multigraph`), while the multigraph
equivalence is provably false for the intersection-based panel-hinge
frameworks the simple-graph statements use. Phases 39–40 (closed
2026-09-25 and 2026-09-29) then proved the pencil realization theorem,
stated above. Phase 41 (closed 2026-10-29) ended a review of the
blueprint against the Lean: the statements that claimed more or less
than their Lean declarations were corrected, every main result has a
closed witness that its hypotheses can all be met, and each claim the
chapters made without a Lean declaration was given one. Phase 42
(closed 2026-11-05) proved the pencil realization theorem in every
dimension $d \ge 3$, stated above. Phase 43 (closed 2026-11-08) made the
proof of it simpler, with no change to what it proves: a first check,
confirmed by independent reads, found that the three-dimensional case can
follow from the argument for every dimension, and that two of its cases
are unnecessary. The three-dimensional theorem is now the
three-dimensional case of the theorem in every dimension, with the cases
of the reduction proved once for every dimension and a short note on the
old route; the reduction runs on structural cases; the two unnecessary
cases are gone; and so are the two statements of Phase 39, as special
cases of the theorem's claims that no proof used any more. Phase 44 rewrote
the blueprint's account of the proof against its
sources in scene analysis (Whiteley, Sugihara), with no change to what it
proves: it now says which parts of the proof are classical and
which, as far as we have found, are new.
Phase 45 rewrote that account so that a mathematician
working in rigidity theory can follow it, with no change to what the
theorem says: one new chapter is read from start to finish, with examples
and figures, and behind it six chapters give the proof in full in every
dimension, in place of the three earlier ones.
Phase 46 (closed 2026-12-23) answered two questions that this account had
left open. Over every infinite field and in every dimension $d \ge 3$, a
finite multigraph without loops has a nondegenerate pencil realization if and
only if it satisfies the two conditions of the theorem above: every body of
degree at least three has at most two neighbours of degree at least three,
and no triangle contains two bodies of degree at least three. So the
theorem's last claim, which had supposed that the graph has a nondegenerate
realization, is now stated by these conditions. And over an infinite field, a
finite multigraph without loops and with at least one body satisfies the
conclusion of the claim on distinct points if and only if the two ends of any
two parallel edges lie in a set of bodies whose simple graph, with one edge
between any two adjacent bodies of the set, has deficiency zero.
Phase 47 (closed 2026-12-23) shortened the Lean proof: most of its steps in
dimension three are now the steps in every dimension, taken at $d = 3$. No
main result's statement changed.
Phase 48, in progress, asks a question that the theorem suggests. Take joints,
bars and rigid bodies in space, with the joints of each body on one plane, and
let everything else be general. Does this framework have the same rank as when
its joints are in general position? The pencil realization theorem answers one
case. The conjecture of Chen, Cruickshank and Kitson on origami with flat rigid
faces is another, and so is a form of a question of Tanigawa on panels with
several bodies at a hinge. Computed examples have shown no exception so far.
Phase 49 (closed 2026-12-23) took frameworks of joints and bars to the sphere
$S^d$ and to hyperbolic space $H^d$. Infinitesimal rigidity does not depend on
the metric: a framework in $\mathbb{R}^d$ and its image in the other geometry have
isomorphic spaces of motions. So the generic rigidity matroid is the same in
the three geometries, and Laman's theorem holds on $S^2$ and in $H^2$. These
theorems are known (Pogorelov, Volkov, Izmestiev and others); new is that they
are in Lean.
Phase 50 (closed 2026-12-23) did the same for frameworks of bodies and hinges.
The count for general hinges, the molecular theorem of Katoh and Tanigawa and the
pencil realization theorem are now stated by velocities, without screws or
extensors, in $K^d$ over any infinite field, on $S^d$ and in $H^d$. In each of these
geometries some framework in which the hinges of each body lie in one panel has as
few motions as any framework on the same multigraph, and so has, from dimension
three on, one in which the hinges of each body also contain one common flat of
codimension three. That the molecular theorem holds in every such metric was said
by Nixon, Schulze and Whiteley, with the reason; new is that it is in Lean.

### How the pencil realization theorem is proved

Phase 39 (closed 2026-09-25) reduced the theorem, in Lean, to two
statements: every simple two-edge-connected
multigraph on at least three bodies has a pencil realization at the deficiency rank with
the points of adjacent bodies distinct, and a nondegenerate one at that rank
whenever it has a nondegenerate pencil realization at all. Phase 40 (closed
2026-09-29) proved both, formalizing a proof first worked out informally and
independently checked. Its first step extended Theorems 5.5 and 5.6 and the
molecular conjecture from dimension three down to the plane (above). The
proof then lifts pictures of the graph in the plane: a picture places each
body at a point of the plane, a height lifts that point into space, and the
hinge of an edge is the line through the lifted points of its ends. The
heights at which each body's point lies in a plane with its neighbours'
points form a linear space, the lifting space, whose dimension at a general
picture is Jackson–Jordán's rank formula for pin-collinear frameworks,
derived here from the plane case. For every simple connected graph of
minimum degree at least two, a general lift of a general picture attains
the deficiency rank, by an induction with steps at a cut vertex, at a path
of bridges, at a cycle and at a chain of bodies of degree two, and steps by
contraction; this gives the first statement. The second does not follow
this way; it is the three-dimensional case of the nondegenerate claim in
every dimension, whose induction (below) needs no three-dimensional
argument of its own.

In every dimension, phase 42 likewise formalized a proof first worked out
on paper and independently checked. A paper check found most of the
three-dimensional proof dimension-general, a few of its steps needing new
arguments in higher dimensions. The proof runs the three-dimensional
induction once with $d - 2$ heights in place of one, calling on the
three-dimensional theorem, embedded in a higher dimension, at the graphs
whose deficiency is the same in both. It needed one new step, at chains with
few interior bodies, first proved by hand in dimension four. On top of the
induction, the reduction to all multigraphs runs in every dimension, and
the nondegenerate claim is proved by lifting nondegenerate
three-dimensional realizations to dimension $d$. A cleanup after the
phase (closed 2026-11-05) went through each step where a formal proof
takes a different route from the blueprint's: the blueprint now follows
the formal proof there, or gives both routes. It also re-proved the parts
of the three-dimensional formal proof that duplicated the every-dimension
one, as its three-dimensional case.

The table below and `ROADMAP.md` carry the fine-grained status.

| Phase | Topic                       | File(s)                                                          | Status |
|------:|-----------------------------|------------------------------------------------------------------|:------:|
|     1 | Sparsity                    | `EdgesIn.lean`, `Sparsity.lean`                                  |   ✓    |
|     2 | Laman graphs                | `Laman.lean`                                                     |   ✓    |
|     3 | Henneberg moves             | `Henneberg.lean`                                                 |   ✓    |
|     4 | Frameworks                  | `Framework.lean`                                                 |   ✓    |
|     5 | Laman's theorem (⇐)         | `HennebergRigidity.lean`, `LamanTheorem.lean`                    |   ✓    |
|     6 | Laman's theorem (⇒)         | `RigidityMatroid.lean`, `LamanTheorem.lean`                      |   ✓    |
|     7 | Row independence & count matroid | `CountMatroid.lean`, `MatroidIdentification.lean`           |   ✓    |
|     8 | Linear-matroid framing      | `LinearRigidityMatroid.lean`                                     |   ✓    |
|     9 | Pebble game                 | `Search/DFS.lean`, `PebbleGame/{Basic,Algorithm,Correctness}.lean` |   ✓    |
|    10 | Executable pebble game      | `PebbleGame/{Exec,Examples}.lean`, `Main.lean`                   |   ✓    |
|    11 | Witness extraction          | `Search/DFS.lean`, `PebbleGame/{Basic,Algorithm,Correctness,Exec}.lean`, `Main.lean` |   ✓    |
|    12 | Matroid foundations (submodular + union) | `CombinatorialRigidity/Matroid/` (ported from `apnelson1/Matroid`) | ✓ |
|    13 | Tutte–Nash-Williams tree-packing | `BodyBar/TreePacking.lean` | ✓ |
|    14 | k-frame = k-fold cycle union | `BodyBar/KFrame.lean` | ✓ |
|    15 | Body-bar Tay theorem        | `BodyBar/{Framework,TayTheorem}.lean` | ✓ |
|    16 | Body-hinge Tay–Whiteley theorem | `BodyBar/BodyHinge.lean` | ✓ |
|    17 | Grassmann–Cayley extensor algebra | `Molecular/Extensor.lean` | ✓ |
|    18 | Panel-hinge rigidity matrix `R(G,p)` | `Molecular/RigidityMatrix.lean` | ✓ |
|    19 | `M(G̃)`, deficiency, `k`-dof graphs | `Molecular/Deficiency.lean` | ✓ |
|    20 | Combinatorial induction → Theorem 4.9 | `Molecular/Induction/` | ✓ |
|    21 | Algebraic induction: Thm 5.5 base + Cases I & II (+ the Grassmann–Cayley meet) | `Molecular/{Meet,AlgebraicInduction}/` | ✓ |
|    22 | The algebraic-induction realization layer at `d=3`: Cases I & III, Theorem 5.5 and Theorem 5.6 at full strength | `Molecular/` | ✓ |
|    23 | Case III at general `d` (Lemma 6.13) → Theorem 5.5/5.6 → the Molecular Conjecture (Conjecture 1.2) | `Molecular/` | ✓ |
|    24 | 3-D generic bar-joint rigidity matroid (linear-matroid form) | `GenericRigidityMatroid.lean` | ✓ |
|    25 | projective duality + the molecule modelling equivalence | `SquareGraph.lean`, `GeneralPositionPlacement.lean`, `Molecular/Molecule/` | ✓ |
|    26 | the molecule application (Corollary 5.7) | `Molecular/Molecule/`, `GenericRigidityMatroid.lean` | ✓ |
|    39 | the pencil realization theorem: reduction to two statements about simple two-edge-connected multigraphs | `Molecular/Molecule/Pencil/` | ✓ |
|    40 | the pencil realization theorem: a proof of the two statements by lifting pictures of the plane (and the plane case of Theorems 5.5/5.6) | `Molecular/` | ✓ |
|    41 | each hinge at the ends of its own edge, built into the panel-hinge framework; the generic rank theorems at every graph; a Lean declaration for each claim the blueprint made without one | `Molecular/` | ✓ |
|    42 | the pencil realization theorem in every dimension: a proof on paper, then its formalization | `Molecular/` | ✓ |
|    43 | a simpler proof of the pencil realization theorem | `Molecular/` | ✓ |
|    44 | the proof of the pencil realization theorem set against its sources in scene analysis | blueprint, `Molecular/` | ✓ |
|    45 | the proof of the pencil realization theorem made readable: one chapter read from start to finish, and the detailed chapters rebuilt behind it | blueprint, `Molecular/` | ✓ |
|    46 | which multigraphs have a nondegenerate pencil realization, and which satisfy the claim on distinct points | `Molecular/` | ✓ |
|    47 | the steps of the pencil proof in dimension three taken from the general ones (Lean only) | `Molecular/` | ✓ |
|    48 | whether flat rigid bodies cost a framework any rank: a general lift of a general flat picture against the framework in general position | on paper first | in progress |
|    49 | joints and bars on the sphere and in hyperbolic space, with Laman's theorem there | `SpaceForms/` | ✓ |
|    50 | bodies and hinges in Euclidean space, on the sphere and in hyperbolic space, by velocities: the molecular and pencil theorems in the three geometries | `SpaceForms/` | ✓ |

See [`ROADMAP.md`](https://github.com/bryangingechen/CombinatorialRigidity/blob/master/ROADMAP.md)
for the full mathematical and engineering plan,
[`DESIGN.md`](https://github.com/bryangingechen/CombinatorialRigidity/blob/master/DESIGN.md)
for cross-cutting design rationale, and per-phase work logs under
[`notes/`](https://github.com/bryangingechen/CombinatorialRigidity/tree/master/notes).

## Building locally

```sh
lake exe cache get   # fetch precompiled mathlib oleans
lake build
```

The Lean toolchain version is pinned in `lean-toolchain` and tracks
mathlib.
