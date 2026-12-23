# IdeaBacklog.md — unqueued phase ideas (survey record)

**Status:** live backlog; surveyed 2026-07-23 in the discussion that
queued PENCIL + ORIGAMI. Entries here are **not queued** — the queue
itself lives in ROADMAP *Queued post-program phases*. Promotion path:
when an entry is queued, it gets a ROADMAP queue bullet + (if it has
planning substance) its own codename planning note, and its entry here
compresses to a pointer. Same editing discipline as phase notes
(≤8-line entries).

Ordering within tiers is a rough preference, not a commitment. As of
2026-07-23 the recommendation on record: none of these jump the
queued PENCIL → ORIGAMI → PIN order (PENCIL has since opened as
Phase 39); IDENT-PANEL, the strongest challenger then, is queued
with ORIGAMI since 2026-12-22, as LIFT-RANK.

## Tier A — KT-template subvariety questions (likely new mathematics)

- **IDENT-PANEL** — Tanigawa's Problem 1 (arXiv:1010.5699, §5): if a bipartite body/hinge incidence graph satisfies the
  identified-body-hinge count (Cor. 5.1 there, Tay 1989), is there a rigid **panel**-hinge realization, that is, KT's theorem with
  any number of bodies at a hinge? At `d = 2` Whiteley 1989 (Thm 5.4) has the independent case, and Lundqvist–Stokes–Öhman
  2025 (Thm 4.1) every incidence geometry that has a regular proper realization, one with distinct points and lines; not
  every one has. At `d ≥ 3` no proof was found (2026-12-22). A stronger statement, for a general lift of a general flat picture,
  held in 5,600 computed cases at `d = 2` and `3`, and ORIGAMI's conjecture has the same form: `notes/Origami.md`,
  *A study before the open*. Both are queued as one phase since 2026-12-22, LIFT-RANK (`notes/LiftRank.md`).
- **Symmetric molecular conjecture** — does symmetry-generic
  panel-hinge achieve symmetry-forced body-hinge rank? Posed by
  Schulze–Guest–Fowler (*When is a symmetric body-hinge structure
  isostatic?*, Int. J. Solids Struct., 2014); ambient symmetric
  body-bar/hinge characterizations (Abelian point groups) by
  Schulze–Tanigawa (*Linking rigid bodies symmetrically*,
  arXiv:1402.0039). Heavy new prerequisites: symmetry-adapted rigidity
  matrices, group actions on the screw space.
- **STRATA** — the body-hinge rank on realization subloci beyond the
  pencil (2026-10-29). Hinge-by-hinge constraints are settled softly:
  only each hinge's linear span matters, giving a closed min-max and
  a `def_{D′}` ladder (no precedent found for either; the motion
  identity is Crapo–Whiteley 1982's). Coupled strata (per-body data)
  have no such shortcut. Research note, driver and next tests:
  `notes/Strata.md`. Its higher-`d` pencil part is queued (next entry).
- **Higher-`d` pencil hierarchy** — queued by the PI on 2026-10-29 as
  **PENCIL-D**, opened the same day as Phase 42 and closed 2026-11-05, the
  pencil realization theorem in every dimension `d ≥ 3` (ROADMAP §42; plan
  `notes/Phase42-design.md`).
- **Developable origami** — ORIGAMI's sequel (CCK arXiv:2309.06804
  §4.3, second remark): add the angle-sum-2π (developability)
  constraints, a deeper stratum below ORIGAMI's. Only meaningful after
  ORIGAMI.

- **Nondegenerate pencil realizations** — which graphs have one? Queued by the PI on 2026-11-18 as PENCIL-NONDEG, opened on
  2026-12-22 as Phase 46 and closed 2026-12-23 (ROADMAP §46): this entry is a pointer. The two known necessary conditions
  suffice (`thm:pencil-nondegenerate-characterization`; `notes/PencilNondeg.md`).
- **Two questions Phase 46 leaves** (2026-12-23); neither has a first experiment. *Which multigraphs with the two conditions have a
  nondegenerate realization at the deficiency rank?* Claim (c) settles the simple graphs. Parallel edges share a hinge, so
  `def_d(G) = def_d(G_s)` is necessary, as in `thm:pencil-parallel-edges`. Whether it is sufficient is open: the degrees of `G`
  count parallel edges, so `G` can have more bodies of degree at least three than its simple graph `G_s`. *How large must a finite
  field be for a given graph with the two conditions to have a nondegenerate realization over it?* Over every finite field some
  graph has none (`lem:pencil-finite-field`).
- **Four more questions the pencil theorem leaves**, recorded
  2026-11-18 from PENCIL-READ (`notes/Phase45-design.md` §7, with what
  is known of each). Which multigraphs satisfy claim (b)? (Answered in
  Phase 46, `thm:pencil-parallel-edges`, and the next in part,
  `thm:pencil-distinct-points-panels`.) Can claim
  (b) give distinct points and distinct panels together, beyond simple
  two-edge-connected graphs with no planar-rigid set? Is dimension
  three the hardest case? Does the theorem fail over finite fields, or
  hold over fields large relative to the graph? The last two are
  impressions from the proof; none has a first experiment yet.

## Tier B — formalization targets (known mathematics, extends in-tree layers)

- **Body-rod-bar + Dilworth truncation** — Tanigawa 2012
  (arXiv:1010.5699): the generic body-rod-bar matroid = union of `D`
  graphic matroids with one Dilworth truncation per rod; alternative
  proofs of Tay's rod-bar and identified-body-hinge theorems
  (Tay, *Linking (n−2)-dimensional panels in n-space II*, Graphs
  Combin. **5** (1989), 245–273). Would extend `Matroid/` with
  Dilworth truncation (independent mathlib value) and is the ambient
  theory IDENT-PANEL sits over — a natural prerequisite phase for it.
- **Picture matroid** — Whiteley, *A matroid on hypergraphs, with
  applications in scene analysis and geometry*, Discrete Comput. Geom.
  **4** (1989), 75–95, Theorems 2.3 and 3.1: at a generic picture of an
  incidence structure the incidences are independent iff
  `i′ ≤ v′ + 3f′ − 3` on every nonempty subset; its Corollary 3.2, the
  count with −4 for sharp pictures, is Sugihara's conjecture.
  The tool behind its Theorem 5.4, so IDENT-PANEL's prerequisite at
  `d = 2`; with a merging lemma it also gives the pencil proof's
  `dim L(q) = 3 + def₂(G)` without Katoh–Tanigawa
  (`notes/pencil-scenes/q1-count.md`). Needs hypergraph count matroids
  and their rank formula. Recorded 2026-11-11 from PENCIL-SCENES
  (`notes/PencilScenes.md` §6); moves up if IDENT-PANEL opens before
  ORIGAMI.
- **Three leads on the pencil proof**, recorded 2026-11-11 from
  PENCIL-SCENES (`notes/PencilScenes.md` §7 and §5b), all unchecked.
  Crapo 1989's Euler characteristic (LNCS **391**, 213–224) may give
  `3 + def₂(G)` on the closed neighbourhoods, a third route to
  `dim L(q)`; needs a committed script. When `d − 2 ≥ def₂(G)` every
  general configuration over a main picture projects one universal
  lift (Crapo–Ryan 1986 §8), which might replace the every-dimension
  coverage's large-`d` cases. A configuration is the flat structure
  sheared along its own flex, which suggests a first-order argument
  for the gap `def₂ − def_d`.
- **Body-bar-and-hinge** — Jackson–Jordán, Eur. J. Combin. **31**
  (2009), 574–588: mixed bars + hinges; the natural completion of the
  Phases 13–16 layer.
- **Frameworks with boundaries** — Katoh–Tanigawa, *Rooted-tree
  decompositions with matroid constraints and infinitesimal rigidity
  of frameworks with boundaries* (arXiv:1109.0787): pinned/grounded
  bodies; extends the tree-packing layer.
- **Direction-rigidity** — Whiteley's characterization
  (*Some matroids from discrete applied geometry*, Contemp. Math.
  **197** (1996), 171–312, Thm 8.2.2), short Dilworth-truncation proof
  in Tanigawa 2012 §6. Small, count-matroid-adjacent.
- **Molecular matroid rank function** — KT 2011 §7's own open end:
  Cor. 5.7 computes whole-graph rank of `G²` only. Status check
  against the Cruickshank–Jackson–Jordán–Tanigawa survey
  (arXiv:2508.11636) before treating as open; close to the formalized
  deficiency-matroid surface either way.
- **Tanigawa's Problem 2** — tree-decomposition form of the
  identified-body-hinge count (possibly false; hypergraph
  spanning-connected packing is NP-hard). Combinatorial;
  pebble-game-side interest.

## Tier C — recorded, not recommended

- **ℓ³ₚ minimal rigidity of block-and-hole graphs** — CCK
  arXiv:2309.06804, Conjecture 4.2. Rides on ORIGAMI's
  vertex-splitting engine (noted in `notes/Origami.md`); revisit only
  after that engine lands, and it also needs the normed-space rigidity
  base layer (Dewar–Kitson–Nixon).
- **Global rigidity of discus-and-hole graphs** — CCK Conjecture 4.3.
  Opens the entire global-rigidity front (stress matrices, Connelly
  sufficiency, Hendrickson necessity): a program of its own with
  little overlap with in-tree material.
