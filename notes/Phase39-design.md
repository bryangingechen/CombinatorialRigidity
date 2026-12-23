# Phase 39 — PENCIL opening recon (R1–R3 design record)

**Status: FROZEN live-cited technical archive** (the `notes/<topic>-design.md`
pattern, `notes/CLAUDE.md` *One canonical home per content type*). Written by
the 2026-07-23 opening-recon design pass against `notes/Phase39.md`'s
*Opening recon questions*; extended by the 2026-07-24 **W3–W5 route
recon** (§W3–W5 route recon below — attack order, the W3 route verdict
with a refutation of candidate (a), the revised W4/W5 route analysis
with new discriminating numerics, and the W3 leaf decomposition with
typechecked signatures), and by the 2026-07-30 recon day.

> **FROZEN — do not compress, and do not delete body text** (decided
> 2026-08-05 by the notes-reorganization pass; the second documented exception
> to `notes/CLAUDE.md`'s ~1500-line `*-design.md` tripwire, after
> `Phase23-design.md`). The tripwire's normal disposition — *closed arcs
> compress to verdicts* — does **not** apply here, and the reason is
> measurable. This file carries **119 live Lean doc-comment anchors across 17
> files**, and **84 of them target body sub-items inside three sections**:
> §"W5 leaf decomposition" (60 anchors, at `L4`, `L5`, `L6a`/`L6b`/`L6d`,
> `L5-cut-i`…`v`, `L5-cut-v-a`…`f`, "Cut-arm route verdict" item 3, "Blocker
> verdict", "Feasibility propagation", "v-f decomposition"), §"W5-L7 research
> recon" (12, at "L7c decomposition", "Lean decomposition", "residue (iv)"),
> and §"W5 design pass" (12, at "verdict 1"/"verdict 2"). A body-shrink would
> leave those 84 doc-comments pointing at derivations that no longer exist — a
> **dangling claim**, which is worse than a dangling path because nothing
> gates it.
>
> The precedent cited for compressing a design doc,
> `Phase22-realization-design.md` (8,590 → 1,939 lines with **zero** repoints),
> had **8** anchors — that is *why* it cost nothing. `Phase23-design.md`, at
> **136**, was frozen for exactly this reason. At 119 this file is the
> `Phase23-design.md` case, not the `Phase22` one. `notes/pencil/fanout.md`
> *Shared mechanics* already treats it as frozen operationally ("no agent
> edits … `notes/Phase39-design.md` (frozen)").
>
> **What is allowed:** appending a new dated recon arc, and editing this
> header/index. **What is not:** shrinking, deleting, or renaming any section
> heading or anchored sub-item. Compression is available only as a deliberate
> round that repoints all 119 Lean doc-comments in the same commit — a
> coordinator decision, never a side errand.

**Arc index — navigation.** Line ranges are as of this commit; the heading text
is the durable anchor. "Anchored" = targeted by Lean doc-comments, so its body
is load-bearing.

| arc | lines | state | Lean anchors |
|---|---|---|---|
| Verdict summary | 76–120 | the file's own summary | — |
| R1 / R2 / R3 — opening recon | 121–446 | CLOSED (verdicts one-lined in `Phase39.md`) | 3 (§R1, §R3) |
| Decomposition (W0–W5) | 447–494 | CLOSED | 1 (W0) |
| W3–W5 route recon (2026-07-24) | 495–868 | CLOSED | 4 |
| W5 design pass (2026-07-24) | 869–1046 | CLOSED | **12** (verdict 1/2) |
| **W5 leaf decomposition** | 1047–2721 | CLOSED | **60** — the densest arc |
| **W5-L7 research recon (2026-07-30)** | 2722–3243 | CLOSED (`hsplit` closed in full) | **12** |
| (K) route-1 gate (2026-07-30) | 3244–3341 | CLOSED — locality REFUTED | — |
| (K) non-constancy recon (2026-07-30) | 3342–3516 | CLOSED — PARTIAL, left (K-tight) | — |
| (K) literature hunt (2026-07-30) | 3517–3594 | CLOSED — NO HIT; **canonical home of that bibliography** | — |
| (K-bare) extension-route recon | 3595–3769 | CLOSED — NO-GO; minimal statement (K-bare-ext) | — |
| W4 decomposition recon (2026-07-30) | 3770–3995 | **live as W4's canonical leaf list**; W4 reopened 2026-09-23 (`notes/pencil/W4-reopen.md`) | — |
| W4-L4 identification recon (2026-07-30) | 3996–4176 | **live** with the above | — |
| **Lean-track design pass (2026-09-15): items 1–2** | 4259–4588 | **PINNED** — red nodes in `pencil.tex`; first build G1+G2 | — |
| **Field-hypothesis recon (2026-09-15): item 3** | 4591–4732 | **SETTLED** — option C (PI): reduction stays `[Infinite K]`, hypothesis on the kernels; char-2 probe handed to the (GR-10) attack | — |
| **R2 recon (2026-09-16): item 4** | 4736–5098 | **RECORDED** — (a) rank bridge exact, (c) side feasibility by reconstruction, (d) `hK` weakening confirmed; **(b) SETTLED (α)** by the user 2026-09-16 and applied by the arc below; (GR-10) scope still the user's | — |
| **Kernel restatement (2026-09-16): item 5** | 5099–5194 | **LANDED** — the restated `hK`/`hbareSplit` (IH + (d) + (α)), the new motive `HasDistinctPencilRealization`, the arm ripple as it actually discharged, and the (c) adder's home. **Read this, not the pinned blocks, for the kernels' current form** | — |
| **Item-6 carrier recon (2026-09-16): item 6** | 5195–5756 | **RECORDED** — 6a *proved* sorry-free; 6b correct as transcribed but **false without `¬ G.Adj u v`** and needing the `g` carrier; 6c's carriers proposed with sites, only C1+C4-at-`U=⊥` consumed by S14(i)–(ii); Layer A/B/C build order; D1–D5 open. **Read this for what item 6 is** | — |
| **C2ℓ route spike (2026-09-17): item 6, Layer C2ℓ** | 5761–5831 | **LANDED** — the pivot is that `weldedRank` is a **codimension** (B7); the landed relative hub transfers verbatim to merged labelings; `hu`/`hv` provably necessary and `hne` dead; two dispatch claims refuted (`Subspace.` not `Submodule.dualAnnihilator_inf_eq`; the weld-graph route is redundant, not blocked) | — |
| **X₀ architecture recon (2026-09-25)** | 5833–6092 | **RECORDED, for the PI** — the `X₀` theorems discharge `hK`, `hbareSplit` and `hcontract` except W4-A; a simpler `pencil_conjecture_of_arms_pair` route compiles (spike, two `sorry`s); no landed theorem replaces Jackson–Jordán (the candidate is the KT spine at `n = 2`) | — |
| **`n = 2` sizing recon (2026-09-25)** | 6094–end | **RECORDED, for the PI** — the landed KT spine extends to `n = 2` over every infinite field (compiler-checked: floor `6 ≤ D` → `3 ≤ D`, one triangle case repaired); replaces every Jackson–Jordán use; ~3–6 commits; diffs verbatim | — |
| Higher-`d` note / Citations | 4177–4217 | orientation; citation record | — |

The kernel-(K) *mathematics* is **not** here — it is `notes/pencil/workbook/`
(the workbook) and `notes/pencil/strategy.md`. This file is the dated recon
record and the W5/W4 leaf decompositions.

Methods used: KT primary source (`.refs/`
katoh-tanigawa-2011-molecular-conjecture.pdf; page pointers verified
against the printed headers this session), landed definition bodies
(files cited per claim), a typechecked statement spike (`lake env
lean`, scratch only, 2026-07-23 — the candidate Lean shapes below are
transcribed from it verbatim), and exact-rational rank experiments on
the d = 3 body-hinge model (method in §R2; scripts were scratch-only,
the configurations and results are recorded below).

## Verdict summary

- **R1 — CONFIRMED, statement pinned.** The panel-side pencil statement
  needs the Phase-35 containment model (`HasCoplanarPanelRealization`)
  plus a per-body concurrency pin through a homogeneous point; the meet
  model cannot express it (coincident panels are *forced* for some
  graphs, see the collapse finding). The two sides are projectively
  dual on-stratum via the landed `screwComplementIso`, modulo one new
  transport lemma (first buildable leaf). The stratum is satisfiable
  for every spanning multigraph. **Surprise:** for some graphs (K4,
  K3,3, the 3-path theta on 5 vertices) the molecular pencil stratum
  *collapses* to the all-atoms-coplanar locus — and the planning note's
  "all-atoms-coplanar is known rank-deficient" is **false in the
  body-hinge model for those graphs** (it is a bar-joint-side fact;
  see §R2). No refutation arises from the collapse.
- **R2 — conjecture survives every test.** Exact-rational rank
  experiments: pencil-generic realizations attain the full target rank
  on every graph tested, including graphs with four degree-3 bodies at
  the tight minimal-0-dof count (subdivided K4) and five degree-4
  bodies (subdivided K5), and including the forced-coplanar graphs.
  The deep all-atoms-coplanar locus is rank-deficient exactly when
  `2|E| < 3|V| − 3`, with deficit `(3|V| − 3) − 2|E|` in every run —
  so "generic-in-stratum" bookkeeping is genuinely needed for sparse
  graphs, as the planning note anticipated.
- **R3 — KT's route does NOT survive verbatim; the conjecture is not a
  warmup.** The per-case ledger (§R3): Lemma 6.2 and Lemma 6.8 / Case
  II survive with pencil-pinned hinge choices; Lemma 6.13's Claim-6.12
  extensor-span argument fails by **exactly one dimension** (span 6 →
  5, numerically confirmed) when both chain ends have degree ≥ 3; the
  Case-I connecting-hinge glue (Lemma 6.3/Claim 6.4) and even the outer
  Theorem-5.6 strip-and-extend layer break *earlier*, because the
  containment-freedom KT spends there ("any line in the panel meet")
  is consumed by cross-body point incidences the pencil pin adds.
  A grounded refutation was **not** found; a proof needs new
  mathematics in three named places (§Decomposition).

**Recommendation.** The phase should not proceed on the "warmup, no
new carrier material" premise. Either (a) proceed with the pinned
statement and the §Decomposition plan, treating the three open cores
as research-scale obligations, or (b) close the phase with this recon
as its deliverable (statement pinned + numerically supported + route
obstruction mapped), leaving the conjecture open. **User adjudication.**

---

## R1 — statement and satisfiability

### The pinned statement (informal)

Fix d = 3 (grade k = 2, `D = screwDim 2 = 6`). A **pencil panel
realization** of a spanning multigraph `G` is a body-hinge framework
`F` on `G` together with, per body `v`, a nonzero homogeneous *normal*
`n_v ∈ K⁴` and a nonzero homogeneous *point* `q_v ∈ K⁴` with
`q_v ⬝ n_v = 0`, such that every link's supporting extensor is nonzero,
lies in both endpoint panels (`n_u^⊥`, `n_v^⊥`), **and passes through
both endpoint points** (`q_u`, `q_v`). The **pencil conjecture**: every
spanning multigraph has a pencil panel realization attaining the
deficiency rank, i.e. `F.RankHypothesis (G.deficiency 3)` — the exact
analogue of `theorem_55_6_multigraph_d3` with the realization predicate
strengthened.

Molecular reading (`G²`/bond-star form): there exist `ends` and centres
`c` with `(molecularOfCentres G ends c).RankHypothesis (G.deficiency
3)` and, at every atom `v`, a plane through `c v` containing all of
`v`'s neighbours (bond-star coplanarity). Concurrency is automatic on
this side; only the coplanarity conjunct is added relative to the
landed `exists_molecular_rankHypothesis_generalPosition`
(`Molecular/Molecule/Modelling.lean`) — but note that theorem's
general-position conjunct (`SimpleGraph.IsGeneralPositionPlacement`,
no 4 coplanar atoms) is **incompatible** with the pencil stratum
(a degree-3 bond-star coplanarity *is* four coplanar atoms), so the
pencil molecular statement drops it; consequences for the `G²`
dictionary are in §R2 (*the coplanar caveat*).

### Candidate Lean shapes (typechecked spike, 2026-07-23)

The following typechecked against the landed carriers with `lake env
lean` (no errors/warnings); signatures are honest, names tentative:

```lean
/-- Projective dual of `ExtensorInPanel`: the screw element passes
through the homogeneous point `q`. -/
def ExtensorThroughPoint {k : ℕ} (C : ScrewSpace K k) (q : Fin (k + 2) → K) : Prop :=
  ∃ p : Fin k → Fin (k + 2) → K,
    C.val = extensor p ∧ q ∈ Submodule.span K (Set.range p)

def HasPencilPanelRealization {k : ℕ} (G : Graph α β) (F : BodyHingeFramework K k α β)
    (normal : α → Fin (k + 2) → K) (point : α → Fin (k + 2) → K) : Prop :=
  HasCoplanarPanelRealization G F normal ∧
  (∀ v ∈ V(G), point v ≠ 0) ∧
  (∀ v ∈ V(G), point v ⬝ᵥ normal v = 0) ∧
  (∀ e u v, G.IsLink e u v →
    ExtensorThroughPoint (F.supportExtensor e) (point u) ∧
    ExtensorThroughPoint (F.supportExtensor e) (point v))
```

Target statement: `∀ G` spanning (multigraph, fresh-edge-supply binder
as in `theorem_55_6_multigraph`), `∃ F normal point,
HasPencilPanelRealization G F normal point ∧ F.RankHypothesis
(G.deficiency 3)`.

Design notes on the shape (each a deliberate choice, revisitable):

- `ExtensorThroughPoint` mirrors `ExtensorInPanel`'s witness shape
  (`Molecular/RigidityMatrix/Basic.lean:291`) including its
  built-in decomposability and its degenerate `C = 0` admissibility;
  nonzero-ness rides the realization's separate conjunct, as there.
  Since the realization forces `C ≠ 0`, `span (range p)` is the
  well-defined support of `C` and the predicate is honest.
- The `point v ⬝ᵥ normal v = 0` incidence is *forced* at any body with
  a genuine hinge (the hinge's 2-dim span contains `q_v` and sits in
  `n_v^⊥`); including it as a conjunct makes isolated bodies honest
  and the stratum self-dual on the nose.
- Concurrency of two coplanar lines is projectively automatic, so the
  pin only bites at bodies of degree ≥ 3 — as the planning note said —
  *and* the homogeneous `point` correctly admits concurrency points at
  infinity (two parallel hinge lines in a panel), which the affine
  reading would miss.

### Containment model confirmed necessary

Two independent confirmations of the planning note's suspicion:

1. **Forced coincidence.** For K4 the panel-side pencil conditions
   force every panel to contain all four points `q_v`, hence (points
   spanning a plane) all four panels *coincide* — expressible only in
   the containment model (`rem:coplanar-conventions` freedom, KT Lemma
   5.3's coincident-panel trick, `notes/Phase35.md`).
2. **Two-body multigraph.** Two bodies with 3 parallel edges: distinct
   panels force all three hinges equal to the meet line (rank ≤ 5 < 6
   = target), while the coincident-panel pencil (common plane, common
   point, three distinct pencil lines) attains 6: the spans of two
   distinct lines' extensors already intersect trivially, so the
   stacked `C_i^⊥` row spaces fill `K⁶`. (Same mechanism as KT Lemma
   5.3, p. 670, with the pencil pin satisfied for free.)

### Projective duality on-stratum

The landed polarity `screwComplementIso`
(`Molecular/Molecule/Duality.lean:69`) already carries the framework
transport (`molecularOfCentres_mapExtensor_screwComplementIso`,
`Duality.lean:110`) and the extensor-level identity
`screwComplementIso_lineExtensor` (join of poles ↦ meet of panels).
The pencil stratum is **self-dual**: the polarity swaps
`(normal, point) ↦ (point, normal)` per body. What is missing is one
predicate-transport lemma (first buildable leaf, W0 in
§Decomposition):

```
ExtensorThroughPoint C q ↔ ExtensorInPanel (screwComplementIso C) q
```

(and its inverse-direction sibling), buildable from the landed
join=meet duality `extensor_join_proportional_complementIso_meet`
(`Molecular/Meet.lean:1876`) and the `panelSupportExtensor` containment
facts (`Molecular/AlgebraicInduction/PanelLayer.lean:664`). With it,
the molecular-side and panel-side pencil statements transport into one
another along the landed `BodyHingeFramework.mapExtensor` machinery
exactly as the Phase-25 duality did for the unpinned statements.

### Satisfiability — and the collapse finding

The stratum is nonempty for **every** graph: the totally-coincident
witness (all panels one plane `Π`, all points one `q ∈ Π`, hinges
distinct lines of that one flat pencil) satisfies
`HasPencilPanelRealization` for any `G` (nowhere near target rank, but
satisfiability per se is trivial). Molecular side: any placement with
all atoms coplanar and distinct satisfies bond-star coplanarity.

**The collapse finding (new; constrains what "generic in stratum" can
mean).** For graphs with rich degree-≥3 adjacency the *whole* molecular
pencil stratum degenerates:

- **K4**: bond-star coplanarity at any vertex = all four atoms
  coplanar. Stratum = all-coplanar locus exactly.
- **K3,3**: the three stars of one side force the other side's plane
  and vice versa; away from collinear-triple degeneracies the stratum
  is again the all-coplanar locus.
- **theta(2,2,2)** (two degree-3 vertices joined by three length-2
  paths): the two stars share all three interior atoms; both hub atoms
  are forced into the interior atoms' plane — all-coplanar again.
- Any 3-regular graph containing a triangle collapses (the star of a
  triangle vertex contains the triangle).

By contrast, for sparse graphs (the minimal-`k`-dof regime KT's
induction actually walks, average degree < 2.4), degree-3 vertices are
separated by degree-2 chains, each star imposes one independent
codimension, and the stratum is far larger than the all-coplanar locus
— there "generic in stratum" is meaningful and the all-coplanar locus
is genuinely *deeper* (and rank-deficient, §R2). The pinned statement
is existential, so the collapse does not change the statement; it
kills any hope of a *uniform* "pencil-generic ⇒ full rank" claim
(false for sparse graphs' coplanar locus, vacuous-but-true for K4's).

## R2 — truth sanity (exact-rational rank experiments)

Method: molecular model over ℚ. Hinge extensor for edge `uv` =
`ĉ_u ∧ ĉ_v` (Plücker in Λ²ℚ⁴, `ĉ = (c,1)`); motions = `{S : V → ℚ⁶ |
S_u − S_v ∈ span C_e}`; `rank R = rank A − |E|` for the stacked system
`S_u − S_v − t_e C_e = 0`. Exact fraction Gaussian elimination (no
floating point). Pencil-stratum samples parametrized directly (star
planes chosen, neighbours placed inside them); several independent
random samples per configuration. Targets = `6(|V|−1) − def(G̃)`,
cross-checked against fully-generic-placement baselines (which realize
the target by the landed `molecular_conjecture` / Tay count).

| configuration | rank | target `6(|V|−1)` |
|---|---|---|
| K4 generic | 18 | 18 |
| K4 all-coplanar (= its entire pencil stratum) | **18** | 18 |
| K3,3 generic | 30 | 30 |
| K3,3 all-coplanar (= its pencil stratum) | **30** | 30 |
| theta(2,2,2) generic | 24 | 24 |
| theta(2,2,2) all-coplanar (= its pencil stratum) | **24** | 24 |
| theta(3,3,2) generic baseline (7 vertices, 8 edges, two deg-3 hubs) | 36 | 36 |
| theta(3,3,2) pencil-generic, 5 samples | **36** | 36 |
| theta(3,3,2) all-coplanar (deep stratum) | 34 | 36 |
| subdivided K4 (16 vertices, 18 edges — tight `5|E| = 6(|V|−1)`, four deg-3 bodies) generic | 90 | 90 |
| subdivided K4 pencil-generic, 3 samples | **90** | 90 |
| subdivided K4 all-coplanar (deep) | 81 | 90 |
| subdivided K5 (25 vertices, 30 edges, five deg-4 bodies) generic | 144 | 144 |
| subdivided K5 pencil-generic, 2 samples | **144** | 144 |

Findings:

1. **The conjecture survives every test**, including the first
   interesting cases the phase note asked for (degree-3 bodies:
   theta(3,3,2), subdivided K4) and beyond (degree-4: subdivided K5;
   forced-coplanar dense graphs: K4, K3,3, theta(2,2,2)).
2. **The planning note's negative-data claim is corrected.**
   "All atoms in one common plane is rank-deficient" is a
   **bar-joint-side** fact (a coplanar placement of `G²` is flexible;
   e.g. coplanar K4 bar-joint rank 5 < 6) — it is *false* for the
   body-hinge molecular framework when `2|E| ≥ 3|V| − 3` (K4, K3,3,
   theta(2,2,2) all attain full target *on* the coplanar locus). The
   Whiteley `G²` dictionary does not apply there: the landed dictionary
   route consumes `IsGeneralPositionPlacement` (no four coplanar
   atoms), which every pencil placement with a degree-≥3 atom violates.
   **Consequence:** PENCIL is a body-hinge statement; no `G²`/bar-joint
   corollary follows from it without new dictionary work at degenerate
   placements (out of scope).
3. **Where the coplanar locus *is* deficient, the deficit is exactly
   the spline count.** Writing all hinge extensors into
   `W = Λ²(plane) ≅ K³`, motions decompose as 3 (transversal) + the
   space of per-vertex affine functions on the plane agreeing across
   each edge's line (a vertex-based Maxwell-lifting space); counting
   gives rank deficit ≥ `(3|V| − 3) − 2|E|` when positive, and every
   run met it with equality (theta(3,3,2): 2; subdivided K4: 9).
   This grounds the "generic-in-stratum only" bookkeeping: for sparse
   graphs the deep coplanar locus really is bad, and any pencil proof
   must stay away from it.

Caveat: numerics are recon evidence, not proof; samples cover the
parametrized open part of the stratum's incidence variety (star planes
free, neighbours inside), which is the component the conjecture is
about.

## R3 — which KT case breaks

Notation: KT pointers are to the `.refs` copy (printed page headers);
landed pointers to `Molecular/AlgebraicInduction/`. The induction
maintains, per KT, a *generic nonparallel* realization for simple
graphs (§5.1, p. 668) — the landed formalization reworks that device
into seed-polynomial genericity (Phase 21b/22). A pencil analogue must
carry its own in-stratum genericity; that cross-cutting obligation is
listed once in §Decomposition and omitted from the per-case ledger.

**Ledger** (pencil status of each KT case):

- **Base cases** (|V| = 2, p. 671; Lemma 5.3 pp. 669–670; Lemma 5.4
  cycles). **Survive.** Lemma 5.3's coincident-panel pair: choose the
  two distinct hinges through a common point of the shared panel —
  the pin is free (§R1 two-body example). Cycles are all-degree-2:
  the pencil condition is vacuous (concurrency of two coplanar lines
  is automatic); KT's realization is already pencil.
- **Not 2-edge-connected** (Lemma 6.1, p. 672;
  `case_cut_edge_realization_gen`). **Repairable, new positioning
  lemma.** The new cut hinge `Π₁(u) ∩ Π₂(v)` must pass through the
  endpoint pins `pt₁(u)`, `pt₂(v)` when those bodies have degree ≥ 3 —
  two incidence conditions between the two component realizations,
  satisfiable by repositioning one component (landed projective
  invariance gives the transport; freedom 15-dim vs 2 conditions) plus
  a nondegeneracy argument. Moderate, not structural.
- **Nonsimple / parallel-pair contraction** (Lemma 6.2, pp. 673–674;
  `case_I_realization_nonsimple_gen`). **Survives.** The two parallel
  hinges are chosen as two distinct lines through the merged body's
  pin `pt(v*)` inside the shared panel; every other body's hinge lines
  are untouched.
- **Case I, proper rigid subgraph** (Lemma 6.3 + Claim 6.4,
  pp. 674–675; Lemma 6.5, p. 676; `case_I_realization_all_k`,
  `case_I_realization_h65`). **Breaks structurally — first open
  core.** Each connecting edge `uv ∈ δ(V′)` gets hinge
  `Π₂(u) ∩ Π₁(v)`; the pencil pin demands it pass through *both*
  `pt₂(u)` and `pt₁(v)`, i.e. `pt₂(u) ∈ Π₁(v)` and `pt₁(v) ∈ Π₂(u)` —
  two incidences per connecting edge, unbounded in number, *not*
  producible by genericity (genericity makes them fail) nor by the
  15-dim relative repositioning. Keeping the contracted realization's
  connecting hinges unchanged instead forces, at any `V′`-body carrying
  ≥ 2 connecting edges, `pt₁(v) = pt₂(v*)` and `Π₁(v) = Π₂(v*)` — a
  coincidence cluster that demands a *prescribed-boundary* pencil
  realization of `G′` (new IH strengthening; not obviously false —
  the containment model tolerates coincidences and the dense-collapse
  numerics attain full rank — but new mathematics). The Lemma-6.5
  sub-case has an extra wrinkle: its free plane `Π°` must contain
  `line(pt(a), pt(b))`, which collides with the `Π° ⊉ Π(a) ∩ Π(b)`
  requirement exactly when `ab ∈ E` and `pt(a) ≠ pt(b)` both lie on
  the meet.
- **Case II, `k > 0` splitting** (Lemma 6.8, pp. 677–679, eq. (6.12);
  `case_II_realization_all_k`). **Survives with the pin.** The free
  hinge `L ⊂ Π(a)` becomes `L` in the pencil of `(pt(a), Π(a))` when
  `deg_G(a) ≥ 3` (note `pt(a) ∈ q(ab)`, so the re-inserted body `v`
  takes point `pt(a)` and panel `Π(a)`, and both its hinges pass
  through it); the (6.16) block-triangular rank count needs only
  `rank r(L) = D − 1`, true for any genuine line. Bodies `b` keep
  their hinge lines verbatim. KT's closing Lemma-5.2 nonparallel
  rotation would break the pin at `b`, but the containment-model
  formalization does not perform it — only the carried genericity
  conjunct (cross-cutting obligation) replaces it.
- **Case III, `k = 0`** (Lemma 6.10 pp. 680–691; general-`d` Lemma
  6.13 pp. 692ff; landed `case_III_candidate_dispatch` +
  `case_III_realization`, `CaseIII/Realization.lean`, with the span
  argument as `exists_complementIso_ne_zero_of_homogeneousIncidence`
  (+`_gen`), `RigidityMatrix/Claim612.lean`). **The span inequality is
  the precise casualty — second open core.** The three candidates'
  freedoms (6.42, p. 690) are `L ⊂ Π(a)`, `L′ ⊂ Π(b)`, `L″ ⊂ Π(c)`.
  Under the pin: `L` stays fully free (`v`, `a` are the chain's
  degree-2 interior — *the pinning the phase note worried about does
  not occur at the re-inserted bodies at all*), but `L′`, `L″` are
  pinned to the pencils of `(pt(b), Π(b))`, `(pt(c), Π(c))` whenever
  the chain ends `b`, `c` have degree ≥ 3. Claim 6.12's span (6.45)
  then degrades: a flat pencil's extensors span 2 (not the panel's 3),
  and the shared hinges `q(ab) ∈ Λ²Π̂(a) ∩ pencil(b)`,
  `q(ac) ∈ Λ²Π̂(a) ∩ pencil(c)` force
  `dim(Λ²Π̂(a) + pencil(b) + pencil(c)) ≤ 3 + 2 + 2 − 1 − 1 = 5 < 6`.
  Numerically confirmed on random incidence-respecting configurations:
  KT's unpinned span = 6, the pencil-pinned span = 5, always (and 4 if
  one pins all three). The escape hatch for the obstruction vector `r`
  (the Claim-6.11 redundancy row combination, eqs. (6.24)/(6.44)) is
  exactly 1-dimensional; whether `r` avoids it pencil-generically is
  open (the R2 numerics show the *rank* survives on every tested graph,
  so either some candidate always works or full rank arrives without
  any of the three 6×6 minors — the dispatch is sufficient, not
  necessary). General-`d` remark: Lemma 6.13's chain `v₀v₁…v_d` has
  degree-2 interior, so the same picture holds — only the two chain
  *ends* get pinned; the shortfall arithmetic in general `d` was not
  computed (PENCIL is a d = 3 question).
- **Outer Theorem-5.6 layer** (strip-and-extend, p. 670;
  `theorem_55_6_multigraph`, extension via
  `exists_extensor_in_two_panels_grade`). **Breaks — third open
  core.** A re-added edge `uv ∉ E(G′)` needs a hinge in
  `Π(u) ∩ Π(v)` through `pt(u)` *and* `pt(v)` — i.e.
  `line(pt(u), pt(v)) ⊆ Π(u) ∩ Π(v)`, the same cross-body incidences
  as Case I, which the stripped realization does not provide. KT's
  projective move (make all panel meets nonempty) is too weak. The
  pencil analogue must either prove the statement on the full graph
  directly or strip only edges whose re-addition is pencil-compatible.
  (The R2 numerics on K4 — full pencil rank with all six edges live —
  show the *statement* is fine; it is the strip *route* that dies.)

**Direct R3 answers.** (a) Lemma 6.13's extensor-span argument does
*not* survive as stated: not because the *new* (re-inserted) hinge is
pinned through the split body's point — it is not; degree-2 concurrency
is free — but because the two *chain-end* candidates' hinge choices
are pinned, shrinking Claim 6.12's span from 6 to 5. (b) The first
inequality that consumes panel-only freedom, in the order KT's proof
runs for a general multigraph, is already the Theorem-5.6 extension
step (p. 670); within the Theorem-5.5 induction it is Claim 6.4
(p. 675, the Case-I genericity glue); the deepest and sharpest is
Claim 6.12 / eq. (6.45) (pp. 690–691) with the quantified 1-dim
shortfall.

## Decomposition (if the phase proceeds)

Buildable now, in dependency order (W0–W2 are compiler-ready against
landed machinery; W3+ carry the open cores):

- **W0 — statement layer + self-duality.** Land
  `ExtensorThroughPoint`, `HasPencilPanelRealization` (spike shapes
  above), the predicate-transport lemma
  `extensorThroughPoint_iff_extensorInPanel_screwComplementIso` (from
  `extensor_join_proportional_complementIso_meet`), and the stratum
  self-duality
  (`mapExtensor screwComplementIso` carries pencil realizations to
  pencil realizations with `(normal, point)` swapped). Open the
  blueprint chapter on these nodes (per the phase-open deferral).
- **W1 — base cases.** Pencil Lemma 5.3 (two distinct pencil lines in
  a coincident panel; rank D via the landed span mechanics), pencil
  cycles (KT Lemma 5.4's realization is already pencil — check and
  wrap), the two-body/three-edge worked example as a nonvacuity
  witness (mirrors `AlgebraicInduction/Nonvacuity.lean`).
- **W2 — the two-pencil extension lemma.** The honest replacement for
  `exists_extensor_in_two_panels_grade`: a nonzero extensor in both
  panels and through both points exists **iff** `pt(u) ∈ Π(v) ∧
  pt(v) ∈ Π(u)` (+ degenerate/coincident cases) — stated with its
  true hypotheses, quantifying exactly the Case-I/outer-layer
  obligations rather than hiding them.
- **W3 — open core 1 (outer layer).** *Route settled 2026-07-24, see
  §W3–W5 route recon:* candidate (a) (pencil-compatible strip) is
  refuted; route (b′) — the induction restated on all spanning
  multigraphs, no strip, dispatch via the new min-degree-3 lemma —
  is adopted, with the leaf decomposition W3-L0…L7 pinned there.
- **W4 — open core 2 (Case I glue).** *Route reshaped 2026-07-24, see
  §W3–W5 route recon:* the coincidence-cluster (keep-hinges) route is
  refuted deterministically; the survivor is KT's Claim-6.4
  specialization architecture on the cross-incidence-constrained
  family, with the G′-block witness numerically confirmed (N3) and the
  joint-genericity device + witness generality as the remainder.
- **W5 — open core 3 (Claim 6.12 shortfall).** *Route settled
  2026-07-24, see §W3–W5 route recon:* the escape-line numerics (N2)
  confirm the genericity route — `r` misses the 1-dim line and all
  three candidates individually work, so the target is the
  single-candidate obligation `r ⬝ Λ²Π̂(a) ≠ 0` pencil-generically via
  the in-stratum genericity device (the cross-cutting obligation; the
  landed seed-polynomial device parametrizes free normal coordinates,
  while the pencil stratum's `(normal, point)` seeds live on the
  incidence quadric `q ⬝ n = 0`, rationally parametrizable — the N2
  sampler is the parametrization blueprint). No fourth candidate
  needed on current evidence.

## W3–W5 route recon (2026-07-24)

Commissioned by the coordinator per `notes/Phase39.md` *Hand-off*: settle
the attack order across the three open cores, pick W3's route, decompose
the first core into buildable leaves with pinned signatures. Methods:
KT primary source re-read (pp. 670, 674–675, 684, 690–691 against the
`.refs` copy), landed definition bodies (`Deficiency.lean`,
`Induction/Operations.lean`, `Induction/ForestSurgery/Reduction.lean`,
`AlgebraicInduction/Theorem55.lean`, `Molecule/Pencil.lean`), three new
exact-rational experiments (N1–N3 below, same model as §R2), and a
typechecked `lake env lean` signature spike (scratch, not committed; the
leaf shapes below are transcribed from it verbatim).

### Verdicts

1. **Attack order: W3 → W5 → W4.** W3 first because under the chosen
   route it is buildable *now* against landed machinery and its product
   is the induction skeleton that turns W4 and W5 from prose cores into
   pinned Lean interface-hypotheses (the project's carry-the-crux idiom).
   W5 second: its route is now numerics-confirmed (N2) and bounded — a
   single-candidate genericity argument — and it forces building the
   **in-stratum genericity device** in its simplest habitat. W4 third: it
   consumes that same device on *constrained* substrata plus a
   witness-generality question that is the genuine research remainder, so
   it benefits from everything W3/W5 settle.
2. **W3 route: candidate (a) is REFUTED; candidate (b) is adopted in a
   sharpened form (b′)** — *no strip at all*: restate the induction
   target on **all spanning multigraphs** and let KT's own case moves
   carry every edge. Details and the refutation below.
3. **W5: the genericity escape is CONFIRMED viable (N2).** On the exact
   Case-III habitat, the obstruction vector `r` misses the 1-dim escape
   line in every exact-rational sample — indeed **each of the three KT
   candidates works individually**, so the route is: prove
   `r ⬝ Λ²Π̂(a) ≠ 0` pencil-generically (candidate `M₁` alone, the fully
   unpinned one) via the in-stratum genericity device. No fourth
   candidate construction is needed on current evidence.
4. **W4: the keep-the-contracted-hinges route (this doc's earlier
   "coincidence cluster" suggestion) is REFUTED as a uniform mechanism**
   (deterministic motion count on a 6-body instance, below) — but KT's
   *actual* Claim-6.4 architecture (re-choose connecting hinges, prove
   the hybrid block's rank by an in-family specialization; KT p. 675)
   survives in **constrained-family form**, and its G′-block witness
   exists on the discriminating instance (N3, rank 18/18). W4's
   remainder: the constrained-family joint-genericity device + witness
   generality for arbitrary boundary patterns.

### W3 — why route (a) dies, and what (b′) is

**Route (a) as stated cannot start.** "Strip only within stars, keeping
re-added edges' endpoints hinge-adjacent" requires every removed edge's
endpoints to stay adjacent in `G′` — impossible in a simple over-braced
graph. Witness K4 (`def = 0`): its minimal-0-dof spanning subgraphs are
exactly its three 4-cycles (a 4-edge spanning subgraph is a 4-cycle or a
triangle-plus-pendant, and the latter has `def = 1`; 5- and 6-edge
subgraphs contain spanning 4-cycles, so their bases can avoid a whole
edge fiber — not minimal), and the two stripped diagonals' endpoints are
nonadjacent in the surviving cycle.

**The repair is also dead.** The natural repair — prescribe the W2
cross-incidences at the removed pairs on `G′`'s realization, then extend
by `exists_extensor_two_pencils` + motion monotonicity — *collapses
rank*. On K4: the four cycle edges' cross-incidences are forced anyway
(W2 necessity, `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`),
so prescribing the two diagonal pairs makes **every panel contain all
four points**. If the homogeneous points span a 3-dim `W ⊆ K⁴`, every
(3-dim) panel contains `W`, hence *equals* `W`: all panels coincide and
every hinge extensor lies in the fixed 3-dim `Λ²W`. A C4 framework with
all four extensors in one `Λ²W` has motions of dim ≥ 6 + 3 − 2 = 7
(tree freedom 3, the one non-tree edge imposes only 2 conditions inside
`Λ²W`), so rank ≤ 24 − 7 = **17 < 18**; points spanning ≤ 2 dims force
all hinges equal (rank ≤ 5) or coincident-point degenerations that are
worse. N1 confirms: all-coplanar C4 rank = 17 in every sample (the
§R2 spline deficit `(3·4−3) − 2·4 = 1`), generic C4 = 18. Since
strip-extend transfers rank by motion monotonicity *alone* (re-added
edges contribute nothing — KT p. 670's own argument shape), a 17-rank
`G′` can never deliver an 18-rank K4. **Conclusion: on the pencil
stratum, re-added edges must contribute rank** (K4's own diagonals do:
its full pencil stratum attains 18, §R2), **so any route factoring
through "realize a proper spanning subgraph at full target rank, then
extend" is unsound. The extra edges must be carried through the
induction itself — route (b′).**

**Route (b′): the induction target is every spanning multigraph; the
strip disappears.** The keystone that makes KT's case dispatch total
*without minimality* is a new combinatorial lemma:

> **W3-L1 (min-degree-3 dispatch).** A loopless multigraph on ≥ 3
> bodies with every degree ≥ 3 has a proper rigid subgraph.
>
> *Proof route (elementary, against landed bricks):* pick a
> minimum-degree vertex `v` (degree `δ ≥ 3`). The handshake bound gives
> `|E| − δ ≥ δ(|V| − 2)/2 ≥ 3(|V| − 2)/2`, so the fibers of the edges
> avoiding `v` number `(D−1)(|E| − δ) ≥ (3(D−1)/2)(|V|−2) > D(|V|−2)`
> (true for `D > 3`), exceeding the sparsity cap on `V ∖ {v}` — the set
> is dependent in `M(G̃)` (`matroidMG_indep_iff`), hence contains a
> circuit, whose induced subgraph is rigid
> (`circuit_induces_isRigidSubgraph`, KT Lemma 3.4, landed), spans ≥ 2
> vertices (looplessness), and avoids `v` — proper. ∎

Consequences for the dispatch (all against landed vocabulary):

- *No proper rigid subgraph* ⟹ some vertex has degree ≤ 2; with 2EC
  (`two_le_degree_of_twoEdgeConnected`, landed) that degree is exactly 2
  — the chain-arm entry, with **no minimality hypothesis anywhere**.
- *Nonsimple* needs no arm of its own: a parallel pair on `{u,v} ⊊ V` is
  a proper rigid subgraph (`isKDof_zero_of_parallel_pair`, landed), so
  parallel classes route through the contract arm — which is where KT's
  Lemma 6.2 lives anyway (`case_I_realization_nonsimple`). The split arm
  gets simplicity for free (loopless + no parallel pair), mirroring the
  landed `simple_of_isMinimalKDof_of_noRigid` with looplessness supplied
  by the loop arm instead of minimality.
- *Minimality-vs-redundancy bookkeeping* drops out of the skeleton. Two
  facts sharpen the arms' burden (derived this recon from the circuit
  argument): for `k > 0`, "no proper rigid subgraph" *forces* minimality
  (a circuit's induced rigid span in a non-rigid graph is automatically
  proper), so the k>0 split arm (KT Case II — survives per §R3) sees
  exactly KT's minimal class; only the **k = 0 split arm** acquires a
  new residue class — rigid graphs with a *spanning* circuit and no
  proper rigid subgraph (e.g. C5, C6, which KT's minimal class already
  contains; plus their chorded variants if any survive the
  circuit-dispatch — likely none, open). That residue's split-off
  def-bookkeeping is part of the W5 arm's work and is flagged there.
- The contract arm needs the **minimality-free contraction bookkeeping**
  `def((G/E(H))̃) = def(G̃)` for proper rigid `H` (W3-L6a below) —
  extractable from the landed `contraction_isMinimalKDof` bricks (the
  matroid-contraction rank identity + `rank_add_deficiency_eq` are
  minimality-free; only the fiber-meeting half of
  `rigidContract_isMinimalKDof` consumed minimality).

**The (b′) motive and the GP caveat.** The reduction skeleton is
motive-generic (`P : Graph α β → Prop`), so it is *invariant* to how
W4/W5 resolve. But the wrapper's arm interfaces below are stated with
the **bare** existential motive `HasPencilRealization`, and — exactly as
in the landed program, where Theorem 5.5's motive is the conditioned
pair `(Simple → HasGenericFullRankRealization) ∧ HasPanelRealization` —
the W4/W5 arms will almost certainly need the IH strengthened by a
**pencil-generic conjunct** (the constrained-family argument of W4
consumes in-family genericity, not bare existence). The final motive is
therefore expected to be a conditioned pair whose generic half is the
in-stratum genericity device's output; pinning it is the *first W5
deliverable*, and the bare-motive wrapper W3-L7 below is explicitly
provisional on that. (Do not treat W3-L7's interfaces as final.)

### W3 leaf decomposition (typechecked shapes, 2026-07-24 spike)

All signatures typechecked with `lake env lean` against the landed tree
(statements `sorry`-bodied in the scratch spike; names tentative):

```lean
/-- W3-L0: the `V(G)`-relative pencil motive (the `P` of the reduction);
mirrors `HasPanelRealization` (M2) at grade 2. -/
def HasPencilRealization (K : Type*) [Field K] (n : ℕ) (G : Graph α β) : Prop :=
  ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
    HasPencilPanelRealization G F normal point ∧
    (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency n

/-- W3-L1: the min-degree-3 dispatch lemma. -/
theorem exists_isProperRigidSubgraph_of_three_le_degree
    [DecidableEq β] [Finite α] [Finite β] {n : ℕ} {G : Graph α β}
    (hD : 4 ≤ Graph.bodyBarDim n) (hV3 : 3 ≤ V(G).ncard) (hloop : G.Loopless)
    (hdeg : ∀ v ∈ V(G), 3 ≤ G.degree v) :
    ∃ H : Graph α β, H.IsProperRigidSubgraph G n

/-- W3-L6a: minimality-free rigid-contraction deficiency bookkeeping. -/
theorem rigidContract_deficiency_eq
    [DecidableEq β] [Finite α] [Finite β] {H G : Graph α β}
    {n : ℕ} [NeZero (Graph.bodyHingeMult n)]
    (hH : H.IsProperRigidSubgraph G n) {r : α} (hr : r ∈ V(H)) :
    (G.rigidContract H r).deficiency n = G.deficiency n

/-- W3-L2: the pencil reduction skeleton — KT's dispatch on ALL
multigraphs, measure lex (|V|, |E|), loop arm the only |E|-consumer. -/
theorem Graph.pencil_reduction
    [DecidableEq β] [Finite α] [Finite β] {n : ℕ} (hD : 6 ≤ Graph.bodyBarDim n)
    {P : Graph α β → Prop}
    (hloop : ∀ G : Graph α β, (∃ e x, G.IsLoopAt e x) →
      (∀ G' : Graph α β, V(G').Nonempty →
        V(G').ncard < V(G).ncard ∨
          (V(G').ncard = V(G).ncard ∧ E(G').ncard < E(G).ncard) → P G') → P G)
    (hbase : ∀ G : Graph α β, G.Loopless → V(G).Nonempty → V(G).ncard ≤ 2 → P G)
    (hcut : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard → ¬ G.TwoEdgeConnected →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → P G') → P G)
    (hcontract : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard →
      (∃ H : Graph α β, H.IsProperRigidSubgraph G n) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → P G') → P G)
    (hsplit : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard → G.TwoEdgeConnected →
      (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n) →
      (∃ v ∈ V(G), G.degree v = 2) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → P G') → P G) :
    ∀ G : Graph α β, V(G).Nonempty → P G

/-- W3-L5: the base arm (≤ 2 bodies, every def; generalizes the landed
W1 parallel-pair producer to all parallel classes + the 1-body and
single-edge cases). -/
theorem hasPencilRealization_of_ncard_le_two [Finite α] [Finite β] {G : Graph α β}
    (hloop : G.Loopless) (hne : V(G).Nonempty) (hV2 : V(G).ncard ≤ 2) :
    HasPencilRealization K 3 G

/-- W3-L7 (PROVISIONAL bare-motive form — see the GP caveat): the
conditional pencil conjecture, arms as hypotheses. -/
theorem pencil_conjecture_of_arms [Infinite K]
    [Nonempty α] [Finite α] [Finite β] [DecidableEq β]
    (hcontract : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard →
      (∃ H : Graph α β, H.IsProperRigidSubgraph G 3) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard →
        HasPencilRealization K 3 G') →
      HasPencilRealization K 3 G)
    (hsplit : ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard → G.TwoEdgeConnected →
      (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
      (∃ v ∈ V(G), G.degree v = 2) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard →
        HasPencilRealization K 3 G') →
      HasPencilRealization K 3 G)
    (G : Graph α β) (hspan : V(G) = Set.univ) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      HasPencilPanelRealization G F normal point ∧
      F.RankHypothesis (G.deficiency 3)
```

Remaining W3 leaves without spiked shapes (buildable, ordered): **W3-L4** (cut
arm, the §R3 "repairable" case). **W3-L4 is 3+ commits, not one** — decomposed in build:
- *transport* (LANDED 2026-07-24, `hasPencilPanelRealization_mapSupport_screwEquivOfLinearEquiv`,
  `Molecule/Pencil.lean`, node `lem:pencil-projective-transport`): the `K`-level projective
  repositioning of a pencil realization. **Correction to this doc's earlier claim** ("the landed
  `ProjectiveInvariance` transport" suffices): `thm:projective-invariance`
  (`Molecule/ProjectiveInvariance.lean`) is over `ℝ` and transports only `supportExtensor` along a
  screw automorphism — it does *not* carry `(normal, point)` nor work over general `K`. The pencil
  arm needs the `K`-level transport built on `GenericLift/HingeGeneric.lean`'s
  `screwEquivOfLinearEquiv`/`mapSupport`/`finrank_span_rigidityRows_mapSupport`, now landed.
- *nondegeneracy* (LANDED 2026-07-24, `exists_reposition_cross_incidences`, `Molecule/Pencil.lean`,
  node `lem:pencil-cut-nondegeneracy`): ∃ `g` (+ contragredient `h`) meeting the 2 cross-incidences.
  **Correction to this doc's earlier plan** (`[Infinite K]` genericity via
  `exists_linearEquiv_forall_last_ne_zero`): **no genericity needed** — an explicit
  two-independent-vectors-to-two frame construction (`exists_linearEquiv_basisFun_pair` composed via
  `g₁.symm.trans g₂`) works over any field, since each `n^⊥` is `≥ 3`-dim. The contragredient
  `g ↦ (g⁻¹)ᵀ` is built as the `≃ₗ` `exists_contragredient_linearEquiv` (`≃ₗ` sibling of Meet's
  `LinearMap` `contragredient`); helper `exists_perp_linearIndependent`.
- *rank-assembly infra* (LANDED 2026-07-24, `Molecule/Pencil.lean`, no node):
  `finrank_span_rigidityRows_cutEdge_eq` (minimality-free cut-edge rank equality) +
  `span_rigidityRows_eq_of_supportExtensor_agree` (side-span equality) — the minimality-free public
  re-derivations of Theorem55's `private` `cutEdge_finrank_assemble` / `span_rigidityRows_side_eq`.
- *assembly proper* (next / only remaining W3-L4 piece): the framework-construction +
  `HasPencilPanelRealization` proof + `|C|∈{0,1}` wiring, mirroring `case_cut_edge_realization_gen`
  (Theorem55.lean:1323) minimality-free, consuming transport + nondegeneracy + the rank infra.
  **Correction:** `exists_cut_decomposition_of_not_twoEdgeConnected` is **NOT** minimality-free
  (it needs `IsMinimalKDof`); the minimality-free route unfolds `¬TwoEdgeConnected` directly +
  `deficiency_eq_of_cutEdges_ncard_le_one` (which *is* minimality-free).
(**W3-L2a**, **W3-L0**, and **W3-L3** landed 2026-07-24: `Graph.simple_of_loopless_of_noRigid`
(`Induction/ReducibleVertex.lean`), `HasPencilRealization` +
`hasPencilRealization_of_isLoopAt` (`Molecule/Pencil.lean`) — see `notes/Phase39.md`.)

**First buildable commit: W3-L1** — motive-independent, pure
combinatorics on landed bricks, and every later W3 leaf sits on it.

### W5 route (second core): the escape-line numerics (N2)

New experiment, the "numerically explorable first" flag discharged. The
exact Case-III habitat: `G` = double-subdivided K4 (16 bodies, 18 edges,
`5|E| = 6(|V|−1)` tight, minimal 0-dof; hubs degree 3, every chain
hub–x–y–hub); split at an interior `v` adjacent to hub `b`, with `a` the
fellow interior and `c` the far hub (KT's chain `b–v–a–c`, both ends
degree 3 — exactly the §R3 shortfall case); `G′ = G^{ab}_v = G − v + ab`
(15 bodies, 17 edges, `5·17 = 85 = 6·14 + 1`, the one redundancy Claim
6.11 needs). Pencil-generic realizations of `G′` sampled exactly as in
§R2 (hub star-planes free, neighbours placed inside; `a` on the line
`Π(b) ∩ Π(c)`); rows per edge = an exact basis of `C_e^⊥ ⊆ ℚ⁶`.

Five independent exact-rational samples, all identical in outcome:

| quantity | value (5/5 samples) |
|---|---|
| rank `R(G′, q)` at pencil-generic `q` | **84** = 6·14 (the IH output holds on `G′`) |
| left nullity of the 85-row matrix | 1 (λ unique up to scale) |
| λ supported on the `ãb` rows (Claim 6.11 pencil analogue) | yes |
| KT eq. (6.44) `r = −Σ λ_{(ac)j} r_j(q(ac))` | verified |
| `dim(Λ²Π̂(a) + pencil(b) + pencil(c))` | **5** (the §R3 shortfall, re-confirmed) |
| `r ⊥ Λ²Π̂(a)` (candidate `M₁` fails)? | **no** — `M₁` works |
| `r ⊥ pencil(b)` (`M₂` fails)? | **no** — `M₂` works |
| `r ⊥ pencil(c)` (`M₃` fails)? | **no** — `M₃` works |

**Reading.** The 1-dim escape line is real (dim 5 < 6) but `r` misses it
pencil-generically — and not narrowly: every candidate works alone. The
W5 route is therefore **not** a fourth construction but a genericity
argument, and the cheapest target is candidate `M₁` alone: `L ⊂ Π(a)` is
*completely free* (the chain interior `v, a` have degree 2, §R3), so the
obligation is `r ⬝ Λ²Π̂(a) ≠ 0` pencil-generically. `r` is a rational
function of the stratum parameters wherever rank = 84 and the left
nullity is 1 (solve the linear system; both conditions hold at the
sampled seeds), so the failure locus is a proper closed condition and
the N2 samples are literal **seeds** for the in-stratum genericity
device. W5's Lean shape: a genericity-conditioned single-candidate
replacement for Claim 6.12, plus the device itself (the cross-cutting
obligation of §Decomposition, now with a concrete first consumer and
concrete seed constructions). Two flagged sub-obligations: (i) the
device must parametrize the *pencil* stratum (star planes free,
neighbours inside, `a`-type bodies on panel-meet lines — the N2 sampler
is the blueprint); (ii) the k = 0 split arm's non-minimal residue
(spanning-circuit graphs, §W3 above) needs its Claim-6.11 input
(`|B′ ∩ ãb| < 5`, KT Lemma 4.3(ii), p. 684) re-derived without
minimality or the residue class shown empty.

### W4 route (third core): cluster refutation + the constrained-family survivor (N3)

**The keep-hinges route is refuted deterministically.** Instance:
`G` = C4(1,2,3,4) + bodies `x, y`, with `x` and `y` each joined to
bodies 1 and 3 (6 bodies, 8 edges; `def = 0`, target 30). Case-I contraction of the C4 gives `{v*, x, y}` with two
parallel pairs; any rank-12 pencil realization of the contracted graph
forces the full coincidence cluster (both parallel-pair analyses of §R1
apply): `pt` and `Π` shared by all three bodies. Un-contracting while
*keeping* the connecting hinges forces bodies 1 and 3 (each carrying two
distinct connecting hinges through the shared point) into the same
`(pt*, Π*)`, whence **all eight hinges** of the glued framework pass
through `pt*` inside `Π*`: the extensor space is the 2-dim flat pencil,
motions have dim ≥ 6 + 5 − 3 = 8 (spanning-tree freedom 5, each of the
3 non-tree edges imposes 1 condition inside the pencil plane), rank
≤ 36 − 8 = **28 < 30**. No numerics needed; the cluster route cannot be
the uniform Case-I mechanism. (The conjecture itself is fine on this
instance: with all four star-coplanarity constraints, the direct pencil
stratum contains 3-dim-spanning all-coplanar-star configurations with
`2|E| = 16 ≥ 3|V| − 3 = 15` — the §R2 deficit is non-positive.)

**What survives: KT's own Claim-6.4 architecture, constrained.** KT
p. 675 does *not* keep the contracted realization's hinges: connecting
edges get **fresh** hinges `Π₂(u) ∩ Π₁(v)` (eq. (6.6)), and the hybrid
block's rank is proven by *specialization* — setting `Π₁(v) := Π₂(v*)`
for all `v ∈ V′` turns the hybrid into `(G/E′, p₂)` exactly, and
algebraic independence of the panel coefficients makes the generic
hybrid at least as good (Claim 6.4). The pencil analogue: connecting
hinges = W2 two-pencil hinges (`exists_extensor_two_pencils`), which
exist **iff** the cross-incidences hold (`exists_extensor_two_pencils_iff`)
— so the whole argument must run on the **constrained family**
`F = {(p₁, p₂) : pencil realizations of G′ and G/E′ with the
cross-incidences at every δ(V′) edge}`. The specialization
`(pt₁, Π₁)|_{∂V′} := (pt₂(v*), Π₂(v*))` *lies in F* (the contracted
realization's own hinges witness its cross-incidences) and gives the
hybrid block full rank, exactly as in KT. What KT gets for free and the
pencil case must earn: the `G′`-block also needs an **in-family
full-rank witness** (the family is not a product — the constraints
couple `p₁`'s boundary data to `p₂`).

**N3 (new experiment): the G′-block witness exists on the discriminating
instance.** For the instance above, the constraints on `p₁` reduce to:
`pt(1), pt(3)` in a common plane `Π*` and `Π(1), Π(3)` through a common
point `pt*`. Exact-rational sampling of that constrained C4 pencil
stratum (points of bodies 1, 3 placed in `Π*`; body 4's position solved
from the two linear through-`pt*` conditions): **rank 18 = D(|V′|−1) in
4/4 samples** (N1's baseline: the same C4 all-coplanar caps at 17, so
the constraint pattern genuinely matters and this one is survivable).

**W4's honest remainder** (research-scale, but now shaped): (i) the
joint-genericity device on the fiber-product family `F` (the same
in-stratum seed device as W5, on constrained substrata — hence W4 after
W5); (ii) witness generality: N3 covers the boundary pattern arising
from parallel-pair contractions (one common `(pt*, Π*)`); general
`δ(V′)` patterns couple each boundary body to *several* outside bodies'
data, and the witness question must be answered per-pattern or
uniformly (numerically explorable per-instance first, as before); (iii)
the IH interface: the constrained-family argument consumes in-family
*genericity* of the smaller realizations, not bare existence — the
conditioned-pair motive of the GP caveat above.

*(2026-07-30: this remainder is now decomposed — dispatch skeleton, carried kernels
(K-c)/(K-bare-c), and the vertex-removal branch — in §"W4 decomposition recon" below;
remainder (iii) is settled there by the landed `PencilPair`.)*

### Numerics index (this recon)

| # | experiment | result |
|---|---|---|
| N1 | C4 all-coplanar (deep locus), 4 samples + generic baseline | 17 vs 18 (deficit 1 = spline count) |
| N2 | escape line on `(dbl-subdiv K4)^{ab}_v`, 5 samples | rank 84 ✓, nullity 1 ✓, (6.44) ✓, dim S = 5, `r` misses the line; `M₁`,`M₂`,`M₃` all individually work |
| N3 | constrained-C4 witness (`pt(1),pt(3) ∈ Π*`, `Π(1),Π(3) ∋ pt*`), 4 samples | 18 = full target |

## W5 design pass (2026-07-24): motive pin, device design, leaf decomposition

Commissioned per `notes/Phase39.md` *Hand-off* (W3 complete as of
`pencil_conjecture_of_arms`; W5 next). Methods: landed definition bodies
(`PanelHinge.lean` motive pair, `Theorem55.lean` spine + producers,
`GenericityDevice.lean` engine, `GenericLift/PanelGeneric.lean` Phase-34
transfer device, `Molecule/Pencil.lean`, `Meet.lean` `complementIso`), a
typechecked `lake env lean` signature spike (scratch, not committed; the
shapes below are transcribed verbatim), three new exact-rational
experiments (N4–N6 below, same model as §R2, scripts scratch-only), and
the KT primary source (p. 684 re-verified this pass, see *Citations*).

### Verdicts

1. **The final conditioned-pair motive is PINNED** (typechecked shapes
   below): `PencilPair K n G := (PencilNondegFeasible K G →
   HasGenericPencilRealization K n G) ∧ HasPencilRealization K n G` —
   the generic half is the *stratum-nondegenerate* realization at the
   deficiency rank, and the conditioning is the stratum's own
   nondegenerate-satisfiability, **not** `G.Simple`.
   `Simple`-conditioning (the verbatim mirror of the landed
   `(G.Simple → HasGenericFullRankRealization) ∧ HasPanelRealization`)
   is **refuted deterministically**: at K4 every body's closed
   hub-neighbourhood (below) has 4 members, the stratum forces
   `pt_v ⬝ n_w = 0` for all four normals (own-panel incidence + the
   landed W2-necessity
   `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`), so
   nondegenerate points do not exist at the simple graph K4 — a
   `Simple`-conditioned generic conjunct strong enough to serve the
   consumers is false there, and one weak enough to be true (bare
   existential + rank) **starves both consumers**: the W5 product-route
   consumption needs polynomial perturbation paths through the IH
   realization, and a bare full-rank point can sit on a branch (e.g.
   all-coplanar) no chart passes through. Feasibility-conditioning makes
   the conjunct vacuous exactly on the collapse graphs and self-scopes
   the known degenerations: a loop kills the adjacent-point-LI conjunct
   (the `loop ⟹ ¬Simple` mirror, so the loop arm's generic obligation is
   free), and a `≥ 2`-fold parallel class between two hubs kills the
   hub-normal-LI conjunct (KT Lemma 5.3's coincident-panel base stays
   bare-motive, as in the landed program's non-simple flows).
   **Correction (2026-07-24, W5-L5): this parallel-class claim is FALSE**
   — see §"W5 leaf decomposition" L5's finding below (a compiler-checked
   witness shows a parallel class is nondegeneracy-feasible; the tension
   this creates for `HasGenericPencilRealization`'s rank target is an
   open blocker, not a vacuity).
2. **The device is the grade-0 molecular-side chart + the LANDED
   engine; no new engine, no standing transfer-form conjunct.** The N2
   sampler made uniform: seeds = per-body free vectors (hub star-plane
   normals + fill vectors); constructed points = the K⁴ cross product
   (grade-3 `complementIso`, `Meet.lean`, or a small direct `cross₃`) of
   the body's closed-hub-neighbourhood normals padded by fill seeds;
   non-hub normals = cross of own + neighbour points; hinges = the
   point-join extensors `extensor ![pt u, pt v]`. Everything is
   polynomial in the seeds, so the rows'-coordinates identity (the
   mirror of `PanelGeneric.lean`'s `annihRowPoly`/`hg` block) feeds the
   landed engine
   `exists_polynomial_ne_zero_of_linearIndependent_at_reindex`
   (`GenericityDevice.lean`) directly. Per the Phase-30 RELAX precedent
   the motive carries **no** transfer-form genericity conjunct — each
   consumer takes its own product-route shot. (The Phase-34
   `IsGenericNormals` transfer form is *not* mirrored: its
   "LI-at-some-assignment" quantification is ill-founded on the
   reducible constrained stratum — off the distinct-points locus the
   rows are not even functions of the placement — and the candidate
   rows the W5 crux tests live outside any fixed row family.) The
   **re-seeding lemma D6** (every nondegenerate stratum point is a chart
   point: `cross₃(n₁, n₂, ·)` sweeps the full 2-dim perp of an LI pair,
   and likewise in the other arities) is what keeps the **motive
   chart-independent** — arms owe geometric nondegeneracy only, never
   seed bookkeeping, and a later chart redesign (the graded extension
   below) does not restate the motive. This is the churn-control
   property the GP caveat asked for.
3. **New numerics N4–N6: every forced nondegenerate branch tested
   attains full target rank.** The R2 collapse findings only ever tested
   the *all-coplanar* branch of the dense graphs; the pencil stratum's
   other components were untested. N4: theta(2,2,2) with the three
   interior atoms collinear on the two hub-planes' meet line (the branch
   forced when the hub planes are distinct) attains 24/24 in 5/5 exact
   samples — so theta(2,2,2) is `PencilNondegFeasible` and the generic
   conjunct there is *true with the N4 witness* (its producer is the
   contract arm — a W4 obligation, evidence positive). N5: K3,3 with
   each side collinear on its own line attains 30/30 in 5/5 — K3,3 is
   nondegeneracy-INfeasible (each body has a 4-member closed
   hub-neighbourhood), so the conjunct is vacuous there and N5 confirms
   the *bare* target survives on that branch. N6: the "spider-K4"
   (K4 on `{u,a,b,c}` with `u`'s three edges kept and `ab`, `ac`, `bc`
   each replaced by a length-3 path; `u,a,b,c` all hubs, `u`'s closed
   hub-neighbourhood = 4 members) on its coincidence branch
   (`u,a,b,c` coplanar in `Π(u)`; `Π(a) ⊇ line(a,u)` free otherwise;
   interiors inside their hub's plane) attains 54/54 in 6/6 (generic
   baseline 54) — the stratum branches the grade-0 chart cannot reach
   still satisfy the conjecture, so if W4's constrained substrata need
   them, a **graded chart** (points-first elimination ordering; the N6
   sampler is the blueprint) extends the device without touching the
   motive.
4. **Split-arm use-sites (W5-L6).** ⚠️ **Verdict SUPERSEDED (2026-07-29,
   L6a proof-route recon) — canonical resolution now in §"W5 leaf
   decomposition" L6a "Re-route SETTLED".** In brief: the "2EC + no proper
   rigid subgraph ⟹ every closed hub-neighbourhood ≤ 3" lemma this verdict
   proposed is FALSE (computer-verified theta counterexample), but it was the
   **wrong target** — the ≤ 3 bound on `G` is free from the split arm's own
   `PencilNondegFeasible K G` antecedent (landed
   `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`), and where it
   fails `G` is infeasible so the obligation is vacuous. The REAL content is
   the transfer `G ⇒ G′`, which fails at "dangerous" split vertices (a
   computer-verified feasible/2EC/no-rigid gadget where `splitOff` makes a
   4-member neighbourhood, so `G′` is infeasible); the fix is to split a
   **safe** vertex, with two coupled open items flagged there.
5. **The k = 0 residue (sub-obligation (ii)) sharpened.** KT p. 684
   (re-verified this pass) shows Claim 6.11's proof consumes minimality
   **twice**: Lemma 4.3(ii) (`|B′ ∩ ãb| < 5`) *and* "Gᵥ is minimal by
   Lemma 3.3" (feeding eq. (6.22)). The emptiness route — the spiked
   `isMinimalKDof_of_isKDof_zero_of_noRigid` below, "a rigid loopless
   multigraph with no proper rigid subgraph is minimal 0-dof" — restores
   both at once and is the recommended attack; the fallback (re-derive
   both inputs minimality-free) is strictly more work. Sketch for the
   recommended route: if `G − e` stays 0-dof, `Ẽ` is dependent, the
   circuit's induced rigid subgraph must be spanning (no proper rigid),
   and the count squeeze on spanning circuits against `5|E| ≥ 6(|V|−1)`
   is the open step — genuinely unsettled, but bounded and
   motive-independent.

### Pinned Lean shapes (typechecked spike, 2026-07-24)

```lean
/-- A body of `G` is a *pencil hub* — degree ≥ 3, where the pencil pin bites. -/
def Graph.PencilHub (G : Graph α β) (v : α) : Prop :=
  v ∈ V(G) ∧ 3 ≤ G.degree v

/-- The closed hub-neighbourhood of `v`: the hubs among `v` and its neighbours —
exactly the bodies whose star-plane normals `point v` is forced orthogonal to
(own-panel incidence + the two forced cross-incidences per link, W2 necessity). -/
def Graph.closedHubNbhd (G : Graph α β) (v : α) : Set α :=
  {w | G.PencilHub w ∧ (w = v ∨ ∃ e, G.IsLink e v w)}

/-- Stratum nondegeneracy: adjacent concurrency points projectively distinct,
and each body's closed-hub-neighbourhood normals linearly independent. -/
def IsNondegPencilRealization (G : Graph α β) (F : BodyHingeFramework K 2 α β)
    (normal point : α → Fin 4 → K) : Prop :=
  HasPencilPanelRealization G F normal point ∧
  (∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v]) ∧
  (∀ v ∈ V(G), LinearIndepOn K normal (G.closedHubNbhd v))

/-- The conditioning predicate — the pencil analogue of Theorem 5.5's `G.Simple`. -/
def PencilNondegFeasible (K : Type*) [Field K] (G : Graph α β) : Prop :=
  ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
    IsNondegPencilRealization G F normal point

/-- The generic pencil motive: a nondegenerate realization at the deficiency rank. -/
def HasGenericPencilRealization (K : Type*) [Field K] (n : ℕ) (G : Graph α β) : Prop :=
  ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
    IsNondegPencilRealization G F normal point ∧
    (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency n

/-- The conditioned-pair motive (the final `P` of the reduction). -/
def PencilPair (K : Type*) [Field K] (n : ℕ) (G : Graph α β) : Prop :=
  (PencilNondegFeasible K G → HasGenericPencilRealization K n G) ∧
    HasPencilRealization K n G
```

The forgetful map `hasPencilRealization_of_generic : HasGenericPencilRealization K n G
→ HasPencilRealization K n G` **proved in-spike** (two lines, drop the conjuncts). The
W3-L7 successor `pencil_conjecture_of_arms_pair` typechecked with `hcontract`/`hsplit`
at the `PencilPair` motive and two new conditioned producers as hypotheses
(`hbase_pair`, `hcut_pair` — the base/cut arms' generic halves; their bare halves are
the landed W3 leaves), concluding the same
`HasPencilPanelRealization ∧ RankHypothesis (G.deficiency 3)` as W3-L7. The k = 0
residue leaf typechecked as:

```lean
theorem isMinimalKDof_of_isKDof_zero_of_noRigid [DecidableEq β] [Finite α] [Finite β]
    {n : ℕ} {G : Graph α β} (hD : 4 ≤ Graph.bodyBarDim n) (hV3 : 3 ≤ V(G).ncard)
    (hloop : G.Loopless) (hk : G.IsKDof n 0)
    (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n) :
    G.IsMinimalKDof n 0
```

### W5 leaf decomposition (dependency order)

- **W5-L0** (the *first buildable commit*): the motive layer — the six pinned decls
  above + the forgetful map + the loop guard
  `not_pencilNondegFeasible_of_isLoopAt` (a loop's link forces
  `LinearIndependent K ![point v, point v]`, false), in
  `Molecule/Pencil.lean`; blueprint nodes in `pencil.tex` (new
  `def:pencil-nondegenerate`, `def:pencil-generic-motive`,
  `def:pencil-conditioned-pair` + restating `thm:pencil-conditional-realization`'s
  planned successor as a red node; the landed W3-L7 node keeps its provisional
  fmlnote until W5-L5 lands).
- **W5-L1**: `cross₃` (the K⁴ generalized cross product) + orthogonality,
  multilinearity, vanishing-iff-dependent, and the perp-sweep lemma (image of
  `cross₃(n₁,n₂,·)` = the 2-dim perp of an LI pair) — either the grade-3
  `complementIso` specialization (`Meet.lean:479`) or a direct cofactor def,
  whichever proves shorter.
- **W5-L2**: the grade-0 chart — `PencilSeed` (per-body hub-normal + fill vectors),
  `pencilChartPoint`/`pencilChartNormal`/`pencilChartFramework` (with an explicit
  hub-selector, the landed `ends`/`hends` idiom), chart well-formedness, and
  by-construction stratum membership (`IsNondegPencilRealization` at WF seeds).
- **W5-L3**: the rows-polynomial identity (pencil `annihRowPoly` mirror; constructed
  points are degree-≤3 polynomial in seeds, hinge rows degree-≤6) + the engine hookup
  + the product-route workhorse (from a WF seed with an LI row subfamily and finitely
  many polynomials each nonvanishing somewhere on the chart, a common seed).
- **W5-L4** (D6): the re-seeding lemma `exists_pencilSeed_of_nondeg` — every
  nondegenerate realization is a WF chart point (uses the perp-sweep lemma per arity).
  **Correction (2026-07-24, per-arity sweep helpers landed):** the reproduction is
  necessarily *projective* (a nonzero per-body scalar), not literal equality, at any
  body with a *full* (`3`-member) closed hub-neighbourhood — there all three `cross₃`
  slots are prescribed real normals, so no fill slot survives to correct the scalar the
  arity-`3` sweep (`exists_smul_cross₃_eq_of_linearIndependent`, `Pencil.lean`) leaves
  free; the arity-`1`/`2` cases (`exists_cross₃_eq_of_ne_zero_of_dotProduct_eq_zero`,
  `range_cross₃L_eq_perp`) do hit the target exactly, since a free fill slot survives
  there. Every `IsNondegPencilRealization` conjunct is invariant under independent
  per-body rescaling of `point`/`normal`, so this is the right invariant for
  `exists_pencilSeed_of_nondeg`'s eventual statement, not a weakening. Full derivation
  in `Pencil.lean`'s new §"W5-L4: the re-seeding lemma's per-arity sweep helpers".
  **Second correction (2026-07-24, assembling the cardinality bound + selector
  construction, pieces 1–2):** `PencilChartWF`'s `nbrSel`/`closedNbhd` conjunct was
  **unconditionally** `∀ v, IsFin3SelectorOf (closedNbhd v) (nbrSel v)`, but
  `IsFin3SelectorOf` needs its target set to have `≤ 3` members and nothing bounds
  `closedNbhd v` at a high-degree hub (every vertex of K4 already has `closedNbhd`
  size `4`) — the predicate was unsatisfiable on every graph the design doc's own
  numerics (N4–N6) exercise. **Fixed**: relativized to
  `∀ v, ¬ PencilHub v → IsFin3SelectorOf (closedNbhd v) (nbrSel v)`, matching every
  existing consumer exactly (`nbrSel` is read only inside a `¬ PencilHub` branch
  throughout `Pencil.lean`, never at a hub) — a same-shape hypothesis strengthening,
  not a weakened conclusion; all downstream theorems (`isNondegPencilRealization_
  pencilChartFramework_of_pencilChartWF` included) compile unchanged in body. **A
  third gap surfaced attempting piece 3 (the global seed assembly)**:
  `PencilChartWF`'s *fourth* conjunct (`nbrSlotPoint` LI) stays
  unconditional, and at an ordinary degree-`2` non-hub body `v` with two distinct
  neighbours `w₁ ≠ w₂` (`closedNbhd v = {v, w₁, w₂}`, exactly `3` members, no fill
  freedom), it demands the **raw, unscaled** triple `{point v, point w₁, point w₂}`
  be linearly independent — `IsNondegPencilRealization` supplies only *pairwise*
  adjacent-point independence (from the two links `v`–`w₁`, `v`–`w₂`), nothing
  about the non-adjacent pair `w₁, w₂` or the full triple. **RESOLVED by the
  2026-07-24 W5-L4 blocker recon — verdict below.**

  **Blocker verdict (2026-07-24 W5-L4 blocker recon; compiler-checked scratch spike,
  not committed): the triple can genuinely fail — route 1 ("derive it") is REFUTED;
  route 2 pinned as a motive strengthening.** A concrete sorry-free
  `IsNondegPencilRealization` over `ℚ` on the path `P₃ = 0–1–2`
  (`(Graph.singleEdge 0 1 0).addEdge 1 1 2`, vertex/edge types `Fin 3`/`Fin 2`)
  takes `point = ![e₀, e₁, e₀+e₁]` (collinear: `point 2 = point 0 + point 1`),
  `normal = ![e₂, e₃, e₂+e₃]`, and *every* edge's supporting extensor the single
  line `extensor ![e₀, e₁]`: all conjuncts hold — both links' endpoint pairs ARE
  independent, and `closedHubNbhd = ∅` everywhere (no hubs, max degree `2`) — yet
  the triple at the degree-`2` non-hub body `1` is dependent. Geometric reading:
  nothing in the landed motive forbids the two hinges at a degree-`2` body from
  *coinciding* (at a parallel class they even coincide by force), so the collinear
  branch lies genuinely inside the current nondegeneracy locus — and there the
  chart's non-hub normal `cross₃(points) = 0`, so no re-seeding target, projective
  or otherwise, can reach it (a weaker reproduction contract cannot repair a
  *vanishing* constructed normal; and the selector cannot drop a member without
  losing that link's coplanarity incidence). The predicate under-specified D6's
  intent — it was designed to characterize the grade-0 chart's image projectively,
  and the missing condition is exactly the non-hub point-triple independence.

  **The pinned route-2 restatement (all shapes typechecked in the spike):**
  1. `IsNondegPencilRealization` gains a **fourth conjunct**
     `∀ v ∈ V(G), ¬ G.PencilHub v → LinearIndepOn K point (G.closedNbhd v)`.
     At a `≤ 2`-member closed neighbourhood this adds nothing new (nonzero point /
     the link's pair-LI already give it), so it bites exactly at the `3`-member
     case — the ordinary degree-`2` body with distinct neighbours. It is invariant
     under independent per-body nonzero rescaling (`units_smul`), so it composes
     with the already-recorded projective reproduction contract. It must NOT be
     imposed at hubs: a degree-`≥ 4`-distinct-neighbour hub has a `≥ 5`-member
     `closedNbhd`, never LI in `K⁴` (subdivided K5's hubs, R2-tested, would go
     infeasible).
  2. `PencilChartWF`'s fourth conjunct **relativizes** to
     `∀ v, ¬ G.PencilHub v → LinearIndependent K ![nbrSlotPoint … 0, … 1, … 2]` —
     its sole consumer in the tree is the non-hub branch of
     `hasCoplanarPanelRealization_pencilChartFramework` (via
     `pencilChartNormal_ne_zero_of_not_pencilHub`; the only `hNbrLI` read,
     `Pencil/Chart.lean`), mirroring the landed second-conjunct correction and
     removing the hub-side fill bookkeeping from the re-seeding assembly.
  3. The headline theorem's successor produces the new motive conjunct via the
     mirrored transfer lemma `linearIndepOn_pencilChartPoint_closedNbhd` — the
     `nbrSlotPoint`/`closedNbhd`/`nbrSel` mirror of
     `linearIndepOn_pencilChartNormal_closedHubNbhd`, same
     witnessing-slot-injectivity proof shape.

  **Carried-obligation check (per the dispatch):** (a) chart by-construction
  satisfiability survives — the successor headline shape typechecks and the
  transfer mirror supplies the new conjunct; the landed headline consumes WF's
  fourth conjunct *only* at non-hubs, so the relativization changes no proof body.
  (b) The L3 engine chain (`pencilChartPointPoly` → `pencilAnnihRowPoly` →
  `exists_polynomial_ne_zero_of_linearIndependent_pencilRow`) reads the chart
  *constructions*, never `PencilChartWF` — unaffected. (c) Downstream: L5's arm
  generic halves owe the extra conjunct (single-edge base: the `2`-member case,
  free from the link pair-LI; cut arm: moderate, same infra); L6's witness-seed
  construction owes non-hub triple-LI, the same genericity flavor as its existing
  charter; L7 perturbs from a chart point, which under the restatement genuinely
  satisfies the full motive — nothing orphaned. `not_pencilNondegFeasible_of_
  isLoopAt` and the K4 / hub-parallel-class infeasibility findings hold a fortiori
  (strengthening is monotone toward infeasibility); the parallel-pair base graph
  stays feasible (`2`-member closed neighbourhoods), so KT Lemma-5.3 flows are
  untouched; N4's theta(2,2,2) branch has interior triples `{p(x), p(hub₁),
  p(hub₂)}` generically LI (interiors sit on the hub-panels' meet line, hub points
  do not), so its feasibility narrative survives. **Mechanical fixups owed in the
  restatement slice:** destructuring arities in `hasPencilRealization_of_generic`
  + `not_pencilNondegFeasible_of_isLoopAt` (`Pencil/Motive.lean`) and
  `dotProduct_point_eq_zero_of_mem_closedHubNbhd` +
  `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`
  (`Pencil/Engine.lean`, `h.2.2` → `h.2.2.1`); the blueprint
  `def:pencil-nondegenerate` node restated in the same commit (the statement-change
  gate — its `\lean{…}` pin survives the flip); the `Motive.lean`/`Chart.lean`
  docstrings and the Engine §"W5-L4 continued" gap paragraph repointed to this
  verdict. **With the restatement, the WF-conjunct gap closes:** at a non-hub
  `3`-member `closedNbhd` the new conjunct feeds the relativized WF conjunct
  directly; the `≤ 2`-member cases pad by fill (a vector outside a `≤ 2`-dim span
  exists); hub points reproduce via conjunct 3 + the landed per-arity sweeps; and
  the non-hub chart normal reproduces *automatically* — the realization's normal
  is orthogonal to the LI point-triple whose common perp is `1`-dimensional
  (`finrank_toDualPerp_triple_eq`), hence proportional to `cross₃` of it, exactly
  the projective contract. **This resolved the WF-conjunct gap, not piece 3
  itself** — attempting the actual global assembly (below) surfaced a further,
  independent gap.

  **A second blocker, surfaced attempting the global assembly (2026-07-24, same
  session): the shared-`fill` conflict, and its fix.** `PencilSeed`'s single
  `fill : α → Fin 3 → Fin 4 → K` field is read by *two* different `cross₃` calls at
  the same body `v` — `hubSlotNormal` (feeding `pencilChartPoint v`, padding
  `hubSel v`'s unused slots) and `nbrSlotPoint` (feeding `pencilChartNormal`'s
  non-hub branch, padding `nbrSel v`'s unused slots) — both indexed by the *same*
  `Fin 3`. Whenever both selectors leave the same slot unassigned, the single
  shared vector `seed.fill v i` must solve two generically-different equations at
  once (the point-reproduction target and the normal-reproduction target). This is
  unavoidable by clever slot placement alone whenever a non-hub `v` has **no
  hub-neighbours** (`closedHubNbhd v = ∅`, forcing the point side to use *all
  three* fill slots) together with a `≤ 2`-member `closedNbhd v` (an isolated
  body, a degree-`1` body, or a degree-`2` body with a repeated/parallel
  neighbour) — a common combinatorial case, not an edge case. A "choose fill
  vectors in the common perp `point v^⊥ ∩ normal v^⊥`" workaround was explored and
  found to leave a residual degeneracy (it needs `point v` not self-orthogonal
  under the standard bilinear form, automatic over `ℝ` but not over a general
  field `K`) — rejected in favor of a clean structural fix. **Fixed**: split
  `PencilSeed.fill` into two independent fields, `fillHub` (read only by
  `hubSlotNormal`) and `fillNbr` (read only by `nbrSlotPoint`) — landed in
  `Molecule/Pencil/Chart.lean`; `PencilSeed.ofCoord` (`Engine.lean` W5-L3) sets
  both from the same coordinate (a harmless coupled special case, since the L3
  rows-polynomial machinery never reads `fillNbr`). This removes the conflict for
  every field `K`, no genericity assumption needed. Also landed as infrastructure
  for the eventual assembly: the general `dotProduct_point_eq_zero_of_mem_closedNbhd`
  (dropping the hub hypothesis on `w` from `dotProduct_point_eq_zero_of_mem_closedHubNbhd`,
  which is now a one-line corollary) and its symmetric mirror
  `dotProduct_normal_eq_zero_of_mem_closedNbhd` (`point w ⬝ᵥ normal v = 0` for
  `w ∈ closedNbhd v`) — the fact the non-hub chart-normal reproduction needs
  (the realization's own closed-neighbourhood chart *points*, each already
  reproducing `point w` up to a nonzero scalar, are orthogonal to `normal v`).

  **Piece 3's point side landed (2026-07-24); the non-hub-normal side and the final assembly
  remain open.** The point-side implementation (`Pencil/Engine.lean`,
  `exists_hubSlotOf_isNondegPencilRealization` + `exists_hubSel_fillHub_of_isNondegPencilRealization`)
  **deviates from this bullet's original recipe in one respect**: rather than literally completing
  the real family to a full basis of `point v`'s perp and applying the arity-`3` sweep uniformly, it
  dispatches internally on `(closedHubNbhd v).ncard ∈ {0,1,2,3}` and routes each case to its own
  ready-made sweep lemma (`exists_cross₃_eq_of_ne_zero`/`_of_ne_zero_of_dotProduct_eq_zero`/a new
  arity-`2` exact helper `exists_cross₃_eq_of_linearIndependent_pair_of_dotProduct_eq_zero`/
  `exists_smul_cross₃_eq_of_linearIndependent`), each wrapped as a uniform `∃ c ≠ 0` **projective**
  statement (`c = 1` at arities `0`–`2`, a genuine scalar only at arity `3`) — a uniform *headline
  shape* at the level callers see, not a uniform *proof*. This was the pragmatic choice: the four
  concrete arities already had (or, for arity `2`, cheaply gained) ready sweep lemmas, so building
  the generic "complete an arbitrary-arity real family to a full basis" infrastructure the literal
  recipe calls for would have been more machinery than the fixed four cases need. The landed
  per-vertex lemma is combined into global `hubSel`/`fillHub` via the `choose` tactic
  (`Classical.skolem`-style), discharging `PencilChartWF`'s first/third conjuncts and the
  point-reproduction fact for *any* `fillNbr`.

  **Piece 3's normal side landed too (2026-07-24, same session as this bullet's write-up):**
  `exists_nbrSlotOf_isNondegPencilRealization` + `exists_nbrSel_fillNbr_of_isNondegPencilRealization`
  complete the closed-neighbourhood *chart-point* family (real, LI by
  `LinearIndependent.units_smul` transport of the realization's own `closedNbhd` point-LI conjunct,
  all `⊥ normal v` by `dotProduct_normal_eq_zero_of_mem_closedNbhd`) with `fillNbr` vectors,
  reproducing `normal v` projectively via the same per-arity dispatch pattern as the point side,
  discharging `PencilChartWF`'s second/fourth conjuncts (not the fifth — that conjunct is purely
  about `pencilChartPoint` adjacency, so it belongs to the point side, corrected from this bullet's
  earlier framing). Two asymmetries the point side didn't have: `closedNbhd v` is never empty
  (arity `0` cannot occur for `v ∈ V(G)`), and at `v ∉ V(G)`, `closedNbhd v = {v}` still needs a
  selector/LI witness with no reproduction target (`exists_linearIndependent_triple_of_ne_zero`, a
  new no-target extend-to-triple helper). A `simp_all` case-bash that compiled instantly in the
  point side's shallower context timed out once copied into this lemma's heavier one — fixed by
  hoisting the light selector proof earlier plus `clear`ing heavy hypotheses (TACTICS-QUIRKS § 99).

  **L4 CLOSED (2026-07-24, same session):** the fifth `PencilChartWF` conjunct
  (adjacent-`pencilChartPoint` distinctness) landed exactly as predicted — an easy corollary of
  the point side's own reproduction transported along `IsNondegPencilRealization`'s
  adjacent-`point`-distinctness conjunct via `LinearIndependent.units_smul`, no new per-vertex
  construction needed — and the final assembly combines both sides' `hubSel`/`fillHub` and
  `nbrSel`/`fillNbr` into one `PencilSeed`, landing `exists_pencilSeed_of_nondeg` in a new leaf
  file `Molecule/Pencil/Reseed.lean` (Engine.lean was near the `≤1500`-LoC cap). No blueprint node
  named for it yet (unnamed-technical-infra precedent). W5-L5 is next (below).
- **W5-L5** (opened 2026-07-24, new leaf `Molecule/Pencil/Pair.lean`): the W3-L7 successor
  `pencil_conjecture_of_arms_pair` (spiked) + the arm re-derivations against the pair motive. Loop
  arm **landed** (`pencilPair_of_isLoopAt` — free, exactly the design's vacuity verdict: composes
  `hasPencilRealization_of_isLoopAt`'s bare half with `absurd`/`not_pencilNondegFeasible_of_isLoopAt`
  for the generic half, no new construction). **Base arm's parallel-class sub-case: the "vacuous"
  plan is REFUTED** (2026-07-24, re-deriving against the current 4-conjunct
  `IsNondegPencilRealization`, per the dispatch's re-derive-don't-adapt caution) — see the finding
  below, **resolved same day** by the user's (b′) `Simple`-conditioning adjudication (below), after
  which **the base arm CLOSED** (`pencilPair_of_ncard_le_two`: edgeless/single-edge genuine
  producers + the parallel case vacuous via `not_simple_of_parallel`, `notes/Phase39.md` *Decisions
  made*). Cut arm's generic half: the original "moderate — mirrors the landed
  `case_cut_edge_realization_gp_gen`" framing was refuted by the cut-arm finding below (the pencil
  chart is non-local in hub structure, so the panel GP arm's seed/polynomial proof does not mirror
  wholesale); its route is now PINNED by the "Cut-arm route verdict" block below (leaves
  L5-cut-i…v; the W3-L4 transport/nondegeneracy/rank infra IS reused there). The successor
  assembly remains open.

  **Finding (2026-07-24, compiler-checked): a `≥ 2`-fold parallel class is nondegeneracy-FEASIBLE,
  even at the base arm's own minimal instance (a parallel pair, no hub involved).** The design
  doc's plan and `PencilNondegFeasible`'s own docstring both claimed parallel classes were
  vacuous for the generic-conjunct obligation; `exists_isNondegPencilRealization_parallel_pair`
  (`Pencil/Pair.lean`) is a compiler-checked, sorry-free counter-witness: two independent panels
  `n₀, n₁` and two independent concurrency points `q₀, q₁` (via `exists_extensor_two_pencils`,
  cross-incidences all `0` by construction) give a genuine `IsNondegPencilRealization` at *any*
  parallel pair — `closedHubNbhd`/`closedNbhd` are both `⊆ V(G) = {x, y}` regardless of hub status,
  and the two chosen normals/points are already independent, so `LinearIndepOn.mono` closes the
  third/fourth conjuncts with no hub reasoning at all. Neither vertex needs degree `≥ 3`.

  This creates a genuine tension for the base arm's own obligation
  (`PencilNondegFeasible → HasGenericPencilRealization`): achieving the *full* target rank `D = 6`
  (deficiency `0` for any `m ≥ 2` parallel class, `Graph.deficiency_le_deficiency_of_le_vertexSet_eq`
  against a `2`-edge sub-rigid witness) needs **two independent-direction hinges** — one alone caps
  rank at `D − 1 = 5`, since `hingeRowBlock e = (Submodule.span K {supportExtensor e}).dualAnnihilator`
  (`RigidityMatrix/Basic.lean`) depends only on the extensor's own line, so proportional extensors
  give the identical row block. But two edges both required to pass "through" the same two points
  `pt_u, pt_v` are forced onto the *same* line whenever `pt_u ≠ pt_v` (`ExtensorThroughPoint`'s
  witness family must literally contain both points, and a decomposable `2`-extensor containing two
  given independent vectors is exactly their span — unique) — so two independent-direction hinges
  through the same pair of bodies force `pt_u = pt_v` (up to scale), which is exactly what
  `IsNondegPencilRealization`'s **second** conjunct (adjacent-point distinctness) forbids. The
  already-landed `exists_pencilPanelRealization_parallel_pair` (W1) confirms this from the
  construction side: its own full-rank parallel-pair witness uses `point := fun _ => q₀`, the
  *same* point at both bodies — not a proof-specific shortcut but (per the argument above) the only
  way to get two independent hinges at all. So `HasGenericPencilRealization` looks unsatisfiable at
  any `≥ 2`-fold parallel class, while `PencilNondegFeasible` is witnessed (landed) there — the base
  arm's generic obligation can be discharged as **neither** vacuous **nor** (yet) provable as
  stated. This is a genuine, unresolved blocker, not a proof gap to fill in — see
  `notes/Phase39.md` *Blockers* for the resolution options assessed (none attempted; needs a
  design-level call, most likely a recon) and why the design pass's own numerics (N4–N6) never
  exercised this: all three tested graphs (theta(2,2,2), K3,3, spider-K4) have `≥ 3` vertices, so
  none instantiate the base arm's own `|V(G)| ≤ 2` regime.

  **Blocker verdict (2026-07-24 L5 blocker recon; compiler-checked scratch spike, not committed
  — the restatement itself landed separately, below).** Three confirmations first, each against
  the landed definition bodies:

  1. **The rank cap is REAL — `HasGenericPencilRealization` is unsatisfiable at any `≥ 2`-fold
     parallel class, as the motive stands.** At a parallel class `{x, y}` with `point x, point y`
     projectively distinct (the motive's second conjunct), *every* parallel edge's supporting
     extensor is proportional to `extensor ![point x, point y]`: each edge's two
     `ExtensorThroughPoint` witnesses give `C.val = extensor p₁ = extensor p₂` with
     `point x ∈ span p₁`, `point y ∈ span p₂`; `C ≠ 0` (the coplanar realization's total nonzero
     conjunct) makes both spans the same 2-plane (`span_range_eq_of_extensor_eq`, `Meet.lean`),
     that plane contains the LI pair so equals `span {point x, point y}`, and
     `exists_smul_extensor_eq_of_mem_span_range` (`Meet.lean`) yields the scalar. Proportional
     extensors give the *identical* `hingeRowBlock` (`(span {supportExtensor e}).dualAnnihilator`,
     `RigidityMatrix/Basic.lean` — it depends only on the extensor's line), so the whole class
     contributes one 5-dim block. At the base instance (`V(G) = {x, y}`) the row span is the image
     of that single block under `r ↦ r ∘ₗ screwDiff x y` — rank `≤ 5 < 6 =` target.
  2. **Option (c) is REFUTED — the target rank is correctly derived.** The parallel pair's
     deficiency is genuinely `0`: `isKDof_zero_of_parallel_pair` (`Deficiency.lean`) is landed and
     is exactly this computation, and the *generic* (unpinned) two-hinge realization attains `6`
     (the landed `theorem_55_base_producer_parallel_pair_gen` flow). The collapse is a true fact
     about the nondegenerate locus, not a mis-derived target.
  3. **Option (b) as scoped (narrow the dispatch) is UNWORKABLE standalone.** `PencilPair` as
     landed is simply **false** at a parallel pair (feasible by the landed witness, generic half
     unsatisfiable by 1), and `Graph.pencil_reduction` instantiates `P` at every graph the
     induction passes through — no arm-narrowing routes around a false motive; (b) collapses into
     a motive change too.

  **Conjecture-level reading: the charter is SAFE.** The phase's headline is the *bare*
  `HasPencilRealization` (existential, deficiency rank), which holds at parallel classes via the
  coincident-point witness (W1's `exists_pencilPanelRealization_parallel_pair`). The collapse is an
  artifact of the conditioning: at a parallel-class graph the pencil stratum is *reducible*, and its
  max-rank locus lies in the coincident-point component — disjoint from the distinct-points
  (nondegenerate) component the conditioned motive quantifies over. This is precisely the phenomenon
  KT's own Theorem 5.5 meets at non-simple graphs ("two parallel edges want *equal* panels", p. 670,
  as recorded in `HasGenericFullRankRealization`'s docstring, `PanelHinge.lean`) and handles by
  `G.Simple`-conditioning; the landed `theorem_55_base_producer_gen`'s arm (iii) discharges the
  generic conjunct at the parallel pair by `not_simple_of_isMinimalKDof_of_ncard_two` — vacuity by
  ¬Simple, exactly the move available here.
  → *Forward pointer (2026-09-16):* this reading is now kernel-checked — cap `≤ 5` at distinct points on two bodies — and the coincident-point slack it names is the open (α)/(β) motive decision; § *R2 recon* (b) below.

  **Two workable repair routes, both spike-typechecked; (b′) RECOMMENDED:**

  - **(b′) — Simple-condition the pair (recommended):** restate
    `PencilPair K n G := (G.Simple → PencilNondegFeasible K G → HasGenericPencilRealization K n G)
    ∧ HasPencilRealization K n G`. Two-layer conditioning, each layer earning its keep: `G.Simple`
    excludes the multigraph degenerations (KT Thm 5.5's own printed conditioning; the landed
    Theorem55 pair's exact shape), `PencilNondegFeasible` excludes the stratum collapses (`K4`) —
    the design pass's verdict-1 refutation applied to Simple-conditioning *alone*, not to the
    conjunction. Costs/effects, swept: the chart tower (WF, the membership headline
    `isNondegPencilRealization_pencilChartFramework_of_pencilChartWF`, `exists_pencilSeed_of_nondeg`,
    the L3 engine) is **untouched** — no motive predicate changes; the landed feasibility witness
    `exists_isNondegPencilRealization_parallel_pair` **stays true** and becomes the documented proof
    that feasibility alone cannot replace `Simple` (spike-checked consistent with
    `not_simple_of_parallel`); `pencilPair_of_isLoopAt` is a one-line fix (the feasibility discharge
    still works; ¬Simple is also available); the base arm's parallel sub-case is vacuous by the
    2-line `not_simple_of_parallel` (spiked), and its empty/single-edge sub-cases are unchanged
    (both simple + feasible, so the small generic producers are owed exactly as before); the cut
    arm's side consumption gets simplicity by `Simple.mono` (upstream); the contract-arm
    feasibility-propagation addendum **resolves** — contraction-created parallel classes make
    `G/E(H)` non-simple, so the generic IH obligation is vacuous there, the exact mirror of the
    landed program's non-simple flows (the route the W5-L5 finding had closed off under
    feasibility-only conditioning); the split arm's habitat `G` is already provably simple
    (`simple_of_loopless_of_noRigid`, W3-L2a, minimality-free, minted for this arm), and the IH
    consumption at `G′ = G^{ab}_v` owes a **new bounded L6 sub-obligation** — `G′` simple (no
    triangle at `v` in the no-proper-rigid habitat since a triangle is a proper rigid subgraph at
    `|V| ≥ 4`, plus the `|V(G)| = 3` edge case where `G′` is base-sized — fold into L6's charter,
    where the feasibility witness-seed construction already owes the same habitat analysis).
    Blueprint: restate `def:pencil-conditioned-pair` + its fmlnote + the red
    `thm:pencil-conditional-realization-pair` prose in the same commit (statement-change gate; the
    `\lean{}` pin survives). Docstring updates: `PencilPair`, `PencilNondegFeasible`'s correction
    note, `Pair.lean`'s section headers.
  - **(a) — strengthen the motive:** give `IsNondegPencilRealization` a fifth conjunct
    `∀ e f u v, e ≠ f → G.IsLink e u v → G.IsLink f u v → LinearIndependent K
    ![F.supportExtensor e, F.supportExtensor f]` (spike-typechecked), making parallel classes
    infeasible (the forcing in 1 + the second conjunct give the contradiction — a bounded W2
    composition, `not_pencilNondegFeasible_of_parallel`) and restoring the original vacuity plan
    with feasibility as the *single* self-scoping conditioning; the docstring's KT
    "no two hinges parallel" analogy becomes literal. Cost — the restatement wave the L4 tower just
    paid once already: the membership headline is **falsified as stated** (the chart's parallel-edge
    extensors are literally equal — `pencilChartFramework` reads `G.endsOf e`, identical on a
    parallel class), so it must gain a no-parallel-class hypothesis (or `PencilChartWF` a
    graph-shaped conjunct) and its blueprint node restates; the Engine's motive-destructuring
    lemmas take arity fixups; the landed feasibility witness `exists_isNondegPencilRealization_
    parallel_pair` becomes **false** and must be deleted (deletion-variant discipline: repoint its
    five-plus cross-references); every future nondeg producer (L6's witness seed, the cut/contract
    arm outputs, L7's perturbation output) owes the extra conjunct forever (vacuous wherever the
    habitat is parallel-free, but carried).

  Both routes leave the reduction skeleton, the W3 bare arms, the W3-L7 assembly, and the N4–N6/R2
  numerics narratives untouched (every tested graph is simple; the only parallel-class graph in the
  program's evidence set is W1's two-body double edge, which exercises the bare motive only).
  Recommendation rationale: (b′) is the landed program's own precedent executed at one-tenth the
  diff, and (a)'s single-predicate elegance buys nothing (b′) lacks mathematically — the two
  conditionings have identical reach (a feasible-and-simple graph is exactly where both fire).

  **Long-run comparison (2026-07-24 follow-up recon, commissioned by user adjudication; projects
  both routes through the phase's remaining program — the immediate costs above are not
  re-litigated).** Methods: landed bodies re-read
  (`Pencil/{Motive,Pair,Chart}.lean`, `Theorem55.lean`'s pair spine, `ReducibleVertex.lean`'s
  simplicity lemmas, the graph library's `Simple` class = `Loopless` + edge-uniqueness); KT
  pp. 668/670 re-read against the `.refs` copy; one scratch spike (below), deleted.

  *The structural fact the projection rests on:* **the two conditionings are logically equivalent,
  graph by graph.** Given the motive's conjuncts 1–2, route (a)'s fifth conjunct *fails* at every
  parallel class (the verdict's item-1 forcing) and is *vacuous* at every simple graph — the
  discharge is a one-line `absurd (he.unique_edge hf) hef` (spike-typechecked, with
  `Simple + 4-conjunct ⟹ the (a)-shaped 5-conjunct bundle` as a corollary) — and the loop guard
  covers looplessness, so `Feasible₅ ⟺ G.Simple ∧ Feasible₄` and the two generic halves are
  equivalent propositions. Consequence: **the remaining mathematics is route-independent** — every
  remaining leaf owes the same content under both — and the whole comparison is statement
  architecture plus the one-time wave. Per the dispatch's dimensions:

  1. *Remaining leaves — symmetric except for vacuity plumbing.* Base arm empty/single-edge:
     simple habitats, identical. Cut arm's generic half: hypotheses coincide at simple `G`; under
     **both** routes the side IH consumption owes side *feasibility*, not just side simplicity —
     and restricting `G`'s witness is not free (the cut edge's endpoint can demote from hub to
     non-hub in its side, acquiring the fourth conjunct with no source) — a route-neutral
     sharpening of "moderate" for the cut-arm dispatch. L6: identical content — under (a) the
     witness seed owes `Feasible₅ G′`, whose *necessary condition* is `G′.Simple` (the forcing),
     i.e. exactly (b′)'s explicit sub-obligation plus the spiked one-liner. L7: (b′) perturbs from
     a chart point with *unconditional* full-motive membership; (a) threads the headline's new
     no-parallel hypothesis from the simplicity in scope (one composition per use). L8:
     motive-independent. Vacuity plumbing is the one real asymmetry: (b′) needs only the 2-line
     `not_simple_of_parallel`; (a) makes the W2-composition forcing lemma
     (`not_pencilNondegFeasible_of_parallel`) load-bearing — bounded, one-time, but the heavier.
  2. *End-state headline.* KT's printed Theorem 5.5 is literally the (b′) shape — "there exists a
     **(nonparallel, if G is simple)** panel-hinge realization" (p. 670, re-read) — and §5.1
     defines nonparallel realizations **only for simple graphs** ("For a simple graph G (i.e., no
     parallel edges exist in G) …", p. 668): KT never extends nondegeneracy to multigraphs; it
     scopes by simplicity up front. (b′) also matches the landed flagship pair
     (`Theorem55.lean`), so the program's two conditioned pairs read as one pattern. (a)'s
     headline is intrinsically attractive ("whenever the nondegenerate component is nonempty, it
     achieves the rank") but is a nondegeneracy-on-multigraphs extension KT deliberately avoids.
  3. *The coordinator-flagged cost asymmetry — confirmed, but not decisive.* (a)'s ongoing
     per-producer tax at provably-simple habitats is indeed near-zero (the spiked one-liner), and
     **every** remaining producer has simplicity in scope: hypothesized (cut arm, L7, via the
     conditioning), owed anyway (L6's `G′`), or trivial (base sub-cases). So (a)'s real long-run
     cost is not the tax — it is the one-time third restatement wave plus the two permanent items
     in 4–5. The asymmetry makes (a) *affordable*, not *better*.
  4. *Chart-image characterization.* Under (a) the membership headline is conditioned forever
     (`pencilChartFramework` reads `G.endsOf e`, so parallel edges get literally equal extensors),
     and every *future* chart — W4's graded extension (N6 blueprint) — inherits a conditioned
     headline. "4-conjunct motive = exact projective chart image" is the design property D6 was
     built for; (b′) preserves it unconditionally. Re-seeding survives under both (its input
     self-scopes under (a)).
  5. *Maintenance / faithfulness.* Given conjuncts 1–2, conjunct 5 carries **zero geometric
     information beyond "G has no parallel class"** — a graph predicate in realization clothing;
     (b′) keeps graph-class scoping in the graph hypothesis, where KT puts it (and the motive
     docstring's "KT no-two-hinges-parallel analogy becomes literal" overstates: KT's
     nondegenerate-hinge form, `def:genuine-hinge-realization` = KT eq. (6.1), has no
     per-parallel-edge clause). Under (a) the landed witness's deletion removes the
     compiler-checked record of the exact phenomenon that motivates the conditioning; under (b′)
     it stays in-tree as the living answer to "isn't `Simple` redundant next to feasibility?".
     Reversibility is asymmetric: under (b′) the (a)-style headline stays reachable as a later
     bolt-on corollary (mint the 5-conjunct predicate, compose with the forcing lemma); under (a)
     the unconditional chart headline is not recoverable.

  **Long-run recommendation: (b′), HIGH confidence** — the projection independently reproduces the
  immediate-cost recommendation. (a) wins only the single-hypothesis aesthetics of the final
  generic statement (and that is recoverable later under (b′)); its permanent costs — the
  conditioned chart headline inherited by every future chart, the program-level split from the
  landed pair's pattern, a third `IsNondegPencilRealization` restatement wave on a tower that
  stabilized only after two — are not recoverable under (a). **User adjudication (2026-07-24,
  verbatim):** asked "With the long-run recon in: which repair route for the `PencilPair` motive?",
  the user selected "(b′) Simple-condition the pair (Recommended)". **Landed same day**: `PencilPair`
  restated to `(G.Simple → PencilNondegFeasible K G → HasGenericPencilRealization K n G) ∧
  HasPencilRealization K n G` (`Molecule/Pencil/Motive.lean`), the loop arm one-line fixed, the
  `not_simple_of_parallel` vacuity helper landed (`Motive.lean`), and the blueprint
  `def:pencil-conditioned-pair`/`thm:pencil-conditional-realization-pair` nodes restated
  (`pencil.tex`) — see `notes/Phase39.md` *Decisions made* for the commit-level record.
  **Cut-arm finding (2026-07-24, the dispatched confrontation of the route-neutral sharpening
  above; derivations checked against the landed definition bodies, restriction infra
  compiler-checked).** The cut arm's generic half is gapped on **both** sides of its side-IH
  consumption, and both gaps localize to a single phenomenon: **a cut endpoint of `G`-degree
  exactly `3` changes hub status between `G` and its side** (degree `≥ 4`: hub in both; degree
  `≤ 2`: non-hub in both — only the two endpoints of the single crossing edge can change degree
  at all).

  1. *Input gap (demotion — the recorded wrinkle, now confirmed with an explicit scenario).*
     Restricting `G`'s feasibility witness to a side `G.induce Vᵢ` fails the fourth conjunct at a
     demoted endpoint `u_c` (a `G`-hub, side non-hub): nothing in the four conjuncts constrains
     the side-closed-neighbourhood point triple at a `G`-hub. Explicit scenario: `G = K_{1,3}`
     (hub `u_c`, leaves `w₁, w₂, v_c`, cut edge to `v_c`) admits a full nondegenerate witness with
     `point u_c, point w₁, point w₂` spanning only a 2-plane — the two side hinges then *coincide*
     as lines (each is the span of its two endpoint points, forced by conjunct 2 + `Meet.lean`'s
     Plücker injectivity), and the side `P₃`'s fourth conjunct at `u_c` fails. Side feasibility as
     a *proposition* is not refuted (P₃ has other witnesses); the *restriction route* is. What
     does restrict is now landed (`Motive.lean`): `IsNondegPencilRealization.mono` (everything
     but the fourth conjunct at demoted hubs, taken as the explicit `hdemote` residual) and
     `PencilNondegFeasible.mono` (feasibility descends along `H ≤ G` when every demotion lands at
     `H`-degree `≤ 1`, where the 2-member closed neighbourhood rides the adjacent-point conjunct
     — the `≤ 1` bound is sharp).
  2. *Output gap (promotion — NEW, beyond the recorded wrinkle).* Dually, the glued realization
     owes `G`'s **third** conjunct at the same endpoint: `u_c` is a `G`-hub, so
     `G.closedHubNbhd` at `u_c` (and at each of `u_c`'s neighbours) gains `normal u_c` — but the
     side witness never constrains `normal u_c` against its neighbours' normals (the side's
     fourth conjunct constrains *points* there), and `normal u_c` is *forced* by the side's own
     hinges (orthogonal to their 3-dim span), so no repositioning of the *other* side can repair
     a dependent choice, and transports of the demoted side preserve its dependencies. The side
     IH's motive simply does not supply what the glue needs at a promoted endpoint.

  **Cut-arm route verdict (2026-07-24 recon; supersedes the earlier UNVERIFIED candidate-repair
  paragraph; the load-bearing compositions compiler-checked in a scratch spike, deleted — the
  drop brick below was proved sorry-free in the spike, not merely typechecked).** The `Gᵢ⁺`
  edge-closed-sides repair is CONFIRMED as the IH-consumption shape wherever it applies, and its
  two feared costs dissolve (1a/1b below). The arm splits into four sub-cases; three are
  buildable now (leaf list below), and one sharply-scoped residual — the **degree-3 pendant
  sub-case (4)** — stays design-open, with a candidate chart route and two refuted dodges
  recorded. `Gᵢ⁺` is simply **`G.induce (Vᵢ ∪ {far endpoint})`**: with `≤ 1` crossing edge this
  graph has exactly the side's edges plus the cut edge, so every `Vᵢ`-vertex keeps its full
  `G`-degree and the far endpoint drops to degree `1`.

  1. ***`|C| = 1`, both `|Vᵢ| ≥ 2` (the generic sub-case): CONFIRMED on `Gᵢ⁺`.*** IH inputs:
     feasibility descends by the landed `PencilNondegFeasible.mono` (composition spike-checked;
     the only obligations are two small degree lemmas — `Vᵢ`-degrees preserved, far endpoint
     degree `= 1`, both from `(G.cutEdges V₁).ncard ≤ 1` + looplessness); simplicity by
     `Simple.mono (G.induce_le …)` (the panel sibling's own move); measure
     `|V(Gᵢ⁺)| = |Vᵢ| + 1 < |V(G)|` exactly from `2 ≤ |V₃₋ᵢ|` (spike-checked); and the
     reduction's `hcut` IH shape (`∀ G', V(G').Nonempty → V(G').ncard < V(G).ncard → P G'`,
     `Induction/ForestSurgery/Reduction.lean`) hands the IH at *arbitrary* smaller graphs, so
     consuming it at `Gᵢ⁺` is already permitted — no reduction change.
     - *(1a) Rank/deficiency: NO shared-edge assembly exists or is needed — regrouping closes it
       with the landed disjoint-sides bricks plus ONE new small brick.* Consume the IH rank at
       `Gᵢ⁺` (target `6|Vᵢ| − def(G[Vᵢ]) − 1`, via the bookkeeping `def(Gᵢ⁺) = def(G[Vᵢ]) + 1`
       — `deficiency_eq_of_cutEdges_ncard_le_one` applied *inside* `Gᵢ⁺` at its singleton far
       side, whose induced side is edgeless with deficiency `0`), then **drop the cut edge's
       rows** to get exactly the induce-side lower bound `6(|Vᵢ|−1) − def(G[Vᵢ]) ≤ finrank Sᵢ`
       the landed `finrank_span_rigidityRows_cutEdge_eq` wants as `hlbᵢ`; that landed assembly
       then closes the glued rank verbatim — its `(D−1)|C|` crossing term recovers the dropped
       `5` and the arithmetic balances exactly. The drop step is the one new rank brick,
       **proved sorry-free in the spike** (≈40 lines: rows of the larger graph = rows of the
       smaller ∪ the extra edge's block image; a swapped-orientation row is the image of the
       negated block row, `hingeRow v u r = hingeRow u v (−r)`; then `Submodule.span_union` +
       `span_image` + `finrank_sup_add_finrank_inf_eq` + `Submodule.finrank_map_le` +
       `finrank_hingeRowBlock`):

       ```lean
       theorem finrank_span_rigidityRows_le_add_of_links_subset {k : ℕ} [Finite α]
           {G' Gs : Graph α β} (ext : β → ScrewSpace K k) {e₀ : β} {u₀ v₀ : α}
           (hl₀ : G'.IsLink e₀ u₀ v₀) (hext₀ : ext e₀ ≠ 0)
           (hlinks : ∀ e u v, G'.IsLink e u v → Gs.IsLink e u v ∨ e = e₀) :
           Module.finrank K (Submodule.span K
               (⟨G', ext⟩ : BodyHingeFramework K k α β).rigidityRows)
             ≤ Module.finrank K (Submodule.span K
               (⟨Gs, ext⟩ : BodyHingeFramework K k α β).rigidityRows) + (screwDim k - 1)
       ```
     - *(1b) Matching transport: decomposes by the crossing endpoints' `G`-hub statuses; the
       matches and steerings needed are complementary, never simultaneous at one endpoint.*
       Since endpoint degrees are preserved in the own side, "hub in `G`" = "hub in the own
       side" at `u_c`/`v_c`. Keep side 1 fixed, transport side 2 by a contragredient pair
       `(g, h)` (the landed `exists_contragredient_linearEquiv` /
       `hasPencilPanelRealization_mapSupport_screwEquivOfLinearEquiv` infra). Per endpoint,
       exactly one of two obligations arises: at a **non-hub** endpoint, a *projective point
       match* (e.g. `g (point₂ v_c) = b • point₁ v_c`) — it makes the own-side fourth conjunct
       at the *other* endpoint transfer by unit-rescaling congruence, makes the two sides'
       cut-edge hinges projectively equal (each side's hinge is forced onto
       `extensor ![point u_c, point v_c]` by the two through-points + pair-LI, the Meet.lean
       forcing), and makes the needed cross-incidence *automatic* (via the side's own
       `dotProduct_point_eq_zero_of_mem_closedNbhd` at the far endpoint, transported through
       the match). At a **hub** endpoint (say `v_c` a `G`-hub), the glued **third** conjunct at
       `u_c` gains the member `normal v_c` — the finding's output gap — and the transport must
       instead *steer*: `h (normal₂ v_c) ∉ span(side-1 normals on G₁⁺.closedHubNbhd u_c)`, an
       open condition with genuine freedom because the glued far-point line is itself movable;
       satisfiability is fed by `G`'s own feasibility (its witness +
       `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` bound `|G.closedHubNbhd u_c|
       ≤ 3`, so the side family has `≤ 2` members), and unmatched ends owe their cross-incidence
       explicitly (the landed `exists_reposition_cross_incidences` shape). So the new geometric
       core is a **strengthened repositioning lemma** — the landed repositioning extended by up
       to two `∉ span` open conditions — plausibly `[Infinite K]` (the panel sibling
       `case_cut_edge_realization_gp_gen` is `[Infinite K]` for its analogous genericity step;
       its polynomial method is available here as a proof technique). This is the one
       risk-carrying leaf of the sub-case; everything else is transfer bookkeeping.
       **[Superseded in one respect by the L5-cut-iii landing, 2026-07-25 (leaf bullet below):
       the point matches proved unnecessary — the landed lemma is match-free, uniform across
       hub statuses, and any-field.]**
       *(Why not mirror the panel GP arm's seed/polynomial proof wholesale: the pencil chart is
       non-local in hub structure — `closedHubNbhd_{G}(u_c)` gains `v_c` over
       `closedHubNbhd_{G₁⁺}(u_c)` exactly when `v_c` is a `G`-hub, so side-chart row polynomials
       do not literally embed in `G`'s chart; the realization-level transport glue, mirroring
       the landed bare cut arm, avoids that mismatch uniformly.)*
  2. ***`|C| = 0`: buildable now, easy.*** No demotion anywhere (no crossing edges ⟹ induce
     sides preserve degrees), so feasibility restricts by `.mono` with blanket hub preservation;
     both `closedHubNbhd`/`closedNbhd` localize to the own side, so all four glued conjuncts
     transfer wholesale with no transport, no steering, no `[Infinite K]`; rank exactly as the
     landed bare `|C| = 0` branch with the generic side ranks.
  3. ***`|V₃₋ᵢ| = 1` (pendant/isolated far side) with `deg_G u_c ≠ 3`: buildable.*** Here
     `G = H + pendant v_c at u_c` (or `+ isolated v_c`, which case 2 covers), `H := G.induce V₁`,
     and `G₁⁺ = G` makes the `Gᵢ⁺` trick inapplicable — but there is no hub-status change:
     `deg_G u_c ≥ 4` keeps `u_c` a hub of `H` (feasibility restricts by blanket `.mono`; every
     closed-hub-neighbourhood is *unchanged* between `H` and `G`, so the IH witness's third
     conjunct covers all promoted-looking families verbatim), and `deg_G u_c ≤ 2` keeps it a
     non-hub (the one new obligation, the glued fourth conjunct at `u_c` gaining `point v_c`, is
     discharged by *choosing* the fresh pendant data: pick the hinge plane
     `P ∋ point u_c` inside `normal u_c ^⊥` with `P ⊄ span(H-family)` — always possible,
     `3`-dim vs `≤ 2`-dim — then `point v_c ∈ P` off the bad span and `normal v_c ⊥ P`). Rank:
     the landed `finrank_span_rigidityRows_cutEdge_eq` applies **verbatim** with the singleton
     side (its induced side is edgeless: span `⊥`, `hlb₂ = 0 ≤ 0`), so the pendant adds exactly
     `5` — no new rank work at all.
  4. ***`|V₃₋ᵢ| = 1` with `deg_G u_c = 3`: OPEN — the arm's residual core, and exactly the
     finding's `K_{1,3}` configuration.*** Not vacuous: `K₃ + pendant` is simple, feasible
     (hand-checked witness: `normal ≡ e₃`-style with points `e₀, e₁, e₂, e₀+e₁+…` — a routine
     assignment), ¬2EC, and its only `≤ 1`-crossing cuts are the singleton ones. Both gaps
     concentrate here irreducibly, and **a sharpening beyond the original finding: NO
     IH-consumption can close the output gap in this sub-case.** The promoted normal
     `normal u_c` is *forced* (up to scale) to `cross₃` of the point triple at `u_c` by the
     side's own two hinges (whose distinctness the side's fourth conjunct itself guarantees),
     and its independence from the neighbours' hub families is constrained by *no* conjunct of
     any witness in which `u_c` is a non-hub; but every `|V|`-smaller graph containing `H`'s
     content has `u_c` a non-hub — the only way to keep `deg u_c ≥ 3` on `≤ |V(G)| − 1` vertices
     is to add an `H`-internal edge at `u_c`, and that variant fails on *both* sides (its new
     edge's incidences are constraints `G`'s witness does not satisfy, so input feasibility
     breaks; and its deficiency drop is not controlled, so the rank arithmetic can fall short by
     up to `5`). Consequences for the recorded options:
     - *(option (c) — extend the fourth conjunct to degree-3 hubs — REFUTED as a full repair.*
       It closes the *input* gap only (the demoted body's triple-LI would restrict); the
       *output* gap — the glued third conjunct at `u_c` and its neighbours gaining the forced
       `normal u_c` — survives it untouched, so the L4-wave restatement it costs buys only half
       a repair. Do not take this route for the cut arm.)
     - *(a uniform motive strengthening that would close the output gap — carrying conjunct-3
       LI over all degree-`≥ 2` neighbours, whose normals are equally forced — is REFUTED by
       cardinality: at a hub with three degree-`≥ 2` neighbours it demands `4` LI normals inside
       the `3`-dim `point^⊥`, making exactly the cubic 2EC habitats W5 lives on infeasible.)*
     - **Candidate route (the one workable shape found): steer both witnesses on their own
       charts via the landed engine.** (i) *Input:* re-seed `G`'s feasibility witness
       (`exists_pencilSeed_of_nondeg`) and steer it on `G`'s chart
       (`exists_common_seed_pencilRow_and_polynomials`, `[Infinite K]`) so the triple
       `{point u_c, point w₁, point w₂}` becomes LI — a polynomial condition in the seed; then
       the steered witness *restricts* to `H` (the landed `.mono`'s `hdemote` residual is
       exactly that triple), giving `PencilNondegFeasible K H` and firing the IH's generic
       half. (ii) *Output:* re-seed the IH's `H`-witness and steer it on `H`'s chart so the
       `≤ 3` promoted-family conditions (`cross₃`-forced `normal u_c` off each neighbour
       family's span — all polynomial in `H`-seeds, since `closedHubNbhd` members are hubs
       whose chart normals are free seeds) hold alongside the rank rows (rank transfers along
       re-seeding because row blocks depend only on extensor *lines*, and the chart hinges
       reproduce the witness's hinges projectively). (iii) Extend the pendant as in sub-case 3.
       The residual obligations are the two *somewhere-witness* constructions (a seed of `G`
       with the triple LI; a seed of `H` with the promoted families LI) — bounded geometric
       constructions of the same flavor as L6's witness-seed charter, NOT rank certificates
       (not L7-hard), but genuinely new; and the route pulls the chart stack
       (`Chart`/`Engine`/`Reseed`) into the arm's import cone. **Assessed 2026-07-25: GO — the
       two somewhere-witnesses exist and the composition is viable end-to-end; canonical
       verdict + pinned statements + leaf list in the L5-cut-v bullet below.**

  **Feasibility propagation as a proposition (the finding's open alternative — now bounded, not
  settled).** A NEW obstruction mechanism found this recon (derivation-checked against the
  landed incidence lemmas `dotProduct_point_eq_zero_of_mem_closedNbhd` /
  `dotProduct_normal_eq_zero_of_mem_closedNbhd` and the motive conjuncts; the linear-algebra
  cores are 2- and 3-member perp squeezes in `K⁴`): **a triangle with `≥ 2` pencil-hub vertices
  is infeasible.** With two adjacent hubs `y, z`, conjunct 3 at `y` forces `normal y, normal z`
  LI; all three triangle points are orthogonal to both (each vertex is in both closed
  neighbourhoods), hence lie in the `2`-dim common perp — if the third vertex `x` has degree
  exactly `2` its fourth conjunct (a `3`-member `closedNbhd` triple in a `2`-dim space) fails;
  if all three are hubs the three points are squeezed into the `1`-dim common perp of three LI
  normals and even conjunct 2 fails. Consequences: (a) "every `closedHubNbhd` has `≤ 3` members
  ⟹ feasible" is FALSE in general (the "net" graph — a triangle with a pendant at each vertex —
  has all closed hub-neighbourhoods of size `≤ 3` yet is infeasible), so a purely combinatorial
  feasibility criterion cannot rescue the original induce-side route; L6's *habitat-restricted*
  claim is untouched (its 2EC/no-proper-rigid habitat has no triangles at all for `|V| ≥ 4` — a
  triangle is a proper rigid subgraph there, the same fact the (b′) `G′.Simple` bullet uses).
  (b) No counterexample to downward propagation itself is known: this mechanism is
  upward-monotone (hubs stay hubs and links persist upward, so a side exhibiting it makes `G`
  infeasible too), and a demotion-activated infeasibility needs a forcing structure that so far
  always promotes into `G`. Proving propagation in general would require classifying all forcing
  mechanisms — open research, NOT a bounded leaf; it is also *insufficient alone* for sub-case 4
  (the output gap stands regardless), which is why the chart-steering candidate above carries
  both halves.
  → *Forward pointer (2026-09-16):* in the triangle-free habitat the `≤ 3` count is an exact criterion (`Motive.lean:410` ⇒, `Steer.lean:1344` ⇐) and feasibility passes to every subgraph by reconstruction (compiled); the triangle here is why both readings coexist — § *R2 recon* (c) below.

  **Successor demand check (is the full arm needed?).** `Graph.pencil_reduction` dispatches
  *every* loopless ¬2EC graph on `≥ 3` vertices to `hcut`, and the spiked
  `pencil_conjecture_of_arms_pair` instantiates `P := PencilPair` — whose generic half the
  contract/split arms will consume at arbitrary smaller graphs (which may be ¬2EC). So the cut
  arm is needed at the full conditioned strength (`G.Simple → PencilNondegFeasible → generic`);
  the only conceivable weakening — conditioning the *motive's* generic half away from the
  residual sub-case — would re-open the settled (b′) motive and silently drop honest instances
  (`K₃ + pendant` is simple + feasible), so it is not on the table without user adjudication.

  **Leaf decomposition (build order; sub-cases 1–3 buildable now).**
  - **L5-cut-i** (**LANDED 2026-07-25**, `notes/Phase39.md` *Decisions made*; one commit,
    `Motive.lean` + `RigidityMatrix/Bricks.lean`): the `Gᵢ⁺` structure
    layer — the two degree lemmas for `G.induce (Vᵢ ∪ {far})` under `≤ 1` crossing; the
    feasibility corollary (the spike's composition through `.mono`); the deficiency bookkeeping
    `def(Gᵢ⁺) = def(G[Vᵢ]) + 1` (needs induce-idempotence `(G.induce S).induce T = G.induce T`
    for `T ⊆ S` — mint if the graph library lacks it); and the spike-proved drop brick
    (statement above; home `Bricks.lean` §CutEdgeBrick). Also move (or re-home pointers to)
    `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` +
    `dotProduct_{point,normal}_eq_zero_of_mem_closedNbhd` so `Pair.lean` can consume them
    without importing the chart stack — they are motive-consequence lemmas, currently homed in
    `Engine.lean` (import-cone decision for the builder: move to `Motive.lean` if their
    `finrank_toDualPerp_single_eq` dependency allows, else `Pair.lean` imports `Engine`).
  - **L5-cut-ii** (**LANDED 2026-07-25**, `notes/Phase39.md` *Decisions made*; one commit,
    `Statement.lean` + `Motive.lean` + a `LinearIndepOn` mirror lemma): transport + transfer
    bookkeeping, all five pieces. `IsNondegPencilRealization.mapSupport_screwEquivOfLinearEquiv`
    (`Motive.lean`) layers conjuncts 2–4 over the landed conjunct-1 transport
    (`hasPencilPanelRealization_mapSupport_screwEquivOfLinearEquiv`) by injectivity of `g`/`h`
    alone (`LinearIndependent.map_injOn`/`LinearIndepOn.map_injOn`); the forced-hinge lemma
    `exists_smul_eq_extensor_of_extensorThroughPoint_pair` (`Statement.lean`) is exactly the
    Meet.lean composition (`span_range_eq_of_extensor_eq` +
    `exists_smul_extensor_eq_of_mem_span_range`); the four scale-invariance iffs
    (`extensorInPanel_smul_iff`/`_normal_iff`, `extensorThroughPoint_smul_iff`/`_point_iff`,
    `Statement.lean`) are stated at the concrete grade `k = 2` (a generic `{k : ℕ}` hits
    `OfNat (Fin k) 0` indexing the witness family's first slot — TACTICS-QUIRKS-adjacent, no new
    entry needed); `LinearIndepOn.units_smul` mirrors mathlib's own
    `LinearIndependent.units_smul` (`Mathlib/LinearAlgebra/LinearIndependent/Basic.lean`); and the
    boundary identities `Graph.closedNbhd_induce_union_singleton` (equality, no exception) /
    `Graph.closedHubNbhd_induce_union_singleton` (`= G.closedHubNbhd v \ {w₀}`, the "single `u_c`
    exception") land in `Motive.lean`, via the shared subset helper
    `Graph.closedNbhd_subset_of_mem`. Two build-time frictions hit, both already-documented
    idioms (no new entries): the `OfNat (Fin k) 0` generic-grade trap above, and a self-referential
    `rw [hj0]` over-rewrite (TACTICS-QUIRKS § 41 family) fixed by rewriting a fresh named
    hypothesis forward instead of substituting a derived equation into the goal.
  - **L5-cut-iii** (**LANDED 2026-07-25**, `notes/Phase39.md` *Decisions made*; one commit,
    `Arms.lean` + the mirrored `Submodule.exists_mem_notMem_notMem`): the strengthened
    repositioning lemma `exists_reposition_cross_incidences_avoiding`. **Route correction found
    by the leaf's spike (the F9 pattern, this time in the favorable direction):** the point
    *matches* this bullet originally pinned for non-hub ends are UNNECESSARY — the conjunct-4
    transfers they were routed through are equally served by span-avoidance inserts
    (`LinearIndepOn` insert off the fixed family's span), so the landed lemma is ONE uniform
    statement for all four hub-status combinations: the cross-incidence pair + four `∉ span`
    conclusions against ≤ 2-generator span slots (padded with `0` when idle), over **any** field
    (no `[Infinite K]`, no polynomial method), with only the four nonzero-ness hypotheses.
    Everything pulls back through the contragredient identity to prescribed values of `g` on a
    perp-picked 4-frame; satisfiability is dimension counting + the any-field two-proper-subspace
    exchange. The (1b) sufficiency map (which conclusion feeds which glued conjunct) is recorded
    in the lemma's docstring; the `≤ 3` closed-hub-neighbourhood bound enters on the consumer
    side only (presenting each avoided family as a 2-generator span), so the cardinality logic
    lands in L5-cut-iv.
  - **L5-cut-iv**: the arm assembly `pencilPair_of_not_twoEdgeConnected` — generic half wiring
    sub-cases 1–3 (bare half = the landed W3-L4 `hasPencilRealization_of_not_twoEdgeConnected`),
    with sub-case 4 carried as an explicit hypothesis until its route lands (the standing
    no-`sorry` idiom). **Sub-case 2 landed standalone (2026-07-25)**, since the full assembly
    (four sub-cases + the carried hypothesis) is too large for one sitting: three disjoint-sides
    structure lemmas (`Graph.degree_induce_of_forall_isLink_mem` /
    `Graph.closedHubNbhd_induce_of_forall_isLink_mem` / `Graph.closedNbhd_induce_of_forall_isLink_mem`,
    `Motive.lean` — an adjacency-closed-set generalization of the `Gᵢ⁺` boundary identities, no
    exception since there is no far vertex to add) plus the sub-case-2 producer
    `hasGenericPencilRealization_of_cutEdges_eq_empty` (`Pair.lean`): glues the two sides' IH
    generic realizations exactly like the bare arm's own `|C| = 0` branch, with the three
    nondegeneracy conjuncts transferred wholesale via `LinearIndepOn.congr` composed with the new
    structure lemmas. **All three buildable sub-cases (2, 1, 3) are now landed** (2026-07-25);
    **L5-cut-iv is COMPLETE (2026-07-25):** the dispatch shell `pencilPair_of_not_twoEdgeConnected`
    (`Pair2.lean`) wires all four sub-cases together, sub-case 4 carried as the explicit hypothesis
    `hcutPendant3` — **conditioned on `G.Simple`/`PencilNondegFeasible K G`** (threaded from the
    ambient `hSimple`/`hfeas`), not just the pendant producer's own premises with the degree
    equality: dropping that conditioning makes the hypothesis unsatisfiable at the "net" graph
    (triangle + one pendant per vertex, infeasible per the triangle-`≥2`-hub finding above but
    matching every configuration premise), a defect a verification pass caught and a same-day
    corrective commit fixed (`notes/Phase39.md` *Decisions made*).

    **Sub-case 1's rank half landed (2026-07-25)**, a second standalone piece (the full sub-case
    re-derived at F9-contact confirmed it is much larger than sub-case 2 — a 2×2 hub-status split
    driving `exists_reposition_cross_incidences_avoiding`'s eight args, plus two `Gᵢ⁺` IH
    consumptions — so this shrank to the rank composition alone, mirroring L5-cut-i/ii/iii's own
    infrastructure-first landings):
    `hlb_induce_of_isNondegPencilRealization_induce_union_singleton` (`Pair.lean`, generic in
    `V₁`/`e₀`/`u₀`/`w₀` so the assembly applies it once per crossing endpoint) packages the IH's
    `Gᵢ⁺` rank + the drop brick `BodyHingeFramework.finrank_span_rigidityRows_le_add_of_links_subset`
    (applied at `G' := Gᵢ⁺, Gs := G.induce Vᵢ, e₀ := e_c`) + the deficiency bookkeeping
    (`Graph.deficiency_induce_union_singleton`) into exactly the `hlbᵢ` shape
    `finrank_span_rigidityRows_cutEdge_eq` wants. New supporting infra: the drop brick's own
    `hlinks` case-dispatch, `Graph.isLink_induce_union_singleton_of_isLink` (`Motive.lean` — both
    endpoints in `Vᵢ` survive the induce directly, one endpoint the far vertex forces the edge to
    `e₀` via `Graph.eq_cutEdge_of_isLink_crossing`, both endpoints the far vertex is a loop);
    `Graph.cutEdges_diff_subset` (`Deficiency.lean`, general: an edge crossing `V(G) ∖ V'` also
    crosses `V'` by an endpoint-swap) — side 2's own `(G.cutEdges V₂).ncard ≤ 1` derives from side
    1's through this, needed for side 2's own `Gᵢ⁺` construction; `exists_subset_pair_of_ncard_le_two`
    (`Pair.lean`, generic — an `ncard ≤ 2` set embeds in a two-element set, padding with an
    arbitrary element when smaller), the plumbing the *repositioning* half (below) will consume.
    Also re-homed `ncard_closedNbhd_le_three_of_not_pencilHub` `Engine.lean → Motive.lean` (the
    same import-cone reason as its `closedHubNbhd` sibling, L5-cut-i) since the repositioning half
    needs it chart-free too.

    **Sub-case 1's repositioning/gluing half landed (2026-07-25)**, closing sub-case 1's
    construction:
    `hasGenericPencilRealization_of_isNondegPencilRealization_induce_union_singleton`
    (`Pair.lean`) — a standalone producer taking the two `Gᵢ⁺` side witnesses (nondegeneracy +
    target rank) plus `G`'s own feasibility witness, delivering `HasGenericPencilRealization K n G`
    outright; the IH consumption (deriving the `Gᵢ⁺` inputs and firing the IH twice, where the
    both-sides-`≥ 2` condition enters) is the dispatch shell's remaining sub-case-1 work
    (`notes/Phase39.md` *Hand-off*). Built exactly as this bullet's guidance pinned, with one
    structuring refinement: the 2×2 hub-status split lives in four up-front slot-choice `obtain`s
    (conditional covers via `exists_subset_pair_of_ncard_le_two` + the
    `≤ 3`-minus-crossing-endpoint bounds; the q-slot pads with `point₁ u_c` itself in the hub
    branch, so `point₁ u_c ∈ span {q₁, q₂}` holds unconditionally and
    `LinearIndependent.pair_iff'` closes the cut pair-LI in every branch — the recorded
    no-forced-match insight), the repositioning lemma is called ONCE, and each glued conjunct does
    a local insert-vs-`congr` split at the crossing endpoint (`LinearIndepOn.insert` off the
    covered span, one avoidance conclusion each, over the `Gᵢ⁺` boundary identities).

    **Sub-case 3 landed (2026-07-25)**, a third standalone producer (new file `Pencil/Pair2.lean`
    — `Pair.lean` was at the `~1500`-LoC cap):
    `hasGenericPencilRealization_of_isNondegPencilRealization_induce_pendant` takes `H := G.induce
    V₁`'s IH-supplied witness directly (no `Gᵢ⁺`, since the pendant IS the far side, so the closure
    trick degenerates to `Gᵢ⁺ = G`). Confirms this bullet's own guidance: `u_c`'s hub status never
    changes under `deg_G u_c ≠ 3`, landed as the general (no pendant-configuration hypothesis)
    `Graph.pencilHub_iff_induce_of_degree_ne` plus its two degree-lemma inputs
    (`Graph.degree_induce_eq_of_ne` / `Graph.degree_eq_degree_induce_succ`, `Motive.lean`) — so
    unlike sub-case 1 there is no hub-status case split anywhere in the construction. The fresh
    pendant data (`normal v_c`/`point v_c`) is chosen by a dimension-count generalizing
    `exists_perp_linearIndependent` from a single vector to a small span
    (`SetLike.not_le_iff_exists` against a `≤ 2`-generator cover of `H.closedNbhd u_c`, then
    `le_finrank_toDualPerp_inf` for the joint perp); rank closes by
    `finrank_span_rigidityRows_cutEdge_eq` verbatim (`hlb₂ = 0`, pendant side edgeless). No new
    rank work, confirming the "no new rank work at all" prediction below.
  - **L5-cut-v: GO — route PINNED (2026-07-25 assessment recon; numerics-first, then a
    compiler-checked composition spike, deleted).** The chart-steering candidate route
    (item 4 above) is viable end-to-end; both somewhere-witness constructions exist and are
    generic, not knife-edge. The residual is L6-flavored bounded geometry as hoped — no
    L7-style rank certificate anywhere in it.
    - *Numerics (exact rationals, mirroring the Lean chart definitions — `cross₃` as the
      cofactor determinant `cross₃_apply`, chart points/normals with sorted-enumeration
      selectors, point-join hinges, 15 annihilator rows per edge).* On `K₃+pendant`,
      `C₄+pendant`, and a double-star tree (`u`–`a`,`u`–`w`,`u`–`p`,`a`–`b₁`,`a`–`b₂` — the
      instance with a genuine 2-member promoted family `{forced n_u, free n_a}` and both
      demoted-triple points confined to one 2-dim perp): the input witness (demoted triple LI
      on `G`'s chart) and the output witness (promoted families LI on `H`'s chart) were each
      found at the FIRST random seed, and the full glued `G`-realization passes every
      nondegeneracy conjunct and attains the exact rank target (`17`/`23`/`25`
      `= 6(|V|−1) − def`). Adversarial instance (triangle `u_c w₁ w₂` + pendants making
      `u_c` AND `w₁` hubs): the promoted family at `u_c` is IDENTICALLY dependent (40/40
      seeds — `n(w₁)` is structurally orthogonal to all three triple points, so it is forced
      onto the same 1-dim triple-perp as the forced normal) while `H` itself stays feasible —
      the obstruction is real, unfixable by steering, and excluded EXACTLY by `hcutPendant3`'s
      `PencilNondegFeasible K G` antecedent (that `G`'s triangle has two hubs, the
      triangle-`≥2`-hub finding). A Hall-type dimension count over the per-body allowed perps
      shows this is the ONLY obstruction family for both witnesses: every coincidence that
      pinches the demoted triple or a promoted family into a too-small subspace forces
      `w₁ ~ w₂` with a second hub among `{u_c, w₁, w₂}` — infeasible for `G`.
    - *The two pinned witness statements (spike-typechecked shapes).* (i) *Input:* under the
      sub-case-4 configuration plus `hSimple`/`hfeas`, the two `V₁`-links `e₁ : u_c–w₁`,
      `e₂ : u_c–w₂` (`w₁ ≠ w₂`), and any `hubSel` with
      `∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v)`:
      `∃ q : α × Fin 4 × Fin 4 → K, LinearIndependent K
      ![pencilChartPoint (PencilSeed.ofCoord q) hubSel u_c, … w₁, … w₂]`.
      (ii) *Output:* on `H := G.induce V₁`'s chart, under the same configuration and any
      WF-correct `hubSel`/`nbrSel` pair for `H`:
      `∃ q, ∀ v ∈ ({u_c, w₁, w₂} : Set α), LinearIndepOn K
      (pencilChartNormal (PencilSeed.ofCoord q) hubSel nbrSel (G.induce V₁))
      (G.closedHubNbhd v)` — the family function needs no by-cases: at `H`-hubs
      `pencilChartNormal` reads the free seed normal, and at the demoted `u_c` its non-hub
      branch IS the forced `cross₃` of the demoted triple.
    - *Composition findings (the full producer spike-typechecked end-to-end, leaves
      `sorry`'d).* (1) The producer's conclusion is exactly `hcutPendant3`'s conditioned
      conclusion, and its premises are `hcutPendant3`'s premises PLUS the reduction's `hIH` —
      which `hcutPendant3`'s statement does not carry. So the discharge **rewires the dispatch
      shell** (prove sub-case 4 inline in `pencilPair_of_not_twoEdgeConnected`'s
      `hdeg3 = 3` branches, where `hIH`/`hSimple`/`hfeas` are all in scope, and delete the
      carried hypothesis from the shell AND from `pencil_conjecture_of_arms_pair`), rather
      than proving `hcutPendant3` standalone — standalone is impossible, it has no IH.
      (2) **`[Infinite K]` is required** (the engine's common-non-root step) and propagates to
      the shell, the successor, and blueprint node `thm:pencil-conditional-realization-pair` —
      an expected statement change (the W5 device is `[Infinite K]` throughout; the conjecture
      is about genericity), NOT a motive change; restate the blueprint in the rewire commit
      (the statement-change gate). (3) The `PencilSeed.ofCoord` `fillNbr := fillHub` coupling
      (L3's 4-role coordinate space) does NOT block the route: chart points and hub normals
      never read `fillNbr`, and both the demoted triple and every promoted family are
      `fillNbr`-free (`nbrSel u_c` is fully assigned — `H.closedNbhd u_c` has exactly `3`
      members), so every steering condition lives on the existing 4-role space; the standing
      WF conditions are witnessed at the `fillNbr`-free flattening of the re-seeded seed
      (chart points there literally coincide with the re-seeded seed's), and `fillNbr` is
      re-chosen freely POST-steering at deg-`≤1` non-hub bodies (nothing else reads it). **No
      Engine restatement needed.** (4) Rank transfers along re-seeding: every witness hinge is
      forced projectively onto the point-join (`exists_smul_eq_extensor_of_
      extensorThroughPoint_pair`), chart points reproduce the witness's projectively, and row
      spans are invariant under per-edge nonzero extensor scaling; equality at the steered
      seed = an LI `pencilRow` subfamily of target size (`≥`) + the landed
      `finrank_span_rigidityRows_add_deficiency_le` (`≤`).
    - *Leaf decomposition (build order; v-d is the next commit).*
      **v-a LANDED (2026-07-25)**: `not_pencilNondegFeasible_of_triangle_two_hubs`
      (`Motive.lean`, any field) — the triangle-`≥2`-hub infeasibility finding as a lemma
      (conjunct-3 LI at two adjacent hubs `y, z`, then the 2- and 3-member perp squeezes in
      `K⁴`, case-split on the third vertex `x`'s own hub status); it gates both witness
      constructions' coincidence exclusions. Statement shape: `x y z : α` pairwise distinct,
      three edges `e₁ : x–y`, `e₂ : y–z`, `e₃ : z–x`, `y z` the two ADJACENT hubs (`hy hz :
      G.PencilHub _`); conclusion `¬ PencilNondegFeasible K G`. Two supporting lemmas moved
      `Engine.lean → Motive.lean` alongside it (same L5-cut-v-a import-cone reason as the
      L5-cut-i re-home): `linearIndependent_triple_of_linearIndepOn` (the `Fin 3` triple
      transfer, W5-L4's own arity-3 glue) and `finrank_toDualPerp_triple_eq` (the `1`-dim
      triple-perp dimension count) — both fully general, no chart-stack dependency, so the
      move was available. **v-b LANDED (2026-07-25)**: witness (i),
      `exists_coord_linearIndependent_pencilChartPoint_of_pendant_deg3` (new file
      `Molecule/Pencil/Witness.lean` — `Engine.lean` was at the LoC cap; imports `Pencil.Engine`,
      aggregator wired) — full landing record in the "v-b construction recipe" sub-bullet below.
      **v-c LANDED (2026-07-25)**: witness (ii),
      `exists_coord_linearIndependent_pencilChartNormal_of_pendant_deg3` (`Witness.lean`, same
      toolkit on `H := G.induce V₁`'s chart). Refinement vs the pinned shape: carries the pendant
      config `hVG : V(G) = V₁ ∪ {v_c}` (in scope at the v-g discharge, matching sub-case-3's
      producer), so `v_c` is a degree-`1` non-hub never in a family — exactly the composition
      finding's implicit assumption ("promoted families are `fillNbr`-free" holds only there; a
      hub `v_c` would need the `fillNbr`/`nbrSel` layer this refinement sidesteps). The family sets
      are `G.closedHubNbhd v` (stronger than `H`'s; consumer restricts by `LinearIndepOn.mono`);
      the demoted `u_c`'s forced `cross₃`-of-points normal is steered to `±e_0` via
      `exists_smul_cross₃_eq_of_linearIndependent` (`nbrSel u_c` fully assigned,
      `H.closedNbhd u_c = {u_c, w₁, w₂}`). Two reusable engines added to `Witness.lean`:
      `linearIndepOn_smul_pi_single` / `linearIndependent_smul_pi_single_of_injective` (a
      nonzero-scaled family of distinct standard basis vectors is independent).
      `exists_fin3_rank_injOn` (`Engine.lean`) still unconsumed after v-b/v-c — retirement deferred
      to v-d. **v-d COMPLETE (2026-07-29)**: gadget (2026-07-25) + WF-flattening bridge + `fillNbr`
      re-choice, and `exists_fin3_rank_injOn` **RETIRED** (see the v-d completion sub-bullet at the
      end of this leaf list). The "LI `≤3`-family of
      polynomial vectors at a witness ⟹ one somewhere-nonzero polynomial whose non-roots keep it LI"
      extraction gadget is `exists_polynomial_ne_zero_of_linearIndependent_pencilChart{Point,Normal}`
      (`Engine.lean`) — thin `[Field K]`-only specializations of the maximal-minor engine
      `exists_polynomial_ne_zero_of_linearIndependent_at_reindex` (`φ := LinearEquiv.refl`,
      `e := finCongr (Module.finrank_fin_fun K)`; NB the gadget itself needs NO `[Infinite K]` — the
      engine exposes the witnessing minor rather than picking a point, so infiniteness enters only
      when `exists_common_seed_pencilRow_and_polynomials` extracts the common seed downstream). The
      "`cross₃Poly` cases" is the new normal mirror `pencilChartNormalPoly` (+ `nbrSlotPointPoly`) and
      its eval identity, companions of the existing `pencilChartPointPoly`. **v-d completion
      (2026-07-29, new file `Molecule/Pencil/Steer.lean`):** (a) the WF-flattening bridge —
      `PencilSeed.toCoord` + coincidence lemmas + `pencilChartWF_standing_ofCoord_toCoord` (the four
      `fillNbr`-free conjuncts); (b) the post-steering `fillNbr` re-choice
      `exists_fillNbr_pencilChartWF_of_standing` — the four standing conjuncts + each non-hub body's
      `some`-slot `nbrSlotPoint` LI (`hnbr_some`; at a fully-assigned body = conjunct 4, from steering;
      at deg-`≤ 1` = the adjacent-point subfamily, from conjunct 3/5) ⟹ full `PencilChartWF` by a
      `fillNbr`-only re-choice, via the general `exists_extend_linearIndependent` (fill an LI partial
      family's free slots to a full LI family in dim `≥ n`; upstream-eligible, FRICTION
      `[mirror-candidate]`); (c) **`exists_fin3_rank_injOn` RETIRED** — the re-choice takes the
      extend-and-fill route not the pigeonhole, so it stayed unconsumed through all of v-a…v-d;
      tree-wide deletion-hygiene sweep done (decl + orphaned section header retitled to the arity-`2/1/0`
      perp-sweeps it fronted, `Witness.lean` docstring ref repointed to "a pigeonhole fact"). **v-e
      COMPLETE (2026-07-29, `Steer.lean`, imports `Pencil.{Reseed,Witness}`)**: the input-half assembly
      `pencilNondegFeasible_induce_of_pendant_deg3` (`PencilNondegFeasible K G → PencilNondegFeasible K
      (G.induce V₁)` under the pendant deg-`3` config + `hVG`, over `[Infinite K]`). Two landings —
      first the "steer to a common seed" primitive `exists_common_seed_linearIndepOn_pencilChartPoint`
      (finitely many `pencilChartPoint`-LI conditions each satisfiable somewhere share one common seed;
      v-d point gadget `ends := id` + `exists_common_eval_ne_zero_of_forall_exists`, whence
      `[Infinite K]`), then the assembly itself. The key simplification the primitive encodes: every
      steered condition — conjunct 3 (`pencilChartPoint v ≠ 0`), conjunct 5 (adjacent pairs),
      `hnbr_some` (assigned neighbour points), and the demoted triple — is a `pencilChartPoint`-LI
      condition on a subset of `α`, so **one** engine call carries them all (index `α ⊕ (α×α) ⊕ Unit`);
      no `hubSlotNormal`/normal steering gadget is needed for the input half. Assembly: re-seed
      (`exists_pencilSeed_of_nondeg`) → marshal (standing conditions satisfiable at the flattening
      `seed₀.toCoord` via `pencilChartWF_standing_ofCoord_toCoord`; triple at witness (i)'s seed) →
      `exists_fillNbr_pencilChartWF_of_standing` → full `PencilChartWF` →
      `isNondegPencilRealization_pencilChartFramework_of_pencilChartWF` → `.mono` to `H := G.induce V₁`
      (`u_c` the only demotion, `degree_induce_eq_of_ne`; `H.closedNbhd u_c = {u_c,w₁,w₂}` the
      `hdemote` residual, the surviving demoted triple). Three local helpers: `pencilChartPoint_congr`,
      `linearIndepOn_triple_of_linearIndependent` (reverse `Fin 3` set↔indexed),
      `linearIndepOn_nbrSlotPoint_isSome_of_pencilChartPoint` (the `hnbr_some` reindexing; TACTICS-QUIRKS
      § 102 for the `choose`-tactic idiom). **v-f (next; RECONNED + compiler-spiked 2026-07-29 — full
      decomposition, exact signatures, and the sorry-free rank-transport spike in the dedicated "v-f
      decomposition" sub-bullet below)**: the output-half rank-transport, a faithful pencil-mirror of the
      landed panel lemma `finrank_span_rigidityRows_ofNormals_of_isGenericNormals`; six S=1 leaves,
      **GO — no obstruction, finding (4) composes exactly as pinned**. **v-g PART 1 LANDED
      (2026-07-29, `Pair2.lean`, `hasGenericPencilRealization_of_isNondegPencilRealization_induce_pendant_deg3`)**:
      the glue (sub-case-3-shaped; conjunct 3 at `u_c`/`w₁`/`w₂` from the steered promoted families
      `hpromoted`, elsewhere the `G`/`H` closed-hub-nbhd equality, `hlb₂ = 0` rank verbatim) — the
      demoted-`u_c` fresh-data composition against the promoted families verified green, `[Field K]`-only.
      **v-g PART 2 (next)**: the shell/successor rewire (discharge `hcutPendant3`, add `[Infinite K]`,
      import Steer) + the blueprint restatement (`notes/Phase39.md` *Hand-off* has the step-by-step).

    **v-f decomposition (reconned + compiler-spiked 2026-07-29; the output-half rank-transport).**
    The route is a faithful pencil-mirror of the landed panel lemma
    `finrank_span_rigidityRows_ofNormals_of_isGenericNormals` (`GenericLift/PanelGeneric.lean`):
    lower bound = an LI row subfamily of the target count transferred to the chart, upper bound = the
    landed deterministic B2 bound `finrank_span_rigidityRows_add_deficiency_le`, pinched by
    `le_antisymm`. The panel proof's genericity-over-`q` step is replaced by explicit steering (the
    landed product-route `exists_common_seed_pencilRow_and_polynomials`). **Load-bearing finding: the
    general `BodyHingeFramework` panel-row machinery is REUSABLE on the chart verbatim** — `panelRow`,
    `panelRow_mem_rigidityRows_of_link`, `span_panelRow_eq_rigidityRows`, and
    `exists_independent_panelRow_subfamily_of_le_finrank` (`Pinning.lean`/`GenericityDevice.lean`) are
    framework-agnostic, and the Pencil import cone already reaches them (Statement → Theorem55 →
    Pinning/GenericityDevice), so **no new import** and **no re-proof** of the extraction/B2 layer is
    owed. The genuinely-new work is confined to the graph-bridge (v-f-1) and the re-seeding transfer
    (v-f-3); everything else re-wires landed pieces.

    *Compiler-checked spike (scratchpad only, deleted — not committed).* Three theorems built
    **sorry-free and axiom-clean** (`propext`/`Classical.choice`/`Quot.sound` only, checked by
    `#print axioms`) against the landed olean tree: the bridge (v-f-1), the row-span scaling
    invariance (v-f-2), and the **full `le_antisymm` composition** (v-f-4). The composition carries no
    hidden residual: `spike_output_rank`'s ONLY sorry-analogues are its named hypotheses — the LI
    `pencilRow` subfamily of size `target_H` at the steered seed (`hslink`/`hsLI`/`hscard`) and the
    nonzero hinges (`hne`) — both produced downstream by v-f-3/v-f-6 from landed bricks. **VERDICT:
    GO — composition finding (4) composes exactly as pinned; the residual is the two named leaf
    inputs, no motive/IH change, no orphaned hypothesis.**

    *Leaves (build order; each S=1 given the exact signatures below).*
    - **v-f-1 — the link bridge (the Engine docstring's deferred "hends-style" consumer).** On a
      genuine edge, `pencilRow hubSel G.endsOf q` IS the chart framework's own `panelRow`, hence a
      rigidity row — the whole "graph bridge" is `rw [pencilRow, panelRow,
      pencilChartFramework_supportExtensor_of_mem_edgeSet]` then the landed general
      `panelRow_mem_rigidityRows_of_link`. Spike-proved (`[Inhabited α]`; `i : β ×
      Set.powersetCard (Fin 4) 2 × Set.powersetCard (Fin 4) 2`, `he : i.1 ∈ E(G)`):
      `pencilRow hubSel G.endsOf q i = (pencilChartFramework (PencilSeed.ofCoord q) hubSel G).panelRow
      G.endsOf i` (helper) and `… ∈ (pencilChartFramework (PencilSeed.ofCoord q) hubSel G).rigidityRows`.
    - **v-f-2 — row-span invariance under per-edge nonzero extensor scaling.** Two frameworks on the
      same graph with per-edge proportional (nonzero-scalar) support extensors on links have equal
      rigidity-row spans (via `Submodule.span_singleton_smul_eq`). Spike-proved:
      `(F₁ F₂ : BodyHingeFramework K k α β) (hg : F₁.graph = F₂.graph) (hprop : ∀ e u v,
      F₁.graph.IsLink e u v → ∃ c ≠ 0, c • F₁.supportExtensor e = F₂.supportExtensor e) : span K
      F₁.rigidityRows = span K F₂.rigidityRows`.
    - **v-f-3 — the re-seeded chart hinge is proportional to the witness hinge** (produces v-f-2's
      `hprop`). For a re-seed `seed₁` of an `IsNondegPencilRealization H F₁ normal₁ point₁`
      (`exists_pencilSeed_of_nondeg`: `pencilChartPoint seed₁ w = c_w • point₁ w`), each link's chart
      hinge is a nonzero multiple of `F₁`'s: the landed
      `exists_smul_eq_extensor_of_extensorThroughPoint_pair` forces `F₁.supportExtensor e` onto
      `extensor ![point₁ u, point₁ v]`, and extensor bilinearity turns the reproduction scalars into
      the proportionality. `v-f-2 ∘ v-f-3` + `hrank₁` give `finrank(span (chart seed₁).rigidityRows)
      = target_H` (the only genuinely-new arithmetic; ≈30 lines, mirrors the panel `hrank0` step).
    - **v-f-4 — the output rank conclusion (the `le_antisymm`).** From an LI `pencilRow` subfamily of
      size `target_H` at the steered seed + nonzero hinges, `finrank(span (chart (ofCoord q)
      hubSel H).rigidityRows) = target_H`. Spike-proved (lower bound via v-f-1 + `finrank_span_eq_card`
      + `Submodule.finrank_mono`; upper bound `finrank_span_rigidityRows_add_deficiency_le`). Its
      hypotheses ARE the spike's exact residual goals.
    - **v-f-5 — clean mirror (low-risk): `exists_common_seed_linearIndepOn_pencilChartNormal`** — the
      `pencilChartNormal` twin of the landed `exists_common_seed_linearIndepOn_pencilChartPoint`
      (`Steer.lean`), via the landed normal gadget
      `exists_polynomial_ne_zero_of_linearIndependent_pencilChartNormal`. Convenience for marshalling
      the promoted-family conditions; the assembly may instead fold them straight into
      `exists_common_seed_pencilRow_and_polynomials`'s `P` via the gadget, so this leaf is optional /
      not strictly on the critical path.
    - **v-f-6 — the output-half assembly (capstone). LANDED 2026-07-29** (`Steer.lean`,
      `exists_isNondegPencilRealization_induce_promotedNormal_of_pendant_deg3`). Structurally mirrors
      the landed v-e assembly `pencilNondegFeasible_induce_of_pendant_deg3` at `H := G.induce V₁`,
      ADDING: the rank rows steered alongside (one `exists_common_seed_pencilRow_and_polynomials` call
      — `hLI` = the v-f-1/v-f-3/extraction `pencilRow` subfamily at the flattening
      `exists_independent_pencilRow_subfamily_at_toCoord_of_reseed`, `P` = the standing point +
      promoted normal conditions over the index `(α ⊕ (α×α)) ⊕ Fin 3`, each a "nonzero somewhere"
      polynomial via the point/normal gadgets) and the rank conclusion (v-f-4). The "satisfiable
      somewhere" certificates were landed: witness (i) (v-b) — not needed here, the demoted triple is
      a v-e concern — and the promoted-family witness (ii) (v-c). The point-preserving `fillNbr`
      re-choice keeps the rank via `pencilChartFramework_congr` (framework reads points only). Output:
      a steered `IsNondegPencilRealization H` with `finrank = target_H` AND `LinearIndepOn K normal
      (G.closedHubNbhd v)` for `v ∈ {u_c, w₁, w₂}` — the sub-case-3 producer's input shape plus the
      promoted families v-g's glue consumes. Landed in one commit; the `hassigned` discharge used an
      inline `Fin 3`-selector-total pigeonhole at `u_c`.
    - **v-f-5 — DROPPED (not built).** The assembly folds the promoted-normal conditions straight into
      `exists_common_seed_pencilRow_and_polynomials`'s `P` via the normal gadget, so the standalone
      `exists_common_seed_linearIndepOn_pencilChartNormal` mirror was never needed — off the critical
      path as the entry above already flagged. Revive only if a later consumer wants it.

    **v-f COMPLETE (2026-07-29):** all six leaves landed (v-f-5 dropped). Next is v-g, the sub-case-4
    glue + shell/successor rewire — see `notes/Phase39.md` *Hand-off*.

    **v-b construction recipe (derived 2026-07-25; the witness LANDED same day — see "the main
    assembly, landed" below).** Re-deriving witness (i) against the CURRENT `Chart.lean`/
    `Motive.lean` definitions (F9) found the naive route (steer via the abstract arity-sweep
    lemmas `exists_cross₃_eq_of_ne_zero_of_dotProduct_eq_zero`/
    `exists_cross₃_eq_of_linearIndependent_pair_of_dotProduct_eq_zero`, chaining their ABSTRACT
    outputs as inputs to a later sweep) is fragile: those lemmas' outputs are only known to
    satisfy an orthogonality property, not an explicit direction, so a later sweep cannot
    certify its own target avoids the earlier sweep's (unknown) output. The route that works
    instead uses ONLY the four standard basis vectors of `K⁴` (available over any field,
    matching the pinned statement's lack of an `[Infinite K]` hypothesis) and `cross₃`'s
    alternating-cofactor identity (`cross₃_apply`, `Chart.lean`): for `{a,b,c,d} = {0,1,2,3}`,
    `cross₃ e_a e_b e_c = ± e_d` (sign = the permutation parity; irrelevant since only the line
    matters). **Recipe:** `hubNormal u_c := e0`; if `w1` is a hub, `hubNormal w1 := e1` (else
    nothing to fix); if `w2` is a hub, `hubNormal w2 := e2`; every OTHER real hub-neighbour
    appearing in `closedHubNbhd u_c`, `closedHubNbhd w1`, or `closedHubNbhd w2` (`v_c` if it is
    a hub, or a "third party" hub adjacent to `w1`/`w2`) gets `e3`, and any genuine `fillHub`
    padding slot also gets `e3`. Every one of the three target triples then reads back as
    `{e0, x, y}` for two DISTINCT elements of `{e1,e2,e3}` (never a repeat), giving
    `pencilChartPoint u_c = ±e3`, `… w1 = ±e2`, `… w2 = ±e1` — three distinct basis directions,
    hence LI.

    **The two facts that make this watertight (both re-derived, not assumed):**
    (1) *Each of `w1`, `w2` has at most one "extra" hub-neighbour beyond `u_c`* — sharper than
    the blanket `ncard(closedHubNbhd v) ≤ 3` feasibility bound (which alone would allow TWO
    extras when `v` is not itself a hub, breaking the 4-basis-vector budget). The sharper bound
    is `Graph.PencilHub`'s own definition: `¬ G.PencilHub w1` means `G.degree w1 ≤ 2`, and `w1`
    already spends one of those `≤2` edges on `u_c`, leaving at most one more neighbour
    (paralleling the L5-cut-iv sub-case-3 pendant producer's own degree bookkeeping). This
    resolves what looked like a genuine gap on first pass: if a non-hub `w1` could have TWO
    third-party hub-neighbours `q1 ≠ q2` and `w2` (also non-hub) shared BOTH of them, `w1`'s and
    `w2`'s triples would read the identical multiset `{u_c, q1, q2}` and their chart points
    would be forced proportional no matter what seed is chosen — the degree bound rules this out
    (a non-hub vertex never has two "extra" hub-neighbours to begin with).
    (2) *When BOTH `w1` and `w2` are hubs, they are NOT adjacent* — else `u_c, w1, w2` form a
    triangle with `u_c` and (say) `w1` two adjacent hubs, contradicting `hfeas` via **v-a**
    (`not_pencilNondegFeasible_of_triangle_two_hubs`). Without this, `w2` would sit inside
    `closedHubNbhd w1` too, consuming `w1`'s only free slot and forcing `pencilChartPoint w1` to
    the SAME `±e3` as `u_c` — this is the one place v-a's exclusion is load-bearing for v-b (not
    merely "gates coincidences" in the abstract, as the leaf-list bullet above says, but rules
    out the specific collision above). `v_c` is never adjacent to `w1`/`w2` at all (any such
    edge would be a second crossing edge over `V1`, contradicting `hcut_le`'s `≤ 1` bound), so
    it never enters `closedHubNbhd w1`/`closedHubNbhd w2` — only `closedHubNbhd u_c`, where it
    is handled like any other "extra" (assigned whichever of `e1`/`e2` isn't already claimed by
    a hub `w1`/`w2`, since at most one of `v_c`/`w1`/`w2` — never `w1` and `w2` together with
    `v_c` — can be additionally a hub, by the `ncard ≤ 3` bound applied at `u_c` itself).

    **Lean landing, first slice (2026-07-25): the bridging facts + the cross₃ computational
    core, all landed.** The vendored `Matroid.Graph.Degree` library (this project's `Graph α β`
    is `Matroid.Graph`, not `Mathlib.Combinatorics.Graph` directly — the two share the base
    `IsLink`/`Adj` layer, with `degree`/`Simple`/connectivity API added on top by the vendored
    package) already carries the exact bridge needed: `Graph.degree_eq_ncard_adj [G.Simple] :
    G.degree x = N(G, x).ncard` (`.lake/packages/Matroid/Matroid/Graph/Degree/Basic.lean`).
    Landed in `Motive.lean` (general `Graph`/`Simple` infra, no chart/motive dependence):
    `Graph.neighbor_eq_of_degree_eq_three` (three distinctly-named neighbours of a degree-`3`
    vertex are its *only* neighbours — `degree_eq_ncard_adj` + `Set.ncard_eq_three` +
    `Set.eq_of_subset_of_ncard_le`) and `Graph.not_adj_of_ne_of_mem_of_cutEdges_le_one` (the
    pendant endpoint is never adjacent to a different `V₁`-member than the pinned cut edge's own
    endpoint — via the already-landed `Graph.eq_cutEdge_of_isLink_crossing` + `IsLink.right_unique`).
    Landed in `Engine.lean` (right after the arity-`3` sweep, `cross₃`-general infra):
    `linearIndependent_pi_single_triple` (three pairwise-distinct standard basis vectors of `K⁴`
    are LI, via `Pi.basisFun`'s own independence restricted along an injective `Fin 3 → Fin 4`)
    and `exists_smul_cross₃_pi_single` (`cross₃` of them is a nonzero multiple of the fourth — a
    direct instance of `exists_smul_cross₃_eq_of_linearIndependent` at `q := Pi.single d 1`, no
    new sign/order bookkeeping needed since only `LinearIndependent` is asked for). All four
    sorry-free, gates green (`lake build` warning-clean, `lake lint` clean), axioms clean
    (`propext`/`Classical.choice`/`Quot.sound` only).

    **Correction found assembling the main witness (2026-07-25): the "first slice" recipe above
    has a real gap, now fixed.** A single global `fillHub := e₃` fails whenever a body needs
    **two** padding slots at once (`u_c`, `w₁`, `w₂` can each have as few as ONE real member —
    just themselves, or just the always-present `u_c` — leaving two `none` slots): reading the
    *same* constant at two different slots makes two of `cross₃`'s three arguments literally
    equal, forcing it to `0` outright (a repeated determinant row, in **any** field — not a
    sign/order cosmetic issue). Worse, no fixed *function of the slot index alone* can dodge this
    for every possible placement of the (unknown-in-advance) real member among the three slots —
    a direct pigeonhole check (confirmed by exhaustion before landing the fix): with only two
    "safe" values available (avoiding `0` and the target index) and three slots, some placement
    of the real member forces the fix to double up on the other two. **The fix, landed this
    session** (`Engine.lean`, right after `exists_smul_cross₃_pi_single`):
    `exists_fin3_rank_injOn` — the "rank among earlier `none`-marked slots" function is injective
    on the marked slots, so assigning the *first* marked slot one fill vector and any *second*
    marked slot another never collides, however `hubSel` places the real member. (Historical: this
    helper was RETIRED at v-d, unconsumed — the v-b assembly below took the injective-extension route
    instead; the name no longer exists in the tree.)

    **The main assembly, LANDED (2026-07-25):**
    `exists_coord_linearIndependent_pencilChartPoint_of_pendant_deg3`, new file
    `Molecule/Pencil/Witness.lean` (imports `Pencil.Engine`; `Engine.lean` was one assembly away
    from the ~1500-LoC cap). Statement = the pinned witness (i) exactly (the `∃ q :
    α × Fin 4 × Fin 4 → K` shape, `[Finite α] [Finite β]`, any field). The landed construction
    **supersedes the `fin_cases`-per-vertex skeleton** (and, before it, the flat `index`
    formula): instead of per-vertex slot pinning inside a 7-way hub-status split, ONE abstract
    padding lemma `exists_injective_extension_of_isFin3SelectorOf` does the single `some`/`none`
    shape split (8 cases, `Fin 4` pick facts by a `4 > 3` counting argument) — given any
    `IsFin3SelectorOf` whose selected members carry distinct basis indices avoiding a target
    `d` (`InjOn` + `≠ d` on the neighbourhood), it produces an *injective* `σ : Fin 3 → Fin 4`
    avoiding `d` and matching the selector, so every body's slot triple becomes three distinct
    `Pi.single`s and `exists_smul_cross₃_pi_single` closes ALL arities uniformly (no separate
    arity-`1`/`2` orthogonality argument, no `exists_fin3_rank_injOn` consumption — that helper
    stayed unconsumed through v-a…v-d and was RETIRED at v-d). The 7-way
    hub-status split dissolves into the three per-body `InjOn`/`≠ d` proofs, fed by exactly the
    recipe's facts: `Graph.neighbor_eq_of_degree_eq_three` (u_c's neighbours exhausted), the
    `ncard ≤ 3` bound (not-all-three-hubs + at-most-one-third-party at a hub `w₁`/`w₂`), the
    `degree ≤ 2` bound (at-most-one-third-party at a non-hub `w₁`/`w₂`), v-a's triangle
    exclusion (`w₁ ~ w₂` barred when either is a hub — note: *either*, sharper than the
    recipe's "both", since `u_c` is always the second adjacent hub), and the `≤ 1`-cut
    non-adjacency of `v_c`. Global index map exactly as the recipe: `u_c ↦ e₀, w₁ ↦ e₁,
    w₂ ↦ e₂`, hub-`v_c ↦` the unclaimed one of `e₁`/`e₂`, third parties `↦ e₃`; targets
    `±e₃/±e₂/±e₁`, LI via `linearIndependent_pi_single_triple` + `units_smul`. Build frictions:
    the `∀∃`-quantified `decide` pick facts hit the whnf heartbeat budget (new
    TACTICS-QUIRKS § 101), `Pi.single`/`Fin.cases` needed the § 49-style ascriptions.
    Gates green (build warning-clean + lint); axioms clean. **Next: v-c** (witness (ii), the
    same toolkit on `H := G.induce V₁`'s chart — the extension lemma is body-agnostic and
    should be reused as-is).

- **W5-L6 — habitat feasibility for the split arm's `G′ = G.splitOff v a b e₀`** (`= G^{ab}_v`,
  `Induction/Operations.lean:724`; verdict 4 + the L5 (b′) restatement). **Decomposed 2026-07-29 by
  the L6 design-pass recon**, grounding every signature against the LANDED motive/chart bodies
  (`Pencil/{Motive,Chart}.lean`), NOT the stale 2026-07-24 "Pinned Lean shapes" block (which predates
  the (b′) `Simple`-conditioning and the L4 fourth conjunct).

  **Consumer confirmed (the wrong-level check).** The split arm's generic conjunct is
  `G.Simple → PencilNondegFeasible K G → HasGenericPencilRealization K 3 G`; it fires the IH
  `PencilPair K 3 G′`'s generic half `G′.Simple → PencilNondegFeasible K G′ →
  HasGenericPencilRealization K 3 G′` (landed `PencilPair`, `Motive.lean:160`), which consumes
  **exactly `G′.Simple` + `PencilNondegFeasible K G′` and nothing stronger** (checked against the
  landed `PencilNondegFeasible`/`HasGenericPencilRealization` bodies, `Motive.lean:133`/`140`). The
  IH's *output* `HasGenericPencilRealization K 3 G′` is L7's input. **So L6 does NOT feed `hsplit`
  directly — it feeds the L7 split-arm assembly, which discharges `hsplit`.** `G`'s own
  `PencilNondegFeasible K G` antecedent is NOT used by L6: `G′` adds the shortcut edge `ab`, whose
  cross-incidences (`point a ⬝ᵥ normal b = 0`, …) are unforced when `a, b` are non-adjacent in `G`,
  so restricting `G`'s realization does not produce one for `G′` — the fresh witness seed is the
  design's pinned route, and this is why.

  Three sub-leaves, ordered:

  - **L6a — the ≤ 3 combinatorial lemma** (target: new `Molecule/Pencil/Habitat.lean`, imports
    `Pencil.Motive` + `Induction.Operations`; `Motive.lean` is near the ~1500-LoC tripwire, and the
    lemma bridges `closedHubNbhd` to `IsProperRigidSubgraph`. Purely combinatorial, no chart.) Target
    signature:
    ```lean
    theorem ncard_closedHubNbhd_le_three_of_twoEdgeConnected_of_noRigid
        [DecidableEq β] [Finite α] [Finite β] {n : ℕ} {G : Graph α β}
        (hD : 4 ≤ Graph.bodyBarDim n) (hloop : G.Loopless) (h2ec : G.TwoEdgeConnected)
        (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n) (v : α) :
        (G.closedHubNbhd v).ncard ≤ 3
    ```
    Structure: `v` non-hub ⟹ `≤ 2` (degree `≤ 2` ⟹ `≤ 2` hub-neighbours, and `v ∉ closedHubNbhd v`);
    `v` a hub with `≥ 3` hub-neighbours (the `≥ 4`-member case) ⟹ exhibit a proper rigid subgraph,
    contradicting `hnoRigid`. Grep confirms **no existing partial**: the landed
    `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` (`Motive.lean:409`) derives `≤ 3`
    *from* a realization — circular here, since L6b is *building* the realization.
    **REFUTED (2026-07-29, L6a build → computer-verified counterexample, coordinator-reproduced; NOT
    the pinned lemma).** The bare-hypothesis lemma above is **FALSE**. Counterexample (verified over
    all `2^19` vertex subsets): the theta graph at `n = 3` (`D = bodyBarDim 3 = 6`) — central hub `v`
    with spokes to `a, b, c`, where `a, b, c` lie on an 18-cycle of three **6-edge** arcs (`19`
    vertices, `21` edges). It is loopless, simple, `TwoEdgeConnected` (min edge-cut `= 2`), and has
    **no proper rigid subgraph**: writing `f(W) := 5·|E_G(W)| − 6·(|W|−1)` (= `−partitionDef` at the
    finest partition), a rigid subgraph forces `f ≥ 0`, and here `max` over proper `|W| ≥ 2` is
    `−1 < 0` — so no proper rigid subgraph (robust to the spanning reading, since `f(V) = −3`). Yet
    `deg v = deg a = deg b = deg c = 3`, so all four are `PencilHub`s and
    `(G.closedHubNbhd v).ncard = 4 > 3`, contradicting the conclusion while every hypothesis holds.
    **Root cause of verdict 4's error:** it sampled only SHORT chains (spider-K4, 3-chain-4), which
    stay dense; **each edge subdivision changes `f` by `−1`**, so lengthening the arcs drives every
    proper subset strictly sparse while preserving the four degree-3 hubs and 2EC. The sharp
    transition at `D = 6`: arcs `(4,4,4) → f_max = 1`, `(5,5,5) → 0` (borderline tight), `(6,6,6) →
    −1` (clean). The builder reproduced verdict 4's own hand numbers as a cross-check (spider-K4
    `f = 3`, chain-4 `f = 1`). Note the counterexample is itself strictly SPARSE (`f(V) = −3`, not
    rigid) — the true split-arm habitat likely carries a rigidity/tightness invariant (`f(V) ≥ 0`)
    the bare hypotheses omit.
    **Re-route SETTLED (2026-07-29, L6a proof-route recon).** The refuted lemma was proving the
    *wrong statement*. The ≤ 3 bound on `G` is **not a graph-combinatorial fact** (candidates (a)/(b)/(c)
    below all miss the point); it is **free from the split arm's own `PencilNondegFeasible K G`
    antecedent**. `PencilPair`'s generic half is `G.Simple → PencilNondegFeasible K G →
    HasGenericPencilRealization K 3 G` (`Motive.lean:160`), so when the split arm proves that half it
    **has `PencilNondegFeasible K G` in scope**, and the LANDED
    `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` (`Motive.lean:409`) turns it into
    `∀ v ∈ V(G), (G.closedHubNbhd v).ncard ≤ 3` with **zero new work**. On graphs where that bound
    *fails* (the theta counterexample: `closedHubNbhd v = 4`), the contrapositive of the *same* landed
    lemma makes `G` **infeasible** (`¬ PencilNondegFeasible K G`), so the split arm's generic obligation
    is **vacuous** — the refuted L6a was never needed there. No combinatorial ≤ 3 lemma on `G` exists.

    **(5,5,5) borderline RESOLVED (moot).** The worry — does a rigidity/tightness hypothesis rescue a
    combinatorial ≤ 3 lemma, since `(5,5,5)` is tight (`f(V) = 0`) with a proper tight subset — dissolves:
    `theta(5,5,5)` has `closedHubNbhd(center) = 4` *regardless of arc length*, hence is infeasible, hence
    vacuous. Arc length flips **no-proper-rigid**, never `closedHubNbhd ≤ 3`, and `> 3 ⟹` infeasible `⟹`
    vacuous. Candidate (a) [strengthen L6a with rigidity/circuit], (b) [3-edge-conn], (c) [max-degree]
    are all solving a non-problem; **none is pursued.**

    **The real gap is the transfer `G ⇒ G′`, and it CAN fail.** L6b needs `hcard` at **`G′`**, not `G`.
    Under `G.Simple` (split-arm antecedent) the fresh edge `ab` and the deletion of the degree-2 `v`
    **preserve every degree** except `v`'s, so `PencilHub` is unchanged off `v` and
    `(G′.closedHubNbhd w) = (G.closedHubNbhd w)` for `w ∉ {a, b}`, while
    `G′.closedHubNbhd a = G.closedHubNbhd a ∪ ({b} if G.PencilHub b)` (symmetric at `b`; `v ∉` either,
    being a non-hub, and `a`–`b` non-adjacent in `G` by `triangle_isProperRigidSubgraph`/`hnoRigid`).
    So the transfer **creates a 4-member neighbourhood at `a`** exactly when `a` is a hub with
    `|G.closedHubNbhd a| = 3` (tight) and `b` is a hub — a **dangerous** split. Then `G′` is **infeasible**
    (landed necessity), the IH's generic half is vacuous, and *there is no `G′`-realization to extend* —
    the "build a fresh feasible `G′`" route dies at that `v`.

    **Computer-verified gadget (this recon, `scratchpad/habitat.py` — session-local, not
    preserved; results recorded here).** The path `a–v–b` with `a` joined to
    two hubs `x, y`, and `x, y, b` on a subdivided-triangle cycle of three length-`L` arcs (`L = 5`: 17
    vertices; `L = 6`: 20), is loopless, simple, **2EC**, **no-proper-rigid** (certified: `f(W) < 0` for
    *every* proper `W`, worst `−1` at `{a, v}`; `f(W) := 5|E_G(W)| − 6(|W|−1) = −partitionDef` at the
    finest partition, so `f(W) < 0 ⟹ deficiency(G[W]) > 0 ⟹ G[W]` not rigid — airtight), and **feasible**
    (`closedHubNbhd ≤ 3` everywhere, `= 3` at `a`). Yet `splitOff v a b` gives
    `closedHubNbhd_{G′}(a) = {a, x, y, b}`, `= 4`, so **`G′` is infeasible**. Splitting any *arc-interior*
    degree-2 vertex instead keeps `≤ 3` (**safe**). So the bound does NOT transfer for an arbitrary split
    vertex.

    **The route survives iff the split arm splits a SAFE degree-2 vertex.** Call a degree-2 `v` with
    neighbours `a, b` **safe** when `¬ G.PencilHub a ∨ ¬ G.PencilHub b` (at least one neighbour a
    non-hub); equivalently, under 2EC (no degree `≤ 1`), `v` is adjacent to another degree-2 vertex.
    Dangerous ⟺ both neighbours hubs with one tight. The refuted L6a is therefore replaced by **two**
    pieces:

    - **L6a-transfer (LANDED 2026-07-30, purely combinatorial, `Molecule/Pencil/Habitat.lean`):** the
      `closedHubNbhd` transfer at a safe split vertex — the honest producer of L6b's `hcard` at `G′`.
      Landed signature:
      ```lean
      theorem ncard_closedHubNbhd_splitOff_le_three_of_safe
          [Finite α] [Finite β] {G : Graph α β} [G.Simple] {v a b : α} {e₀ : β}
          (hab : a ≠ b)
          (heₐ : ∃ eₐ, G.IsLink eₐ v a) (e_b : ∃ e_b, G.IsLink e_b v b)
          (hsafe : ¬ G.PencilHub a ∨ ¬ G.PencilHub b)
          (hcard : ∀ w, (G.closedHubNbhd w).ncard ≤ 3) :
          ∀ w, ((G.splitOff v a b e₀).closedHubNbhd w).ncard ≤ 3
      ```
      **The first pin (bare existentials + `G.degree v = 2`, no `hab`) was FALSE** (coordinator-verified,
      dispatch F9): the two existentials do not force `a ≠ b` (a degree-`2` `v` may have a third
      neighbour, so both are witnessable by the single `v`–`a` edge), and at `a = b` the fresh `e₀` is a
      **self-loop** at `a` whose double-counted degree (Matroid `incFun_eq_two_iff`) can turn a non-hub
      `a` into a `G′`-hub, inflating a *neighbour's* closed hub-neighbourhood to `4` (explicit
      `10`-vertex counterexample `v,a,c,w,h₁,h₂,p₁,p₂,q₁,q₂`, edges `va,vc,aw,wh₁,wh₂,h₁p₁,h₁p₂,h₂q₁,h₂q₂`:
      every hypothesis holds yet `(G′.closedHubNbhd w).ncard = 4`). Fix = the explicit `hab : a ≠ b`,
      **free at the L7 call site** (`exists_splitOff_data_of_degree_eq_two`'s `eₐ ≠ e_b` + `G.Simple`);
      `{n}` and `hdeg` are dropped (`n` was never used, and `hdeg` is unused for the bound under the
      route below). Output `∀ w, (G′.closedHubNbhd w).ncard ≤ 3` still type-matches L6b's `hcard` exactly.
      Route (landed): `hab` ⟹ `G′` loopless ⟹ `G′.degree x ≤ G.degree x` for **every** `x`
      (`E(G′, x) ⊆ insert e₀ (E(G, x) \ {edge to v})`, the `-1`/`+1` cancel — needs neither `e₀ ∉ E(G)`
      nor `ab ∉ E(G)`) ⟹ every `G′`-hub is a `G`-hub; then per `w`: non-hub `w` via
      `ncard_closedNbhd_le_three_of_not_pencilHub`; hub `w` has `G′.closedHubNbhd w ⊆ G.closedHubNbhd w`
      (`splitOff`'s only new adjacency is `ab`, and a hub `w=a` with hub partner `b` contradicts `hsafe`),
      closed by `hcard w`.
    - **L6a-safe-exists (SPLIT BY DEFICIENCY 2026-07-30 recon; BOTH HALVES NOW PROVEN
      minimality-free — non-rigid half same-day recon, rigid half same-day route recon +
      build).** The obligation: under the split-arm
      hypotheses, a **coordinator-safe** degree-2 vertex exists (a degree-2 `v` with a non-hub
      neighbour). Under 2EC (`¬ PencilHub w ⟺ deg w = 2`, from `PencilHub := _ ∧ 3 ≤ degree`,
      `Motive.lean:73`) this is **exactly an adjacent degree-2 pair**, i.e. the LANDED
      `exists_adjacent_degree_two_pair` (`ReducibleVertex.lean:893`, KT Lemma 4.6 at `d = 3`)
      **generalized off `IsMinimalKDof n 0`**. Grounding the landed proof: minimality is consumed
      **only** through the KT-4.5(i) edge bound `no_rigid_edge_count` (`ReducibleVertex.lean:330`); the
      degree double-count (its "bound 1" `2|X₂|+3|X₃₊| ≤ Σdeg` and "bound 2" `Σ_{X₂}deg ≤ Σ_{X₃₊}deg`,
      giving `5|E| ≥ 6|V|` under no-adjacent-pair + 2EC) uses **no** minimality. **So the whole
      obligation reduces to one edge bound off minimality:**
      `(D−1)|E| < D(|V|−1) + (D−1)` (⟺ `5|E| < 6|V|−1` at `D = 6`; ⟺ corank `≤ D−2`), which the
      landed nlinarith contradicts against `5|E| ≥ 6|V|`.

      Re-pin as a mechanical refactor of the landed lemma + a per-deficiency edge-bound discharger.
      **NON-RIGID HALF LANDED 2026-07-30** (both bricks + the composition, `ReducibleVertex.lean` /
      `Operations.lean`; gates + axioms clean). Landed signatures (the pinned `[DecidableEq β]` and
      `hnp` on (i) were DROPPED as **provably inert** — off minimality the only rigidity uses were the
      removed `no_rigid_edge_count`/`two_le_crossingEdges_of_isKDof_zero`, and `IsMinimalKDof`'s type was
      what carried `matroidMG`/`DecidableEq β`; `classical` covers decidability, leaving a strictly more
      general statement):
      ```lean
      -- (i) generalized counting: drop IsMinimalKDof, take the edge bound as an explicit hyp.
      -- Mechanical copy of `exists_adjacent_degree_two_pair`'s body: bounds 1/2 verbatim (2EC via
      -- `two_le_degree_of_twoEdgeConnected`, `Deficiency.lean:1244`), final nlinarith on `hedge`.
      theorem exists_adjacent_degree_two_pair_of_edgeBound     -- LANDED (Graph namespace)
          [Finite α] [Finite β] {G : Graph α β} {n : ℕ} [G.Loopless]
          (hD : 6 ≤ bodyBarDim n) (hV : 3 ≤ V(G).ncard) (h2ec : G.TwoEdgeConnected)
          (hedge : (bodyHingeMult n : ℤ) * E(G).ncard
            < bodyBarDim n * ((V(G).ncard : ℤ) - 1) + bodyHingeMult n) :
          ∃ v a : α, v ∈ V(G) ∧ a ∈ V(G) ∧ G.degree v = 2 ∧ G.degree a = 2 ∧ ∃ e, G.IsLink e v a
      -- (iii) composition for the non-rigid habitat (k := deficiency G > 0):
      theorem exists_adjacent_degree_two_pair_of_noRigid_of_deficiency_pos   -- LANDED (Graph namespace)
          [Finite α] [Finite β] {G : Graph α β} {n : ℕ} [G.Loopless]
          (hD : 6 ≤ bodyBarDim n) (hV : 3 ≤ V(G).ncard) (h2ec : G.TwoEdgeConnected)
          (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n) (hk : 0 < G.deficiency n) :
          ∃ v a : α, v ∈ V(G) ∧ a ∈ V(G) ∧ G.degree v = 2 ∧ G.degree a = 2 ∧ ∃ e, G.IsLink e v a
      ```
      **Non-rigid half (k := deficiency G > 0): PROVEN minimality-free.** New brick (LANDED,
      `Operations.lean`, `Graph` namespace):
      ```lean
      theorem indep_matroidMG_of_noRigid_of_deficiency_pos
          [DecidableEq β] [Finite α] [Finite β] {G : Graph α β} [G.Loopless] {n : ℕ}
          (hD : 1 ≤ bodyBarDim n)
          (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n) (hk : 0 < G.deficiency n) :
          (G.matroidMG n).Indep E(G.mulTilde n)
      ```
      Proof (3 landed bricks): if `M(G̃)` is not independent, some base `B` misses a fiber `p`; its
      fundamental circuit `X = fundCircuit p B` **spans `V(G)`** (`fundCircuit_inducedSpan_vertexSet_eq`,
      `Operations.lean`, exactly the no-proper-rigid + Loopless hook) and its `inducedSpan` is
      **rigid** (`circuit_induces_isRigidSubgraph`, `Operations.lean`); a spanning rigid subgraph
      forces `deficiency G ≤ deficiency (inducedSpan) = 0` (`deficiency_le_deficiency_of_le_vertexSet_eq`,
      `Deficiency.lean`), contradicting `hk`. In (iii), `E(G̃)` is then the base
      (`ground_indep_iff_isBase`), so `isBase_ncard_add_deficiency_eq` gives `(D−1)|E| + k = D(|V|−1)`,
      whence `hedge` is immediate (`− k < D − 1`). This discharges the entire **non-rigid** split-arm
      habitat with **no minimality anywhere**.
      **Rigid half (k = 0, `G` rigid): PROVEN 2026-07-30 (route recon + build), minimality-free
      — no subdivision/smoothing detour needed.** The "smooth to a min-degree-3 multigraph `H`,
      apply the minimality-free W3-L1 `exists_isProperRigidSubgraph_of_three_le_degree`, lift back"
      route above is a dead end (subdivision does not preserve deficiency, `C6` rigid ↦ `C7` not);
      the route that actually works needs no deficiency case-split and no smoothing at all — it
      argues **directly off the degree-2 vertex** `v` itself, exactly the counting dual of W3-L1:
      let `Ev = E(G) ∖ E(G, v)` (`|Ev| + 2 = |E|` since `deg v = 2`) and `E'` its `(D−1)`-fold
      fiber in `G̃`. `E'` is independent in `M(G̃)`: else a circuit `C ⊆ E'` induces
      (`circuit_induces_isRigidSubgraph`, KT Lemma 3.4) a rigid subgraph spanning `≥ 2` vertices
      (looplessness) that avoids `v` (every `E'`-fiber's edge avoids `v`), hence proper —
      contradicting `hnp`. Independence gives `(D,D)`-sparsity of `E'` on itself
      (`matroidMG_indep_iff`); its vertex span avoids `v` (`≤ |V| − 1`), so `|E'| + D ≤ D(|V|−1)`,
      i.e. `(D−1)(|E|−2) + D ≤ D(|V|−1)`, which rearranges to the strict target (`D−2 < D−1`).
      LANDED as `edgeBound_of_noRigid_of_degree_two` (`ReducibleVertex.lean`), consumed by the
      composition `exists_adjacent_degree_two_pair_of_noRigid_of_degree_two` — the latter
      **covers BOTH deficiency halves** at the split-arm call site (it needs only a degree-2-vertex
      witness, which either deficiency regime's own search already supplies), so the deficiency
      case split at the L7 call site dissolves: one lemma serves both. The exhaustive computational
      evidence gathered this recon (`scratchpad/{kzero,kzero2,petersen,broad}.py` —
      session-local, not preserved; results recorded here — exact-ℚ
      rigidity-matrix rank + exact partition deficiency, *zero* counterexamples across
      `S(Petersen)` and all tested subdivision families) stands as corroboration, not the closing
      argument — the Lean proof above is unconditional.

    **L6b RE-ROUTED (2026-07-30 spike — the `hcard`-only pin is FALSE; see the L6b block below).**
    Its input `hcard` type still matches L6a-transfer's output at `G := G′`, but `hcard` **alone does
    not imply `PencilNondegFeasible`** — L6b needs an extra triangle-exclusion hypothesis, and a NEW
    obligation **L6d** (triangle-exclusion transfer `G ⇒ G′`) was surfaced. **L6c UNCHANGED** (landed
    citation). **L8 UNAFFECTED.**

    **L6d VERIFIED — the transfer HOLDS, and delivers *full* triangle-freeness of `G′` (2026-07-30
    habitat-foundations recon).** Grounded against the LANDED `not_pencilNondegFeasible_of_triangle_
    two_hubs` (`Motive.lean:563`), `triangle_isProperRigidSubgraph` (`Operations.lean:994`),
    `isKDof_zero_of_cycle` (`Deficiency.lean:743`), and `splitOff` (`Operations.lean:769`). See the
    L6d sub-leaf below for the pinned signatures + route; the two verdicts in brief:
    - **Q1 (triangle ⟹ proper rigid at `|V| ≥ 4`): TRUE, already LANDED** as
      `Graph.triangle_isProperRigidSubgraph` (needs only `3 ≤ bodyBarDim n`, `G.Simple`, the three
      triangle links, `a ≠ b`, `4 ≤ V(G).ncard`). Its contrapositive is exactly "no-proper-rigid +
      `|V| ≥ 4` ⟹ `G` triangle-free". No new lemma for the base fact.
    - **Q2 (transfer to `G′`): the naive worry is void.** A *new* `G′`-triangle can only be
      `{a, b, c}` for `c` a common `G`-neighbour of the split endpoints `a, b` (the fresh edge `ab`
      plus two surviving edges); but then `{v, a, b, c}` is an **induced 4-cycle** in `G`
      (`ab ∉ E(G)` by triangle-freeness, `vc ∉ E(G)` since `deg_G v = 2` with `N(v) = {a,b}`), and a
      **`C₄` is `D6`-rigid** (`isKDof_zero_of_cycle` at `m = 4 ≤ bodyBarDim 3 = 6`; independently
      re-checked, exact partition deficiency `= 0`), hence a *proper* rigid subgraph at `|V| ≥ 5` —
      contradicting `hnoRigid`. So **the common neighbour `c` cannot exist**, `G′` gains *no* triangle
      at all, and full triangle-freeness transfers. The "safe" split hypothesis is **not even needed
      for L6d** (only for L6a-transfer's `closedHubNbhd ≤ 3`); `deg_G v = 2` + no-proper-rigid +
      `|V| ≥ 5` suffice. Exhaustive check (all `{2,3}`-degree habitats `n ≤ 7`; sampled `n = 8`):
      **zero** habitats where any degree-2 split creates even one `G′`-triangle. Because the transfer
      yields the FULL triangle-freeness the design originally intended, **L6b is re-pinned with a
      triangle-freeness hypothesis, not merely the minimal `¬(two-hub-triangle)`** — which makes
      L6b-ii's `#3/#4/#5` core strictly easier (its failure locus, the two-hub triangle, is a fortiori
      absent). Dispatch-log F9 instance — a *confirmed* pin this time, first non-refutation of the L6
      arc's habitat claims.

    **⚠ ADJUDICATION POSTURE (revised 2026-07-30 recon — the earlier "two coupled open items" is
    superseded; a W3-level minimality re-introduction is NOT forced).**
    - **(ii) Coupling to L7 — RESOLVED BENIGN (KT splits a safe vertex).** From the KT source (Lemma
      6.13, the Case-III chain `v₀…v_d`): the rank argument reduces a **chain of ≥ 2** consecutive
      degree-2 vertices and splits at a chain endpoint — a vertex whose chain-neighbour is itself
      degree-2 (a **non-hub**), i.e. **coordinator-safe**. KT obtains that ≥ 2 chain from **Lemma 4.6
      itself** (the adjacent-deg-2 pair). So L7's rank argument does not merely *tolerate* a safe
      vertex — it **consumes** one, and never needs a dangerous (single-subdivision, chain-length-1)
      vertex. The split-vertex choice is L7's (`hsplit` gives mere existence; the arm prover picks any
      degree-2 vertex, and re-derives a safe one from its own hypotheses). **No tension between safety
      and the rank core; no W3-level rework re-introducing split-arm minimality is indicated.**
    - **(i) Safe-vertex existence off minimality — FULLY DISCHARGED (2026-07-30).** The **non-rigid**
      habitat (`deficiency G > 0`, all of the split arm except KT's Case III) was PROVEN
      minimality-free same-day (`indep_matroidMG_of_noRigid_of_deficiency_pos` + the generalized
      counting). The **rigid** residue (`deficiency G = 0`, = KT Case III, where minimality
      classically lives) was the remaining open item; the user adjudicated "prove now" the same
      session, and its own route recon (grounded against `IsProperRigidSubgraph`/
      `circuit_induces_isRigidSubgraph`/`matroidMG_indep_iff`) found a direct minimality-free
      argument off the degree-2 vertex alone (no smoothing, no deficiency case-split) — landed as
      `edgeBound_of_noRigid_of_degree_two` (see the L6a-safe-exists entry above for the route).
      **Both halves are now proven**; the split-arm safe-vertex existence obligation is closed in
      its entirety, and `exists_adjacent_degree_two_pair_of_noRigid_of_degree_two` serves both
      deficiency regimes at the L7 call site.
    - **The `splitOff`-invariant finding stands** (it is what made the safe-vertex distinction
      necessary): `splitOff` does **not** preserve feasibility at a *dangerous* vertex
      (computer-verified gadget, `scratchpad/habitat.py` — session-local, not preserved;
      results recorded here), so L7 must split a safe one — which, per
      (ii), is exactly what KT already does.

  - **L6b — the general-position witness seed** (target: `Molecule/Pencil/Witness.lean`).
    **⚠ THE `hcard`-ONLY PINNED SIGNATURE BELOW IS REFUTED (2026-07-30 bank-authorized spike).**
    `hcard : ∀ v, (G.closedHubNbhd v).ncard ≤ 3` alone does **not** imply `PencilNondegFeasible K G`:
    a graph with a **two-adjacent-hub triangle** satisfies `hcard ≤ 3` yet is infeasible by the LANDED
    `not_pencilNondegFeasible_of_triangle_two_hubs` (`Motive.lean:563`). Compiler-checked (scratch,
    reverted): `not_pencilNondegFeasible_of_triangle_two_hubs (…) (hthm hcard) : False`. Smallest
    witness (simple, hand-verified): `{u,v,w,u',v'}`, edges `{uv,uw,vw,uu',vv'}` — `u,v` deg-3 hubs,
    triangle `u,v,w`, every `closedHubNbhd ≤ 2`. **This is an internal plan inconsistency, not new
    math:** the *Blockers* section of `notes/Phase39.md` (the triangle-hub mechanism refutes any purely
    `≤ 3`-closedHubNbhd feasibility criterion) already recorded it; the L6b pin was never reconciled
    against it. The **chart assembly route is sound** — the spike confirmed the v-e template
    (`Steer.lean:421`, `exists_common_seed_linearIndepOn_pencilChartPoint` →
    `exists_fillNbr_pencilChartWF_of_standing` → headline) composes; the block is *only* the missing
    hypothesis. Corrected decomposition (the `#3/#4/#5` moment-curve core is NOT yet resolved — the
    spike never reached it):
    - **L6b's extra hypothesis is now PINNED as `G` triangle-free** (delivered by L6d below; strictly
      stronger than the minimal-necessary `¬(two-adjacent-hub triangle)`, and free here). Re-pinned
      signature (**CORRECTED 2026-07-30 spike — `[G.Simple]`/`[G.Loopless]` added, see below**):
      ```lean
      theorem pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_of_triangleFree
          [Inhabited α] [Finite α] [Finite β] [Infinite K] {G : Graph α β} [G.Simple]
          (hcard : ∀ v, (G.closedHubNbhd v).ncard ≤ 3)
          (htf : ∀ e₁ e₂ e₃ x y z, x ≠ y → y ≠ z → x ≠ z →
            G.IsLink e₁ x y → G.IsLink e₂ y z → G.IsLink e₃ z x → False) :
          PencilNondegFeasible K G
      ```
      (The minimal form would weaken `htf` to `… → ¬ (G.PencilHub y ∧ G.PencilHub z)`; not needed —
      L6d gives the full form.) `hcard` matches L6a-transfer's output; `htf` matches L6d's output; both
      at `G := G′`. **Looplessness FINDING (2026-07-30 spike):** the earlier pin (no `Simple`) is
      **FALSE** — a loop `G.IsLink e v v` makes `IsNondegPencilRealization`'s conjunct #5
      `LinearIndependent K ![point v, point v]` unsatisfiable, so `PencilNondegFeasible K G` is false,
      while `hcard`/`htf` (about triangles, not loops) stay satisfied. The needed hypothesis is
      `[G.Loopless]`; the honest producer supplies the stronger `G′.Simple`
      (`splitOff_simple_of_noRigid_of_card`, L6c), so pin `[G.Simple]`.
    - **L6b-i LANDED (2026-07-30, `Molecule/Pencil/Steer.lean`,
      `pencilNondegFeasible_of_selectors_of_satisfiable`):** the assembly — global selectors + the two
      satisfiable-somewhere chart-point-LI families → `PencilNondegFeasible` (the L5-cut-v-e template
      `pencilNondegFeasible_induce_of_pendant_deg3` minus its `.mono` restriction: steer to common seed
      → reconstruct standing WF conjuncts → `fillNbr` re-choice → headline). Takes `[G.Loopless]`.
      **Home: `Steer.lean`, NOT `Witness.lean`** — it needs Steer's `exists_common_seed_linearIndepOn_
      pencilChartPoint`, and `Steer` imports `Witness`, so the headline cannot live in `Witness`.
      The two condition families it consumes (matching the common-seed index sets, `ι = α ⊕ (α×α)`):
      per body `∃ q, LinearIndepOn (pencilChartPoint (ofCoord q) hubSel) (if PencilHub v then {v} else
      closedNbhd v)`; per pair `∃ q, LinearIndepOn … (if Adj p.1 p.2 then {p.1,p.2} else ∅)`.
    - **L6b-ii (spike-first, THE remaining char-free core; core LANDED, callers open):** the two
      satisfiability families above from `hcard` + `htf`, taking `hubSel`/`hHubSel` as inputs (as v-b
      does). **Route SPIKE-GROUNDED to the finite-`Fin 4`/`Pi.single` route of v-b**
      (`exists_coord_linearIndependent_pencilChartPoint_of_pendant_deg3`), NOT moment-curve/Vandermonde
      (the `RigidityMatroid` moment curve is over `ℝ`; a char-free Vandermonde would need polynomial
      infra — Vandermonde LI, `cross₃`↔cubic-coeffs, root-set proportionality — none in tree, a bigger
      build). **The general core is LANDED (2026-07-30, `Molecule/Pencil/Witness.lean`,
      `exists_coord_linearIndepOn_pencilChartPoint_of_idx`):** given `idx dtgt : α → Fin 4` with `idx`
      injective + avoiding `dtgt s` on each `G.closedHubNbhd s` for `s ∈ S`, and `dtgt` injective on
      `S`, `∃ q, LinearIndepOn K (pencilChartPoint (ofCoord q) hubSel) S` — v-b's construction verbatim
      (`idx` → hub normals, per-body `exists_injective_extension_of_isFin3SelectorOf` padding,
      `exists_smul_cross₃_pi_single` → scaled targets, `linearIndepOn_smul_pi_single` for distinctness),
      char-free with no feasibility/graph structure of its own beyond `hHubSel`. Its conclusion
      type-matches the L6b-i families exactly (axioms clean). **The adjacent-pair caller (`hsat_adj`)
      is LANDED (2026-07-30, `Molecule/Pencil/Witness.lean`,
      `exists_coord_linearIndepOn_pencilChartPoint_adjacentPair`):** at an adjacent pair `{u,v}` the
      two closed hub-neighbourhoods overlap only inside `{u,v}` (a common third hub closes a triangle
      `u–v–w`, ⊥ by `htf`), so a two-set combinatorial core `exists_idx_dtgt_pair` builds `idx`/`dtgt`
      by injecting `closedHubNbhd u` into a `3`-value palette avoiding `dtgt u` and the disjoint
      remainder `closedHubNbhd v \ closedHubNbhd u` into the values avoiding `dtgt v` and the overlap's
      image (palette sizes matching by the `≤ 3` bound, uniformly — no hub case split). Two reusable
      bricks: `exists_injOn_mapsTo_of_ncard_le` (inject a finite set into a no-smaller one;
      upstream-eligible, `FRICTION.md` [mirror-candidate]) + `exists_idx_dtgt_pair`. **L6b COMPLETE
      (2026-07-30):** the **per-body caller `exists_coord_linearIndepOn_pencilChartPoint_perBody`**
      (`Witness.lean`) — hub/degree-`0` centre → the trivial singleton (private
      `…_hubSingleton`); degree-`1` → `exists_idx_dtgt_pair`; degree-`2` → the **new three-set brick
      `exists_idx_dtgt_triple`** (`Witness.lean`, the analogue of `exists_idx_dtgt_pair` for a non-hub
      centre + its ≤ 2 neighbours; the `C₄`-shared external hub is handled *not* by `S`-separation but
      by the overlap bound `(Xa ∩ Xb).ncard ≤ 2` cancelling and the choice `dtgt b := idx a` — which
      collapses the `Xv`-injectivity constraint since `idx b` is forced off `dtgt b`; DERIVATION GUARD
      met, the tight `{a,b,w₁,w₂}` near-bijection fits `Fin 4`). Then the **headline
      `pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_of_triangleFree`** (`Steer.lean`, `[G.Simple]`
      supplying `[G.Loopless]`): `choose` selectors (`hcard`/`ncard_closedNbhd_le_three_of_not_pencilHub`)
      ⟶ the two callers ⟶ `pencilNondegFeasible_of_selectors_of_satisfiable`. `htf` replaces v-b's
      feasibility-derived `not_pencilNondegFeasible_of_triangle_two_hubs`. Gates + axioms clean.
    - **Selector brick — NOT missing (2026-07-30 spike finding):** the `IsFin3SelectorOf`-existence
      lemma for any `ncard ≤ 3` finite set is already in tree as
      `exists_isFin3SelectorOf_of_ncard_le_three` (`Molecule/Pencil/Engine.lean:793`,
      `{s : Set α} (hfin : s.Finite) (hs : s.ncard ≤ 3) : ∃ sel, IsFin3SelectorOf s sel`) — a
      case-split on `ncard ∈ {0,1,2,3}`. L6b-i / the headline `choose` `hubSel`/`nbrSel` from it
      (`hcard` for the hub side; `ncard_closedNbhd_le_three_of_not_pencilHub` for the non-hub side).

    (Historical) The refuted pin + its route, retained for the assembly detail (`#1`/`#2` still hold):
    Target signature
    ```lean
    theorem pencilNondegFeasible_of_ncard_closedHubNbhd_le_three
        [Inhabited α] [Finite α] [Finite β] [Infinite K] {G : Graph α β}
        (hcard : ∀ v, (G.closedHubNbhd v).ncard ≤ 3) :
        PencilNondegFeasible K G
    ```
    Route, grounded against the LANDED chart: reduce to constructing a `PencilSeed K α`
    (`Chart.lean:361`) + global selectors `hubSel nbrSel : α → Fin 3 → Option α`, prove
    `PencilChartWF G seed hubSel nbrSel` (`Chart.lean:465`), then apply the LANDED headline
    `isNondegPencilRealization_pencilChartFramework_of_pencilChartWF` (`Chart.lean:920`) and repackage
    as the `PencilNondegFeasible` existential. The five `PencilChartWF` conjuncts:
      - **#1** `∀ v, IsFin3SelectorOf (closedHubNbhd v) (hubSel v)` — **CONSUMES `hcard`**
        (`IsFin3SelectorOf`'s surjectivity conjunct needs the target `≤ 3`, `Chart.lean:378`); build
        the global selector by choice (reuse `exists_injective_extension_of_isFin3SelectorOf`,
        `Witness.lean`).
      - **#2** `∀ v, ¬ PencilHub v → IsFin3SelectorOf (closedNbhd v) (nbrSel v)` — **FREE** via the
        LANDED `ncard_closedNbhd_le_three_of_not_pencilHub` (`Motive.lean:451`).
      - **#3/#4/#5** the LI conjuncts (`hubSlotNormal` triple LI at every body; `nbrSlotPoint` triple
        LI at every non-hub; adjacent `pencilChartPoint` pairs LI) — **the general-position /
        char-free "moment-curve" core: COMPILER-CHECKED SPIKE REQUIRED (recon method-match).** These
        are route-composition questions in the defeq-fragile chart zone: they compose through `cross₃`
        of the seed's `hubNormal`/`fillHub`/`fillNbr`, COUPLED through the shared `hubNormal w` reused
        across every body whose `closedHubNbhd` contains `w`. Likely route: a char-free
        Vandermonde/general-position `hubNormal` (distinct field elements, `[Infinite K]`; the
        `RigidityMatroid.lean` moment curve is bar-joint / over `ℝ` — NOT reusable, so "à la
        `momentCurve`" is only an analogy) fed through the L3 common-seed primitives
        (`exists_common_seed_linearIndepOn_pencilChartPoint`, `Steer.lean`;
        `exists_common_seed_pencilRow_and_polynomials`, `Engine.lean`; both `[Infinite K]`). **The
        builder MUST write a throwaway spike (`sorry` the residual LI goals, report the kernel-checked
        residuals) before committing — prose cannot settle whether a chosen seed makes all `cross₃`
        triples LI.** If the spike shows the LI core is multi-commit, split L6b into L6b-i (selector
        assembly #1/#2, prose-settleable given `hcard`) and L6b-ii (the general-position seed
        #3/#4/#5, spike-first).

  - **L6d — triangle-freeness of `G′` (LANDED 2026-07-30, `Molecule/Pencil/Habitat.lean`, both pieces
    over `namespace Graph`; axioms clean).** The honest producer of L6b's `htf` at `G′`. Two pieces:
    a small proper-rigid brick + the transfer wrapper. Pinned signatures below matched verbatim; the
    only build subtleties were routine (defeq closes `![…]`-indexed `Fin 4` goals without `simp`,
    TACTICS-QUIRKS §46; a `rintro rfl` on `f = e₀` substitutes `e₀` away, use a named `intro`+`▸`,
    §4).
    - **The `C₄` brick** — the induced-4-cycle analogue of the LANDED `triangle_isProperRigidSubgraph`
      (`Operations.lean:994`), built the same way (`isKDof_zero_of_cycle` at `m = 4` for `0`-dof,
      instead of `isKDof_zero_of_triangle`; `E(H) = {4 cycle edges}` by the induced-edge antisymmetry
      under `G.Simple`; properness from `|V(G)| ≥ 5`). `cycle_isProperRigidSubgraph` (`Operations.lean:
      1079`) does **not** apply — it needs all-but-one cycle vertex *closed* (degree exactly its two
      cycle edges), but the offending `C₄`'s two hub corners carry external edges. Target:
      ```lean
      theorem c4_isProperRigidSubgraph [Finite α] {G : Graph α β} [G.Simple] {p q r s : α}
          {e₁ e₂ e₃ e₄ : β} {n : ℕ} (hD : 4 ≤ bodyBarDim n)
          (h₁ : G.IsLink e₁ p q) (h₂ : G.IsLink e₂ q r) (h₃ : G.IsLink e₃ r s) (h₄ : G.IsLink e₄ s p)
          (hpq : p ≠ q) (hqr : q ≠ r) (hrs : r ≠ s) (hsp : s ≠ p) (hpr : p ≠ r) (hqs : q ≠ s)
          (hpr_nadj : ∀ e, ¬ G.IsLink e p r) (hqs_nadj : ∀ e, ¬ G.IsLink e q s)  -- chordless
          (hcard : 5 ≤ V(G).ncard) :
          ∃ H : Graph α β, H.IsProperRigidSubgraph G n
      ```
    - **The transfer wrapper** `splitOff_triangleFree_of_noRigid`: at a degree-2 `v` of a simple,
      no-proper-rigid `G` with `|V(G)| ≥ 5`, `G′ = G.splitOff v a b e₀` is triangle-free (= L6b's
      `htf`). Target:
      ```lean
      theorem splitOff_triangleFree_of_noRigid
          [Finite α] [Finite β] {G : Graph α β} [G.Simple] {n : ℕ} {v a b : α} {e₀ : β}
          (hD : 4 ≤ bodyBarDim n) (hV : 5 ≤ V(G).ncard)
          (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n)
          (hdeg : G.degree v = 2) (heₐ : ∃ eₐ, G.IsLink eₐ v a) (e_b : ∃ e_b, G.IsLink e_b v b)
          (hab : a ≠ b) :
          ∀ e₁ e₂ e₃ x y z, x ≠ y → y ≠ z → x ≠ z →
            (G.splitOff v a b e₀).IsLink e₁ x y → (G.splitOff v a b e₀).IsLink e₂ y z →
            (G.splitOff v a b e₀).IsLink e₃ z x → False
      ```
      Route (grounded): a `G′`-triangle either (i) uses no fresh edge `e₀` ⟹ its three edges survive
      in `G − v ≤ G` ⟹ it is a `G`-triangle ⟹ `triangle_isProperRigidSubgraph` (`|V| ≥ 4`) ⟹ ⊥ via
      `hnoRigid`; or (ii) uses `e₀ = ab` ⟹ its apex `c` is a common `G`-neighbour of `a, b`, `c ∉
      {v,a,b}`, and `{v,a,b,c}` is a chordless induced `C₄` in `G` (`va, vb` from `heₐ/e_b`; `ac, bc`
      surviving; `ab ∉ E(G)` since else `{a,v,b}` is a `G`-triangle killed by (i)'s route; `vc ∉ E(G)`
      since `deg_G v = 2`, `N(v) = {a,b}`, `c ∉ {a,b}`) ⟹ `c4_isProperRigidSubgraph` ⟹ ⊥ via
      `hnoRigid`. **No `2EC`, no safe hypothesis** — those enter only via L6a-transfer's separate
      `closedHubNbhd ≤ 3` obligation. `|V(G)| = 4` is a base case (a `4`-vertex no-proper-rigid 2EC
      triangle-free graph is `C₄`, all degree-2, no hubs; its `splitOff` is a hub-free triangle,
      trivially feasible) — dispatched with L6c's base.

  - **L6c — `G′.Simple`: NOT a new build leaf, a citation folded into the L7 assembly.** For
    `G′ = G.splitOff v a b e₀` at `|V(G)| ≥ 4`, `G′.Simple` is EXACTLY the LANDED
    `splitOff_simple_of_noRigid_of_card` (`Induction/Operations.lean:1104`), consuming `[G.Simple]`
    (split-arm antecedent), the two edges `eₐ : v–a`, `e_b : v–b` at the degree-2 vertex,
    `4 ≤ V(G).ncard`, and `hnoRigid` (split-arm antecedent) — no new construction, no triangle
    argument to re-derive (it is internal to that lemma, via `triangle_isProperRigidSubgraph`). Only
    the `|V(G)| = 3` edge case (triangle spanning, not proper; `G′` on 2 vertices, base-sized) needs a
    separate base dispatch — also an L7/assembly concern.

  **L6 → L7 wiring (settled 2026-07-29; L6d thread added 2026-07-30; the `closedHubNbhd`-transfer
  route, NOT the discarded "re-derive `G′` habitat properties" one).** The chain L7 runs: split-arm
  antecedent `PencilNondegFeasible K G` `→` (landed
  `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`)
  `∀ w, G.closedHubNbhd w ≤ 3` `→` (**L6a-transfer** at a *safe* `v`) `∀ w, G′.closedHubNbhd w ≤ 3`;
  **and, in parallel from the split-arm's `hnoRigid` + `|V| ≥ 5`,** (**L6d**) `G′` triangle-free;
  the two together `→` (**L6b**) `PencilNondegFeasible K G′` `→` (IH generic half + **L6c** `G′.Simple`)
  `HasGenericPencilRealization K 3 G′` `→` (L7 extension) `HasGenericPencilRealization K 3 G`. The
  earlier "apply a combinatorial ≤ 3 lemma to `G′` from its own 2EC/no-rigid" plan is DEAD (that lemma
  is false, refuted above); the transfer route needs `G′`'s habitat properties *not at all* — only
  `G`'s feasibility + a safe split. **L7 owns the split-vertex choice** and picks a safe one — which,
  per the revised posture above, is exactly the adjacent-deg-2-pair endpoint KT's Case III already
  splits (coupling benign). Existence = L6a-safe-exists (**both halves PROVEN** — non-rigid and
  rigid).

  **Build order.** L6a-transfer LANDED; **L6d LANDED** (the `C₄` brick `c4_isProperRigidSubgraph`
  then `splitOff_triangleFree_of_noRigid` — a faithful `m = 4` mirror of
  `triangle_isProperRigidSubgraph`, no chart stack). **L6b next** (spike-first): both its inputs are
  now honest producers in tree (`hcard` from L6a-transfer, `htf` from L6d), so it is fully
  buildable given its `hcard`/`htf` hypotheses. L6a-safe-exists: **both halves LANDED**
  (`indep_matroidMG_of_noRigid_of_deficiency_pos` + the generalized counting for the non-rigid
  half; `edgeBound_of_noRigid_of_degree_two` for the rigid half — see the L6a-safe-exists entry
  above). L6c is a citation at assembly time; L8 since dissolved into (K)'s discharge (its
  bullet below).
- **W5-L7** (the research core): the single-candidate Claim-6.12 replacement — at the
  Case-III habitat, a chart seed of `G′` realizing rank `6(|V|−2)` *and* the
  candidate-`M₁` escape `r ⬝ Λ²Π̂(a) ≠ 0` (then the assembly + the output's own
  nondegeneracy conjuncts). The product route reduces it to a ≢-0 certificate for the
  escape polynomial on the chart; N2's seeds witness it on one habitat instance, and
  the uniform certificate (a canonical symmetric witness seed per chain habitat, or an
  algebraic identity from KT eq. (6.44)) is the genuinely new mathematics — first
  W5 *research* dispatch once L0–L4 are in tree, numerics-first per instance as
  before. *(Lean shape RE-PINNED 2026-07-30: the carried form is the `hK`
  rank-increment implication, not an `escapePoly` ≢-0 statement — see §"W5-L7
  research recon" "Lean decomposition".)*
- **W5-L8** (sub-obligation (ii)): the k = 0 residue (verdict 5; spiked emptiness route).
  **RULED 2026-07-30 (L7c assembly recon): dissolves as a standalone W5 leaf; survives only as
  a flagged sub-item of kernel (K)'s discharge.** L8's consumer was the split-arm rank core's
  Claim-6.11 step (KT p. 684 consumes minimality twice; the spiked emptiness lemma
  `isMinimalKDof_of_isKDof_zero_of_noRigid` would restore it on the `k = 0` branch — never
  built). Under the 2026-07-30 re-shape that step lives entirely inside `hK`'s *discharge*
  (deferred research): nothing in the buildable L7c assembly consumes minimality (`hK` is
  minimality-free by pinned shape), and the rigid-half landing
  `edgeBound_of_noRigid_of_degree_two` demonstrated the fallback — re-derive a minimality
  consumer directly — is viable and landed its tool set. Do NOT build the emptiness lemma
  speculatively: `hK` is deficiency-agnostic, so the (K) research recon must re-pin what (if
  any) minimality restoration its `k = 0` branch wants; the emptiness route stays the
  recommended tool *there*, with the count squeeze on spanning circuits as its one open step
  (unchanged from verdict 5).

Attack order: L0 → L1 → L2 → L3 → L4 (the device spine), then L5; L6/L8 were
parallel combinatorial tracks after L0 (L8 since dissolved into (K)'s discharge — see its
bullet); L7 last (consumes L2–L4, L6).

### Open after this pass (owner)

- ~~L6a-safe-exists, rigid (`k = 0`) half~~ **CLOSED same day** — landed as
  `edgeBound_of_noRigid_of_degree_two` (a direct, minimality-free argument off the degree-2
  vertex, no smoothing/subdivision detour; see the L6a-safe-exists entry above). *Both the
  `k = 0` half and the L6/L7 coupling are RESOLVED this pass (2026-07-30) — see §"W5 leaf
  decomposition" L6a.*
- L7's uniform escape certificate — the research core (W5 dispatch, numerics-first).
- Whether the split arm needs further minimality-free analogues of KT Lemma 4.3
  beyond Claim 6.11's inputs — assess inside the arm build (builder).
- W4's constrained-substrata chart (graded extension, N6 blueprint) and witness
  generality — ~~unchanged from §W4 route, consumes the W5 device (W4 recon)~~
  **decomposed 2026-07-30**: both now live inside kernel (K-c)'s discharge; see
  §"W4 decomposition recon".
- **Contract-arm feasibility propagation** (coordinator addendum on acceptance,
  2026-07-24): the contract arm consumes the IH's generic half at the contracted
  graph `G/E(H)`, so it must either derive `PencilNondegFeasible (G.rigidContract
  H r)` from its own hypotheses or route through the bare half where the conjunct
  is vacuous (contraction can create hub-parallel classes, which ~~kill hub-LI~~
  **do NOT kill hub-LI — corrected 2026-07-24, W5-L5 finding: parallel classes
  (hub or not) are nondegeneracy-feasible; the "vacuous via infeasibility" route
  is unavailable here too, same as the base arm's own open blocker** — the
  mirror of the landed program's nonsimple flows around its
  `Simple`-conditioned half). L6 covers the *split* arm's `G′` only. This
  question is part of the W4 recon's charter (W4 recon), and now shares the
  base arm's open blocker (`notes/Phase39.md` *Blockers*) rather than a
  separate vacuity route. **Update (2026-07-24 L5 blocker recon):** under the
  recommended (b′) repair (§"W5 leaf decomposition" L5's blocker verdict,
  pending user adjudication) the vacuity route RETURNS — a contraction-created
  parallel class makes `G/E(H)` non-simple, so the Simple-conditioned generic
  IH obligation is vacuous there. **RESOLVED 2026-07-30 (W4 decomposition
  recon):** feasibility propagation is NOT derived — the arm *dispatches* on
  the contracted graph's `Simple ∧ Feasible` conditioning; when it fails, the
  generic input to kernel (K-c) is unavailable and the case routes to the
  vertex-removal branch (`hnoGood`). See §"W4 decomposition recon".

### Numerics index (this pass)

| # | experiment | result |
|---|---|---|
| N4 | theta(2,2,2), interiors collinear on the hub-planes' meet line, hubs generic (5 samples + 2 generic + 2 coplanar controls) | 24 = target in all (controls 24) |
| N5 | K3,3, sides on two lines (5 samples + controls) | 30 = target in all (one coplanar control hit a deeper degeneration, 29 — not load-bearing) |
| N6 | spider-K4 coincidence branch (`u,a,b,c` coplanar; 6 samples + 2 generic) | 54 = target in all |

L6a-safe-exists numerics (2026-07-30 recon; exact-ℚ Plücker rigidity-matrix rank + exact partition
deficiency; scripts `scratchpad/{kzero,kzero2,petersen,broad}.py` — session-local, not
preserved; results recorded below; reproduce `habitat/safe/exact/search`):

| # | experiment | result |
|---|---|---|
| L1 | `S(M)` (subdivide every edge) for `M ∈ {K4, prism, K3,3}` — rigid? proper rigid subgraph? | all rigid (def 0, boundary `5\|E\|=6\|V\|`); all carry a proper rigid subgraph (`S(K4)⊃C6`; `S(K3,3)⊃S(K₃,₂)`) |
| L2 | `def(S(H))` for dense `H ≤ K3,3`: `K₂,₃`, `K₃,₂`, `C4`, `K3,3−e`, `K3,3−v` | `S(K₂,₃)=S(K₃,₂)=θ(4,4,4)` rigid (def 0); `S(C4)=C8` def 2; `S(K3,3−e)`, `S(K3,3−v)` rigid |
| L3 | **`S(Petersen)`** (girth-5 cubic, triangle- & `K₂,₃`-free; sharpest evasion candidate) | rigid, corank 6, 2EC, feasible, no adjacent deg-2 pair — **BUT** `S(Petersen−v)` (21 vtx) is a proper rigid subgraph → not a counterexample |
| L4 | broad search: **all** subdivision patterns of `K4/K5/K3,3/prism` (simple+2EC+deg-2, no adj pair) | **0** coordinator-safe counterexamples (every one has a proper rigid subgraph); k=0 sub-case: 0 |
| L5 | reproduced prior all-dangerous route-breaker search (`safe/search.py`) | 0 split-safe route-breakers (PM subdivisions + direct hub-cycles `C_k`, `k≥7`) |

### W5-L7 research recon (2026-07-30): the uniform escape certificate

The phase's research core. Question: is the single-candidate escape `r ⬝ Λ²Π̂(a) ≠ 0`
(candidate `M₁`, KT eq. (6.42)) true pencil-generically across **all** Case-III chain
habitats, and by what argument? Method: exact-ℚ Plücker rigidity-matrix experiments
across ≥ 3 structurally-distinct habitats (scripts `notes/scripts/escape/*.py`; same model
as §R2/N2 — molecular `G²`, hinge extensor `ĉ_u ∧ ĉ_v`, 5 rows/edge = `C_e^⊥`, pencil =
every degree-≥3 body's closed star coplanar), plus a decisive sign-change probe. KT
pp. 690–691 re-verified against the `.refs` copy this pass (see below).

**Setup recap (grounded in KT pp. 690–691, read directly this pass).** `M₁` full rank
⟺ `r ∉ (span C(L))^⊥` for the free line `L ⊂ Π(a)` (KT p. 690), and since `a` is
degree-2 in `G^{ab}_v` the line `L` is *completely* free, so `∪_L C(L)` spans all of
`Λ²Π̂(a)`. Hence **escape `M₁` ⟺ `r ⬝ w ≠ 0` for some `w ∈ Λ²Π̂(a)`**. Structurally
`r ⬝ C(q(ab)) = 0` (r is a combination of the `ab`-rows) and `r ⬝ C(q(ac)) = 0` (KT
(6.44)); `C(q(ab)) = â∧b̂` and `C(q(ac)) = â∧ĉ` span the 2-dim `pencil(a) ⊂ Λ²Π̂(a)`.
Since `Λ²Π̂(a) = ⟨â∧b̂, â∧ĉ, b̂∧ĉ⟩`, the escape collapses to a **single scalar**:
**`M₁` works ⟺ `r ⬝ (b̂ ∧ ĉ) ≠ 0`**, i.e. `r` is not orthogonal to the extensor of the
line joining the two chain-end points `pt(b), pt(c)` (a line *not* through `pt(a)`).
All three facts (`r⊥â∧b̂`, `r⊥â∧ĉ`, `M₁ ⟺ r⬝(b̂∧ĉ)≠0`) verified numerically at every
seed below.

**Numerics N7 — the escape across five chain habitats (exact-ℚ).** Each habitat is a
double-subdivision of a base graph with `m₀ = 2n₀−2` (the tightness `5|E|=6(|V|−1)`
condition for double-subdivision), split at an interior degree-2 vertex adjacent to a
hub — giving `G^{ab}_v` with `5|E'| = 6(|V'|−1)+1` (nullity 1, from the
−1 vertex / −1 edge net of the split; ~~this is a **general Case-III fact**, not
habitat-specific~~ **corrected 2026-07-30, non-constancy recon: general only for
tight habitats** — the true general form is `index(G′) = index(G) + 1` with
`index := 5|E| − 6(|V|−1)`, and the hK class contains `index(G) ≥ 1` habitats
whose `G′` has corank ≥ 2, see §"(K) non-constancy recon" below).
Reproduce: `python3 notes/scripts/escape/run_habitats.py`.

| # | habitat (double-subdiv of …) | chain-end degs (b,c) | `\|V'\|` | rank / nullity | dim S | `M₁` escape `r⬝(b̂∧ĉ)≠0` |
|---|---|---|---|---|---|---|
| H1 | K4 (= N2 reproduce) | (3,3) | 15 | 84 / 1 | 5 | ✓ 5/5 |
| H2 | W4 wheel, **spoke** chain | (4,3) | 20 | 114 / 1 | 5 | ✓ 5/5 |
| H2b | W4 wheel, rim chain | (3,3) | 20 | 114 / 1 | 5 | ✓ 4/4 |
| H3 | W5 wheel, **spoke** chain | (5,3) | 25 | 144 / 1 | 5 | ✓ 4/4 (1 seed nullity-2, not generic — skipped) |
| H4 | K5 − perfect matching | (3,3) | 20 | 114 / 1 | 5 | ✓ 4/4 |
| H5 | prism + diagonal | (4,4) | 25 | 144 / 1 | 5 | ✓ 4/4 |

In every rank-target / nullity-1 seed: KT (6.44) holds, `dim S = 5` (the §R3 shortfall,
now confirmed structural — `3+2+2−1−1`, the two overlaps `â∧b̂ ∈ Λ²Π̂(a)∩pencil(b)`,
`â∧ĉ ∈ Λ²Π̂(a)∩pencil(c)`), and `M₁`, `M₂`, `M₃` all work individually. **0 escape
failures across all habitats and every chain-end degree pair (3,3)/(4,3)/(5,3)/(4,4).**

**Finding 1 — the escape has a genuine in-stratum failure locus; route (b) as a
standalone identity is REFUTED.** Sweeping `a` along the meet line `Π(b)∩Π(c)` (the one
free parameter for `a`, exact-ℚ; `notes/scripts/escape/probe_zero.py`), the escape value
`E(t) = r⬝(b̂∧ĉ)` **changes sign** (seeds 1000 and 3000 both take `+` and `−`), with
rank 84 / nullity 1 holding throughout. Bisection (`notes/scripts/escape/localize_zero.py`) pins a zero at an
interior `t* ≈ −2.5311710127` where both bracket endpoints (width `~10⁻¹²`) are valid
rank-84/nullity-1 pencil realizations — so **`M₁` genuinely fails on a codimension-1
in-stratum locus**. Consequence: no algebraic identity can force `E ≠ 0` (a non-constant
`E` that takes both signs on the connected stratum must vanish); the (6.44) identity
gives only `r ⊥ pencil(a)` (2 conditions), and the escape is a *third, independent*
condition. **Routes (a) and (b) are therefore not alternatives** — the design doc's
"(a) canonical seed OR (b) algebraic identity" framing was optimistic. (b) survives only
as a possible cleaner *expression* for `E` feeding a ≢-0 argument, never as a
self-contained certificate. The escape is genuinely generic and **requires the in-stratum
genericity device** (Chart/Engine/Reseed) — exactly the N2 "failure locus is a proper
closed condition, seeds are literal seeds" picture, now proven (not just asserted) to have
a nonempty failure locus.

**Finding 2 — the KT-faithful target is the disjunction `r ∉ S^⊥`; single-`M₁` is
generic-only (optimism guard).** KT's actual Claim 6.12 asks only that *at least one* of
`M₁/M₂/M₃` be full rank, i.e. `r ∉ S^⊥` where `S = Λ²Π̂(a)+pencil(b)+pencil(c)`
(`dim S = 5`, so `S^⊥` is 1-dim). The all-three-fail locus `r ∈ S^⊥` was **never** hit
(0 / 92 valid configs, incl. a targeted sweep across the `M₁` zero and 8 seeds × 7 `t`;
`notes/scripts/escape/probe_disjunction.py`): where `M₁` fails, `M₂` and `M₃` still work. So the disjunction is
far more robust than any single candidate. **This revises the design doc's single-candidate
reduction:** choosing `M₁` alone is *sound* (M₁ full rank ⟹ target rank) and its escape
*is* generically true, but it is **not** a structural shortcut — `M₁`-alone needs the
genericity device just as much as the disjunction would (the design doc's "L ⊂ Π(a) is
completely free, so `M₁` is the cheapest" is about the *device parametrisation* of the free
line, not about the escape being free of a failure locus). The single-`M₁` polynomial (one
`6×6` minor) is simpler to feed the engine than a three-way disjunction, so it stays the
recommended target — but the note that it "works alone, not narrowly" (N2) is a
*generic-point* statement, not an every-point one.

**Route verdict.** The escape is a genuine genericity statement; the correct and only
viable shape is **route (a) — a ≢-0 certificate for the escape polynomial on the pencil
chart, promoted to generic by the landed device.** The device is *already built to consume
it*: `exists_common_seed_pencilRow_and_polynomials` (`Engine.lean:476`) takes the rank
rows (an LI `pencilRow` subfamily) together with finitely many polynomials each nonzero
*somewhere*, and its own docstring names "W5-L7's rank target *and* its candidate-`M₁`
escape polynomial" as the intended consumer. So the whole L7 rank extension reduces
mechanically to **one ≢-0-somewhere obligation** on the escape polynomial `E` — and *that*
is the genuinely-new mathematics.

**The research kernel (crisp).** Prove, uniformly across all Case-III chain habitats:
> **(K)** The escape polynomial `E` (the `M₁` `6×6`-minor determinant, equivalently
> `r ⬝ (b̂∧ĉ)` as a rational function of the chart seed) is **not identically zero** on
> the pencil chart of `G^{ab}_v` — equivalently, `∃` a chart seed `q` with `E(q) ≠ 0`.

Numerics support (K) strongly (5 habitats, all degree pairs, 0 counterexamples; and the
weaker disjunction target `r ∉ S^⊥` is even more robust). What neither numerics (finite)
nor (6.44) (refuted as an identity) settles is *why (K) holds for every habitat*. The
obstruction is that `E` depends on the **global** redundancy `r` (the `a`-block of the
unique stress of `G^{ab}_v`, supported on the fundamental circuit of the excess edge `ab`,
which need not be local), so a per-instance seed cannot discharge the `∀ G` Lean leaf, and
a uniform symbolic value of `E` at a canonical seed appears to require solving the global
stress uniformly.

**Lean decomposition — the L7 assembly is BUILDABLE NOW with (K) as a bounded hypothesis**
(the same posture L6a-safe-exists's rigid `k=0` half rode under, before its 2026-07-30 route
recon closed it — (K) is the one hypothesis of this shape left standing). L7 discharges
`hsplit` of `pencil_conjecture_of_arms_pair` (`Pair2.lean:1229`):
given `G` loopless, `3 ≤ |V(G)|`, `2EC`, no-proper-rigid, `∃ v, G.degree v = 2`, and the IH
`∀ G', |V'| < |V|, PencilPair K 3 G'`, produce `PencilPair K 3 G`. Buildable leaves:
- **L7a — safe split + IH generic half. LANDED 2026-07-30**
  (`hasGenericPencilRealization_of_splitOff_of_safe`, `Molecule/Pencil/Escape.lean`; safe-vertex
  *existence* stays L6a-safe-exists, not this leaf). Pick a safe vertex `v` (L6a-safe-exists; both
  halves now LANDED), form `G' = G.splitOff v a b e₀`,
  and from the IH extract `HasGenericPencilRealization K 3 G'` via the landed L6 chain:
  `PencilNondegFeasible K G` (the `PencilPair` generic-conjunct antecedent) →
  `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` →
  `ncard_closedHubNbhd_splitOff_le_three_of_safe` (L6a-transfer) + `splitOff_triangleFree_of_noRigid`
  (L6d) → `pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_of_triangleFree` (L6b,
  `Steer.lean:1344`) → IH generic half + `splitOff_simple_of_noRigid_of_card` (L6c). This
  leaf is combinatorial glue, no new math.
- **L7b — the rank-to-generic steering assembly. RE-PINNED 2026-07-30** (L7b-shape route recon,
  fired after the `escapePoly` build dispatch returned BLOCKED). The original pin here — `hEsc :
  ∃ q, MvPolynomial.eval q (escapePoly hubSel G a b) ≠ 0` with `escapePoly` the `M₁` `6×6`-minor
  as an `MvPolynomial`, sized "L3-style, buildable" — is **refuted**: KT eq. (6.42)'s second
  block-row is the *global* stress `r = Σ_j λ_j r_j` (left null vector of the entire rigidity
  matrix of `G′`), so a faithful `escapePoly` needs a corank-1-null-vector-by-cofactors gadget
  that does not exist in tree (multi-commit new infra), and any polynomial formula must fix a
  maximal nonsingular submatrix whose nonsingularity is itself seed-dependent — the column choice
  leaks into the pinned statement ("chosen minor ≠ 0 AND `E ≠ 0`"). **And no polynomial is
  needed**: the engine's rank slot is an LI witness —
  `exists_common_seed_pencilRow_and_polynomials` (`Engine.lean:476`) takes `hLI` directly and
  *internally* polynomializes it (`exists_polynomial_ne_zero_of_linearIndependent_pencilRow`), so
  an ∃-LI-witness escape is already, by the landed engine, equivalent to a maximal-minor-≢-0
  statement without ever defining the minor. Re-pinned L7b (**split-data-free** — `v`, `a`, `b`,
  `e₀`, `hG′`, `hsafe` all drop out; a reusable "L6b + rank" headline; home
  `Pencil/Escape.lean`; ONE commit, ~300–450 lines — every call a landed pattern: the v-f-6 rank
  thread (`Steer.lean:997ff`) with `G` for `G.induce V₁`, the L6b-i WF body (`Steer.lean:1271`),
  the `Witness.lean:1570/1664` somewhere-producers at an arbitrary correct selector, the pinch
  (`Steer.lean:693`)):
  ```lean
  theorem hasGenericPencilRealization_of_independent_pencilRow_target
      [Inhabited α] [Finite α] [Finite β] [Infinite K] {G : Graph α β} [G.Simple]
      (hGne : V(G).Nonempty)
      (hcard : ∀ v, (G.closedHubNbhd v).ncard ≤ 3)
      (htf : ∀ e₁ e₂ e₃ x y z, x ≠ y → y ≠ z → x ≠ z →
        G.IsLink e₁ x y → G.IsLink e₂ y z → G.IsLink e₃ z x → False)
      (hEsc : ∃ (hubSel : α → Fin 3 → Option α) (q : α × Fin 4 × Fin 4 → K)
          (s : Set (β × Set.powersetCard (Fin 4) 2 × Set.powersetCard (Fin 4) 2)),
        (∀ w, IsFin3SelectorOf (G.closedHubNbhd w) (hubSel w)) ∧
        (∀ i ∈ s, (i : β × _ × _).1 ∈ E(G)) ∧
        ((Nat.card s : ℤ) = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3) ∧
        LinearIndependent K (fun i : s => pencilRow hubSel G.endsOf q (i : β × _ × _))) :
      HasGenericPencilRealization K 3 G
  ```
  **Signature corrected 2026-07-30** (`[Nonempty α]` → `[Inhabited α]`, coordinator-adjudicated):
  `hEsc`'s own *type* reads `G.endsOf`, and `Graph.endsOf` needs `[Inhabited α]` for its off-`E(G)`
  junk value — a statement-level occurrence no tactic-local `Classical.inhabited_of_nonempty` can
  reach, so the route recon's `[Nonempty α]` pin failed to elaborate (builder-caught, BLOCKED,
  compile-verified fix). `[Inhabited α]` subsumes `[Nonempty α]` for existence purposes; the L7c
  call site has concrete vertices (`v`/`a`/`b`) in hand, so this costs nothing downstream. **The
  `hK` pin below has the identical `G.endsOf` shape and needs the same correction** — flagged
  there for the L7c builder.

  Route: destructure `hEsc`; `P` := the per-body + adjacent-pair point conditions at `hEsc`'s own
  `hubSel` (`exists_coord_linearIndepOn_pencilChartPoint_perBody`/`_adjacentPair`, each converted
  per-condition by `exists_polynomial_ne_zero_of_linearIndependent_pencilChartPoint`); one
  `exists_common_seed_pencilRow_and_polynomials` call; reconstruct the standing WF conjuncts +
  the `fillNbr` re-choice + read off the realization (the L6b-i body); pinch the rank at the
  common seed and transport to the re-chosen seed by `pencilChartFramework_congr` (the v-f-6
  thread). In the L7c assembly the antecedents come free: `hcard` from `hfeas`
  (`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`), `htf` from `hnoRigid` +
  `triangle_isProperRigidSubgraph` (`|V| ≥ 4`). The bare `HasPencilRealization K 3 G` half is the
  forgetful map *where the generic antecedents hold* — see residue (ii) below.
  → *Forward pointer (2026-09-16):* the call site uses nothing of `hEsc` beyond this conversion, so `hK` may conclude `HasGenericPencilRealization K 3 G` directly — § *R2 recon* (d) below.
- **Kernel (K) as carried: `hK`, realization-input + extension-shaped** (re-pinned 2026-07-30).
  The recon **rejected** carrying the bare full-family form ((K)-full, no input): given
  feasibility it is equivalent to the generic half of the conjecture itself at `G` — the
  induction would carry its own conclusion schema, and L7a plus the whole L6 chain become dead
  code. The input must be the realization-level `HasGenericPencilRealization K 3 (G.splitOff v a
  b e₀)` — exactly L7a's landed output — NOT a row-LI-at-a-seed input, which would force a
  chart/selector choice into the statement and hit the G/G′ selector mismatch
  (`closedHubNbhd_G(a) = closedHubNbhd_{G′}(a) \ {b}` and symmetrically at `b`, from `¬Adj_G a b`
  (triangle-free habitat); a G′-correct `IsFin3SelectorOf` at `b` *must* select `a` when `a` is a
  hub, and is then G-incorrect). Carried form — the L7c hsplit assembly's sole remaining
  `have`-hyp slot (the rigid `k=0` half closed 2026-07-30); antecedent discipline: (K) carries
  every hypothesis the assembly has at the call site:
  ```lean
  hK : ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
    G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
    G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
    (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
    HasGenericPencilRealization K 3 (G.splitOff v a b e₀) →
    ∃ hubSel q s, (∀ w, IsFin3SelectorOf (G.closedHubNbhd w) (hubSel w)) ∧
      (∀ i ∈ s, (i : β × _ × _).1 ∈ E(G)) ∧
      ((Nat.card s : ℤ) = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3) ∧
      LinearIndependent K (fun i : s => pencilRow hubSel G.endsOf q (i : β × _ × _))
  ```
  **Same `[Inhabited α]` correction applies here (flagged 2026-07-30, not yet built):** `hK`'s
  conclusion has the identical `pencilRow … G.endsOf …` shape as `hEsc` above, so whatever
  signature carries `hK` (the L7c hsplit assembly) needs `[Inhabited α]` in scope — cheap there,
  since the assembly already has the concrete vertex `v` in hand (`⟨v⟩ : Inhabited α`).

  This is **KT Claim 6.12 at the rank-increment (consequence) level** — KT p. 690's disjunction
  ("one of `M₁/M₂/M₃` nonsingular") implies it directly; the blueprint node, when written, states
  the increment form with a remark naming KT's sharper disjunction and the `M₁` route as the
  intended proof, and notes the engine-equivalence to a minor-≢-0 statement. **Claim612-style
  opaque functionals** (`case_III_claim612_gen`, `Molecular/RigidityMatrix/Claim612.lean:1339`)
  are the *discharge's* tool (the corank-1 stress of a concrete matrix at a fixed seed needs no
  polynomial gadget), not a carried shape — Finding 1's in-stratum failure locus makes any
  ∀-realization opaque-`r` escape hypothesis false, and the ∃-form collapses into `hK`. Both
  prior attack routes factor through `hK`'s discharge without loss (route 1's `escapePoly` infra
  can still be built *inside* the discharge if that attack is chosen; route 2's opaque-`r`
  fixed-seed `M₁` linear algebra is how the discharge should do the block computation).
  *(Route 1 has since been closed NO-GO — see §"(K) route-1 gate" below.)*
  → *Forward pointer (2026-09-16):* checklist item 5 restates this pin with the induction hypothesis ahead of the antecedent (S14(v)) and, per § *R2 recon* (d), with the conclusion weakened to `HasGenericPencilRealization K 3 G`; the pin above is history, not the live statement.

**Not-buildable-now inventory (REVISED 2026-07-30, L7c assembly recon):** TWO carried kernels,
not one — kernel **(K)** (the `hK` implication above) and the bare-half kernel **(K-bare)**
(`hbareSplit`, residue (ii) below, settled this pass: NOT buildable without new mathematics).
L7a and L7b are both LANDED (`Escape.lean`); the L7c hsplit assembly carries `hK` + `hbareSplit`
and is otherwise decomposed into buildable leaves (the "L7c decomposition" block below).
Recorded corrections + tracked residues from the 2026-07-30 L7b-shape route recon:

- **Bookkeeping correction to the earlier "+6 new rows" prose.** The `+6` is the increment over
  the *full* `G′`-row space (which includes the `e₀ = ab` block — not a subfamily of `G`'s rows,
  `e₀ ∉ E(G)`). Against the shared `G−v` rows the two new edges `eₐ`, `e_b` must contribute
  **10** (H1 habitat numbers: common rows 80 and independent — the unique dependency needs the
  `e₀`-block — G-target 90). And `splitOff_deficiency_le/ge` (`SplitOffDeficiency.lean:62/197`)
  pin `def(G′) ∈ {def(G), def(G)−1}`, so the increment over `G′` is 6 *or* 5 by branch. The
  refuted `escapePoly` pin silently baked in one branch and one bookkeeping reading; `hK`'s
  ∃-LI form is branch- and bookkeeping-agnostic (all of it discharge-internal). `hK` is also
  safely vacuous exactly where unusable: a ≥ 4-member `closedHubNbhd` in `G` transfers into `G′`
  (the `G′` sets at `a`/`b` are supersets, elsewhere equal off `v`), killing the
  `HasGenericPencilRealization G′` antecedent.
- **The G′-chart → G-chart re-seed moves out of L7b entirely, into (K)'s discharge.** There the
  landed bricks apply (`exists_pencilSeed_of_nondeg`, `Reseed.lean:65`;
  `exists_independent_pencilRow_subfamily_at_toCoord_of_reseed`, `Steer.lean:813` — its `hubSel`
  is a free variable, only the point-reproduction `hpt` matters), modulo one genuinely new
  **split re-seed** sub-leaf: reproduce the `G′`-realization's points on a G-correct chart. At
  `a`/`b` the G-selector selects a *subset* of the realization's orthogonality set, so the freed
  slot lowers the `cross₃` arity and the landed arity-≤ 2 exact-hit lemmas get easier, not
  harder. This is the recon's single riskiest assumption (no landed instance); if it is harder
  than expected only the discharge's effort estimate moves — `hK` itself stays well-posed.
- **Residue (i) — small `|V|`: PINNED 2026-07-30 (L7c assembly recon) as leaves L7c-3/L7c-4
  below.** `hsplit` supplies `3 ≤ |V|`; L7a and the `htf` derivation need `5 ≤` / `4 ≤`. The
  `|V| ∈ {3,4}` habitat is exactly the spanning `C₃`, `C₄` (identification grounded below) — and
  **`htf` is false at `C₃`**, so the L6b feasibility route fails there; both are direct-witness
  leaves with a fully landed rank thread (`theorem_55_cycle` + bridge B1), see the pins.
- **Residue (ii) — the bare half off-feasibility: SETTLED 2026-07-30 (L7c assembly recon) —
  NOT buildable without new mathematics; a second carried kernel (K-bare), pending user
  adjudication.** `PencilPair`'s bare conjunct (`HasPencilRealization`, rank target included,
  `Statement.lean:103`) is owed *unconditionally*, and the habitat does NOT force feasibility
  (the 19-vertex theta / 17-vertex gadget of the L6a arc: 2EC + no-proper-rigid + simple +
  degree-2-carrying with a 4-member `closedHubNbhd`). Grounded findings (all against landed
  source, this recon):
  → *Forward pointer (2026-09-16):* the pinned form below is **superseded** — § *Kernel restatement (2026-09-16)* carries the landed one (the induction hypothesis added per S14(v), and the motive moved to `HasDistinctPencilRealization` on both sides by the user's (α) decision on § *R2 recon* (b)). The findings below stand as written.
  1. **The panel precedent structurally cannot cover it.** The landed program's split arm
     produces its bare conjunct ONLY as M4-forgetful ∘ generic — the `hsplitZero` arm of
     `theorem_55_minimalKDof_k_all_k` (`Theorem55.lean:2499`): G0
     (`simple_of_isMinimalKDof_of_noRigid`) discharges the pair's *only* conditioning
     (simplicity), then `hforget_k`. No bare split-extension lemma exists anywhere in the tree
     (W3-L7 `pencil_conjecture_of_arms` also takes `hsplit` as a hypothesis at the bare motive;
     the loop/base/cut bare halves are elementary and split-free). The pencil pair's *second*
     conditioning layer (feasibility) is exactly what the habitat does not force — a genuinely
     new obligation with **no KT analogue** (KT Thm 5.5 conditions on simplicity alone, which
     its split habitat supplies).
  2. **Infeasibility propagates to `G′`, so the generic machinery is dead on both sides.** In
     the habitat (`htf` on `G` from `hnoRigid` + `triangle_isProperRigidSubgraph`, `4 ≤ |V|`),
     `¬PencilNondegFeasible K G` forces some `≥ 4`-member `closedHubNbhd` (contrapositive of the
     L6b headline); the witness body is `≠ v` and `v`-free (a deg-2 `v` is no hub), and
     `splitOff` preserves all degrees off `v` (hub set unchanged, the sole new adjacency `ab`),
     so the same witness makes `G′` infeasible
     (`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`, contrapositive). Hence the
     IH's generic conjunct is vacuous at `G′` AND `hK`'s realization antecedent is
     unsatisfiable — only the IH's *bare* `HasPencilRealization K 3 G′` survives as input.
  3. **The extension is Case-III-increment-strength; elementary dodges fail.** Against the
     shared `G−v` rows the two new 5-row blocks must contribute in full (the "+10" bookkeeping
     correction above) — exactly what the escape certifies, but now from a possibly *degenerate*
     `G′`-realization (KT's rank/nullity-1 stress structure unavailable). The
     delete-instead-of-split dodge (bare IH at `G − v`, re-add `v`; the two fresh blocks' v-parts
     give `+6`) is FALSE in general: `def(G−v)` can exceed `def(G)` (`C₅ → P₄`: `0 → 3`) — which
     is exactly why KT splits off rather than deletes. And the chart device cannot express a
     4-member hub-neighbourhood incidence (`cross₃` takes three), so no landed in-stratum
     genericity machinery applies at the infeasible `G` either.
  4. **Evidence gap (flag).** All escape numerics (N2/N7) sampled *nondegenerate* pencil-generic
     seeds; no experiment yet probes the bare rank target at an infeasible habitat graph, or
     extension from a degenerate target-rank `G′`-seed — (K-bare) is *less* evidenced than (K).
  Pinned carried form (antecedent discipline as `hK` — everything the assembly has at the call
  site, including `¬Feasible`, whose forced `≥ 4`-hub-neighbourhood structure the discharge may
  exploit; note the implication may *ignore* the given `G′`-witness, so this is the
  weakest-precondition shape — its truth follows from the bare conjecture at `G` even if naive
  extension fails):
  ```lean
  hbareSplit : ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
    G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
    G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
    (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
    ¬ PencilNondegFeasible K G →
    HasPencilRealization K 3 (G.splitOff v a b e₀) →
    HasPencilRealization K 3 G
  ```
  The feasible case never consults `hbareSplit` (it rides forgetful ∘ generic) and the
  infeasible case never consults `hK` — the two carried kernels partition cleanly by
  feasibility. **User adjudication (2026-07-30, "Numerics gate first"): run the numerics-first
  (K-bare) probe before deciding among carry/motive-change/research** — settled by the probe
  below, which returned SUPPORTED.

  **(K-bare) numerics gate PASSED 2026-07-30** (scripts
  `notes/scripts/kbare/{kbare_common,gate1,gate2,stress_extra}.py`; independent of the (K) escape
  probes, per residue (ii)'s own numerics-first plan above). Both planned gates SUPPORTED, with
  *certified* (not sampled-only) bare-target attainment at every infeasible gadget tried:
  `theta(6,6,6)` + center hub `105/105` target, its safe split `100/100`, `spider(5,5,5)` `90/90`
  (`= 5|E|`, full row independence), a 17-vertex gadget `95/95`, and a `theta`-family sweep
  `120/110/115` — and extension from a *forced-degenerate* seed works in **both** deficiency
  branches (`splitOff_deficiency_le/ge`'s `def(G′) ∈ {def(G), def(G)−1}` dichotomy). One
  discharge-level caveat recorded: in the def-*equal* branch the re-inserted point must avoid
  the deleted hinge's line (an in-stratum genericity side condition the eventual discharge needs
  to track — generic placement works from every seed tried). This fills the evidence-gap flagged
  at item 4 above (the 2026-07-23 rank tests (R2) sampled zero infeasible-*habitat* graphs);
  (K-bare) is now evidenced at parity with (K). *(Scope-corrected by the extension-route recon
  below, same day: every gadget of this gate is count-INDEPENDENT — corank 0 at `G`'s target,
  ≤ 1 at `G′`'s — so the gate never sampled the stressed stratum; the dependent (corank-2)
  stratum is nonempty inside the (K-bare) habitat and was then probed there too (`danger.py`),
  same qualitative picture — see §"(K-bare) extension-route recon".)* **Consequence, per the user's same-day
  "Numerics gate first" adjudication and post-gate "Continue: full L7c" confirmation: route (a)
  — carry `hbareSplit` as pinned — is GO.** L7c-5/6 may proceed carrying it exactly as pinned
  above; the (K-bare) *research* (closing `hbareSplit` itself, as opposed to carrying it) is not
  commissioned by this gate and stays open alongside (K)'s own research (routes 1–2 below).
- **Residue (iii) — non-simple bare half: PINNED 2026-07-30 as leaf L7c-1 below.** `¬Simple`
  habitat `G` is excluded by `hnoRigid` (a parallel pair is proper rigid at `|V| ≥ 3`); the
  externalization IS needed (the assembly needs `G.Simple` for L7b's instance argument and the
  feasible-case forgetful route, not just as the generic conjunct's antecedent), and it is a
  mechanical extraction: `simple_of_isMinimalKDof_of_noRigid` (`ReducibleVertex.lean:698`) uses
  its minimality hypothesis ONLY through `loopless_of_isMinimalKDof` (verified against the body
  this recon) — replace it with a `[G.Loopless]` instance.
- **Residue (iv) — fresh-`e₀` plumbing: CLOSED 2026-07-30.** The producer takes `hfresh : ∃ e₀,
  e₀ ∉ E(G)` exactly as the panel Case-III producer does (`case_III_realization_all_k`), and the
  successor wrapper threads a `∀`-form supply hypothesis exactly as the panel spine's `hfresh`
  carry. The follow-up counting discharge landed the same day:
  `freshEdgeSupply_of_card_lt_of_noRigid_of_degree_two` (`Escape.lean`) proves the `∀`-form supply
  from `bodyBarDim 3 * (|α| − 1) < |β|`, following `Graph.freshEdgeSupply_of_card_lt`'s skeleton
  (`Theorem55.lean:2858`) with `edgeBound_of_noRigid_of_degree_two` in place of the minimality edge
  bound; `pencil_conjecture_of_hcontract_hK_hbareSplit_of_card` is the consumer-facing headline.

**The L7c hsplit assembly — settled decomposition (2026-07-30 assembly recon).** Ordered
buildable leaves; every named call is landed unless flagged. `[Inhabited α]` enters at
L7c-5/L7c-6 only — their *statements* carry `hK`, whose type reads `pencilRow … G.endsOf …`
(the flagged correction above); L7c-1…4 need none of it.

- **L7c-1 — ALREADY DISCHARGED, no new Lean (caught by the 2026-07-30 build dispatch).**
  externalized habitat simplicity (residue (iii)) was pinned as a new `simple_of_noRigid`
  (`[G.Loopless]` instance, `[DecidableEq β]`, verbatim body of `simple_of_isMinimalKDof_of_
  noRigid` with `loopless_of_isMinimalKDof hG` replaced). The build dispatch diffed this pin
  against `simple_of_loopless_of_noRigid` (`ReducibleVertex.lean:767`, **W3-L2a, landed
  2026-07-24 — minted for exactly this arm**, its own docstring says so: "the split arm's
  habitat `G` is already provably simple … minimality-free, minted for this arm") and found the
  two bodies **byte-identical** (only the `Loopless` argument's binder — instance vs. explicit —
  and the vestigial `[DecidableEq β]`, both artifacts of mechanically copying
  `simple_of_isMinimalKDof_of_noRigid`'s typeclass list rather than genuine proof needs, differ).
  `simple_of_loopless_of_noRigid`'s own `hloop : G.Loopless` explicit binder is in fact the
  *better* fit for L7c-5's pinned signature (which also carries `hloop` explicit, not an
  instance) — no instance-conversion dance needed at the call site: `simple_of_loopless_of_
  noRigid (n := 3) hD hV hloop hnoRigid`. **No `simple_of_noRigid` lands; L7c-1 is closed by
  reuse.**
- **L7c-2 LANDED 2026-07-30** (`ForestSurgery/Reduction.lean`,
  `exists_splitOff_data_of_degree_eq_two_of_twoEdgeConnected`) — the 2EC-sourced split-data
  extractor. **Plan-pointer correction (caught this recon):** the L6a-transfer entry's "`hab`
  free at the L7 call site via `exists_splitOff_data_of_degree_eq_two`" does not hold as-is —
  that lemma (`ForestSurgery/Reduction.lean:326`) requires `hG0 : G.IsKDof n 0`, which the (b′)
  habitat lacks. Its ONLY use of `hG0` is the crossing bound `two_le_crossingEdges_of_isKDof_
  zero`; re-sourced from the habitat's own `h2ec : G.TwoEdgeConnected` at the singleton cut `{v}`
  (the same 2EC-re-sourcing move as the landed `exists_adjacent_degree_two_pair_of_edgeBound`):
  mechanical copy of the original body with the crossing-edges step replaced by
  `h2ec {v} ⟨v, Set.mem_singleton v⟩ hssub` + `cutEdges_eq_crossingEdges_cutLabeling` +
  `crossingEdges_cutLabeling_singleton_subset`. Landed verbatim to the pin (no `n` parameter at
  all — the statement is purely graph-theoretic). Home `ForestSurgery/Reduction.lean` beside
  the original. Gates + axioms clean (`propext`/`Classical.choice`/`Quot.sound`; full
  `lake build` + `lake lint` both clean).
- **L7c-3 LANDED 2026-07-30** (`Molecule/Pencil/Base.lean`, new file) — the `C₃` base leaf
  (residue (i)):
  ```lean
  theorem pencilPair_of_habitat_ncard_eq_three [Finite α] [Finite β] {G : Graph α β}
      (hloop : G.Loopless) (hV : V(G).ncard = 3) (h2ec : G.TwoEdgeConnected)
      (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) : PencilPair K 3 G
  ```
  Identification: Simple (L7c-1) + `|V| = 3` caps every degree at `2`; 2EC forces degree `≥ 2`
  (`two_le_degree_of_twoEdgeConnected`) ⟹ 2-regular ⟹ the spanning `C₃`. Landed via a direct
  contradiction argument (no third neighbour exists to absorb a second edge at any vertex),
  slightly leaner than a full edge/degree classification. Witness (direct, caliber
  `exists_isNondegPencilRealization_parallel_pair`): three of the four `K⁴` standard basis
  vectors as points; hinges = the three side-line wedges; all three panels =
  the triangle's plane (the R1 collapse — two distinct lines through a point span their plane),
  so `normal` is constant (the fourth basis vector); hub-free (`PencilHub` needs degree `≥ 3`)
  makes conjunct 3 trivial and conjunct 4 = the 3-point LI (a sub-family of the basis). Rank: the
  three side-line extensors are LI — proved via a new reusable "join-detector" technique
  (FRICTION [idiom], join each wedge with the complementary unused basis pair; every other wedge
  then repeats a vector against that complement and vanishes) rather than a hand-rolled
  exterior-power coordinate readout — ⟹ `theorem_55_cycle` at `m = 3` ⟹ bridge B1
  (`isInfinitesimallyRigidOn_vertexSet_iff_finrank_span_rigidityRows`, the base arm's own
  single-edge rank thread, `Pencil/Pair.lean:1252ff`) ⟹ rank `= 6(|V|−1)`, which is the target
  since `def = 0` (`isKDof_zero_of_cycle`). Bare half = `hasPencilRealization_of_generic`.
- **L7c-4 LANDED 2026-07-30** (`Molecule/Pencil/Base.lean`,
  `pencilPair_of_habitat_ncard_eq_four`, matching the pinned signature below verbatim) — the `C₄`
  base leaf, same template at `m = 4`. **Not the same proof as L7c-3, on inspection (2026-07-30
  build dispatch):** `C₃`'s witness rides a degeneracy
  specific to *three* points always being coplanar (a shared constant panel normal); at `C₄` no
  such collapse is forced, so each vertex needs its *own* panel normal (the "opposite" basis
  vector, index `i + 2`, simultaneously orthogonal to its own point and both neighbours' — still
  an explicit standard-basis construction, not a generic/numerics route), and the degree bound
  additionally needs the triangle-freeness exclusion below (not just Simple + 2EC). The
  join-detector technique for the wedge-family independence (now landed at L7c-3, FRICTION
  [idiom]) generalizes directly to the 4-term case.
  ```lean
  theorem pencilPair_of_habitat_ncard_eq_four [Finite α] [Finite β] {G : Graph α β}
      (hloop : G.Loopless) (hV : V(G).ncard = 4) (h2ec : G.TwoEdgeConnected)
      (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) : PencilPair K 3 G
  ```
  Identification: triangle-free (`triangle_isProperRigidSubgraph` at `4 ≤ |V|`), so a degree-3
  vertex is impossible (its three neighbours exhaust `V`, and any second edge at a neighbour
  closes a triangle) ⟹ 2-regular ⟹ the spanning `C₄`. Witness: four generic points, side-line
  hinges, per-vertex panel = the span of its two adjacent sides (no global collapse at `C₄`);
  four LI side extensors in the 6-dim `Λ²K⁴` ⟹ `theorem_55_cycle` (`m = 4`) ⟹ B1 ⟹ target
  (`def = 0` again by `isKDof_zero_of_cycle`).
- **L7c-5 (S2, buildable now GIVEN the (K-bare) adjudication)** — the `5 ≤ |V|` hsplit producer,
  carrying the two kernels:
  ```lean
  theorem pencilPair_of_splitOff_of_habitat [Inhabited α] [Finite α] [Finite β] [DecidableEq β]
      [Infinite K] {G : Graph α β}
      (hloop : G.Loopless) (hV : 5 ≤ V(G).ncard) (h2ec : G.TwoEdgeConnected)
      (hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3)
      (hdeg2 : ∃ v ∈ V(G), G.degree v = 2)
      (hfresh : ∃ e₀ : β, e₀ ∉ E(G))
      (hK : <the pinned hK above, [Inhabited α] in scope>)
      (hbareSplit : <the pinned (K-bare) form above>)
      (hIH : ∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard →
        PencilPair K 3 G') : PencilPair K 3 G
  ```
  Route: Simple := L7c-1; safe pair `(v, a₀)` (both degree 2, adjacent) :=
  `exists_adjacent_degree_two_pair_of_noRigid_of_degree_two`; split data at `v` := L7c-2 (`b₀`
  from `3 ≤ |V|`); align: the `v`–`a₀` edge is `eₐ` or `e_b` by the extractor's closure clause,
  and its far endpoint is `a₀` by link-uniqueness (loopless makes `a₀ ≠ v`), so wlog `a = a₀`
  and `hsafe := Or.inl` (degree-2 `a₀` is no hub). Then `by_cases hfeas : PencilNondegFeasible
  K G`: **feasible** — L7a ⟹ `G′`-generic; instantiate `hK` (its output IS L7b's `hEsc`, shapes
  verified identical); `hcard` on all of `α` from `hfeas` + the landed `≤ 3` producer with L7a's
  own off-`V(G)` empty-set plumbing (`Escape.lean:87–96`); `htf` on `G` inline from `hnoRigid` +
  `triangle_isProperRigidSubgraph` (`4 ≤ |V|`); L7b ⟹ `HasGenericPencilRealization K 3 G`; pair
  = `⟨fun _ _ => hgen, hasPencilRealization_of_generic hgen⟩`. **Infeasible** — generic conjunct
  `fun _ hf => absurd hf hfeas`; bare = `hbareSplit` instantiated at `(hIH G′ …).2`.
- **L7c-6 (S1, buildable now GIVEN L7c-1…5)** — the successor wrapper (the
  `pencil_conjecture_of_arms_pair` successor): discharges the `hsplit` slot by the
  `|V| ∈ {3, 4}` vs `≥ 5` dispatch (L7c-3/L7c-4/L7c-5), taking `hcontract`, the ∀-form `hK`,
  `hbareSplit`, and a `∀`-form fresh-edge supply (`hfresh : ∀ G' : Graph α β, G'.Loopless →
  (∀ H, ¬ H.IsProperRigidSubgraph G' 3) → (∃ v ∈ V(G'), G'.degree v = 2) → 3 ≤ V(G').ncard →
  ∃ e₀, e₀ ∉ E(G')` — the exact antecedents the counting discharge needs) as hypotheses, with
  `[Inhabited α]` (subsuming the current `[Nonempty α]`). The supply's counting discharge
  (residue (iv) route) is a follow-up S1, not part of this commit — CLOSED same day, see
  residue (iv) above.

**Remaining-open after L7c (the `hsplit` bookkeeping, Q4 of the assembly recon).** Once
L7c-1…6 land, `hsplit` is discharged and the successor carries exactly: `hcontract` (W4),
`hK` ((K) — research, routes 1–2 below), `hbareSplit` ((K-bare) — user adjudication above,
then research), and `hfresh` (mechanical counting, S1 — CLOSED same day, see residue (iv)
above). L8 is DISSOLVED as a standalone leaf (see its ruling in §"W5 leaf decomposition"). The
earlier expectation "L7c carries `hK` alone" is thereby revised: `hK` alone covers only the
feasible branch.

**Route options for kernel (K) — user adjudication.** Numerics-first per instance
(the pinned method) *validates* (K) but cannot *close* the `∀ G` Lean leaf. Three routes:

1. **Localization / reduction to a local model** (recommended to attempt first;
   effort: medium-high, 1 research recon + 3–6 build leaves *if* it holds). Prove (K) by
   showing that at a *generic* seed the escape `E` depends only on a bounded neighbourhood
   of the chain `b–v–a–c` — degenerate the far graph (a "coning"/specialisation seed, à la
   KT's own Claim-6.4 specialisation `Π₁(v):=Π₂(v*)`) so the stress localises and `E`
   reduces to a computable local bracket, manifestly nonzero at a canonical local seed.
   *Risk:* the stress is supported on the (possibly global) fundamental circuit of `ab`;
   localisation needs a "generic-seed stress-localisation" lemma that is itself unproven.
   Next step: a numerical test of whether `E`'s (non)vanishing is local (fix identical
   local chain data across two different global habitats, compare) before committing.
   **Gate FIRED 2026-07-30 — locality REFUTED, route 1 is NO-GO** (the risk confirmed at
   its worst: the stress is supported on *every* edge, and the escape's zero locus moves
   with the far graph at identical local data); see §"(K) route-1 gate" below.

2. **Reuse the landed panel-case span machinery** (effort: medium, 2–4 leaves *if*
   applicable). The panel-case Claim 6.12 (four-point span = 6) is formalised as
   `exists_complementIso_ne_zero_of_homogeneousIncidence` (+`_gen`, `RigidityMatrix/Claim612.lean`).
   The pencil case shrinks the span to 5 but the *escape* only needs `r ∉ Λ²Π̂(a)^⊥`
   (weaker than span-6). Investigate whether a pencil-restricted variant of that landed
   argument certifies `r` avoids the 3-dim `Λ²Π̂(a)^⊥` — i.e. whether the pinned-pencil
   span computation can be run through the same `complementIso` non-vanishing device.
   *Risk:* the four-point argument's independence input (Lemma 2.1) is exactly what the
   pencil pinning breaks (dim 5 < 6), so a genuinely new non-vanishing input is needed.
   **Assessed 2026-07-30 (route-1 gate recon) — risk CONFIRMED against the landed body;
   partial reuse survives**: the span-side computation reduces the disjunction escape to a
   single proportionality `r ∥ w` with `w` the locally-computable generator of the 1-dim
   `S^⊥`, yielding the *variability-lever* reduction of (K) to stress non-constancy —
   see §"(K) route-1 gate" below.

3. **Carry (K) as a project-level `have`-hypothesis indefinitely** (effort: 0 now; defers
   the research). **ADJUDICATED 2026-07-30 (session check-in) and re-shaped same day by the
   L7b route recon:** land L7a (LANDED) + the re-pinned L7b + the L7c assembly with `hK`
   explicit — the same posture L6a-safe-exists's rigid `k=0` half rode under before its
   route recon closed it (this pass, same session). This completes the *entire* pencil
   reduction modulo the single remaining named hypothesis (K) (plus the L7c residues
   (i)–(iv) above, all tracked), turning PENCIL into "conditional on one crisp
   `∃`-statement, with decisive exact-ℚ evidence and 0 counterexamples". Legitimate as a
   milestone; the conjecture is then *proven modulo (K)*, and (K) can be attacked
   (routes 1–2, both factoring through `hK`'s discharge) or adjudicated later.

**Recommendation** (route 3 adjudicated; `escapePoly` deleted by the 2026-07-30 re-pin; L7b
LANDED; L7c decomposed by the 2026-07-30 assembly recon — the block above is canonical). Build
L7c-1 + L7c-2 (one S1 plumbing commit), then L7c-3/L7c-4 (the base leaves), then — once the
(K-bare) adjudication returns — L7c-5 and L7c-6. *(All of the above landed 2026-07-30.)* The
route-1 (localisation) research recon FIRED 2026-07-30 and its local-vs-global gate **refuted
locality — route 1 is closed NO-GO**; the surviving (K) attack is the variability-lever
reduction through route 2's span-side reuse (§"(K) route-1 gate" below), whose open core —
uniform stress non-constancy — is the recommended object of the next (K) recon. The (K-bare)
research recon (numerics-first, residue (ii) above) can run independently. Do **not** guess
that (K) is provable by (6.44) — that is refuted; do **not** re-attempt route-1 localisation.

### (K) route-1 gate (2026-07-30): the local-vs-global test — locality REFUTED, NO-GO

Commissioned per route 1's own pinned first gate above ("a numerical test of whether `E`'s
(non)vanishing is local … before committing"). Question: at a generic seed, does the escape
`E = r ⬝ (b̂∧ĉ)` depend only on a bounded neighbourhood of the chain `b–v–a–c`, so that
degenerating/coning the far graph localises the stress? Method: exact-ℚ, same model as N7
(scripts `notes/scripts/escape/localtest.py` + `localtest_zeros.py`; reproduce
`python3 notes/scripts/escape/localtest_zeros.py`). Every reported configuration validated rank = target,
nullity 1, (6.44), `r ⊥ â∧b̂`, `r ⊥ â∧ĉ`, `r ≠ 0`.

**Setup (N8).** Fix one **radius-1 local block**, identical rationals across all runs:
`pt(b)`, `Π(b)`, `pt(c)`, `Π(c)`, the two non-`a` in-plane neighbours of each of `b` and `c`,
and `pt(a)(t) = p₀ + t·dir` on the meet line `Π(b) ∩ Π(c)`. Vary ONLY the far graph:
within-habitat far resampling (H1 = dbl-subdiv K4, far seeds 1–3) and cross-habitat
(H4 = dbl-subdiv (K5 − matching), chain-end degrees (3,3) matching H1's, so the radius-1
block is habitat-portable verbatim). Repeated with a second local block (seed 77) — same
picture throughout.

**Results (exact-ℚ):**

1. **The stress is supported on every edge** — 17/17 (H1) and 23/23 (H4) edge blocks carry
   nonzero stress in every valid run, both local blocks. In these tight habitats
   (`5|E′| = 6(|V′|−1) + 1`, no proper rigid subgraph upstream) the fundamental circuit of
   `ab` is the entire edge set: there is no proper subgraph to localise the stress onto.
   The route's named risk, confirmed at its worst.
2. **`[r]` moves with far data.** At the same `t` and identical local block, the projective
   direction of the escape vector `r` differs across all three H1 far seeds and both H4 far
   seeds (5 pairwise-distinct directions).
3. **The zero locus of `E(t)` moves — including within one habitat.** Same local block,
   integer sweep `t ∈ [−6,6]` + bisection (bracket width ~4·10⁻⁹, endpoints valid
   rank-target/nullity-1 realizations): H1 far1 — **no zero** (constant sign); H1 far2 —
   zeros at `t* ≈ −1.7529130, −0.0048921`; H4 far1 — zeros at `t* ≈ −3.0835821, −2.7321426`.
   Identical local chain data is compatible with both vanishing and non-vanishing of the
   escape, decided by the far graph alone.
4. **Sensitivity radius ≥ 4.** Moving a SINGLE far interior vertex (graph distance 4 from
   the chain, staying inside its hub's plane — an in-stratum move) changes `[r]` and
   multiplies the normalized escape `Ẽ` (scale fixed by `r`'s first nonzero coordinate) by a
   factor non-constant in `t` (0.7419 at `t = 0`, 5.3133 at `t = 1`) — so the zero set of
   `t ↦ E(t)` itself changes under one distance-4 vertex move. No radius-≤ 3 neighbourhood
   determines the escape's (non)vanishing. (All cross-run comparisons here use scale-free
   invariants — projective `[r]`, zero loci, normalized ratios; raw signs of `E` across
   *different* runs are λ-scale artifacts and were not used.)

**Widened-habitat pointer (2026-08-02).** Finding 1's *explanation* ("no proper
subgraph to localise the stress onto") is a `hnoRigid` consequence, but the gate's
NO-GO verdict does not depend on it — see `notes/pencil/workbook/W4.md` §"widened
kernels (routes 1/3)" *Step 1* (row K4).

**Verdict: route 1 is NO-GO.** The escape's (non)vanishing at a generic seed is a genuinely
global function of the seed — not a function of any bounded chain neighbourhood — because
the corank-1 stress it reads is globally supported and globally coupled. The
coning/specialization variant loses its premise too: localising the stress means shrinking
the realized circuit, i.e. forcing a proper row subset dependent — a rank-threatening
degeneration with no landed control, and the "generic-seed stress-localisation" lemma the
route needed is now *known false at generic seeds* (support is the whole edge set there).
Do not re-attempt.

**Route-2 assessment (against its named risk, grounded in the landed body).** The landed
device's engine is `case_III_claim612_gen` (`RigidityMatrix/Claim612.lean:1339`; the
consumer-facing `exists_complementIso_ne_zero_of_homogeneousIncidence` at `:1382` adds only
the line-data dispatch): its **sole non-vanishing input is `hr : r ≠ 0`** plus a
linearly-independent 4-family `pbar` whose pairwise joins span all of `Λ²K⁴`
(`span_omitTwoExtensor_eq_top`, Lemma 2.1). The panel certificate is exactly "the candidate
spaces span everything, so `r ≠ 0` suffices". Under the pencil pin the available candidate
space is `S = Λ²Π̂(a) + pencil(b) + pencil(c)` with `dim S = 5` (structural, N7), so
`r ∈ S^⊥ ∖ {0}` is uncontradicted and `r ≠ 0` concludes nothing: **the named risk is
CONFIRMED** — no pencil-restricted rerun of the landed argument closes (K); a genuinely new
non-vanishing input is required. What *does* survive as reuse is the span-side reduction:
`S^⊥` is 1-dimensional with generator `w` computable from the local block alone
(`pencil(b)` is determined by `(pt(b), Π(b))`, `pencil(c)` by `(pt(c), Π(c))`, `Λ²Π̂(a)` by
the three chain points), and the KT-faithful **disjunction** escape (one of `M₁/M₂/M₃`
works, KT Claim 6.12 p. 690 — which implies `hK`'s rank increment, and `hK` is
candidate-agnostic) fails at a seed **iff `r ∥ w`**.

**The variability lever (new; what a route-2/(K) recon needs to settle).** Since `w` is
fixed on the fiber of seeds over a fixed local block, any two seeds in that fiber with
`r₁, r₂ ≠ 0` and `[r₁] ≠ [r₂]` cannot both satisfy `r ∥ w` — at least one certifies the
disjunction escape, hence the `hK` increment. **(K) therefore reduces to stress
non-constancy**: *over some chart-generic local block (where `dim S = 5`), the stress's
`a`-block direction `[r]` takes at least two values as the far data varies.* Exactly this
non-constancy is what N8 witnesses in every habitat and under a single distance-4 vertex
move (findings 2/4). Two cautions pinned now: the reduction needs the **disjunction** form,
not `M₁`-alone (two distinct `[r]` can both lie on the 3-dim
`{r ⬝ (b̂∧ĉ) = 0} ∩ pencil(a)^⊥`; only the 1-dim `S^⊥` is excluded by non-constancy), and
proving non-constancy uniformly in `G` is still open — it is a strictly weaker target than
any pointwise escape certificate (it asks only that `r` *move* as one far vertex moves, not
where it lands), plausibly a derivative/transversality statement about the corank-1 stress,
but the `∀ G` uniformity remains the crux. That statement is the recommended object of the
next (K) recon — *fired same day, verdict PARTIAL, next subsection.*

**(K-tight) re-pin pointer (2026-08-02).** The lever's `w` is now *identified*: the
carrier-corrected criterion (KT pp. 684–691 re-derived against the carrier) puts combined
failure at `r ∥ ★C(Π(b) ∩ Π(c))` — the meet line's starred extensor, local-block data —
and the `E = r ⬝ (b̂∧ĉ)` M₁ test used by this gate's scripts certifies only the
*panel-model* escape, which the carrier cannot realize. The gate's verdicts (locality
refuted, non-constancy as the lever) are unaffected. `notes/pencil/workbook/K-tight.md`
§(K-tight).

### (K) non-constancy recon (2026-07-30): corank stratification — PARTIAL, kernel narrowed to (K-tight)

Commissioned as the route-1 gate's follow-up: *does uniform stress non-constancy have a
provable route?* Answer: **not within landed machinery — but the question itself was
mis-scoped**, and this recon replaces it with a corank stratification that (a) corrects a
factual error in the N7 record, (b) discharges the escape *automatically* on a whole
stratum modulo one new seed-quality obligation, and (c) confines the genuinely hard kernel
to the tight class. Methods: definition bodies re-read (`IsProperRigidSubgraph`,
`Deficiency.lean:483` — properness is **vertex**-properness `V(H) ⊂ V(G)`;
`HasGenericPencilRealization`, `Motive.lean:140`), a boundary-load derivation (below,
flagged where not yet KT-pinned), and exact-ℚ experiments N9a/N9b
(`notes/scripts/escape/n9.py`; reproduce `python3 notes/scripts/escape/n9.py`).

**1. Corank stratification (correction + witnesses).** Write `index(G) := 5|E| −
6(|V|−1)`. The split arithmetic gives `index(G′) = index(G) + 1` always; in the `k = 0`
branch (`G` rigid) `G′` is rigid too, so its corank at a target-rank seed is
`index(G) + 1` — **corank 1 holds exactly on the tight stratum `index(G) = 0`**. The hK
class genuinely contains `index(G) ≥ 1`: `C₅` (index 1, `G′ = C₄` corank 2 — cycles later
turn out non-critical, see item 4) and, non-trivially, **θ(4,4,3)** (10 vertices, 11
edges, index 1, both chain ends degree-3 hubs): N9a confirms it is rigid (54/54 generic
AND pencil-generic), has no vertex-proper rigid subgraph (its cycles are `C₈`/`C₇`, both
flexible; all proper subgraphs are unions of subpaths under the count), and its split at
the short path's interior gives `G′` with **corank exactly 2** at pencil-generic
target-rank seeds (48/48, 3/3 samples). `index(G) ≤ 4` on the whole habitat class
(`edgeBound_of_noRigid_of_degree_two`), so the stratification is finite: `index ∈
{0,…,4}`.

**2. The general escape condition is about the stress *image* `R_a`, and `dim R_a ≥ 2` is
automatic escape.** Derived this pass by a boundary-load calculus (flag: my derivation,
numerically consistent, NOT yet re-pinned against KT pp. 684–691's general
`|B′ ∩ ãb| < 5` machinery — that re-pin is the first task of any formalization): a
dependency of the extended `G`-rows involving the two new blocks corresponds to a vector
`u ∈ C(va)^⊥ ∩ C(vb)^⊥` realizable as an antisymmetric boundary load `(−u @ a, +u @ b)`
of the shared (`G−v`) rows; with the candidate construction `hinge(vb) := q(ab)`,
`hinge(va) := L` swept, such `u` must lie in `R_a := {a-blocks of the `ab`-fiber parts of
`G′`-stresses}`, and the extension attains `G`-target iff `R_a ⊄ (span C(L))^⊥` for some
candidate — over all three candidates, **failure ⟺ `R_a ⊆ S^⊥`**. Since `dim S^⊥ = 1`
(both-ends-hubs, chart-generic), `dim R_a ≥ 2` makes failure *impossible*. N9a: at every
θ-split seed, `dim R_a = 2`, `dim S = 5`, `R_a ⊄ S^⊥`, and every generic re-insertion of
`v` attained the `G`-target 54/54 (6/6 extension samples).

**3. `dim R_a = corank − s₀`, and the habitat kills `s₀` combinatorially.** The a-block
map on the stress space has kernel = the pure shared-row stresses (`s₀`-dim), because the
`ab`-fiber's 5 rows biject combinations to `C(ab)^⊥` — so `dim R_a = corank − s₀`. A
count-matroid circuit supported inside `G−v` induces a rigid subgraph on `V(C) ⊆
V(G)∖{v} ⊊ V(G)` (`circuit_induces_isRigidSubgraph`, landed) — **excluded by
`hnoRigid`**. So `s₀ = 0` at count level, and `s₀ = 0` holds at any seed where the shared
subrank is generic. Consequence: **on `index(G) ≥ 1` strata the escape is automatic at
shared-subrank-generic seeds** — the escape kernel is *replaced* by a seed-quality
obligation, **(K-shared)**: `∃` a `G′`-chart seed with `G′`-rows at target rank AND the
count-independent shared family fully independent. Engine-composable (two LI conditions,
the engine's native food); the somewhere-witness for the shared half is related to the
IH at `G−v` (which has `< |V|` vertices, so `hIH` applies!) but is NOT free: the IH's
generic half is feasibility-conditioned, and a `G−v` witness needs the `a ∈ Π(b)`-star
incidence added before it lives on `G′`'s chart. Promising, unfinished — pinned as the
`index ≥ 1` branch's remaining obligation, strictly better-shaped than an escape
certificate (monotone row-independence of a count-independent family, no stress, no
deficiency bookkeeping).

**4. The hard kernel is (K-tight), and its habitats are 2-connected.** Non-hub chain ends
give `dim S = 6` (`r ≠ 0` suffices — the landed panel argument's shape closes pointwise),
so the critical class is: **tight (`index 0`), both chain ends hubs** — exactly the N7
double-subdivision family, unknowingly chosen. There `corank = 1`, `R_a = ⟨r⟩`, and
failure ⟺ `r ∥ w` — the variability lever's proper scope. New structural fact: a
lever-critical habitat has **no cut vertex** — blocks satisfy `index(G) = Σ index(Bᵢ)`;
a block of index ≥ 1 contains a circuit (rigid, vertex-proper — excluded), and an
index-0 block is either count-independent (then rigid, vertex-proper — excluded) or
contains a circuit (excluded); so all blocks would need index ≤ −1, contradicting the sum
`= 0` unless `G` is a single block. This kills the one *identified* mechanism for
`[r]`-constancy (a stress living autonomously on one side of a cut vertex, where far
moves provably cannot touch it). **N9b (canonical-move completeness):** in H1, moving
ANY single far movable vertex (all six, in-plane where constrained) changes `[r]` — the
non-constancy is witnessed by every available move, not a lucky one.

**5. Provable route for (K-tight)? NO — each candidate mechanism hits the same missing
technology.** (a) *Canonical-move derivative argument*: numerically complete (N9b), but a
Lean proof must express `[r]` as a rational function of the seed and show a derivative is
nonzero — this is precisely the corank-1-stress-by-cofactors infrastructure the L7b build
dispatch REFUTED as in-tree-absent (chosen-minor dependence, multi-commit new infra), now
needed inside the discharge rather than the statement. (b) *Degeneration/limits*: needs
stress control at degenerate seeds — the localization machinery route 1 was shown to
lack. (c) *Via the engine*: circular — the somewhere-witness for "`[r] ≠ [r₀]`" IS
non-constancy. Verdict: **PARTIAL** — the reduction narrowed the kernel's habitat class
(tight, both ends hubs, 2-connected) and weakened its target (`r` must *move*, not land
anywhere specific), with decisive numerics and zero counterexamples, but no landed-brick
route closes it. The single identified enabling technology for ANY further attack is the
**stress-as-chart-rational-function infrastructure** (corank-1 cofactor gadget over the
chart ring + subrank-genericity bookkeeping) — it would serve mechanisms (a) and (b)
and the §2 failure-condition formalization alike.

**Adjudication options (user). ADJUDICATED (2026-07-30 session check-in, verbatim):
"C: literature hunt + A"** — i.e. option A (keep carrying `hK` as pinned) AND option C
(run the cheap read-only literature hunt) both proceed; option B (commission the
stress-function infrastructure) is NOT commissioned now. The literature hunt itself is
the coordinator's next dispatch, not run by this pass.

- **A — keep carrying `hK` as pinned** (recommended; consistent with the standing route-3
  adjudication). Zero effort now. The stratification above becomes the discharge's
  roadmap when (K) research resumes: `index ≥ 1` → automatic-escape branch modulo
  (K-shared); `index 0` → (K-tight). `hK`'s statement needs no change (its ∃-LI shape is
  agnostic to all of this — the pin held up well).
- **B — commission the stress-function infrastructure** (the only identified path to
  closing (K) in-tree): 1 design pass to pin the cofactor gadget + chart-ring plumbing,
  then multi-commit build, then the (K-tight) non-constancy argument on top — research-
  scale, success not assured (the final derivative-nonvanishing step is itself unproven
  mathematics; numerics say true, nothing says provable-cheaply).
- **C — literature hunt** (stress non-constancy / stress matrices of count-tight
  body-hinge graphs): low odds — the stratum is novel (phase-open finding), and the
  question mixes pencil-chart geometry with matroid tightness in a form unlikely to be
  in print. Cheap to run alongside A.

**Widened-habitat pointer (2026-08-02).** If W4 routes 1/3 are adjudicated, this
section's stratification is consumed on a habitat where `hnoRigid` is FALSE. What
survives, what breaks (item 3's `s₀ = 0` and item 4's proof, not its conclusion),
the corank identity `dim R_a = 5 + def(G′) − def(G−v)`, the reduction of item 1's
`index ≤ 4` to a cheap leaf plus (E-loc), and a caveat against item 2's failure
criterion: `notes/pencil/workbook/W4.md` §"widened kernels (routes 1/3)".

**(K-tight) re-pin pointer (2026-08-02, later).** Item 2's owed KT pp. 684–691 re-pin is
**done, against the carrier** — `notes/pencil/workbook/K-tight.md` §(K-tight). The §2 criterion is
corrected there (three panel leaks: M₁'s `Λ²Π̂(a)` is carrier-unrealizable; M₂/M₃'s spans
are the *full* `Λ²Π̂(b)`/`Λ²Π̂(c)`, not the pencils; the obstruction space is
`U = R_a ⊕ ⟨w⟩`, not `R_a`), item 4's "non-hub ends: `r ≠ 0` suffices" is corrected (a
1-dim bad set `⟨★C_ab⟩` remains per route), and (K-shared) is absorbed into
`dim R_a ≥ 1`. The Step-5 caveat's seed-442 mispredict dissolved: a placement-sampler
artifact, not a criterion failure — no genuine escape failure exists in the phase's
corrected numerics (`notes/scripts/w4/repin.py`).

**(K-pitch) development pointer (2026-08-04, two dispatches).** Item 5's enabling-technology
assessment is **partially superseded**: the pitch polynomial (the null-wrench sufficient
certificate) needs NO stress-as-chart-rational-function infrastructure — it transfers
stress-free to the motion side of `G − v − a` (the chain ends' relative twist system; a
kernel computation, no cofactors), and **closes in bracket-monomial form** at splits with a
parallel length-3 companion chain (θ(3,3,6), a (K-res) hard-stratum member). The same day's
second dispatch attacked the uniform gap: the **naive collinear-collapse leading term is
REFUTED as a chart move** (its panel-resident repair forces the target-rank-deficient
all-coplanar locus), corrected to the **slide-in degeneration** — rank-persistent, hence
motion-continuous, with a `G°`-local limit system that stays pitched on simple hub
multigraphs and goes null exactly on parallel-edge ones (where the companion forms take
over); and the companion mechanism extends to length-4 companions via the **Λ-compression**
(all far data through one covector; `Q(z) = Φ_loc(λ)`). The uniform gaps are now
**(K-Λ)/(K-slide)**, both `G°`-level and strictly more local than (K-wit).
`notes/pencil/workbook/K-pitch.md` §(K-pitch) Steps 5b/6; exact-ℚ `notes/scripts/w4/pitch.py`.

**(K-slide) transfer-theorem pointer (2026-08-04, third dispatch).** The slide-in is now a
**proof device**, not a heuristic: the slide-transfer theorem (S1) — slide = chart automorphism
at `ε ≠ 0`, row family polynomial through `ε = 0` — makes one exact limit witness prove the
pitch `≢ 0` on the habitat's chart, with the rank-persistence proviso *dissolved* (now an
a-posteriori corollary). Witnessed and closed: the `K4`/`W4` double-subdivision control
habitats at **every** split, `K5−2e`, prism+diagonal, mixed-lengths, and hub-hub-edge members
(23/23 limit witnesses; both untested Step-6(e) flanks now inside the framework). Parallel
`G°`-edges are **structurally obstructed at order 0** (repeated-line cycle stress, proven for
the full support; hub-concentrated circuit exhibited for the reduced one) — the sharpest
uncovered shape is `P21` (non-`bc`-parallel, no short `bc`-companion, reachable by neither
mechanism). Residue renamed **(K-slide-cl)** (class-uniform, parallel-free shapes).
`notes/pencil/workbook/K-slide.md` §(K-slide); exact-ℚ `notes/scripts/w4/kslide.py`.

**(K-slide-cl) class-reduction pointer (2026-08-04, fourth dispatch).** The class residue is
now **true-modulo-(K-slide-comb)**: the *tetrahedral collapse* (the WW87 Theorem-2.18
shared-frame-per-tree specialization, run inside the decoration variety) turns the limit
system into six scalar forest systems, making (W1)–(W2) pure combinatorics (3 spanning trees
+ 3 `b|c`-separating forests) and (W3)–(W4) a finite local-type bracket monomial. The length
dictionary is proven complete (`def ≥ ℓ − 6` excludes `ℓ ≥ 7` from tight shapes; an `ℓ = 6`
path forces a rigid complement branch union, so `hnoRigid` fails — 5848/5848 sweep); the
length-2 alignment's panel pincer is proven fatal at the mixed member and repaired by the
meet-plane extension. All 7 battery members witnessed; 4-colorability proven for
all-length-3 shapes. `notes/pencil/workbook/K-slide-cl.md` §(K-slide-cl); exact-ℚ
`notes/scripts/w4/kslidecl.py`.

One more scope note for the eventual discharge, recorded while fresh: `hK`'s class also
contains `k > 0` (`def(G) > 0`) habitats, where `G′` can have corank 0 (no stress at all
— e.g. `C₇ → C₆`) and the escape story is vacuous; the discharge there should follow KT
Case II (Lemma 6.8, which §R3 found survives the pin), not Case III. The `k = 0` /
`k > 0` fork is internal to the discharge; nothing in `hK`'s statement moves.

### (K) literature hunt (option C) (2026-07-30): the crux is novel — NO HIT

The user-adjudicated option-C hunt (above): *does published literature bear on the (K-tight)
crux — stress non-constancy for count-tight body-hinge multigraphs on the pencil substratum?*
Method: WebSearch/WebFetch + the `.refs/` copies (pypdf keyword sweeps + page reads). Verdict:
**NO HIT on the crux.** The closest published body of work is the White–Whiteley "pure
condition / algebraic geometry of stresses and motions" theory, which is the in-print ancestor
of option B's stress-as-chart-rational-function infrastructure but does **not** address the
constrained-substratum non-constancy the (K-tight) kernel needs. The stratum-specific question
is confirmed novel (the phase-open no-literature finding stands, now against a deliberate hunt).

**What was searched (so the hunt is not silently repeated).**
- *Venues/authors:* White–Whiteley algebraic-geometry-of-stresses/motions (`.refs` 1983, 1987);
  Whiteley molecular + hinge-panel special-position analysis (`.refs` 1988, 1999, 2005); Tay
  1989 (`.refs`); Schulze–Tanigawa symmetric body-hinge; Nixon–Owen–Power surface-constrained
  frameworks; Jackson–Jordán molecular (`.refs` 2008/2009); Tanigawa Dilworth-truncation (`.refs`
  2010); Garamvölgyi generic stress matroid (2023). Spot-check of the two phase-open sources:
  Jordán 2016 (`.refs`) has **0** pages matching pencil/coplanar/concurrent/molecular/
  special-position; KT 2011 already recorded silent — both confirmed silent, not re-litigated.
- *Terms:* "self-stress / stress matrix (5,6)-tight body-hinge"; "pure condition bracket-ring
  special positions"; "coplanar/concurrent hinge special position stress"; "generic rigidity on
  a variety / substratum"; "coincident-point rigidity special position"; "corank-1 stress
  rational function transversality"; "sp²/planar-bonded molecular rigidity".

**Nearest hits (verified citations; each a MISS on the crux, relevance noted).**
- **White & Whiteley, *The algebraic geometry of motions of bar-and-body frameworks*, SIAM J.
  Algebraic Discrete Methods 8 (1987), no. 1, 1–32** (`.refs`, title page + p. 21–25 read).
  THE closest analogue: for a bar-and-body isostatic multigraph a *single* polynomial (the pure
  condition) cuts out the special positions, and at a generic point of each irreducible factor
  the stress space is 1-dim with scope = the whole block (Prop. 4.6), with the factoring given by
  the block lattice. *Miss:* (i) bar-and-*body*, not body-*hinge* (a hinge is a special 2-extensor
  position of five bars); (ii) it structures the stress at generic points of the special-position
  *variety* (where the frame goes dependent), not on a full-rank **pencil substratum**; (iii) it
  proves stress *scope/factoring*, never the **non-constancy of a fixed corank-1 stress's a-block
  direction `[r]` as data varies within a tight substratum** — exactly the (K-tight) object. It is
  the published shape of option B's infrastructure, not a discharge of (K).
- **White & Whiteley, *The Algebraic Geometry of Stresses in Frameworks*, SIAM J. Algebraic
  Discrete Methods 4 (1983), no. 4, 481–511** (`.refs`, DOI 10.1137/0604049). The bar-joint
  predecessor of the 1987 theory; same single-polynomial / stress-factoring story, one step
  further from body-hinge. *Miss:* same three reasons, more so.
- **Whiteley, *Rigidity of molecular structures: generic and geometric analysis*, in Rigidity
  Theory and Applications (Thorpe & Duxbury, eds.), Kluwer/Plenum 1999, pp. 21–46** (`.refs`,
  pp. 25–32 read). Directly on molecular (concurrent-hinge) bodies and their **polar hinge-panel
  (coplanar-hinge)** structures; carries the geometric special-position analysis (C₆ boat = linear
  line complex, the Bricard "four planes concurrent" shaky condition). *Miss:* expository /
  per-small-cycle (C₆), no general non-constancy result for tight (5,6) multigraphs; and it treats
  concurrency (molecular) and coplanarity (its polar) as **separate dual halves** — never their
  intersection, which is exactly the pencil stratum (both at one body). Corroborates the project's
  self-dual-stratum finding; does not touch the crux.
- **Whiteley, *Union of matroids and rigidity of frameworks*, SIAM J. Discrete Math. 1 (1988),
  no. 2, 237–255** (`.refs`, p. 245 read). States the concurrent↔coplanar polarity (three
  concurrent lines dual to three coplanar) and, in §6.2, points to the White–Whiteley
  single-polynomial special-position theory. *Miss:* the polarity is background the project
  already has; no non-constancy result.
- **Schulze & Tanigawa, *Linking rigid bodies symmetrically* (arXiv:1402.0039, 2014).** Symmetric
  body-bar/body-hinge rigidity via symmetry-adapted matrices. *Miss:* a **symmetry** substratum,
  not the concurrency+coplanarity pencil substratum; orthogonal machinery.
- **Garamvölgyi, *Stress-linked pairs of vertices and the generic stress matroid*
  (arXiv:2308.16851, 2023).** Algebraic-dual "generic stress matroid" of the bar-joint rigidity
  matroid; about *generic* stress structure / global-linkedness. *Miss:* bar-joint, generic (not a
  constrained substratum), and about stress *constancy* across generic realizations — the opposite
  question from substratum non-constancy.
- **Nixon–Owen–Power surface-constrained frameworks** (surveyed, not a `.refs` primary): a
  "generic rigidity on a variety" template, but for **bar-joint** frameworks on 2-surfaces
  ((2,k)-tight), no bearing on body-hinge pencil stress. *Miss.*

**Consequence for the phase.** None — option A stands (adjudicated). The hunt does **not** change
the (K) outlook: no published result discharges (K-tight), and the nearest theory (White–Whiteley
pure condition) is precisely the infrastructure option B would build in-tree, not an off-the-shelf
citation. If (K) research ever resumes under option B, the 1983/1987 pure-condition papers are the
right starting exemplars for the corank-1 cofactor gadget + irreducible-factor stress bookkeeping.
No coordinator/user escalation needed (expected NO-HIT confirmed).

**(K-pitch) pointer (2026-08-04).** The pure-condition calculus WAS since engaged, informally
and without commissioning option B: at companion-length-3-chain splits the pitch certificate
factors into a product of five 4-point brackets — the White–Whiteley factoring mechanism in
miniature, on the motion side. `notes/pencil/workbook/K-pitch.md` §(K-pitch).

### (K-bare) extension-route recon (2026-07-30): NO-GO on landed machinery — the kernel is real, corank-stratified, and its stressed stratum is nonempty

Commissioned per the *Hand-off* `hbareSplit` bullet: *does the extension route discharge
`hbareSplit` with landed machinery, and if not, what exactly is the new mathematics?* Methods:
definition-body re-reads (`PencilNondegFeasible`/`IsNondegPencilRealization`, `Motive.lean:110/133`;
`HasPencilRealization`, `Statement.lean:103`; `exists_pencilSeed_of_nondeg`, `Reseed.lean:65`;
`indep_edgeSet_mulTilde_of_noRigid_of_pos`, `ReducibleVertex.lean:515`; the L7c-5 body,
`Escape.lean:334ff`), a skeleton-arithmetic construction, and exact-ℚ probes
(`notes/scripts/kbare/danger.py`; reproduce `python3 notes/scripts/kbare/danger.py` from that
directory). Verdict: **NO-GO for a build now** — the extension route stays *supported as
mathematics* (strengthened below) but no landed-machinery route closes the `∀ G` leaf; carrying
`hbareSplit` as pinned (the standing GO) is unchanged. What the recon settles:

**1. The landed genericity machinery is *provably* dead at infeasible `G` — by definition, both
sides.** `PencilNondegFeasible` (`Motive.lean:133`) IS "a nondegenerate realization exists", so
`¬ PencilNondegFeasible K G` says the entire chart/reseed/engine device has *nothing to consume*:
`exists_pencilSeed_of_nondeg` (`Reseed.lean:65`) takes an `IsNondegPencilRealization`, and the
engine's callers all sit above it. Infeasibility propagates to `G′` (residue (ii) item 2), so no
reseeding device exists on either side. The extension's ONLY genericity slot is the
**`pt(v)`-placement freedom**: 3-dim when both split ends are non-hubs, 2-dim (the hub end's star
plane, which contains `line(pt a, pt b)`) when one end is a hub — `hsafe` caps hub ends at one,
so the freedom never drops below 2-dim and line-avoidance is always dimensionally possible.

**2. Count dichotomy — landed-brick shape, corank-stratifies the kernel.** If `E(G̃)` is
count-dependent it contains a circuit (`Matroid.Dep.exists_isCircuit_subset`);
`circuit_induces_isRigidSubgraph` + `hnoRigid` (vertex-properness) force the circuit to *span*, so
`def(G) = 0`. This is exactly the body of `indep_edgeSet_mulTilde_of_noRigid_of_pos`
(`ReducibleVertex.lean:515`, KT 4.5(ii)), whose minimality enters only via
`loopless_of_isMinimalKDof` (`:521`) and `hG.deficiency_eq` (`:582`) — a habitat variant (explicit
`hloop` + deficiency value) is mechanical, the same freeing as `simple_of_loopless_of_noRigid`.
With corank-at-target `= index + def` (`index := 5|E| − 6(|V|−1)`) and `def(G′) ∈ {def, def−1}`
(`splitOff_deficiency_le/ge`), the (K-bare) habitat splits: **`def > 0` ⟹ count-independent**
(corank 0 at `G`, ≤ 1 at `G′`); **count-dependent ⟹ rigid** (`def = 0`, `index ≥ 1`, corank
`index` at `G` and `index + 1 ≥ 2` at `G′`). `index ≤ 4` (`edgeBound_of_noRigid_of_degree_two`)
keeps the stratification finite.

**3. The landed gate's evidence covered only the independent stratum.** Probe 0 (`danger.py`):
all seven gate gadgets — `theta(6,6,6)+center` and its split, `spider(5,5,5)+center`, the
17-vertex gadget, the `theta` family sweep — are count-INDEPENDENT (`target = 5|E|` in every
attainment figure; corank 0 at `G`'s target). The "parity with (K)" reading was
independent-stratum-only (scope note added at the gate block above).

**4. The stressed stratum is NONEMPTY inside the (K-bare) habitat — witness DZ, so infeasibility
buys no corank control.** Construction (skeleton arithmetic: subdivide a cubic multigraph
skeleton, `f`-constraints become per-sub-skeleton length bounds — every 2EC skeleton edge ≤ 4,
skeleton cycles through two apex edges ≥ 7 total, sub-thetas ≥ 13; a triangle-containing skeleton
like `K4` is arithmetically excluded at index 1, which is why the earlier 19-vertex theta family
was forced count-*sparse*): **DZ** = subdivided `K3,3` on parts `{h0,u1,u2} | {h1,h2,h3}`, lengths
`h0`: (1,1,1), `u1`: (2,4,4), `u2`: (4,2,4). Certified exactly (`danger.py` probe 1): 20v/23e,
simple, 2EC, min-deg 2, `max f(W)` over proper `|W| ≥ 2` = **−1** (no proper rigid), `f(V) = +1`
(count-DEPENDENT, spanning circuit, index 1), `def = 0`, and `closedHubNbhd(h0) =
{h0,h1,h2,h3}`, ncard **4** ⟹ provably infeasible
(`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`, contrapositive). A genuine
`hbareSplit` habitat member whose split carries **corank 2** at target-rank seeds — beyond even
(K-tight)'s corank-1 setting. Consequence: `¬Feasible` does NOT confine the discharge to
corank ≤ 1; the two kernels' hard zones are *disjoint but adjacent* ((K-tight): tight rigid,
feasible side; (K-bare)-dependent: index ≥ 1 rigid, infeasible side).

**5. Extension probes at DZ — the route's mathematics survives at corank 2 (N-DZ).** Bare target
attained at `G` (114/114, 10/10 samples + exact-ℚ confirm — DZ is *not* a counterexample to
PENCIL's bare half). From corank-2 target-rank `G′` seeds, for BOTH split shapes — non-hub-ends
(free placement) and the KT-faithful hub-end split at `v = u1h2_1` (`a = u1` hub: placement
confined to `u1`'s star plane) — **every off-line placement tried attains** `114` (exact-ℚ
confirmed once per shape) and **every on-`line(a,b)` placement fails by exactly 1** (113;
midpoint included — collinear `pt(v)` puts both new hinges on the deleted hinge's own line). The
def-equal caveat's locus persists at corank 2 and, at every seed tried, the observed failure set
is exactly the line. 0/15 seeds produced an off-line failure.

**6. Where `¬ PencilNondegFeasible K G` is consumed: routing only.** In the landed assembly it
selects the branch (`Escape.lean:396–428`); in the extension route it acts *negatively* (item 1 —
it is why no landed device applies). The insertion statement itself is feasibility-blind (the
gate's context probe C already certified it at a feasible gadget), and no step of the identified
discharge consumes the forced `≥ 4`-hub witness (it sits off the chain, `v`-free). A future
discharge *may* exploit that structure, but nothing identified needs it — so a proof of the
insertion lemma below would discharge `hbareSplit` with its `¬Feasible` antecedent unused.

**The minimal new mathematics (the honest core).** One open statement:

> **(K-bare-ext)** — the *arbitrary-seed insertion lemma*: for **every** bare pencil realization
> of `G′ = G.splitOff v a b e₀` attaining `target(G′)` (habitat antecedents, `hsafe`), there is a
> placement `pt(v)` — off `line(pt a, pt b)`, and inside the hub end's star plane when an end is
> a hub — whose induced realization of `G` attains `target(G)`.

The caveat's Lean form is a **side condition inside (K-bare-ext)'s `∃`** (a non-collinearity
`pt(v) ∉ line(pt a, pt b)`, e.g. a 3-point LI conjunct), NOT a separate genericity-supply
obligation: the supply is the placement freedom itself over `[Infinite K]` (avoid a line in a
≥ 2-dim slot) once the attainment locus is known nonempty — the W5 seed/reseed/engine devices are
not the supply and provably cannot be (item 1). Why (K-bare-ext) is new mathematics, precisely:
the only identified proof calculus is the boundary-load / `R_a`-image analysis of the (K)
non-constancy recon §2, which (i) was then **not landed** — it has **since LANDED as
§(K-bare-ext) (BE-2)**, 2026-08-20 — (ii) carried the then-owed **KT
pp. 684–691 re-pin** as its first task — **that re-pin LANDED 2026-08-02**, so it is no longer a
prerequisite (see the (K-tight) pointer below) — and (iii) was derived for *chart-generic* seeds:
its `s₀ = 0` step (shared-subrank genericity) is not automatic at an opaque IH seed
(**and note, per §(K-ins) (INS-4): `s₀ = 0` in fact HOLDS at every one of the eight seeds that
refuted the route, so item (iii)'s named step is not the one that broke**), so a genuinely new **arbitrary-seed/seed-repair
extension** of the calculus is needed (rank-`≥ target` is open, which helps perturbation
arguments, but in-pencil-variety local moves have no landed device at infeasible `G′`), plus a
**corank-stratified uniform statement** (corank-0 seeds reduce to a stress-free monotone
row-independence claim — the (K-shared) shape; corank ≥ 1 meets escape-type stress obstructions;
corank 2 is now known reachable). Relative to (K): easier on uniformity (no non-constancy — the
placement freedom is the prover's), **harder on the seed side** (no chart, adversarial seeds), so
(K)'s option-B stress-function infrastructure serves it only in its arbitrary-seed variant —
(K-bare-ext) is related to, but not subsumed by, that commission.

**Adjudication options (user). ADJUDICATED (2026-07-30 follow-up, verbatim): "C: cheap
numerics extensions + A"** — option A (keep carrying `hbareSplit` as pinned, the standing
route-(a) GO) stands AND option C's three probes were commissioned and run same day (results
block below); option B (the insertion-calculus research) is NOT commissioned now.

- **A — keep carrying `hbareSplit` as pinned** (recommended; this is the standing "route (a) GO"
  adjudication, unchanged). Zero effort now; this recon's stratification + (K-bare-ext) become
  the discharge's roadmap, exactly as the (K) recon's stratification did for `hK`.
- **B — commission the insertion-calculus research** — **SPENT 2026-09-08 (direction BINSERT,
  ordinal 82); this bullet is the dated record of the chain as originally priced:** first the
  KT pp. 684–691 re-pin, then the corank-stratified boundary-load lemma at arbitrary seeds, then
  (K-bare-ext) on top — research-scale, success not assured; shares its hardest ingredient
  (stress control at non-generic seeds) with (K)'s option B without being identical to it.
  **Outcome: links 1 and 2 both LANDED (2026-08-02; 2026-08-20, as (BE-2)) and link 3 was
  REFUTED BY LINK 2's OWN DEVICE — then BINSERT refuted KT's route B at the same seeds, leaving
  only the un-analyzed joint sweep, which re-opens link 2. `notes/pencil/workbook/K-ins--INSJOINT.md` §(K-ins),
  (INS-1)–(INS-8).**
- **C — cheap numerics extensions alongside A** (evidence-only, cannot close the leaf):
  adversarial seed hunts at DZ (deeper-degenerate `G′` seeds, à la `stress_extra.py`), an
  `index ≥ 2` danger-gadget existence search (the `K3,3` skeleton is arithmetically excluded at
  index 2 by the same length bounds; larger skeletons unprobed), and off-line failure-locus
  mapping (is the failure set *exactly* the line at corank 2?).

**Option-C results (2026-07-30, same day; exact-ℚ, `notes/scripts/kbare/optc.py`; reproduce
`python3 optc.py c1|c2|c3` from that directory).** Evidence-only, per the adjudication — nothing
here closes the leaf; (K-bare-ext) as pinned is unchanged. Findings:

- **C1 (adversarial seeds).** The three *chain-local* degenerations tried at DZ's corank-2 split
  (chain line forced through the far hub point, from either side; apex star collinear) all fall
  **below `target(G′)`** at every sampled seed (106–107 vs 108, 18/18) — they are excluded by
  (K-bare-ext)'s own rank antecedent. A structural plus for the eventual discharge: at these
  seeds the target-rank hypothesis itself polices exactly the local chain degeneracy the
  insertion calculus's `dim S` step needs (evidence-level: one gadget, one sampler family). The
  *global* hub-coplanar degeneration IS target-compatible: 6/6 corank-2 seeds, off-line
  placements attain 3/3, on-line/midpoint fail by 1 — the picture is unchanged on that deeper
  stratum.
- **C2 (`index ≥ 2` existence) — danger gadgets with corank-3 splits EXIST.** In the family
  "subdivided cubic skeleton + apex hub (three length-1 edges), per-edge length ≤ 3" (the length
  bound is forced at index 2 by the drop-one-edge subsets): `K3,3` is arithmetically excluded
  (0 candidate length assignments), but **cube `Q3` and Wagner `V8` (both 24v/28e) and Petersen
  (29v/34e) all yield hits** — both 8v-skeleton hits certified exactly (`f(V) = +2`, `def = 0`,
  `max f(W)` proper `= −1`, 2EC, simple, infeasible; the Petersen hit skeleton-level-certified
  only, `2^29` exact table skipped). Mini-gate on both 8v hits: bare target **138/138 attained**
  (corank 2 at `G` itself), and extension from **corank-3** `G′` seeds (hub-end split, placement
  confined to the hub's star plane): off-line in-plane attains 3/3 at every seed, on-line fails
  by exactly 1 (137). So the corank stratification is genuinely inhabited at least up to
  `corank(G′) = 3` (`index ≤ 4` caps it at 5), and the qualitative extension picture is
  corank-stable so far.
- **C3 (failure-locus map at corank 2).** At fixed target-rank DZ `G′` seeds, both split shapes:
  **every** sampled point ON `line(a,b)` fails by exactly 1 (15/15 per shape, rank exactly
  `target − 1`; 3 per shape exact-ℚ-confirmed), and **0** exact-ℚ-confirmed failures among 179
  off-line placements (80 free-space randoms + 20 points on planes through the line at the
  non-hub split; 79 randoms in the hub end's star plane at the hub-end split). As far as
  sampling shows the failure set is *exactly* the deleted hinge's line — sharply consistent with
  (K-bare-ext)'s side condition being precisely line-avoidance and nothing more.

**Widened-habitat pointer (2026-08-02).** W4 routes 1/3 do **not** reach this kernel —
a residual is `PencilNondegFeasible` by hypothesis, so the split producer's
`hbareSplit` branch (`Escape.lean:424–428`) is unreachable there; this recon's count
dichotomy and (K-bare-ext) stand exactly as pinned. `notes/pencil/workbook/W4.md`
§"widened kernels (routes 1/3)" *Step 0*.

**(K-tight) re-pin pointer (2026-08-02, later).** (K-bare-ext)'s named prerequisite —
the KT pp. 684–691 re-pin — is **done** (`notes/pencil/workbook/K-tight.md` §(K-tight); exact at
arbitrary target-rank seeds, so item (iii)'s chart-genericity worry narrows to
`dim R_a ≥ 1`). One correction to C3's gloss: the failure set is *not* exactly the line —
on the `dim U = 2` stratum it is `line(a,b) ∪ P′`, a second line invisible to C3's
sampling and exhibited at the control (`repin.py --control`); (K-bare-ext)'s `∃`-form
side condition is unaffected. Implications for the statement:
`notes/pencil/workbook/` §(K-bare-ext).

**Probe KBARE-FALSIFY pointer (2026-08-20) — this recon's central open statement is
REFUTED as stated, and three of its figures are corrected.** The commissioned
falsification hunt (`notes/pencil/fanout.md` §"Two probes SPECCED and AUTHORIZED
2026-08-20"; driver `notes/scripts/kbare/breakhunt.py`) landed **(K-bare-ext) REFUTED**
at tier **T1** — a *route* finding, not a refutation of `hbareSplit`, whose consequent is
an `∃` over frameworks and which is therefore **untouched and still carried as pinned**
(the standing option-A adjudication is unchanged). Mathematics, verdict and all figures:
`notes/pencil/workbook/K-bare-ext.md` §(K-bare-ext) *Steps BE1–BE8*. Three corrections **to this
block**, recorded here because the claims are this block's own:

- **Item 5 / option-C C3's "the observed failure set is exactly the line" and its
  `0/15`.** Superseded twice over: once by the (K-tight) pointer above, and now **at DZ
  itself** — the failure locus is a *curve* at `dim U = 3`, which random sampling of a
  3-dimensional domain cannot meet, so `0/15` and C3's `0/179` were never evidence for
  the conclusion they were quoted for. An off-line failure at DZ is **constructed** and
  verified at exact rank 113 (§(K-bare-ext) (BE-7)).
- **Option-C C2's "`index ≤ 4` caps it at 5".** The cap is **3**: `index(G) ∈ {1, 2}` in
  the whole count-dependent habitat, by arithmetic (§(K-bare-ext) (BE-6)), so the corank
  stratification is **complete** — `corank(G′) ∈ {2, 3}`, both witnessed — rather than
  "inhabited at least up to 3". C2's own `K3,3`-excluded-at-index-2 finding generalizes:
  **no** cubic multigraph skeleton on `≤ 6` hubs carries an index-2 member, and the
  index-1 stratum there has **216** members, of which DZ is one.
- **Option-C C1's "the target-rank hypothesis polices exactly the local chain
  degeneracy".** Corroborated at a **second** gadget for the collinear and global-flat
  strata, and **refuted as a general reading**: two strata are target-compatible, and one
  of them (a *local* flat) is where the refuting seeds live (§(K-bare-ext) (BE-8)).

Also new and enabling rather than corrective: the §(K-tight) boundary-load calculus
**transports** to this kernel (corank identity scope-free, 192/192 placements), with item
2's `dim R_a = index + 1 − s₀` measured **`def = 0`-only**; and the recorded DZ figures are
disclosed as riding the degenerate `kbare_common.plane_basis` at 4 of 58 seed draws (the
(OC-7) shape; no figure moved, no landed driver edited).

**Numerics index (this recon).** `notes/scripts/kbare/danger.py` (see the directory README's
row): probe 0 = gate-gadget count audit; probes 1–2 = DZ certification + bare attainment;
probes 3a/3b = corank-2 extension, non-hub-ends and hub-end splits.
`notes/scripts/kbare/optc.py` (README row): the adjudicated option-C probes — C1 adversarial
degenerate seeds, C2 index-2 gadget search + corank-3 mini-gate, C3 failure-locus map.

### W4 decomposition recon (2026-07-30): the `hcontract` arm — dispatch skeleton, two carried kernels, one under-decomposed branch

Commissioned by the coordinator (the phase's last unattacked core; the `hK`/`hbareSplit`
adjudications stand and were not reopened). Continues §"W4 route (third core)" above.
Methods: landed definition bodies re-read (`Escape.lean`'s successor `hcontract` slot;
`Motive.lean` `PencilPair`/`IsNondegPencilRealization`; `Deficiency.lean`
`IsProperRigidSubgraph` — carries `2 ≤ |V(H)|` and `V(H) ⊊ V(G)`, so the contraction
measure and nonemptiness are free; `ReducibleVertex.lean` `rigidContract` +
`rigidContract_vertexSet_ncard_lt`; `Contraction.lean` `rigidContract_deficiency_eq`
(landed, minimality-free) and the two KT-6.5/6.6 identification lemmas
(`exists_degree_two_removeVertex_of_no_simple_contraction`,
`deficiency_eq_zero_of_simple_rigid_no_simpleContraction`) — both verified to consume
`IsMinimalKDof n 0`; the panel Case-I architecture (`Theorem55.lean`
`case_I_dispatch_gen`/`case_I_realization_nonsimple_gen`/`case_I_realization_h65_gen`,
`CaseI.lean`/`Coupling.lean`); L7b's landed body (`Escape.lean:186` — its `htf` is consumed
*only* through the two `Witness.lean` somewhere-producers); a `lake env lean` signature
spike (all five statements below elaborated AND the full dispatch skeleton *compiled*
against them, `sorry`-bodied kernels; scratch deleted); four new exact-ℚ gates
N8/N9/N10/N10b (tracked, `notes/scripts/w4/`, README there). KT pointers (Lemmas 6.2/6.3/6.5,
Claims 6.4/6.6, pp. 673–676) are consumed as previously verified (§Citations); no new
external citations are introduced.

**Verdict (a) — the constrained family `F` is NOT reified.** No new motive, no `F`
predicate, no `PencilPair` change. The fiber-product family (pairs coupled by the W2
cross-incidences at `δ(V′)`) lives only *inside* the kernels' discharges — as the
graded-chart parametrization of constrained substrata (verdict 3's N6 blueprint) — exactly
as (K) avoided reifying `escapePoly`. At statement level the arm carries hK-shaped
implications: realization-level inputs at the contracted graph, the ∃-LI-`pencilRow`
conclusion at `G`. **Remainder (iii) is thereby settled by the landed `PencilPair`:** the
IH interface is the conditioned pair itself, and its consumption partitions by the
*contracted graph's* two-layer conditioning — `(G.rigidContract H r).Simple ∧
PencilNondegFeasible K (G.rigidContract H r)` gates the generic input, mirroring L7c-5's
feasible/infeasible partition one level down.

**Verdict (b) — the dispatch skeleton is buildable now (spike-compiled).** The `hcontract`
producer `pencilPair_of_properRigid` dispatches four ways (KT's own 6.2/6.3/6.5 split plus
the pencil's second conditioning layer):

1. `¬ G.Simple` — generic conjunct vacuous; bare via **W4-A** (KT Lemma 6.2 mirror, below).
2. `G.Simple ∧ ¬ PencilNondegFeasible K G` — generic vacuous (`absurd`); bare via kernel
   **(K-bare-c)** fed the *bare* IH at `G.rigidContract H r` (any `(H, r)`; the bare IH is
   unconditioned, so no contraction dispatch is needed here).
3. `G.Simple ∧ Feasible ∧ ∃ (H, r)` with contraction Simple ∧ Feasible — the IH's generic
   half fires at the contraction; kernel **(K-c)** turns it into LI rows for `G`; **W4-B**
   (below) steers them to the generic motive; bare = forgetful. (Skeleton note from the
   spike: build the generic result once and pair it L7c-5-style,
   `⟨fun _ _ => hgen, hasPencilRealization_of_generic hgen⟩` — the two conjuncts must not
   each re-run the construction.)
4. `G.Simple ∧ Feasible ∧` no such `(H, r)` — the **vertex-removal branch** (KT Lemma 6.5
   territory, broadened by the feasibility layer), carried as the explicitly
   under-decomposed `hnoGood` hypothesis pending its own identification recon (verdict (d)).

Measure plumbing all landed: `rigidContract_vertexSet_ncard_lt` (strict decrease from
`2 ≤ |V(H)|`), image-nonemptiness via `vertexSet_rigidContract`, `IsProperRigidSubgraph.
vertexSet_nonempty` for the representative `r`.

**Verdict (c) — the pinned carried shapes** (all spike-elaborated; antecedent discipline as
`hK` — everything the call site has; `[Inhabited α]` needed by `pencilRow … G.endsOf`, the
L7b-flagged correction):

```lean
hKc : ∀ (G H : Graph α β) (r : α), G.Simple → 3 ≤ V(G).ncard →
  H.IsProperRigidSubgraph G 3 → r ∈ V(H) →
  PencilNondegFeasible K G →
  (G.rigidContract H r).Simple →
  HasGenericPencilRealization K 3 (G.rigidContract H r) →
  ∃ (hubSel : α → Fin 3 → Option α) (q : α × Fin 4 × Fin 4 → K)
    (s : Set (β × Set.powersetCard (Fin 4) 2 × Set.powersetCard (Fin 4) 2)),
    (∀ w, IsFin3SelectorOf (G.closedHubNbhd w) (hubSel w)) ∧
    (∀ i ∈ s, (i : β × _ × _).1 ∈ E(G)) ∧
    ((Nat.card s : ℤ) = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3) ∧
    LinearIndependent K (fun i : s => pencilRow hubSel G.endsOf q (i : β × _ × _))

hbareContract : ∀ (G H : Graph α β) (r : α), G.Simple → 3 ≤ V(G).ncard →
  H.IsProperRigidSubgraph G 3 → r ∈ V(H) →
  ¬ PencilNondegFeasible K G →
  HasPencilRealization K 3 (G.rigidContract H r) →
  HasPencilRealization K 3 G

hnoGood : ∀ G : Graph α β, G.Simple → 3 ≤ V(G).ncard →
  PencilNondegFeasible K G →
  (∃ H : Graph α β, H.IsProperRigidSubgraph G 3) →
  (∀ (H : Graph α β) (r : α), H.IsProperRigidSubgraph G 3 → r ∈ V(H) →
    ¬ ((G.rigidContract H r).Simple ∧ PencilNondegFeasible K (G.rigidContract H r))) →
  (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
  HasGenericPencilRealization K 3 G
```

**(K-c)** is KT Claim 6.4 at the rank-increment level on the constrained family: input =
exactly what branch 3 extracts from the IH; conclusion identical to `hK`'s ∃-LI form
(branch- and bookkeeping-agnostic; the vacuity guard mirrors `hK` — an infeasible
contraction kills the input). Bookkeeping grounding: `rigidContract_deficiency_eq` pins
`def(G/E(H)) = def(G)`, and `|V(G/E(H))| = |V(G)| − |V(H)| + 1` makes the target increment
exactly `6(|V(H)| − 1)` — the H-block's own rigid-block target, N3's `18 = 6·3` (the ncard
*equality* for the collapse image is one small counting brick; only `<` is landed). Its
discharge is the phase's genuine W4 research: (i) the graded chart on the constrained
substrata (points-first elimination, N6 sampler as blueprint) — the joint-genericity
device, remainder (i); (ii) per-boundary-pattern in-family `G′`-block witnesses — remainder
(ii), evidence now N3 + N10 + N10b (three structurally distinct patterns, below); (iii)
the specialization semicontinuity step (KT p. 675's argument re-run on the chart). Both
attack routes factor through the discharge without loss.

**(K-bare-c)** mirrors `hbareSplit` (weakest-precondition; the implication may ignore the
given witness — its truth follows from the bare conjecture at `G`). Evidence: gate N8
(below) — and note the specialization glue *runs* at the fully degenerate contracted input
(the 3-parallel class's target-rank realizations are provably all coincident-cluster: two
distinct hinges through both points force coincident points, then coincident panels — the
W5-L5 forcing).

**`hnoGood` is a branch-arm, NOT a crisp kernel** — it carries the full IH, so per the
(K)-full rejection rationale it must not be treated as a discharge-ready research kernel;
it is the honest placeholder for branch 4 pending the identification recon below. Do not
build a discharge against it before that recon re-pins it. *(Re-pinned 2026-07-30 by the
L4 recon: superseded by the NARROWED `hnoGood'` + the buildable co-1 identification leaf
— see §"W4-L4 identification recon".)*

**W4-B — the feasibility-based L7b sibling (buildable leaf).** Statement = L7b
(`hasGenericPencilRealization_of_independent_pencilRow_target`) with `hcard`/`htf` replaced
by `hfeas : PencilNondegFeasible K G` (spike-elaborated). The contract habitat *has*
triangles (a triangle is proper rigid at `4 ≤ |V|` — the arm's own entry condition), so
L7b is unusable as landed; but its `htf` is consumed only through the two `Witness.lean`
somewhere-producers (`exists_coord_linearIndepOn_pencilChartPoint_perBody`/
`_adjacentPair`), which *construct* point-LI seeds from nothing. With feasibility in hand
the witness itself supplies every point condition, transported to the chart by the landed
re-seed (`exists_pencilSeed_of_nondeg`); the one new brick is sourcing those conditions
**at `hEsc`'s own `hubSel`** (the re-seed reproduces at the witness's selectors; a
per-body slot-transport — same arity-dispatch pattern as `Engine.lean`'s landed sweeps,
`pencilChartPoint` is per-body local — is the flagged risk, est. small). Everything else
is L7b's body verbatim (engine call, WF reconstruction, `fillNbr` re-choice, rank pinch).

**W4-A — the non-simple bare producer (buildable leaf; KT Lemma 6.2 mirror,
minimality-free).** `¬Simple` + loopless gives a parallel pair; the 2-body pair subgraph is
proper rigid at `3 ≤ |V|` (the landed `isKDof_zero_of_parallel_pair` + the panel 6.2's own
`H′` construction pattern); contract it (`rigidContract_deficiency_eq` preserves the
deficiency, so targets differ by exactly `6`); bare IH at the contraction; un-contract with
**shared data** — both endpoints inherit `(pt₂(v*), Π₂(v*))`, old hinges keep their
extensors with endpoints re-routed (cross-incidences are free: the data is literally
shared; a third parallel edge, a *loop* at `v*` in the contraction, re-routes the same
way), and the class itself gets two independent lines through `pt*` in `Π*` (the W1
parallel-pair move). New bricks: the glue construction + `HasPencilPanelRealization` proof
(cut-arm assembly style), and the **motions-collapse rank brick**: with two
independent-line hinges on the pair, any glued motion has `S(x) = S(y)` (the two
`hingeRowBlock`s' kernels meet only in equality), so glued motions ≅ contracted motions
and `rank = 6 + rank(contracted)`; the `≤ target` direction is free (the universal
partition bound). Bounded, est. 2–3 commits; no kernel.

**Verdict (d) — the vertex-removal branch is real, nonempty, and holds the W4
discriminating instance; its identification is the one genuinely unshaped question.**
`C4+x,y` (the §W4-route cluster instance) is simple, feasible (hubs `{1, 3}` nonadjacent,
triangle-free — the landed L6b headline), has proper rigid subgraphs, and **every**
contraction is non-simple, provably: every rigid subgraph on ≥ 2 vertices contains both
`1` and `3` (deleting either leaves a star, a forest — nothing rigid), and every outside
body is adjacent to both, so ≥ 2 edges always merge into a parallel pair at `v*`. So
branch 4 cannot be dodged. On it, the KT-6.5 *shape* (a degree-2 vertex `v` with `G − v`
rigid) does hold at this instance (`v = x`, `G − x = C4+y`), and gate N9 (below) confirms
the pencil vertex-removal route end-to-end: IH at `G − x` attains 24/24, the re-add
(`pt(x)` on `Π(1) ∩ Π(3)`, hinges the forced joining lines) attains 30/30 — with a genuine
in-stratum failure locus, `pt(x) ∈ line(pt(1), pt(3))` capping rank at exactly 29
(deliberate control), excluded by precisely the output motive's fourth conjunct at `x`.
The geometric re-add is therefore the landed steering pattern (L5-cut-v /
`exists_isNondegPencilRealization_induce_promotedNormal_of_pendant_deg3`, plus the panel
h65's triple-LI det factor's pencil analogue) — bounded once the branch's combinatorics is
pinned. What is NOT known, and is the next recon's charter (**W4-L4**): the
minimality-free identification — both landed 6.5/6.6 lemmas consume `IsMinimalKDof n 0`
(verified against the bodies), the pencil habitat has no minimality, and the trigger is
broader (non-simple **or infeasible** contraction, no KT analogue for the second
disjunct). Open sub-questions there: does the branch always present a degree-2 vertex `v`
with `def(G − v) = def(G)` (the (K-bare) gate's `C₅ → P₄` warning shows vertex deletion
does not preserve deficiency in general)? and the `G − v` feasibility interface (the
cut-arm demotion gap; the landed input-steering pattern is the expected fix). Do NOT
assume KT Claim 6.6 transfers.

**Numerics index (this recon; exact-ℚ, tracked `notes/scripts/w4/hybrid_gates.py`, seed
fixed, reproduce `python3 notes/scripts/w4/hybrid_gates.py 6`).** All targets certified
against the exact partition deficiency; pencil-witness conjuncts verified per sample; the
universal `rank ≤ target` bound makes mod-p/exact agreement one-sided (the scripts use
exact ℚ throughout here).

| # | gate (instance, kernel shape probed) | result |
|---|---|---|
| N8 | K4 via triangle contraction ((K-bare-c): coincident-cluster contracted input, specialization glue) | contraction 6/6; hybrid **18/18** in 6/6 samples |
| N9 | `C4+x,y` via vertex removal (branch 4; also the first direct truth sample of the conjecture at the discriminating instance — §R2 only bounded it) | `C4+y` **24/24**, extended **30/30** in 6/6; collinear control: `pt(x) ∈ line(pt1, pt3)` gives exactly **29** (the fourth-conjunct locus) |
| N10 | `C4 + x∼1, y∼2, x∼y` via C4 contraction ((K-c): simple + feasible contraction; two *distinct-anchor* boundary panels — the first pattern beyond N3's single cluster) | triangle IH 12/12; hybrid **30/30** in 6/6 |
| N10b | `C4 + x∼1, y∼1, x∼y` (forced boundary panel: body 1's panel = `plane(pt₁(1), pt₂(x), pt₂(y))`, no genericity survives at it) | triangle IH 12/12; hybrid **30/30** in 6/6 |

Remainder (ii)'s evidence now spans three structurally distinct boundary patterns
(single-cluster N3, free two-anchor N10, forced-panel N10b) — per the pinned
numerics-first method, further patterns stay numerically explorable per-instance inside
(K-c)'s discharge.

**Honest scope caveats.** Every gate instance has `def = 0` at both `G` and the contracted
graph — deficient-habitat contraction instances are unprobed (the same count-independent
first-gate scope the (K-bare) arc later had to widen); the gates test the *hybrid at the
specialization-flavored family point*, not the chart-generic transfer (that is (K-c)-(iii)'s
research content); and `hnoGood`'s shape is deliberately coarse (see above).

**Ordered leaf list (W4-L*).**

- **W4-L1** (buildable now): W4-A, the non-simple bare producer + its two bricks
  (shared-data un-contraction glue; motions-collapse rank). 2–3 commits.
- **W4-L2** (buildable now): W4-B, the feasibility-based L7b sibling (one flagged small
  brick: somewhere point-conditions at an arbitrary correct `hubSel` from a nondeg
  witness). 1–2 commits.
- **W4-L3** ~~(after L1/L2): the dispatch skeleton `pencilPair_of_properRigid` (spiked
  above, compiles modulo the leaves/kernels)~~ **RESHAPED 2026-07-30 (L4 recon)** — the
  canonical skeleton is now L3′ in §"W4-L4 identification recon" (adds the ¬2EC cut-arm
  reuse and the co-1 dispatch; carried set changes).
- **W4-L4** (recon) — **FIRED 2026-07-30, verdict in §"W4-L4 identification recon"**:
  minimality trace complete, the feasibility-for-minimality trade closes the co-1 case
  minimality-free (buildable leaf W4-L4b), the residual narrows to `hnoGood'`
  (0 search candidates).
- **W4-L5** (build, after L4b): the vertex-removal geometric leaf — N9's construction in
  Lean (forced joining-line hinges, `pt(v)` steered off the failure line + promoted
  conditions), the L5-cut-v / h65 steering pattern on `G − v`'s chart. Interface now
  PINNED as the `hremove` producer shape (§"W4-L4 identification recon").
- **Kernels (K-c) / (K-bare-c)**: carried (the hK/hbareSplit posture); discharge research
  as recorded above, after (or alongside) the (K)/(K-bare) work they share the device
  extension with.

**Adjudication options (user). ADJUDICATED (2026-07-30, verbatim): "B: L4 recon
first"** — settle the W4-L4 minimality-free 6.5/6.6-identification question BEFORE
building L1→L3; options A (build now, kernels carried) and C (deficient-habitat numerics
first) are NOT commissioned now. The L4 recon ran the same day — verdict, the re-pinned
carries, and the L1–L3 reshape in §"W4-L4 identification recon" below (the leaf list
above is superseded in part by that section's restatement).

### W4-L4 identification recon (2026-07-30): minimality-free 6.5/6.6 — the feasibility trade, the co-1 dispatch, the narrowed residual

Commissioned by the user's "B: L4 recon first" adjudication (verbatim; options block
above). Question: can the KT Lemma 6.5 / Claim 6.6 identification be re-derived
minimality-free for the pencil habitat's broader trigger (contraction non-simple OR
infeasible)? Methods: the two landed identification lemmas' proof bodies read
line-by-line (`Induction/Contraction.lean:1004`
`exists_degree_two_removeVertex_of_no_simple_contraction`, `:1171`
`deficiency_eq_zero_of_simple_rigid_no_simpleContraction`); their input bricks verified
minimality-free against source (`exists_maximal_induced_isProperRigidSubgraph`,
`Deficiency.lean:978`; `exists_isLink_pair_of_rigidContract_not_simple`,
`Contraction.lean:870`; `removeVertex_deficiency_ge`, `SplitOffDeficiency.lean:405`;
`deficiency_le_deficiency_of_le_vertexSet_eq`, `Deficiency.lean:930`;
`two_le_degree_of_isKDof_zero`, `Deficiency.lean:1306`); a `lake env lean` spike (the
identification-lemma statement AND the full reshaped skeleton compiled, `sorry`-bodied
leaves only; scratch deleted); a two-run combinatorial search probe (tracked,
`notes/scripts/w4/no_good_search.py`). No new external citations (KT Claim 6.6, p. 676,
consumed as previously verified).

**Verdict 1 — the minimality trace.** `:1004` consumes `IsMinimalKDof n 0` at exactly
TWO points, both in its tail: step 4b, `eq_of_isMinimalKDof_of_le_of_vertexSet_eq_of_
isKDof` (forcing `G = G''`, which is what buys `deg_G(v) = 2` and `G − v = G′`), and
step 5, `subgraph_minimality` (packaging `(G − v).IsMinimalKDof n 0` — consumed only by
the *panel* IH's minimality interface, which the pencil IH does not have). Steps 1–4a —
the maximal induced-saturated extraction, the parallel-pair extraction from
non-simplicity, the two-`addEdge` carrier `G''` with `G'' − v = G′` and
`def(G'') = 0`, and the maximality argument forcing `V(G'') = V(G)` — are entirely
minimality-free (every input brick verified). `:1171` consumes minimality ONLY in its
final line (`hG.deficiency_eq`, reading `k = def(G)`) — its own docstring's claim, now
verified against the body; a minimality-free sibling concluding `G.deficiency n = 0` is
an L7c-1-grade verbatim-prefix extraction (not separately needed below — the co-1 route
subsumes it).

**Verdict 2 — the feasibility-for-minimality trade (the recon's key finding).** In the
pencil habitat, the `hcard` bound (from `PencilNondegFeasible K G` via the landed
`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization`) replaces minimality for the
degree-2 conclusion. Let `H` be proper rigid with `v ∉ V(H)` and `eₐ : v–a`,
`e_b : v–b` into `V(H)`. Any third `G`-edge at `v` goes to some `w ∈ V(H) ∖ {a, b}`
(loopless; a repeat of `a`/`b` is a parallel pair, killed by `G.Simple`) — but then
`closedHubNbhd_G(v) ⊇ {v, a, b, w}` has FOUR members: `v` is a hub (three edges), and
each of `a, b, w` has `H`-degree `≥ 2` (`two_le_degree_of_isKDof_zero` at the rigid `H`,
`2 ≤ |V(H)|` from `IsProperRigidSubgraph`) plus the `v`-edge, so `G`-degree `≥ 3` —
contradicting `hcard`. Hence `deg_G(v) = 2` exactly, with no minimality anywhere.

**Verdict 3 — the co-1 reformulation: the identification decouples from contractions.**
The right dispatch is on `∃ H` proper rigid with `|V(H)| + 1 = |V(G)|` (a **co-1** rigid
subgraph), not on contraction non-simplicity:

- *Co-1 present:* `v` := the unique outside vertex; `deg_G(v) ≥ 2` (2EC, available by
  the skeleton's branch-0 below); `deg_G(v) = 2` by Verdict 2; carrier
  `G'' := (H.addEdge eₐ v a).addEdge e_b v b ≤ G` spanning with `G'' − v = H` (the
  landed `:1004` step-3 plumbing verbatim) gives `def(G'') = 0`
  (`removeVertex_deficiency_ge` + `def(H) = 0`), hence `def(G) = 0`
  (`deficiency_le_deficiency_of_le_vertexSet_eq`) and `def(G − v) = 0` (`H ≤ G − v`
  spanning). Simple ✓ by `mono`. **Every brick is landed**; the pinned leaf
  (spike-elaborated) is

  ```lean
  theorem exists_degree_two_of_co1_rigid [DecidableEq β] [Finite α] [Finite β]
      {G : Graph α β} (hSimple : G.Simple) (hV3 : 3 ≤ V(G).ncard)
      (h2ec : G.TwoEdgeConnected)
      (hcard : ∀ w ∈ V(G), (G.closedHubNbhd w).ncard ≤ 3)
      {H : Graph α β} (hH : H.IsProperRigidSubgraph G 3)
      (hco1 : V(H).ncard + 1 = V(G).ncard) :
      ∃ (v a b : α) (eₐ e_b : β), a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ eₐ ≠ e_b ∧
        G.IsLink eₐ v a ∧ G.IsLink e_b v b ∧
        (∀ e x, G.IsLink e v x → e = eₐ ∨ e = e_b) ∧
        G.deficiency 3 = 0 ∧ (G.removeVertex v).deficiency 3 = 0 ∧
        (G.removeVertex v).Simple ∧ v ∈ V(G)
  ```

  This is leaf **W4-L4b** (buildable now, 1 commit).
- *The bridge to KT's trigger:* the maximal `G′`'s contraction being non-simple
  IMPLIES a co-1 rigid subgraph exists, minimality-free — steps 1–4a produce
  `V(G'') = V(G)` with `G'' − v = G′`, so `G − v ⊇ G′` is spanning on `V(G) ∖ {v}`,
  `def(G − v) ≤ def(G′) = 0`, and `G − v` is itself a co-1 proper rigid subgraph. So
  the co-1 dispatch **subsumes the entire non-simple disjunct** of the broader trigger;
  KT Claim 6.6's own carrier machinery survives as the bridge's proof, with its two
  minimality points replaced by Verdict 2 + the deficiency computation. (Conversely a
  co-1 subgraph's contraction is always non-simple at `deg_G(v) ≥ 2` — two vertices,
  parallel `v–v*` edges — so co-1 ⟺ maximal-contraction-non-simple in the 2EC habitat;
  prose only, the dispatch needs one direction.)

**Verdict 4 — the residual (`hnoGood` → `hnoGood'`, NARROWED).** With co-1 dispatched,
the carried branch shrinks to: `G` simple, 2EC, feasible, `∃`-rigid, **no co-1 rigid
subgraph**, and no `(H, r)` with contraction Simple ∧ Feasible. Its recorded structure:
every maximal induced-saturated proper rigid `G′` there has a provably **simple**
contraction (non-simple would produce a co-1 via the bridge — contradiction), hence
infeasible by the trigger; and infeasibility's `¬hcard` mechanism provably localizes AT
`v*` (an outside vertex `w` adjacent to `v*` loses its unique `V(G′)`-neighbour `u` —
always a `G`-hub, since `deg_{G′}(u) ≥ 2` plus `w`'s edge — and gains at most `v*`, so
off-`v*` closed hub-neighbourhoods stay `≤ 3`; a 4-member set needs `v*` hub with `≥ 3`
hub outside-neighbours). Honest caveat: `PencilNondegFeasible` has no combinatorial
characterization — landed-sufficient is `hcard ∧ triangle-free` (L6b) plus the spanning-
`C₃` witness (L7c-3); landed-necessary is `hcard` and no-2-hub-triangle — so a **middle
zone** (e.g. `hcard` graphs with only `≤ 1`-hub triangles beyond `C₃`) is undecided by
landed lemmas, and the residual's trigger is a genuinely geometric predicate. The
narrowed carry (spike-elaborated, still IH-carrying — a branch-arm, not a discharge-ready
kernel):

  ```lean
  hnoGood' : ∀ G : Graph α β, G.Simple → 3 ≤ V(G).ncard →
    G.TwoEdgeConnected → PencilNondegFeasible K G →
    (∃ H : Graph α β, H.IsProperRigidSubgraph G 3) →
    (∀ H : Graph α β, H.IsProperRigidSubgraph G 3 → V(H).ncard + 1 < V(G).ncard) →
    (∀ (H : Graph α β) (r : α), H.IsProperRigidSubgraph G 3 → r ∈ V(H) →
      ¬ ((G.rigidContract H r).Simple ∧ PencilNondegFeasible K (G.rigidContract H r))) →
    (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
    HasGenericPencilRealization K 3 G
  ```

**Verdict 5 — residual inhabitedness: 0 candidates found; vacuity CONJECTURED, not
proven.** Search probe (`notes/scripts/w4/no_good_search.py`, two runs). Run 1 (coarse
two-way proxy, candidate-OVER-inclusive since provably-good was under-approximated):
full coverage of families A1 (cycle + 3 anchored hub gadgets, the `¬hcard`-at-`v*`
mechanism; 3267 instances) and A2 (cycle + anchored adjacent pair, the triangle
mechanism; 1170) + 2000 sparse randoms → exactly ONE candidate, `B#351` (two adjacent
degree-4 hubs joined by a hub edge + three length-3 paths) — dissolved on inspection:
contracting its rigid 6-vertex theta leaves the **spanning `C₃`**, simple and feasible
by the landed L7c-3 witness (the coarse proxy had treated every triangle as
not-provably-feasible). Run 2 (refined three-way classifier: provably-good /
provably-bad / middle-zone, `B#351` kept as a regression check, `|V| ≤ 13` cap): 4000
randoms + the two-hub-multi-path family C + capped A1/A2 → **0 candidates, strong or
middle**. Structural squeeze recorded: two hand constructions aimed at the residual both
collapsed (a C6+3-hub gadget — its `G − b` was rigid, i.e. co-1; a C5+pair gadget — a
small `C₄` subgraph had a simple + provably-feasible contraction), and the two-hub-long-
path family always yields a good contraction through "contract everything but one path"
(the leftover is a `C₃`/`C₄`/..., provably feasible). **Conjecture (open):** the
residual habitat is empty — every simple 2EC feasible graph with a proper rigid subgraph
has a co-1 rigid subgraph or a Simple∧Feasible contraction. If proven, `hnoGood'` is
vacuously dischargeable; until then it is carried as pinned. Do NOT treat the search as
proof; the middle zone additionally means a true inhabitant could be missed by the
proxies in either direction.
**REFUTED 2026-08-02** — the conjecture is FALSE (an explicit `|V| = 19` inhabitant, both
feasibility verdicts landed-lemma-certified; the caps above were the blind spot). Current
argument state, the structure theorem that survives, and the routes out:
`notes/pencil/workbook/W4.md` §"`hnoGood'` vacuity".

**The reshaped skeleton (L3′) and the W4-L5 interface (`hremove`) — supersedes the
decomposition section's W4-L3 pin.** The skeleton `pencilPair_of_properRigid`
(spike-COMPILED end-to-end, `sorry`-bodied leaves):

0. `¬ G.TwoEdgeConnected` → reuse the landed cut arm wholesale
   (`pencilPair_of_not_twoEdgeConnected hD2 hn h2ec hIH`, `Pair2.lean` — signature
   verified; this is what puts 2EC in scope for every later branch, needed by both the
   co-1 identification and the residual's structure).
1. `¬ Simple` → generic vacuous; bare via W4-A (leaf W4-L1, unchanged).
2. `Simple ∧ ¬ Feasible` → generic vacuous; bare via `hbareContract` at any `(H, r)`
   (kernel unchanged).
3. `Simple ∧ Feasible`: build the generic result ONCE (`⟨fun _ _ => hgen,
   hasPencilRealization_of_generic hgen⟩`), by:
   - co-1 rigid subgraph exists → W4-L4b, then the vertex-removal producer `hremove`
     (the W4-L5 leaf's pinned interface — carried as a hypothesis until W4-L5 lands):
     from the habitat + the identification's outputs (`deg`-2 closure clause,
     `def(G) = 0 = def(G − v)`) + the IH, produce `HasGenericPencilRealization K 3 G`;
   - else `∃ (H, r)` contraction Simple ∧ Feasible → IH generic → `hKc` → W4-B
     (leaf W4-L2, unchanged);
   - else → `hnoGood'` (the antecedent plumbing from the two `by_cases` compiles —
     the no-co-1 strict bound comes from `Set.ncard_lt_ncard` on `V(H) ⊂ V(G)` plus
     the co-1 case exclusion).

**Re-pinned ordered leaf list (canonical; supersedes the decomposition section's).**

- **W4-L4b** (buildable now, 1 commit, all bricks landed): the co-1 identification
  lemma above. Recommended FIRST build of the arc (cheapest, and it certifies the
  trade that everything else leans on).
- **W4-L1** (buildable now, unchanged): W4-A, the non-simple bare producer.
- **W4-L2** (buildable now, unchanged): W4-B, the feasibility-based L7b sibling.
- **W4-L3′** (after L4b/L1/L2): the reshaped skeleton + successor restatement, carrying
  `hKc`, `hbareContract`, `hnoGood'`, and `hremove`; blueprint nodes in the same commit.
- **W4-L5** (its own arc, the largest build; before or after L3′): discharge `hremove` —
  the N9-validated re-add (forced joining-line hinges, `pt(v)` on `Π(a) ∩ Π(b)` steered
  off `line(pt(a), pt(b))`), the L5-cut-v / h65 steering pattern on `(G − v)`'s chart;
  its inner obligations: `G − v` feasibility for the IH's generic half (the demotion
  gap at the two neighbours — the landed input-steering pattern) and the output
  conjuncts at `v` and its neighbours.
- **Kernels** `hKc` / `hbareContract`: carried, unchanged. **`hnoGood'`**: carried,
  narrowed; ~~its research options are (i) prove the vacuity conjecture … or (ii) attack
  it directly~~ — option (i) is **REFUTED** (2026-08-02, `notes/pencil/workbook/W4.md`
  §"`hnoGood'` vacuity"); the live options are now that section's routes 1–3.

## Higher-`d` note (orientation only, per the phase-open decision)

The pencil stratum generalizes: hinges at a body contained in a
hyperplane *and* containing a common point; the polarity still swaps
the two conditions, so the stratum is self-dual at every `d`, and the
chain analysis carries over (only chain ends get pinned). The
between-strata hierarchy of `notes/IdeaBacklog.md` Tier A (hinges
in/through a common `j`-flat) meets the same three open cores; nothing
about `d > 3` looks easier. Not an R1–R3 deliverable; recorded to
close the "may note whether the question generalizes" flag.

## Citations (verified this session against the `.refs` copy)

Pointers re-read and verified by the 2026-07-24 W3–W5 route recon
against the same `.refs` copy: p. 670 (the Theorem-5.6 strip-extend
proof — rank transfer by motion monotonicity alone), pp. 674–675
(Lemma 6.3 eq. (6.6) fresh connecting hinges; Claim 6.4's specialization
`Π₁(v) := Π₂(v*)` + algebraic-independence argument), p. 684 (Claim
6.11, Lemma 4.3(ii) input `|B′ ∩ ãb| < 5`), pp. 690–691 (the `M₁/M₂/M₃`
candidates eq. (6.42), Claim 6.12, eq. (6.44), the four-point span
proof). The W5 design pass re-verified p. 684 and additionally records
that Claim 6.11's proof consumes minimality a second time ("Gᵥ is
minimal by Lemma 3.3", feeding eq. (6.22)) — the §W5 verdict-5 finding.

- Katoh, Tanigawa, *A proof of the molecular conjecture*, Discrete
  Comput. Geom. **45** (2011). Pointers read and verified this pass:
  §5.1 nonparallel/generic device p. 668; Lemma 5.2 p. 669; Lemma 5.3
  pp. 669–670; Theorem 5.5/5.6 and the strip-extend proof p. 670;
  molecular duality discussion + Corollary 5.7 p. 671; case split
  p. 671; Lemma 6.1 p. 672; Lemma 6.2 pp. 673–674; Lemma 6.3 + Claim
  6.4 pp. 674–675; Lemma 6.5 + Claim 6.6 p. 676; Lemmas 6.7/6.8,
  eq. (6.12), Claim 6.9 pp. 677–679; §6.4/Lemma 6.10 sketch
  pp. 680–682; Claim 6.11 p. 684; eqs. (6.29)/(6.30) p. 686;
  eqs. (6.31)–(6.33) p. 687; M₁/M₂/M₃ + eq. (6.42) + Claim 6.12
  p. 690; eqs. (6.44)/(6.45) + the four-point span proof p. 691;
  §6.4.2 Lemma 6.13 chain statement + eqs. (6.46)–(6.53) pp. 692–693.
- The Maxwell-lifting reading of the coplanar deficiency (§R2.3) is a
  classical parallel-drawing/lifting correspondence (Maxwell; see
  Whiteley, *Matroids and rigid structures*, in *Matroid Applications*,
  1992, for the standard treatment) — used here only as a counting
  heuristic confirmed numerically, not as a cited theorem.

## Lean-track design pass (2026-09-15): checklist items 1–2 — girth lemmas and the consumed-shape normal form

**Status: PINNED — red nodes landed**, `blueprint/src/chapter/pencil.tex` §*Girth and
degree-two chains under no proper rigid subgraph* (`sec:pencil-girth-chain`, seven nodes:
`def:girth`, `lem:pencil-short-cycle-spanning`, `lem:pencil-girth-of-hub`,
`lem:pencil-closed-nbhd-girth-five`, `lem:pencil-chain-walk-extension`,
`lem:pencil-degree-two-chain`, `lem:pencil-chain-side-connected`,
`lem:pencil-chain-side-distance`). No Lean is built. Every signature below **typechecked in a
scratch file** against HEAD `91515fd9` (`lake env lean`; imports
`Molecule/Pencil/Motive` + `Induction/ForestSurgery/ChainExtraction`; bodies `sorry` in the
scratch only, never committed). `GirthGE.mono` / `GirthGE.anti` were *proved* in-spike (one
line each). **No leaf carries a crux as a hypothesis** — each is a finite combinatorial
statement whose proof is the whole content.

### The question and the consumer

`hbareSplit` (`Molecule/Pencil/Escape.lean:573–579`; `hK` at `:562–572` has the same graph
hypotheses): `G.Simple → 5 ≤ V(G).ncard → G.TwoEdgeConnected →
(∀ H, ¬ H.IsProperRigidSubgraph G 3) → G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a →
G.IsLink e_b v b → (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → …`. The informal consumers are the
S-mark brief (`notes/attacks/smark/brief.md` §3 *Consumed shape*, §6 idea 1) and the
2026-09-15 review (`notes/pencil/workbook/attack-smark.md` S10(iii)). Every claim below was
derived from the definition **bodies** (`IsProperRigidSubgraph`, `Deficiency.lean:483`;
`PencilHub`/`closedNbhd`, `Motive.lean:73,95`; `TwoEdgeConnected`, `Deficiency.lean:1166`;
`CycleData`, `Operations.lean:3204`; `isKDof_zero_of_cycle`, `Deficiency.lean:743`;
`cycle_isProperRigidSubgraph`, `Operations.lean:1073`), not from docstrings or the briefs.

### Verdicts (read these first)

- **V1 — cycle carrier: `Fin m` data, and a *predicate* `Graph.GirthGE G g`, not a number.**
  Every producer and consumer of cycles in the tree is `Fin`-indexed
  (`isKDof_zero_of_cycle`, `cycle_isProperRigidSubgraph`, `CycleData`, `ChainData`,
  `exists_cyclic_data_of_closed_path`); the `apnelson1/Matroid` package's `Graph.IsCycle`
  (`Minimal (¬ IsForest)`, a *graph* predicate) and `IsCyclicWalk` (on `WList`) would need a
  circuit/walk ↔ `Fin` bridge at every use for no consumer benefit, and mathlib's
  `SimpleGraph.girth : ℕ∞` is on the wrong carrier. Both consumed facts are about *specific*
  short cycles, so the predicate form `g ≤ m` for every cycle is what gets used;
  `egirth : ℕ∞` (`⨅` over cycles) is a one-line wrapper if a number is ever needed.
  Divergence to state on the def node: only cycles on `≥ 3` vertices are counted (loops and
  parallel pairs are not) — identical to the usual girth on the simple multigraphs every
  consumer supplies. The walk ↔ `Fin` bridge already exists in one direction
  (`chainData_of_isPath`, `exists_cyclic_data_of_closed_path`) for the proofs that want it.
- **V2 — chain carrier: `WList` paths in ∃-statements; no new record.** The only chain
  *builder* in the tree is walk-based (the E2d ladder, `ChainExtraction.lean`), the clauses the
  consumer wants (connectivity of `G − chain`, distance inside it) are upstream *graph/walk*
  notions (`Graph.Connected`, `Graph.eDist`, `Graph.deleteVerts` = `G - X`), and no Lean
  consumer exists yet to dictate a record's field shape — the `ChainData.d_eq` lesson (a field
  pinned to one consumer's need). A `HubChainData` record (a `ChainData` without `d_eq`, hub
  ends) is deferred until the composition lemma is formalized; `chainData_of_isPath` is the
  template for minting it then.
- **V3 — SURPRISE: the review's normal form is missing a case.** The maximal degree-2 chain
  through `v` can close at a *single* hub `w` — a cycle of length `m + 1 ≥ 7` hanging at a **cut
  vertex** — and this is inside `hbareSplit`'s habitat. Witness: two 7-cycles sharing one
  vertex (`|V| = 13`): simple, 2-edge-connected (an edge cut must cut one of the two 2EC
  cycles), no proper rigid subgraph (every proper subgraph is a forest or has `|E| ≤ |V|`, so its
  deficiency is `≥ |V| − 6 > 0` at `|V| ≥ 7` and `≥ |V| − 1 > 0` at `|V| ≤ 6`), and every
  degree-2 vertex has a degree-2 neighbour. The S-mark Lemma is stated for a 2-separation of a
  **2-connected** `G` (brief §1) and does not apply; the brief's induction case (d) (cut vertex)
  is the informal owner, but the §3 *Consumed shape* says the ends are a 2-cut `{w, v}`. **The
  normal form is therefore a trichotomy** (cycle / cut-vertex closure / two-hub chain) —
  `lem:pencil-degree-two-chain` states all three, and a Lean consumer of `hbareSplit` must
  dispatch the middle one to a cut-vertex composition. Owner of the informal amendment: the
  attack track, on the PI's call (*Open* below).
- **V4 — the brief's `w ≁ v` holds only for `m ≤ D − 2` (`= 4`).** What girth gives is
  `dist_{G − chain}(w, v) ≥ D − m` (`lem:pencil-chain-side-distance`); a direct `wv` edge is a
  side path of length `1`, excluded exactly when `D − m ≥ 2`. For `m ≥ 5` adjacency is allowed
  — harmless for the arithmetic (S10: `m ≥ 5` needs nothing), but the pinned statement must not
  claim it unconditionally.
- **V5 — "girth ≥ 7 unless `G` is a 5- or 6-cycle" sharpens to a hub-or-cycle split.** *Any*
  vertex of degree `≥ 3` forces girth `≥ D + 1 = 7` (`lem:pencil-girth-of-hub`: a spanning
  short cycle plus a third edge at the hub has a chord, and the chord's two shorter cycles are
  non-spanning); with no such vertex, 2EC + degree 2 everywhere makes `G` a cycle of *any*
  length `≥ 5` (`Nonempty G.CycleData`, `CycleData.vertexSet_ncard` gives `|V| = m`), and
  `C₇, C₈, …` are in the habitat too. The review's sentence is true but the consumer's case
  split is *hub or cycle*, not `|V| ≤ 6 or not`; in the cycle case the disjunct
  `¬ PencilHub a ∨ ¬ PencilHub b` is automatic.
- **V6 — `|N[v] ∩ N[h]| ≤ 2` needs neither hubness nor `G.Simple`**: girth `≥ 5` and `v ≠ h`
  suffice (three shared members force a triangle if `v ~ h`, a 4-cycle otherwise; edge
  distinctness comes from distinct endpoint pairs). Stated for arbitrary distinct vertices.
- **V7 — placement.** `Deficiency.lean` (3535 LoC) and `Operations.lean` (3334) are far past
  the ~1500-LoC tripwire, so the honest homes are **two new files**:
  `CombinatorialRigidity/Molecular/Induction/Girth.lean` (G1–G3; imports
  `Induction/Operations` for `exists_isLink_not_eq_of_three_le_degree`) and
  `CombinatorialRigidity/Molecular/Induction/ForestSurgery/MaximalChain.lean` (M1–M4′; imports
  `ForestSurgery/ChainExtraction` and `Induction/Girth`). G4 is about `closedNbhd` and lives
  with it in `Molecule/Pencil/Motive.lean` (1194 LoC), which gains `import …Induction.Girth`.
  Import-cone check (spike, `Motive` alone): `cycle_isProperRigidSubgraph`,
  `exists_splitOff_data_of_degree_eq_two_of_twoEdgeConnected` and `isLink_eq_of_degree_eq_two`
  all resolve, so the pencil cone already contains `Operations`, `Reduction` and
  `ChainExtraction` — neither new file grows it.

### Leaf decomposition (dependency order; each signature compiler-checked)

Ratings are S/P/B per `.claude/commands/coordinate-phase.md` *Rate the task*; S is `1`
everywhere below because the signatures are pinned here.

**G1** (`Girth.lean`, the first build) — the definition and its two monotonicities.

```lean
/-- `G` has girth at least `g`: no cycle on `m` vertices with `3 ≤ m < g`. -/
def Graph.GirthGE (G : Graph α β) (g : ℕ) : Prop :=
  ∀ ⦃m : ℕ⦄ (hm : 3 ≤ m) ⦃vtx : Fin m → α⦄ ⦃edge : Fin m → β⦄,
    Function.Injective vtx → Function.Injective edge →
    (∀ i : Fin m, G.IsLink (edge i) (vtx i) (vtx (i + ⟨1, by omega⟩))) → g ≤ m

theorem Graph.GirthGE.mono {G H : Graph α β} {g : ℕ} (hle : H ≤ G) (hG : G.GirthGE g) :
    H.GirthGE g          -- proved in-spike: fun _ hm _ _ hv he hl => hG hm hv he fun i => (hl i).of_le hle
theorem Graph.GirthGE.anti {G : Graph α β} {g g' : ℕ} (hgg : g' ≤ g) (hG : G.GirthGE g) :
    G.GirthGE g'         -- proved in-spike
```

Route: the cyclic successor is the tree's `⟨1, by omega⟩` idiom (`CycleData.link`,
`cycle_isProperRigidSubgraph`), so the def composes with those without re-indexing. Blueprint:
`def:girth`. Rating S1/P1/B1.

**G2** (`Girth.lean`) — short cycles are spanning under no proper rigid subgraph.

```lean
theorem Graph.range_vtx_eq_vertexSet_of_cycle_of_noRigid [Finite α] {G : Graph α β} {n : ℕ}
    (hD : 3 ≤ bodyBarDim n) (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n)
    {m : ℕ} (hm : 3 ≤ m) (hmD : m ≤ bodyBarDim n)
    {vtx : Fin m → α} {edge : Fin m → β}
    (hvtx : Function.Injective vtx) (hedge : Function.Injective edge)
    (hlink : ∀ i : Fin m, G.IsLink (edge i) (vtx i) (vtx (i + ⟨1, by omega⟩))) :
    Set.range vtx = V(G)
```

Route: `H := (G ↾ Set.range edge)[Set.range vtx]` (mathlib `Graph.restrict` then
`Graph.induce`; `G.induce` alone is wrong — it keeps chords, and `isKDof_zero_of_cycle` needs
`E(H) = range edge` exactly). `H ≤ G` by `(induce_le hsub).trans restrict_le`;
`V(H) = range vtx` by `vertexSet_induce`; `E(H) = range edge` from `edgeSet_induce` + the
restrict link characterization (`⊇` from `hlink`, `⊆` since every kept edge is some `edge i`);
`H.IsKDof n 0` by `isKDof_zero_of_cycle hD hm hmD hedge`; `2 ≤ |V(H)|` by
`Set.ncard_range_of_injective hvtx` + `hm`; then `hnp H` refutes `range vtx ⊂ V(G)`, and
`range vtx ⊆ V(G)` (`(hlink i).left_mem`) closes with `ssubset_of_ne`. Template:
`cycle_isProperRigidSubgraph`'s body (`Operations.lean:1073`), which does the same with
`G.induce` under a degree-2 closure. Blueprint: `lem:pencil-short-cycle-spanning`. Rating
S1/P2/B1 → sonnet.

**G3** (`Girth.lean`) — a vertex of degree `≥ 3` forces girth `≥ D + 1` (the chord argument).

```lean
theorem Graph.girthGE_of_noRigid_of_three_le_degree [Finite α] [Finite β] {G : Graph α β}
    [G.Simple] {n : ℕ} (hD : 3 ≤ bodyBarDim n)
    (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n)
    {w : α} (hw : 3 ≤ G.degree w) :
    G.GirthGE (bodyBarDim n + 1)
```

Route: `intro m hm vtx edge hv he hl`; `by_contra` gives `m ≤ D`; G2 gives `range vtx = V(G)`,
so `w = vtx i₀`; `exists_isLink_not_eq_of_three_le_degree hw (edge i₀) (edge (i₀ - 1))` gives a
third edge `g : w — z`, `z = vtx j` (spanning); `g` is no `edge k` (`w` is an endpoint of
`edge k` only for `k ∈ {i₀, i₀ − 1}`, by `hv` + `IsLink.eq_and_eq_or_eq_and_eq`); `j ∉ {i₀ ± 1}`
(else `Simple.eq_of_isLink` makes `g` a cycle edge), `j ≠ i₀` (loopless); the arc
`vtx' k := vtx (i₀ + k)`, `k : Fin (a + 1)`, `a := (j − i₀ : Fin m).val`, with
`edge' k := if k < a then edge (i₀ + k) else g`, is a cycle on `a + 1 ≤ m − 1 < |V(G)|` vertices
with `3 ≤ a + 1 ≤ D`, non-spanning — G2 refutes it. **The `Fin`-arithmetic re-indexing of a
sub-arc across two moduli is the whole difficulty** (no precedent in the tree; the WList
alternative — `WList.cycleZip` as in upstream `circuitOn'`, rotate, `take`, close with `g`,
back through `exists_cyclic_data_of_closed_path` — is heavier). Blueprint:
`lem:pencil-girth-of-hub`. Rating S1/P3/B1 — the table maps this to sonnet; **recommend opus**
for the `Fin` cast work.

**G4** (`Motive.lean`, next to `ncard_closedNbhd_le_three_of_not_pencilHub`) — closed
neighbourhoods at girth `≥ 5`.

```lean
theorem _root_.Graph.ncard_closedNbhd_inter_le_two_of_girthGE [Finite α] {G : Graph α β}
    (hg : G.GirthGE 5) {v h : α} (hvh : v ≠ h) :
    (G.closedNbhd v ∩ G.closedNbhd h).ncard ≤ 2
```

Route: `by_contra`; `Set.two_lt_ncard_iff` gives three distinct members; at most two of them
are `v`, `h`, so a common neighbour `x ∉ {v, h}` exists; if `v ∈ N[h]` (i.e. `v ~ h`), the
cycle `![v, h, x]` / its three edges (distinct by endpoint pairs) violates `hg (m := 3)`; else
a second common neighbour `y ∉ {v, h, x}` exists and `![v, x, h, y]` violates `hg (m := 4)`
(`fin_cases` link checks as in `CycleData.ofCardThree`). Blueprint:
`lem:pencil-closed-nbhd-girth-five`. Rating S1/P2/B1 → sonnet. Independent of G2/G3 (needs
only G1).

**M1** (`MaximalChain.lean`) — the *uncapped* chain-walk builder, sourced from 2EC (the
E2d-4 `chainWalk_trichotomy` re-sourced and un-capped).

```lean
theorem Graph.exists_cycleData_or_closed_or_terminated_of_twoEdgeConnected [Finite α] [Finite β]
    {G : Graph α β} [G.Simple] (h2ec : G.TwoEdgeConnected)
    {P₀ : WList α β} (hP₀ : G.IsPath P₀) (hlen : 1 ≤ P₀.length)
    (hdeg : ∀ x ∈ P₀, x ≠ P₀.first → x ≠ P₀.last → G.degree x = 2)
    (hlast : G.degree P₀.last = 2) :
    Nonempty G.CycleData ∨
    (∃ C : WList α β, G.IsCyclicWalk C ∧ P₀.IsPrefix C ∧ 3 ≤ G.degree C.first ∧
      (∀ x ∈ C, x ≠ C.first → G.degree x = 2)) ∨
    (∃ P : WList α β, G.IsPath P ∧ P₀.IsPrefix P ∧
      (∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2) ∧ 3 ≤ G.degree P.last)
```

Route: strong induction on `V(G).ncard − P.length` (a path's vertices are `Nodup` and lie in
`V(G)`, so `P.length + 1 ≤ V(G).ncard` — the natural cap replacing E2d-4's `n − P.length`);
at `P.last`: degree `≥ 3` → third disjunct; else degree `= 2`
(`two_le_degree_of_twoEdgeConnected` — `2 ≤ |V|` from the path's two distinct ends), exit edge
via `exists_splitOff_data_of_degree_eq_two_of_twoEdgeConnected`; far end `y ∉ P` → extend
(`cons_isPath_iff`-style append at the end, as E2d-4); `y ∈ P` → `y = P.first` (an interior
vertex has both edges on `P` by `isLink_eq_of_degree_eq_two`; `y = P.last` is a loop): if
`G.degree P.first = 2` then `cycleData_of_closed_path` (needs `2 ≤ P.length` — a length-1
closing is a parallel pair, excluded by `G.Simple`; `Preconnected` from
`preconnected_of_twoEdgeConnected`) → first disjunct; else the closed walk is the second
(`IsWalk.isCyclicWalk_of_closed_nodup`). Template: `chainWalk_trichotomy`
(`ChainExtraction.lean:465–727`) — the same case skeleton with the five minimality-sourced facts
re-sourced from 2EC/`Simple` (the `exists_splitOff_data_of_degree_eq_two_of_twoEdgeConnected`
precedent) and the lollipop kept instead of refuted. Blueprint:
`lem:pencil-chain-walk-extension`. Rating S1/P3/B1 (~250 lines of walk surgery along a
line-by-line template) → **opus**.

**M2** (`MaximalChain.lean`) — the consumed-shape trichotomy at the split arm's hypotheses.

```lean
theorem Graph.cycleData_or_hubLollipop_or_hubChain_of_degree_two_pair [Finite α] [Finite β]
    {G : Graph α β} [G.Simple] (h2ec : G.TwoEdgeConnected)
    {v a b : α} {eₐ e_b : β} (hdeg : G.degree v = 2) (hne : eₐ ≠ e_b)
    (hla : G.IsLink eₐ v a) (hlb : G.IsLink e_b v b)
    (hab : G.degree a = 2 ∨ G.degree b = 2) :
    Nonempty G.CycleData ∨
    (∃ C : WList α β, G.IsCyclicWalk C ∧ 3 ≤ G.degree C.first ∧
      (∀ x ∈ C, x ≠ C.first → G.degree x = 2) ∧ v ∈ C ∧ 3 ≤ C.length) ∨
    (∃ P : WList α β, G.IsPath P ∧ 3 ≤ G.degree P.first ∧ 3 ≤ G.degree P.last ∧
      (∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2) ∧ v ∈ P ∧ 3 ≤ P.length)
```

The consumer's `¬ G.PencilHub a ∨ ¬ G.PencilHub b` is `hab` by one line: `a ∈ V(G)`
(`hla.right_mem`), `¬ PencilHub a ↔ G.degree a < 3`, and `two_le_degree_of_twoEdgeConnected`.
`5 ≤ |V|` and `hnp` are **not** needed for the trichotomy (only for its girth consequences).
Route: WLOG `G.degree a = 2` (swap); M1 at `P₀ := cons v eₐ (nil a)` (`hlast := ha`);
`CycleData` → done; a closed walk through hub `v`?? impossible (`v` has degree 2) — the
second disjunct of M1 has `C.first = v` with `3 ≤ degree v`, refuted by `hdeg`; terminated →
`P₁ : v … w'` with hub `w'`; M1 again at `P₀ := P₁.reverse` (`IsPath.reverse`, last `= v` of
degree 2): `CycleData` → done; closed → lollipop at `w'` with `v, a ∈ C`, `C.length ≥ 3`;
terminated → path `w' … a v b … w` with both ends hubs, `v, a` interior, `P.length ≥ 3`.
Blueprint: `lem:pencil-degree-two-chain`. Rating S1/P2/B1 → sonnet (after M1).

**M3a / M3b** (`MaximalChain.lean`; independent of M1–M2) — the side `G − chain` is
connected, and the ends lose exactly one edge.

```lean
theorem Graph.connected_deleteVerts_interior_of_twoEdgeConnected [Finite β] {G : Graph α β}
    [G.Loopless] (h2ec : G.TwoEdgeConnected) {P : WList α β} (hP : G.IsPath P)
    (hlen : 1 ≤ P.length)
    (hdeg : ∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2) :
    (G - {x | x ∈ P ∧ x ≠ P.first ∧ x ≠ P.last}).Connected

theorem Graph.degree_deleteVerts_interior_add_one [Finite β] {G : Graph α β} [G.Loopless]
    {P : WList α β} (hP : G.IsPath P) (hlen : 2 ≤ P.length)
    (hdeg : ∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2) :
    (G - {x | x ∈ P ∧ x ≠ P.first ∧ x ≠ P.last}).degree P.first + 1 = G.degree P.first
```

(`G - X` is mathlib's `Graph.deleteVerts`, `open scoped Graph`; `deleteVerts_isLink_iff`.) M3a
route: `connected_iff` (nonempty — `P.first` survives — and `Preconnected`); for `x` in the
side, the `G`-component argument of `preconnected_of_twoEdgeConnected` run inside the side:
a side component `C` with `P.first ∉ C` has `G.cutEdges (C ∪ interior)` (if `P.last ∈ C`) or
`G.cutEdges C` (if not) of size `≤ 1` — every edge at an interior vertex is one of its two
chain edges (`isLink_eq_of_degree_eq_two`), and `C` is closed under side edges — contradicting
`h2ec`. M3b route: `degree_eq_ncard_inc` twice; `E(G − X, P.first) = E(G, P.first) \ {first
chain edge}` — the first chain edge is the *only* edge at `P.first` with an interior far end
(any other lands at an interior `u_j` whose two edges are its chain edges, and `P.first ≠ u_{j±1}`
by `Nodup`), so `Set.ncard_diff_singleton_add_one`. `2 ≤ P.length` is essential (at length `1`
nothing is deleted). Blueprint: `lem:pencil-chain-side-connected` (both pins). Rating
S1/P2/B1 each → sonnet.

**M4 / M4′** (`MaximalChain.lean`; needs G3) — side paths between the chain ends are long.

```lean
theorem Graph.le_length_add_length_of_isPath_deleteVerts_interior_of_noRigid [Finite α] [Finite β]
    {G : Graph α β} [G.Simple] {n : ℕ} (hD : 3 ≤ bodyBarDim n)
    (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n)
    {P : WList α β} (hP : G.IsPath P) (hlen : 2 ≤ P.length)
    (hdeg : ∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2)
    (hfirst : 3 ≤ G.degree P.first)
    {Q : WList α β} (hQ : (G - {x | x ∈ P ∧ x ≠ P.first ∧ x ≠ P.last}).IsPath Q)
    (hQf : Q.first = P.first) (hQl : Q.last = P.last) :
    bodyBarDim n + 1 ≤ P.length + Q.length

theorem Graph.le_length_add_eDist_deleteVerts_interior_of_noRigid [Finite α] [Finite β]
    {G : Graph α β} [G.Simple] {n : ℕ} (hD : 3 ≤ bodyBarDim n)
    (hnp : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G n)
    {P : WList α β} (hP : G.IsPath P) (hlen : 2 ≤ P.length)
    (hdeg : ∀ x ∈ P, x ≠ P.first → x ≠ P.last → G.degree x = 2)
    (hfirst : 3 ≤ G.degree P.first) :
    ((bodyBarDim n + 1 : ℕ) : ℕ∞) ≤ (P.length : ℕ∞) +
      (G - {x | x ∈ P ∧ x ≠ P.first ∧ x ≠ P.last}).eDist P.first P.last
```

M4 route: `Q.reverse` (from `P.last` to `P.first`) is a `G`-path (`IsPath.of_le`, `G − X ≤ G`)
meeting `P` only in its ends, so `P ++ Q.reverse.dropLast`-style concatenation (`IsPath.append`
with the disjointness side condition) is a path closed by `Q`'s last edge;
`exists_cyclic_data_of_closed_path` packages it as a `Fin (P.length + Q.length)`-cycle; G3
(`hfirst`) gives `D + 1 ≤ P.length + Q.length`. At `D = 6`, `m = P.length − 1`: this is the
review's `dist_{H′}(w, v) ≥ 6 − m`, and `Q.length = 1` (a `wv` edge) is refuted exactly for
`m ≤ 4` (V4). M4′ is the `ℕ∞` wrapper: `le_iInf` over walks + `IsWalk.exists_isPath`-shortening,
or `ConnBetween.exists_isPath_length_eq_eDist` when the side is connected (`eDist = ⊤` makes
it trivial otherwise — which is why the `ℕ∞` form needs no `h2ec`). Blueprint:
`lem:pencil-chain-side-distance`. Rating S1/P3/B1 (walk concatenation + packaging) → opus;
M4′ S1/P1/B1.

**Build order.** G1 → G2 → G3 (serial, `Girth.lean`); G4 (after G1; `Motive.lean`); M3a/M3b
(any time; `MaximalChain.lean`); M1 → M2; M4 → M4′ (after G3). First build = **G1 + G2 in one
commit** (new file + `def:girth`/`lem:pencil-short-cycle-spanning` pins). Every blueprint pin
is added in the commit its Lean lands (red nodes carry no `\lean{}` today; `checkdecls` green).

### Which S-mark obligation each clause serves

| clause (Lean) | informal use (brief §, workbook S) |
|---|---|
| G3 girth `≥ 7` at a hub; G4 `|N[v] ∩ N[h]| ≤ 2` | §6 idea 1 / route R1: the coplanarity closure never forces `π_u = π_v`, so the coincident-flag arm is void |
| M2 case (iii): chain of `m ≥ 2` between hubs `w ≠ w'`, containing `v` and its degree-2 neighbour | §3 *Consumed shape*: the hub-terminal side against `ear_m`; the `m`-stratification of S10 (`m ≥ 5` free, `m = 4` attain + welded-attain, `m = 3` one profile condition, `m = 2` the core) |
| M2 case (i): `G` is a cycle | base case (b) of the §3 induction; the kernels' disjunct is automatic |
| M2 case (ii): the chain closes at one hub (V3) | **not covered by the brief's Lemma** (2-connected `G`); informal owner is induction case (d), cut vertex |
| M3a `G − chain` connected; M3b side-degree `= deg − 1 ≥ 2` | `H′` is a genuine side; S6 (the side-degree-1 reduction) does *not* apply; S7/S8 read a side with degree `≥ 2` at both terminals |
| M4 `dist_{H′}(w, v) ≥ 6 − m`; `w ≁ v` for `m ≤ 4` (V4) | §4 `ρ_i ≤ dist_i`, `δ_i ≤ dist_i`; §1 a 2-separation with `u ≁ v`; §7's counterexample shape |

### Open after this pass (owner)

1. **The cut-vertex case (V3)** — whether the brief's §3 *Consumed shape* is amended to the
   trichotomy and which informal clause (case (d)) owns the composition at a single hub: the
   PI, via the attack track (`notes/attacks/smark/state.md` is the attack's surface; this pass
   edits nothing under `notes/attacks/`). The Lean side is already honest: M2 states all three
   cases.
2. Whether M2 should be sharpened to "exactly one of" — no consumer asks; not pinned.
3. `GirthGE` predicate vs `egirth : ℕ∞` — revisit only if a consumer needs the number (V1).
4. Nothing here touches checklist item 3 (the field hypothesis) or items 4–10.

## Field-hypothesis recon (2026-09-15): checklist item 3 — what field each informal route needs, and the decision

**Status: SETTLED — option C (PI, 2026-09-15; verbatim `notes/pencil/adjudications.md`
§ *2026-09-15 — the field hypothesis*).** The reduction stays at `[Infinite K]`; the field
hypothesis enters through the kernel lemmas, each at the weakest form its proof needs; the
eventual unconditional corollary inherits them. Chapter record:
`blueprint/src/chapter/pencil.tex` `fmlnote:pencil-conditional-realization-pair-field`, a sibling
note of the `\leanok` node `thm:pencil-conditional-realization-pair` (no statement and no
`\lean{}` changed). The characteristic-2 probe (last subsection) is **deferred to the (GR-10)
attack track** (PI); no coordinator dispatch.

Read-only recon against HEAD `91515fd9`, recorded at `1359ad46`. Methods: definition bodies
(files cited per claim), the two briefs and their workbooks (`python3 notes/gapmap.py` slices,
never `grep` on the gap map), `notes/Phase33.md` and the blueprint's *Field generality* preamble,
the Katoh–Tanigawa and Jackson–Jordán PDFs (`.refs/`, via pypdf), and one scratch `lake env lean`
witness (deleted): `example (K) [Field K] [NeZero (2 : K)] : (2 : K) ≠ 0 := two_ne_zero`;
`[CharZero K] → NeZero (2 : K)` by `inferInstance`; `Infinite (AlgebraicClosure (ZMod 2))` and
`(2 : AlgebraicClosure (ZMod 2)) = 0` — so `[Infinite K]` alone can never supply `2 ≠ 0`.

### The question

`PencilPair K 3 G` and `pencil_conjecture_of_hcontract_hK_hbareSplit_of_card`
(`Molecule/Pencil/Escape.lean:555`; instance list `[Inhabited α] [Finite α] [Finite β]
[DecidableEq β] [Infinite K]`, nothing on the characteristic) are stated over any infinite field,
as is Phase 33's KT chain. Both attack briefs argue in characteristic 0
(`notes/attacks/gr10/brief.md` §1/§3; `notes/attacks/smark/brief.md` §1/§3;
`notes/attacks/smark/state.md` *Worries*). Which field does each informal route need, and where
would a hypothesis enter the Lean?

### Verdict

Neither route needs characteristic 0. **The grid route to `hK` needs `char K ≠ 2`** and otherwise
`[Infinite K]`; its "characteristic 0" is a convention inherited from the ℚ(i) computations, and
the descent step (K-clos (AC-7)) works in every characteristic separately. **The S-mark route to
`hbareSplit` uses no characteristic**; its live field item is algebraic closure (generic points of
irreducible components) versus K-rational points — orthogonal to the characteristic and already
flagged in the attack's own workbook. **No landed Lean proof depends on the characteristic** (it
cannot: every headline is universally quantified over `[Field K] [Infinite K]` and compiles). A
decorative `[CharZero K]` on the reduction would be unused by its proof and flagged by
`lake lint` (`batteries/runLinter` with `weak.linter.mathlibStandardSet = true`, lakefile lines
4/13 — the `unusedArguments` linter). Options A (scope the target to characteristic 0), B (keep
`[Infinite K]`, record a characteristic-0 debt on the node) and C (hypothesis on the kernels)
were put to the PI verbatim; C was chosen.

### (i) Where the grid route (kernel (K)) uses characteristic 0 or algebraic closure

| # | where | what is used | verdict |
|---|---|---|---|
| G1 | brief §1 "fields are infinite of characteristic 0; computations live over ℚ(i)" | `x·x = 0` has no ℚ/ℝ points | not characteristic 0 — a *hyperbolic* quadric: **`char ≠ 2`** (K-clos Z8 (AC-8): `x·x = (Σxᵢ)²`, a double plane, no rulings); over odd `F_p` the quadric has points (Chevalley–Warning) and rulings over at worst a quadratic extension |
| G2 | brief §1 "the polarity of Q splits the screw space into two 3-spaces and the rigidity matrix into two blocks"; K-clos Z2/Z4 (AC-2)/(AC-4) | the `±1` eigenspaces of `⋆`; Z2 divides by 2 (`2⟨x,y⟩ = 0`) | **`char ≠ 2`, essential to the method** (Z8: `⋆ − 1 = ⋆ + 1`, `Λ²K⁴` does not split); not a statement about `hK` itself |
| G3 | `grid.md` G1 (GR-1) L145 "over ℂ̄ (char ≠ 2) the conic is projectively the moment curve `(1, t, t²)`"; spline moduli `(t − t_X)²` | a K-point on `α² + β² + γ² = 0`; the derivative `2(t − t_X)` | `char ≠ 2`; the conic has points over `\bar K` and over every odd `F_p`, none over ℝ |
| G4 | brief §2 strong ⟹ weak; `grid.md` G10 (GR-9) proof L653 ("three distinct values", "invertibility of the 3×3 Vandermonde") | three distinct field elements | **`[Infinite K]`** (any field with ≥ 3 elements) |
| G5 | brief §2 "dim Z is a matrix corank, polynomial in the `t_X`, so one exact rational zero proves generic vanishing"; semicontinuity throughout | a nonzero polynomial has a non-root | **`[Infinite K]`** (Phase 33's device); the exact rational zero is characteristic-0 *evidence* |
| G6 | brief §3 chart step; `grid.md` G6 (GR-5) | `pencilChartPoint ∝ p_v` when the seed normals are the grid points | a polynomial identity (`cross₃` of three vectors in `p_v^⊥`): **any field**; Proviso (P) is field-free |
| G7 | brief §3 descent "the certifying minor is a ℤ-polynomial in the seed" = K-clos Z7 (AC-7) | `P ∈ ℤ[q]` | **verified from the bodies**: `PencilSeed.ofCoord` reads `q` (`Molecule/Pencil/Engine.lean:89`); `cross₃` is `toDualEquiv.symm` of the determinant functional `w ↦ det[x, y, z, w]` (`Chart.lean:76-84`), i.e. signed 3×3 minors; `pencilRow` = `hingeRow ∘ annihRow` of `extensor ![p_u, p_v]` (`Engine.lean:318`), `annihRow` a `±` combination of coordinates (`AlgebraicInduction/PanelLayer.lean:1464`), `hingeRow` composes with `S u − S v` (`RigidityMatrix/Basic.lean:494`); no denominator anywhere. Characteristic 0: `P ≠ 0` in `ℤ[q]` ⇒ `P ≠ 0` in `K[q]`. Characteristic `p`: needs `P ≢ 0 mod p`, a separate per-shape condition. **Characteristic-0 as written, not essentially**; K-clos itself calls (AC-7) "characteristic-0 by construction" and the char-`p` residual "never probed" |
| G8 | brief §7 "test by GF(p) rank per pattern"; drivers `rank_modp(rows, P61)`, `P61 = 2⁶¹ − 1` (`notes/scripts/kbare/kbare_common.py:50`, `notes/scripts/w4/gridcol.py:120`) | GF(p) rank as a lower bound for the rational rank | each full-rank hit is also a proof of `dim Z = 0` in characteristic `2⁶¹ − 1` at that shape (on the branch-system matrix, not the chart matrix); never drawn as a conclusion by the arc |
| G9 | the escape / sweep argument for `def > 0` (K-tight) | genericity sweeps | `K-tight.md` has no field remark (0 hits); the (K-tight) gap-map row's only field item is route σ's polarity, general-`K` since (AC-1). `[Infinite K]` |
| G10 | factors of 2 and 3 in `bodyBarDim` / `screwDim` | ℕ/ℤ arithmetic | never cast into `K`; the only `Nat.cast_sub` sites in `Pencil/` are ℕ→ℤ on `finrank` inequalities (`Arms.lean:736`, `Pair.lean:733`). Field-free |

**Structural consequence the brief does not state.** (GR-10) is purely combinatorial (a colouring
with tree-triples), and each link of (GR-10) → (GR-9) → (AC-4) → (GR-5) → transfer is char-free
for `char ≠ 2` once the transfer runs over `\bar{F_p}` rather than through ℚ(i). So a proof of
(GR-10) closes `hK` on the tight case over **every infinite field of characteristic ≠ 2**, not
only characteristic 0. Moreover (AC-7)'s argument plus completeness of `ACF_p` gives `hK` over
`\bar{F_p}` ⇒ `hK` over every infinite field of characteristic `p`: for fixed finite `α, β` the
statement is a first-order ring sentence (finitely many `G`, `hubSel`, `s`; the antecedent
base-changes upward — rank is extension-invariant, `ExtensorThroughPoint`/`ExtensorInPanel`
witnesses transport; the conclusion is a ℤ-minor's non-vanishing at a K-seed). **The residual
content of `[Infinite K]` is exactly the countable family {`hK` over `\bar{F_p}` : `p` prime}, and
`p = 2` is the one the grid method cannot reach.**

### (i′) Where the two-cut composition route (kernel (K-bare)) uses characteristic 0 or algebraic closure

| # | where | what is used | verdict |
|---|---|---|---|
| S1 | brief §1 "(characteristic 0)"; workbook `attack-smark.md:33-37` "`K` is algebraically closed of characteristic 0 throughout … every dimension statement descends to an infinite subfield … is not automatic — see the field worry"; `state.md` *Worries* | a convention, self-flagged | not essential; see S2 |
| S2 | brief §2 Lemma ("irreducible component … generic point"); S5, S7(vi) (upper semicontinuity on an irreducible variety), S8 (irreducible fibres); the frame's induction hypothesis in the same language | algebraic closure | **essential as *stated*; replaceable by `[Infinite K]` if the frame is restated in witness form.** Over non-closed `K`, "generic point" ≠ "some K-point" unless the component has dense K-points (K-unirational; over ℝ a smooth real point suffices). In witness form (S7(vi): one exact configuration certifies attainment, welded attainment and the `c(U)` bounds) with K-witnesses on the sides, S2–S5 is a K-construction: `S(ϕ) = (K*×K*×GL₂)/K*` is K-split with dense K-points for infinite `K`, and the good set is a nonempty K-open. **Decide together with the frame** (PI pending, `notes/Phase39.md` *Blockers*) |
| S3 | S1(i) "`x∧x` has coefficient `2(x_M x_L − det[x_u|x_v])`"; S1(ii) "free over `K̄`" (`x_M ↦ x_M/c₃²`); (X1) "smooth member `{Q₁ = I₀Q₂}`" | a factor 2; square classes; a quadric pencil | cosmetic: define `Q := Q₁ − Q₂` directly (both terms hyperbolic planes, nondegenerate in every characteristic); square classes affect only orbit *dimension*; `Q₁ − I₀Q₂` is nondegenerate for `I₀ ≠ 0` in every characteristic. **No characteristic use** |
| S4 | Klein orthogonality `U^⊥`; S4 Klein parity (two α-planes meet); S7 bars along lines spanning `U^⊥` | the wedge pairing `Λ² × Λ² → Λ⁴` | nondegenerate in every characteristic (alternating in char 2). **No characteristic use** |
| S5 | brief §3 (a): 3-connected ⇒ the flat configuration attains, via Jackson–Jordán pin-collinear | an ℝ-theorem | JJ TR-2006-06 (`.refs/jackson-jordan-2006-pin-collinear-tr.pdf`, p5: generic = coordinates algebraically independent over ℚ). Combinatorial proof, plausibly infinite-field-general, **unverified beyond ℝ**, unformalized |
| S6 | brief §3 (b), (d): paths and cycles; `PGL₄` transitive on flags | elementary | any field |
| S7 | the consumer antecedent `¬ PencilNondegFeasible K G` | K-dependent (feasibility may hold over `\bar K` but not over `K`) | harmless — the route discards the antecedent |
| S8 | all sweeps (11 896/11 896 and the rest) | exact ℚ | **characteristic-0 evidence only**; no char-`p` sample exists for either route (K-clos *What would change this* (v)) |

### (ii) The Lean side

- **Definitions are field-agnostic:** `HasPencilRealization` (`Molecule/Pencil/Statement.lean:103`),
  `PencilNondegFeasible` / `HasGenericPencilRealization` / `PencilPair`
  (`Motive.lean:133/140/160`) take `(K : Type*) [Field K]`. No scoping would touch them.
- **`[Infinite K]` is threaded per-decl on 15 decls** in `Pencil/` (`Escape.lean:96, 187, 335,
  450, 556`; `Pair2.lean:983, 1068, 1225`; `Steer.lean:308, 421, 998, 1271, 1345`;
  `Engine.lean:449, 476`), all for the non-root device `exists_common_eval_ne_zero_of_forall_exists`
  — exactly Phase 33's shape (`notes/Phase33.md` *Field-hypothesis shape: THREADED*).
- **No characteristic assumption anywhere in `Pencil/`:** grep for
  `CharZero|two_ne_zero|three_ne_zero|Nat.cast_injective|NeZero` → 0 hits; `⁻¹` occurs only in
  proofs as rescaling by a witnessed nonzero `c`, never in a definition. Phase 33's record agrees:
  the KT chain is any-characteristic, its two hidden-`CharZero` traps discharged
  (`Countable.exists_injective_of_infinite`; the det factor built over `K`), genericity = a
  non-root of a nonzero polynomial over an infinite field (`algebraic-induction.tex:35-44`); KT's
  own device is "coordinates algebraically independent over the rational field" in `ℝ^d`
  (KT 2011 PDF p22), the `K = ℝ` specialization.
- **The only ℝ-pinned decls in `Pencil/`** are the W0 polarity cluster
  (`Statement.lean:166, 185, 216, 257`) and the nonvacuity witness (`:665`) — off the
  `PencilPair` chain, matching the chapter's "Fix $K = \R$" at `pencil.tex:81`, scoped to
  `sec:pencil-duality`; K-clos (AC-1) prices their general-`K` restatement at one section.
- **Had option A been chosen**, the signature changes would have been `Escape.lean:555` and
  `:450` (plus `:335` and `Pair2.lean:1225` for consistency), the node statement at
  `pencil.tex:829` ("Let $K$ be an infinite field"), and `notes/Phase39.md`; `formalization.yaml`,
  `README.md` and `home_page/` carry no pencil entry and `intro.tex:359-370` names no field.
  Blocked in practice by the unused-argument lint above.
- **Where the hypothesis will actually enter:** the Lean-track item-5 lemma (`hK` on the tight
  case from grid vanishing) takes `[Infinite K] [NeZero (2 : K)]`; the `hbareSplit` lemma takes
  `[Infinite K]` (witness-form frame) or interim `IsAlgClosed K`; the unconditional corollary
  inherits both. `CharZero K` instantiates `NeZero (2 : K)`, so every characteristic-0 field,
  ℝ included, satisfies the expected form.

### Hand-off to the (GR-10) attack, session 1 — the characteristic-2 probe (PI: deferred to the attack track)

The attack has no `state.md` yet and its brief is rewritten only at review, so this paragraph is
the record until session 1 writes its backlog. **The probe:** evaluate the census shapes' *chart*
matrix (`pencilRow` at a random seed — not the branch-system matrix `dim_W_branch` that the
drivers rank) over `F_{2^k}` (k large enough that a random seed is generic with high probability)
and over a few odd `F_p`. A full-rank hit at a shape is a **proof** of `hK`'s conclusion at that
shape over every infinite field of that characteristic (the ℤ-minor is nonzero mod `p`; then
(AC-7)'s transfer). Systematic `F_{2^k}` misses would be **evidence that the target itself fails
in characteristic 2** — the chart reproduces every nondegenerate realization projectively (the
W5-L4 contract), so a chart-rank deficit at every seed says no nondegenerate realization attains
there — and a **re-pin trigger for the headline typeclass**. A miss is probabilistic
(Schwartz–Zippel), a hit is exact. Nothing in the pencil *statement* involves a quadratic form, so
the expectation is hits; the value is deciding whether characteristic 2 limits the method or the
conjecture. Cost: one driver leg beside `closure.py --char2`, which tested one *seed*, not the
polynomial. The attack decides when; no coordinator dispatch (PI).

### What would change this

*(i)* A `pencilRow` entry with a denominator (none — G7) would break the ℤ-minor descent.
*(ii)* A refutation of `hK` over `\bar{F_2}` at a habitat shape re-pins the headline typeclass to
exclude characteristic 2 (`[NeZero (2 : K)]` on the reduction as well) — the only outcome under
which option A's direction was right. *(iii)* A witness-form restatement of the S-mark frame
removes `IsAlgClosed K` from the (K-bare) expectation. *(iv)* Jackson–Jordán pin-collinear over
a general infinite field, if the frame's base case (a) is kept.

## R2 recon (2026-09-16): checklist item 4 — the rank bridge, the bare variety at coincident points, feasibility on the side, and `hK`'s conclusion

**Status: RECORDED 2026-09-16 (read-only recon; verdict accepted by the coordinator the same
day and transcribed here by the same agent).** *Forward pointer (same day): the open decision (b)
was settled **(α)** by the user and every consequence below was applied in one build slice — for
the statements as they now stand, read § *Kernel restatement (2026-09-16)* at the end of this
file, not the candidate shapes here.* Three of the four questions are settled against
landed source. **(a)** The attack's "attains" (`dim M(G) = 6 + def₃(G)` at a configuration) and
the Lean's `HasPencilRealization K 3 G` (`Molecule/Pencil/Statement.lean:103`) are the same rank
statement wherever adjacent points are projectively distinct. **(c)** `G.Simple` and
`PencilNondegFeasible K` pass to `G − chain` — to every subgraph — by *reconstruction* from the
landed W5-L6b criterion, not by restricting the parent's witness. **(d)** The call site consumes
nothing of `hK`'s chart-form conclusion beyond its conversion to `HasGenericPencilRealization K 3
G`, so the kernel may conclude the latter. **(b)** is a finding with an OPEN decision: the bare
motive admits target-rank witnesses at *coincident* adjacent points that no adjacent-distinct
configuration matches (kernel-checked at the parallel pair), so `hbareSplit`'s antecedent as
pinned certifies a point of the Lean bare space, not of the attack's `Y(G₋)`; the checklist's
named fix (a distinctness conjunct on the bare motive) is REFUTED, and the viable form — a
simple-conditioned third conjunct of `PencilPair` — is a motive change whose cost lands on the
carried `hcontract`. **Two decisions are recorded below as open, not settled:** (b)'s (α)/(β) is
the PI's; (GR-10)'s scope is the user's. The recon's recommendations are marked as such.

Read-only recon against HEAD `e6da51e6`. Methods: definition bodies (files cited per claim;
docstrings used as evidence for nothing), the consumer's proof body (`Escape.lean:334–428`), the
S-mark workbook S14–S15 and `notes/attacks/smark/state.md`, and **three scratch spikes** checked
with `lake env lean` at this HEAD, after `lake build
CombinatorialRigidity.Molecular.Molecule.Pencil.Escape` returned as a no-op (2907 jobs, so the
oleans match HEAD). The spikes are not in the tree; every statement quoted below compiled with no
`sorry` and is reproducible by pasting it into a scratch file importing
`CombinatorialRigidity.Molecular.Molecule.Pencil.Escape` (with `open
CombinatorialRigidity.Molecular CombinatorialRigidity.Molecular.BodyHingeFramework` and
`open scoped Graph`).

### The question

Route R2 (workbook S14, PI-adopted 2026-09-16) reads the kernels' own split-off antecedent
`HasPencilRealization K 3 (G.splitOff v a b e₀)` at the generic point to supply the consumed
block inequalities. It stands on: **(a)** the attack's rank convention agreeing with the Lean's;
**(b)** a Lean bare witness being a point of (the closure of) the attack's configuration variety
`Y(G₋)`; **(c)** the IH's generic half being usable for the side `H′ = G − chain`; and,
optionally, **(d)** whether `hK`'s chart-form conclusion (`Escape.lean:340–350`) can be weakened
to the motive the call site converts it to.

### (a) The rank bridge — CONFIRMED identical, on the adjacent-distinct locus

**Constants.** `screwDim k = (k+2).choose 2` (`RigidityMatrix/Basic.lean:89`), so `screwDim 2 =
6`; `bodyBarDim 3 = 6` (`BodyBar/Framework.lean:61`); `partitionDef G n f = bodyBarDim n ·
(numParts − 1) − (bodyBarDim n − 1) · |crossingEdges|` (`Deficiency.lean:262`) and `deficiency =
⨆ f, partitionDef` (`:273`). Labelings `f : α → α` range over exactly the partitions of `V(G)`
(`numParts = |f '' V(G)|`, crossing edges are edges of `G`); `≥ 0` by `partitionDef_one`.
Compiled (spike A):

```lean
example : screwDim 2 = 6 := by decide
example : Graph.bodyBarDim 3 = 6 := by decide
example (G : Graph α β) (f : α → α) :
    G.partitionDef 3 f
      = 6 * ((G.numParts f : ℤ) - 1) - 5 * ((G.crossingEdges f).ncard : ℤ) := by
  norm_num [Graph.partitionDef, Graph.bodyBarDim]
```

So `G.deficiency 3 = max_P [6(|P|−1) − 5 d(P)] = def₃(G)`, the brief's §1 definition.

**Five rows per hinge.** `hingeRowBlock e = (span {supportExtensor e}).dualAnnihilator`
(`Basic.lean:435`), `finrank = screwDim k − 1` when the extensor is nonzero (`:1142`); rows are
`hingeRow u v r = r ∘ₗ screwDiff u v` with `screwDiff u v S = S u − S v` (`:474–502`);
`rigidityRows = {hingeRow u v r | IsLink e u v, r ∈ hingeRowBlock e}` (`:654`). This is the
body-hinge constraint `S_u − S_v ∈ ⟨C_e⟩`; both orientations span the same rows
(`hingeRow_swap`, `:551`). Compiled (spike A):

```lean
example {K : Type*} [Field K] (F : BodyHingeFramework K 2 α β) (e : β)
    (he : F.supportExtensor e ≠ 0) : Module.finrank K (F.hingeRowBlock e) = 5
```

**The target.** Compiled (spike A): `HasPencilRealization K 3 G ↔ ∃ F normal point,
HasPencilPanelRealization G F normal point ∧ (finrank (span F.rigidityRows) : ℤ) = 6 * (|V(G)| −
1) − G.deficiency 3`. The row functionals live on `α → ScrewSpace K 2` (all of `α`); bodies
outside `V(G)` carry no rows and leave the rank unchanged, and `dim M(G) = 6|V(G)| − rank` is the
attack's convention, so `rank = 6(|V|−1) − def₃ ⟺ dim M = 6 + def₃`.

**The hinge is the line through the two points, at distinct points.** The identification every
S14 line uses silently. Derived from the body of `ExtensorThroughPoint` (`Statement.lean:75`:
`∃ p, C.val = extensor p ∧ q ∈ span (range p)`) with the landed Plücker lemmas
`span_range_eq_of_extensor_eq` (`Meet.lean:937`) and `exists_smul_extensor_eq_of_mem_span_range`
(`Meet.lean:868`). Compiled (spike C, theorem 1):

```lean
theorem smul_val_eq_extensor_of_extensorThroughPoint_pair
    {C : ScrewSpace K 2} (hC : C ≠ 0) {pu pv : Fin 4 → K}
    (hLI : LinearIndependent K ![pu, pv])
    (hu : ExtensorThroughPoint C pu) (hv : ExtensorThroughPoint C pv) :
    ∃ c : K, c ≠ 0 ∧ c • C.val = extensor ![pu, pv]
```

With the hinge forced onto `p_u ∧ p_v`, `ExtensorInPanel` at both endpoint panels
(`Basic.lean:291`; `HasCoplanarPanelRealization`, `Theorem55.lean:3059`) says exactly `p_u, p_v ∈
π_u ∩ π_v`, i.e. `N[v] ⊆ π_v` — the brief's coplanarity with the plane carried explicitly (free
at a non-hub, unique at a hub). Field: the Lean is over any `[Infinite K]`; the attack argues
over `K̄` and descends (O9) — the same rank equation.

**What it changes.** S14(i)–(iii), (v), (vii) are statements about the attack's own variety and
survive verbatim; the brief's standing "unchecked: the 5-rows-per-hinge matrix against Lean's
`rigidityRows`" is checked. The bridge is exact *only where adjacent points are distinct*; on
the coincident locus the Lean hinge is not the line through the points — question (b). The two
places a Lean witness enters S14 are (iv)'s two hypotheses ("`H′` attains", "`G₋` attains").

### (b) The bare variety at coincident points — YES, degenerate witnesses attain where no adjacent-distinct configuration does; the named fix is refuted; the viable fix is a motive decision

**From the bodies.** `HasPencilPanelRealization` (`Statement.lean:88`) has no distinctness
conjunct; `ExtensorThroughPoint` at `point u = point v = q` constrains the hinge only to pass
through `q`, so with `π_u = π_v` the hinge ranges over the whole pencil (P¹) and with `π_u ≠ π_v`
it is forced to `π_u ∩ π_v`. The conjunct `LinearIndependent K ![point u, point v]` lives only in
`IsNondegPencilRealization` (`Motive.lean:111`, second conjunct).

**Compiled positive witness (landed).** The base arm `hasPencilRealization_of_ncard_le_two`
(`Arms.lean:1112`) realizes every parallel class at the target rank `6` with `point := fun _ =>
q₀` — every body at the *same* point — and two independent hinges through `q₀` in one panel
(`exists_linearIndependent_extensor_pair_through_point`, `Statement.lean:294`; the `refine ⟨F,
fun _ => n₀, fun _ => q₀, …⟩` at `Arms.lean:1138` and again in the parallel-class case). The
same witness is `exists_pencilPanelRealization_parallel_pair` (`Statement.lean:353`). The W5
design pass had already read this locus as the parallel class's max-rank component (§"W5 design
pass", *Conjecture-level reading*); the following makes that reading kernel-checked.

**Compiled negative (spike C, theorem 2).** With projectively distinct points on two bodies,
every hinge is forced onto one line and the rows span at most five dimensions:

```lean
theorem finrank_span_rigidityRows_le_five_of_two_bodies
    [Finite α] {G : Graph α β} {x y : α} (hVG : V(G) = {x, y})
    {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (hreal : HasPencilPanelRealization G F normal point)
    (hLI : LinearIndependent K ![point x, point y]) :
    Module.finrank K (Submodule.span K F.rigidityRows) ≤ 5
```

(Proof shape: theorem 1 at each link makes every `hingeRowBlock e` equal to `(span {p_x ∧
p_y}).dualAnnihilator`, of finrank `5` by `Subspace.finrank_add_finrank_dualAnnihilator_eq` +
`screwSpace_finrank` + `finrank_span_singleton`; every row is `hingeRow x y r` or `hingeRow y x r
= hingeRow x y (−r)` (`hingeRow_swap`) or a vanishing loop row (`hingeRow_self`, `:512`); the span
sits inside the image of that block under `(screwDiff x y).dualMap`.) So at every parallel class
(target `6`) the bare motive holds *only* via coincident points, and those witnesses are not
limits of attaining adjacent-distinct configurations of the same graph (there are none; rank is
lower semicontinuous).

**On the simple graphs the kernels quantify over.** The same freedom is in the motive. Whether
every attaining coincident witness of a simple habitat graph lies in the closure of `Y(G)` is a
deformation question the recon could not settle either way: the deformation `p_v ↦ q + t·r`, `r`
on the chosen hinge `ℓ_uv`, succeeds when the coincident bodies' other neighbours are non-hubs
(their planes are free to follow), and is locally obstructed when both coincident bodies are hubs
each with two hub-neighbours whose planes are pinned (`r` must lie in three independent planes
through `q`, so `r = 0`). No attaining habitat instance is exhibited; none is excluded.
**Consequence as pinned:** `hbareSplit`'s antecedent (`Escape.lean:351–355`) certifies a point
of the Lean bare space, not of `Y(G₋)` or its closure, so R2's bare arm is unsound at the
statement level; the same applies to the IH's bare half for `H′` on that arm.

**The checklist's named fix is REFUTED.** A conjunct "adjacent points projectively distinct" on
`HasPencilPanelRealization` makes `HasPencilRealization K 3 G` false at every parallel class
(theorem 2 against target `6`), and the reduction's induction runs through multigraphs (loop arm
`Arms.lean:48`, base arm `:1112`, cut arm `:795`, `hcontract` over loopless multigraphs,
`Escape.lean:451–455`), so `PencilPair` would be false at the base. It would also break the
stratum self-duality on the nose (`hasPencilPanelRealization_mapExtensor_screwComplementIso`,
`Statement.lean:257`, swaps `normal`/`point`; the dual conjunct "adjacent normals distinct" fails
at the coincident-panel KT-Lemma-5.3 base case). That declaration has **no Lean consumers**
(only docstring mentions) **but IS pinned by the blueprint**: `lem:pencil-self-dual`
(`blueprint/src/chapter/pencil.tex:149–150`, `\leanok`). **Item 5's builder must therefore not
place any conjunct on `HasPencilPanelRealization`**: the recommendation below keeps that motive
untouched, so the pinned node stays green and the parallel-class base stays true.

**The viable form.** A third, simple-conditioned conjunct in `PencilPair` (`Motive.lean:161`):
a motive `HasDistinctPencilRealization K n G` := bare ∧ `(∀ e u v, G.IsLink e u v →
LinearIndependent K ![point u, point v])` ∧ rank target (conjunct 2 of
`IsNondegPencilRealization` lifted onto the bare motive), and `PencilPair := (Simple →
Feasible → Generic) ∧ (Simple → Distinct) ∧ Bare`. Ripple through the landed arms, all under
`G.Simple`:

| arm | status of the new conjunct |
|---|---|
| loop (`Arms.lean:48`) | vacuous — a loop is not simple (as the generic conjunct already is) |
| base `\|V\| ≤ 2` (`Arms.lean:1112`) | edgeless: vacuous over links; **single edge: rework** — currently `fun _ => q₀` coincident even here; put the two bodies at distinct points of the hinge line (the brick's own `![q₀, a]` LI pair), ~20 lines; parallel class: not simple, vacuous |
| cut, `\|C\| = 0` (`Arms.lean:795`) | glue the sides' conjuncts; no cross link |
| cut, `\|C\| = 1` (reposition `Arms.lean:321`) | **already distinct by construction**: `exists_reposition_cross_incidences` sends `pt₂v ↦ a` with `![a, pt₁u]` LI (its proof, `:315–331`); expose that LI in its conclusion and thread |
| habitat `\|V\| = 3, 4` (`Base.lean:63`, `:570`) | already nondegenerate (`hadj` at `Base.lean:387`, `:1262`; bare half via `hasPencilRealization_of_generic` at `:535`, `:1420`) — the distinct half is the forgetful map's sibling |
| split, `hK` arm | generic ⇒ distinct (conjunct 2) — trivial |
| split, `hbareSplit` | the kernel concludes the distinct motive (what R2 produces anyway: a `Y(G)`-point) |
| forgetful maps (`Motive.lean:178`) | `Generic → Distinct → Bare`, trivial |
| **`hcontract` (W4, carried; `Escape.lean:451–455`)** | **the genuine cost**: its conclusion `PencilPair K 3 G` gains the conjunct; W4's informal closure was for the two-conjunct motive, and its contraction stage `G/H` is a multigraph whose attaining witnesses *must* be coincident at parallel classes (theorem 2) — un-contracting has to un-coincide. A new W4 obligation, to be logged in `notes/pencil/workbook/W4.md` if (α) is chosen. |

**The decision (the PI's — flagged, not forced).** **(α)** adopt the third conjunct: cost above,
concentrated in `hcontract`; deletes O8's coincident stratum outright and makes `hbareSplit`'s
antecedent and the IH's `H′` half `Y`-points, as the attack assumes. **(β)** leave the motives:
no Lean change; the attack must prove O8's coincident stratum lies in the closure of `Y` for
simple habitat graphs (open; the local obstruction above is where it would fail); `hbareSplit`
stays as pinned plus the IH. *Recon recommendation:* (α), because the compiled parallel-pair fact
shows the motive's slack is real rather than hypothetical and every arm except `hcontract`
discharges the conjunct nearly for free — but the `hcontract` cost needs the W4 owner's estimate.
Item 5's IH threading does not depend on this choice (independent edits to the same kernel
statements); doing both in one slice avoids restating the blueprint twice.

### (c) Restriction of feasibility to the side — YES, by reconstruction; the restriction route is gapped exactly where feared

**Answer.** `G.Simple` and `PencilNondegFeasible K G` pass to every subgraph `H ≤ G` of a
triangle-free simple feasible `G`, in particular to `G − interior(chain)` (`Graph.deleteVerts`;
`deleteVerts_le` as used at `MaximalChain.lean:591`). Compiled (spike B):

```lean
theorem pencilNondegFeasible_of_le_of_triangleFree
    {K : Type*} [Field K] [Inhabited α] [Finite α] [Finite β] [Infinite K]
    {G H : Graph α β} (hSimple : G.Simple) (hle : H ≤ G)
    (hfeas : PencilNondegFeasible K G)
    (htf : ∀ e₁ e₂ e₃ x y z, x ≠ y → y ≠ z → x ≠ z →
      G.IsLink e₁ x y → G.IsLink e₂ y z → G.IsLink e₃ z x → False) :
    H.Simple ∧ PencilNondegFeasible K H
```

Proof (15 lines, all landed API): `Graph.Simple.mono` (Matroid package `Graph/Simple.lean:219`);
`ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` (`Motive.lean:410`) on `G`'s witness
gives `≤ 3` at every `w` (empty off `V(G)`, the `Escape.lean:407–412` pattern);
`Graph.closedHubNbhd_mono` (`Motive.lean:224`) and `Set.ncard_le_ncard` pass the bound to `H`;
triangle-freeness passes to subgraphs by `IsLink.of_le`; then the landed W5-L6b criterion
`pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_of_triangleFree` (`Steer.lean:1344`)
*constructs* a fresh nondegenerate realization of `H`. A second compiled example then reads the
IH: `(hIH H hHne hHlt).1 hHs hHfeas : HasGenericPencilRealization K 3 H`.

**Why restriction fails, from the source.** `IsNondegPencilRealization.mono` (`Motive.lean:246`)
restricts `G`'s witness to `H ≤ G` only given `hdemote : ∀ v ∈ V(H), G.PencilHub v → ¬ H.PencilHub
v → LinearIndepOn K point (H.closedNbhd v)`, and `PencilNondegFeasible.mono` (`:273`) discharges
it only when every demoted hub has `H`-degree `≤ 1`; its docstring records demotion to degree
exactly `2` as "genuinely gapped" — `G` may put the demoted body's two surviving hinges on one
line, so conjunct 4 has no source in `G`'s witness. The chain ends drop from degree `≥ 3` to
degree `2` (M3b, `degree_deleteVerts_interior_add_one`), so restriction fails precisely there.
Reconstruction sidesteps it.

**Diff against the refutation.** `not_pencilNondegFeasible_of_triangle_two_hubs`
(`Motive.lean:684`) refutes the bare `≤ 3` count as a criterion; its graph contains a triangle,
so the criterion's `htf` hypothesis fails and there is no contradiction. The `notes/Phase39.md`
*Blockers* wording "every purely combinatorial (`≤ 3`-closedHubNbhd) feasibility criterion is
refuted" was imprecise and is restated in this commit: the count *alone* is refuted; in the
triangle-free habitat the criterion is **exact** — `⇒` by `Motive.lean:410`, `⇐` by
`Steer.lean:1344`, both landed since W5-L6b — and the triangle is why both readings coexist.

**What it changes.** On `hK`'s arm (`G` feasible) the IH supplies `HasGenericPencilRealization
K 3 (G − chain)`: S14(iii)'s "`H′` attains at the generic point of `Y`" is fed by a witness with
all four conjuncts (a `Y(H′)`-point, meeting S14(vii)'s tower nondegeneracy inputs); `G₋` is
likewise generic there (`hasGenericPencilRealization_of_splitOff_of_safe`, `Escape.lean:95`). On
`hbareSplit`'s arm `H′`'s feasibility is decided by the same count — `G` infeasible means some
`|closedHubNbhd_G(w)| ≥ 4` (exactness), which may or may not survive the chain ends' demotion;
when `H′` is feasible the IH gives generic, otherwise only bare, and then (b) bites for `H′` too.

### (d) Weakening `hK`'s conclusion — CONFIRMED "uses nothing else"; adopt it

In `pencilPair_of_splitOff_of_habitat`, `hEsc := hK …` (`Escape.lean:419`) is consumed at
exactly one site, `hasGenericPencilRealization_of_independent_pencilRow_target … hcard htf hEsc`
(`:420–422`); `hcard` (`:402–412`) and `htf` (`:413–418`) exist only to feed that call; `hgen` is
used at `:423` as `⟨fun _ _ => hgen, hasPencilRealization_of_generic hgen⟩`. The wrappers
`pencil_conjecture_of_hcontract_hK_hbareSplit` (`:449–490`) and `_of_card` (`:555–583`) only
thread `hK`. With the conclusion weakened to `HasGenericPencilRealization K 3 G`, lines
`402–422` collapse to `have hgen := hK … hgenG'`.

**Strictly easier.** Under `hK`'s own hypotheses the chart form implies the generic form: `G.Simple`
is given; `htf` follows from `hnoRigid` (`Graph.triangle_isProperRigidSubgraph`, as at `:413–418`);
`hcard` for `G` follows from the antecedent's `G₋`-witness via `Motive.lean:410` and the inclusion
`closedHubNbhd_G(w) ⊆ closedHubNbhd_{G₋}(w)` for `w ≠ v` (a derivation, not compiled: degrees
agree off `v` since `a ≠ b`; `a`'s neighbourhood trades the non-hub `v` for `b`; the landed
`ncard_closedHubNbhd_splitOff_le_three_of_safe`, `Habitat.lean:90`, is the other direction). The
converse fails (a generic realization yields no chart). The weakened form is also what R2
naturally produces (a nondegenerate attaining configuration after descent), whereas the chart
form is what the (GR-10) grid route produces.

**Blueprint.** `thm:pencil-conditional-realization-pair` (`pencil.tex:843–845`) *already*
states (K) in the generic form — "a generic pencil realization of `G′` extends to one of `G` at
the deficiency rank" — so adopting (d) brings the Lean in line with the chapter; no TeX change
for the conclusion (item 5's IH rewording still applies).

### What this does to S14/S15 and to R2's two arms

*Forward pointer (2026-09-16, same day): which item-6 laws S14(i)–(ii) actually **consume**, and
the rank-side-vs-motion-side normalization constraint that qualifies (a), are settled in
§ *Item-6 carrier recon (2026-09-16)* below.*

- **Survive verbatim:** S14(i), (ii), (iii), (v), (vii) — rank statements on the attack's own
  `Y(·)`, identical to the Lean's rank on the adjacent-distinct locus by (a). S15(i) is confirmed
  by (d). S15(vi)'s `π_w = π_v` stratum is a stratum *inside* `Y(G₋)` (points distinct, planes
  equal) — O7's business, not the bridge's.
- **Need restating:** S14(iv)'s two hypotheses must read "…has an attaining configuration **with
  adjacent points projectively distinct** (a Lean witness of the distinct motive)"; S14(vi)(β)/O8
  must be split — the *coincident-point* stratum is a Lean-bridge matter settled by (b) (deleted
  under (α), open under (β) with the local obstruction noted), while the collinear-star and
  dependent-normal strata are strata of `Y(G)` itself (O7).
- **Feasible arm via `hK` — SOUND at the statement level** under (a)+(c)+(d): `G₋`'s witness is
  generic (conjunct 2 gives distinctness), `H′`'s IH witness is generic (spike B), both are
  `Y`-points with all four conjuncts, and the kernel's target is the generic motive. What remains
  is the attack's own: S14(iii) as a proof, S14(vii) irreducibility (or component matching), O9
  descent, and the density remark that the attaining open set meets the nondegenerate open set
  (immediate if `Y(G)` is irreducible, which is S14(vii)'s claim on this arm).
- **Infeasible arm via `hbareSplit` — UNSOUND as pinned** by (b): both `G₋`'s antecedent and
  `H′`'s IH half are bare witnesses that may sit at coincident points off the closure of `Y`.
  Sound under (α); under (β) only once O8's coincident stratum is proved for simple habitat
  graphs.

### Material for the S-mark brief's §3 (Hand-off item 3)

1. *Rank bridge:* "Lean `HasPencilRealization K 3 G` = some `Y(G)`-point attains `6(|V|−1) −
   def₃(G)`, on the adjacent-distinct locus: five rows per hinge (`hingeRowBlock`, the
   annihilator of the hinge screw), `screwDim 2 = 6 = bodyBarDim 3`, `deficiency 3 = def₃` with
   `6(|P|−1) − 5d(P)`, hinge = `p_u ∧ p_v` forced at distinct points (compiled). Over any
   infinite `K`; the `K̄`-to-`K` descent is O9." Cite the spike-A/C statements above.
2. *Bare motive:* "`HasPencilRealization` carries no distinctness conjunct; at `point u = point v`
   with a shared panel the hinge is free over the pencil. This slack is real: every parallel
   class attains only that way (landed base arm; compiled cap `≤ 5` at distinct points). As
   pinned, `hbareSplit`'s antecedent is a point of the Lean bare space, not of `Y(G₋)`; the PI's
   (α)/(β) decision determines whether O8's coincident stratum exists."
3. *Feasibility on the side:* "In the triangle-free habitat `PencilNondegFeasible` is exactly
   `∀ w, |closedHubNbhd w| ≤ 3` (both directions landed); it and simplicity pass to every
   subgraph, hence to `G − chain` and to `G.splitOff`, by reconstruction (`Steer.lean:1344`), not
   by restricting the parent's witness (gapped at hubs demoted to degree 2 — the chain ends). On
   `hK`'s arm the IH therefore hands R2 nondegenerate `Y`-points for both `H′` and `G₋`."
4. Quote both kernels verbatim one hypothesis per line (`Escape.lean:340–355`, plus the item-5
   IH), with a one-line justification for hypotheses the route does not use (`e₀ ∉ E(G)`, `eₐ ≠
   e_b`: label bookkeeping for `splitOff`'s well-formedness).

### Consequences for checklist item 5 (beyond adding the IH)

- **Adopt (d):** `hK` concludes `HasGenericPencilRealization K 3 G`; delete `Escape.lean:402–422`'s
  `hcard`/`htf`/conversion; wrappers thread only; `pencil.tex:843–845` already matches.
- **(b), on the PI's call:** under (α) — new motive `HasDistinctPencilRealization`, third
  `PencilPair` conjunct, the arm ripple in the table (base single edge, cut-arm LI exposure,
  `hbareSplit` concluding the distinct motive, forgetful maps), and `hcontract` restated with the
  new W4 obligation recorded in `notes/pencil/workbook/W4.md`; **never on
  `HasPencilPanelRealization`** (pinned by `lem:pencil-self-dual`; coincident-capable at parallel
  classes by necessity). Under (β) — no Lean change; O8's coincident stratum is the attack's
  obligation with the compiled parallel-pair fact as the reason it is not vacuous.
- **(c):** land spike B's `pencilNondegFeasible_of_le_of_triangleFree` (15 lines) beside
  `PencilNondegFeasible.mono` in `Motive.lean` (or in `Steer.lean`, where the criterion lives) as
  the kernel-facing API; the *Blockers* sentence on the refuted criterion is fixed in this commit.

### The two open decisions (recorded as decisions, not as settled)

*(Decision 1 is now settled — (α), user, 2026-09-16, verbatim in `notes/pencil/adjudications.md`;
applied in § *Kernel restatement (2026-09-16)*. Decision 2 is still open.)*

1. **(b): (α) or (β) — the PI's call**, with the `hcontract`/W4 cost estimate as input. The recon
   recommends (α). Record the outcome verbatim in `notes/pencil/adjudications.md` and as a
   one-liner in `notes/Phase39.md` *Decisions made*; item 5 applies it.
2. **(GR-10)'s scope — the user's call.** R2 covers `hK`'s arm at the statement level ((a), (c),
   (d) hold; S14(iii)/(vii) are still to be written as proofs). Under (d) `hK` no longer needs a
   chart at all, so the **independence proviso (P)** (`notes/attacks/gr10/brief.md` §2) drops out
   of `hK`'s *statement* and survives only as an internal step of the grid route. The recon
   recommends **re-scoping** (GR-10) to (i) the characteristic-2 probe (about the conjecture's
   field range, orthogonal to the route) and (ii) an optional cross-check of S14(iii) on the
   tight stratum, and **not** running session 1 as briefed — the grid/colouring route becomes a
   fallback unless S14(iii) or (vii) stall. The gr10 brief's PI pointer already anticipates this.

### What would change this

*(i)* A compiler-checked attaining bare witness at coincident points for a *simple habitat* graph
would upgrade (b) from "the slack is real at parallel classes" to "the slack bites in the
consumer's class" and make (α) close to forced. *(ii)* A proof that for simple triangle-free `G`
every attaining bare witness is a limit of adjacent-distinct ones (O8's coincident stratum) would
make (β) free. *(iii)* Any `Y`-external use of `hEsc`'s chart data at a call site (none exists at
this HEAD) would block (d). *(iv)* A landed W4 build under the two-conjunct motive raises (α)'s
cost from "an obligation" to "a rework".

## Kernel restatement (2026-09-16): checklist item 5 — the induction hypothesis on both kernels, (d), the (c) adder, and the (α) motive

**Status: LANDED 2026-09-16** (one build slice; gates `lake build` full-tree warning-clean,
`lake lint` clean, `blueprint/verify.sh` green incl. `checkdecls`). This arc records the **new**
statement forms; it does not edit the pinned blocks above, which stay as the dated record of
what they were. The two decisions item 4 left open were made by the user the same day and are
verbatim in `notes/pencil/adjudications.md`: **(b) → (α)**, "*Add the third conjunct*"; and the
sequencing, "*One slice: IH + (d) + (c)-adder + whatever (b) decides*". (GR-10)'s scope stayed
open with the user and is **not** touched by this slice.

### What the kernels now are

Both kernels, in `pencilPair_of_splitOff_of_habitat` and in the two wrappers
`pencil_conjecture_of_hcontract_hK_hbareSplit{,_of_card}` (`Molecule/Pencil/Escape.lean`):

```lean
hK : ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
  G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
  G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
  (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
  (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
  HasGenericPencilRealization K 3 (G.splitOff v a b e₀) →
  HasGenericPencilRealization K 3 G

hbareSplit : ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
  G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
  G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
  (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
  ¬ PencilNondegFeasible K G →
  (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
  HasDistinctPencilRealization K 3 (G.splitOff v a b e₀) →
  HasDistinctPencilRealization K 3 G
```

Three changes against the pinned forms (§ *W5-L7 research recon* residue (i)/(ii)):

1. **The induction hypothesis**, in the shape `hcontract` already used, placed immediately
   ahead of the split-off antecedent. Reason (S-mark workbook S14(v)): with `G = H′ ∪ ear_m` the
   split-off antecedent allows `δ′ + a′ ≤ 6 − m` while `G` attaining needs `a′ = 0` or
   `δ′ + a′ ≤ 5 − m`, so on a never-attaining side the pinned implication is *false* and a proof
   of it as stated would have to prove the conjecture for `G − chain` inside the kernel. `hIH` is
   in scope at the sole call site, so threading was mechanical.
2. **(d)**: `hK` concludes `HasGenericPencilRealization K 3 G` instead of the chart-form ∃. The
   call site's `hcard`/`htf`/conversion block (the old `Escape.lean:402–422`) is deleted; the
   W5-L7b assembly `hasGenericPencilRealization_of_independent_pencilRow_target` now has **no
   consumer** and is retained, with a docstring note, as the bridge a chart-producing route to
   (K) (the grid route) would still need. The blueprint already stated (K) in the generic form.
3. **(α)**: `hbareSplit` takes and returns the new motive `HasDistinctPencilRealization`, so its
   antecedent certifies a point of the attack's `Y(G₋)` rather than of the bare space.

### The (α) motive and its arm ripple, as landed

- `HasDistinctPencilRealization K n G` (**`Molecule/Pencil/Statement.lean`**, beside
  `HasPencilRealization`, not in `Motive.lean`: it mentions no nondegeneracy machinery, and
  `Motive.lean` imports `Arms.lean`, where the cut arm needs it) := a pencil panel realization ∧
  `∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v]` ∧ the rank target.
  Forgetful maps: `hasPencilRealization_of_distinct` (same file),
  `hasDistinctPencilRealization_of_generic` (`Motive.lean`).
- `PencilPair K n G := (Simple → Feasible → Generic) ∧ (Simple → Distinct) ∧ Bare`. Blueprint:
  new node `def:pencil-distinct-motive` + `fmlnote:pencil-distinct-motive`;
  `def:pencil-conditioned-pair` restated.
- **Arms, as they actually discharged** (against the recon's predicted table):
  | arm | predicted | landed |
  |---|---|---|
  | loop (`Pair.lean`) | vacuous, not simple | as predicted (`Graph.Simple.toLoopless`) |
  | base `\|V\| ≤ 2` (`Pair.lean`) | **single-edge rework** off `fun _ => q₀` | **no rework needed**: `pencilPair_of_ncard_le_two`'s *generic* branch already built distinct-point witnesses for the edgeless and single-edge cases and never used its feasibility hypothesis. Extracted it as `hasGenericPencilRealization_of_ncard_le_two` (simplicity only) and forgot down. The recon was reading the *bare* arm `hasPencilRealization_of_ncard_le_two` (`Arms.lean`), which is untouched and stays coincident-pointed |
  | cut (`Pair2.lean`) | "\|C\| = 0 glues; \|C\| = 1 already distinct by construction" | correct in substance, **not** in cost: there was no distinct-level cut assembly to thread, and duplicating the ~300-line bare one was unacceptable. Resolved by a **flag**: `hasPencilRealization_of_not_twoEdgeConnected_core` carries a `D : Prop` gating the distinctness rider, with `D := False` re-deriving the (statement-unchanged) bare arm and `D := True` giving the new `hasDistinctPencilRealization_of_not_twoEdgeConnected`. Its IH also takes `G' ≤ G`, which is how the consumer passes `G`'s simplicity to the two induced sides |
  | habitat `\|V\| = 3, 4` (`Base.lean`) | already nondegenerate | as predicted, one line each |
  | `hK` arm | generic ⇒ distinct | as predicted |
  | `hbareSplit` arm | kernel concludes distinct | as predicted; the antecedent is strengthened too, and `G′.Simple` comes from `Graph.splitOff_simple_of_noRigid_of_card` |
  | forgetful maps | trivial | as predicted |
  | **`hcontract`** (carried) | new W4 obligation | conclusion carries the conjunct automatically; obligation logged in `notes/pencil/workbook/W4.md` |
- **Not touched, deliberately:** `HasPencilPanelRealization` (`Statement.lean`). The checklist's
  own named fix was REFUTED by item 4 and would break `lem:pencil-self-dual`; the bare arms stay
  coincident-capable at parallel classes.
- One landed statement **did** change to carry (α): `exists_reposition_cross_incidences`
  (`Arms.lean`) now also concludes `LinearIndependent K ![pt₁u, g pt₂v]`, which its own
  construction already supplied (`hLIa` at the `exists_perp_linearIndependent` call). Blueprint
  node `lem:pencil-cut-nondegeneracy` restated in the same commit.

### The (c) adder, as landed

`pencilNondegFeasible_of_le_of_triangleFree` went into **`Steer.lean`**, not `Motive.lean`: the
lemma's last step is the W5-L6b criterion `pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_
of_triangleFree`, which lives there, and `Motive.lean` is upstream of it. Statement as the recon
spiked it, modulo argument order. The `Motive.lean` docstring of `PencilNondegFeasible.mono`
remains the record of why *restriction* is gapped at a hub demoted to degree 2.

### Residual bookkeeping this arc creates

- `hasGenericPencilRealization_of_independent_pencilRow_target` (W5-L7b) is consumer-free (above).
- The **W4 obligation** from (α) is informal-only and now recorded in
  `notes/pencil/workbook/W4.md`; no Lean statement of `hcontract` changed.
- The S-mark brief rewrite (hand-off item 3) should quote the forms in *What the kernels now are*
  verbatim, not the pinned blocks above.

## Item-6 carrier recon (2026-09-16): checklist item 6 — the BINDUC deficiency laws read against the Lean carrier

**Status: RECORDED 2026-09-16** (read-only recon; verdict accepted by the coordinator the same
day and transcribed here by the same agent, under the coordinator's pre-authorized
continuation). Read against HEAD `c41369bc`. **Headline: the item is four-sixths smaller and
one-sixth larger than the opening slot-trace said.** 6a is *proved* (sorry-free, quoted below),
not merely buildable; 6b needs a carrier the slot-trace assigned to 6c **and an extra
hypothesis without which it is false**; and only one and a half of 6c's four laws are consumed
by S14(i)–(ii).

### The question

`notes/Phase39.md` *Lemma checklist* item 6's laws are transcribed from the attack workbook
(S6(ii), S7(iii), S10(ii)) and had never been read against the project's Lean carrier. Settle,
law by law: which are statable as transcribed (with an exact typechecked signature); whether
6b's `def₃(G) = f₁ + f₂ − min(δ₁ + δ₂, 6)` survives translation into the Lean's normalization;
what carrier each of `ρ̄`, `a`, `g`, `f_sep`, `M_U` should get (or an explicit deferral); and a
build order. Method: definition bodies only (docstrings used as evidence for nothing), signature
spikes checked with `lake env lean` at this HEAD, and exact brute-force / finite-field numerics
as an adversarial check on every transcribed identity. Scratch spikes are not in the tree; every
signature below compiled, and the two proofs below compiled with **zero** `sorry`.

### Slot-trace verification, and three corrections

Every file:line pin in the opening slot-trace **holds**: `deficiency_eq_of_cutEdges_ncard_le_one`
(`Deficiency.lean:1767`, `theorem`, disjoint sides), `partitionDef_split_of_sides` (`:1468`) and
`exists_sides_separated_partitionDef_le` (`:1567`) both declared `lemma`, `TwoEdgeConnected`
(`:1166`) the only connectivity predicate (`ThreeConnected` / `kConnected` / `VertexConnect`:
zero hits tree-wide), and `fibreProduct` / `jointCount` / `sepDef` / `f_sep` zero hits (re-run,
plus `fSep`, `weldedDef`, `transmissible`, `wrench`, `attainmentLoss`; the `welded` / `fibre`
hits are prose at `Theorem55.lean:2958,3364`, `Dictionary.lean:52`, `Operations.lean:3109`,
`GenericLift.lean:75`). Corrections:

1. **6a is an instance of the landed cut law and is now proved outright** — the cheapest item in
   the checklist by a wide margin.
2. **6b is not carrier-free.** Its `δ_i = f_i − g_i` needs `g_i = def₃(H_i/uv)`, which the
   slot-trace listed among 6c's missing quantities. 6b and 6c share it. (6b does *not* need
   `f_sep`; only the S6(ii) welded law does.)
3. **6c's four laws are not "exactly the laws S14(i)–(ii) consume."** Only the fibre-product
   identity (under the S10(ii) reading) and the joint count *at `U = ⊥`* are consumed. See
   *Which laws S14(i)–(ii) actually consume* below. The phase note's sentence has been corrected
   in place in the same commit.

### Normalization findings

**Combinatorial: the Lean's `partitionDef` is the workbook's `count(P)` on the nose.**
`partitionDef G n f = D·(|P|−1) − (D−1)·d(P)` with `D = bodyBarDim n` (`Deficiency.lean:262`),
`deficiency = ⨆ f, partitionDef` (`:273`), `bodyBarDim 3 = 6 = screwDim 2`. So every
combinatorial law transcribes with `6 ↦ bodyBarDim n` and `5 ↦ bodyBarDim n − 1`, and the
statements below are `D`-general. Numerically re-verified at `D ∈ {3, 4, 6, 10}`.

**Geometric: state the laws rank-side, never motion-side.** `F.infinitesimalMotions`
(`RigidityMatrix/Basic.lean:1025`) is a submodule of `α → ScrewSpace K 2` — over **all of `α`** —
so the attack's `dim M(G) = 6|V(G)| − rank` and `Module.finrank K F.infinitesimalMotions` differ
by `6·(|α| − |V(G)|)`. Stating S10(ii)'s gluing identity on the motion side makes it carry
`|α|`; on the rank side the offsets cancel exactly and it becomes
`rank(G) = rank(H₁) + rank(H₂) + dim(ρ̄₁ + ρ̄₂) − screwDim k`. This is also the side
`HasPencilRealization` already uses (`Statement.lean:103`). **Every carrier below is
rank-side**, and the one law that cannot be (the general-`U` joint count) is exactly the one
deferred. This qualifies the R2 recon's (a): the rank bridge is exact, but only the *rank*, not
the motion dimension, is `|α|`-free.

### The `u ~ v` refutation (6b is FALSE as first stated, in **both** of its shapes)

The natural Lean phrasing of a vertex 2-cut takes the sides as `G.induce V₁`, `G.induce V₂` with
`V₁ ∩ V₂ = {u, v}` and every edge inside a side. **That is false when `u ~ v`**: the edge `uv`
lies in *both* induced sides, so its `−(D−1)` separated-case penalty is charged twice. Brute
force at `D = 6`: **346 failures in 2104 adjacent instances; 0 in 2500 non-adjacent ones.**

Minimal counterexample — `V₁ = {u, v, a}`, `V₂ = {u, v, b}`, `E(G) = {av, bv, uv}`:

| quantity | value |
|---|---|
| `def₃(G)` | **3** (all-singletons: `6·3 − 5·3`) |
| `f₁ = f₂` | 2 |
| `g₁ = g₂` | 1 |
| `max(g₁+g₂, f₁+f₂−6)` | **2** |
| `f₁+f₂ − min(δ₁+δ₂, 6)` | **2** |

Both the `max` form and the transcribed `min` form give 2 against a true value of 3, so this is
not an artifact of one shape (verified independently by the coordinator by hand). **The law needs
either `¬ G.Adj u v` or an explicit edge bipartition `E(H₁) ⊎ E(H₂) = E(G)`; neither is
optional.** With an explicit edge bipartition the law holds with no adjacency hypothesis (0
failures in 4000). `¬ G.Adj u v` is free in the consumed shape (workbook S10(iii): `w ≁ v`, from
girth ≥ 7) and is the recommended choice — **but see open decision D1; this is a statement-shape
call the user owns, not the recon's.**

Loops at `u` or `v` are harmless: `crossingEdges` never counts a loop. The *geometric* gluing
identity is **not** affected — `span F.rigidityRows` is the union of the two side row sets, so it
survives `u ~ v` (0 failures in 209 adjacent instances). That asymmetry is real and is recorded
here so a later session does not "fix" C1 by adding a hypothesis it does not need.

### Per-law dispositions

**6a — pendant law `f(H) = f(H−u) + 1` (S6(ii) first clause): STATABLE AS TRANSCRIBED, PROVED.**
It is `deficiency_eq_of_cutEdges_ncard_le_one` at `V₁ = {u}` — the cut count is 1, the singleton
side has deficiency 0 by `deficiency_of_edgeSet_empty` (`Deficiency.lean:3182`), and
`G.removeVertex u = G.deleteVerts {u} = G.induce (V(G) \ {u})` **definitionally** (mathlib
`Combinatorics/Graph/Delete.lean:176`), which is literally the cut law's second side. No
`Graph.Simple`, girth or connectivity hypothesis; `{u} ⊂ V(G)` is genuinely required. Confirmed
new: the only landed vertex-removal deficiency lemma is the **degree-2 inequality**
`removeVertex_deficiency_ge` (`Induction/SplitOffDeficiency.lean:405`).

**6b — vertex 2-cut law: STATABLE; the transcribed arithmetic is CORRECT; needs the `g` carrier
and the D1 hypothesis.** The `min(·, 6)` is *not* an analogue of the edge-cut law's
`−(D−1)·|cutEdges|` term — it is a two-way max in disguise, from splitting partitions of `V(G)`
into those keeping `u, v` together and those separating them:

    def₃(G) = max(g₁ + g₂, f₁^sep + f₂^sep − D)     ← primary, D-general
            = max(g₁ + g₂, f₁ + f₂ − D)              ← since f_i = max(g_i, f_i^sep)
            = f₁ + f₂ − min(δ₁ + δ₂, D)              ← the transcribed form

with `f_i = (G.induce V_i).deficiency n`, `g_i = (G.induce V_i).deficiencyMerged n u v`,
`δ_i = f_i − g_i`. The second step needs `δ_i ≤ D`, a corollary of the landed
`partitionDef_merge` (`Deficiency.lean:1978`) at `|S| = 2`. **The `max(g₁+g₂, f₁+f₂−D)` form
needs neither `f_sep` nor the `δ ≤ D` side lemma and is the recommended primary statement**
(decision D3). All three forms verified: 0 counterexamples in 4000 instances, at
`D ∈ {3, 4, 6, 10}`.

**C1 — "the fibre-product identity": the checklist phrase is AMBIGUOUS; under the S10(ii)
reading, STATABLE, needs the `ρ̄` carrier.** It matches two different workbook statements.
**S7(i)** (`M_U(H)/M(H/uv) ≅ ρ̄ ∩ U`) is profile machinery and is *not* consumed by S14(i)–(ii).
**S10(ii)'s gluing** (`M(G)` as the kernel of `M₁ × M₂ → (Λ²K⁴)²`, i.e. a genuine fibre product;
`dim M(G) = dim M₁ + dim M₂ − 6 − dim(ρ̄₁+ρ̄₂)`) *is*. Rank-side it is
`rank(G) = rank(H₁) + rank(H₂) + dim(ρ̄₁ ⊔ ρ̄₂) − screwDim k`, whose load-bearing core is the new
brick `R₁ ⊓ R₂ = span (jointRows (ρ̄₁ ⊔ ρ̄₂) u v)`, of dimension `screwDim k − dim(ρ̄₁+ρ̄₂)`.
Derivation: `R_i = Z_i.dualAnnihilator`
(`span_rigidityRows_eq_dualAnnihilator_infinitesimalMotions`, `Basic.lean:1086`); `Z_i` contains
every assignment arbitrary off `V_i` and constant on `V_i`, so a `φ ∈ R₁ ⊓ R₂` is supported on
`V₁ ∩ V₂ = {u,v}` with `φ_v = −φ_u`, i.e. `φ = hingeRow u v φ_u`; and `hingeRow u v r ∈ R_i ↔
r ∈ ρ̄_i.dualAnnihilator`. **The landed `le_finrank_span_rigidityRows_of_cut`
(`RigidityMatrix/Bricks.lean:284`) does not cover it on two counts** — its sides are
vertex-*disjoint* (`V₁` vs `V(G) \ V₁`) and it is an *inequality*, while S14 needs both
directions of an equality to turn `a(G) = 0` into the `ρ̄` condition. Exactness verified: 0
failures in 400 random instances over a finite field, in a faithful model (five rows per hinge
from the support extensor's annihilator).

**C2 — welded bound `ρ ≤ δ + a`, equality iff `H/uv` attains: STATABLE AS TRANSCRIBED; needs
`ρ̄`, `a`, `a_w`, `g`.** The workbook's identity form (S14 header) is `ρ′ = δ′ + a′ − a′_w`, and
its entire linear-algebraic content is the single fact **`weldedRank F u v = rank F + dim ρ̄`** —
welding adds exactly `ρ` rows. Everything else is unfolding `a`, `a_w`, `δ`, `g`. The
*inequality* form additionally needs `0 ≤ a_w` (= C4 at `U = ⊥`) and `0 ≤ a`, and the latter is
**already landed**: `BodyHingeFramework.finrank_span_rigidityRows_add_deficiency_le`
(`AlgebraicInduction/GenericityDevice.lean:564`) is exactly `0 ≤ pencilLoss`. Verified: `rank_w =
rank + ρ` 0/400; `ρ = δ + a − a_w` held on all 400 single-side instances; `a, a_w ≥ 0` never
violated.

**C3 — welded pendant `g(H) = max(g(H−u), f_sep(H−u) − 5)`: STATABLE AS TRANSCRIBED; needs `g`
and `f_sep`; NOT on the consumed path.** Correct with `5 = D − 1` (0 counterexamples in 5070
instances, at `D ∈ {3,4,6,10}`), and it **requires `w ≠ v`** — with `w = v` the right statement
is `g(H) = def₃(H−u)`. It is purely combinatorial, so it belongs with 6a/6b rather than with the
geometric 6c; and it is S6's side-degree-1 reduction, while S14's `H′` has side-degree ≥ 2 at
both ends (S10(iii)). It is the **only** law in item 6 that needs an `f_sep` carrier. Its S6(ii)
companion `δ(H) = min(δ′ + 1, D)` is in the same slot (also verified, 0/5070).

**C4 — joint count `dim M_U(H) ≥ 6 + max(g, f + dim U − 6)`: needs a carrier; DEFER the general
`U`, BUILD the `U = ⊥` instance.** The general-`U` law is the block-profile machinery
(S7(iii)→S7(iv), "excess = attainment loss"), whose consumer is the O4/S9/S10 block lists — and
**workbook S14(vi) states that (O4″) is not consumed**: "the consumer needs `Π_w ⊄ ρ̄′` and the
rest of the `m = 2` list, and (iii) derives all of it from the split-off antecedent." But
`U = ⊥` *is* consumed: it is exactly `0 ≤ a_w`, which S14(i)'s proof uses at the step "`dim ∩ =
−a′_w`, so both vanish." The general form is also the one place a motion-side statement is
unavoidable, so the `|α|` offset reappears there — a second reason to defer it.

### Which laws S14(i)–(ii) actually consume

Traced against the workbook text, not the checklist's summary of it. S14(i) reduces to:

    a(G₋) = a′ + a(ear) + min(δ′+δ_ear, 6) − dim(ρ̄′ ⊔ ρ̄_ear)      [C1 + 6b]
    dim(ρ̄′ ⊔ ρ̄_ear) = ρ′ + ρ_ear − dim(ρ̄′ ⊓ ρ̄_ear)                [mathlib]
    ρ′ = δ′ + a′ − a′_w                                             [C2]
    0 ≤ a′_w  [C4 at U = ⊥],  0 ≤ a′  [landed]

`δ′+m ≤ 6` then forces `dim ∩ = −a′_w`, hence both zero; `δ′+m > 6` forces `a′ = 0` and a full
sum. **Complete — no other item-6 law enters.** C3 and the general-`U` C4 do not appear. The
composite is worth landing as one statement (`pencilLoss_vertexTwoCut` below): it *is* S10(ii)'s
attainment criterion, and it is the most valuable single thing item 6 can produce.

### The carriers, with sites

Names checked free tree-wide (`relScrews`, `jointRows`, `jointMotions`, `weldPair`,
`weldedRank`, `weldedLoss`, `deficiencyMerged`, `deficiencySep`, `pairDelta`, `pencilLoss`: zero
hits each). "Forced" = the use in S14(i)–(ii) leaves no real choice.

**Combinatorial — site `Molecular/Deficiency.lean`** (compiled against that file's own import
surface):

```lean
noncomputable def deficiencyMerged (G : Graph α β) (n : ℕ) (u v : α) : ℤ :=   -- g
  ⨆ f : {f : α → α // f u = f v}, G.partitionDef n f.1

noncomputable def deficiencySep (G : Graph α β) (n : ℕ) (u v : α) : ℤ :=      -- f_sep
  ⨆ f : {f : α → α // f u ≠ f v}, G.partitionDef n f.1

noncomputable def weldPair (G : Graph α β) (u v : α) : Graph α β :=           -- H/uv
  open Classical in G.map (fun x => if x = u then v else x)

noncomputable def pairDelta (G : Graph α β) (n : ℕ) (u v : α) : ℤ :=          -- δ
  G.deficiency n - G.deficiencyMerged n u v
```

`deficiencySep` is junk when `u = v` (an `iSup` over an empty subtype), so every law using it
carries `u ≠ v`; `deficiencyMerged`'s subtype is always inhabited by the constant labelings.

**Geometric — site `Molecular/RigidityMatrix/Bricks.lean`, `namespace BodyHingeFramework`**
(compiled against `RigidityMatrix/Basic.lean`'s surface, so the whole of Layer B fits there; the
file is a `module` with a `public section`, so new declarations inherit that and need no extra
annotation):

```lean
noncomputable def relScrews (F : BodyHingeFramework K k α β) (u v : α) :        -- ρ̄_{uv}
    Submodule K (ScrewSpace K k) :=
  Submodule.map (screwDiff v u) F.infinitesimalMotions

noncomputable def jointRows (U : Submodule K (ScrewSpace K k)) (u v : α) :
    Set (Module.Dual K (α → ScrewSpace K k)) :=
  (fun r => hingeRow u v r) '' U.dualAnnihilator

noncomputable def jointMotions (F : BodyHingeFramework K k α β)                 -- M_U(H)
    (U : Submodule K (ScrewSpace K k)) (u v : α) : Submodule K (α → ScrewSpace K k) :=
  F.infinitesimalMotions ⊓ Submodule.comap (screwDiff v u) U

noncomputable def weldedRank (F : BodyHingeFramework K k α β) (u v : α) : ℕ :=
  Module.finrank K
    (Submodule.span K (F.rigidityRows ∪ jointRows (⊥ : Submodule K (ScrewSpace K k)) u v))
```

Answering the two questions the dispatch asked directly: **`ρ̄` is a `Submodule K (ScrewSpace K
2)`** — the image of the landed `infinitesimalMotions` under the landed `screwDiff v u`
(`Basic.lean:474`); **`M_U` is a `Submodule K (α → ScrewSpace K 2)`, neither a rank nor a
`Matroid`** — its rank-side shadow is `span (rigidityRows ∪ jointRows U u v)`, and the project's
`Matroid` layer (`matroidMG`) is the purely combinatorial count matroid, unrelated. `ρ̄`,
`jointMotions` and `weldedRank` are **forced**. `jointRows` is mildly free (S7(ii) phrases the
same object as bars along a spanning set of `U^⊥` via the Klein form), but the annihilator
phrasing is the idiom the landed `hingeConstraint_iff_hingeRowBlock` already uses, and it makes
`U = ⊥` (the weld) and general `U` (the profiles) **one** definition — so the general-`U` carrier
costs nothing even though the general-`U` *laws* are deferred.

**Loss carriers — site a new `Molecular/Molecule/Pencil/TwoCut.lean`** (these need
`deficiency`/`bodyBarDim`, so they cannot live in a `module` file — the constraint recorded at
`AlgebraicInduction/PanelLayer.lean:2019`; verified that `Molecule/Pencil/Arms.lean`'s import
surface sees `finrank_span_rigidityRows_add_deficiency_le`, `Graph.deficiency`,
`Graph.removeVertex`, `rigidityRows`, `infinitesimalMotions` and `screwDiff` simultaneously):

```lean
noncomputable def pencilLoss [Finite α] (F : BodyHingeFramework K k α β) (n : ℕ) : ℤ :=   -- a
  (screwDim k : ℤ) * ((V(F.graph).ncard : ℤ) - 1) - F.graph.deficiency n
    - (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)

noncomputable def weldedLoss [Finite α] (F : BodyHingeFramework K k α β)                 -- a_w
    (n : ℕ) (u v : α) : ℤ :=
  (screwDim k : ℤ) * ((V(F.graph).ncard : ℤ) - 1) - F.graph.deficiencyMerged n u v
    - (F.weldedRank u v : ℤ)
```

`pencilLoss` is forced: it is exactly the negation of `HasPencilRealization`'s rank conjunct
(`= 0` iff `G` attains), and `0 ≤ pencilLoss` is landed. `weldedLoss`'s target is
`screwDim k·(|V|−1) − g`, **not** `·(|V|−2)`: the welded space sits inside the `|V|`-body
assignment space and `a_w = (6|V| − rank_w) − 6 − g`. The `(|V|−2)` shape was the recon's own
first guess and the numerics caught it.

### Two siting corrections (both found by compiling, not by reading)

1. **6a does not site in `Deficiency.lean`.** `Graph.removeVertex` is defined at
   `Induction/Operations.lean:727`, **downstream** of `Deficiency.lean` (the only `removeVertex`
   occurrence in `Deficiency.lean` is prose, at line 2877). Compiled against `Deficiency.lean`'s
   own import surface the proof below fails with *"The environment does not contain
   `Graph.removeVertex`"*; compiled against **`Induction/SplitOffDeficiency.lean`**'s surface it
   is **exit 0, zero `sorry`**, with one further edit — the `open
   CombinatorialRigidity.Molecular` line must go, since that namespace does not exist at that
   surface and nothing in the proof needs it (everything is `Graph.*`). **6a therefore sites in
   `Induction/SplitOffDeficiency.lean`, immediately beside its degree-2 inequality sibling
   `removeVertex_deficiency_ge` (`:405`)** — the natural home anyway. (The rest of Layer A —
   `deficiencyMerged`, `deficiencySep`, `weldPair`, `pairDelta`, `partitionDef_map`, 6b — *does*
   compile at `Deficiency.lean`'s surface; only the `removeVertex`-using leaves move.)
2. **`weldPair` must not use `Graph.collapseTo`.** It lives at
   `Induction/ReducibleVertex.lean:1451`, also downstream of `Deficiency.lean`. The inline `open
   Classical in fun x => if x = u then v else x` is **provably equal** to `collapseTo v {u, v}`
   (compiled) and keeps the definition upstream.

Both are the same question — *does the site's import surface actually contain the names?* — and
the first was missed on the recon's first pass. A build agent told "drop it into
`Deficiency.lean`" would have lost a cycle to it.

### The two proofs, sorry-free

`partitionDef_map` is general, new, and is what makes the two `g`-carriers interchangeable — so
decision D4 is settled by a proof rather than by prose. Both compiled at the sites named above
with **zero** `sorry`.

```lean
/-- **6a — the pendant law.** Site: `Induction/SplitOffDeficiency.lean`. -/
private lemma cutEdges_singleton_eq_setOf_isNonloopAt (G : Graph α β) (u : α) :
    G.cutEdges {u} = {e | G.IsNonloopAt e u} := by
  ext e
  simp only [cutEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff, Graph.IsNonloopAt]
  constructor
  · rintro ⟨_, x, y, hl, rfl, hy⟩
    exact ⟨y, fun h => hy h, hl⟩
  · rintro ⟨y, hy, hl⟩
    exact ⟨hl.edge_mem, u, y, hl, rfl, fun h => hy h⟩

theorem deficiency_removeVertex_of_degree_eq_one
    [Finite α] [Finite β] {G : Graph α β} {n : ℕ} (hD : 1 ≤ Graph.bodyBarDim n) {u : α}
    (hssub : ({u} : Set α) ⊂ V(G)) (hdeg : G.degree u = 1) :
    G.deficiency n = (G.removeVertex u).deficiency n + 1 := by
  have hsplit := G.degree_eq_ncard_add_ncard u
  rw [hdeg] at hsplit
  have hloopcard : {e | G.IsLoopAt e u}.ncard = 0 := by omega
  have hnl : {e | G.IsNonloopAt e u}.ncard = 1 := by omega
  have hcut : (G.cutEdges {u}).ncard = 1 := by
    rw [cutEdges_singleton_eq_setOf_isNonloopAt]; exact hnl
  have hloop : ∀ e, ¬ G.IsLoopAt e u := by
    intro e he
    have : ({e} : Set β) ⊆ {e | G.IsLoopAt e u} := by simpa using he
    have := Set.ncard_le_ncard this (Set.toFinite _)
    simp [hloopcard] at this
  have key := deficiency_eq_of_cutEdges_ncard_le_one (G := G) (n := n) hD
      (Set.singleton_nonempty u) hssub (by omega)
  have hE : E(G.induce ({u} : Set α)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [Graph.edgeSet_induce] at he
    obtain ⟨x, y, hl, hx, hy⟩ := he
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    exact hloop e hl
  have hV : V(G.induce ({u} : Set α)) = ({u} : Set α) := rfl
  have h0 : (G.induce ({u} : Set α)).deficiency n = 0 := by
    rw [deficiency_of_edgeSet_empty hE, hV, Set.ncard_singleton]
    simp
  rw [key, h0, hcut, removeVertex]
  push_cast
  rw [Graph.deleteVerts]
  ring
```

```lean
/-- **`partitionDef` under a vertex map**, and the `g`-carrier bridge.
Site: `Molecular/Deficiency.lean`. -/
theorem partitionDef_map (G : Graph α β) (n : ℕ) (c h : α → α) :
    (G.map c).partitionDef n h = G.partitionDef n (h ∘ c) := by
  have hnp : (G.map c).numParts h = G.numParts (h ∘ c) := by
    show (h '' (c '' V(G))).ncard = ((h ∘ c) '' V(G)).ncard
    rw [Set.image_comp]
  have hce : (G.map c).crossingEdges h = G.crossingEdges (h ∘ c) := by
    ext e
    show (e ∈ E(G) ∧ ∃ x y, (G.map c).IsLink e x y ∧ h x ≠ h y) ↔
      (e ∈ E(G) ∧ ∃ x y, G.IsLink e x y ∧ (h ∘ c) x ≠ (h ∘ c) y)
    simp only [Graph.map_isLink, Function.comp_apply]
    constructor
    · rintro ⟨heE, x, y, ⟨x₀, y₀, hl, rfl, rfl⟩, hne⟩
      exact ⟨heE, x₀, y₀, hl, hne⟩
    · rintro ⟨heE, x₀, y₀, hl, hne⟩
      exact ⟨heE, c x₀, c y₀, ⟨x₀, y₀, hl, rfl, rfl⟩, hne⟩
  simp only [partitionDef, hnp, hce]

theorem comp_collapseTo_pair_eq {f : α → α} {u v : α} (h : f u = f v) :
    f ∘ collapseTo v {u, v} = f

theorem deficiency_weldPair_eq_deficiencyMerged [Finite α] (G : Graph α β) (n : ℕ) (u v : α) :
    (G.weldPair u v).deficiency n = G.deficiencyMerged n u v
```

(the last by `le_antisymm` + `ciSup_le` + `le_ciSup_of_le (Finite.bddAbove_range …)` +
`comp_collapseTo_pair_eq`; all three compiled sorry-free).

The sibling repo's merge trap was checked against `Graph.map`'s **body** (mathlib
`Combinatorics/Graph/Maps.lean:39`): `V(G.map c) = c '' V(G)` — the merged-away vertex **does not
survive**, it is not a twin — `E(G.map c) = E(G)`, and edges between identified vertices become
loops, which `crossingEdges` correctly ignores.

### The remaining statements (all typechecked with `sorry`)

```lean
-- 6b, both forms; note `hnonadj` (decision D1).
theorem deficiency_eq_of_vertexTwoCut [Finite α] [Finite β] {G : Graph α β} {n : ℕ}
    (hD : 1 ≤ Graph.bodyBarDim n) {V₁ V₂ : Set α} {u v : α} (huv : u ≠ v)
    (hnonadj : ¬ G.Adj u v)
    (hcover : V₁ ∪ V₂ = V(G)) (hoverlap : V₁ ∩ V₂ = {u, v})
    (hsep : ∀ e x y, G.IsLink e x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    G.deficiency n
      = max ((G.induce V₁).deficiencyMerged n u v + (G.induce V₂).deficiencyMerged n u v)
          ((G.induce V₁).deficiency n + (G.induce V₂).deficiency n
            - (Graph.bodyBarDim n : ℤ))

theorem deficiency_eq_of_vertexTwoCut' -- same hypotheses
    G.deficiency n
      = (G.induce V₁).deficiency n + (G.induce V₂).deficiency n
        - min ((G.induce V₁).pairDelta n u v + (G.induce V₂).pairDelta n u v)
              (Graph.bodyBarDim n : ℤ)

-- Layer B.
theorem finrank_span_jointRows [Finite α] {k : ℕ} {u v : α} (huv : u ≠ v)
    (U : Submodule K (ScrewSpace K k)) :
    Module.finrank K (Submodule.span K (jointRows (α := α) U u v))
      = screwDim k - Module.finrank K U

theorem inf_span_rigidityRows_span_jointRows_top [Finite α] [Finite β] {k : ℕ}
    (F : BodyHingeFramework K k α β) (u v : α) :
    Submodule.span K F.rigidityRows
        ⊓ Submodule.span K (jointRows (⊥ : Submodule K (ScrewSpace K k)) u v)
      = Submodule.span K (jointRows (F.relScrews u v) u v)

theorem weldedRank_eq [Finite α] [Finite β] {k : ℕ}
    (F : BodyHingeFramework K k α β) {u v : α} (huv : u ≠ v) :
    F.weldedRank u v
      = Module.finrank K (Submodule.span K F.rigidityRows)
        + Module.finrank K (F.relScrews u v)

-- C1′ and C1. The sides are written in the project's own idiom
-- (cf. `span_rigidityRows_eq_of_supportExtensor_agree`, `Molecule/Pencil/Arms.lean:670`),
-- which the *statements* do not depend on, so all of Layer B fits in `Bricks.lean`.
theorem inf_span_rigidityRows_of_vertexTwoCut [Finite α] [Finite β] {k : ℕ}
    (F : BodyHingeFramework K k α β) {V₁ V₂ : Set α} {u v : α} (huv : u ≠ v)
    (hcover : V₁ ∪ V₂ = V(F.graph)) (hoverlap : V₁ ∩ V₂ = {u, v})
    (hsep : ∀ e x y, F.graph.IsLink e x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    Submodule.span K
        (⟨F.graph.induce V₁, F.supportExtensor⟩ : BodyHingeFramework K k α β).rigidityRows
      ⊓ Submodule.span K
        (⟨F.graph.induce V₂, F.supportExtensor⟩ : BodyHingeFramework K k α β).rigidityRows
      = Submodule.span K (jointRows
          ((⟨F.graph.induce V₁, F.supportExtensor⟩ : BodyHingeFramework K k α β).relScrews u v
            ⊔ (⟨F.graph.induce V₂, F.supportExtensor⟩ : BodyHingeFramework K k α β).relScrews u v)
          u v)

theorem finrank_span_rigidityRows_vertexTwoCut_eq -- same hypotheses
    (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = (Module.finrank K (Submodule.span K (side₁).rigidityRows) : ℤ)
        + (Module.finrank K (Submodule.span K (side₂).rigidityRows) : ℤ)
        + (Module.finrank K ↥(side₁.relScrews u v ⊔ side₂.relScrews u v) : ℤ)
        - (screwDim k : ℤ)

-- Layer C.
theorem weldedLoss_nonneg [Finite α] [Finite β] {k n : ℕ}
    (F : BodyHingeFramework K k α β) (hn : Graph.bodyBarDim n = screwDim k)
    (hne : V(F.graph).Nonempty)
    (hC : ∀ e u v, F.graph.IsLink e u v → F.supportExtensor e ≠ 0) {u v : α} (huv : u ≠ v)
    (hu : u ∈ V(F.graph)) (hv : v ∈ V(F.graph)) :
    0 ≤ F.weldedLoss n u v

theorem finrank_relScrews_eq [Finite α] [Finite β] {k : ℕ}
    (F : BodyHingeFramework K k α β) (n : ℕ) {u v : α} (huv : u ≠ v) :
    (Module.finrank K (F.relScrews u v) : ℤ)
      = F.graph.pairDelta n u v + F.pencilLoss n - F.weldedLoss n u v

-- S10(ii)'s attainment criterion, the arc's headline target.
theorem pencilLoss_vertexTwoCut [Finite α] [Finite β] {n : ℕ}
    (F : BodyHingeFramework K 2 α β) {V₁ V₂ : Set α} {u v : α} (huv : u ≠ v)
    (hnonadj : ¬ F.graph.Adj u v) (hn : Graph.bodyBarDim n = screwDim 2)
    (hcover : V₁ ∪ V₂ = V(F.graph)) (hoverlap : V₁ ∩ V₂ = {u, v})
    (hsep : ∀ e x y, F.graph.IsLink e x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    F.pencilLoss n
      = side₁.pencilLoss n + side₂.pencilLoss n
        + min ((F.graph.induce V₁).pairDelta n u v + (F.graph.induce V₂).pairDelta n u v)
              (screwDim 2 : ℤ)
        - (Module.finrank K ↥(side₁.relScrews u v ⊔ side₂.relScrews u v) : ℤ)

-- S6(ii)'s remaining two clauses (Layer A6, off the consumed path).
theorem deficiencyMerged_eq_of_degree_eq_one [Finite α] [Finite β] {G : Graph α β} {n : ℕ}
    {u v w : α} (hdeg : G.degree u = 1) (hlink : G.Adj u w) (huv : u ≠ v) (hwv : w ≠ v)
    (hv : v ∈ V(G)) :
    G.deficiencyMerged n u v
      = max ((G.removeVertex u).deficiencyMerged n w v)
          ((G.removeVertex u).deficiencySep n w v - ((Graph.bodyBarDim n : ℤ) - 1))

theorem pairDelta_eq_of_degree_eq_one -- same hypotheses
    G.pairDelta n u v
      = min ((G.removeVertex u).pairDelta n w v + 1) (Graph.bodyBarDim n : ℤ)
```

(`side_i` abbreviates `⟨F.graph.induce V_i, F.supportExtensor⟩ : BodyHingeFramework K k α β`,
written out in full in the compiled spikes.)

### Build order

Layers A and B are independent; C depends on both. The order inside each layer is the
dependency order.

| # | leaf | site | depends on |
|---|---|---|---|
| A1 | `deficiency_removeVertex_of_degree_eq_one` (**6a**) | `Induction/SplitOffDeficiency.lean` | landed only — **proof above, sorry-free** |
| A2 | the four combinatorial carriers + `partitionDef_map` + `deficiency_weldPair_eq_deficiencyMerged` + `bddAbove`/nonneg helpers | `Deficiency.lean` | landed only — bridge proof above, sorry-free |
| A3 | `deficiency_eq_max` (`f = max(g, f_sep)`), `pairDelta_le_bodyBarDim` (`δ ≤ D`, via `partitionDef_merge`) | `Deficiency.lean` | A2 |
| A4 | **6b** `deficiency_eq_of_vertexTwoCut` (max form) | `Deficiency.lean` | A2 — the substantive combinatorial leaf: free refinement + two-case exact split |
| A5 | **6b′** the `min` form | `Deficiency.lean` | A3, A4 |
| A6 | **C3** + `pairDelta_eq_of_degree_eq_one` | `Induction/SplitOffDeficiency.lean` (uses `removeVertex`) | A2, A3 — **optional, D2** |
| B1 | `relScrews`, `jointRows`, `jointMotions`, `weldedRank` | `RigidityMatrix/Bricks.lean` | landed |
| B2 | `finrank_span_jointRows` | `Bricks.lean` | B1, `linearIndependent_hingeRow` (`Basic.lean:638`) |
| B3 | `inf_span_rigidityRows_span_jointRows_top` | `Bricks.lean` | B1, `span_rigidityRows_eq_dualAnnihilator_infinitesimalMotions` (`Basic.lean:1086`) |
| B4 | **C2-core** `weldedRank_eq` | `Bricks.lean` | B2, B3 |
| B5 | **C1′** `inf_span_rigidityRows_of_vertexTwoCut` | `Bricks.lean` | B1–B3 — genuinely new (the landed brick is disjoint-sided *and* an inequality) |
| B6 | **C1** `finrank_span_rigidityRows_vertexTwoCut_eq` | `Bricks.lean` | B5 |
| C1ℓ | `pencilLoss`, `weldedLoss`; `0 ≤ pencilLoss` | new `Molecule/Pencil/TwoCut.lean` | A2, B1, `finrank_span_rigidityRows_add_deficiency_le` |
| C2ℓ | **L-B** `weldedLoss_nonneg` (= C4 at `U = ⊥`) | `TwoCut.lean` | C1ℓ, A2 |
| C3ℓ | **C2** `finrank_relScrews_eq` (`ρ = δ + a − a_w`) | `TwoCut.lean` | B4, C1ℓ |
| C4ℓ | **L-E** `pencilLoss_vertexTwoCut` — S10(ii)'s attainment criterion | `TwoCut.lean` | A4/A5, B6, C1ℓ |

### Deferred, with reasons (not silence)

Each is tracked as a checklist sub-item in `notes/Phase39.md`, per top-level `CLAUDE.md`
(*assembly is not a deferral category*). All of them become cheap once B1 lands, so every
deferral here is easy to reverse.

- **The general-`U` joint count (S7(iii))** — profile machinery keyed to O4; S14(vi) says (O4″)
  is not consumed. Only `U = ⊥` (C2ℓ) is on the path.
- **`finrank_jointMotions_eq` (S7(i))**, the `M_U` fibre identity — same reason; also the one
  statement that must be motion-side, hence `|α|`-laden.
- **S7(ii)** (the bar reading of `M_U`), **S7(v)** (Klein self-duality), **S9** (the `ear1`
  composition criterion) — the same block-profile family.
- **A6 / C3** — combinatorial but off the consumed path (D2).

### What item 6 does NOT reach

Even with all of Layers A–C landed, **S14(i)–(ii) is not Lean-reachable**, and both gaps are
outside item 6. This is the single most important thing for a later session not to re-discover.

- **The S8 ear-profile facts.** S14(i)–(ii) consume that `ρ̄(ear_k)` is `(k+1)`-dimensional and
  that `ear_k` attains and welded-attains (`a(ear) = 0`). No carrier, and not in item 6's list.
- **No configuration-variety layer.** S14 works "at the generic point of an irreducible component
  `Y` of `Y°(H′;ϕ)`". Read from the bodies: `HasPencilRealization` (`Statement.lean:103`),
  `HasDistinctPencilRealization` (`:131`) and `HasGenericPencilRealization` (`Motive.lean:141`)
  are **single-configuration existentials**, and `IsNondegPencilRealization` (`Motive.lean:111`)
  is a nondegeneracy predicate, not a generic point; the project's genericity machinery
  (`AlgebraicInduction/GenericityDevice.lean`) is polynomial-non-vanishing, not
  irreducible-components. S14's (α) irreducibility, (β) closure-of-the-nondegenerate-locus and
  (γ) descent have no Lean surface at all.

So item 6's honest framing is: **it lands the pointwise combinatorial and linear-algebraic
skeleton of S10(ii) and S14(i)–(ii)** — real, durable, and reusable — while the step itself needs
a variety layer that is a separate and much larger decision.

### Open decisions (D1–D5) — recommendations only; none is settled here

Recorded as OPEN in `notes/Phase39.md` *Blockers*, where the user's answer can be transcribed
against them.

- **D1 — `¬ G.Adj u v` vs. an explicit edge bipartition in 6b.** The law is *false* without one
  of the two (counterexample above). *Recommendation:* `¬ G.Adj u v` — free in the consumed
  shape, much cleaner in Lean. **Statement-shape call; the user's.**
- **D2 — is C3 (+ `δ = min(δ′+1, D)`) in item 6's scope?** It is the only law needing
  `deficiencySep`, and it is off the consumed path. *Recommendation:* keep it as an explicitly
  deferred checklist entry; build it only if S6's reduction becomes consumed.
- **D3 — primary form of 6b.** *Recommendation:* `max(g₁+g₂, f₁+f₂−D)` primary, the transcribed
  `min` form a corollary; the max form needs neither `f_sep` nor `δ ≤ D`.
- **D4 — `g`'s public face.** Both carriers are *equal* (proved), so this is only which one
  downstream statements read. *Recommendation:* define both, state the laws in
  `deficiencyMerged` (what the proofs run on), keep `weldPair` as the faithful `H/uv`.
- **D5 — does item 6 open a blueprint chapter?** Item 6 lands foundations with **no current Lean
  consumer** (both kernels are carried hypotheses). Forward mode normally wants red nodes; a
  coordinator/user call whether these become a blueprint section or stay a *Layer plan* in the
  phase note.

### What would change this

A landed counterexample to any identity above; a 2-cut instance where `def₃(G)` disagrees with
the max form under `¬ G.Adj u v`; a configuration where `rank(G) ≠ rank(H₁) + rank(H₂) +
dim(ρ̄₁+ρ̄₂) − 6`; or a reading of S14(i)–(ii) that consumes C3 or the general-`U` C4 (which
would move them back onto the critical path). The numerics behind each claim are brute-force
over all set partitions (combinatorial laws, `D ∈ {3,4,6,10}`) and exact finite-field Gaussian
elimination on the five-rows-per-hinge model (geometric laws); they were scratch-only, and the
identities and instance counts are recorded above so a re-run is reproducible.

## C2ℓ route spike (2026-09-17): `weldedRank` is a codimension, and the weld-graph route's two objections are refuted

**Status: RECORDED 2026-09-17** (compiler-checked spike, read-only; landed the same day as the
C2ℓ slice). The question the coordinator dispatched: does `0 ≤ weldedLoss` (**C2ℓ**, pinned in
*The remaining statements* above) compose out of landed objects, and by which route? The carrier
recon had asserted C2ℓ "is exactly `0 ≤ a_w`, which S14(i)'s proof uses" without deriving it.
Method: a throwaway `.lean` in the project tree that BUILDS the candidate chain and reports the
kernel's residual goals. **There were none** — the chain closed sorry-free, and it is the landed
C2ℓ slice. Leaves, sites and hypotheses are in `notes/Phase39.md` *Lemma checklist*, item 6, the
C2ℓ entry; this section records only what the spike **settled or refuted**, so a later reader does
not re-derive it.

### The pivot

`weldedRank u v + finrank (jointMotions ⊥ u v) = screwDim k · |α|`
(`weldedRank_add_finrank_jointMotions_bot`, B7). The welded row rank *is* a codimension, so the
Layer-B carriers already turn any lower bound on welded motions into an upper bound on
`weldedRank` — which is what `0 ≤ a_w` asks for. Two amendments to the dispatch's reading of it:

1. **`Submodule.dualAnnihilator_inf_eq` does not exist.** The lemma is
   `Subspace.dualAnnihilator_inf_eq` (`Mathlib/LinearAlgebra/Dual/Lemmas.lean:862`, in that file's
   second `namespace Subspace`, opening at `:833`), direction `(W ⊓ W').dualAnnihilator =
   W.dualAnnihilator ⊔ W'.dualAnnihilator`, hence used **right-to-left**; it needs **no**
   `FiniteDimensional` instance. The namespace was the miss, not the existence — the same shape of
   error as F41, and worth checking that way round next time.
2. **The `comap`/`ker` orientation flip needs its own bridge.** `map_screwDiff_comm` pays the
   `screwDiff v u` / `screwDiff u v` mismatch on the *image* side only; on `jointMotions`'
   `comap` side it is `Submodule.comap_bot` + `sub_eq_zero` + one `.symm`. Recorded in B7's
   docstring because a reader who knows `map_screwDiff_comm` will expect it to serve.

### Why the counting argument transfers verbatim

`IsPartitionConstant f S` is *defined* as `∀ u v, f u = f v → S u = S v`
(`AlgebraicInduction/PanelLayer.lean:1677`) — read from the body, not a docstring. So a labeling
keeping `u, v` together has `partitionMotions f ≤ jointMotions ⊥ u v`, and the landed relative hub
`screwDim_mul_compl_add_deficiency_le_finrank_infinitesimalMotions` (`PanelLayer.lean:2187`) runs
unchanged with the attaining labeling drawn from `{f // f u = f v}`. Exactly **two** steps differ:
the normalization's `g u = g v`, and the final `finrank_mono` target.

### `hu`/`hv` are provably necessary (derivation, not a compiled witness)

With `u, v ∉ V(G)` the merge constraint is free — `partitionDef` reads only `f|_{V(G)}` — so
`g = def(G̃)` and `δ = 0`, while the weld still adds a full `screwDim k` rows. For `G` a single
vertex with no edges this gives `weldedLoss = −screwDim k < 0`. Also in `weldedLoss_nonneg`'s
docstring. The pinned `hne` by contrast **is** dead: it is `⟨u, hu⟩`.

### The weld-graph route (S14's `H/uv` on a contracted body set): dead by supersession ONLY

Both reasons it was thought worse are **wrong**, and two sorry-free witnesses say so (spike-only,
not landed — nothing consumes them):

- **No support-extensor design decision exists.** `Graph.weldPair` is `G.map (fun x => if x = u
  then v else x)`, which keeps the same edge type `β` and edge set, so
  `⟨F.graph.weldPair u v, F.supportExtensor⟩` is canonical, and
  `infinitesimalMotions (weldPair …) = comap (LinearMap.funLeft K _ c) F.infinitesimalMotions`.
- **The guessed offset `weldedRank = rank(G/uv) + screwDim k` is right**, on the same body set:
  `range (funLeft K _ c) = ker (screwDiff u v)` (compiled), and `ker (funLeft K _ c)` is the free
  value at `u` (as `u ∉ range c`), of dimension `screwDim k`; the comap dimension formula then
  gives the offset. `weldedRank`'s docstring caution about "the offset where the recon's first
  normalization went wrong" is about the loss's `(|V|−2)` **coefficient**, a different thing.

So the route is viable and merely redundant: it would additionally need the comap dimension
lemma and `V(weldPair u v).ncard = V(G).ncard − 1`. Do not revive it to *replace* C2ℓ; the
witnesses above are the useful residue.

### What would change this

A consumer that needs the welded rank *on the contracted body set* rather than as extra rows on
`α` (that is the weld-graph route's one genuine advantage, and it would want the two witnesses
above landed); or the general-`U` joint count coming back onto the consumed path, which would
make `jointMotions`' motion-side `|α|` dependence visible again.

## X₀ architecture recon (2026-09-25): the `X₀` theorems against the Lean consumer

*A read-only recon (W4-reopen, *Next* item 3), against `4aea6913`, for the PI's pending
architecture call. The question: if §(K-main)'s (MC-89), (MC-133)(ii) and (MC-157) hold, which of
the headline's carried hypotheses do they discharge, what route would the Lean take, what would it
cost, and can a landed theorem stand in for Jackson–Jordán? Every Lean claim below was read from
definition bodies. The spike at the end was elaborated by the recon and re-elaborated by the
coordinator: `lake env lean` on the built tree, ~32 s. It has exactly two `sorry`s. **Nothing here
is a decision**; the calls are listed at the end.*

**Verdict.**
1. **The `X₀` theorems discharge `hK` and `hbareSplit` in full, and `hcontract` except the bare
   motive at a loopless, non-simple, 2EC `G`.** That piece is **W4-A (W4-L1)**: parked, buildable,
   no kernel (§ *W4 decomposition recon*, "W4-A — the non-simple bare producer"; KT Lemma 6.2
   mirror, about 2–3 commits). It lies structurally outside `X₀`: at projectively distinct points
   parallel hinges fall on one line and the rank is capped (`HasDistinctPencilRealization`'s
   docstring).
2. **A simpler top-level route compiles**: `pencil_conjecture_of_arms_pair`, with one arm serving as
   both `hcontract` and `hsplit`. Not 2EC goes to the landed `pencilPair_of_not_twoEdgeConnected`.
   2EC and simple goes to (MC-157) and (MC-133)(ii). 2EC and non-simple goes to W4-A. It needs no
   `hK`, `hbareSplit`, `hcard`, `hfresh` or feasibility back-transfer, and edits no protected
   declaration. W5-L7 (`hK`, `hbareSplit`, `pencilPair_of_splitOff_of_habitat`, the `|V| = 3, 4`
   leaves, `hfresh`) goes off the consumed path and stays landed, unedited.
3. **No landed theorem replaces Jackson–Jordán.** What `X₀` takes from it is exactly KT Theorem 5.6
   at `d = 2`: the meet model, simple graphs. At `z = 0` the flex space `F(q)` is a
   `PanelHingeFramework K 1` with normals `(x_v, y_v, 1)`, and Jackson–Jordán's equality is its
   `RankHypothesis (G.deficiency 2)` at generic normals. Every Jackson–Jordán use in (MC-89)
   ((MC-141)'s list) is at a simple graph. The landed form,
   `PanelHingeFramework.rankHypothesis_of_theorem_55_gen` (`Theorem55.lean`), takes `hd : 3 ≤ n` and
   derives `6 ≤ Graph.bodyBarDim n` at once. The landed 3D theorem is no substitute: it gives the
   rank at generic panel-hinge points, and `X₀`'s flat points are special. **The one candidate is
   extending the landed spine to `n = 2`**, which would be field-general for free (Phase 33).
4. **Cost.** The route is a multi-phase formalization, comparable in kind to KT Cases I–III
   (Phases 21–23). It has roughly 60–70 load-bearing claims, a judgement: the explicit citation
   closure is 40 labels for (MC-89) and 44 with (MC-133), (MC-157), and proofs lean on more.
   Jackson–Jordán, or its `n = 2` replacement, is a second programme on top.

**The consumer map** (from the bodies).
- `G.deficiency 3` is the corpus's `def₃`, and `deficiency 2` its `def₂`.
- `IsProperRigidSubgraph H G 3` is `H ≤ G ∧ H.IsKDof 3 0 ∧ 2 ≤ |V(H)| ∧ V(H) ⊊ V(G)`, i.e.
  `def₃`-rigidity; the `X₀` route never uses it.
- `screwDim 2 = 6` and `bodyBarDim 2 = screwDim 1 = 3` (by `decide`).
- `HasCoplanarPanelRealization` needs `supportExtensor e ≠ 0` at every `e : β`. That is trivial off
  `E(G)`, as (MC-157)'s proof does.

| carried piece | discharged by | left over |
|---|---|---|
| `hK` | (MC-133)(ii) at `G`: 2EC gives connected and min degree `≥ 2` (`two_le_degree_of_twoEdgeConnected`) | characteristic 0 or Jackson–Jordán; plus a small back-transfer lemma, since feasibility is forced through the split-off antecedent (below) |
| `hbareSplit` | (MC-157) at `G`; infeasibility, IH and antecedent unused | characteristic 0 or Jackson–Jordán |
| `hcontract`, generic / distinct | (MC-133)(ii) / (MC-157) when 2EC; the landed cut arm otherwise (`hcontract` carries no 2EC hypothesis) | characteristic 0 or Jackson–Jordán |
| `hcontract`, bare | simple and 2EC: forget from (MC-157); not 2EC: cut arm; **non-simple and 2EC: nothing in `X₀`** | **W4-A** |

*`hK`'s `G` is forced feasible.* From `HasGenericPencilRealization K 3 (G.splitOff v a b e₀)`:
- `ncard_closedHubNbhd_le_three_of_isNondegPencilRealization` bounds `closedHubNbhd` in `G′`;
- `splitOff` keeps every degree and so the hub set, since `a` and `b` trade their edge to `v` for
  `e₀`; hence `closedHubNbhd_G w ⊆ closedHubNbhd_{G′} w` for `w ≠ v`, and `⊆ {a, b}` at `v`;
- `triangle_isProperRigidSubgraph` against `hnoRigid` makes `G` triangle-free;
- L6b (`pencilNondegFeasible_of_ncard_closedHubNbhd_le_three_of_triangleFree`) finishes.

The reverse degree bound is not landed, so this is one small commit, needed only on the carried
route (A).

**Cost sketch** (reuse by declaration name).
1. *Carrier*, (MC-1)–(MC-3): "the generic point of `X₀` attains" as a nonzero rank polynomial over a
   rational parametrization. Reuses `MvPolynomial.exists_eval_ne_zero` and its variants
   (`Mathlib/Algebra/MvPolynomial/Funext.lean`), the `PanelHingeFramework.exists_rankPolynomial_of_*`
   family (`GenericityDevice.lean`, `CaseI.lean`), and the pencil layer. Medium.
2. *(MC-4)*: (b)'s inequality is landed at grade 1,
   `screwDim_mul_compl_add_deficiency_le_finrank_infinitesimalMotions` (`PanelLayer.lean`, general in
   `k`, `n`). The upper bound `BodyHingeFramework.finrank_span_rigidityRows_add_deficiency_le` is
   general. New: the split `Λ²K⁴ = W_Π ⊕ W′` against the opaque `ScrewSpace` carrier, and
   `F(q) ≅ L(q)`. Medium.
3. *Jackson–Jordán*: large, a separate programme (below).
4. *Induction steps*: ear, short ears, split-off, contraction, cut/bridge fibre products, THETA, the
   certificate leaves. All new; each is a rank computation on a parametrized family plus a
   genericity combination. Deficiency bookkeeping reuses `rigidContract_deficiency_eq`,
   `deficiency_eq_of_cutEdges_ncard_le_one`, `removeVertex_deficiency_ge`,
   `deficiency_le_deficiency_of_le_vertexSet_eq` and item 6's Layers A–C. There is no landed
   cut-vertex deficiency law. Large, the bulk.
5. *Structural half*, (MC-62)–(MC-88) as cited: pure combinatorics on two deficiency functions.
   Reuses `exists_maximal_induced_isProperRigidSubgraph`, `triangle_isProperRigidSubgraph`,
   `c4_isProperRigidSubgraph`. Medium–large.
6. *Generic motive*, (MC-123)–(MC-133): partly reuses `pencilChartFramework`/`PencilSeed`,
   `exists_pencilSeed_of_nondeg`, L6b, and
   `hasGenericPencilRealization_of_independent_pencilRow_target`. Medium–large.
7. *Consumer wrapper and W4-A*: small.

Statement-shape notes. The consumer needs only the 2EC form (`X0Dist`, `X0Gen` below), but the proof
needs all of (H), because CUT and BRIDGE pass through non-2EC graphs. The induction builds
`G′ + ab` and `G″` inside a fixed `β`, so it needs fresh labels: a `β`-headroom hypothesis like
`hcard`, or a type-changing formulation.

**Jackson–Jordán: the options.**
- **(a) Extend the landed spine to `n = 2`** (KT's own `d = 2` case). It would replace every
  Jackson–Jordán use, over any infinite field.
  - `theorem_55_minimalKDof_k_all_k` takes `hD : 6 ≤ Graph.bodyBarDim n`. The genuine use is
    `exists_adjacent_degree_two_pair` (`Molecular/Induction/ReducibleVertex.lean`), whose docstring
    calls it "KT Lemma 4.6 at d = 3 (D ≥ 6) … by a cheaper double-count than KT's maximal-chain
    argument".
  - Further `6 ≤ bodyBarDim n` sites to audit: `ReducibleVertex.lean` (5),
    `ForestSurgery/ChainExtraction.lean` (1), `CaseIII/Arms.lean` (1), `CaseIII/Realization.lean`
    (2), `GenericLift/HingeGeneric.lean` (4), `GenericLift/PanelGeneric.lean` (2), `Theorem55.lean`
    (~20), `ForestSurgery/Reduction.lean` (3). The non-spanning uses (at `H`, `G/H`) need a
    transport wrapper around the spanning, `hcard`-headroom statement.
  - **The 2026-07-10 Prospect G2 sizing recon dropped this track by a pre-registered rule, not by
    proof** (`notes/Prospect.md`: the G2 tier entry, *Open recon questions*, and the *Survey
    record*'s flags (b), (c), which left the chain-extractor floor inferred from docstrings and
    "the `D ≥ 6` tightness question … explicitly not settled"). `K_{2,3}` refutes the Lean's
    adjacent-pair shortcut at `D = 3`. But KT itself works at `d ≥ 2`, per the recon's reading of
    KT 2011 (printed page = pdf + 646):
    - p. 651, "Throughout the paper, d denotes a fixed integer with d ≥ 2";
    - Lemma 4.6, p. 664, is a chain of length `d`, which at `d = 2` is one degree-2 vertex;
    - Lemma 6.13, pp. 692–693, is stated at general `d`;
    - p. 686: "In d = 2 we can show that the corresponding top-left submatrix has full rank in at
      least one of (6.29) and (6.30)".

    The recon did not verify Lemma 6.13 end to end at `d = 2`. **It needs a sizing recon.**
- **(b) Formalize Jackson–Jordán's TR-2006-06**: bar-joint 2D, 0-/1-extensions, vertex split,
  bricks and superbricks, Claims 6.2–6.10. Its field-general form is `[INFORMAL]` ((MC-33)(i)). It
  partly reuses Laman (Phases 1–8) and `Framework V d`, and is also a new programme.
- *(c) Speculative:* a motive "attains ∧ `ℓ₀ = 3 + def₂`" would need Jackson–Jordán only at FLAT
  leaves. That is unverified, and at FLAT leaves it *is* Jackson–Jordán's content.

**What would stop, in principle** (for the Lean target, if the route moves): `kres` / (K-res) (L3′
branch 3c); (K-c) and W4-B (W4-L2), branch 3b; (K-bare-c), branch 2, with (α); W4-L3′, W4-L4b,
W4-L5, `hnoGood′`, (SAFE-RES′), the L7a residual sibling, and T1's scope question; smark's O7e
programme on `hbareSplit` at `m ≤ 4`, since (MC-157) discharges `hbareSplit` pointwise. **Not
stopped: W4-A**, needed on every route. Until the `X₀` formalization is actually undertaken the
kernels are the fallback, so *hold* rather than *cancel* is the conservative reading.

**Open calls, the PI's.**
1. *Architecture:* move the Lean target to a headline shaped like `spike_pencil_conjecture_of_X0`,
   carrying `X0Dist`/`X0Gen`? If so, now, or after the remaining second readings?
2. *Jackson–Jordán route:* a sizing recon for (a), or formalize (b)?
3. *Characteristic:* accept a `CharZero K` headline (a statement change), make Jackson–Jordán
   field-general, or take (a), which is field-general for free.
4. *Kernel research:* hold or cancel `kres`, (K-c), (K-bare-c) and smark's O7e.
5. *W4-A:* unpark W4-L1 now? It is needed on both routes and carries no kernel.
6. *Statement shape:* prove on (H) and consume the 2EC form; fresh labels via `β`-headroom or a
   type-changing induction.

**The spike** (verbatim; save as a `.lean` file anywhere and run `lake env lean <file>` from the
repository root, ~32 s; `#print axioms` shows `sorryAx` from exactly `spike_W4A` and, on route (A)
only, `spike_feasible_of_splitOff_generic`):

```lean
import CombinatorialRigidity.Molecular.Molecule.Pencil.Escape

/-!
Recon G spike (read-only; scratch, not in the tree). Two compositions:

1. `spike_hK`, `spike_hbareSplit`, `spike_hcontract`: the three carried hypotheses of the landed
   headline, discharged from two X₀-shaped hypotheses (`hX0dist`, `hX0gen`), one small
   combinatorial lemma (`spike_feasible_of_splitOff_generic`, sorried) and the parked W4-A leaf
   (`spike_W4A`, sorried). Fed into `pencil_conjecture_of_hcontract_hK_hbareSplit_of_card`.
2. `spike_pencil_conjecture_of_X0`: the simpler top-level route, straight through
   `pencil_conjecture_of_arms_pair` (hence `Graph.pencil_reduction`) with the same inputs.
-/

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-- The X₀ distinct theorem, consumer shape: (MC-157) restricted to 2EC graphs on ≥ 3 vertices. -/
def X0Dist (K : Type*) [Field K] (α β : Type*) : Prop :=
  ∀ G : Graph α β, G.Simple → 3 ≤ V(G).ncard → G.TwoEdgeConnected →
    HasDistinctPencilRealization K 3 G

/-- The X₀ generic theorem, consumer shape: (MC-133)(ii) restricted to 2EC graphs on ≥ 3 vertices. -/
def X0Gen (K : Type*) [Field K] (α β : Type*) : Prop :=
  ∀ G : Graph α β, G.Simple → 3 ≤ V(G).ncard → G.TwoEdgeConnected →
    PencilNondegFeasible K G → HasGenericPencilRealization K 3 G

/-- Parked leaf W4-L1 (W4-A): the non-simple bare producer. Sorried here. -/
theorem spike_W4A [Inhabited α] [Finite α] [Finite β] [DecidableEq β] [Infinite K]
    {G : Graph α β} (_hloop : G.Loopless) (_hV : 3 ≤ V(G).ncard) (_h2ec : G.TwoEdgeConnected)
    (_hns : ¬ G.Simple)
    (_hIH : ∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') :
    HasPencilRealization K 3 G := sorry

/-- New small lemma: on `hK`'s habitat, a generic split-off forces `G` feasible (F1 transfers back
across a safe split, F2 from triangle-freeness under `hnoRigid`). Sorried here. -/
theorem spike_feasible_of_splitOff_generic [Inhabited α] [Finite α] [Finite β] [Infinite K]
    {G : Graph α β} {v a b : α} {eₐ e_b e₀ : β} (_hs : G.Simple) (_hV : 5 ≤ V(G).ncard)
    (_hnoRigid : ∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) (_hdeg : G.degree v = 2)
    (_heab : eₐ ≠ e_b) (_hea : G.IsLink eₐ v a) (_heb : G.IsLink e_b v b)
    (_hgen' : HasGenericPencilRealization K 3 (G.splitOff v a b e₀)) :
    PencilNondegFeasible K G := sorry

theorem spike_hK [Inhabited α] [Finite α] [Finite β] [Infinite K] (hgen : X0Gen K α β) :
    ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
      G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
      G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
      (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
      HasGenericPencilRealization K 3 (G.splitOff v a b e₀) →
      HasGenericPencilRealization K 3 G :=
  fun G _v _a _b _eₐ _e_b _e₀ hs hV h2ec hnoRigid hdeg heab hea heb _ _ _ hgen' =>
    hgen G hs (by omega) h2ec
      (spike_feasible_of_splitOff_generic hs hV hnoRigid hdeg heab hea heb hgen')

theorem spike_hbareSplit (hdist : X0Dist K α β) :
    ∀ (G : Graph α β) (v a b : α) (eₐ e_b e₀ : β), G.Simple → 5 ≤ V(G).ncard →
      G.TwoEdgeConnected → (∀ H : Graph α β, ¬ H.IsProperRigidSubgraph G 3) →
      G.degree v = 2 → eₐ ≠ e_b → G.IsLink eₐ v a → G.IsLink e_b v b →
      (¬ G.PencilHub a ∨ ¬ G.PencilHub b) → e₀ ∉ E(G) →
      ¬ PencilNondegFeasible K G →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') →
      HasDistinctPencilRealization K 3 (G.splitOff v a b e₀) →
      HasDistinctPencilRealization K 3 G :=
  fun G _ _ _ _ _ _ hs hV h2ec _ _ _ _ _ _ _ _ _ _ => hdist G hs (by omega) h2ec

/-- The shared arm: any loopless `G` on `≥ 3` vertices with the IH. -/
theorem spike_pair_arm [Inhabited α] [Finite α] [Finite β] [DecidableEq β] [Infinite K]
    (hdist : X0Dist K α β) (hgen : X0Gen K α β) (G : Graph α β) (hloop : G.Loopless)
    (hV : 3 ≤ V(G).ncard)
    (hIH : ∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard → PencilPair K 3 G') :
    PencilPair K 3 G := by
  have hD2 : (2 : ℕ) ≤ Graph.bodyBarDim 3 := by
    have := Graph.six_le_bodyBarDim (n := 3) (by norm_num); omega
  have hn : Graph.bodyBarDim 3 = screwDim 2 := Graph.bodyBarDim_eq_screwDim_sub_one (by norm_num)
  by_cases h2ec : G.TwoEdgeConnected
  · by_cases hs : G.Simple
    · have hd := hdist G hs hV h2ec
      exact ⟨fun _ hf => hgen G hs hV h2ec hf, fun _ => hd, hasPencilRealization_of_distinct hd⟩
    · exact ⟨fun h => absurd h hs, fun h => absurd h hs, spike_W4A hloop hV h2ec hs hIH⟩
  · exact pencilPair_of_not_twoEdgeConnected hD2 hn h2ec hIH

theorem spike_hcontract [Inhabited α] [Finite α] [Finite β] [DecidableEq β] [Infinite K]
    (hdist : X0Dist K α β) (hgen : X0Gen K α β) :
    ∀ G : Graph α β, G.Loopless → 3 ≤ V(G).ncard →
      (∃ H : Graph α β, H.IsProperRigidSubgraph G 3) →
      (∀ G' : Graph α β, V(G').Nonempty → V(G').ncard < V(G).ncard →
        PencilPair K 3 G') →
      PencilPair K 3 G :=
  fun G hloop hV _ hIH => spike_pair_arm hdist hgen G hloop hV hIH

/-- Composition 1: the landed headline, its three carried hypotheses discharged. -/
theorem spike_headline_via_carried [Inhabited α] [Finite α] [Finite β] [DecidableEq β] [Infinite K]
    (hdist : X0Dist K α β) (hgen : X0Gen K α β)
    (hcard : Graph.bodyBarDim 3 * (Nat.card α - 1) < Nat.card β)
    (G : Graph α β) (hspan : V(G) = Set.univ) : PencilPair K 3 G :=
  pencil_conjecture_of_hcontract_hK_hbareSplit_of_card (spike_hcontract hdist hgen)
    (spike_hK hgen) (spike_hbareSplit hdist) hcard G hspan

/-- Composition 2: the simpler route, no `hK`/`hbareSplit`, no `hcard`, no `hfresh`. -/
theorem spike_pencil_conjecture_of_X0 [Inhabited α] [Finite α] [Finite β] [DecidableEq β]
    [Infinite K] (hdist : X0Dist K α β) (hgen : X0Gen K α β)
    (G : Graph α β) (hspan : V(G) = Set.univ) : PencilPair K 3 G :=
  pencil_conjecture_of_arms_pair
    (fun G hloop hV _ hIH => spike_pair_arm hdist hgen G hloop hV hIH)
    (fun G hloop hV _ _ _ hIH => spike_pair_arm hdist hgen G hloop hV hIH) G hspan

end CombinatorialRigidity.Molecular

#print axioms CombinatorialRigidity.Molecular.spike_pencil_conjecture_of_X0
#print axioms CombinatorialRigidity.Molecular.spike_headline_via_carried
```

## `n = 2` sizing recon (2026-09-25): the landed KT spine extends to `n = 2`, replacing Jackson–Jordán

*A read-only recon, dispatched after § X₀ architecture recon found that what the `X₀` route takes from
Jackson–Jordán is exactly KT Theorem 5.6 at `d = 2` (meet model, simple graphs). The question: can
the landed spine, pinned at `3 ≤ n`, be extended to `n = 2`, and at what cost? The recon answered
with the compiler, not with prose. It copied the landed proofs into scratch files, weakened the
floor, and elaborated them against the built tree with `lake env lean` (~28–36 s each, exit 0). The
coordinator re-elaborated `SpikeN2.lean` (57 s): `spike_rankHypothesis_n2` depends on
`[propext, Classical.choice, Quot.sound]` only.*

**Verdict.**
- **The spine extends to `n = 2`, over every infinite field, with no new mathematics.** Weaken
  `6 ≤ Graph.bodyBarDim n` to `3 ≤ Graph.bodyBarDim n` (and `hd : 3 ≤ n` to `2 ≤ n`) throughout.
  Exactly one proof needs a real edit: the `|V| = 3` triangle case of
  `case_III_hsplit_producer_all_k`, which used `exists_adjacent_degree_two_pair`. It now takes a
  single degree-2 vertex from the landed `Graph.exists_degree_eq_two_of_noRigid` and any neighbour.
  One new lemma is needed, `three_le_bodyBarDim_of_two_le`. `cycle_realization`'s `hm : cy.m ≤ n`
  weakens to `cy.m ≤ n + 1`, because it uses `hm` only as `cy.m ≤ k + 2`.
- **With the primed copies, these elaborate with no `sorry` and only `[Field K] [Infinite K]`:**
  - `rankHypothesis_of_theorem_55_gen` at `n = 2`, i.e. a `PanelHingeFramework K 1` with
    `RankHypothesis (G.deficiency 2)`;
  - `molecular_conjecture` at `n = 2`;
  - the every-generic-normals row rank (`finrank_span_rigidityRows_ofNormals_of_isGenericNormals`,
    `PanelGeneric.lean`) at `(n, k) = (2, 1)`;
  - a new non-spanning, row-rank, link-recording form at `n = 2` (`spike_nonspanning_rows_n2`,
    about 40 lines, first try).
- **Prospect G2's two obstructions (2026-07-10) do not hold on this path.**
  - `K_{2,3}` does refute `exists_adjacent_degree_two_pair` at `D = 3`. But at `n = 2` the spine
    uses that lemma only in the triangle case, and there adjacency is never used.
  - "`chainData_extract` separately needs n ≥ 3" is an off-by-one. `vtx : Fin (cd.d + 1)`, so
    reaching index 2 needs `cd.d ≥ 2`, i.e. `n ≥ 2`, and the proof uses `hD` only for `3 ≤ D`,
    `2 ≤ D` and `2 ≤ n`.
- **The site list, compiler-computed.** A closure metaprogram over the landed
  `rankHypothesis_of_theorem_55_gen` finds exactly ten declarations with a `6 ≤ Graph.bodyBarDim`
  hypothesis, plus the converter `six_le_bodyBarDim`. Among them are `case_III_realization_all_k`,
  `case_III_hsplit_producer_all_k`, `chainData_extract`, `exists_adjacent_degree_two_pair`,
  `case_I_realization_h65_gen`, `case_I_dispatch_gen`, `case_I_hcontract_gen`,
  `theorem_55_minimalKDof_k_all_k` and `theorem_55_minimalKDof_gen` (the recon's return was
  truncated at the tenth). Only the triangle case is essential; the rest are incidental.
- **Sizing:** option (a) is about 3–6 commits of mechanical work. Option (b), formalizing
  Jackson–Jordán's TR, is a multi-phase programme whose field-general form is only `[INFORMAL]`
  ((MC-33)(i)), so it clashes with the adopted every-field requirement. **The PI decides whether to
  weaken the landed statements in place or to add `n = 2` siblings, and where the work lands.**

**What the `X₀` route still needs on top** (the recon's list, plus § X₀ architecture recon):
- the bridge from `F(q)`, the flex space of (MC-4), to the motion space of
  `PanelHingeFramework.ofNormals G ends q` at normals `(x_v, y_v, 1)`, with generic normals moved
  into the chart by per-body rescaling and open admissibility;
- the non-spanning uses at `H`, `G/H` and `G′ + ab`. The non-spanning spike carries a `hfresh`
  fresh-edge hypothesis.

**Reproducing the spikes from the tree.** Make one scratch file with these parts, in order:
- **Header:** `import CombinatorialRigidity.Molecular.AlgebraicInduction.CaseIII.Realization` and
  `import CombinatorialRigidity.Mathlib.Data.Countable.Defs`.
- **In `namespace Graph`:** a primed copy of `chainData_extract` (from
  `Induction/ForestSurgery/ChainExtraction.lean`).
- **In `namespace CombinatorialRigidity.Molecular`:**
  - primed copies of `PanelHingeFramework.cycle_realization` and
    `case_III_hsplit_producer_all_k` (from `AlgebraicInduction/CaseIII/Arms.lean`), and of
    `case_III_realization_all_k` (from `CaseIII/Realization.lean`);
  - the lemma below;
  - then the body of `AlgebraicInduction/Theorem55.lean`.

Apply the diffs below, and end with the witness. For the generic form, append `PanelGeneric.lean`
and `HingeGeneric.lean` with their diffs, and add `import …GenericityDevice`. For the non-spanning
form, put the witness inside the namespace, so that the private `reaimSubLink` helpers are
visible. Primed names replace the originals at their call sites, as the diffs show.

```lean
theorem three_le_bodyBarDim_of_two_le {n : ℕ} (hn : 2 ≤ n) : 3 ≤ Graph.bodyBarDim n := by
  have hbb : 2 * Graph.bodyBarDim n = n * (n + 1) := by
    rw [Graph.bodyBarDim, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]
  nlinarith

theorem spike_rankHypothesis_n2 {K α β : Type*} [Field K] [Infinite K]
    [Nonempty α] [Finite α] [Finite β] [DecidableEq β]
    (hcard : Graph.bodyBarDim 2 * (Nat.card α - 1) < Nat.card β)
    (G : Graph α β) (hne : V(G).Nonempty) (hspan : V(G) = Set.univ) (hSimple : G.Simple) :
    ∃ Q : PanelHingeFramework K 1 α β, Q.graph = G ∧
      Q.toBodyHinge.RankHypothesis (G.deficiency 2) :=
  PanelHingeFramework.rankHypothesis_of_theorem_55_gen (n := 2) (by norm_num) hcard G hne hspan
    hSimple

theorem spike_generic_n2 {K α β : Type*} [Field K] [Infinite K]
    [Nonempty α] [Finite α] [Finite β] [DecidableEq β]
    (hcard : Graph.bodyBarDim 2 * (Nat.card α - 1) < Nat.card β)
    (G : Graph α β) (hV : 2 ≤ V(G).ncard) (hspan : V(G) = Set.univ) (hSimple : G.Simple)
    (ends : β → α × α) (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2)
    {q : α × Fin (1 + 2) → K} (hq : PanelHingeFramework.IsGenericNormals ends q) :
    (Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals G ends q).toBodyHinge.rigidityRows) : ℤ)
      = screwDim 1 * (V(G).ncard - 1 : ℤ) - G.deficiency 2 :=
  PanelHingeFramework.finrank_span_rigidityRows_ofNormals_of_isGenericNormals (n := 2) (k := 1)
    le_rfl (by decide) (by decide) (Graph.freshEdgeSupply_of_card_lt (by decide) hcard)
    G hV hspan hSimple ends hends hq

-- statement only; ~40-line proof via `exists_isMinimalKDof_spanning_subgraph`
theorem spike_nonspanning_rows_n2 [Infinite K] [Finite α] [Finite β] [DecidableEq β]
    (hfresh : ∀ (c : ℤ) (G' : Graph α β), G'.IsMinimalKDof 2 c → ∃ e₀ : β, e₀ ∉ E(G'))
    (G : Graph α β) (hV : 2 ≤ V(G).ncard) (hSimple : G.Simple) :
    ∃ Q : PanelHingeFramework K 1 α β, Q.graph = G ∧ Q.IsGeneralPosition ∧
      (∀ e u v, G.IsLink e u v → G.IsLink e (Q.ends e).1 (Q.ends e).2) ∧
      (Module.finrank K (Submodule.span K Q.toBodyHinge.rigidityRows) : ℤ)
        = screwDim 1 * ((V(G).ncard : ℤ) - 1) - G.deficiency 2
```

The diffs (landed original → primed copy; Theorem55/PanelGeneric/HingeGeneric hunks by line number at `c05f7df7`):

```diff
--- Induction/ForestSurgery/ChainExtraction.lean (chainData_extract)
+++ spike (chainData_extract')
@@ -1,3 +1,3 @@
-theorem chainData_extract [DecidableEq β] [Finite α] [Finite β]
-    {G : Graph α β} {n : ℕ} (hD : 6 ≤ bodyBarDim n) (hV3 : 3 ≤ V(G).ncard)
+theorem chainData_extract' [DecidableEq β] [Finite α] [Finite β]
+    {G : Graph α β} {n : ℕ} (hD : 3 ≤ bodyBarDim n) (hV3 : 3 ≤ V(G).ncard)
     (hG : G.IsMinimalKDof n 0) [G.Simple]
--- AlgebraicInduction/CaseIII/Arms.lean (cycle_realization)
+++ spike (cycle_realization')
@@ -1,2 +1,2 @@
-theorem PanelHingeFramework.cycle_realization [Infinite K]
+theorem PanelHingeFramework.cycle_realization' [Infinite K]
     [DecidableEq β] [Finite α] [Finite β] {n : ℕ}
@@ -4,3 +4,3 @@
     {G : Graph α β} (hG : G.IsMinimalKDof n 0)
-    (cy : G.CycleData) (hm : cy.m ≤ n) :
+    (cy : G.CycleData) (hm : cy.m ≤ n + 1) :
     PanelHingeFramework.HasGenericFullRankRealization K k n G := by
--- AlgebraicInduction/CaseIII/Arms.lean (case_III_hsplit_producer_all_k)
+++ spike (case_III_hsplit_producer_all_k')
@@ -1,4 +1,4 @@
-theorem PanelHingeFramework.case_III_hsplit_producer_all_k
+theorem PanelHingeFramework.case_III_hsplit_producer_all_k'
     [Infinite K] [DecidableEq β] [Finite α] [Finite β]
-    {n : ℕ} (_hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n)
+    {n : ℕ} (_hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n)
     (hn : Graph.bodyBarDim n = screwDim k) (G : Graph α β)
@@ -41,13 +41,17 @@
     have hcard3 : V(G).ncard = 3 := hV3eq.symm
-    obtain ⟨v, a, hvG, haG, hdegv, _, eₐ, hlea⟩ :=
-      Graph.exists_adjacent_degree_two_pair hD hV3 hG hnoRigid
-    have hav : a ≠ v := hlea.ne.symm
+    -- n = 2 repair: a single degree-2 vertex (D ≥ 3) replaces the adjacent pair; any neighbour.
+    obtain ⟨v, hvG, hdegv⟩ := Graph.exists_degree_eq_two_of_noRigid hD hV3 hG hnoRigid
+    obtain ⟨a, haG, hav⟩ : ∃ a ∈ V(G), a ≠ v := by
+      by_contra hcon
+      push Not at hcon
+      have : V(G) ⊆ {v} := fun x hx => hcon x hx
+      have := Set.ncard_le_ncard this (Set.finite_singleton v)
+      rw [Set.ncard_singleton] at this
+      omega
     obtain ⟨a', b, eₐ', e_b, ha'v, hbv, ha'G, hbG, heab', hlea', hleb, _⟩ :=
       Graph.exists_splitOff_data_of_degree_eq_two hD1 hG.1 hvG haG hav hdegv
-    -- The splitOff data at `v` supplies two distinct `v`-edges `eₐ'`, `e_b` with distinct far
-    -- endpoints `a'`, `b`; `ofCardThree` forces `G = C₃` from these. `6 ≤ D = bodyBarDim n` forces
-    -- `3 ≤ n` (`bodyBarDim 2 = 3 < 6`), so `cy.m = 3 ≤ n`.
-    have hn3 : 3 ≤ n := by
+    -- `cy.m = 3 ≤ n + 1` since `n ≥ 2` (from `3 ≤ bodyBarDim n`).
+    have hn2 : 3 ≤ n + 1 := by
       by_contra h
-      rw [not_le] at h
+      have h' : n < 2 := by omega
       have hb := hD
@@ -55,4 +59,4 @@
       interval_cases n <;> omega
-    exact PanelHingeFramework.cycle_realization hn hG
-      (Graph.CycleData.ofCardThree hD3 hG hcard3 hlea' hleb ha'v hbv heab') hn3
+    exact PanelHingeFramework.cycle_realization' hn hG
+      (Graph.CycleData.ofCardThree hD3 hG hcard3 hlea' hleb ha'v hbv heab') hn2
   · -- **Chain arm (`|V(G)| ≥ 4`).** Run the ENTRY dichotomy (`Graph.chainData_extract`, E3):
@@ -61,3 +65,3 @@
     have hV4' : 4 ≤ V(G).ncard := hV4
-    rcases Graph.chainData_extract hD hV3 hG hfresh hV4' hnoRigid with
+    rcases Graph.chainData_extract' hD hV3 hG hfresh hV4' hnoRigid with
       ⟨cd, hd2, hGv, hGvSimple, hGv2, hGvlt⟩ | ⟨cy, hcym⟩
@@ -73,2 +77,2 @@
       -- `G` directly.
-      exact PanelHingeFramework.cycle_realization hn hG cy hcym
+      exact PanelHingeFramework.cycle_realization' hn hG cy (by omega)
--- AlgebraicInduction/CaseIII/Realization.lean (case_III_realization_all_k)
+++ spike (case_III_realization_all_k')
@@ -1,4 +1,4 @@
-theorem PanelHingeFramework.case_III_realization_all_k
+theorem PanelHingeFramework.case_III_realization_all_k'
     [Infinite K] [DecidableEq β] [Finite α] [Finite β]
-    {n : ℕ} (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n)
+    {n : ℕ} (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n)
     (hn : Graph.bodyBarDim n = screwDim k)
@@ -20,3 +20,3 @@
   -- (`Graph.chainData_extract` / `cycle_realization`) directly, so no `hextract`/`hcycle` carry.
-  PanelHingeFramework.case_III_hsplit_producer_all_k hk1 hD hn G hG hV3 hnoRigid hSimple
+  PanelHingeFramework.case_III_hsplit_producer_all_k' hk1 hD hn G hG hV3 hnoRigid hSimple
     (fun G' hG' hV2 hlt =>
--- AlgebraicInduction/Theorem55.lean
+++ SpikeN2Full.lean (Theorem55 copy)
@@ -700 +700 @@
-    (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -954 +954 @@
-    (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim 2)
+    (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim 2)
@@ -2319 +2319 @@
-    (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2361 +2361 @@
-    (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2441 +2441 @@
-    {n : ℕ} (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    {n : ℕ} (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2496 +2496 @@
-      have hGP := PanelHingeFramework.case_III_realization_all_k hk1 hD hn G (hfresh 0 G hG) hG hV3
+      have hGP := PanelHingeFramework.case_III_realization_all_k' hk1 hD hn G (hfresh 0 G hG) hG hV3
@@ -2521 +2521 @@
-    {n : ℕ} (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    {n : ℕ} (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2565 +2565 @@
-    {n : ℕ} (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim 2)
+    {n : ℕ} (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim 2)
@@ -2617 +2617 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2710 +2710 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -2841 +2841 @@
-    (hd : 3 ≤ n)
+    (hd : 2 ≤ n)
@@ -2847 +2847 @@
-  have hD : 6 ≤ Graph.bodyBarDim n := Graph.six_le_bodyBarDim hd
+  have hD : 3 ≤ Graph.bodyBarDim n := three_le_bodyBarDim_of_two_le hd
@@ -2982 +2982 @@
-    (hd : 3 ≤ n)
+    (hd : 2 ≤ n)
@@ -2992 +2992 @@
-  have hD : 6 ≤ Graph.bodyBarDim n := Graph.six_le_bodyBarDim hd
+  have hD : 3 ≤ Graph.bodyBarDim n := three_le_bodyBarDim_of_two_le hd
@@ -3099 +3099 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -3222 +3222 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -3303 +3303 @@
-    (hd : 3 ≤ n)
+    (hd : 2 ≤ n)
@@ -3308 +3308 @@
-  have hD : 6 ≤ Graph.bodyBarDim n := Graph.six_le_bodyBarDim hd
+  have hD : 3 ≤ Graph.bodyBarDim n := three_le_bodyBarDim_of_two_le hd
@@ -3379 +3379 @@
-    (hd : 3 ≤ n)
+    (hd : 2 ≤ n)
--- GenericLift/PanelGeneric.lean
+++ SpikeN2Gen.lean copy
@@ -1 +0,0 @@
-
@@ -395 +394 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -479 +478 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
--- GenericLift/HingeGeneric.lean
+++ SpikeN2Gen.lean copy
@@ -760 +760 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -902 +902 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -971 +971 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
@@ -1014 +1014 @@
-    (hk1 : 1 ≤ k) (hD : 6 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
+    (hk1 : 1 ≤ k) (hD : 3 ≤ Graph.bodyBarDim n) (hn : Graph.bodyBarDim n = screwDim k)
```
