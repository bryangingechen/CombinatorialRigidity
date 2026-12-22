# Combinatorial Rigidity — Roadmap

This directory formalizes a slice of **combinatorial rigidity theory** in
mathlib style. Its first target was **Laman's theorem** (Pollaczek-Geiringer
1927, Laman 1970): a graph on `n ≥ 2` vertices is generically rigid in the
plane iff it contains a spanning subgraph with `2n − 3` edges in which every
subgraph on `k ≥ 2` vertices has at most `2k − 3` edges. Such graphs are
called *Laman graphs* or *minimally rigid* graphs in the plane. Laman's theorem closed with
Phase 6. The program then ran through the body-bar and body-hinge
Tay–Whiteley theorems to Katoh–Tanigawa's proof of the **molecular
conjecture** (Phases 17–26), and on to the **pencil realization theorem**
(Phases 39–40), a strengthening of the molecular conjecture that this
project posed and proved, and then proved in every dimension (Phase 42), with a simpler
proof (Phase 43).
The *Status* table and *Queued post-program phases* below give the
current state.

The work is expected to span multiple sessions. This file is the canonical
hand-off document: it carries the directory layout, status, mathematical
plan, and engineering conventions. Read it after `CLAUDE.md`.

> **Agents:** start with `CLAUDE.md` (the agent operating manual covering
> reading order, per-session workflow, friction review, and the
> `notes/PhaseN.md` template). This file is the *what*; CLAUDE.md is the
> *how*.
>
> Design rationale (why these choices and not others) lives in
> `DESIGN.md`. Open it only when you actually need to question a
> decision; otherwise this file is sufficient.

## Directory layout

```
<repo root>/
├── CLAUDE.md            agent operating manual — must-read first every session
├── ROADMAP.md           this file — directory layout, status, plan, conventions
├── DESIGN.md            rationale for cross-cutting design choices
├── TACTICS-GOLF.md      golf reference: grind, ncard, mirror rule, fun_prop
├── TACTICS-QUIRKS.md    rescue reference: subst, simp residuals, dot notation
├── notes/               per-phase work logs + cross-cutting logs
│   ├── PhaseN.md        lemma checklist + decisions + hand-off for Phase N
│   ├── FRICTION.md      long-running API/tactic friction log
│   ├── PERFORMANCE.md   build-time + profiling notes — read before a perf pass
│   └── ToolchainBumps.md  toolchain/mathlib/Matroid bump log + playbook
├── CombinatorialRigidity.lean   top-level entry point (imports LamanTheorem)
├── CombinatorialRigidity/       all Lean sources live here
│   ├── Mathlib/         mirror for upstream-eligible lemmas (see DESIGN.md)
│   │   └── …/           each file mirrors its eventual upstream path
│   ├── Search/
│   │   └── DFS.lean    Phase 9 — verified-iterative DFS warmup (`reachableFinding`); Phase 11 extension — computable reachability closure (`reachClosureComputable`)
│   ├── EdgesIn.lean     Phase 1 — `edgesIn` selector
│   ├── Sparsity.lean    Phase 1 — `IsSparse`, `IsTight`
│   ├── SparsityIComponents.lean  Phase 7 — matroidal-regime maximal I-blocks (split off Sparsity in Phase 8-perf)
│   ├── Laman.lean       Phase 1+2 — `IsLaman` and downstream
│   ├── Henneberg.lean   Phase 3 — `typeI`, `typeII` and forward Laman preservation
│   ├── HennebergReverse.lean  Phase 3+7 — iso constructors + flat-form reverse decomposition (split off Henneberg in Phase 8-perf)
│   ├── Framework.lean   Phase 4 — frameworks, rigidity map
│   ├── TrivialMotions.lean  Phase 6 — d-general translations + infinitesimal rotations
│   ├── HennebergRigidity.lean  Phase 5 milestone 2 — per-move rigidity preservation
│   ├── RigidityMatroid.lean  Phase 6 — row-independence, basis-pick, sparsity bridge
│   ├── LamanTheorem.lean  Phase 5+6 — Laman's theorem (both directions)
│   ├── CountMatroid.lean  Phase 7 — abstract (k, ℓ)-count matroid (ℓ < 2k)
│   ├── MatroidIdentification.lean  Phase 7 — sparse ⇒ row-independent (Pollaczek-Geiringer, Laman) + rigidity matroid
│   ├── LinearRigidityMatroid.lean  Phase 8 — linear-matroid framing via `Matroid.ofFun`
│   ├── GenericRigidityMatroid.lean  Phase 24 — dimension-general generic bar-joint rigidity matroid + rank
│   ├── SquareGraph.lean  Phase 25 — `SimpleGraph.square` + closed-neighborhood clique lemmas
│   ├── GeneralPositionPlacement.lean  Phase 25 — order-≤4 general-position placements + generic coexistence
│   ├── PebbleGame/
│       ├── Basic.lean       Phase 9 — `PartialOrientation` state + invariants
│       ├── Algorithm.lean   Phase 9 — `tryReachPebble` / `tryAddEdge` / `runPebbleGame` chain
│       ├── Correctness.lean Phase 9 — soundness + completeness + matroidal corollary
│       ├── Exec.lean        Phase 10 (planning) — `runPebbleGameExec` + `Decidable` instances
│       └── Examples.lean    Phase 10 (planning) — `#eval` examples on `Fin n` graphs
│   ├── Matroid/         Phase 12 — local mirror of `apnelson1/Matroid` submodular + union (ported, Apache-2.0)
│   ├── BodyBar/         Phase 13 (✓, `TreePacking.lean`) — Graph-native sparsity + Tutte–Nash-Williams; Phase 14 (✓, `KFrame.lean`) — k-frame matroid; Phase 15 (✓, `{Framework,TayTheorem}.lean`) — body-bar frameworks + Tay; Phase 16 (✓, `BodyHinge.lean`) — body-hinge Tay–Whiteley
│   └── Molecular/       Phases 17–26 — the molecular-conjecture program: extensor algebra + meet, `R(G,p)` (`RigidityMatrix/`), deficiency matroid, combinatorial induction (`Induction/`), algebraic induction → Thm 5.5/5.6 + `molecular_conjecture` (`AlgebraicInduction/`); later continuations: the molecule application (`Molecule/`, Phases 25–26), the generic lift (`GenericLift/`, Phase 34) and the pencil realizations (`Molecule/Pencil/`, Phases 39–43, every dimension in `EveryDimension/`)
├── Main.lean            Phase 10 (planning) — `lake exe pebble-game` CLI entry point
├── lakefile.toml        Lake build config; depends on mathlib4
├── lean-toolchain       pinned Lean version (matches mathlib4)
└── lake-manifest.json   resolved dependency revisions
```

The project was previously developed at `Archive/CombinatorialRigidity/` inside
the mathlib4 tree and lifted to this standalone repository; references to
`Archive/CombinatorialRigidity/<path>` in older commit messages and docs map
to `<path>` here (with Lean sources rehomed under `CombinatorialRigidity/`).

## Status

| Phase | File(s) | Status |
|---|---|---|
| 1. Sparsity | `EdgesIn.lean`, `Sparsity.lean`, `Laman.lean` | ✓ Complete (see `notes/Phase1.md`) |
| 2. Laman graphs | `Laman.lean` | ✓ Complete (see `notes/Phase2.md`) |
| 3. Henneberg moves | `Henneberg.lean` | ✓ Complete (see `notes/Phase3.md`) |
| 4. Frameworks | `Framework.lean` | ✓ Complete (see `notes/Phase4.md`) |
| 5. Laman's theorem (⇐) | `LamanTheorem.lean`, `HennebergRigidity.lean` | ✓ Complete (see `notes/Phase5.md`) |
| 6. Laman's theorem (⇒) | `LamanTheorem.lean`, `RigidityMatroid.lean` | ✓ Complete (see `notes/Phase6.md`) |
| 7. Row independence and the count matroid | `CountMatroid.lean`, `MatroidIdentification.lean` | ✓ Complete (see `notes/Phase7.md`) |
| ⋮ Cleanup round (pre-Phase-8) | project-wide | ✓ Complete (see `notes/Phase7-cleanup.md`; round manual: `CLEANUP.md`) |
| 8. Linear-matroid framing | `LinearRigidityMatroid.lean` | ✓ Complete (see `notes/Phase8.md`) |
| ⋮ Cleanup round (post-Phase-8) | project-wide (light scope) + import-structure audit | ✓ Complete (see `notes/Phase8-cleanup.md`; round manual: `CLEANUP.md`) |
| ⋮ Perf pass (post-Phase-8) | `Sparsity` / `Henneberg` splits + module-system conversion | ✓ Complete (see `notes/Phase8-perf.md`; protocol: `notes/PERFORMANCE.md`) |
| ⋮ Pre-Phase-9 DFS warmup | `Search/DFS.lean` | ✓ Complete (see `notes/Phase9.md` §"DFS warmup (pre-Phase-9)") |
| 9. Pebble game | `PebbleGame/{Basic, Algorithm, Correctness}.lean` | ✓ Complete (see `notes/Phase9.md`) |
| ⋮ Cleanup round (post-Phase-9) | project-wide (Phase 9 surface) | ✓ Complete (see `notes/Phase9-cleanup.md`; round manual: `CLEANUP.md`) |
| ⋮ Perf pass (post-Phase-9) | `Search/DFS.lean` + `PebbleGame.lean` per-decl `@[expose]` audit | ✓ Complete (see `notes/Phase9-perf.md`; protocol: `notes/PERFORMANCE.md`) |
| 10. Executable pebble game | `PebbleGame/{Exec, Examples}.lean`, `Main.lean` | ✓ Complete (see `notes/Phase10.md`) |
| 11. Witness extraction | `Search/DFS.lean`, `PebbleGame/{Basic,Algorithm,Correctness,Exec}.lean`, `Main.lean` | ✓ Complete (see `notes/Phase11.md`) |
| ⋮ Cleanup round (post-Phase-10+11) | Phase 10+11 surface (`PebbleGame/`, `Search/DFS.lean`, `Main.lean`, three blueprint chapters) | ✓ Complete (see `notes/Phase11-cleanup.md`; round manual: `CLEANUP.md`) |
| ⋮ Perf pass (post-Phase-10+11) | Phase 10+11 surface — per-decl `@[expose]` audit on the four new/reshaped files + Phase-11-reshape re-audit on `Basic`/`DFS` + baseline | ✓ Complete (see `notes/Phase11-perf.md`; protocol: `notes/PERFORMANCE.md`) |
| 12. Matroid foundations (submodular + union) | `CombinatorialRigidity/Matroid/` | ✓ Complete (see `notes/Phase12.md`) |
| ⋮ Cleanup round (post-Phase-12) | Phase 12 surface (`Matroid/Constructions/{Submodular,Union}.lean`, `matroid-union.tex`) | ✓ Complete (see `notes/Phase12-cleanup.md`; round manual: `CLEANUP.md`) |
| 13. Tutte–Nash-Williams tree-packing | `BodyBar/TreePacking.lean` | ✓ Complete (see `notes/Phase13.md`) |
| ⋮ Cleanup round (post-Phase-13) | Phase 13 surface (`BodyBar/TreePacking.lean`, Phase-13 `Matroid/Constructions/Union.lean` adders, `body-bar.tex` tree-packing nodes) | ✓ Complete (see `notes/Phase13-cleanup.md`; round manual: `CLEANUP.md`) |
| 14. k-frame matroid = k-fold cycle union | `BodyBar/KFrame.lean` | ✓ Complete (see `notes/Phase14.md`) |
| ⋮ Cleanup round (post-Phase-14) | Phase 14 surface (`BodyBar/KFrame.lean`, Phase-14 `Mathlib/LinearAlgebra/Matrix/Rank.lean` adders, `body-bar.tex` `sec:body-bar-k-frame` nodes) | ✓ Complete (see `notes/Phase14-cleanup.md`; round manual: `CLEANUP.md`) |
| 15. Body-bar Tay theorem | `BodyBar/{Framework,TayTheorem}.lean` | ✓ Complete (was Phase 12; see `notes/Phase15.md`) |
| ⋮ Cleanup round (post-Phase-15) | Phase 15 surface (`BodyBar/{Framework,TayTheorem}.lean`, `body-bar.tex` `sec:body-bar-framework` + `sec:body-bar-tay` nodes) | ✓ Complete (see `notes/Phase15-cleanup.md`; round manual: `CLEANUP.md`) |
| 16. Body-hinge Tay–Whiteley theorem | `BodyBar/BodyHinge.lean` | ✓ Complete (see `notes/Phase16.md`) |
| ⋮ Cleanup round (post-Phase-16) | Phase 16 surface (`BodyBar/BodyHinge.lean`, `body-hinge.tex` `sec:body-hinge` nodes) | ✓ Complete (see `notes/Phase16-cleanup.md`; round manual: `CLEANUP.md`) |
| 17. Grassmann–Cayley extensor algebra | `Molecular/Extensor.lean` (full §2.1) | ✓ Complete (see `notes/Phase17.md`; opens the 10-phase molecular-conjecture program, `notes/MolecularConjecture.md` + §17 below) |
| ⋮ Cleanup round (post-Phase-17) | Phase 17 surface (`Molecular/Extensor.lean`, `molecular.tex` `sec:molecular` nodes) | ✓ Complete (see `notes/Phase17-cleanup.md`; round manual: `CLEANUP.md`) |
| 18. Panel-hinge rigidity matrix `R(G,p)` | `Molecular/RigidityMatrix.lean` (KT §2.2–2.4 + Lemmas 5.1–5.3) | ✓ Complete (see `notes/Phase18.md`; `molecular.tex` `sec:molecular-rigidity-matrix`) |
| ⋮ Cleanup round (post-Phase-18) | Phase 18 surface (`Molecular/RigidityMatrix.lean`, `molecular.tex` → split into `extensor.tex` + `rigidity-matrix.tex`) + readability/citation/instruction items | ✓ Complete (see `notes/Phase18-cleanup.md`; round manual: `CLEANUP.md`) |
| 19. `M(G̃)`, deficiency, `k`-dof graphs | `Molecular/Deficiency.lean` (KT §2.5, §3) | ✓ Complete (see `notes/Phase19.md`; `deficiency.tex` `sec:molecular-deficiency`) |
| ⋮ Cleanup round (post-Phase-19) | Phase 19 surface (`Molecular/Deficiency.lean`, `deficiency.tex` `sec:molecular-deficiency` nodes) | ✓ Complete (all A–D audits no-op; see `notes/Phase19-cleanup.md`; round manual: `CLEANUP.md`) |
| 20. Combinatorial induction → Theorem 4.9 | `Molecular/Induction/` (KT §3.4–3.5, §4) | ✓ Complete (`thm:minimal-kdof-reduction` green; see `notes/Phase20.md`; `molecular-induction.tex` `sec:molecular-induction`) |
| ⋮ Cleanup round (post-Phase-20) | Phase 20 surface (`Molecular/Induction/`, `molecular-induction.tex` `sec:molecular-induction` nodes) | ✓ Complete (A3 + B3 the two real fixes; A1/A2/B1/B2/B4/C1/D2 no-op; D1 compressed `notes/Phase20.md` 1089→434; see `notes/Phase20-cleanup.md`; round manual: `CLEANUP.md`) |
| 21. Algebraic induction: Thm 5.5 base + Cases I & II | `Molecular/AlgebraicInduction/` (KT §5, §6.1–6.3) | ✓ Complete (green-modulo-21b; see `notes/Phase21.md`) |
| 21a. Grassmann–Cayley meet / projective-duality foundations | `Molecular/Meet.lean` (KT §2.1 dual half) + mirror lemmas | ✓ Complete (see `notes/Phase21a.md`) |
| 21b. Genericity device (Claim 6.4/6.9) | `Molecular/AlgebraicInduction/` + `Mathlib/{Algebra/MvPolynomial,LinearAlgebra/Matrix}/` (+ `algebraic-induction.tex`) | ✓ Complete (closed 2026-06-04; see `notes/Phase21b.md`) |
| 22a. Case I realization | `Molecular/Deficiency.lean` + `Induction/` + `AlgebraicInduction/` (extends `algebraic-induction.tex`) | ✓ Complete (green-modulo-22b; see `notes/Phase22a.md`) |
| ⋮ Structure pass (pre-Phase-22b) | `Molecular/{AlgebraicInduction,Induction}/` splits + `algebraic-induction.tex` split | ✓ Complete (see `notes/Phase22-structure.md`) |
| 22b. KT Claim 6.4 (discharge the Case-I green-modulo obligation) | `Molecular/AlgebraicInduction/CaseI.lean` (extends `algebraic-induction.tex`) | ✓ Complete (closed 2026-06-05; see `notes/Phase22b.md`) |
| 22c. Case III at `d=3`, stratum 1 (KT Lemma 6.10, the eq. (6.12) `+(D−1)` placement) | `Molecular/AlgebraicInduction/` (extends `algebraic-induction.tex`) | ✓ Stratum-1 complete (crux split to 22d; see `notes/Phase22c.md`) |
| 22d. KT Claim 6.11 (eq. (6.23), the redundant `ab`-row) + its green-machinery prerequisites | `Molecular/Induction/ForestSurgery.lean` + `AlgebraicInduction/{CaseI,PanelLayer,PanelHinge}.lean` (extends `algebraic-induction.tex`) | ✓ Complete (see `notes/Phase22d.md`) |
| 22e. candidate-completion (eqs. (6.24)–(6.29)) + KT Claim 6.12 (Case III at `d=3`) | `Molecular/AlgebraicInduction/` + `Molecular/RigidityMatrix.lean` | ✓ Complete (N3b discharged in 22f; see `notes/Phase22e.md`) |
| 22f. N3b: point-join↔panel-meet duality (the exterior-algebra assembly completing Claim 6.12 / Lemma 6.10) | `Molecular/Meet.lean` | ✓ Complete — discharged 22e's green-modulo-N3b (see `notes/Phase22f.md`) |
| 22g. `d=3` realization assembly: design program + leaf infrastructure | `Molecular/AlgebraicInduction/` | ✓ Complete — banner flips moved to 22h (see `notes/Phase22g.md`) |
| 22h. the corrected `d=3` assembly (Theorem 5.5 at `d=3`, green-modulo the named carry family) | `Molecular/{Induction,AlgebraicInduction}/` | ✓ Complete (closed 2026-06-11; see `notes/Phase22h.md`) |
| 22i. all-`k` genuine-hinge motive + reduction-case producers (L0–L6) | `Molecular/` | ✓ Complete (closed 2026-06-14, re-scoped at a phase split; see `notes/Phase22i.md`) |
| 22j. shared eq.-(6.12) placement abstraction + Case-II/split refactor + cleanup | `Molecular/{RigidityMatrix,AlgebraicInduction}/` | ✓ Complete (see `notes/Phase22j.md`) |
| ⋮ Perf pass (post-Phase-22j) | `Molecular/AlgebraicInduction/CaseI.lean` (10,346-line) file split into a 5-file chain | ✓ Complete (the pre-22k internal step; see `notes/Phase22j-perf.md`; plan: `notes/PERFORMANCE.md`) |
| 22k. completing the honest all-`k` Theorem 5.5 (Case III, spine) + Thm 5.6 `d=3` | `Molecular/` | ✓ Complete (see `notes/Phase22k.md`) |
| 22l. ScrewSpace carrier opacity — d=3 API + migration | `Molecular/{RigidityMatrix, AlgebraicInduction/}` | ✓ Complete — build-time refactor, d=3 scope (see `notes/Phase22l.md`) |
| ⋮ Perf pass (post-Phase-22l) | molecular file splits — `RigidityMatrix/` (3 files) + `CaseIII/` (4 files) + `ForestSurgery/` (2 files) subdirectories | ✓ Complete (see `notes/Phase22l-perf.md`; protocol: `notes/PERFORMANCE.md`) |
| 23. Case III general `d` (Lemma 6.13) → Thm 5.5/5.6 → **Conjecture 1.2** | `Molecular/` (sub-lettered, 23a–23h) | ✓ Complete; see `notes/Phase23h.md` + `notes/MolecularConjecture.md` |
| ⋮ Cleanup round (post-Phase-23) | blueprint molecular chapters — readability rewrite for the rigidity-theorist audience + Lean statement-surface audit | ✓ Complete (see `notes/Phase23-cleanup.md`; round manual: `CLEANUP.md`) |
| 24. 3-D generic bar-joint rigidity matroid (linear form) | `GenericRigidityMatroid.lean`, `bar-joint-3d.tex` | ✓ Complete (see `notes/Phase24.md`) |
| 25. Projective duality + molecule modelling equivalence | `SquareGraph.lean`, `GeneralPositionPlacement.lean`, `Molecular/Molecule/` | ✓ Complete (see `notes/Phase25.md`) |
| 26. Corollary 5.7 (molecule application capstone) | `Molecular/Molecule/`, `GenericRigidityMatroid.lean`, `molecule-application.tex` | ✓ Complete — closes the molecular-conjecture program (see `notes/Phase26.md`) |
| ⋮ Cleanup round (post-Phase-26, program-closing) | molecular layer — P23-carry dead-code/liveness sweep + blueprint-node honesty + doc-org compression | ✓ Complete (A: cut 2 dead wrappers [B1/A2-i], wired the d=3 Claim-6.12 dep-graph [A2-w], kept the `lem:case-II` bridge decls + docstring honesty fix [A3]; B: closed the multi-label/subsubsection `\cref` "??" family [B3/B4/B5] + 2 `lint.sh` guards; C1 long-proof screen no-op; D: reconciled the exposition ledger [D2a] + closed a stale design doc [D3]; exposition-family follow-ons [A2-x, D1, D2b, retrospective] deferred; see `notes/Phase26-cleanup.md`; round manual: `CLEANUP.md`) |
| 27. Crux-node blueprint exposition (post-program) | `blueprint/src/chapter/algebraic-induction/case-i.tex` (+ `case-iii.tex`), `notes/BlueprintExposition.md` | ✓ Complete — exposition ledger at 0 genuinely-pending entries (see `notes/Phase27.md`) |
| 28. Retroactive blueprint scan (post-program) — exposition coverage + non-molecular readability | `blueprint/src/chapter/` (non-molecular), `notes/BlueprintExposition.md` | ✓ Complete — scan all-OUT (ledger unchanged at 30); non-molecular chapters swept to the A–F conventions (see `notes/Phase28.md`) |
| 29. Synthesis & retrospective (post-program) — RETRO | `blueprint/src/chapter/retrospective.tex`, `notes/Phase{22-realization,23}-design.md` | ✓ Complete — retrospective appendix + D1 design-doc compression (see `notes/Phase29.md`) |
| 30. Algebraic-independence relaxation (post-program) — RELAX | `Molecular/{AlgebraicInduction,Molecule}/` + molecular blueprint chapters (structural edit) | ✓ Complete — the proof no longer uses algebraic independence (see `notes/Phase30.md`) |
| 31. Proof-study round 1: simplifications + restructuring recon (post-program) — PROSPECT | `Molecular/` sites per slice; survey + phase order: `notes/Prospect.md` | ✓ Complete (see `notes/Phase31.md`) |
| 32. New-math round: Jacobs' conjecture + degree-1 rank formula (post-program) — PROSPECT | `blueprint/src/chapter/jacobs.tex` + `Jacobs*.lean`, `SquareGraph.lean`, `TwoCore.lean` (+ smaller adders) | ✓ Complete (see `notes/Phase32.md`) |
| 33. Field generality of the core Thm 5.5/5.6 chain (post-program) — PROSPECT | `Molecular/` minus `Molecule/` + 2 mirrors (structural edit, ℝ→K) | ✓ Complete — Thm 5.5/5.6 + the molecular conjecture over any infinite field (see `notes/Phase33.md`) |
| 34. Generic lift — "almost all realizations rigid" (post-program) — PROSPECT | `Molecular/GenericLift/{PanelGeneric,HingeGeneric}.lean`, `BodyBar/GenericLift.lean` (+ `TayTheorem`/`Extensor`/`Deficiency` adders), `generic-lift.tex` | ✓ Complete (see `notes/Phase34.md`) |
| 35. Multigraph KT Conjecture 1.2 / Thm 5.6 in the hinge-coplanar model (post-program) — COPLANAR | `Molecular/AlgebraicInduction/Theorem55.lean`, `panel-layer.tex` §coplanar | ✓ Complete (see `notes/Phase35.md`) |
| 36. Proof automation: `grind` adoption + tactic-smell sweep (post-program) — AUTOMATE | `CombinatorialRigidity/` (internals-only) | ✓ Complete — build-neutral rw→simp/grind sweep, headline axioms unchanged (see `notes/Phase36.md`) |
| 37. `Molecular/` fragility-zone tactic sweep (post-program) — AUTOMATE-Z | `Molecular/{AlgebraicInduction,RigidityMatrix}/` + ScrewSpace-carrier files (internals-only) | ✓ Complete — build-neutral rw→simp sweep (103 collapses / 17 reverts; going-in NO-GO overturned to GO), headline axioms unchanged (see `notes/Phase37.md`) |
| 38. Long-proof de-duplication / missing-abstraction extraction (post-program) — FACTOR | `Molecular/` + top-level `Framework` API (internals-only) | ✓ Complete — shared engines/glue extracted from the 10 longest proofs (net −365 Lean lines; all 17 headline axioms unchanged, re-verified), no new mathematics (see `notes/Phase38.md`) |
| 39. Pencil realizations (post-program) — PENCIL | `Molecular/Molecule/Pencil/` (+ `Meet.lean` adders), `pencil.tex` | ✓ Complete — as a reduction: `pencil_realization_theorem_of_X0` carries only the two main-component statements `X0Dist`/`X0Gen`, which Phase 40 discharged (see `notes/Phase39.md`) |
| ⋮ Doc-split / harness move-down / phase-note compression rounds (Phase 39, PENCIL) | `notes/Pencil-{informal,informal-grid,fanout,fanout-archive,adjudications}.md` doc set (**pre-split paths**; the set moved to `notes/pencil/` at slice 12/13, 2026-09-09) + `notes/Phase39.md` + `notes/scripts/` layering | ✓ Complete — rounds 1–2 (slices 1–2, 4–5: the two doc splits, the ordinals-1–19 adjudication bullets, the five §2-rule-2 harness move-downs paid with re-exports, no recorded figure moved) and round 3's slice 6, the phase-note compression pass (`Phase39.md` 1 500 → 554; ordinals 20–44's adjudication bullets → `pencil/adjudications.md` verbatim), all LANDED; slice 7 re-thinned this table's own Phase-39 cell (10 109 → 623 chars, a third copy of per-direction narrative; every figure re-verified present in a canonical home first) (see `notes/pencil/structure.md`) |
| ⋮ Discipline-distillation round (Phase 39, PENCIL) | `RESEARCH-ARC.md` (new) + one-line pointer sweep of the six referencing files | ✓ Complete — the phase's research-arc discipline (invented in-phase, unpromoted) distilled into the new read-on-demand root manual, six items ready / three watched / three deferred (see `notes/pencil/structure.md`) |
| ⋮ Toolchain bumps to Lean v4.34.0-rc1 → rc2 (maintenance, cross-phase) | `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` (+ ~36 rc1 proof fixups across 26 files; **zero** for rc2) | ✓ Complete — v4.30.0-rc2 → v4.34.0-rc2, mathlib 2026-05-13 → 2026-08-24, the `bryangingechen/Matroid` fork retired for a plain upstream pin, and `lake lint` green. No mathematical change: all 17 headline declarations re-verified at `[propext, Classical.choice, Quot.sound]`. Pushed and CI-validated — `origin/master`'s *Build & deploy site* run passed at `91fcd24a` (2026-09-29); hopscotch now tracks a genuine mathlib incompatibility, not the old pin-order false positive (see `notes/ToolchainBumps.md`) |
| 40. The `X₀` formalization of the pencil realization theorem (post-program) — PENCIL-X0 | `Molecular/` (sub-lettered, 40a–40p), `main-component.tex` | ✓ Complete — the pencil realization theorem proved over every infinite field (see `notes/Phase40p.md`; plan `notes/Phase40-design.md`) |
| ⋮ Cleanup round (post-Phase-40, 1/5: mechanical) | `Molecular/Molecule/Pencil/**` + Phase 40's other Lean edits; `pencil.tex`, `main-component.tex` + Phase 40's other blueprint nodes | ✓ Complete — hygiene only, all 19 main results' axioms unchanged (see `notes/Phase40-cleanup.md`; plan `notes/Cleanup40.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (post-Phase-40, 2/5: the shared hub normalization) | `Molecular/Deficiency.lean`, `Molecular/AlgebraicInduction/PanelLayer.lean`, `Molecular/Molecule/Pencil/TwoCut.lean` | ✓ Complete — one shared lemma, both hubs' statements unchanged (see `notes/Phase40-factor.md`; plan `notes/Cleanup40.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (post-Phase-40, 3/5: the pencil proof explained) | `pencil.tex`, `main-component.tex`, and `intro.tex`'s reader path into them (prose only) | ✓ Complete — prose only, the dependency graph and pins unchanged (see `notes/Phase40-exposition.md`; plan `notes/Cleanup40.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (post-Phase-40, 4/5: the deep simplification recon) | `Molecular/Molecule/Pencil/**` + Phase 40's other Lean edits; `pencil.tex`, `main-component.tex` (a read-only recon, then the items the PI sanctions) | ✓ Complete — 18 sanctioned simplifications, −8 930 net Lean lines, all 19 main results' axioms unchanged (see `notes/Phase40-simplify.md`; plan `notes/Cleanup40.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (post-Phase-40, 5/5: project organization) | Phase 40's notes and design doc, `notes/FRICTION.md`, the tactics, design and cleanup manuals, and the user-facing surfaces (docs only) | ✓ Complete — docs only, lessons lifted and Phase 40's notes compressed with every anchor kept, all 19 main results' axioms unchanged (see `notes/Phase40-docs.md`; plan `notes/Cleanup40.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (PROSE 1/5: Laman's theorem and the rigidity matroid) | the twelve chapters `sparsity.tex` → `executable.tex` (prose only) | ✓ Complete — prose only, the dependency graph and pins unchanged; 47 findings recorded in `notes/Prose-findings.md` (see `notes/Prose-laman-cleanup.md`; plan `notes/Prose.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (PROSE 2/5: body-bar, body-hinge and the molecular foundations) | the eight chapters `matroid-union.tex` → `meet.tex` (prose only) | ✓ Complete — prose only, the dependency graph and pins unchanged; 67 findings recorded in `notes/Prose-findings.md` (see `notes/Prose-molecular-cleanup.md`; plan `notes/Prose.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (PROSE 3/5: the algebraic induction) | the chapter `algebraic-induction.tex` and its five sections, `panel-layer.tex` → `case-iii.tex` (prose only) | ✓ Complete — prose only, the dependency graph and pins unchanged; 59 findings recorded in `notes/Prose-findings.md` (see `notes/Prose-algebraic-cleanup.md`; plan `notes/Prose.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (PROSE 4/5: applications, continuations and the introduction) | the five chapters `bar-joint-3d.tex` → `generic-lift.tex`, then `intro.tex` (prose only) | ✓ Complete — prose only, the dependency graph and pins unchanged; 56 findings recorded in `notes/Prose-findings.md` (see `notes/Prose-applications-cleanup.md`; plan `notes/Prose.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (PROSE 5/5: graph repairs and the findings report) | every chapter's dependency edges, pins and node shapes; the findings report | ✓ Complete — no missing edge left, the Lean unchanged; each finding done, left or reported in `notes/Prose-report.md` (see `notes/Prose-graph-cleanup.md`; plan `notes/Prose.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (RECONCILE 1/3: the texts) | the status surfaces' scopes and credits, blueprint prose and two agent manuals (docs and prose only) | ✓ Complete — the scopes and credits fixed on the status surfaces, the Lean unchanged (see `notes/Reconcile-texts-cleanup.md`; plan `notes/Reconcile.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (RECONCILE 2/3: every false statement, and KT's route explained) | the blueprint's statements and pins in every chapter, and the nodes of Katoh–Tanigawa's route that the formal proof leaves (no Lean) | ✓ Complete — the false statements fixed and KT's route explained, the Lean unchanged (see `notes/Reconcile-statements-cleanup.md`; plan `notes/Reconcile.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (RECONCILE 3/3: the Lean outside the phase's footprint) | the Lean's dead code, signatures, docstrings and the pebble game's search, a non-vacuity witness per main result, and the blueprint pins they move (no main result's statement changes) | ✓ Complete — dead code deleted, unneeded hypotheses dropped and the blueprint statements they reached restated, the search re-proved, the docstrings checked and a non-vacuity witness per main result outside the next phase's rows, no main result's statement changed (see `notes/Reconcile-lean-cleanup.md`; plan `notes/Reconcile.md`; round manual: `CLEANUP.md`) |
| ⋮ Toolchain bump to Lean v4.36.0-rc1 (maintenance, cross-phase) | `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` (+ renames, imports and one-line fixes in 39 Lean files) | ✓ Complete — v4.34.0-rc2 → v4.36.0-rc1, mathlib → `930ae14`, `Matroid` → `8ece630`; every gate green, all 19 main results' axioms unchanged; pushed 2026-10-25, CI green at `4c892cb6` (see `notes/Bump-v4.36.0-rc1.md`; record `notes/ToolchainBumps.md`) |
| 41. The panel-hinge carrier and its graph (post-program) — RECONCILE-FORMAL | `Molecular/` (structural edit; sub-lettered, 41a–41e) | ✓ Complete — each hinge at its own edge's ends, and the RECONCILE program closed (see `notes/Phase41e.md`; plan `notes/Phase41-design.md`) |
| 42. The pencil realization theorem in every dimension (post-program) — PENCIL-D | research first, then `Molecular/`, `pencil-d.tex` (sub-lettered, 42a–42m) | ✓ Complete — the pencil realization theorem in every dimension, over every infinite field (see `notes/Phase42m.md`; plan `notes/Phase42-design.md`) |
| ⋮ Cleanup round (CLEANUP-42, round 1: the route audit) | `pencil-d.tex`'s 99 green nodes against their Lean (docs only: rows of the proof-route ledger) | ✓ Complete — every node audited, 54 ledger rows, 34 open, the Lean unchanged; the PI's remedies given (see `notes/Phase42-cleanup.md`; plan `notes/Cleanup42.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (CLEANUP-42, round 2: the chapter to the Lean) | `pencil-d.tex`'s statements, proofs and dependency edges at the 34 open ledger rows (blueprint and notes only, no Lean) | ✓ Complete — the chapter restated or annotated at every open row, the Lean unchanged (see `notes/Phase42-align.md`; plan `notes/Cleanup42.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (CLEANUP-42, round 4: the folds, the witnesses and the docstrings) | the `d = 3` Lean that repeats the every-dimension Lean, two non-vacuity witnesses and stale Lean docstrings (Lean; two blueprint pins, the folded nodes' edges and notes, no statement) | ✓ Complete — the `d = 3` Lean proved as the every-dimension Lean's `d = 3` case, two witnesses, no statement changed; CLEANUP-42 complete (see `notes/Phase42-fold.md`; plan `notes/Cleanup42.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (HOMES: Phase 42's deferred lemma homes and the friction log) | the friction log's docs and tooling fixes, then the lemmas Phase 42 left outside their home files and the mirror lemmas that now meet their bar (Lean and notes, no statement) | ✓ Complete — the lemmas in their home files, the friction log's actionable entries 62 to 18, no statement changed (see `notes/Phase42-homes.md`; round manual: `CLEANUP.md`) |
| ⋮ Cleanup round (ARREARS: what HOMES left) | the blueprint's dependency-graph debt, the friction log's archive sweep, the splits of four molecular files past the size cap, and `RecordsLinks` moved to `Graph` with its link hypotheses restated (Lean, blueprint edges and notes; no main result's statement) | ✓ Complete — the blueprint's missing dependency edges 16 to 0, the four files split, the link hypotheses in `RecordsLinks` terms (three weakened at the PI's word), no main result's statement changed (see `notes/Phase42-arrears.md`; round manual: `CLEANUP.md`) |
| 43. A simpler pencil proof (post-program) — PENCIL-NATURAL | the pencil proof's route in `Molecular/Molecule/Pencil/` and its three chapters, no main result's statement (sub-lettered, 43a–43d) | ✓ Complete — one shape of proof in every dimension, the reduction on structural cases and a road map of the proof, no main result's statement changed (see `notes/Phase43d.md`; plan `notes/Phase43-design.md`) |
| 44. The pencil proof against its sources (post-program) — PENCIL-SCENES | the exposition and citations of the three pencil chapters; in `Molecular/Molecule/Pencil/`, one rename, docstrings and the flat split in every dimension; no main result's statement | ✓ Complete — each classical piece of the three pencil chapters cites its source, the road map says what is classical and what is new, and the flat split is proved in every dimension; no main result's statement changed (see `notes/Phase44.md`; plan `notes/PencilScenes.md`) |
| 45. The pencil proof made readable (post-program) — PENCIL-READ | the exposition of the pencil proof: one new chapter read start to finish, then the three pencil chapters rebuilt against it (sub-lettered, 45a to 45c closed, 45d open); no main result's statement | ◐ In progress — 45d (RESTRUCTURE, the three chapters rebuilt as six) opened 2026-11-18; its first chapter, the reduction, is written, and on 2026-12-02, after six rounds of comments, the PI signed it off as the pattern for the other four; the work log's small agent tasks queued before the chapters are done (the Lean file fold, S18, S19, the lettered-list renderer and the moves of decision 4, which put the partition lemmas in the deficiency chapter, landed; the incidence lemma tried and not adopted, then adopted at the stop and landed); the second chapter, pencil realizations, is written (2026-12-03), the first from the pattern alone; the two reads of each of the two chapters, with an audit of the second against the Lean, are merged and acted on; the PI's short stop was held 2026-12-08, and both chapters are rewritten by its answers; an audit of the rewritten realizations chapter against the Lean found its statements faithful and twelve wordings to fix, all made, eleven on 2026-12-08, two of them with the incidence lemma, and the last by the PI's choice on 2026-12-17; the PI began the read on 2026-12-08 and found the two chapters' openings hard to follow, a list of conventions where the chapter's logic should be; a rule for openings, from how the reference papers open their sections, is on trial, and the reduction chapter's opening is rewritten by it as a sample (2026-12-08); the two Lean changes left, tried one at a time while the PI reads, passed their tests and landed (2026-12-08), and the PI kept both; the PI passed the sample's opening on 2026-12-17 and the paragraphs that took its sentences on 2026-12-18, after four places were rewritten; the Lean names pinned to four statements of the second chapter are trimmed by the rule on pins, and two more statements are split in two, as the PI approved (both 2026-12-17); the overview's remaining sentences in which objects act were rewritten while the PI reads (2026-12-17), and wait for the PI's read; the second chapter's opening is rewritten by the rule on openings (2026-12-18), at under a quarter of its length; the PI read it as far as its first subsection (2026-12-18) and asked for the chapter to be reorganized, with less of the Lean's structure in the text, and the same day approved a rebuild of it on a new outline, with rules for ranking the text on trial; the rebuild's first part, the chapter's opening and its first subsection, the definition, is written, and the PI read and passed it (2026-12-18); the reduction chapter now says once that "hinge" also names a hinge's extensor, as the PI chose at that read; the other four subsections, on the hinge of an edge, on the three kinds of realization of the theorem's claims, on dimension three and on examples, are rebuilt (2026-12-19), at 1,121 lines where the chapter had 1,404, and the PI read and passed them the same day; the PI then read the reduction chapter, which ended the read, and released the three long chapters, with one point, that its comments on dimension three go in a subsection of their own, which is written (2026-12-19); the third chapter, on lifting pictures, is opened the same day, with its introduction, the first paragraph of each of its seven sections and a plan of six further steps; the first step is landed, in two commits (2026-12-19): the chapter's first section, with the definitions of a lifted picture in every dimension and the lemma that it is a pencil realization, a note on what the formalization fixes in advance, and the two statements that open the section on dimension three, five statements of the old chapters merged into these or dropped; the PI read this step and the reduction chapter's new subsection (2026-12-20) and asked for a comment on why the proof uses lifted pictures, which is a remark at the end of the chapter's first section; the second step is landed (2026-12-20): the section on the general lifted picture, with the statement that the induction proves and the lemma that one lifted picture suffices for it, four statements of the old chapters merged into these or dropped; the PI then asked that the overview say why the proof uses lifted pictures, or point to the remark (2026-12-20), and the overview now says so, in a paragraph of its section on lifting pictures, with the literature in its last section, while the remark keeps the form in every dimension (2026-12-20); the third step is landed (2026-12-20): the section on linear maps of the lifted points, with the changes of the heights that do not change the rank, the embedding of a lower dimension, and what a pencil realization is in dimension two, told once, two statements of the old chapters merged into these; the fourth step is landed, in two commits (2026-12-20): the section on the flat lifted picture, with the lifting planes over a picture, the planar framework of a picture, the lower bound on the dimension of the lifting space, the rank at zero heights and the description of the motions there, three statements of the old chapters merged into these or dropped; the pointers to dimension two that the PI asked for are added (2026-12-20), after the definition of a pencil realization and in the overview's section on every dimension; the fifth step is landed (2026-12-20): the section on the dimension of the lifting space, with the theorem that at a general picture it is three more than the planar deficiency, proved from Katoh and Tanigawa's theorem in the plane, the credit to Jackson and Jordán's theorem over the real numbers, and the case of the induction's statement for the graphs whose deficiencies in the plane and in dimension `d` are equal, three statements of the old chapters merged into these or dropped; the PI asked what the theorem is in dimension two (2026-12-20): there a pencil realization is a panel-hinge framework in the plane and the first two claims are the classical theorem, and the formalization, which states them from dimension three, is to state them from dimension two, a small change that the PI approved; the sixth and last step is landed (2026-12-21): the section on dimension three, which gives each result of the chapter in dimension three beside the overview's statement, and the section of examples and remarks, with the theta graph, the bound on the dimension of the lifting space by the number of bodies, a count of parameters and two remarks on scene analysis, and the short chapter that only pointed at this one is deleted; the PI has read the chapter whole (2026-12-21) and asked for figures in it, which the queued phase on figures takes; the change for dimension two is landed (2026-12-21), and the text says there that the first two claims are Katoh and Tanigawa's theorem in the plane; the two reads of this chapter are in (2026-12-21), with no false result found, and are acted on: the chapter is a tenth shorter, with a new example, a picture at which the lifting space is larger than at a general one, and two of its lemmas have shorter proofs, in the text and in Lean; the chapter on the induction is opened as two, the steps and the case analysis, and three subsections of the steps are written (2026-12-21): how a step is proved, the steps at a cut vertex and at a path of bridges, and what a chain adds to the rank, with the bound to which every step at a chain reduces, each once for every dimension, four statements of the old chapters merged into these or dropped; the contraction of a rigid set, the steps at cycles and at chains, the case analysis with the theorem in every dimension, the comparison with the overview in dimension three and the examples, are written, and both chapters are whole; the last chapter, on nondegenerate realizations, is written (2026-12-22), with claim (c) in every dimension by one induction, from dimension three on, and the two old chapters that were left are deleted; the two reads of the induction chapters are in, with no false result found, and both chapters are redrafted by them (2026-12-22), with the induction stated as a list of cases at the start, one notion of an additive set, and two new example graphs; the two reads of the last chapter found no false result, but false sentences between the results, most on dimension three, and that chapter is redrafted too (2026-12-22), with the cases of its induction as a list, base cases first, and an example of a lift that does not extend; the overview's own edits are made, and the PI approved the table of new labels, two directory names and ten deletions of unused Lean (2026-12-22); the labels and the two directory names are changed and the ten deletions made (2026-12-22); next, the close (see `notes/Phase45d.md`; plan `notes/Phase45-design.md` §9.3) |

The Status table is a **thin index**: each cell is a status marker plus
at most one short scope clause and a `(see notes/PhaseN.md)` pointer —
**never** a phase summary. The one-paragraph summary lives in the
per-phase prose under *Mathematical roadmap* (§N) below; the lemma list
and decisions live in `notes/PhaseN.md`. A cell that grows past a clause
or two has absorbed content that belongs in §N — re-thin it.

Phase-level details (per-phase lemma checklists, decisions made during
that phase, hand-off notes) live under `notes/PhaseN.md`. Read those
when picking up a phase or reviewing how an earlier phase was finished.

**Cleanup rounds** between phases get their own work log under
`notes/PhaseN-cleanup.md` (named to sort next to the prior phase's
notes) and a row in this table for visibility. Round-level discipline
lives in `CLEANUP.md` at the repo root.

Add lemmas in the file that introduces the relevant definition; a
lemma about `IsSparse` belongs in `Sparsity.lean`, not in `Laman.lean`,
even if it is first used there. When starting a new phase, create the
corresponding `notes/PhaseN.md` file in your first commit.

## Mathematical roadmap

We follow the **Henneberg construction** route, which is elementary and
matches mathlib's combinatorics style. The matroid-theoretic route via
`Mathlib.Combinatorics.Matroid` is left as a future alternative framing.

### Phase 1 — Sparsity (`EdgesIn.lean`, `Sparsity.lean`, `Laman.lean`)

Complete. Defines `edgesIn`, `IsSparse`, `IsTight`, `IsLaman` and the
basic API (monotonicity, subgraph preservation, global edge bound,
vertex partition). See `notes/Phase1.md` for the full lemma list and
phase-specific decisions.

### Phase 2 — Laman graphs (`Laman.lean`)

Complete. Builds the Laman API on top of the Phase 1 `IsLaman`
definition: the `(2, 3)`-tightness `iff` unfolding, the K₂ base case
(promoted to a named theorem), and the degree results that feed into
the Henneberg induction (minimum degree ≥ 2 for `n ≥ 3`; existence of
a degree-2-or-3 vertex). See `notes/Phase2.md` for the full lemma list
and phase-specific decisions.

### Phase 3 — Henneberg moves (`Henneberg.lean`)

Complete. Type I and Type II moves on simple graphs (fresh vertex as
`none : Option V`); both preserve the Laman property, both edge-set
decompositions land, and iso transport (`IsSparse/IsTight/IsLaman.iso`)
lifts Laman across isomorphisms, with canonical iso constructors
(`isoTypeIOfTwoNeighbors`, `isoTypeIIOfThreeNeighbors`)
downstream phases consume. The structural decomposition theorem
`IsLaman.exists_typeI_or_typeII_reverse` lives here (flat form, per
Phase 7). Phase 3 shipped only its iso-only half: the typeII reverse
can fail for an arbitrary non-adjacent pair (6-vertex counter-example
in `notes/Phase3.md`), so the strengthened `G'.IsLaman` claim and
generic-rigidity preservation were deferred to Phase 5 (§5). Full
lemma list and decisions → `notes/Phase3.md`.

### Phase 4 — Frameworks and infinitesimal rigidity (`Framework.lean`)

Complete. Defines `Framework V d`, `RigidityMap G p` (the `ℝ`-linear
map; matrix view deferred), `IsInfinitesimallyRigid` (kernel-dimension
bound `dim ker ≤ d(d+1)/2`), and `IsGenericallyRigid` (existence of an
IR placement), with the basic `RigidityMap` API, the graph-monotonicity
corollaries, the main edge-count theorem `IsGenericallyRigid.card_mul_le`
(`d·#V ≤ #E + d(d+1)/2`), and the K₂ worked example. The `TrivialMotions`
API was deferred (off the Phase-5 critical path) and landed in Phase 6.
Full lemma list and decisions → `notes/Phase4.md`.

### Phase 5 — Laman's theorem, (⇐) direction (`LamanTheorem.lean`, `HennebergRigidity.lean`)

Complete. The Laman-theorem iff
`isGenericallyRigid_two_iff_exists_isLaman_le` (`LamanTheorem.lean`,
`G.IsGenericallyRigid 2 ↔ ∃ H ≤ G, H.IsLaman`) is composed from
`IsLaman.isGenericallyRigid_two` (⇐, this phase) and
`IsGenericallyRigid.exists_isLaman_le` (⇒, `sorry`-blocked here,
resolved in Phase 6, §6). The (⇐) half: Henneberg induction on
`card V` — K₂ base + iso transport, inductive step via the
strengthened `exists_typeI_or_typeII_reverse` (resolving Phase 3's
deferred blocker) plus unconditional per-move rigidity preservation,
with the Type II collinearity gap discharged by openness of IR + a
perpendicular perturbation. A non-blocking refactor unifying the
blocker-argument contradiction templates (~210 LoC) is noted in
`notes/Phase5.md`, alongside the full lemma list and techniques.

### Phase 6 — Laman's theorem, (⇒) direction (`LamanTheorem.lean`, `RigidityMatroid.lean`)

Complete. Builds the rigidity-matroid scaffolding in
`RigidityMatroid.lean` (row-independence, dual-module bridge, generic
rank lower bound, affinely-spanning rank upper bound, basis-pick),
then ships the easy half of Pollaczek-Geiringer's and Laman's
characterization of independence (row-independent ⇒ $(2,3)$-sparse) in
dim 2 and the assembly
`IsGenericallyRigid.exists_isLaman_le`, closing both directions of the
Phase-5 iff. Phase 6 stood up the matroid scaffolding without
packaging the abstract `Matroid` instance — the easy direction needs
only the row-independence relation + two LA facts (cf. DESIGN.md
*Notion- and matroid-agnostic core*). Ran in forward blueprint mode.
Full lemma list and decisions → `notes/Phase6.md`.

### Phase 7 — Row independence and the count matroid (`CountMatroid.lean`, `MatroidIdentification.lean`)

Complete. Ships the hard half of Pollaczek-Geiringer's and Laman's
characterization in dim 2 (sparse ⇒ row-independent, by Jordán's Henneberg
induction), the
general $(k, \ell)$-count matroid in the matroidal regime $\ell < 2k$
(Whiteley 1996, Lee–Streinu 2008), and the planar rigidity-matroid
specialisation.
The hard-direction induction (`MatroidIdentification.lean`) routes
through matroidal-regime $I$-component scaffolding in `Sparsity.lean`;
the abstract count matroid sits in `CountMatroid.lean` via
`IndepMatroid.ofFinite`. Ran in forward blueprint mode. The
linear-matroid framing of the rigidity matroid is deferred to Phase 8
(which adds `apnelson1/Matroid` as a dependency). Full lemma list and
decisions → `notes/Phase7.md`.

### Phase 8 — Linear-matroid framing (`LinearRigidityMatroid.lean`)

Complete. Packages the planar rigidity matroid in linear-algebra form
via `Matroid.ofFun` (from `apnelson1/Matroid`) of the rigidity-row
function at a uniformly-generic placement, and identifies it with
Phase 7's combinatorial $(2,3)$-count matroid
(`linearRigidityMatroid_eq_rigidityMatroid`, package equality on
`Matroid (Sym2 V)`). The content is uniform genericity, proved by
linear-interpolation perturbation on the finite family of
$(2,3)$-sparse subsets, routed through two new mirror lemmas under
`Mathlib/LinearAlgebra/Matrix/Rank.lean`. Ran in forward blueprint
mode. Full lemma list, decisions, and hand-off → `notes/Phase8.md`.

### Phase 9 — Pebble game (`PebbleGame/{Basic, Algorithm, Correctness}.lean`)

Complete. Formalizes the $(k, \ell)$-pebble game of Lee--Streinu
2008 (generalising the $(2, 3)$ algorithm of Jacobs--Hendrickson
1997) end-to-end in the matroidal regime $\ell < 2k$ matching
Phase 7: the computable three-layer algorithm chain, the four
L-S Lemma 10 invariants, the certificate-form correctness theorem,
and the matroidal-independence corollary composing onto Phase 7's
`countMatroid_indep_iff`. Three-way file split under `PebbleGame/`
post-Phase-9-perf; ran in forward blueprint mode
(`blueprint/src/chapter/pebble-game.tex`). The full lemma list, the
pre-phase DFS warmup (`Search/DFS.lean`), decisions/hand-off, and the
deferred L-S §5/§6 follow-ups → `notes/Phase9.md`.

### Phase 10 — Executable pebble game (`PebbleGame/{Exec, Examples}.lean`, `Main.lean`)

Complete. Bridges Phase 9's `noncomputable` `runPebbleGame` to a
runnable decision procedure: the computable `runPebbleGameExec` (via
`Finset.sort` list views under `[LinearOrder V]`) plugged into Phase
9's `-With` workhorses, a workhorse-level correctness restatement both
layers derive from, the canonical `Decidable` instances for
`IsSparse/IsTight/IsLaman` (matroidal regime $\ell < 2k$), and a
`lake exe pebble-game` CLI printing `LAMAN`/`SPARSE_NOT_TIGHT`/
`NOT_SPARSE`. Ran in forward blueprint mode. The blocking/orientation
witness extraction at the CLI branches was deferred to Phase 11. Full
layer-by-layer summary and architectural choices → `notes/Phase10.md`.

### Phase 11 — Witness extraction (`Search/DFS.lean`, `PebbleGame/{Basic,Algorithm,Correctness,Exec}.lean`, `Main.lean`)

Complete. **Structural-edit phase** reshaping Phase 9/10's
$\mathrm{Option}$-shaped algorithms into the verdict-bearing inductive
`PebbleGameResult G k ℓ` (`.accept` carries the orientation $D$,
`.reject` the blocking subset $V'$), with the workhorses reshaped to a
`Sum` of witness/orientation and the failure witness built inline; the
Phase 9 existence chain is absorbed and the certificate-form theorems
collapse into the verdict's type. The substantive prerequisite — a
verified-iterative *computable* `reachClosureComputable`
(`Search/DFS.lean`) — replaces the `Classical.decPred` reach closure,
and the CLI emits `ARCS`/`BLOCKING`/`VERTEX` lines. Ran in
structural-edit mode (no new chapter; reshape distributed across
`chapter/{dfs,pebble-game,executable}.tex`). Full five-layer plan and
decisions → `notes/Phase11.md`.

The body-bar program was re-scoped from a single blocked "Phase 12"
into the dependency-ordered chain 12–15 (2026-06): the matroid-union
machinery intended for vendoring from `apnelson1/Matroid` was already
fully formalized there but bit-rotted onto a superseded circuit-axiom
constructor, so it became a real local formalization phase (12). See
`notes/Phase12.md` *Prerequisites audit*.

### Phase 12 — Matroid foundations: submodular functions & matroid union

Complete. Formalizes the abstract-matroid prerequisites of the body-bar
route, **locally** under `CombinatorialRigidity/Matroid/`: matroid-from-
submodular-function + polymatroid rank (Edmonds and Rota 1966; Oxley §11.1),
matroid union (Nash-Williams) and its rank formula (Nash-Williams, Edmonds),
Rado's theorem (Rado 1942), and Edmonds' matroid-partition theorem (Edmonds
1965, Theorem 1). The Lean is **ported from
Peter Nelson's `apnelson1/Matroid`** (Apache-2.0), rebased onto its live
`FiniteCircuitMatroid` constructor — an explicit exception to the
small-mirror convention (`DESIGN.md` *Local mirror of the matroid-union
subsystem*). Ran route (a) (submodular-repair) in forward blueprint mode.
Full Layer plan, prerequisites audit, and attribution discipline →
`notes/Phase12.md`.

### Phase 13 — Tutte–Nash-Williams tree-packing

**✓ Complete** (`notes/Phase13.md`). Specialized Phase 12's
matroid-partition theorem to `k` copies of `Graph.cycleMatroid`,
recovering Tutte–Nash-Williams tree-packing (Tutte 1961, Nash-Williams
1961): `Graph.tutte_nash_williams` (a multigraph is the edge-disjoint
union of `k` forests iff `(k,k)`-sparse) + the connected-tight
spanning-tree refinement (Whiteley Thm 13). Introduced a `Graph`-native
`Set`-side `(k,ℓ)`-sparsity predicate (`Graph.IsSparse/IsTight`, fresh,
**not** migrated from the `SimpleGraph` one; see `DESIGN.md`
*Set/Finset … boundary at the matroid layer*) + a thin rank adapter
bridging the partition formula to the `k`-fold `cycleMatroid` case.
Carrier: mathlib `Graph α β`. Unblocks Phase 14. Per-node map →
`notes/Phase13.md` + `body-bar.tex`.

### Phase 14 — k-frame matroid = k-fold cycle-matroid union

**✓ Complete** (`notes/Phase14.md`). Whiteley 1988 Theorem 1: the
generic `k`-frame matroid `F(G,X)` (a linear matroid via `Matroid.ofFun`
over `KFrameField β k`) equals the `k`-fold union of
`Graph.cycleMatroid` restricted to `E(G)`
(`Graph.kFrameMatroid_eq_unionPow_cycleMatroid`). Whiteley §2.1's
genericity runs as a forward rank count + a forest-packing
block-diagonal reverse, packaged into a count bridge matching Phase
13's by `Matroid.ext_indep`. The `↾ E(G)` is forced — the vendored
`Matroid.Union` has ground `univ`, so the bare equality is unprovable
(non-edges become loops). Carrier: mathlib `Graph α β`. Unblocks Phase
15. Per-node map (incl. coefficient encoding + restriction) →
`notes/Phase14.md` + `body-bar.tex`.

### Phase 15 — Body-bar Tay theorem (existence form)

**✓ Complete** (`notes/Phase15.md`). The original Phase-12 target,
unblocked by the 12–14 chain: Tay's theorem in existence-of-realization
form (Whiteley 1988 Thm 8, Tay 1984) — for `d = bodyBarDim n =
n(n+1)/2`, a multigraph carries an independent (resp. isostatic)
body-bar framework in `ℝⁿ` iff `(d,d)`-sparse (resp. tight):
`BodyBarFramework.tay_witness`, the standard-basis-witness iff (via
`tutte_nash_williams` + a block-diagonal rank count) with the converse
`isSparse_of_isIndependent` (the body-bar analogue of Phase 6's
easy-direction converse, via the block-diagonal rank upper bound + the
cycle-matroid bound `r(E')+1 ≤ |V'|`). Architectural decisions: carrier
mathlib `Graph α β`, each bar's vector unconstrained (as in Tay's
frameworks), the witness's standard basis vectors being Plücker vectors of
lines; the "almost all realizations rigid" form came with Phase 34. Forward-mode;
per-node map → `notes/Phase15.md` + `body-bar.tex`.

### Phase 16 — Body-hinge Tay–Whiteley theorem (existence form)

**✓ Complete** (`notes/Phase16.md`). The body-hinge / panel-hinge
Tay–Whiteley theorem in `n`-space (Tay 1989, Whiteley 1988),
existence-of-realization form, **via matroid-union reduction to Phase
15**: a hinge constrains all but one of the `δ = bodyBarDim n` relative
screw freedoms, so it behaves like `δ−1` coincident body-bars. The
chapter adds *no new linear algebra* — parallel-edge multiplication
`(δ−1)·G` (`Graph.edgeMultiply`, KT 2011's molecular device) + a
body-hinge framework *defined* as the induced body-bar framework on
`(δ−1)·G`, inheriting independence/rigidity verbatim. Target
`body_hinge_tay`: `G` carries an independent (resp. isostatic)
body-hinge framework iff `(δ−1)·G` is `(δ,δ)`-sparse (resp. tight),
via `tay_witness` transported across the body-hinge ⇔ body-bar
bijection + `tutte_nash_williams`. Carrier mathlib `Graph α β`,
standard-basis witness only; the "almost all rigid" lift came with
Phase 34. Forward-mode; per-node map → `notes/Phase16.md` +
`body-hinge.tex`.

### Phase 17+ — The Molecular Conjecture program

**Status: COMPLETE (closed 2026-07-07)** — all phases 17–26
(+ 21a/21b, sub-letters 22a–22l / 23a–23h) are done. The **Molecular
Conjecture (KT Conjecture 1.2) is formalized at general `d`**
(`PanelHingeFramework.molecular_conjecture`), on Katoh–Tanigawa's
Theorems 5.5 and 5.6 at full KT strength, and the molecule application
is assembled on top: the 3-D generic bar-joint rigidity matroid (§24),
the projective-duality + molecule modelling equivalence (§25), and the
capstone **molecule rank formula** `r(G²) = 3|V| − 6 − def(G̃)`
(Corollary 5.7, `SimpleGraph.molecule_rank_formula`, §26). Follow-up
work deferred, not scheduled: the molecular-layer dead-code/liveness
sweep (`notes/Phase23-cleanup.md` *Deferred to a future dead-code /
liveness sweep*).

The program's target was the **molecular conjecture** (panel-and-hinge
with hinges at each body forced concurrent/coplanar; Tay–Whiteley 1984,
proved by Katoh–Tanigawa 2011, Discrete Comput. Geom. **45**, 647–700)
plus its molecule/`G²` application — the project's largest single
undertaking (≈ Phases 1–16 combined), scoped as a **10-phase program
(17–26)** and delivered in full. KT's proof splits into a
**combinatorial step** (graph induction generating minimal
`k`-dof-graphs via splitting-off + rigid-subgraph contraction; §3–4,
Thm 4.9) and an **algebraic step** (geometric induction realizing each
move at the target rigidity-matrix rank; §5–6, Thm 5.5 → 5.6). Unlike
Phases 15–16 (body-hinge rigidity *by reduction*, standard-basis witness
only), the conjecture forces the **genuine panel-hinge rigidity matrix
`R(G,p)`** with real extensor geometry and honest rank computations on
*specific, non-generic* realizations. The full phase table (the 17–26
breakdown), reuse map, citations, and risk register live in
**`notes/MolecularConjecture.md`**; per-phase summaries are the §§
below (18–26), ending with the capstone Corollary 5.7
(`r(G²) = 3|V| − 6 − def(G̃)`, the protein-flexibility formula; §26).

**Phase 17** (`Molecular/Extensor.lean`; `notes/Phase17.md`; forward-mode
chapter `blueprint/src/chapter/molecular.tex`) formalized the
Grassmann–Cayley / extensor-algebra layer (KT §2.1) end to end:
homogeneous coordinatization, the affine-independence ↔ top-extensor
bridge, the symbolic extensor/join on `ExteriorAlgebra ℝ (Fin (d+1) →
ℝ)`, the coordinatized Plücker bridge, the affine-subspace extensor
`C(·)`, and **Lemma 2.1** — independence of the `D = (d+1 choose 2)`
many `(d−1)`-extensors of `d+1` affinely independent points
(`omitTwoExtensor_linearIndependent`), on which Case III (Phases 22–23)
bottoms out.

### Phase 18 — Panel-hinge rigidity matrix `R(G,p)` (KT §2.2–2.4, §5 prep)

**✓ Complete** (`notes/Phase18.md`). Stratum 2: the **genuine**
panel-hinge rigidity matrix `R(G,p)` (`Molecular/RigidityMatrix.lean`),
building on Phase 17's extensors and superseding Phase 16's
reduction-only form as the rank form. A body-hinge framework assigns a
`(d−2)`-affine hinge per edge; its supporting `(d−1)`-extensor `C(p(e))`
constrains the screw centers (`S(u) − S(v) ∈ span C(p(e))`). Landed
basis-free: the hinge constraint + dual-annihilator row block + null
space `Z(G,p)`, the trivial-motion layer with the `rank R ≤ D(|V|−1)`
codimension counts, and the three rank lemmas 5.1/5.2/5.3 (pin-a-body,
rotation semicontinuity, parallel-hinges base). The KT Prop 1.1
reconciliation was relocated forward to Phase 21+ — its matroidal half
(`def = corank`) landed in Phase 19, its analytic half (`rank R =
D(|V|−1) − def(G̃)`) with the algebraic induction. Forward-mode
(`rigidity-matrix.tex`). Per-lemma detail → `notes/Phase18.md`.

### Phase 19 — `M(G̃)`, deficiency, `k`-dof graphs (KT §2.5, §3)

**✓ Complete** (`notes/Phase19.md`). Stratum 3: the combinatorial /
matroidal substrate the algebraic induction (21–23) runs against, in
`Molecular/Deficiency.lean` — the matroid `M(G̃)` (the `(D,D)`-count
matroid of `G̃ = (D−1)·G` at the **boundary regime `ℓ = 2k = D`**, the
`D`-fold graphic union of Phases 13/14 + Tutte–Nash-Williams, **not**
the `ℓ<2k` `CountMatroid.lean`), the `D`-deficiency `def(G̃)`, the
`k`-dof / minimal-`k`-dof hierarchy, rigid + proper rigid subgraphs (KT
Lemmas 3.1/3.3/3.4), and the **def = corank bridge** `|B| + def(G̃) =
D(|V|−1)` (project framing of Jackson–Jordán 2009 Thm 6.1/Cor 6.2,
proved axiom-free). The bridge is the matroidal half of KT Prop 1.1; the
analytic half relocated to Phases 21+. Forward-mode. Unblocks Phase 20.
Per-node map → `notes/Phase19.md`.

### Phase 20 — Combinatorial induction → Theorem 4.9 (KT §3.4–3.5, §4)

**✓ Complete** (`notes/Phase20.md`). Stratum 4: the **combinatorial**
half of KT's proof, in `Molecular/Induction/` — the graph operations on
`Graph α β` (vertex removal, splitting-off, edge-splitting,
rigid-subgraph contraction), the KT 3.4/3.5 contraction-minimality chain
(the Case I engine), the dof bounds + reducible-vertex lemmas (KT
4.3–4.8), and the capstone **Theorem 4.9** `Graph.minimal_kdof_reduction`
(green, axiom-free): every minimal `0`-dof-graph with `|V| ≥ 2` reduces
to the two-vertex double edge. Two route findings — KT Lemma 4.1 is
over-quantified (formalized counterexample, routed around via a
deficiency-count argument), and KT's iterated fundamental-circuit swaps
are bypassed via partition-/rank-count comparisons through the green
`def = corank` bridge — plus the forest-surgery (KT 4.1, landed) status
and the deferred KT 4.2 TODO are in `notes/Phase20.md`. Unblocks Phase 21.

### Phase 21 — Algebraic induction: Theorem 5.5 base + Cases I & II (KT §5, §6.1–6.3)

**✓ Complete (GREEN-modulo-21b)** (`notes/Phase21.md`). Stratum 5: the
*algebraic* half of KT's proof, in `Molecular/AlgebraicInduction/` —
realizing Phase 20's combinatorial reduction at the rigidity-matrix
rank: KT **Theorem 5.5** (`theorem_55`), its base case, **Case I**
(rigid-subgraph contraction + block-triangular gluing) and **Case II**
(`k>0` splitting = panel-hinge 1-extension), plus the relocated analytic
half of KT Prop 1.1 (`rigidityMatrix_prop11`, `rank R = D(|V|−1) −
def(G̃)`, JJ 2009 Thm 6.1; matroidal half green from Phase 19). The
induction runs against the same `minimal_kdof_reduction` dichotomy. Two
re-scopes: a **panel layer** (hinge-coplanar body-hinge, gated on
sub-phase **21a** Grassmann–Cayley meet), and the **genericity
scope-out** — the shared analytic crux Claim 6.4/6.9 is sub-phase
**21b**, entering each consumer as an explicit hypothesis. Case III
(`k=0`, no proper rigid subgraph) is deferred to Phases 22–23.
Forward-mode. Detail → `notes/Phase21.md`, `notes/Phase21a.md`,
`DESIGN.md`.

### Phase 22 — Realization layer (sub-lettered: 22a + 22b + 22c + 22d + …)

The realization layer (the Theorem-5.5 case *producers* the genericity
device feeds) opened as a single Phase 22 on 2026-06-04 and was **split
into sub-phases the same day** — it bundled three independent bodies of
work (Case I; Case III at `d=3`; the `d=3` assembly). Sub-lettering
(22a, 22b, …) keeps integer phases 23–26 stable; sub-letters name one
distinct chunk each, minted only when its turn comes (Case III at `d=3`
split: stratum 1 = 22c, the `D`-candidate crux = 22d; the assembly's
design stratum = 22g, corrected build = 22h). **Structural-edit phase:**
no new chapter — the producer nodes extend `algebraic-induction.tex`; the
KT math is worked out in `notes/Phase21b.md` *Finding A/B*.

#### Phase 22a — Case I realization (KT §6.2) — ✓ Complete (green-modulo-22b)

**✓ Complete (green-modulo-22b)** (`notes/Phase22a.md`). Track A: the
full-rank Case I realization producer. The composer
`PanelHingeFramework.case_I_realization` (`lem:case-I-realization`)
discharges `theorem_55`'s Case-I branch green-modulo a single hypothesis
= KT Claim 6.4 (red node `lem:claim-6-4`, deferred to 22b), via the
**block-triangular reframe** of KT eq. (6.3)'s rank-addition over one
common framework, routed through the genericity device's independent-row
count (not a common-seed splice). The phase's cross-cutting lesson —
reproduce the source's argument **structure**, not just its conclusion —
is promoted to `DESIGN.md` *Match the source's argument structure …*.
Brick inventory, decision history, and hand-off → `notes/Phase22a.md`.

#### Phase 22b — KT Claim 6.4 (Case-I green-modulo discharge, KT §6.2/§5.1) — ✓ Complete

**✓ Complete** (opened + closed 2026-06-05; `notes/Phase22b.md`). Scope:
*just* KT Claim 6.4 — the hypothesis 22a left green-modulo (the surviving
block of `G ＼ E(H)`, exterior-projected to `V(G)∖V(H)`, attains
independent rank `≥ D(|sc|−1)` at a generic locus; KT eqs. (6.5)/(6.9),
§5.1). Discharged via the recon's node cut (the bounded rank-polynomial
variant → the rank-transport across the collapse map via algebraic
independence → the wire-up), flipping `lem:claim-6-4` and
`lem:case-I-realization` fully green. Renumbered the parked
Case-III/assembly territory `22b+` → `22c+`. Full record →
`notes/Phase22b.md`; design §1.13–§1.16.

#### Phase 22c — Case III at `d=3`, stratum 1 (KT §6.4.1, Lemma 6.10, the eq. (6.12) `+(D−1)` placement) — ✓ Stratum-1 complete

**✓ Stratum-1 complete** (opened 2026-06-05 design-pass-first; crux split
to 22d; `notes/Phase22c.md`). Track B at `d=3`, the conjecture's crux —
KT §6.4.1, Lemma 6.10 (KT's single largest proof, ~12 pages):
`theorem_55.hsplit` at `k=0`, target full rank `D(|V|−1)`. 22c claimed
only **stratum 1** — the eq. (6.12) degenerate placement giving a
block-triangular `R(G,p₁)` with `rank ≥ D(|V|−1)−1`, **one row short**
(`case_II_placement_eq612`, green + axiom-clean). The missing `+1` row
(Lemma 6.10's `D`-candidate argument, Claims 6.11/6.12) is Phase 22d;
target nodes `lem:case-II-realization`/`lem:case-III` stay red. Opened on
a five-pass layer design recon before any Lean (per `DESIGN.md`
*Scale-up: design the LAYER, not just the node*). Record →
`notes/Phase22c.md`; design §1.25–§1.29.

#### Phase 22d — KT Claim 6.11 (the redundant `ab`-row) + its green-machinery prerequisites — ✓ Complete

**✓ Complete** (opened 2026-06-05 design-pass-first; `notes/Phase22d.md`).
Attacked the conjecture's hardest single argument — the *missing `+1`
row* lifting 22c's `D(|V|−1)−1` brick toward full rank — and delivered,
green + axiom-clean, KT **Claim 6.11 / eq. (6.23)**
(`lem:case-III-claim-6-11`, the redundant `ab`-row) with its supporting
chain (the matroid-base form of KT 4.3(ii) at `k=0`, the nested-IH shell
`G−v`, the analytic seed-rank kernel + its `def>0` rank bounds, the `hub`
codimension bound, the redundant-row pigeonhole). The kernel forced the
project's first **algebraic-independence** use (KT footnote 6 needs *this*
seed attains the rank, not *∃* a seed; tracked in
`notes/AlgebraicIndependence.md`). The successor candidate-completion
(eqs. (6.24)–(6.29)) / Claim 6.12 / `d=3` assembly is the deferred cut
(→ 22e+); general `d` stays Phase 23. Lemma map + Gap-2→3→1 story →
`notes/Phase22d.md`.

#### Phase 22e — candidate-completion + KT Claim 6.12 (Case III at `d=3`), green-modulo-N3b — ✓ Complete

**✓ Complete (green-modulo-N3b)** (closed 2026-06-07; `notes/Phase22e.md`).
Successor to 22d: completed the `d=3` Case III algebra (KT §6.4.1, Lemma
6.10) green-modulo-N3b. Converted 22d's redundant `ab`-row into the
missing `+1` row via the eqs. (6.24)→(6.29) row-op construction
(`lem:case-III-candidate-row`) and discharged the top-left full-rank
conditional with KT's **Claim 6.12** `D`-candidate disjunction
(`lem:case-III-claim612`: the degree-2 eq. (6.44) forces all candidates
to test the same `r ∈ ℝ⁶`, which the green Phase-17 Lemma 2.1 forces to
zero). The four affinely-independent points (N3a) took the
existence/Zariski route. Green modulo the single point-join↔panel-meet
duality leaf (N3b → Phase 22f); the producer nodes
`lem:case-II-realization`/`lem:case-III` stay red pending the `d=3`
realization assembly. Plan + decisions → `notes/Phase22e.md`.

#### Phase 22f — N3b: point-join ↔ panel-meet duality assembly (KT §6.4.1) — ✓ Complete

**✓ Complete** (closed 2026-06-07; `notes/Phase22f.md`). Discharged 22e's
green-modulo-N3b leaf `lem:case-III-claim612-line-in-panel-union` — the
point-join ↔ panel-meet duality at `d=3` (`ScrewSpace 2 = ⋀²ℝ⁴`): a
line's point-join `p̄ᵢ ∨ p̄ⱼ` and its panel-meet supporting extensor
`C(L)` are scalar multiples (both the line's Plücker vector), so an `r`
annihilating every `C(L)` annihilates each spanning join (KT's implicit
eq. (6.45) Grassmann–Cayley duality). The proof places both in the 1-dim
dual-annihilator line (concrete at `⋀²ℝ⁴`, not general Hodge theory;
`Molecular/Meet.lean`). Took Claim 6.12 + the candidate-completion fully
green; the producer nodes await only the `d=3` assembly (22g). Detail →
`notes/Phase22f.md`.

#### Phase 22g — the `d=3` realization assembly: design program + leaf infrastructure (KT §6.4.1) — ✓ Complete

**✓ Complete** (closed 2026-06-09; `notes/Phase22g.md`). The
design-program + leaf-infrastructure stratum of the `d=3` assembly (the
22c→22d precedent; the banner flips moved to 22h). Pinned the `d=3`
Case-III crux architecture — `case_III_claim612` restated to a
premise-free **existential** over the six point-joins (the three-fixed
disjunction is undischargeable, dim 3 < 6; the producer builds its
candidate at the witness join's line) — landed ~15 axiom-clean leaves,
and produced the recon (design §1.44–§1.49) scoping the remaining work as
GAPs 1–5 (the `|V|=3` triangle base T1–T4, the `M₃` third-panel dispatch
G4a–G4e with branch-interface verdict (β), the bounded good-`t`, the
bare→generic upgrade, the proper-rigid-subgraph predicate repair G5), all
handed to 22h with signatures (§1.48–§1.49). Ledger → `notes/Phase22g.md`.

#### Phase 22h — the corrected `d=3` assembly (KT §6.4.1, §5.2) — ✓ Complete

**✓ Complete** (closed 2026-06-11; `notes/Phase22h.md`). Built the GAPs
1–5 picture 22g scoped (signatures canonical in
`notes/Phase22-realization-design.md` §1.48–§1.55) and took
`lem:case-II-realization`/`lem:case-III` green at `d = 3` (both pinned to
`case_III_realization`): the G5 predicate repair, the
full-conditioned-IH (β) restate, the `|V|=3` triangle floor (T1–T4), the
(β)-shaped `hsplit` producer with the full candidate-placement discharge
(W1–W10b, the KT-Lemma-5.2 rank-transfer assembly for the `M₁/M₂/M₃`
arms), the `theorem_55_d3` instance, and the Thm 5.5→5.6 deficiency
stratum. **Closed green-modulo a named carry family** {`h622`, `h65`,
`hbase`/`hsplit`/`hcontract`} — user-adjudicated close shape — all
discharged across **22i** (motive + reduction producers) and **22k**
(Case III/`h622`, Lemma 6.5/`h65`, spine/`hsplit`), with **22j** between.
Postmortem of the two divergences → `DESIGN.md` *Statement faithfulness
to the source*. General `d` is Phase 23.

#### Phase 22i — all-`k` genuine-hinge motive + reduction-case producers (KT §3, §5.2, §6.1–6.4) — ✓ Complete

**✓ Complete** (closed 2026-06-14; `notes/Phase22i.md`). "The honest
all-`k` Theorem 5.5": discharge the 22h carries by restating the
realization motive at KT's strength and re-running the spine. Delivered
**L0–L6**: the **genuine-hinge all-`k` motive** (the bare motive on the
free-hinge `BodyHingeFramework` carrier with extensor-in-panel
containment — KT's coincident-panel Lemmas 5.3/6.2 are inexpressible with
a derived hinge-as-meet — plus the generic motive; design §1.56), the
combinatorial bricks, the four-case `|V|`-recursion
`minimal_kdof_reduction_all_k` (adding the Lemma-6.1 not-2EC and Lemma-6.8
`k>0` cases), and the reduction-case producers (`hbase`/`hcontract`
discharged). **Re-scoped at close** (user-adjudicated): the shared
placement abstraction is **22j**, the Theorem-5.5 completion (Case
III/`h622`, Lemma 6.5/`h65`, spine/`hsplit`) + Thm 5.6 `d=3` is **22k**.
So all-`k` Thm 5.5→5.6 spans 22i+22k. Carries table + layer plan →
`notes/Phase22i.md`.

#### Phase 22j — the shared eq.-(6.12) placement abstraction (KT §6.3, §6.4.1) — ✓ Complete

**✓ Complete** (`notes/Phase22j.md`). A refactor sub-phase between 22i
and 22k: introduced the span-transport **pinned-placement rank brick**
`le_finrank_span_rigidityRows_of_pinned_placement` (+ its `+1` augment)
the Case-II / Lemma-6.8 producers should have shared (the pin-a-body
analogue of the Case-I splice brick), consolidated the L6b producer onto
it, and landed producer cleanup (dead-code deletion + dropping both
stopgap suppressions: heartbeats 3.2M → 600000 via two extracted
helpers). Folded in a dedicated `CaseI.lean` file-split perf round — the
10,346-line monolith is now the 5-file chain `GenericityDevice ←
Coupling ← CaseI ← CaseII ← CaseIII ← Theorem55` (rename-free, all 50
pins intact). Rationale + decisions → `notes/Phase22j.md`; design §1.68.

#### Phase 22k — completing the honest all-`k` Theorem 5.5 (Case III, spine) + Thm 5.6 `d=3` (KT §5.2, §6.1–6.4) — ✓ Complete

**✓ Complete** (closed 2026-06-16; `notes/Phase22k.md`). Completed the
honest all-`k` Theorem 5.5 (the 22i→22j→22k arc) and pushed through to
Theorem 5.6 at `d = 3`. The three remaining 22h carries (`h622`, `h65`,
`hsplit`) were discharged (Case-III rewire deriving the nested rank bound
from the all-`k` IH; the KT Lemma-6.5 vertex-removal arm via Claim 6.6 +
a vacuity argument forcing `def = 0`; the no-rigid-subgraph branch wired
through Case III), leaving a zero-carry spine `theorem_55_all_k` + its
`d = 3` instance, both green. Theorem 5.6 at `d = 3`
(`rankHypothesis_of_theorem_55_d3`) then lifts to arbitrary deficiency
(strip to a minimal `k`-dof subgraph, realize, re-add edges), completing
the analytic half of KT Prop 1.1 (`rigidityMatrix_prop11`) at `d = 3`.
Unblocks Phase 23. Map → `notes/Phase22k.md`.

#### Phase 22l — ScrewSpace carrier opacity: the d=3 API + migration — ✓ Complete

**✓ Complete** (opened + closed 2026-06-16; `notes/Phase22l.md`). A
**structural-edit refactor** (no new math, no blueprint change)
addressing the build-time cost behind the surviving `maxHeartbeats`
overrides: `ScrewSpace k` was a reducible `abbrev` for `↥(⋀^k ℝ^(k+2))`,
so every defeq / `simp` / `Module.Dual` motive re-unfolded the heavy
exterior-power expression. It is now an **opaque `def`** with a
`mk`/`val`/`≃ₗ` API; the `d = 3` tree was migrated onto it bottom-up and
the flip landed in one mechanical commit, dropping the molecular
`maxHeartbeats` count 3 → 1. Scope was `d = 3` only; the general-`d` API
+ "part 2" migration is deferred to the Phase-23 boundary. The math
frontier is unchanged. Recon/spike → `notes/ScrewSpaceCarrier-design.md`;
plan → `notes/Phase22l.md`.

#### Phase 23 — Case III general `d` (KT Lemma 6.13) → Thm 5.5 → Thm 5.6 → Conjecture 1.2 (§6.4.2, §5.2) — ✓ Complete

**✓ Complete** (opened 2026-06-17, closed 2026-07-02; sub-lettered
**23a–23h**, per-sub-phase work logs `notes/Phase23{a..h}.md`, recon archive
`notes/Phase23-design.md`). The conjecture's crux generalization: lifted the
`d = 3` Case III (Lemma 6.10) to general `d` (Lemma 6.13 — the length-`d`
chain `v₀…v_d`, eqs. 6.46–6.67), completed Theorems 5.5 and 5.6 at general
`d`, and **stated Conjecture 1.2 as a theorem**
(`PanelHingeFramework.molecular_conjecture`: a simple spanning graph on ≥ 2
bodies has an infinitesimally rigid genuine **body-hinge** realization iff it
has one as a **panel-hinge** framework; green + axiom-clean for
`6 ≤ bodyBarDim n`, i.e. `n ≥ 3`; weakened to `n ≥ 2` in place by Phase 40a, and to
≥ 1 body, with nondegenerate hinges asked at the edges only and nonparallel panels on its panel
side, by Phase 41b). Since Phase 41b, Theorem 5.6's conclusion
(`rankHypothesis_of_theorem_55_gen`, on ≥ 1 body) is a framework on `G` with KT's nonparallel
panels, so every hinge at an edge of `G` is nondegenerate (`F-122`, `F-128`; since phase 41a every
panel-hinge framework's selector gives each edge its ends); the form with a nondegenerate hinge at
every label, on ≥ 2 bodies, is `rankHypothesis_genuine_of_theorem_55_gen`. The work split along the recon's
carrier-grade fault line: **`CARRIER`** (23a, the mechanical `screwDim k`
spine lift), **`CHAIN`** (23b–23f — the general-`d` chain dispatch; after the
`±r`-block rank cert hit the *member-mapping wall* (source-verified intrinsic
to KT's moving-member row bookkeeping), 23e landed the KT-faithful
`fromBlocks A 0 C D` rank certificate and 23f the dispatch router),
**`ENTRY`** (23g — the KT Lemma 4.6 chain-or-cycle dichotomy + general
extractor, and the Lemma 5.4 cycle brick `cycle_realization`, Crapo–Whiteley
fully formalized), **`ASSEMBLY`** (23h — producer-site rewire, general-`d`
Thm 5.5/5.6, Conjecture 1.2). GAP 6 (KT's all-`k` nested IH (6.1)) was
assessed **discharged** at close — the spine's all-`k` IH *is* hypothesis
(6.1), and the eq.-(6.22) bound is derived from it
(`case_III_nested_rank_lower_all_k`). The `d = 3` line stayed fully green
throughout. Unblocks Phase 26 (Phases 24–25 don't gate on it). Detail →
`notes/Phase23h.md` + `notes/MolecularConjecture.md`.

### Phase 24 — The 3-D generic bar-joint rigidity matroid (KT Cor 5.7 prep) — ✓ Complete

**✓ Complete** (opened and closed 2026-07-06; `notes/Phase24.md`;
chapter `blueprint/src/chapter/bar-joint-3d.tex`, all eight nodes
green). The molecule application's substrate — the `r(·)` of KT
Corollary 5.7 (Jackson–Jordán 2008) — packaged in
`GenericRigidityMatroid.lean` by direct reuse of Phase 4's
`Framework V d` and Phase 8's `Matroid.ofFun` framing:
dimension-general statements, read at `d = 3` by Phase 26. A placement
is *generic for row independence* when every edge set row-independent
at some placement is row-independent at it; existence at every
dimension (`exists_isGenericPlacement`) is Phase 8's
linear-interpolation argument with definitional witnesses, the matroid
`genericRigidityMatroid V d` at such a placement is
placement-independent (with a dim-2 reconciliation against the
Phase-6/7 planar rigidity matroid), and `genericRank` is its
`Matroid.rk`, identified with the rigidity-row span dimension via
Phase 14's representation bridge. **Scope guard held:** the *linear*
matroid only — no combinatorial/Laman-3D characterization (open per KT
§7). Independent of Phase 25; Phase 26 gates on both (+ Phase 23).
Lemma map and decisions: `notes/Phase24.md`.

### Phase 25 — Projective duality + the molecule modelling equivalence (KT §1.2) — ✓ Complete

**✓ Complete** (opened and closed 2026-07-06; `notes/Phase25.md`;
forward-mode chapter `blueprint/src/chapter/molecule-modelling.tex`,
`sec:molecule-modelling`, all 12 nodes green). The geometric heart of
the molecule connection: the `ℝ³` chain *bar-joint of `G²` ↔ molecular
(hinge-concurrent body-hinge) of `G` ↔ panel-hinge of `G`*, delivered
at the **rank/motion-space level** (the realizability-iff shape cannot
feed Cor 5.7 without formalizing two further Jackson–Jordán papers).
Projective invariance (Crapo–Whiteley 1982 §3.6) landed as the
extensor-transport family with the polarity already in tree
(`Molecular/Molecule/{ProjectiveInvariance,Duality}.lean`); the
square-graph dictionary (Whiteley 1999 / Jackson–Jordán 2008) is a
screw-velocity-field linear iso between molecular motions of `G` and
bar-joint motions of `(G², c)` at order-≤4 general-position placements,
min degree ≥ 2 (`Molecule/{ScrewVelocity,Dictionary}.lean` +
`SquareGraph.lean` + `GeneralPositionPlacement.lean`); and the two
endpoint theorems Phase 26 consumes are the dictionary's finrank
equality (`molecular_finrank_motions_eq_square_ker`) and the
rank-carrying molecular realization
(`exists_molecular_rankHypothesis_generalPosition`, via a
general-position form of Theorem 5.6 and the pole bridge,
`Molecule/{GeneralPosition4,Theorem56,Modelling}.lean`). Lemma map and
decisions: `notes/Phase25.md`; recon verdicts + the Phase-26 contract:
`notes/Phase25-design.md`.

### Phase 26 — Corollary 5.7, the molecule-application capstone (KT §5.2, §1.2) — ✓ Complete

**✓ Complete** (opened and closed 2026-07-07; `notes/Phase26.md`; chapter
`blueprint/src/chapter/molecule-application.tex`, all five nodes green).
The last phase of the molecular-conjecture program: Katoh–Tanigawa
Corollary 5.7 — `r(G²) = 3|V| − 6 − def(G̃)` for a simple graph of
minimum degree ≥ 2, `r` the rank of the 3-D generic bar-joint rigidity
matroid — landed as `SimpleGraph.molecule_rank_formula`
(`Molecular/Molecule/Application.lean`), assembled arithmetically from
the two Phase-25 modelling links, Theorem 5.6 (Phase 23; `d = 3` from
Phase 22k), and the Phase-24 generic matroid, with no further
combinatorial input (Theorem 5.6's rank statement replaces the
deficiency induction and independent-cover bounds of Jackson–Jordán
2008, to whom the formula is attributed). Two complementary bounds
(`molecule_rank_lower_bound` / `molecule_rank_upper_bound`) over a
shadowing multigraph carrier `SimpleGraph.shadowGraph` (the F4 carrier
bridge with a padded label supply): an attainment (≥) leg through the
rank-carrying molecular realization + the square-graph dictionary run
forward, and an upper (≤) leg at a placement simultaneously generic and
in general position, run in reverse against the genericity-free
codimension bound `D + def(G̃) ≤ dim Z`. Lemma map and decisions:
`notes/Phase26.md`.

### Phase 27 — Crux-node blueprint exposition (post-program)

**✓ Complete** (opened and closed 2026-07-08; `notes/Phase27.md`). The first
post-program exposition phase: with the molecular-conjecture program
mathematically complete (phases 1–26, axiom-clean), this phase added *prose*,
not Lean, writing the fully detailed, followable blueprint accounts for the
crux nodes that had carried only their bare formalized statement, and took the
exposition ledger (`notes/BlueprintExposition.md`) to **zero genuinely-pending
entries**. It wrote the four unwritten Case-I cruxes in `case-i.tex` —
contraction simplicity (why vertex-relabelling alone breaks simplicity, so
Case I trifurcates), the two-body-set splice, matroid-union-vs-contraction
non-commutativity, and KT's single-hypothesis genericity-vs-general-position
bundling — plus the optional d=3 Case-III worked-case on-ramp in `case-iii.tex`
(a capstone node pinning the three-candidate dispatch as the accessible
instance of the general Lemma 6.13). Every target proof was already green;
gated by `blueprint/lint.sh` + `verify.sh`. Lemma checklist and decisions →
`notes/Phase27.md`.

### Phase 28 — Retroactive blueprint scan: exposition coverage + non-molecular readability (post-program)

**✓ Complete** (opened 2026-07-08, closed 2026-07-09; `notes/Phase28.md`). The
second post-program exposition phase, run cleanup-style in two workstreams,
changing no mathematical state (phases 1–26 remain complete and axiom-clean).
*Workstream 1 — exposition-coverage scan:* the retroactive complement to Phase
27's forward ledger, screening the never-scanned non-molecular phases 1–16
(Phase 5 Laman blocker flagged) plus the two un-ledgered molecular candidates
(22i, 23a) against the ledger's source-side inclusion criterion. Every candidate
screened **OUT** — each verified against the landed source, none a compressed
KT-math step not already exposited — so no new ledger entries and the 30-done
count is unchanged (no-entry judgments in `notes/BlueprintExposition.md`
*Retroactive coverage*). *Workstream 2 — non-molecular A–F readability sweep:*
the R1–R9 rewrite had applied the `AUTHORING.md` A–F conventions + terminology
dictionary to the molecular chapters only, so this swept all 15 non-molecular
chapters (sparsity through body-hinge, the R-task order B→E→C→D→A→F) plus an
`intro.tex` reader-guide pass to the same standard — prose only, each node's
pinned Lean strength and dependency edges preserved (with several
statement-fidelity improvements: corrected argument orders, a redundant-
hypothesis drop, two overclaim→Lean-strength narrowings). The
algorithmic-chapter principle-A carve-out was promoted to `AUTHORING.md`, the
`lint.sh` vocabulary gate hardened, and the end-to-end re-read disposed of five
deferred dep-graph/pin items. Chapter-by-chapter calibration and decisions →
`notes/Phase28.md`.

### Phase 29 — Synthesis & retrospective (post-program)

**✓ Complete** (opened and closed 2026-07-09; `notes/Phase29.md`). The first
codenamed phase off the post-program queue (**RETRO**) — prose/organization
only, no Lean, no mathematical state change (phases 1–26 remain complete +
axiom-clean). Three deliverables landed: (1) the **Formalization
Retrospective** — the wrong-turns methodology narrative (abandoned routes,
mis-factorings, over-quantified source lemmas, undischargeable premises,
process failures), delivered as the blueprint appendix chapter
`blueprint/src/chapter/retrospective.tex` ("Notes on the formalization",
wired in via `\appendix` after the last math chapter; ten episodes across
six sections, planned in `notes/FormalizationRetrospective.md`, integrated
into `intro.tex`'s reader path); (2) the **D1 design-doc compression** —
`notes/Phase22-realization-design.md` compressed by an anchor-preserving
body-shrink (8590 → 1939 lines, zero repoints), `notes/Phase23-design.md`
**frozen** as the live-cited technical archive (137 Lean doc-comment
anchors); (3) a **final holistic exposition-quality pass** — appendix
whole-unit coherence + print-render inspection, `intro.tex` reader-path
integration, and a post-W2 doc-set freshness sweep. The phase also
refreshed `formalization.yaml` (status drift at open; automation metadata
in W4). Work items + decisions → `notes/Phase29.md`.

### Phase 30 — Algebraic-independence relaxation (RELAX, post-program)

**Complete** (opened 2026-07-09, closed 2026-07-10; work log
`notes/Phase30.md`). The second codenamed phase off the post-program queue
and the one genuine *math* track there: can the molecular-conjecture proof
weaken or avoid its reliance on **algebraic independence** of the inductive
seed's panel coordinates (KT footnote 6)? Answer: **yes, entirely**. Two
compiler-witnessed recons (R1 at `d=3`, R2 at general `d` — both GO)
verified the product-route candidate from the planning input
`notes/AlgebraicIndependence.md` §2 (now frozen as the derivation record):
every seed algebraic-independence use reduces to non-root conditions of the
**same four base polynomial factors at every `d`**, so each composition can
choose its seed as a non-root of a finite product via the existing device
`MvPolynomial.exists_eval_ne_zero`. The user-sanctioned refactor then landed
as a green-at-every-commit structural-edit stage (slices (a)–(e)): the
`AlgebraicIndependent ℚ` fifth conjunct deleted from
`HasGenericFullRankRealization`, the three IH-seed-reuse compositions
reshaped to device-chosen seeds, the now-callerless alg-independence family
and its three mirror files deleted, and the then-unconsumed rationality
clauses across the `exists_rankPolynomial_*` family swept. Headline theorem
statements unchanged (axioms re-checked at close). Slice inventories +
decisions → `notes/Phase30.md`.

### Phase 31 — Proof-study round 1: simplifications + restructuring recon (PROSPECT, post-program)

**✓ Complete** (opened and closed 2026-07-10; work log
`notes/Phase31.md`; survey + adjudicated phase order:
`notes/Prospect.md`). The first phase of the PROSPECT proof-study
program: with the molecular conjecture a formal object, study the proof
for simplifications and generalizations (grouping 1 of the survey; four
bounded items plus one adjudicated follow-up slice, structural-edit
style). Landed: **S2** dropped the live-but-unconsumed rationality
conjunct from the two general-position producers (the one Phase-30
residual); **S3** turned out already formalized in Phase 20 — the slice
fixed the stale deferral remarks; **R1** (restructuring recon) returned
one GO — executed as the **R1-3 slice**, merging the `|V| = 3` triangle
base into the general-`m` Lemma-5.4 cycle brick
(`Graph.CycleData.ofCardThree` → `cycle_realization` at `m = 3`, the
triangle stack retained as worked-case exposition) — and NO-GOs
confirming the spine's case structure is source-shaped; the **G2 sizing
recon** refuted `Graph.exists_adjacent_degree_two_pair` at `D = 3`
(`K_{2,3}`), dropping the planar grouping from the queue. Headline
statements unchanged (axioms re-verified at close). Continuation
groupings → the queue below.

### Phase 32 — New-math round: Jacobs' conjecture + the degree-1 rank formula (PROSPECT, post-program)

**✓ Complete** (opened 2026-07-10, closed 2026-07-16; work log
`notes/Phase32.md`; planning input `notes/Prospect.md`, grouping 2 of
the adjudicated order). The PROSPECT continuation's new-mathematics
phase: two Jackson–Jordán 2008 corollaries on top of the landed
molecule rank formula (`SimpleGraph.molecule_rank_formula`, Phase 26),
consuming its *statement* and the Phase-24 generic-matroid surface.
Landed, in the forward-mode chapter `blueprint/src/chapter/jacobs.tex`
(all nodes green): **L1 — Jacobs' conjecture** (JJ 2008 Conjecture
5.1 / Thm 5.4, unconditional now that the rank formula is a theorem):
`G²` is independent in the 3-D generic rigidity matroid iff `G²` is
Laman in JJ's 3-D counting sense (`SimpleGraph.jacobs`), via their
Thm 5.3 counting bound (`SimpleGraph.laman_square_count`), the
min-degree-two case (`SimpleGraph.jacobs_min_degree_two`), and the
0-extension reduction (`sec:jacobs-zero-extension`, incl. the
clique-neighborhood rank form and the vertex-restriction transport);
**L2 — the degree-1 rank formula** (JJ 2008 Lemma 4.2; Franzblau 2000
for trees): `SimpleGraph.degree_one_rank_tree` (trees) and
`SimpleGraph.degree_one_rank` (connected non-trees, reduction to the
two-core `SimpleGraph.twoCore`), by fixed-carrier support-relative
strong induction. Axioms verified at close (headlines use only the
three standard axioms).

### Phase 33 — Field generality of the core Thm 5.5/5.6 chain (PROSPECT, post-program)

**✓ Complete** (opened 2026-07-16 recon-first, closed 2026-07-17; work
log `notes/Phase33.md`; planning input `notes/Prospect.md` grouping 3 —
the G1 entry plus the R1-5 spike sharpenings). The core KT
Theorem 5.5/5.6 chain and the molecular conjecture itself are now
stated and proved over **any infinite field, any characteristic**
(`[Field K] [Infinite K]`, threaded per-decl), with the
Extensor/Meet/rigidity-matrix foundations over any field; KT's
original theorems are the `K = ℝ` specialization, and the
field-general chain-level statement appears to be new (Whiteley 1988
proves the matroid-union layer over any infinite field — the
blueprint's *Field generality* preamble carries the claim). Ran as a
structural edit in 17 slices (`notes/Phase33.md` *Sweep slice plan*):
two compiler-witnessed chokepoint spikes (the Gram–Schmidt-backed meet
crux reproved metric-free via contragredient equivariance and folded
into `Molecular/Meet.lean`; the genericity engine rerouted off the
ordered-field Gram characterization onto the maximal-minor twin in
`Mathlib/LinearAlgebra/Matrix/Rank.lean`), then the mechanical ℝ→K
sweep over 26 files, capped by the three-motive flip
(`HasFullRankRealization`/`HasGenericFullRankRealization`/
`HasPanelRealization` took an explicit scalar-first `K`). Scope
excluded the molecule application layer (Phases 24–26; ℝ³-bound,
Prospect K4) — `Nonvacuity.lean` and `Molecule/` instantiate at
`K := ℝ`. Headline axioms re-verified at close.

### Phase 34 — Generic lift: "almost all realizations rigid" (PROSPECT, post-program)

**✓ Complete** (opened 2026-07-17 recon-first, closed 2026-07-18; work
log `notes/Phase34.md`; planning input `notes/Prospect.md`, grouping 4
— the queue's last). Upgraded the existence-of-realization statements —
Tay's body-bar theorem (Phase 15), the body-hinge Tay–Whiteley theorem
(Phase 16), and the molecular statement surface — to the generic
("almost all realizations") form via the Jackson–Jordán 2010
*coordinate* route, avoiding Whiteley 1988's variety-irreducibility
machinery (deferred since Phases 15/16). Genericity is the Phase-24
transfer form per parameter space, with a single abundance polynomial
as the formal "almost all" (the opening recon settled that the
Phase-30 product route substitutes for JJ's algebraic-independence
layer). Four layers, each a chapter extension of `generic-lift.tex`:
**M** — every generic bar-joint realization of `G²` in ℝ³ realizes the
molecule rank formula and is rigid when `5G` packs six spanning trees
(`SimpleGraph.molecule_generic_square_packing`); **P** — the
deficiency rank and rigidity iff at every generic panel-normal
assignment, over any infinite field (JJ Thm 7.2 sharpened);
**BB** — generic Tay over bar-endpoint choices at ℝ
(`isIndependent_and_isInfinitesimallyRigid_ofEndpoints_iff`); **BH** —
the capstone: every generic hinge-point realization is rigid iff
`(D-1)·G` packs `D` edge-disjoint spanning trees, over any infinite
field (JJ Thm 6.1 / Cor 6.3 in every-generic form,
`isInfinitesimallyRigidOn_ofHinge_isGenericHingePoints_iff_spanningTrees`).
As first stated, P's and BH's theorems said nothing about a graph that is
itself a minimal `k`-dof-graph (`F-207`). Phase 41b restated both over
`G`, on ≥ 1 body, with the formal KT Theorem 5.6's bound on the edge
labels instead, so they cover every simple graph, the simple minimal
ones included, and made P's rank formula a main result. Phase 41c then
extended BH's theorems to every multigraph, parallel edges and loops
allowed (`F-222`; P's stay for simple graphs), and Phase 41d dropped the
bound on the labels. Phase 41e stated BH's rank formula and iff at KT's own genericity, the
maximum rank over the hinge-point realizations, which every generic assignment has
(`isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees`, now the main result;
the generic form above stays beside it).
Headline axioms verified at close. This closed the PROSPECT queue.

### Phase 35 — Multigraph molecular conjecture in the hinge-coplanar model (COPLANAR, post-program)

**✓ Complete** (opened and closed 2026-07-18; work log
`notes/Phase35.md`). Recovered the **full multigraph strength** of KT
Conjecture 1.2 and Theorem 5.6 by stating the panel side in KT's own
hinge-coplanar (containment) panel model, retiring the PROSPECT K1
wall: `molecular_conjecture_multigraph` and
`theorem_55_6_multigraph{,_gen,_d3}` on the realization predicate
`HasCoplanarPanelRealization` (blueprint
`sec:molecular-coplanar-multigraph` in `panel-layer.tex`, all four
nodes green). The formalized `molecular_conjecture` is the simple-graph
case — its meet-model panel side forces parallel edges to share a
hinge, and the multigraph iff is **false** there
(`fmlnote:molecular-conjecture-multigraph`, retained as exposition);
the containment model expresses KT's coincident-panel freedom
(Lemma 5.3), and the KT-faithful encoding already existed in-tree (the
M2 `HasPanelRealization` motive), so the phase was additive: the
opening recon (R0–R3) returned GO with an empty gap map and the route
landed in three build slices. Loops are admitted (a disclosed
strengthening over KT's loopless convention,
`rem:coplanar-conventions`); a 2026-07-18 addendum dropped the
`≥ 2`-body hypothesis from all four statements (single-body branch via a
constant normal + `exists_extensor_in_two_panels_grade`), so they now
match KT Conjecture 1.2 with no body-count bound
(`rem:coplanar-single-body`).

### Phase 36 — Proof automation: `grind` adoption + tactic-smell sweep (AUTOMATE, post-program)

**✓ Complete** (opened 2026-07-21 recon-first, closed 2026-07-22; work
log `notes/Phase36.md`). A proof-engineering phase, **internals-only**:
no new mathematics, every headline statement and its axiom profile
unchanged (all 17 re-verified at the three standard axioms at close).
Inserted ahead of the queued PIN phase at the user's initiative. A
top-rung recon settled the `grind`-adoption policy: the global
`@[grind]`/`@[grind =]` annotation set resolves to **∅** — a measured
no-op under the project's `grind only` idiom, which ignores ambient tags
(`TACTICS-GOLF.md` §1; `DESIGN.md` *Predicates are `def`s*), so the
explicit `grind only [Def]` unfold-hint stays the idiom — and no custom
tactic cleared the built-ins-first bar. The remaining work was a strict
build-neutral-gated *deterministic-smell* sweep across the non-fragile
files (combinatorial-core, Jacobs, BodyBar, matroid/pebble): **66
`rw→simp only` / `unfold→grind only` collapses** landed, each per-file
4-run-median build-neutral and warning-clean, with three defeq-fragility
shapes caught and reverted cleanly (catalogued in `TACTICS-GOLF.md` §7).
The `Mathlib/` mirror files were left untouched by policy (they are the
proposed upstream form) and the `Molecular/` fragility zone was deferred
to the **AUTOMATE-Z** phase (now open as Phase 37, §37 below). Full
mandate, per-slice results, and
the fragility catalog → `notes/Phase36.md`.

### Phase 37 — `Molecular/` fragility-zone tactic sweep (AUTOMATE-Z, post-program)

**✓ Complete** (opened and closed 2026-07-22; work log `notes/Phase37.md`).
The deferred slice 6 of Phase 36, spun off as its own phase at the user's
initiative and inserted ahead of the queued PIN phase (PIN stays queued,
next-after-37). A proof-engineering phase, **internals-only**: no new
mathematics, every headline statement and its axiom profile unchanged (all
17 re-verified at the three standard axioms at close). It swept the
defeq-fragile zone the AUTOMATE build-neutral sweep deliberately left
untouched — `Molecular/`'s `AlgebraicInduction/` (incl. `CaseIII/` +
`Theorem55.lean`), `RigidityMatrix/`, and the ScrewSpace-carrier-touching
files (~381 four-plus-arg `rw` chains + ~114 `change`/`show` sites across 28
files) — as a six-slice, file-cluster sweep with no opening recon (the
automation policy was already settled in AUTOMATE). The zone opened **Default
NO-GO** under strict build-neutrality (the carrier is an opaque `def`, Phase
22l), but that prior was **overturned to GO** at the Z1–Z2 pivot and held
through Z6: the complete sweep landed **103 build-neutral `rw→simp only`
collapses (17 reverted)**, the defeq wall confined to chains touching a *raw*
carrier-coercion site — not the carrier-cluster files, and not
carrier-adjacent chains routed through **packaged** API (which collapse). The
deliverable is that measured per-slice verdict, plus six collapse predictors /
fragility shapes folded into `TACTICS-GOLF.md` §7. Full slice plan, per-file
inventory, and the per-slice opus-minimum gate → `notes/Phase37.md`.

### Phase 38 — Long-proof de-duplication / missing-abstraction extraction (FACTOR, post-program)

**✓ Complete** (opened and closed 2026-07-23; work log `notes/Phase38.md`).
Opened ahead of the queued PIN phase at the user's initiative (PIN now
next-after-38), following how AUTOMATE / AUTOMATE-Z (§§36–37) were spun off.
A proof-engineering phase, **internals-only** (no new mathematics; all 17
headline theorems' `#print axioms` re-verified unchanged at the standard three
at close) but — unlike the build-neutral AUTOMATE sweeps — one that *adds*
shared helper lemmas and unifies duplicate proofs. Motivated by a 4-way
parallel read of the 10 longest proofs (~3,600 lines) finding their length
structural, not tactical (the tactic sweeps could not reach it): the dominant
waste was **near-duplicate proofs that should be one parameterized lemma**.
Across 9 build slices it extracted the shared engines/glue — `cutEdge_finrank_assemble`
(renamed `finrank_span_rigidityRows_cutEdge_eq` by `40-simplify` task 10o, `919486d3`),
`splitOff_reroute_packing`, `exists_directedWalk_of_isCyclicWalk_isLink`, the
orientation-agnostic `ofNormals_panelRow_eq_hingeRow_of_ends_or_swap`, two
upstream-eligible `MvPolynomial`/`Set.ncard` mirrors, `IsKDof`/`IsMinimalKDof`
accessors, and a top-level `Framework`/`rigidityRow` glue pair — for a **net
−365 Lean lines** (the 931-line `case_II_realization_all_k` fell to ~803),
every `\lean{...}` pin preserved via the thin-wrapper discipline. Two disciplined
non-actions were themselves findings: named `simp` sets were declined as
against the project's pin-the-set idiom (recorded in `DESIGN.md`), and the
diffuse ℤ↔ℕ rank-cast pattern had no clean single abstraction. Slice-by-slice
detail, per-pattern verdicts, and hand-off → `notes/Phase38.md`.

### Phase 39 — Pencil realizations (PENCIL, post-program)

**✓ Complete — as a reduction** (opened 2026-07-23 recon-first, closed 2026-09-25; work log
`notes/Phase39.md`; planning input `notes/pencil/scope.md`, user-queued 2026-07-23). A
**new-mathematics** phase on the KT template: the formalized theorem says the generic body-hinge
rank in `ℝ³` is achieved on the *panel* stratum — each body's hinges coplanar
(`molecular_conjecture`, Phases 17–26; multigraph strength, Phase 35) — and, by projective duality
(Phase 25), on the *molecular* stratum — each body's hinges concurrent. PENCIL asks about the
**intersection stratum**: each body's hinges both concurrent *and* coplanar, a **pencil** of lines
through a point in a plane (in the `G²` molecular reading, every atom's bond-star coplanar —
sp²-planar molecules). Does a realization generic in that stratum still achieve the generic (Tay
tree-packing) rank? The trivial direction (pencil ⇒ panel per body) is immediate; the content is
the lower bound. No literature result was found (2026-07-23; Jordán 2016 and the KT paper are
silent) — apparently new mathematics, so the phase ran recon-first with a grounded refutation
admitted as a legitimate close. **What landed** (`Molecular/Molecule/Pencil/`,
`blueprint/src/chapter/pencil.tex`, every node green): the statement layer and the stratum's
projective self-duality (W0); the KT Lemma-5.3/5.4 base cases and the two-pencil extension
biconditional `exists_extensor_two_pencils_iff` (W1–W2); the minimality-free reduction on KT
Theorem 4.9's template with the loop, base and cut-edge arms, the cut arm by a projective
repositioning (W3); the in-stratum genericity device, the conditioned-pair motive `PencilClaims`
(bare; adjacent-distinct under simplicity; generic under simplicity plus
nondegeneracy-feasibility) and its assembly `pencilPair_of_arms` carrying two kernels
(W5; it still takes the two, as its contraction and split hypotheses; `40-simplify` task 10g,
`f8c6b0d4`, restated it over every nonempty multigraph); the girth /
degree-two-chain normal form and item 6's deficiency laws (the vertex 2-cut law and the gluing
identity, `TwoCut.lean`; both deleted by `40-simplify`, tasks 10i (`1e7d78a9`) and 10b
(`c48d323e`)); and the non-simple bare case (W4-A, KT Lemma 6.2 without
minimality). **The phase closes on the reduction:** the headline `pencil_realization_theorem_of_X0`
(`Pencil/X0.lean`) proves `PencilClaims K 3 G` for every spanning multigraph over any infinite field
from two statements about the main component `X₀` of the pencil configuration space — `X0Dist`
(every simple two-edge-connected multigraph has an adjacent-distinct pencil realization) and
`X0Gen` (a generic one when nondegeneracy-feasible) — which **Phase 40** (§40) discharged, proving
the pencil realization theorem outright. Between 2026-08-05 and 09-13 the phase
ran a docs+scripts-only research arc on the two kernels (127 directions under a coordinator loop,
retired 2026-09-15 for attack tracks under `HARNESS.md`; standing result: kernel (K) not closer);
its corpus is `notes/pencil/` (manual `notes/pencil/CLAUDE.md`, record `notes/pencil/structure.md`),
its design record the frozen `notes/Phase39-design.md`, and the ⋮ Status rows above are its two doc
rounds. The kernels, the smark attack and the W4 split/contract line were held as Phase 40's
fallback and retired at its close (PI, 2026-09-29; `notes/Phase40-design.md` §6); the deferred
items (A6, the hub-normalization factoring, the D5 blueprint debt, two pending exposition entries)
went to its §7. Hand-off → `notes/Phase39.md`.

### Phase 40 — The `X₀` formalization of the pencil realization theorem (PENCIL-X0, post-program; sub-lettered 40a–40p) — ✓ Complete

**✓ Complete** (opened 2026-09-25 at the user's initiative, ahead of the queue; closed 2026-09-29;
sixteen sub-phases, work logs `notes/Phase40{a..p}.md`, plan and proof map
`notes/Phase40-design.md`). It formalized §(K-main)'s proof that the main component of the pencil
configuration space attains the generic rank, discharged the two statements Phase 39's headline
carries (`X0Dist`, `X0Gen`, as the theorems `x0Dist`, `x0Gen`), and so **proved the pencil realization theorem outright over every infinite
field**: `pencil_realization_theorem` (every spanning multigraph, `pencil_realization_theorem_of_X0 x0Dist x0Gen`) and
the stronger `pencilClaims_of_nonempty` (every multigraph with at least one body), in
`Molecule/Pencil/Lifted/Statements.lean`, with the new chapter `main-component.tex`. The
layers, by stable code: **SPINE2** (40a) weakened the landed Theorem 5.5/5.6 chain, the generic-lift
rank theorems and the molecular conjecture in place from `n ≥ 3` to `n ≥ 2`, so the planar case,
Jackson–Jordán's pin-collinear theorem (*Discrete Comput. Geom.* **40**(2) (2008) 258–278), is proved
over every infinite field; **CARRIER** (40b) built planar pictures, the lifting space `L(q)` and the
one-witness principle, with a fibre-intersection lemma standing in for the irreducibility of `X₀`;
**FLAT** (40c) the flat rank `6|V| − 3 − dim L(q)`; **BRIDGE** (40d) Jackson–Jordán's equality
`dim L(q) = 3 + def₂` at the general picture, from the planar rank theorem; **STEPS** (40e–40k) the
cut, bridge, ear, split-off and contraction steps; **COVERAGE** (40l–40m) the one-step interface,
the partition estimates, Theorem S and the covering theorem; **MOTIVES** (40n–40p) the two
statements and both headlines. Formalization found new mathematics three times, each second-read
before it was built on: a re-proof of the `k = 3, 4` ear steps by suppressing and re-inserting a
body (SHORT), a re-proof of the two-body ear at non-adjacent ends without the orbit dimension count
(ORBIT), and **route B**:
the planned fibre route to `X0Gen` fails at two hubs with three common neighbours (`K_{2,3}` the
smallest), so the generic statement is proved inside the pencil reduction's own induction
((MC-183)–(MC-193)). Shorter proofs than the informal ones (COVERAGE's partition estimates and
θ-graphs, the good ear) are recorded in the blueprint proofs. At the close the PI **retired** the
held fallback, all of the design doc's §6: the kernels (K-res)/`kres`, (K-c) and (K-bare-c) with (α), smark's O7e
programme, gr10's Part B and Phase 39's four held checklist items; their landed Lean was retired
by cleanup round 4 (`40-simplify`) at the PI's Stop-2 sanction (2026-10-04,
`notes/pencil/adjudications.md`). The tracked cleanup-round items
carried past the close are indexed in the design doc's §7. Headline axioms (the nineteen
`formalization.yaml` main results) re-verified at the close. Detail → `notes/Phase40p.md` +
`notes/Phase40-design.md`.

### Phase 41 — The panel-hinge carrier and its graph (RECONCILE-FORMAL, post-program; sub-lettered 41a–41e) — ✓ Complete

**✓ Complete** (opened 2026-10-24 with the PI, closed 2026-10-29; five sub-phases, work logs
`notes/Phase41{a..e}.md`; plan, recons and the PI's decisions, §1–§1k verbatim,
`notes/Phase41-design.md`). The attended phase of the RECONCILE program (`notes/Reconcile.md` §3),
acting on PROSE's findings; its close closed the program. By stable code: **CARRIER** (41a) made
the link condition a field of `PanelHingeFramework`, `isLink_ends`, so the pair of bodies each
edge records is its own ends, and a mis-linked framework, which had met KT Theorem 5.6's main
result with all its normals zero, cannot be built (S2); the API came first and the switch, 123
declarations in 27 files, in one commit, after a build-time detour the PI scheduled that converted
the project to Lean's module system (`notes/PERFORMANCE.md`). **RESTATE** (41b) restated the main
results on that carrier: KT Theorems 5.5 and 5.6 conclude KT's nonparallel panels for simple
graphs, the molecular conjecture holds from one body with a nondegenerate hinge at each edge, and
the generic panel and body-hinge theorems, vacuous at every minimal `k`-dof-graph while their
`hends` and fresh-label supply contradicted each other (S1), hold at every generic realization of
every simple graph on one body or more, the panel rank formula a twentieth main result.
**MULTIGRAPH** (41c) proved M1, Jackson–Jordán 2010's Theorem 6.1 in generic form, for every
multigraph, parallel edges and loops allowed, and KT Proposition 2.3 as KT state it. **RELABEL**
(41d) dropped the bound on the edge labels from the six main results that carried it, by a
transport at the boundary that leaves the induction untouched. **UNSTATED** (41e) gave a
declaration and a blueprint pin to each claim no declaration stated: PROSE's S3, S16, S19,
S22–S25 and S31, G5's three (the pebble game's blocking witness, the degree of freedom and
genericity of a body-hinge framework, the Plücker expansion) and `F-061`'s forest lemma. With
them, KT Theorem 4.9's reduction principle dropped its label supply, so that its sequence form
assumes nothing of the labels, and, at the PI's decision (§1k), KT Proposition 2.3 and M1 hold at
KT's own genericity, the maximum rank over the hinge-point realizations: M1's row is now
`isInfinitesimallyRigidOn_ofHinge_isMaxRankHingePoints_iff_spanningTrees`, the generic form kept
beside it (§34). Every main result has a non-vacuity witness (`Nonvacuity.lean`), and the findings
ledger `notes/Prose-findings.md` closed with every entry `done` or `left`. Headline axioms (the
twenty `formalization.yaml` main results) re-verified at every sub-phase's close, the three
standard ones. The loop stopped for the PI's push; PENCIL-D (queued 2026-10-29, ahead of ORIGAMI)
opened next, with the PI, as Phase 42 (§42). Detail →
`notes/Phase41a.md` to `notes/Phase41e.md` + `notes/Phase41-design.md`.

### Phase 42 — The pencil realization theorem in every dimension (PENCIL-D, post-program; sub-lettered 42a–42m) — ✓ Complete

**✓ Complete** (opened 2026-10-29 with the PI, closed 2026-11-05; thirteen sub-phases, work logs
`notes/Phase42{a..m}.md`; plan, the PI's decisions (§1, verbatim) and the layers
`notes/Phase42-design.md`; evidence `notes/Strata.md`). In `Pᵈ` the hinges at each body form a
pencil when they contain a common `(d−3)`-flat and lie in a hyperplane, the bottom of the `2(d−1)`
per-body flag conditions, so a theorem there implies every one of them, Katoh–Tanigawa's all-`d`
panel theorem (KT Theorem 5.6) among them. `d = 2` (Jackson–Jordán's pin-collinear theorem) and
`d = 3` (Phase 40) were formalized; the phase **proved the pencil realization theorem in every
dimension `d ≥ 3` over every infinite field**, apparently new mathematics (no literature result was
found), first on paper and then in Lean: `Graph.graded_pencil_claims`
(`Pencil/EveryDimension/Generic.lean`, `cor:pencil-claims`) gives every multigraph with a body a
pencil realization at the deficiency rank in dimension `d`, an adjacent-distinct one when it is
simple, and a generic one when it is simple and nondegeneracy-feasible, Phase 40's three conjuncts
at `d = 3`. By stable code: **PD-RECON** (42a) found most of Phase 40's induction and Phase 39's
reduction dimension-general, the steps that break doing so because two bodies' planes need not share
a line in `Pᵈ`; the PI took the route, Phase 40's induction run once with `d − 2` heights and a
lower dimension's embedding as its base row, and the attack track SHORT-CORE proved its one new
step, the short ears with few interior bodies, by hand at `d = 4`
(`notes/attacks/short-core/state.md`). Beside it **PD-STATE** (42b) stated pencil realizations in
dimension `d` in the chapter `pencil-d.tex`, each body's plane as data (the PI's reading), and
**PD-STABLE** (42c) embedded a lower dimension, so Phase 40 gives every `d` at `def_3 ≤ 3` (Tier 0,
widened by the PI from `def_3 ≤ 1`). **PD-ALL** (42d), at the PI's word, wrote the proof at every
`d`, all three conjuncts, as red nodes, from one central session over the research tracks CERT and
NONDEG and the Lean of COUNT, checked by two fresh reads. Formalizing it took five layers, each
opened at the PI's word: **PD-CARRIER** (42e) the setting and the flat rank; **PD-STEPS** (42f–42i)
the cut-vertex, bridge, contraction, cycle and ear steps, two steps the coverage does not use cut at
the PI's word; **PD-COVERAGE** (42j) the coverage and its distinct statement in every dimension
(`Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade`, which subsumes Tier 0); **PD-REDUCTION** (42k) Phase 39's
reduction, the headline's first two conjuncts (`Graph.graded_pencil_realization_theorem`); and
**PD-HEAD** (42l–42m) nondegenerate realizations in every dimension, lifts of the `P³` ones, the
generic theorem by an induction on the bodies (`hasGradedNondegPencilRealization_of_simple`) and
the headline. All 99 nodes of `pencil-d.tex` are green, each pin at least as strong as its node,
save that the two-body case of `lem:pencil-lift-small` assumes a nonempty body type, a carrier
artifact with no body (ambient; reported to the PI as an encoding). Every Lean proof that departs
from the chapter's is a row of the ledger in `notes/Cleanup42.md`, CLEANUP-42's input: 34 rows, 6
aligned at the PI's word (the chapter now follows its Lean), 1 judged no departure, 27 open. At the
PI's choice the headline is the phase's one `formalization.yaml` main result, its description naming
the route, with a non-vacuity witness at the star `K₁,₃` in dimension four; the twenty earlier main
results' axioms are unchanged and the new one's are the three standard ones. Of the three tiers,
Tier 0 (42c) and Tier 2, every `d`, are formalized, which subsumes Tier 1's `P⁴` theorem. Next:
CLEANUP-42, opened 2026-11-05 at the PI's word ahead of ORIGAMI: round 1, the route audit
(`notes/Phase42-cleanup.md`), closed; round 2, the chapter to the Lean (`notes/Phase42-align.md`),
closed; round 4, the folds, the witnesses and the docstrings (`notes/Phase42-fold.md`), closed the
same day, and CLEANUP-42 with it; then HOMES, a cleanup round of Phase 42's deferred lemma homes
and the friction log (`notes/Phase42-homes.md`), closed the same day; then ARREARS, a cleanup round
of what HOMES left (`notes/Phase42-arrears.md`), closed 2026-11-06; then PENCIL-NATURAL, a
simpler pencil proof, opened with the PI on 2026-11-07 as Phase 43 and closed 2026-11-08 (§43); then
PENCIL-SCENES, opened with the PI on 2026-11-12 as Phase 44 and closed 2026-11-13 (§44); then
ORIGAMI, with the PI
(*Queued post-program phases*). Detail →
`notes/Phase42a.md` to `notes/Phase42m.md` + `notes/Phase42-design.md`.

### Phase 43 — A simpler pencil proof (PENCIL-NATURAL, post-program; sub-lettered 43a–43d) — ✓ Complete

**✓ Complete** (opened 2026-11-07 with the PI, closed 2026-11-08; four sub-phases, work logs
`notes/Phase43{a..d}.md`; plan, the PI's decisions (§1, verbatim) and the layers
`notes/Phase43-design.md`; recon record `notes/PencilNatural.md`). The pencil realization theorem's
proof had two or three inductions, depending on the dimension, and 13 cases at `d = 3`; the PI asked
whether it could be made simpler or its cases more natural before its intuition went into the
blueprint. A read-only recon (three parallel tracks) found that the `d = 3` generic conjunct follows
from the every-dimension lift, so that the proof can take one shape in every dimension (A the
reduction, B the main-component induction, C the lift), and that two of the four short-chain cases
at `d = 3` are redundant; it ruled out a single gluing lemma, a monotone measure and merging B with
C. By stable code, each layer opened at the PI's word: **READS** (43a) confirmed both findings and
the flatness reading by three fresh reads, and banked the recon's probes. **LIFT3** (43b) made the
`d = 3` theorem the case `d = 3` of the theorem in every dimension
(`Graph.graded_pencil_claims`): the generic conjunct by the lift, the reduction's cases
proved once, for every `d`, and one remark keeping the old `d = 3` route. **NORMAL** and **SPRIME**
(43c, one sub-phase at the PI's word) restated the reduction on five structural cases
(`Graph.pencil_reduction`: a loop, at most two bodies, a cut edge, parallel edges, and a simple
two-edge-connected multigraph, which takes no induction hypothesis), moved the minimum-degree lemma
to a new appendix of further results, and stated Theorem S′ at `d = 3`
(`Graph.SimpleConnectedTwoLeDegree.exists_additiveCore`, its proof citing the maximal-rigid-core lemma, at the PI's
word), so that the open ear with two interior bodies whose ends may be adjacent and the split-off
step left the `d = 3` coverage. **EXPO** (43d) wrote the road map of the proof in the manner of KT
§1.1 (`sec:pencil-roadmap`, opening `pencil.tex`: the three parts, KT's Cases I–III and Lemmas
4.5–4.6 against them, why each split is forced, and the recon's intuitions as corrected) and an
unpinned remark that a planar-rigid set lies in one plane over a main picture
(`rem:pencil-planar-rigid-one-panel`), which says why the generic conjunct leaves the main component; at the
PI's word it removed the two `d = 3` main-component statements, off every route since LIFT3
(`X0Dist`, `X0Gen`, `x0Dist`, `x0Gen`, `Pencil/X0.lean`), and folded the duplicate attaining theorem
into the coverage; the three chapters' introductions point at the road map. Across the phase 121
declarations went and 2 came (59 Lean files, +728 / −7,657 lines, eight files whole), and 32
dep-graph nodes went (15, 13 and 4 by sub-phase) and none came. No main result's statement changed:
the 21 `formalization.yaml` main results' statements read as at the open, and their axioms are the
standard three, byte-identical to 43c's close run. Next: PENCIL-SCENES, opened 2026-11-12 as
Phase 44 and closed 2026-11-13 (§44), then ORIGAMI's open, with the PI. Detail → `notes/Phase43a.md` to `notes/Phase43d.md` +
`notes/Phase43-design.md`.

### Phase 44 — The pencil proof against its sources (PENCIL-SCENES, post-program)

**✓ Complete** (opened 2026-11-12 with the PI, closed 2026-11-13; work log `notes/Phase44.md`;
plan, the PI's words and the recon record `notes/PencilScenes.md`, reports in
`notes/pencil-scenes/`). The carrier of the pencil proof is classical, and the three pencil
chapters cited its sources only in part: the read-only recons (2026-11-09 to 2026-11-11) found
Whiteley 1982, 1984 and 1989 cited nowhere. The phase rewrote the exposition, in ten slices, with
no main result's statement changed. The lifting space is now presented as the space of scenes
over a plane picture of an incidence structure, here the closed neighbourhoods of the graph
(Whiteley 1984, Sugihara 1984); the plane framework as Whiteley's reduced plate framework, by his
correspondence between scenes and the motions of frameworks; the dimension of the lifting space
at a general picture (formerly "Jackson and Jordán's equality") as following, over the reals,
from Jackson and Jordán's 2006 report through that correspondence, and also from Whiteley 1989's
count, by a derivation not found stated (one step is Berg and Jordán's, 2003); and Part C's lifts
as Whiteley 1984's scenes in 4-space, to which the correspondence does not extend. `pencil.tex`
cites the flat pencil (Crapo and Whiteley 1982) and the polarity (Tay and Whiteley 1984), and
sets the self-duality of pencil realizations, not found stated, beside Whiteley's self-polar
sheetworks (1987). Added: a remark setting the scenes of the closed neighbourhoods beside the
Maxwell–Cremona correspondence (they give a motion of the bar framework on the graph, not a
stress), a worked example at a theta graph, and the polar reading's section by `z = 0`. The road
map says what is classical and what is new as far as we have found (the class of pencil
realizations, the theorem, the three parts' inductions, several heights read as a hinge framework
with a rank), on a framing the PI approved, and the three introductions point at it. In the Lean,
at the PI's word: the flat split (Whiteley 1984 §5.1 at `d = 3`, for the motions normal to the
plane) is proved in every dimension and the `d = 3` flat rank follows from the every-dimension
one, its `d = 3` motion count retired; Part C's `liftSpace` is `baseLiftSpace`; and the
docstrings cite their sources. Fourteen bibliography entries came; two remarks and an example
joined `main-component.tex`, and no node went. The 21 `formalization.yaml` main results'
statements read as at the open, and their axioms are the standard three, byte-identical to Phase
43's close run. The recons also found no prior work on the class of pencil realizations and that
the sources do not shorten the route. Left for a later round: the `x0` in names and labels, the
six duplications between `Lifted/` and `EveryDimension/` (`notes/pencil-scenes/simplify-ii.md`),
and a general scene space, which is ORIGAMI's opening recon's to decide. Next: PENCIL-READ,
opened 2026-11-15 as Phase 45 (§45), then ORIGAMI's open, with the PI. Detail →
`notes/Phase44.md` + `notes/PencilScenes.md`.

### Phase 45 — The pencil proof made readable (PENCIL-READ, post-program; sub-lettered, 45a to 45c closed, 45d open)

**◐ In progress** (opened 2026-11-15 with the PI; plan, the PI's decisions (§1, verbatim) and the
layers `notes/Phase45-design.md`; work logs `notes/Phase45a.md` to `notes/Phase45d.md`). After Phase 44 the PI read
the three pencil chapters and found them still difficult to follow, short of the goal that a
mathematician working in rigidity theory can understand them, and asked for a phase to make them
clear, with large rewrites allowed. The coordinator's read at the open put the trouble in the
structure, not the sentences: the theorem is not stated plainly at the start, the road map precedes
every definition, the chapters follow the order of the formalization so that each idea appears
twice, there is no figure, statements are in the formalization's language, and side material sits
in the main line (design doc §2). The PI's four decisions: a new chapter in the manner of a paper
and then the three chapters rebuilt against it, in sequence; dimension three carries the story,
with one section on what changes in dimension `d`; blueprint nodes may be merged, moved, restated
or dropped and Lean declarations renamed, with every simplification found reported to the PI; and
the reader is a rigidity theorist who has not studied Katoh and Tanigawa's proof or the earlier
chapters. No main result's statement changes, and no Lean proof on the phase's own initiative. By
stable code: **PAPER** (45a, closed 2026-11-18) wrote the new chapter, which replaced the road map
`sec:pencil-roadmap`: the theorem in plain words, preliminaries, examples with figures, lifting
pictures, the proof in dimension three with its main steps argued and the rest sketched, every
dimension, and a guide to the details. The rebuild of `pencil.tex`, `main-component.tex` and
`pencil-d.tex` against it is split in three: **GROUNDWORK** (45b, closed 2026-11-18) was its
mechanical part; **MERGE** (45c, closed 2026-11-18) made the Lean changes the PI approved at 45b's
close; and **RESTRUCTURE** (45d, open) rebuilds the three chapters as six, in the new chapter's
order, each result once. The result is tested by cold reads: fresh readers given the rendered text and the
reader's brief only, at the open as a baseline, during the writing and at each layer's close
(design doc §4). **45a, closed 2026-11-18.** The new chapter is
`blueprint/src/chapter/pencil-theorem.tex`, in nine sections: the theorem in three plain claims,
moved there from `pencil.tex`; preliminaries; examples; lifting pictures; the reduction of the
first two claims to simple two-edge-connected graphs; the induction on lifted pictures; the third
claim's own induction; every dimension; and what is classical and new, with a guide to the later
chapters and a dictionary of their terms. It has eleven figures. Five cold reads are banked in
`notes/pencil-read/`; the two at the close found nothing false. At the close, a stop, the PI
settled the readers' structural points item by item: the proof under the theorem is a pointer,
each restated statement names its source in its title, the comparison with Katoh and Tanigawa's
cases is told once, the chapter argues with points throughout and says up front that the
formalization uses panels, and the chapter says where the question came from (design doc §1 and
§5.17). **45b, opened and closed 2026-11-18**, did what needed no decision of the PI: the coined names
out of the Lean and the blueprint's labels, by a table the PI approved (`X0Attains` became
`HasLiftedRank`, `IsX0Graph` became `SimpleConnectedTwoLeDegree`; design doc §8.2), with no proof
changed; the changes the PI agreed at 45a's close (two rank facts stated in general, a shorter
proof of one deficiency bound, a node and a Lean proof that lifted pictures lose nothing, three
corrections to the chapters); and a read-only inventory of the three chapters, banked in
`notes/pencil-read/rebuild/`: the two long sections of `pencil-d.tex` read whole with no error
found, the duplication leads verified or refuted and priced, and a table of all 262 environments,
each with its counterpart in the other dimension, its users and a proposed fate. At its close, a
stop, the PI settled the rest of the rebuild in ten decisions (design doc §1, verbatim, and §9):
a result in dimension three that its every-dimension form covers is told once, as that form's
case, and where a compiled derivation exists the Lean follows; the chain step with three interior
bodies becomes one argument for dimensions three to six, and its proof by the pairing of lines
goes; formalization plumbing leaves the blueprint; the lemmas about partitions move to the
deficiency chapter; Lean left with neither a caller nor a node is deleted, the explicit polygons
in dimension three excepted; labels and file names are renamed once, by a table the PI approves,
at the end. **45c, MERGE, opened and closed 2026-11-18**, ran without the PI (design doc §9.2): the steps
and lemmas in dimension three that have a compiled derivation from their every-dimension forms
are now those derivations, the chain step with three interior bodies holds in dimensions three to
six, the contraction theorem no longer asks connectivity and degree two, and the Lean this left
with neither a caller nor a node is deleted: 48 declarations, 2,492 lines net. The blueprint
moved only as far as its checks required. **45d, RESTRUCTURE, opened 2026-11-18** with the PI
(design doc §9.3): five chapters in the order of the new chapter's sections, one per commit, the
old three shrinking to nothing; two stops, after the first rebuilt chapter and at the close; the
push of master held until the close, then released by the PI on 2026-12-21, with the old chapters
still beside the rebuilt ones. The first chapter, the reduction, is written
(`pencil-reduction.tex`). Item 14, which the PI added on 2026-11-24, is landed: two new results on
how large the pencil realizations are among the molecular frameworks, with no main result's
statement changed. Item 15, the thirteen one-sentence formalization notes of `pencil-d.tex`
rewritten as prose, is landed too, and so is item 16, which the PI added the same day: the
reduction's induction runs over loopless multigraphs, and the loops get their hinges once, at the
end, with no main result's statement changed. At the fifth round of the first stop (2026-12-02) the PI dropped one
lemma's unused second statement with its Lean, approved the two small Lean simplifications (S18,
S19), and asked that the Lean follow the text wherever the text has the simpler argument.
The step at parallel edges was restated and proved by motions the same day, in the Lean and the
text. At the sixth round, the same day, the PI pointed at sentences in which a mathematical object
acts ("a loop asks nothing of a motion"); the reduction chapter and the overview's subsection on
the reduction are reworded, the rule is in `blueprint/AUTHORING.md`, and the other chapters are
queued (item 20, and an open entry of `notes/FRICTION.md`). The PI signed off the reduction chapter the same day, as the
pattern for the other four. On 2026-12-03 the PI changed how those four are written and read: a
third, short stop after the realizations chapter; the three long chapters in several commits
each, an opening commit and then one to a group of subsections; and two reads of each chapter at
its completion, a cold reader's and one against the PI's six rounds. The work log's small items queued
before the chapters are done: the Lean file fold, the web's lettered lists, the incidence-lemma witness (not adopted), and
the moves of decision 4, which put the estimates on partitions in the deficiency chapter (one
lemma, on screw spaces, waits for a home). The second chapter, pencil realizations, landed
2026-12-03 (`pencil-realizations.tex`): the definitions of the theorem in every dimension with
their forms in dimension three, the polarity, the hinges an edge can have, and nondegenerate
realizations; it is the first chapter written from the pattern with no round of the PI's. Its
two reads and an audit of its statements against the Lean were merged the same day
(`notes/pencil-read/realizations.md`): a table sets out how
each definition in every dimension compares with the theorem's in dimension three; one false
sentence of a remark is corrected, and three places where the text disagreed with the
formalization; one Lean declaration that the merge had left unpinned is pinned again; and eight
questions on its nodes and terms wait for the PI. The reduction chapter's two reads were merged the
same day (`notes/pencil-read/reduction.md`): as the PI had signed that chapter off, only ten
sentences and clauses changed, those that were false or inconsistent, within the chapter or with
the terms of the realizations chapter, and ten questions on its structure and wording wait for
the PI. The PI's short stop was held on 2026-12-08. Its answers, of which the text is written
and the Lean is begun: in
dimension three a pencil realization has one name, with its points as data; the mutual
incidence of adjacent bodies has a lemma of its own; the paragraph on dimension three follows
each proof; the closed neighbourhood has a symbol (these landed 2026-12-08 in the realizations
chapter, with a shorter proof that the polarity exchanges points and panels, and with three
of its passages moved, so that it ends on nondegenerate realizations); one Lean corollary
with no caller goes (deleted 2026-12-08),
the incidence lemma is adopted after all (landed 2026-12-08), and three shorter Lean proofs are
tried, each by a test the PI set; the lemma of `meet.tex` that equal nonzero extensors span the same
subspace is stated for any number of vectors, where it had two (landed 2026-12-08); and the
reduction chapter is revised where its two readers found it unclear (landed 2026-12-08: the
count at parallel edges is told as the overview tells it, each paragraph on dimension three
follows its proof, sizes are given in symbols, the terms of earlier chapters are explained, and
four rules from the stop are in `blueprint/AUTHORING.md`). An audit
of the rewritten realizations chapter against the Lean (2026-12-08) found every statement
faithful to its formalization and twelve wordings to fix, three of them sentences that are
false or misleading; eleven of the fixes were made the same day, two of them with the incidence
lemma, and the twelfth on 2026-12-17, in the wording the PI chose. The three shorter Lean proofs that were tried
passed the PI's tests and landed (2026-12-08: the polarity's two transport lemmas; the hinge of
two pencils in dimension three, derived from the statement in every dimension; and the bound of
a partition's value by the values of single bodies, now proved by the identity that the text
gives, which the PI kept on 2026-12-17). The PI
reads the two rewritten chapters before the three long ones are written, and began on
2026-12-08 with their openings: they read as a list of conventions, notations and remarks
about the text, where the logic and the organization of the chapter should be. The reference
papers (Katoh and Tanigawa 2011, Jackson and Jordán 2010, Jordán 2016) open a section in a few
lines on what it proves and what uses it, keep notation in one place, and define a term where
it is first used; a rule to that effect is on trial in `blueprint/AUTHORING.md`. The reduction
chapter's opening is rewritten by that rule as a sample for the PI (2026-12-08): what the
chapter proves and what uses it, the order of its sections and three sentences of conventions,
at under half the old length, with each other term explained where the chapter first uses it.
The PI passed the sample, its opening on 2026-12-17 and the paragraphs that took its sentences on
2026-12-18, after four places were rewritten, and approved symbols for a realization, its rank
and its motions. On 2026-12-17 the Lean names pinned to the second chapter's statements were
trimmed by the rule on pins, two of its statements were split in two, and the overview's remaining
sentences in which objects act were rewritten. The second chapter's opening is rewritten by the
rule on openings (2026-12-18): what the chapter proves and what uses it, the order of its
sections and four sentences of conventions, at under a quarter of the old length, with each other
term explained where the chapter first uses it and the table of its four comparisons at the
chapter's end. The PI read it as far as its first subsection, asked for the chapter to be
reorganized, with less of the Lean's structure in the text, and approved a rebuild on a new
outline of five subsections; the opening and the first, the definition, are rebuilt, and the PI
read and passed them (2026-12-18); the other four, on the hinge of an edge, on the realizations
of the three claims, on dimension three and on examples, are rebuilt (2026-12-19), the chapter
1,121 lines for 1,404, and the PI read and passed them the same day. The PI then read the
reduction chapter, which ended the read, and released the three long chapters; the one point of
that read is that the chapter's comments on dimension three go in a subsection of their own, as
in the realizations chapter; that subsection is written (2026-12-19). The third chapter, on
lifting pictures, is opened (2026-12-19): its introduction, the first paragraph of each of its
seven sections, and a plan by which its results move into it in six further steps
(`notes/pencil-read/lifting.md`). The first step is landed, in two commits (2026-12-19): the
chapter's first section, with the definitions of a lifted picture in every dimension and the
lemma that it is a pencil realization, a note on the formalization, and the two statements that
open the section on dimension three. The PI read it, and the reduction chapter's new subsection,
on 2026-12-20, and asked for a comment on why the proof uses lifted pictures: a remark at the end
of the first section says what the coordinates give (a condition linear in the heights, and the
rank at zero heights from the plane) and what the literature has. The second step is landed
(2026-12-20): the section on the general lifted picture, with the statement that the induction
proves, the lemma that one lifted picture suffices for it, told once in every dimension, and a
name, a regular picture, for a picture at which the lifting space is smallest. The PI then asked
that the overview say why the proof uses lifted pictures, or point to the remark (2026-12-20):
its section on lifting pictures now has the reason, its last section the literature, and the
remark the form in every dimension (2026-12-20). The third step is landed (2026-12-20): the
section on linear maps of the lifted points, with the changes of the heights that do not change
the rank, the embedding of a lower dimension, and, told once, what a pencil realization is in
dimension two. The fourth step is landed, in two commits (2026-12-20): the section on the flat
lifted picture, with the lifting planes over a picture, the planar framework of a picture, whose
motions they are, the lower bound on the dimension of the lifting space by the planar
deficiency, the rank at zero heights, told once in every dimension, the description of the
motions at zero heights by the lifting planes, and the case of the induction's statement that
the flat lifted picture gives. The pointers to dimension two that the PI asked for are added
(2026-12-20): a sentence after the definition of a pencil realization, and one in the overview's
section on every dimension, each pointing at the paragraph that tells it. The fifth step is
landed (2026-12-20): the section on the dimension of the lifting space, with the bound on the
planar framework of a general picture from Katoh and Tanigawa's theorem in the plane, the
theorem that the lifting space of a general picture has dimension three more than the planar
deficiency, the credit to Jackson and Jordán's theorem over the real numbers, and the case of
the induction's statement for the graphs whose deficiencies in the plane and in dimension `d`
are equal. The PI asked what the theorem is in dimension two (2026-12-20): a pencil realization
in the plane is a panel-hinge framework, so the first two claims there are Katoh and Tanigawa's
theorem in the plane, and the formalization, which states them from dimension three, proves them
from dimension two with one case added; the PI approved that change. The sixth step, the
chapter's last, is landed (2026-12-21): the section on dimension three, where the lifted points
are the points of the bodies in the overview and the normals of the panels in this chapter, with
each result of the chapter beside the overview's statement, and the section of examples and
remarks, with the theta graph, the bound on the dimension of the lifting space by the number of
bodies, a count of parameters and two remarks on the scenes of scene analysis; `pencil.tex`,
which only pointed at this chapter, is deleted. The first two claims are proved from dimension
two on (2026-12-21); the third, and with it the main result, is stated from dimension three.
The chapter's two reads are in and acted on (2026-12-21): no false result was found, the chapter is a
tenth shorter, with a new example, a picture at which the lifting space is larger than at a general
one, and two of its lemmas have shorter proofs. **Next:** the chapter on the induction on lifted
pictures is written (2026-12-21 and 22), as two chapters, the steps and the case analysis, each with
its examples or its comparison with the overview in dimension three. The last chapter, on nondegenerate
realizations, is written (2026-12-22): claim (c) in every dimension, by one induction on the number of
bodies, in 1,910 lines where the two old files it replaces had 2,540, and with 52 pinned Lean names
where they had 77. `main-component.tex` and `pencil-d.tex` are deleted, and two remarks on the lifting
space are moved to the overview's end. The two reads of the induction chapters found no false result, and
both chapters are redrafted by them (2026-12-22): the induction is stated at the start as a list of cases,
base cases first, and the case analysis is a tenth shorter. The two reads of the last chapter found no
false result, and it is redrafted by them the same day, on the same plan, with an example of a lift that
does not extend. The overview's own edits have begun (2026-12-22): its account of the induction on lifted
pictures follows the two chapters, with one short argument for the additive set in place of a table of six
cases. So does its account of claim (c). Its last section now says what is open: among other questions, which
graphs have a nondegenerate realization, with the 933 small graphs tested. The table of new label
names is written and waits for the PI, and the reader-facing summaries describe the six chapters
(`notes/Phase45d.md`).
Detail →
`notes/Phase45d.md` + `notes/Phase45-design.md`.

### Queued post-program phases (codenamed; numbers assigned on open)

Beyond Phase 35 the remaining deferred work is queued under stable codenames;
a number is minted when each opens (`CLAUDE.md` / `PHASE-BOUNDARIES.md` *When
this commit opens a phase*). (The PROSPECT proof-study queue is concluded:
its last grouping, G3, ran and closed as Phase 34; G2 planar was dropped
2026-07-10 — Phase 31's sizing recon refuted its gating lemma at `D = 3`;
verdicts in `notes/Prospect.md`; the planar theorem later landed anyway, as
Phase 40a, by a route that avoids that lemma. COPLANAR opened and closed as Phase 35 —
§35 above. **AUTOMATE** — the proof-automation / `grind`-adoption round —
opened and closed as Phase 36 ahead of the queue at the user's initiative
(§36 above); it spun off **AUTOMATE-Z**, the deferred `Molecular/`
fragility-zone tactic sweep, which itself opened and closed as Phase 37 ahead
of the queue at the user's initiative (§37 above). **FACTOR** — the long-proof
de-duplication / missing-abstraction round — then opened as Phase 38 ahead of
the queue at the user's initiative (§38 above), and opened and closed as
Phase 38. The user inserted **PENCIL** and **ORIGAMI** ahead of PIN on
2026-07-23; PENCIL opened as Phase 39 and closed 2026-09-25 as a reduction (§39
above); its formalization sequel **PENCIL-X0** opened as Phase 40 the same day at the user's
initiative and closed 2026-09-29, proving the pencil realization theorem (§40 above). The PI then
queued five post-Phase-40 cleanup rounds ahead of ORIGAMI (2026-09-29), to run under
autopilot, on 2026-10-07 **PROSE**'s five rounds after them, and on 2026-10-15 **RECONCILE**
after PROSE, so **ORIGAMI opens after RECONCILE**; on 2026-10-29 the PI queued **PENCIL-D**
ahead of ORIGAMI, and it opened the same day as Phase 42 and closed 2026-11-05, §42 above; on
2026-10-30 the PI asked
for a cleanup after Phase 42, **CLEANUP-42**, and opened it on 2026-11-05, ahead of ORIGAMI; it
closed the same day. The same day the PI opened **HOMES** ahead of ORIGAMI, a cleanup round of the
lemmas Phase 42 left outside their home files and of the friction log; it closed the same day, and
the PI opened **ARREARS**, a cleanup round of what HOMES left; it closed 2026-11-06. On 2026-11-07
the PI queued **PENCIL-NATURAL** ahead of ORIGAMI, and opened it the same day as Phase 43, closed 2026-11-08, §43
above. On 2026-11-09 the PI queued **PENCIL-SCENES** ahead of ORIGAMI, and opened it on 2026-11-12
as Phase 44, closed 2026-11-13, §44 above. On 2026-11-15 the PI asked for **PENCIL-READ**, ahead
of ORIGAMI, and it opened the same day as Phase 45, §45 above. On 2026-11-18 the PI queued **PENCIL-FIGURES** and **PENCIL-NONDEG**
behind it, ahead of ORIGAMI.)
A longer **unqueued**
idea backlog from the same survey (KT-template subvariety questions,
e.g. Tanigawa's identified-panel-hinge Problem 1, plus known-math
formalization targets) lives in `notes/IdeaBacklog.md`. Its STRATA entry (2026-10-29) grew a
research note of its own, `notes/Strata.md`, which holds PENCIL-D's evidence.

- **The post-Phase-40 cleanup rounds** — five `CLEANUP.md` rounds over what Phases 39–40 built.
  In order: `40-cleanup` (mechanical), `40-factor` (the shared hub normalization),
  `40-exposition` (the pencil proof explained), `40-simplify` (a deep simplification recon) and
  `40-docs` (project organization). Hygiene: headline statements, blueprint statements' strength
  and new mathematics change only where the PI sanctions it, at round 4's Stop 2. Scope, order,
  stops and the PI's decisions are in `notes/Cleanup40.md`. The autopilot queue is
  `.claude/autopilot/queue.toml`.
  **All five rounds are closed.** Rounds 1, `40-cleanup`, and 2, `40-factor`, closed 2026-09-30;
  rounds 3, `40-exposition`, and 4, `40-simplify`, closed 2026-10-04; round 5, `40-docs`, closed
  2026-10-05 (`notes/Phase40-cleanup.md`, `notes/Phase40-factor.md`,
  `notes/Phase40-exposition.md`, `notes/Phase40-simplify.md`, `notes/Phase40-docs.md`).
  The autopilot queue then ran **PROSE**'s rounds (below), then **RECONCILE**'s.
- **PROSE** — five `CLEANUP.md` rounds that rewrote the prose of every blueprint chapter outside
  `pencil.tex` and `main-component.tex`, repaired the dependency graph of every chapter, and
  recorded what else they noticed. Queued by the PI on 2026-10-07, ahead of ORIGAMI, and run under
  autopilot; plan, the PI's decisions and the one planned stop are in `notes/Prose.md`.
  **All five rounds are closed.** Rounds 1–4 (`prose-laman`, closed 2026-10-08;
  `prose-molecular`, 2026-10-12; `prose-algebraic` and `prose-applications`, 2026-10-13) took the
  chapters in reading order to the register `40-exposition` settled (`blueprint/AUTHORING.md`'s
  clauses of 2026-10-03 and 2026-10-07; the exemplars are `notes/Phase40-exposition-exemplar.md`
  and round 1's `notes/Prose-exemplar.md`), with the dependency graph and pins frozen, and recorded
  229 findings in the ledger `notes/Prose-findings.md`; round 1 also wrote the dependency-audit
  script `scripts/blueprint-deps.py`. Round 5, `prose-graph`, opened 2026-10-13 and closed
  2026-10-15: it gave bundled claims and definitions nodes of their own, added every missing
  `\uses` edge, moved nodes after the nodes they use, aligned `pencil.tex` and
  `main-component.tex`'s notation and the status surfaces with the rewritten chapters, gave every
  ledger entry its disposition and wrote the findings report `notes/Prose-report.md`. The Lean
  never changed, and the 19 main results' axioms are as at round 1's open. Work logs:
  `notes/Prose-laman-cleanup.md`, `notes/Prose-molecular-cleanup.md`,
  `notes/Prose-algebraic-cleanup.md`, `notes/Prose-applications-cleanup.md`,
  `notes/Prose-graph-cleanup.md`. The report proposed the follow-up program **RECONCILE** (below),
  which the PI queued next on 2026-10-15.
- **RECONCILE** — acted on PROSE's findings report `notes/Prose-report.md`: statements whose
  blueprint and Lean texts disagreed, Lean hygiene, credits, and the nodes PROSE round 5 left.
  Queued by the PI on 2026-10-15, ahead of ORIGAMI; plan, the PI's decisions and the order are in
  `notes/Reconcile.md`. **Closed 2026-10-29**, with Phase 41: three autopilot rounds, then one
  attended phase. Round 1, `reconcile-texts` (closed 2026-10-15,
  `notes/Reconcile-texts-cleanup.md`), fixed the scopes and credits on the status surfaces
  (Pollaczek-Geiringer 1927 credited beside Laman) and set the non-vacuity rule
  (`PHASE-BOUNDARIES.md`, `CLEANUP.md` §A). Round 2, `reconcile-statements` (closed 2026-10-15 in 21
  tasks, `notes/Reconcile-statements-cleanup.md`), made every false blueprint statement true or
  restated it, made G1's pin changes and merged G2's true duplicates, and framed in a remark each
  part of KT's route that the formal proof leaves (Cases I, II and III, the meet, the forest
  surgery). Round 3, `reconcile-lean` (closed 2026-10-24 in 103 tasks,
  `notes/Reconcile-lean-cleanup.md`), committed the docstring-label check
  (`scripts/check-docstring-labels.py`, since 2026-10-24 `blueprint/lint.sh` check 9), deleted the
  dead declarations, dropped unneeded hypotheses below the main results, re-proved the pebble game's
  search with one marked set, gave each of the sixteen main results outside S1's and S2's rows a
  non-vacuity witness (`Nonvacuity.lean`) and checked the docstrings outside the phase's footprint,
  restating twenty-two blueprint statements and no main result's. The phase, `RECONCILE-FORMAL`, ran
  as **Phase 41** (§41 above). The findings ledger `notes/Prose-findings.md` closed with 332
  entries, 307 `done` and 25 `left`, none `reported` (its header). **PENCIL-D**
  opened next, as Phase 42, and closed 2026-11-05; **CLEANUP-42** opened next, at the PI's word
  (2026-11-05), and closed the same day; **HOMES** opened next and closed the same day (below);
  **ARREARS** opened next and closed 2026-11-06 (below); **PENCIL-NATURAL** opened next, as
  Phase 43, and closed 2026-11-08; **ORIGAMI** follows, with the PI.
- **PENCIL-D** — the pencil realization theorem in every dimension: opened 2026-10-29 with the PI
  as Phase 42 and closed 2026-11-05, proving it in every dimension `d ≥ 3` (§42 above; plan
  `notes/Phase42-design.md`).
- **CLEANUP-42** — a cleanup of Phase 42's informal proofs that were difficult to formalize as
  written: the nodes of `pencil-d.tex` whose Lean proof departs from the chapter's, aligned one way
  or the other, or kept both ways. The PI asked for it on 2026-10-30 (42g) and opened it on
  2026-11-05, right after Phase 42 and ahead of ORIGAMI; it closed the same day. **Round 1**, the
  route audit (`notes/Phase42-cleanup.md`), compared each of `pencil-d.tex`'s 99 green nodes with
  its Lean, taking the proof-route ledger from Phase 42's 34 rows to 54, 34 of them open; the PI
  gave each open row its remedy at two stops. **Round 2**, the chapter to the Lean
  (`notes/Phase42-align.md`, blueprint and notes only), restated 17 rows to their Lean, kept 17
  with a formalization note and added the chapter's missing dependency edges, leaving none open.
  Round 3 was empty, as no row went to a Lean helper. **Round 4**, the Lean round
  (`notes/Phase42-fold.md`), proved the `d = 3` Lean that repeated the every-dimension Lean as its
  `d = 3` case (Theorem S's core and four cases of the reduction), added two non-vacuity witnesses,
  at `K₂` and `K_{2,3}`, fixed the stale Lean docstrings, and gave the folded `d = 3` nodes their
  dependency edges and formalization notes, with no statement changed. Plan, the PI's words and
  the ledger: `notes/Cleanup42.md`. HOMES followed (below). **Next:** PENCIL-NATURAL, opened
  as Phase 43 and closed 2026-11-08, then PENCIL-SCENES, opened as Phase 44 and closed
  2026-11-13, then ORIGAMI's open, with the PI.
- **HOMES** — a cleanup round after CLEANUP-42, opened 2026-11-05 at the PI's word after a review
  of the open friction entries, and closed the same day: the friction log's docs and tooling fixes
  and an archive sweep, then the lemmas Phase 42 left outside their home files (deferred because a
  declaration added to those files rebuilds most of `Molecular/` mid-phase), one task per home
  file, with the mirror lemmas that now meet their entries' bar. The friction log's actionable
  entries went from 62 to 18, and no statement changed. Left for a later round
  (`notes/Phase42-homes.md` *Moved to a later round*): `PanelLayer.lean`'s split and, at the PI's
  word, the blueprint's dependency-graph debt the round's Lean left (four missing `\uses` edges,
  one unbacked); ARREARS took both (below).
- **ARREARS** — a cleanup round after HOMES, opened 2026-11-05 at the PI's word to take what HOMES
  left, and closed 2026-11-06: the blueprint's dependency-graph debt (the missing `\uses` edges,
  HOMES's four and twelve older ones, went from 16 to 0; HOMES's unbacked `def:join` edge stays, by
  design), the friction log's archive sweep, the splits of `Deficiency.lean`,
  `RigidityMatrix/Basic.lean`, `Meet.lean` and `PanelLayer.lean` (pure moves), and, at the PI's
  choice, `RecordsLinks` moved to `Graph` with the link hypotheses, witnesses and conclusions
  restated in its terms. The restatements are equivalent but
  for three: at the PI's word, three genericity-device lemmas' total-form hypotheses (every label an
  edge) were weakened to `RecordsLinks` plus a new hypothesis that the rows they take are at edges,
  and one blueprint node was repinned. Four lemmas left without a caller were deleted, one by the
  open's scope and three at the PI's word. No main result's statement changed. **Next:**
  PENCIL-NATURAL, opened as Phase 43 and closed 2026-11-08 (below), then PENCIL-SCENES, opened
  as Phase 44 and closed 2026-11-13, then ORIGAMI's open, with the PI.
- **PENCIL-NATURAL** — a simpler or more natural pencil proof: queued by the PI on 2026-11-07,
  ahead of ORIGAMI, opened with the PI the same day as Phase 43, after a read-only recon, and
  closed 2026-11-08 (§43 above; plan `notes/Phase43-design.md`, recon record
  `notes/PencilNatural.md`). **Next:** PENCIL-SCENES (below).
- **PENCIL-SCENES** — the pencil proof explained against its sources in scene analysis: queued
  by the PI on 2026-11-09, ahead of ORIGAMI, and opened with the PI on 2026-11-12 as Phase 44,
  after its read-only recons, and closed 2026-11-13 (§44 above; work log `notes/Phase44.md`, plan
  and recon record `notes/PencilScenes.md`). **Next:** PENCIL-READ (below).
- **PENCIL-READ** — the pencil proof made readable to a rigidity theorist: asked for by the PI on
  2026-11-15, ahead of ORIGAMI, and opened with the PI the same day as Phase 45 (§45 above; plan
  `notes/Phase45-design.md`; 45a, 45b and 45c closed 2026-11-18; 45d, RESTRUCTURE, open). In progress. **Next after it:**
  PENCIL-FIGURES (below).
- **PENCIL-FIGURES** — figures for the chain steps of the pencil proof, which the new chapter
  shows only as a graph: queued by the PI on 2026-11-18, ahead of ORIGAMI, to be drawn against
  the text as Phase 45 leaves it (candidates: `notes/Phase45-design.md` §9.4; the codename is the
  coordinator's). On 2026-12-21 the PI asked for figures in the lifting chapter too (same place). Not open. **Next after it:** PENCIL-NONDEG (below).
- **PENCIL-NONDEG** — a research phase on which graphs have a nondegenerate pencil realization,
  the counterpart for the theorem's third claim of a characterization: queued by the PI on
  2026-11-18, ahead of ORIGAMI. Two necessary conditions are known
  (`lem:pencil-nondegenerate-necessary`); the first step is to test by exact computation on small
  graphs whether they suffice (`notes/Phase45-design.md` §7 and §9.4; the codename is the
  coordinator's). They do for the 933 simple two-edge-connected graphs on 4 to 10 bodies that
  satisfy them (`notes/scripts/natural/nondeg.py`, 2026-12-22). Not open; `HARNESS.md` binds its research side. **Next after it:** ORIGAMI's
  open (below), with the PI.
- **ORIGAMI** — the planar-blocks / "molecular origami" conjecture
  (Chen–Cruickshank–Kitson, arXiv:2309.06804, §4.3): block-and-hole
  frameworks realized with each block's boundary coplanar (flat rigid
  faces) conjecturally achieve generic rank at coplanarity-generic
  placements, making the known combinatorial characterizations govern
  generic rigid origami. A background-formalization program (3D vertex
  splitting, block-and-hole combinatorics — the latter pebble-game-adjacent
  to Phases 9–11) plus one new subvariety-generic vertex-splitting engine;
  candidate routes + prerequisite ladder in `notes/Origami.md`.
- **PIN** — a **second, independent proof** of the 2-d molecular conjecture, formalizing
  Jackson–Jordán's own pin-collinear body-and-pin argument (*Discrete Comput. Geom.* **40**(2)
  (2008) 258–278, doi:10.1007/s00454-008-9100-z). The theorem itself is already proved: Phase 40a
  extended Katoh–Tanigawa's route to `d = 2` over every infinite field (§40). **Re-scoped by the PI
  at 40a's close** (2026-09-25, verbatim `notes/pencil/adjudications.md`): PIN's target is now JJ's
  argument itself, a new program rather than a Katoh–Tanigawa adaptation. Its seed is the staged,
  unlanded field-general JJ write-up in `notes/w4-pending/JJ-field-general/` (one writer, not
  second-read). Multi-phase; user-queued 2026-07-18; unplanned — opening it starts with its own
  survey/planning note.
- **UPSTREAM** — mathlib upstreaming. PR the ~50 `[mirrored]`
  upstream-eligible lemmas (`notes/FRICTION.md` *Mirrored*) to mathlib.
  Optional; unscheduled.
- **VERSO** — blueprint → `leanprover/verso-blueprint` port. Paused,
  external-gated (resume criteria in `notes/VersoPort.md`); listed so it stays
  visible on the queue.

## Engineering conventions

- **Namespace.** Everything sits inside `SimpleGraph` or
  `CombinatorialRigidity`. No top-level identifiers. **Exception
  (Phases 12–15):** the body-bar program adds `Matroid`-namespace defs
  (the ported submodular/union machinery, beside `Matroid.cycleMatroid`)
  and `Graph`-namespace defs (graph-level `kFrameMatroid` / sparsity, for
  dot-notation on `G : Graph α β`); framework defs stay under
  `CombinatorialRigidity`/`BodyBar`. See `notes/Phase12.md` and
  ROADMAP §15.
- **Vertex types.** Use `V : Type*` and `[Finite V]` (the weakest
  reasonable typeclass) in signatures whenever the *statement* works
  at that strength — this is the strongest mathematical claim, the
  one that applies most generally. When a proof body needs
  `Fintype V`-strength data (e.g. `Finset.univ`, `Fintype.card V`),
  bridge inline with `haveI : Fintype V := Fintype.ofFinite V`; for
  `Finset V` operations needing `DecidableEq V`, follow with
  `classical`. This is the mathlib idiom (enforced by the
  `unusedFintypeInType` env linter). Use `[Fintype V]` in the
  signature only when the *type* itself mentions `Fintype.card V`,
  `Finset.univ : Finset V`, or similar `Fintype`-flavored objects.
  Edge counts use `Set.ncard` so we don't force decidability of edge
  predicates. See `DESIGN.md` *Typeclass shape for finiteness on `V`*
  for the rationale (Phase 7 cleanup round resolution; two earlier
  iterations were considered and reversed). Algorithm-bearing files
  (`Search/DFS.lean`, `PebbleGame/`) deliberately depart from this
  rule and take `[Fintype V] [DecidableEq V]` end-to-end as a
  localized style island — the state machines iterate over
  `Finset V` / `Finset (V × V)` directly, and `#eval` and compiled
  code must run on extracted certificates. See `DESIGN.md`
  *Pebble-game style island: `[Fintype V] [DecidableEq V]`* for the
  rationale + the math-layer / exec-layer (`-With`) split that keeps
  the island from contaminating the rest of the project's API.
- **Cardinalities.** Use `Set.ncard` for sets and `Finset.card` for finsets.
  Avoid `ℕ`-subtraction; rephrase `a ≤ b − c` as `a + c ≤ b`.
- **Style.** Module docstrings at the top of each file (`/-! # Title -/`).
  One declaration ↔ one purpose. Comments only when *why* is non-obvious.
- **Imports.** Each file imports the minimum it needs. `Sparsity.lean`
  should import only `SimpleGraph.Basic` + `Set.Card` + minor friends.
- **Decidability.** Add `[DecidableEq V]` / `[DecidableRel G.Adj]` only
  when a body genuinely builds specific `Finset V` / `Adj`-iterating
  objects. `classical` at the proof top is the acceptable alternative
  when adding the typeclass to the signature isn't worth the API
  noise. Many definitions can stay noncomputable via `Set.ncard`.
- **Predicates are `def`s, not `abbrev`s.** `IsSparse`, `IsTight`,
  `IsLaman`, and `edgesIn` are non-reducible. `grind` will not unfold
  them on its own. To break an `IsTight`/`IsLaman` goal into parts use
  `refine ⟨?_, ?_⟩`; for an `edgesIn` membership use the corresponding
  `mem_*` simp lemma. See `TACTICS-GOLF.md` § 4 for the full discussion.
- **Missing mathlib lemmas.** If you need a lemma that genuinely
  belongs upstream, put it under `Mathlib/<exact mathlib path>` so
  promotion is later a copy-paste. The directory is created lazily;
  don't pre-populate. See `DESIGN.md` "Mirror directory".
- **Tactic notes.** Practical guidance on `grind` (preferred closing
  tactic in this directory), the `Set.ncard` autoparam pattern, the
  mirror-first rule, and other cross-cutting idioms all live in
  `TACTICS-GOLF.md`. When in doubt, read it — the section TL;DRs are
  short and save iteration time.
- **No prose counts in shared docs.** Don't write "Phase X surfaced
  N upstream candidates" or similar in `ROADMAP.md`, `DESIGN.md`, or
  `TACTICS-GOLF.md` — counts drift the moment a new phase mirrors more
  lemmas. Link to `notes/FRICTION.md` "Mirrored" (or the mirror
  directory listing) as the source of truth instead.

## Working on the project

The per-session workflow (starting / working / friction review at
end-of-session / leave-it-ready-for-the-next-agent), and the
`notes/PhaseN.md` template, live in `CLAUDE.md`. Agents: read that
first.

## References

- H. Pollaczek-Geiringer, *Über die Gliederung ebener Fachwerke*, Z. Angew. Math.
  Mech. **7** (1927), 58–72. — states and proves Laman's theorem (pp. 60, 64), by the
  vertex-removal induction, and its independence form's hard half (§8, p. 70).
- G. Laman, *On graphs and rigidity of plane skeletal structures*, J. Engrg.
  Math. **4** (1970), 331–340. — proves the theorem again.
- L. Lovász and Y. Yemini, *On generic rigidity in the plane*, SIAM J.
  Algebraic Discrete Methods **3** (1982), 91–98. — its Corollary 1
  (p. 93) states the characterization in the independence form that
  Phases 6–8 prove; the hard half follows Jordán's induction, not their proof.
- J. Graver, B. Servatius, H. Servatius, *Combinatorial Rigidity*, AMS GSM 2,
  1993. — main textbook reference.
- T. Jordán, *Combinatorial rigidity: graphs and matroids in the theory of
  rigid frameworks*, MSJ Memoirs, 2016. — modern survey.
- A. Nixon, B. Schulze, W. Whiteley, surveys on rigidity matroids.
- T.-S. Tay, *Rigidity of multi-graphs. I. Linking rigid bodies in n-space*,
  J. Combin. Theory Ser. B **36** (1984), 95–112. — original body-bar
  theorem; Phase 12 target.
- W. Whiteley, *The union of matroids and the rigidity of frameworks*,
  SIAM J. Disc. Math. **1** (1988), 237–255. — matroid-union proof of
  Tay's theorem; the route Phase 12 follows.
- T.-S. Tay, *Linking (n−2)-dimensional panels in n-space II:
  (n−2,2)-frameworks and body and hinge structures*, Graphs Combin.
  **5** (1989), 245–273. — body-and-hinge characterization; Phase 16
  target.
- N. Katoh, S. Tanigawa, *A proof of the molecular conjecture*, Discrete
  Comput. Geom. **45** (2011), 647–700. — molecular conjecture; the
  `(δ−1)·G` device and the Phase 17–26 program (see
  `notes/MolecularConjecture.md`).
- H. Crapo, W. Whiteley, *Statics of frameworks and motions of panel
  structures: a projective geometric introduction*, Structural Topology
  **6** (1982), 43–82. — projective invariance of infinitesimal
  rigidity; Phase 25.
- N. White, W. Whiteley, *The algebraic geometry of motions of
  bar-and-body frameworks*, SIAM J. Algebraic Discrete Methods **8**
  (1987), 1–32. — pin-a-body motion-space fact behind Lemma 5.1.
- B. Jackson, T. Jordán, *On the rigidity of molecular graphs*,
  Combinatorica **28** (2008), 645–658. — citable primary source for the
  molecule-graph rigidity rank (Corollary 5.7, Phase 26).
- W. Whiteley, *Counting out to the flexibility of molecules*, Physical
  Biology **2** (2005), S116–S126. — molecule ↔ body-hinge modelling
  survey; Phase 25.
