# Phase 45b — GROUNDWORK: the rebuild's mechanical part (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the second sub-phase of Phase 45
(PENCIL-READ) and the first of the rebuild. Runs without the PI until its close. Next: slice 5-Lean,
the Lean of the red node `lem:pencil-lifted-lose-nothing`, from a complete spike. Plan, the PI's words and the rename table: `notes/Phase45-design.md` §1, §8.

## Current state

**Next concrete step: slice 5-Lean (Lemma checklist): land the Lean of the red node `lem:pencil-lifted-lose-nothing` from the spike `scratch/45b/LiftedLoseNothing.lean`, which compiles with no `sorry` (*Hand-off* has the signature and the steps).** Slice 5-node (the remark of the new chapter's section 4 made a lemma with its proof, red) has landed. Slices 1a, 1b, 1c (the Lean renames), 2 (the labels: 54 renamed, no `x0` left in a label), 3a (`lem:block-rank-contract` for every body-hinge framework), 3b (`lem:deficiency-cut-vertex`, loops allowed) and 4 (the identity as the proof of `lem:deficiency-singleton-bound`, Lean unchanged) have landed. The rebuild is split (the PI, design doc §1): 45b does what needs no decision of the PI,
and **RESTRUCTURE**, the three chapters put in one order, is scoped with the PI at 45b's close
from 45b's inventory. 45b has three packages: **A**, the coined names out of the Lean and the
labels, by a table the PI approved at the open; **B**, the changes the PI agreed at 45a's close;
**C**, a read-only inventory of the three chapters.

## Architectural choices made up front

- **The rename table is fixed** (design doc §8.2, approved by the PI). A name the table does not
  list is not renamed; a collision or a name that reads badly once applied is a blocker for the
  PI, not a builder's choice. Local hypothesis names (`hx0`) follow at the builder's discretion.
- **A rename changes no proof and no statement.** Each rename commit moves the `\lean{...}` pins,
  the Lean docstrings and `Nonvacuity.lean`'s witnesses with it, and is green on `lake build`,
  `blueprint/verify.sh` and `blueprint/lint.sh`.
- **Labels are renamed by a committed script** (`notes/scripts/`), which first checks that no new
  label collides with an existing one.
- **Prose terms do not change in 45b.** "Attains", "standing hypotheses" and "conditioned pair"
  stay in the three chapters' text until RESTRUCTURE rewrites it. 45b keeps the new chapter's
  dictionary (`sec:pencil-theorem-sources`) in step with the labels.
- **File, directory and section-label names wait for RESTRUCTURE** (`MainComponent/`,
  `Motive.lean`, `Pair.lean`, `sec:main-component-*`), which decides what the files are.
- **Package B's Lean changes are the PI's** (design doc §1, 45a's close), not the phase's own
  initiative. Package C changes no chapter and no Lean; a simplification it finds goes to design
  doc §6 and to the PI at the close.
- **One `lake build` at a time**: the Lean slices run in sequence.

## Lemma checklist

One commit each unless said. Order: A, then B, then C; C's slices are read-only and independent
of A and B except by name.

**A. Renames** (design doc §8.2)
- [x] **1a.** `Graph.X0Attains` → `Graph.HasLiftedRank`, `Graph.X0AttainsGrade` →
  `Graph.HasLiftedRankGrade`, `LiftAttains` → `HasNondegLiftRank`, with their dependent lemma
  names.
- [x] **1b.** `Graph.IsX0Graph` → `Graph.SimpleConnectedTwoLeDegree`, `Graph.X0Reduces` →
  `Graph.StepApplies`, `Graph.X0Below` → `Graph.FewerBodies`, `Graph.IsMainPicture` →
  `Graph.IsMinLiftingPicture`.
- [x] **1c.** `HasGenericPencilRealization` and its graded form → `HasNondeg…`; `PencilPair` →
  `PencilClaims`; `Graph.graded_pencil_conditioned_pair` → `Graph.graded_pencil_claims`, with
  the two witnesses of `Nonvacuity.lean` and any mention in `formalization.yaml`.
- [x] **2.** The labels: `pencil-x0-` → `pencil-lifted-` and the labels the table reads by
  meaning, in the chapters, the Lean docstrings and the dictionary of the new chapter.

**B. The changes agreed at 45a's close** (design doc §5.17, *For REBUILD*, by item)
- [x] **3a.** `lem:block-rank-contract` for every body-hinge framework, node and Lean (item 2).
- [x] **3b.** `lem:deficiency-cut-vertex` with loops allowed, node and Lean (item 2).
- [x] **4.** The identity as the proof of `lem:deficiency-singleton-bound`; the Lean only if it
  shortens (item 3; design doc §6, S6).
- [x] **5-node.** "Lifted pictures lose nothing" (item 5): the remark of the new chapter's
  section 4 is the red node `lem:pencil-lifted-lose-nothing`, with its proof.
- [ ] **5-Lean.** Its Lean proof, from the spike (*Hand-off*). Quick: the spike is complete,
  about 290 lines with stub docstrings, three declarations, no new import.
- [ ] **6.** Blueprint only: `lem:deficiency-stable` moved to the deficiency chapter (item 6);
  `pencil.tex`'s "outer induction of KT Theorem 4.9" made to agree with the new chapter's
  section 9 (item 8); the rank of the fold argued in `ex:pencil-theta` (item 9, §5.6).

**C. The inventory for RESTRUCTURE** (read-only; banked in `notes/pencil-read/rebuild/`)
- [ ] **7.** `sec:pencil-d-short` and `sec:pencil-d-long` read whole, proofs included (45a never
  did); the contraction as the new chapter tells it with points, checked against
  `sec:main-component-contract` line by line (§5.17, P5).
- [ ] **8.** The S2 check: whether `lem:pencil-d-stars-three`, `lem:pencil-d-glued-ends` and
  `lem:pencil-d-planes-meet` shorten at `d = 4` alone (item 4). The seven duplication leads of
  `notes/pencil-scenes/simplify-ii.md` (*Other duplicated developments*), each verified in the
  Lean or refuted, with what a merge would cost.
- [ ] **9.** The node table: every environment of `pencil.tex`, `main-component.tex` and
  `pencil-d.tex`, with its twin in the other dimension if it has one, its users, and a proposed
  fate (keep, merge with its twin, move, restate, drop from the blueprint as plumbing), against
  the new chapter's sections.
- [ ] **10. The close of 45b (a stop).** To the PI: what landed, the inventory, a proposed scope
  and split for RESTRUCTURE, the verified duplications, and the items of §5.17 that 45b does not
  touch (1, 7, 10, 11).

## Blockers / open questions

Labels that read badly after slice 2, carried to the close for the PI (renamed by the table's rule, not improved): `fmlnote:pencil-lifted-main-picture-open` and `lem:pencil-lifted-main-picture-open` (the node is now named `min-lifting-picture` in Lean and in `def:pencil-min-lifting-picture`); `cor:pencil-flat-lifted` beside `cor:pencil-flat-lifted-rank` (two corollaries one suffix apart); `lem:pencil-lifted-one-witness` beside `lem:pencil-d-lifted-one-witness`; `lem:pencil-d-lifted-rank-of-le`, `-distinct`, `-three` (the rule's `x0-attains` → `lifted-rank` puts the suffix after the rank); `rem:pencil-lifted-main-component` and `thm:pencil-lifted-theorem-s` (the "lifted" is redundant with the chapter). Also: the scope-pin counted 58 old labels; the list has 54 (44 with `x0` and ten read by meaning), all present at HEAD.

Not 45b's to decide, and carried to its close: the point names that change
between chapters (§5.17 item 1), the threshold `d + κ ≤ 6` (item 7), the rest of the three
introductions (item 10) and the open mathematical questions of design doc §7 (item 11).

## Hand-off / next phase

**Next: slice 5-Lean**, one commit: move the three declarations of
`scratch/45b/LiftedLoseNothing.lean` (`lake lean`: no error, no warning, no `sorry`; axioms
`propext`, `Classical.choice`, `Quot.sound`) to the end of `MainComponent/Configuration.lean`
(602 lines; the spike imports only that file), with full docstrings; pin all three on
`lem:pencil-lifted-lose-nothing`, add `\leanok` to statement and proof, and delete the clause
"and it is not yet formalized" after the lemma. Then `lake build`, `lake lint`, the blueprint gates.
The pinned statement, in `CombinatorialRigidity.Molecular`:

```lean
theorem HasPencilPanelRealization.exists_liftedPicture [Infinite K] [Finite α]
    {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point)
    (hadj : ∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v])
    (hnbhd : ∀ v ∈ V(G), ∃ t : Fin 3 → α, (∀ i, t i ∈ G.closedNbhd v) ∧
      LinearIndependent K (fun i => point (t i)))
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends) :
    ∃ (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (c : α → K) (q : α × Fin 2 → K) (z : α → K),
      G.IsAdmissiblePicture q ∧ z ∈ G.liftingSpace q ∧
      (∀ v ∈ V(G), c v ≠ 0 ∧ g (point v) = c v • pencilConfigPoint q z v) ∧
      Module.finrank K (Submodule.span K F.rigidityRows)
        = Module.finrank K (Submodule.span K (pencilConfigFramework G ends q z).rigidityRows)
```

Its two helpers: `BodyHingeFramework.finrank_span_rigidityRows_eq_pointJoinFramework` (a framework
whose hinges are nonzero and pass through independent points at the ends of each link has the rank
of `pointJoinFramework`) and `exists_linearEquiv_last_ne_zero_of_dotProduct` (the choice of `o` and
`H`: a `g` with `g (p i) 3 ≠ 0`, an `o` with `o ⬝ᵥ n i ≠ 0`, and `g x` vertical only for `x` a
multiple of `o`). Residual goals: none. After it the order is 6, then 7 to 9.

A session picking this up should know two things. The sub-phase has no red node at its open, so
the red-node gate of the phase open had nothing to read; slice 5-node minted the only new node. And
`.claude/autopilot/queue.toml` still marks PENCIL-READ attended: the PI flips it if the driver is
to run 45b.

## Decisions made during this phase

- **Slice 5-node: the statement and where the node lives.** Point form, as the remark: the Lean has
  it (`pencilConfigFramework`, `lem:pencil-config-point-join-rank`), so no polar reading is needed.
  The transformation is named (`g` and scalars `c v`), not only an equal rank: the proof builds it
  anyway. Carrier needs beyond the remark: `K` infinite, finitely many bodies, a selector `ends`.
  Not needed: `G` simple (the hypotheses exclude loops; parallel edges are allowed). The tree has
  the invariance of the rank (`lem:screw-map-rows`). The node is in `pencil-theorem.tex`, where the
  PI put it; RESTRUCTURE may move it to `sec:main-component-carrier`, where its Lean goes.
  Instances: every lifted picture (the spike's `example`), and the `K_{2,3}` of `fig:pencil-k23`.

- **Slice 4: the identity proves `lem:deficiency-singleton-bound`; Lean not changed.** The proof is
  `def(P) = s_D(V(G)) - Σ_{Y ∈ P} s_D(Y)` (splitting each part into bodies), as in the new chapter;
  `\uses{lem:separated-partition-value}` dropped; statement unchanged. A new `fmlnote`
  (`fmlnote:singleton-bound-split`) says the Lean splits off the one part `Z` and inducts. Lean not
  changed: the identity needs a sum over the fibres of a labeling `f : α → α` (the parts) and a count
  of the edges inside each, which costs more than the two present proofs (about 65 lines, using
  `partitionDef_split_of_sides` and an induction); no build attempted.

- **Slice 3b: the cut-vertex deficiency for multigraphs with loops.** `partitionDef_split_of_vertexTwoCut`
  takes `u ≠ v → ¬ G.Adj u v` (a loop is never a crossing edge); the two cut-vertex theorems drop
  `Loopless` (`(fun h => absurd rfl h)` at `u = v`); three callers lose their first argument, nothing
  else changed. Node, `fmlnote` and the restated lemma of `pencil-theorem.tex` follow.

- **Slice 3a:** `BodyHinge`-general bound replaces the panel one (`Coupling.lean`), proof unchanged; node restated; `pencil-d.tex`'s "panel-hinge frameworks in every dimension" stays, for RESTRUCTURE's read.

- **Slice 2:** 54 labels renamed by `notes/scripts/labels/rename_pencil_labels.py` (whole-label matching, collision check); same follow / history split as 1a; all gates green.

- **Slice 1c:** same follow / history split as 1a; file names and labels unchanged until slice 2.

- **Renames: a deleted declaration keeps its old name (coordinator, after 1c).** A doc's mention
  of a declaration deleted before 45b (ten names, in `notes/FRICTION.md`, `TACTICS-QUIRKS.md`,
  `TACTICS-GOLF.md`, `DESIGN.md`, ROADMAP §39) is history and was restored to the name it had.
  Slice 2's labels follow the same rule: a label that no longer exists is not renamed in prose.

- **Slice 1b:** same follow / history split as 1a.

- **Slice 1a: which files follow the rename (coordinator, 2026-11-18).** Live reference surfaces
  follow (Lean, blueprint `.tex` pins and Lean-name mentions but not labels, `formalization.yaml`,
  `DESIGN.md`, `TACTICS-QUIRKS.md`, `notes/FRICTION.md`, ROADMAP outside the Phase 45 section);
  history keeps the old names (closed notes, `notes/attacks/`, `notes/pencil*/`, the dispatch log,
  the Phase 45 design and 45a notes).

- **The open (2026-11-18).** The PI's words: design doc §1, verbatim. The rebuild is split;
  45b is GROUNDWORK, packages A, B and C; RESTRUCTURE gets its letter at its open. The rename
  table is design doc §8.2. Merging the Lean duplications is not in 45b: slice 8 verifies the
  leads and the PI sees the list first.
