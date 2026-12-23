# Phase 46, items 6a, 6b and 7: the return in full

Nothing is blocked: this branch holds the report only. The commits are on `cloud/46`: 6a `5495063`, 6b `3caabc6`, 7 `2597f58`.
Every gate was green on the final tree of each: `lake build` (0 warnings), `lake lint`, `blueprint/verify.sh`, `blueprint/lint.sh`,
`check-docstring-labels.py` (0), `blueprint-deps.py --label` (no missing edge), `check-phase-note.py`, `phasenote.py 46 --next`,
`#print axioms` (the standard three), no `sorry`, `git diff --check`.

## To look at

- 6a needs no `G.Simple`: the proof uses of a body that is not a hub only that it has at most two neighbours.
- 6a's index lemma has two cases at the path `t, u, v, w`, and not §2.8's four: `t` and `w` adjacent or not.
- 6a changed `exists_steerPoint_eq_smul_pi_single`: it is a corollary now, with `[Finite α] [Finite β]`.
- 7 is for every grade `k`, as `2 ≤ k` is not used.
- 7 changed one more sentence of the overview, "We make no claim about finite fields" (`sec:pencil-theorem-prelim`): it now excepts
  `lem:pencil-finite-field`. The scope-pin did not name it, and it would have been false.
- A finding, by hand only: `Graph.exists_isPencilIndexing_triple` could have the same two cases (`notes/Phase46.md`, *Hand-off*).
- For the close: whether `pencilNondegFeasible_iff` becomes a main result, with a witness.

## The new Lean statements

### 6a (`CombinatorialRigidity/Molecular/Molecule/Pencil/EveryDimension/Characterization.lean`)

```lean
theorem holdsGenerally_plane_ne [Infinite K] [Finite α] [Finite β] {G : Graph α β}
    (hfeas : PencilNondegFeasible K G) {hubSel nbrSel : α → Fin 3 → Option α}
    (hHubSel : ∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hNbrSel : ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v)) :
    HoldsGenerally (K := K) G hubSel nbrSel fun _ P =>
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → ¬ G.Adj v w) → P u ≠ P v

theorem IsNondegPencilPlaneRealization.plane_eq_of_triangle {G : Graph α β}
    {F : BodyHingeFramework K 2 α β} {b : α → Fin 4 → K} {P : α → Submodule K (Fin 4 → K)}
    (hnd : IsNondegPencilPlaneRealization G F b P) {x y z : α} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : G.Adj x z) : P x = P y ∧ P y = P z
```

### 6b (`CombinatorialRigidity/Molecular/Molecule/Pencil/EveryDimension/Generic.lean`)

```lean
theorem exists_isNondegPencilRealization_normal_ne [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty) (hG : G.PencilHubConditions) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      IsNondegPencilRealization G F normal point ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3 ∧
      ∀ u v, G.Adj u v → (∀ w, G.Adj u w → ¬ G.Adj v w) →
        LinearIndependent K ![normal u, normal v]

theorem exists_hasPencilPanelRealization_distinct [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty)
    (hA : ∀ v, (G.closedHubNbhd v).ncard ≤ 3)
    (htri : ∀ u v w, G.Adj u v → G.Adj u w → ¬ G.Adj v w) :
    ∃ (F : BodyHingeFramework K 2 α β) (normal point : α → Fin 4 → K),
      HasPencilPanelRealization G F normal point ∧
      (∀ e u v, G.IsLink e u v → LinearIndependent K ![point u, point v] ∧
        LinearIndependent K ![normal u, normal v]) ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3
```

### 6b, the witness (`CombinatorialRigidity/Nonvacuity.lean`)

```lean
theorem exists_hasPencilPanelRealization_distinct_witness :
    ∃ (F : BodyHingeFramework ℝ 2 (Fin 2 ⊕ Fin 3) _) (normal point : Fin 2 ⊕ Fin 3 → Fin 4 → ℝ),
      HasPencilPanelRealization (K₂₃) F normal point ∧
      (∀ e u v, (K₂₃).IsLink e u v → LinearIndependent ℝ ![point u, point v] ∧
        LinearIndependent ℝ ![normal u, normal v]) ∧
      Module.finrank ℝ (Submodule.span ℝ F.rigidityRows) = 24
```

### 7 (`CombinatorialRigidity/Molecular/Molecule/Pencil/EveryDimension/Characterization.lean`)

```lean
theorem exists_pencilHubConditions_not_gradedPencilNondegFeasible (K : Type*) [Field K] [Finite K]
    (k : ℕ) : ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (G : Graph α β),
      G.Simple ∧ V(G).Nonempty ∧ G.PencilHubConditions ∧ ¬ GradedPencilNondegFeasible K k G

theorem exists_pencilHubConditions_not_pencilNondegFeasible (K : Type*) [Field K] [Finite K] :
    ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (G : Graph α β),
      G.Simple ∧ V(G).Nonempty ∧ G.PencilHubConditions ∧ ¬ PencilNondegFeasible K G
```
