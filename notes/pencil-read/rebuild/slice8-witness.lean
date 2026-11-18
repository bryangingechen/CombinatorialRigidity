/-
Phase 45b (GROUNDWORK), package C. Slice 8, leads 1, 3 and 5 and the two leads found in passing
(report `notes/pencil-read/rebuild/slice8-s2-duplications.md`). Checked at HEAD 237b4d4e, the
parent of the commit that banks it, with `lake lean
notes/pencil-read/rebuild/slice8-witness.lean`: 0 errors, 0 warnings. A read-only witness: nothing
imports it, and `lake build` does not compile it.
-/
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.GluedEnds
import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.FlatRank

/-! Slice 8 witnesses: the `d = 3` declarations of four leads, derived from their every-dimension
forms. Each `example` restates a `d = 3` declaration with its exact hypotheses and proves it from
the graded one. -/

open CombinatorialRigidity.Molecular
open scoped Graph

variable {K : Type*} [Field K] {α β : Type*}

/-! ### Lead 1: `planarProj`, `flatPiForm`, `flatPi` are `gradePlanarProj`, `gradePiForm`,
`gradePi` at one height (through `ScrewSpace K 2 ≃ ⋀²K⁴` for `flatPi`). -/

example : (planarProj : (Fin 4 → K) →ₗ[K] (Fin 3 → K)) = gradePlanarProj (m := 1) := by
  ext v i
  fin_cases i <;> rfl

example : (flatPiForm : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (Fin 3 → K)) = gradePiForm (m := 1) := by
  ext v i
  fin_cases i <;> rfl

example : (flatPi : ScrewSpace K 2 →ₗ[K] (Fin 3 → K)) =
    (gradePi (m := 1)).comp (ScrewSpace.equivExteriorPower K 2).toLinearMap := by
  have h : (flatPiForm : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (Fin 3 → K)) = gradePiForm (m := 1) := by
    ext v i
    fin_cases i <;> rfl
  simp only [flatPi, gradePi, h]

/-! ### Lead 3: the `d = 3` flat corollaries from those in every dimension. -/

example [Finite α] [Finite β] {G : Graph α β} (hG : G.Connected) {q : α × Fin 2 → K}
    (hq : G.IsAdmissiblePicture q) :
    (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 3 ↔
      (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 2 ∧
        G.deficiency 2 = G.deficiency 3 :=
  Graph.finrank_liftingSpace_eq_three_add_deficiency_iff hG hq (by norm_num)

example [Finite α] [Finite β] {G : Graph α β}
    (hG : G.Connected) {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q)
    (hL : (Module.finrank K (G.liftingSpace q) : ℤ) ≤ 3 + G.deficiency 3) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 (Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le hG hq hL)

/-! ### Lead 5: `Graph.hasLiftedRank_of_exists` from `Graph.hasLiftedRankGrade_of_exists`. -/

example [Finite α] [Finite β] {G : Graph α β}
    (hV : V(G).Nonempty) (ends : β → α × α) (hends : Graph.RecordsLinks G ends)
    {q₀ : α × Fin 2 → K} (hq₀ : G.IsMinLiftingPicture q₀) {z₀ : α → K}
      (hz₀ : z₀ ∈ G.liftingSpace q₀)
    (hrank : screwDim 2 * ((V(G).ncard : ℤ) - 1) - G.deficiency 3 ≤
      (Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals (k := 2) G ends
          (fun p => pencilConfigPoint q₀ z₀ p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)) :
    G.HasLiftedRank K := by
  refine Graph.hasLiftedRankGrade_one_iff.1 <|
    Graph.hasLiftedRankGrade_of_exists (m := 1) (z₀ := fun p => z₀ p.1) hV ends hends hq₀
      (Graph.mem_liftingSpaceGrade.2 fun _ => hz₀) ?_
  rw [PanelHingeFramework.finrank_span_rigidityRows_ofNormals_pencilConfigPointGrade_one hends]
  exact hrank

/-! ### Found in passing: the `d = 3` collineation and scale-shift lemmas from those in every
dimension. -/

example {G : Graph α β}
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends)
    (g : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) {p p' : α → Fin 4 → K}
    (hp : ∀ w ∈ V(G), p' w = g (p w)) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun x => p' x.1 x.2)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun x => p x.1 x.2)).toBodyHinge.rigidityRows) :=
  PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv_grade (k := 2) hends g hp

example {G : Graph α β}
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends)
    (q : α × Fin 2 → K) (z : α → K) {t : K} (ht : t ≠ 0) {a : α → K}
    (ha : a ∈ G.affineLifts q) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun p => pencilConfigPoint q (t • z + a) p.1 p.2)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 2) G ends
        (fun p => pencilConfigPoint q z p.1 p.2)).toBodyHinge.rigidityRows) := by
  have h := Graph.finrank_span_rigidityRows_ofNormals_heights_linearEquiv_add_affineLifts
    (m := 1) hends q (fun p => z p.1) (LinearEquiv.smulOfNeZero K (Fin 1 → K) t ht)
    (a := fun _ => a) (fun _ => ha)
  rw [PanelHingeFramework.finrank_span_rigidityRows_ofNormals_pencilConfigPointGrade_one hends,
    PanelHingeFramework.finrank_span_rigidityRows_ofNormals_pencilConfigPointGrade_one hends] at h
  have he : (fun v => (LinearEquiv.smulOfNeZero K (Fin 1 → K) t ht)
      (fun j => z ((v, (0 : Fin 1)).1, j).1) (v, (0 : Fin 1)).2 + a (v, (0 : Fin 1)).1) =
        t • z + a := by
    funext v
    simp
  rw [he] at h
  exact h
