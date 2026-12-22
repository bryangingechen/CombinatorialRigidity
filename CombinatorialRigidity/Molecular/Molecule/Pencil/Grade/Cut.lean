/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Witness
public import CombinatorialRigidity.Molecular.Molecule.Pencil.MainComponent.Cut
public import CombinatorialRigidity.Molecular.AlgebraicInduction.DeficiencyBound

/-!
# Cut vertices and paths of bridges, in every dimension

The lemmas of `sec:pencil-cut` (`blueprint/src/chapter/pencil-induction.tex`), in dimension
`m + 2`: heights restrict to a subgraph height by height (`lem:pencil-heights-restrict`); two
induced subgraphs that lift to full rank, and onto whose heights those of `G` restrict, have their
deficiency ranks at one lifted picture of `G` (`lem:pencil-two-subgraphs`); and the first two steps
of the induction on lifted pictures, at a cut vertex (`thm:pencil-cut-vertex`) and along a path of
bridges (`thm:pencil-path-of-bridges`). A step takes the two sides, whose heights extend to `G` past
one body (`Graph.exists_liftingRestrict_eq`, `lem:pencil-heights-extend`), at such a lifted picture,
and counts the rank and the deficiency, ending at `Graph.hasLiftedRankGrade_of_exists`
(`lem:pencil-one-lifted-picture`). The induction in dimension three uses the steps at `m = 1`
(`Graph.hasLiftedRankGrade_one_iff`).

The step along a path of bridges counts the rank and the deficiency directly along the path, rather
than apply the case of one bridge at a time, which would ask a graph with a body of degree one to
lift to full rank, and no picture of such a graph is admissible. It cuts once at the last bridge and
adds up along the path (`MainComponent/Cut.lean`); a single bridge is its case `k = 0`.

The restriction of `m` heights `z : α × Fin m → K` to a set `X` of bodies is
`Graph.liftingRestrict (Prod.fst ⁻¹' X) z`, the restriction of one height at the type `α × Fin m`:
its column `i` is the restriction of the column `i` of `z`
(`Graph.liftingRestrict_preimage_fst_apply`). So `restrictPoly (Prod.fst ⁻¹' X)` on
`MvPolynomial (α × Fin m) K` and `eval_restrictPoly` are the third claim as they stand.

## Main results

* `Graph.liftingRestrict_mem_liftingSpaceGrade`, `pencilConfigPointGrade_liftingRestrict` and
  `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_liftingRestrict_grade`, with
  `eval_restrictPoly`: `lem:pencil-heights-restrict`.
* `Graph.exists_liftingRestrict_preimage_fst_eq`: a restriction onto at one height is onto at `m`.
* `Graph.HasLiftedRankGrade.exists_finrank_eq₂`: `lem:pencil-two-subgraphs`.
* `Graph.HasLiftedRankGrade.of_cutVertex`: `thm:pencil-cut-vertex`.
* `Graph.HasLiftedRankGrade.of_bridgePath`: `thm:pencil-path-of-bridges`.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*} {m : ℕ}

/-! ## Heights restrict to a subgraph, in every dimension (`lem:pencil-heights-restrict`) -/

/-- **The column `i` of the restriction of `m` heights to `X` is the restriction of their column
`i`** (for `lem:pencil-heights-restrict`, between the tuple and the one-height forms): the
restriction `Graph.liftingRestrict` is generic in the type of bodies, so at `α × Fin m` with the
preimage `Prod.fst ⁻¹' X` it is the restriction of `m` heights, and the two sides agree by
definition. With it `eval_restrictPoly` at `MvPolynomial (α × Fin m) K` is the third claim of the
lemma as it stands, with no new declaration. -/
theorem _root_.Graph.liftingRestrict_preimage_fst_apply (X : Set α) (z : α × Fin m → K) (w : α)
    (i : Fin m) :
    Graph.liftingRestrict (Prod.fst ⁻¹' X) z (w, i) =
      Graph.liftingRestrict X (fun w => z (w, i)) w := rfl

/-- **Heights of `G` restrict to heights of `G' ≤ G`, in every dimension**
(`lem:pencil-heights-restrict`, its first claim): `L_G(q)^m` is the per-column intersection
(`Graph.mem_liftingSpaceGrade`), and each column of the restriction lies in `L_{G'}(q)` by the
one-height lemma `Graph.liftingRestrict_mem_liftingSpace` (`MainComponent/Cut.lean`, at `d = 3`). -/
theorem _root_.Graph.liftingRestrict_mem_liftingSpaceGrade {G G' : Graph α β} (hle : G' ≤ G)
    {q : α × Fin 2 → K} {z : α × Fin m → K} (hz : z ∈ G.liftingSpaceGrade q m) :
    Graph.liftingRestrict (Prod.fst ⁻¹' V(G')) z ∈ G'.liftingSpaceGrade q m :=
  Graph.mem_liftingSpaceGrade.2 fun i =>
    Graph.liftingRestrict_mem_liftingSpace hle (Graph.mem_liftingSpaceGrade.1 hz i)

/-- **The configuration points of `z` and of its restriction agree on `X`, in every dimension**
(a step of `lem:pencil-heights-restrict`, its second claim): the point of a body `x ∈ X` reads
only the picture point and the heights at `x`, and the restriction keeps those. -/
theorem pencilConfigPointGrade_liftingRestrict (X : Set α) (q : α × Fin 2 → K)
    (z : α × Fin m → K) {x : α} (hx : x ∈ X) :
    pencilConfigPointGrade q (Graph.liftingRestrict (Prod.fst ⁻¹' X) z) x =
      pencilConfigPointGrade q z x := by
  simp [pencilConfigPointGrade, Graph.liftingRestrict_apply, hx]

/-- **The rank of `G'` at the restriction is its rank at `z`, in every dimension**
(`lem:pencil-heights-restrict`, its second claim): the points agree on `V(G') ⊆ X`
(`pencilConfigPointGrade_liftingRestrict`), and the rank reads only those, at any selector recording
every link (`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_congr`). -/
theorem PanelHingeFramework.finrank_span_rigidityRows_ofNormals_liftingRestrict_grade [Finite α]
    {G' : Graph α β} {X : Set α} (hX : V(G') ⊆ X) {ends ends' : β → α × α}
    (hends : Graph.RecordsLinks G' ends) (hends' : Graph.RecordsLinks G' ends')
    (q : α × Fin 2 → K) (z : α × Fin m → K) :
    Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := m + 1) G' ends
        (fun p => pencilConfigPointGrade q (Graph.liftingRestrict (Prod.fst ⁻¹' X) z) p.1 p.2)
          ).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := m + 1) G' ends'
        (fun p => pencilConfigPointGrade q z p.1 p.2)).toBodyHinge.rigidityRows) :=
  PanelHingeFramework.finrank_span_rigidityRows_ofNormals_congr G' hends hends'
    fun _ hx i => congrFun (pencilConfigPointGrade_liftingRestrict X q z (hX hx)) i

/-- **A restriction onto at one height is onto at `m` heights** (a step of
`lem:pencil-two-subgraphs`): lift each column of `y` to `L_G(q)` by the one-height hypothesis, then
put the lifts side by side. -/
theorem _root_.Graph.exists_liftingRestrict_preimage_fst_eq {G G' : Graph α β} {X : Set α}
    {q : α × Fin 2 → K}
    (hlift : ∀ y ∈ G'.liftingSpace q, ∃ z ∈ G.liftingSpace q, Graph.liftingRestrict X z = y)
    {y : α × Fin m → K} (hy : y ∈ G'.liftingSpaceGrade q m) :
    ∃ z ∈ G.liftingSpaceGrade q m, Graph.liftingRestrict (Prod.fst ⁻¹' X) z = y := by
  choose z hz hzy using fun i => hlift _ (Graph.mem_liftingSpaceGrade.1 hy i)
  refine ⟨fun p => z p.2 p.1, Graph.mem_liftingSpaceGrade.2 hz, ?_⟩
  funext ⟨w, i⟩
  exact congrFun (hzy i) w

/-! ## Two subgraphs at one lifted picture (`lem:pencil-two-subgraphs`) -/

/-- **Two subgraphs at one lifted picture** (`lem:pencil-two-subgraphs`; dimension `m + 2`, `m`
heights): let `V₁` and `V₂` be sets of bodies of a graph `G` satisfying the standing hypotheses,
such that restriction maps `L_G(q)` onto `L_{G[V₁]}(q)` and onto `L_{G[V₂]}(q)` at every picture
`q`. If the general configurations of `G[V₁]` and `G[V₂]` attain, there are a main picture `q` of
`G` and heights `z ∈ L_G(q)^m` at which both have their deficiency ranks. Take `q` off the zero sets
of the two polynomials of the attainment and of the main-picture polynomial of `G`
(`lem:pencil-general-picture-regular`). The polynomial in the heights of each `G[Vᵢ]`, read on the
restriction (`eval_restrictPoly`), is nonzero somewhere on `L_G(q)^m`, and two such polynomials are
nonzero at one point (`MvPolynomial.exists_mem_eval_ne_zero₂`,
`lem:pencil-two-polynomials`). The rank of `G[Vᵢ]` at the restriction is its rank at `z`
(`lem:pencil-heights-restrict`). -/
theorem _root_.Graph.HasLiftedRankGrade.exists_finrank_eq₂ [Infinite K] [Finite α]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ V₂ : Set α} (hV₁ : V₁ ⊆ V(G))
    (hV₂ : V₂ ⊆ V(G))
    (hlift₁ : ∀ q : α × Fin 2 → K, ∀ y ∈ (G.induce V₁).liftingSpace q,
      ∃ z ∈ G.liftingSpace q, Graph.liftingRestrict V₁ z = y)
    (hlift₂ : ∀ q : α × Fin 2 → K, ∀ y ∈ (G.induce V₂).liftingSpace q,
      ∃ z ∈ G.liftingSpace q, Graph.liftingRestrict V₂ z = y)
    (h₁ : (G.induce V₁).HasLiftedRankGrade K m) (h₂ : (G.induce V₂).HasLiftedRankGrade K m)
    {ends : β → α × α} (hends : Graph.RecordsLinks G ends) :
    ∃ q : α × Fin 2 → K, G.IsMinLiftingPicture q ∧ ∃ z ∈ G.liftingSpaceGrade q m,
      ∀ X, X = V₁ ∨ X = V₂ →
        (Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := m + 1)
          (G.induce X) ends
          (fun p => pencilConfigPointGrade q z p.1 p.2)).toBodyHinge.rigidityRows) : ℤ)
          = screwDim (m + 1) * ((X.ncard : ℤ) - 1) - (G.induce X).deficiency (m + 2) := by
  obtain ⟨ends₁, P₁, hends₁, hP₁, hgood₁⟩ := h₁
  obtain ⟨ends₂, P₂, hends₂, hP₂, hgood₂⟩ := h₂
  obtain ⟨Pm, hPm, hmain⟩ := G.exists_mvPolynomial_isMinLiftingPicture (K := K)
    hG.simple.toLoopless hG.three_le_ncard_closedNbhd
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero (mul_ne_zero (mul_ne_zero hP₁ hP₂) hPm)
  rw [map_mul, map_mul] at hq
  obtain ⟨-, R₁, ⟨z₁, hz₁, hR₁⟩, hatt₁⟩ := hgood₁ q (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
  obtain ⟨-, R₂, ⟨z₂, hz₂, hR₂⟩, hatt₂⟩ := hgood₂ q (right_ne_zero_of_mul (left_ne_zero_of_mul hq))
  -- each condition on the heights of a subgraph is nonzero somewhere on `L_G(q)^m`
  obtain ⟨y₁, hy₁, rfl⟩ := Graph.exists_liftingRestrict_preimage_fst_eq (hlift₁ q) hz₁
  obtain ⟨y₂, hy₂, rfl⟩ := Graph.exists_liftingRestrict_preimage_fst_eq (hlift₂ q) hz₂
  rw [← eval_restrictPoly] at hR₁ hR₂
  obtain ⟨z, hz, hz₁', hz₂'⟩ :=
    MvPolynomial.exists_mem_eval_ne_zero₂ ⟨y₁, hy₁, hR₁⟩ ⟨y₂, hy₂, hR₂⟩
  rw [eval_restrictPoly] at hz₁' hz₂'
  refine ⟨q, hmain q (right_ne_zero_of_mul hq), z, hz, ?_⟩
  rintro X (rfl | rfl)
  · have := hatt₁ _ (Graph.liftingRestrict_mem_liftingSpaceGrade (Graph.induce_le hV₁) hz) hz₁'
    rwa [PanelHingeFramework.finrank_span_rigidityRows_ofNormals_liftingRestrict_grade
      (X := V(G.induce X)) subset_rfl hends₁ (hends.induce X), Graph.vertexSet_induce] at this
  · have := hatt₂ _ (Graph.liftingRestrict_mem_liftingSpaceGrade (Graph.induce_le hV₂) hz) hz₂'
    rwa [PanelHingeFramework.finrank_span_rigidityRows_ofNormals_liftingRestrict_grade
      (X := V(G.induce X)) subset_rfl hends₂ (hends.induce X), Graph.vertexSet_induce] at this

/-! ## A cut vertex (`thm:pencil-cut-vertex`) -/

/-- **A cut vertex** (`thm:pencil-cut-vertex`; dimension `m + 2`, `m` heights). If the general
configurations of `G[V₁]` and `G[V₂]` attain, then so does that of `G`, for `G` a standing graph
with `V(G) = V₁ ∪ V₂`, `V₁ ∩ V₂ = {v}` and every edge inside `V₁` or inside `V₂`. In each side, `v`
is the only body with a neighbour outside it, so the heights of the side extend to `G`
(`Graph.exists_liftingRestrict_eq`), and both sides have their deficiency ranks at one lifted
picture (`Graph.HasLiftedRankGrade.exists_finrank_eq₂`). The ranks add
(`lem:block-rank-cut-vertex`), the deficiency of `G` is at least the sum of theirs
(`lem:deficiency-cut-vertex`), and the body counts overlap in `v`, so
`Graph.hasLiftedRankGrade_of_exists` closes. -/
theorem _root_.Graph.HasLiftedRankGrade.of_cutVertex [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ V₂ : Set α} {v : α}
    (hcover : V₁ ∪ V₂ = V(G)) (hoverlap : V₁ ∩ V₂ = {v})
    (hsep : ∀ e x y, G.IsLink e x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (h₁ : (G.induce V₁).HasLiftedRankGrade K m) (h₂ : (G.induce V₂).HasLiftedRankGrade K m) :
    G.HasLiftedRankGrade K m := by
  have hv : v ∈ V₁ ∩ V₂ := hoverlap ▸ rfl
  have hV₁ : V₁ ⊆ V(G) := hcover ▸ Set.subset_union_left
  have hV₂ : V₂ ⊆ V(G) := hcover ▸ Set.subset_union_right
  have : Inhabited α := ⟨v⟩
  have hends : Graph.RecordsLinks G G.endsOf := Graph.recordsLinks_endsOf G
  obtain ⟨q, hq, z, hz, hr⟩ := Graph.HasLiftedRankGrade.exists_finrank_eq₂ hG hV₁ hV₂
    (fun _ _ => Graph.exists_liftingRestrict_eq hV₁ hv.1 fun e x y he hx hy =>
      hoverlap.subset ⟨hx, ((hsep e x y he).resolve_left fun h => hy h.2).1⟩)
    (fun _ _ => Graph.exists_liftingRestrict_eq hV₂ hv.2 fun e x y he hx hy =>
      hoverlap.subset ⟨((hsep e x y he).resolve_right fun h => hy h.2).1, hx⟩)
    h₁ h₂ hends
  -- the ranks add (`lem:block-rank-cut-vertex`)
  have hadd := BodyHingeFramework.finrank_span_rigidityRows_cutVertex_eq
    (PanelHingeFramework.ofNormals (k := m + 1) G G.endsOf
      (fun p => pencilConfigPointGrade q z p.1 p.2)).toBodyHinge (v := v) hoverlap.le hsep
  -- the deficiencies glue (`lem:deficiency-cut-vertex`), and the body counts overlap in `v`
  have hdef := Graph.deficiency_add_le_of_cutVertex (m + 2) hcover hoverlap hsep
  have hcount : (V(G).ncard : ℤ) = V₁.ncard + V₂.ncard - 1 := by
    have := Set.ncard_union_add_ncard_inter V₁ V₂ (Set.toFinite _) (Set.toFinite _)
    rw [hcover, hoverlap, Set.ncard_singleton] at this
    omega
  refine Graph.hasLiftedRankGrade_of_exists ⟨v, hV₁ hv.1⟩ _ hends hq hz <|
    (?_ : _ ≤ _).trans_eq ((congrArg Nat.cast hadd).trans <| (Nat.cast_add _ _).trans <|
      congrArg₂ (· + ·) (hr _ (Or.inl rfl)) (hr _ (Or.inr rfl))).symm
  rw [hcount]
  linarith

/-! ## A path of bridges (`thm:pencil-path-of-bridges`) -/

/-- **A path of bridges** (`thm:pencil-path-of-bridges`; dimension `m + 2`, `m` heights). If the
general configurations of `G[V₁]` and `G[V₂]` attain, then so does that of `G`, for `G` a standing
graph on `V₁`, the path bodies `x 0, …, x (k − 1)` and `V₂`, joined by the path
`a − x 0 − ⋯ − x (k − 1) − b`, every other edge lying inside `V₁` or inside `V₂`. The first bridge
is the only edge leaving `V₁` and the last one the only edge leaving `V₂`, so the heights of both
sides extend to `G` (`Graph.exists_liftingRestrict_eq`), and both have their deficiency ranks at one
lifted picture (`Graph.HasLiftedRankGrade.exists_finrank_eq₂`). Every hinge is nonzero by
admissibility alone (`Graph.IsAdmissiblePicture.supportExtensor_ne_zero_grade`). The ranks are at
least `D − 1` for the last bridge (`lem:block-rank-cut`) and for each path body, with
`D = screwDim (m + 1)`, and the deficiencies are those of `lem:cut-edge-decomposition` in dimension
`m + 2` (`Graph.bodyBarDim_add_one_eq_screwDim`). -/
theorem _root_.Graph.HasLiftedRankGrade.of_bridgePath [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ V₂ : Set α} {k : ℕ} {x : Fin k → α}
    {a b : α} {e : Fin (k + 1) → β}
    (hcover : V(G) = V₁ ∪ Set.range x ∪ V₂) (hdisj : Disjoint V₁ V₂)
    (hxV₁ : ∀ i, x i ∉ V₁) (hxV₂ : ∀ i, x i ∉ V₂) (hinj : Function.Injective x)
    (ha : a ∈ V₁) (hb : b ∈ V₂)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u v, G.IsLink f u v → (∀ i, f ≠ e i) →
      (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂))
    (h₁ : (G.induce V₁).HasLiftedRankGrade K m) (h₂ : (G.induce V₂).HasLiftedRankGrade K m) :
    G.HasLiftedRankGrade K m := by
  have : Inhabited α := ⟨a⟩
  have : G.Loopless := hG.simple.toLoopless
  have hends : Graph.RecordsLinks G G.endsOf := Graph.recordsLinks_endsOf G
  set S := V₁ ∪ Set.range x
  have hSV : S ⊆ V(G) := hcover ▸ Set.subset_union_left
  have hV₁ : V₁ ⊆ V(G) := Set.subset_union_left.trans hSV
  have hV₂ : V₂ ⊆ V(G) := hcover ▸ Set.subset_union_right
  have hSV₂ : Disjoint S V₂ := Set.disjoint_union_left.mpr
    ⟨hdisj, Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩; exact hxV₂ i)⟩
  have hVS : V(G) \ S = V₂ := by
    rw [hcover, Set.union_sdiff_left]
    exact hSV₂.symm.sdiff_eq_left
  -- the first bridge is the only edge leaving `V₁`, and the last one the only edge leaving `S`,
  -- whose complement is `V₂`
  have hcut₁ : G.cutEdges V₁ = {e 0} := by
    simpa using Graph.cutEdges_union_image_of_bridgePath hdisj hxV₁ hxV₂ hinj ha hb hpath hsep
      (Nat.zero_le k)
  have hcut : G.cutEdges S = {e (Fin.last k)} := by
    have := Graph.cutEdges_union_image_of_bridgePath hdisj hxV₁ hxV₂ hinj ha hb hpath hsep le_rfl
    rwa [image_val_lt_eq_range] at this
  have hout₁ : ∀ f u v, G.IsLink f u v → u ∈ V₁ → v ∉ V₁ → u = a := by
    intro f u v hf hu hv
    obtain rfl : f = e 0 := hcut₁.subset ⟨hf.edge_mem, u, v, hf, hu, hv⟩
    rcases hf.eq_and_eq_or_eq_and_eq (hpath 0) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h.trans (pathVertex_zero a x b)
    · exact absurd (h.trans (pathVertex_zero a x b) ▸ ha) hv
  have hout₂ : ∀ f u v, G.IsLink f u v → u ∈ V₂ → v ∉ V₂ → u = b := by
    intro f u v hf hu hv
    have hvS : v ∈ S := by_contra fun h => hv (hVS.subset ⟨hf.right_mem, h⟩)
    obtain rfl : f = e (Fin.last k) := hcut.subset
      ⟨hf.edge_mem, v, u, hf.symm, hvS, Set.disjoint_right.mp hSV₂ hu⟩
    rcases hf.eq_and_eq_or_eq_and_eq (hpath (Fin.last k)) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd (h.trans (pathVertex_last a x b) ▸ hb) hv
    · exact h.trans (pathVertex_last a x b)
  obtain ⟨q, hq, z, hz, hr⟩ := Graph.HasLiftedRankGrade.exists_finrank_eq₂ hG hV₁ hV₂
    (fun _ _ => Graph.exists_liftingRestrict_eq hV₁ ha hout₁)
    (fun _ _ => Graph.exists_liftingRestrict_eq hV₂ hb hout₂) h₁ h₂ hends
  set F := (PanelHingeFramework.ofNormals (k := m + 1) G G.endsOf
    (fun p => pencilConfigPointGrade q z p.1 p.2)).toBodyHinge with hFdef
  have hext : ∀ f u w, G.IsLink f u w → F.supportExtensor f ≠ 0 :=
    fun f u w hf => hq.1.supportExtensor_ne_zero_grade hends z hf
  -- `r X` is the rank of `G[X]` at `(q, z)`
  set r : Set α → ℤ := fun X => (Module.finrank K (Submodule.span K
    (⟨G.induce X, F.supportExtensor⟩ : BodyHingeFramework K (m + 1) α β).rigidityRows) : ℤ)
  have hr₁ : r V₁ = screwDim (m + 1) * ((V₁.ncard : ℤ) - 1) - (G.induce V₁).deficiency (m + 2) :=
    hr _ (Or.inl rfl)
  have hr₂ : r V₂ = screwDim (m + 1) * ((V₂.ncard : ℤ) - 1) - (G.induce V₂).deficiency (m + 2) :=
    hr _ (Or.inr rfl)
  -- the ranks: at least `D − 1` for each path body, and for the last bridge
  have hrankS : r V₁ + ((screwDim (m + 1) : ℤ) - 1) * k ≤ r S := by
    have := BodyHingeFramework.add_le_finrank_span_rigidityRows_induce_union_range_of_bridgePath
      F.supportExtensor hext hdisj hxV₁ hxV₂ hinj ha hb hpath
    zify [one_le_screwDim (k := m + 1)] at this
    exact this
  have hrank := BodyHingeFramework.le_finrank_span_rigidityRows_of_cut F (V₁ := S)
    (C := {e (Fin.last k)}) (by simp) hext (fun f hf => by rw [← hcut] at hf; exact hf.2)
  rw [Set.ncard_singleton, show V(F.graph) \ S = V₂ from hVS] at hrank
  zify [one_le_screwDim (k := m + 1)] at hrank
  -- the deficiencies: `1` for each path body, and for the last bridge
  have hdefS := Graph.deficiency_induce_union_range_of_bridgePath (n := m + 2) hdisj
    hxV₁ hxV₂ hinj ha hb hpath hsep
  have hSssub : S ⊂ V(G) := (Set.ssubset_iff_of_subset hSV).mpr
    ⟨b, hV₂ hb, fun h => Set.disjoint_left.mp hSV₂ h hb⟩
  have hdef := Graph.deficiency_eq_of_cutEdges_ncard_le_one (n := m + 2) hSssub
    (by rw [hcut, Set.ncard_singleton])
  rw [hcut, Set.ncard_singleton, hVS, hdefS,
    show (Graph.bodyBarDim (m + 2) : ℤ) = screwDim (m + 1) by
      exact_mod_cast Graph.bodyBarDim_add_one_eq_screwDim (m + 1)] at hdef
  -- the body counts
  have hcount : V(G).ncard = V₁.ncard + k + V₂.ncard := by
    rw [hcover, Set.ncard_union_eq hSV₂ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_range_of_injective hinj hxV₁]
  refine Graph.hasLiftedRankGrade_of_exists ⟨a, hV₁ ha⟩ _ hends hq hz (le_trans ?_ hrank)
  change _ ≤ r S + _ + r V₂
  rw [hdef, hcount]
  push_cast
  linarith

end CombinatorialRigidity.Molecular
