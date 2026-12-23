/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.TwoPencil
public import CombinatorialRigidity.Molecular.AlgebraicInduction.DeficiencyBound

/-!
# The loops, and the base, cut-edge and nonsimple cases of the reduction, in every dimension

The lemma on loops and three cases of the reduction in every dimension (`sec:pencil-reduction`,
`blueprint/src/chapter/pencil-reduction.tex`), for pencil realizations at the deficiency rank
(`HasGradedPencilRealization`) and adjacent-distinct ones (`HasGradedDistinctPencilRealization`):
the loops of a multigraph, given their hinges once its loopless part is realized; on at most two
bodies; at a cut crossed by at most one edge; and at parallel edges. Each hinge they place is the
hinge `C_B` of a two-dimensional subspace (`perpExtensor`, `EveryDimension/TwoPencil.lean`): at a
loop at `v`, of a `B ⊆ Π_v` through `b_v`; on two bodies, two independent ones through one normal;
at a cut edge, of the span of `b_u` and `g b_v` once the second side has been moved by the `g` of
`exists_reposition_planes`. The case at parallel edges contracts the subgraph induced on the two
ends of two of them, and reads the rank off the motions. The theorem is
`EveryDimension/Reduction.lean`. They serve
every `d ≥ 3`, `d = 3` included (grade `2`, read through `hasGradedPencilRealization_two_iff` and
`hasGradedDistinctPencilRealization_two_iff`, `lem:pencil-claims-three`).

## Main results

* `hasGradedPencilRealization_of_parallel`: `lem:pencil-reduction-parallel-edges`, with
  `BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify`, the rank after two bodies are
  identified.
* `hasGradedPencilRealization_of_forall_isLoopAt`: `lem:pencil-reduction-loops`.
* `hasGradedPencilRealization_of_ncard_le_two`,
  `hasGradedDistinctPencilRealization_of_ncard_le_two`: `lem:pencil-reduction-two-bodies`, both
  forms.
* `hasGradedPencilRealization_of_cutEdges`, `hasGradedDistinctPencilRealization_of_cutEdges`:
  `lem:pencil-reduction-cut`, both forms, from `exists_hasPencilPlaneRealization_of_cutEdges` and
  the glue `exists_hasPencilPlaneRealization_glue`.
* `exists_contragredient_linearEquiv`: every linear automorphism of `Kⁿ` has a contragredient (its
  inverse transpose), the move of the second side of a cut.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## The loops -/

/-- **The loops, in every dimension** (`lem:pencil-reduction-loops`): let every edge of `L` be a
loop of `G`. If `G ＼ L` has a pencil realization at the deficiency rank
(`HasGradedPencilRealization`), so does `G`. Keep the realization of `G ＼ L`, and give a loop of `L`
at `v` the hinge `C_B` of `B = span {b_v, c}` for some `c ∈ Π_v` independent of `b_v`
(`exists_mem_linearIndependent_pair`): nonzero, in the panel of `v` and through `Π_v^⊥`
(`perpExtensor_two_pencils`). The rows of a loop are zero (`BodyHingeFramework.hingeRow_self`), so
the rows span the same space, and deleting loops changes neither the bodies nor the deficiency
(`Graph.deficiency_deleteEdges_eq_of_forall_isLoopAt`). `Graph.graded_pencil_realization_theorem`
applies it once, with `L` the set of all loops of `G`, to the realization of the loopless `G ＼ L`
that the reduction gives. It holds at every grade `k` and every `n`. -/
theorem hasGradedPencilRealization_of_forall_isLoopAt {k n : ℕ} {G : Graph α β} {L : Set β}
    (hL : ∀ e ∈ L, ∃ v, G.IsLoopAt e v)
    (hrec : HasGradedPencilRealization K k n (G ＼ L)) :
    HasGradedPencilRealization K k n G := by
  classical
  have hdef := Graph.deficiency_deleteEdges_eq_of_forall_isLoopAt (n := n) hL
  obtain ⟨F', normal, plane, hreal', hrank'⟩ := hrec
  obtain ⟨⟨hF'g, hnormal_nz, hF'nz, hF'panel⟩, hdim, hmem, hF'through⟩ := hreal'
  have hV : V(G ＼ L) = V(G) := Graph.vertexSet_deleteEdges _ _
  -- At each body `v`, a hinge `C v = C_B` for a two-dimensional `B` with `b_v ∈ B ≤ Π_v`.
  have hC : ∀ v ∈ V(G), ∃ C : ScrewSpace K k, C ≠ 0 ∧ ExtensorInPanel C (normal v) ∧
      ExtensorThroughSubspace C (dotPerp (plane v)) := by
    intro v hv
    have hvG' : v ∈ V(G ＼ L) := hV ▸ hv
    obtain ⟨c, hc, hli⟩ := exists_mem_linearIndependent_pair (hnormal_nz v hvG')
      (by rw [hdim v hvG']; norm_num)
    have hBle : Submodule.span K {normal v, c} ≤ plane v := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hmem v hvG', hc⟩
    obtain ⟨hCne, hCpanel, -, hCthrough, -⟩ := perpExtensor_two_pencils
      (finrank_span_pair_eq_two hli) (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert _ _)) hBle hBle
    exact ⟨_, hCne, hCpanel, hCthrough⟩
  choose! C hCne hCpanel hCthrough using hC
  -- The body of each loop of `L`.
  choose w hw using hL
  set F : BodyHingeFramework K k α β :=
    { graph := G, supportExtensor := fun e => if h : e ∈ L then C (w e h)
        else F'.supportExtensor e } with hFdef
  have hFL : ∀ e (h : e ∈ L), F.supportExtensor e = C (w e h) := by
    intro e h; simp [hFdef, h]
  have hFne : ∀ e, e ∉ L → F.supportExtensor e = F'.supportExtensor e := by
    intro e h; simp [hFdef, h]
  have hlink' : ∀ e u v, G.IsLink e u v → e ∉ L → (G ＼ L).IsLink e u v :=
    fun e u v hl h => by rw [Graph.deleteEdges_isLink]; exact ⟨hl, h⟩
  have hreal : HasPencilPlaneRealization G F normal plane := by
    refine ⟨⟨rfl, fun v hv => hnormal_nz v (hV ▸ hv), fun e => ?_, fun e u v hl => ?_⟩,
      fun v hv => hdim v (hV ▸ hv), fun v hv => hmem v (hV ▸ hv), fun e u v hl => ?_⟩
    · by_cases h : e ∈ L
      · rw [hFL e h]; exact hCne _ (hw e h).left_mem
      · rw [hFne e h]; exact hF'nz e
    · by_cases h : e ∈ L
      · obtain ⟨rfl, rfl⟩ := (hw e h).eq_of_isLink hl
        rw [hFL e h]; exact ⟨hCpanel _ (hw e h).left_mem, hCpanel _ (hw e h).left_mem⟩
      · rw [hFne e h]; exact hF'panel e u v (hlink' e u v hl h)
    · by_cases h : e ∈ L
      · obtain ⟨rfl, rfl⟩ := (hw e h).eq_of_isLink hl
        rw [hFL e h]; exact ⟨hCthrough _ (hw e h).left_mem, hCthrough _ (hw e h).left_mem⟩
      · rw [hFne e h]; exact hF'through e u v (hlink' e u v hl h)
  -- The rank: the rows of a loop are zero, so the span of the rows is unchanged.
  have hspan_eq : Submodule.span K F.rigidityRows = Submodule.span K F'.rigidityRows := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro φ ⟨e, u, v, hlink, r, hr, rfl⟩
      by_cases h : e ∈ L
      · obtain ⟨hvu, hvv⟩ := (hw e h).eq_of_isLink hlink
        rw [← hvu, ← hvv, BodyHingeFramework.hingeRow_self]
        exact Submodule.zero_mem _
      · have hr' : r ∈ F'.hingeRowBlock e := by
          rwa [BodyHingeFramework.hingeRowBlock, ← hFne e h]
        exact Submodule.subset_span ⟨e, u, v, hF'g ▸ hlink' e u v hlink h, r, hr', rfl⟩
    · rw [Submodule.span_le]
      rintro φ ⟨e, u, v, hlink, r, hr, rfl⟩
      have hlinkGL : (G ＼ L).IsLink e u v := hF'g ▸ hlink
      rw [Graph.deleteEdges_isLink] at hlinkGL
      have hr' : r ∈ F.hingeRowBlock e := by
        rwa [BodyHingeFramework.hingeRowBlock, hFne e hlinkGL.2]
      exact Submodule.subset_span ⟨e, u, v, hlinkGL.1, r, hr', rfl⟩
  refine ⟨F, normal, plane, hreal, ?_⟩
  rw [hspan_eq, hrank', hV, hdef]

/-! ## The base case -/

/-- **A three-dimensional subspace through `e₀` and `e₁`** (a step of
`lem:pencil-reduction-two-bodies`): for `k ≥ 1`, the span of the first three standard basis vectors
of `K^(k+2)`, which are independent, has dimension three and contains `e₀ = Pi.single 0 1` and
`e₁ = Pi.single 1 1`. -/
theorem exists_plane_single_zero_one {k : ℕ} [NeZero k] :
    ∃ P : Submodule K (Fin (k + 2) → K), Module.finrank K P = 3 ∧
      (Pi.single 0 1 : Fin (k + 2) → K) ∈ P ∧ (Pi.single 1 1 : Fin (k + 2) → K) ∈ P := by
  have h3 : 3 ≤ k + 2 := by have := NeZero.pos k; omega
  set f : Fin 3 → Fin (k + 2) → K := fun i => Pi.basisFun K (Fin (k + 2)) (Fin.castLE h3 i)
  have hf : LinearIndependent K f :=
    (Pi.basisFun K (Fin (k + 2))).linearIndependent.comp _ (Fin.castLE_injective h3)
  refine ⟨Submodule.span K (Set.range f), by rw [finrank_span_eq_card hf, Fintype.card_fin],
    Submodule.subset_span ⟨0, ?_⟩, Submodule.subset_span ⟨1, ?_⟩⟩
  · simp only [f, Pi.basisFun_apply]; rfl
  · simp only [f, Pi.basisFun_apply]; rfl

/-- **The edges of a loopless graph on at most two bodies join its two bodies** (a step of
`lem:pencil-reduction-two-bodies`): if `G` is loopless, has at most two bodies and an edge, then it
has exactly two bodies `x ≠ y`, and every edge links `x` and `y`. -/
theorem exists_pair_of_ncard_le_two_of_edgeSet_nonempty {G : Graph α β} [Finite α]
    (hloop : G.Loopless) (hV2 : V(G).ncard ≤ 2) (hE : E(G).Nonempty) :
    ∃ x y, x ≠ y ∧ V(G) = {x, y} ∧ ∀ f ∈ E(G), G.IsLink f x y := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨p, q, hpq⟩ := G.exists_isLink_of_mem_edgeSet he
  have hne : p ≠ q := hpq.ne
  have hV : V(G) = {p, q} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rw [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hpq.left_mem, hpq.right_mem⟩
    · rw [Set.ncard_pair hne]; exact hV2
  refine ⟨p, q, hne, hV, fun f hf => ?_⟩
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hf
  have ha : a ∈ V(G) := hab.left_mem
  have hb : b ∈ V(G) := hab.right_mem
  rw [hV] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab.ne
  · exact hab
  · exact hab.symm
  · exact absurd rfl hab.ne

/-- **At most two bodies, in every dimension** (`lem:pencil-reduction-two-bodies`, at the deficiency
rank): every loopless multigraph with one or two bodies has a pencil realization at the deficiency
rank (`HasGradedPencilRealization`). Every body gets the normal `b = e₀` and a three-dimensional
`Π ∋ b` (`exists_plane_single_zero_one`), and the edges the hinges `C₁ = C_{B₁}` and `C₂ = C_{B₂}`
of two different planes through `b` in `Π` (`exists_two_planes_of_mem`), which lie in the panel of
`b`, pass through `Π^⊥` and are independent (`perpExtensor_two_pencils`,
`linearIndependent_perpExtensor_pair`). With no edge, the rank and the target are `0`
(`Graph.deficiency_of_edgeSet_empty`). With one edge, which gets `C₁`, the rank is `D − 1`
(`finrank_span_rigidityRows_of_single_edge`). With two edges or more, one gets `C₁` and the others
`C₂`: the deficiency is `0`, as that of two of the edges is and adding edges on the same bodies
does not raise it (`Graph.isKDof_zero_of_vertexSet_eq_pair`), and the two bodies are rigid
(`BodyHingeFramework.theorem_55_base`, `lem:theorem-55-base`), so the rank is `D`. It holds at every
`m`, that is in every dimension `d ≥ 2`. -/
theorem hasGradedPencilRealization_of_ncard_le_two [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} (hloop : G.Loopless) (hne : V(G).Nonempty) (hV2 : V(G).ncard ≤ 2) :
    HasGradedPencilRealization K (m + 1) (m + 2) G := by
  classical
  have hn : Graph.bodyBarDim (m + 2) = screwDim (m + 1) := Graph.bodyBarDim_add_one_eq_screwDim _
  -- one normal `b`, one subspace `P`, and two independent hinges `C₁`, `C₂`
  set b : Fin (m + 1 + 2) → K := Pi.single 0 1
  have hb : b ≠ 0 := fun h => by simpa [b] using congr_fun h 0
  obtain ⟨P, hP3, hbP, -⟩ := exists_plane_single_zero_one (K := K) (k := m + 1)
  obtain ⟨B₁, B₂, hB₁, hB₂, hb₁, hb₂, hB₁P, hB₂P, hB₁₂⟩ := exists_two_planes_of_mem hb hbP hP3
  obtain ⟨hC₁, hC₁p, -, hC₁t, -⟩ := perpExtensor_two_pencils hB₁ hb₁ hb₁ hB₁P hB₁P
  obtain ⟨hC₂, hC₂p, -, hC₂t, -⟩ := perpExtensor_two_pencils hB₂ hb₂ hb₂ hB₂P hB₂P
  have hli := linearIndependent_perpExtensor_pair hB₁ hB₂ hB₁₂
  set C₁ := perpExtensor (k := m + 1) B₁
  set C₂ := perpExtensor (k := m + 1) B₂
  -- every framework on `G` with hinges `C₁` and `C₂` is a pencil realization
  have hreal : ∀ ext : β → ScrewSpace K (m + 1), (∀ e, ext e = C₁ ∨ ext e = C₂) →
      HasPencilPlaneRealization G ⟨G, ext⟩ (fun _ => b) (fun _ => P) := by
    intro ext hext
    refine ⟨⟨rfl, fun _ _ => hb, fun e => ?_, fun e _ _ _ => ?_⟩, fun _ _ => hP3, fun _ _ => hbP,
      fun e _ _ _ => ?_⟩ <;> rcases hext e with h | h <;> simp only [h]
    exacts [hC₁, hC₂, ⟨hC₁p, hC₁p⟩, ⟨hC₂p, hC₂p⟩, ⟨hC₁t, hC₁t⟩, ⟨hC₂t, hC₂t⟩]
  by_cases hE : E(G) = ∅
  · -- no edge: rank `0`, and the target is `0`
    have hrows : (⟨G, fun _ => C₁⟩ : BodyHingeFramework K (m + 1) α β).rigidityRows = ∅ := by
      ext φ; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨e, u, v, hlink, -⟩
      have := hlink.edge_mem; rw [hE] at this; exact this
    refine ⟨⟨G, fun _ => C₁⟩, _, _, hreal _ fun _ => Or.inl rfl, ?_⟩
    rw [hrows, Submodule.span_empty, finrank_bot, Graph.deficiency_of_edgeSet_empty hE, hn]
    push_cast; ring
  obtain ⟨x, y, hxy, hVG, hlinks⟩ :=
    exists_pair_of_ncard_le_two_of_edgeSet_nonempty hloop hV2 (Set.nonempty_iff_ne_empty.2 hE)
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hE
  set F : BodyHingeFramework K (m + 1) α β :=
    ⟨G, fun e' => if e' = e then C₁ else C₂⟩ with hF
  have hFreal := hreal F.supportExtensor fun e' => by
    simp only [F]; split_ifs <;> simp
  have hFe : F.supportExtensor e = C₁ := by simp [F]
  refine ⟨F, _, _, hFreal, ?_⟩
  rcases (show E(G).ncard = 1 ∨ 2 ≤ E(G).ncard by
    have := (Set.nonempty_of_mem he).ncard_pos; omega) with hE1 | hge2
  · -- one edge: rank `D − 1`
    have hEe : E(G) = {e} := by
      obtain ⟨e', he'⟩ := Set.ncard_eq_one.mp hE1
      rw [he'] at he ⊢; rw [Set.mem_singleton_iff.1 he]
    exact finrank_span_rigidityRows_of_single_edge rfl hxy (hlinks e he) hVG hEe (hFe ▸ hC₁)
  · -- two edges or more: deficiency `0`, rank `D`
    obtain ⟨f, hf, hfe⟩ : ∃ f ∈ E(G), f ≠ e := by
      by_contra! h
      have : E(G) ⊆ {e} := fun f hf => h f hf
      have := Set.ncard_le_ncard this (Set.finite_singleton e)
      rw [Set.ncard_singleton] at this; omega
    have hFf : F.supportExtensor f = C₂ := by simp [F, hfe]
    have hl_e := hlinks e he
    have hl_f := hlinks f hf
    have hdef0 : G.deficiency (m + 2) = 0 :=
      Graph.isKDof_zero_of_vertexSet_eq_pair (by
        have := Graph.three_le_bodyBarDim_of_two_le (n := m + 2) (by omega); omega)
        hxy hl_e hl_f hfe.symm hVG
    have hgen : LinearIndependent K ![F.supportExtensor e, F.supportExtensor f] := by
      rw [hFe, hFf]; exact hli
    have hrigV : F.IsInfinitesimallyRigidOn F.graph.vertexSet := by
      rw [show F.graph.vertexSet = {x, y} from hVG]; exact F.theorem_55_base hgen hl_e hl_f
    have hB1 := (F.isInfinitesimallyRigidOn_vertexSet_iff_finrank_span_rigidityRows hne).mp hrigV
    rw [show F.graph.vertexSet = V(G) from rfl, hVG, Set.ncard_pair hxy] at hB1
    rw [hB1, hVG, Set.ncard_pair hxy, hdef0]
    push_cast; ring

/-- **At most two bodies, adjacent-distinct** (`lem:pencil-reduction-two-bodies`, its second claim):
every simple multigraph with one or two bodies has an adjacent-distinct pencil realization at the
deficiency rank (`HasGradedDistinctPencilRealization`). It has at most one edge. With none, the
realization of `hasGradedPencilRealization_of_ncard_le_two` has no link. With one edge `xy`, give
`x` the normal `e₀`, `y` the normal `e₁`, every body a three-dimensional `Π` containing both
(`exists_plane_single_zero_one`), and the edge the hinge `C_B` of `B = span {e₀, e₁}`
(`perpExtensor_two_pencils`); the rank is `D − 1` (`finrank_span_rigidityRows_of_single_edge`). -/
theorem hasGradedDistinctPencilRealization_of_ncard_le_two [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} (hS : G.Simple) (hne : V(G).Nonempty) (hV2 : V(G).ncard ≤ 2) :
    HasGradedDistinctPencilRealization K (m + 1) (m + 2) G := by
  classical
  by_cases hE : E(G) = ∅
  · obtain ⟨F, normal, plane, h, hrank⟩ :=
      hasGradedPencilRealization_of_ncard_le_two (K := K) (m := m) hS.toLoopless hne hV2
    refine ⟨F, normal, plane, h, fun e u v hl => ?_, hrank⟩
    have := hl.edge_mem; rw [hE] at this; exact this.elim
  obtain ⟨x, y, hxy, hVG, hlinks⟩ := exists_pair_of_ncard_le_two_of_edgeSet_nonempty
    hS.toLoopless hV2 (Set.nonempty_iff_ne_empty.2 hE)
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hE
  have hEe : E(G) = {e} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨he, fun f hf => ?_⟩
    exact hS.eq_of_isLink (hlinks f hf) (hlinks e he)
  -- independent normals `e₀` at `x` and `e₁` at `y`, one subspace `P` containing both
  set b₀ : Fin (m + 1 + 2) → K := Pi.single 0 1
  set b₁ : Fin (m + 1 + 2) → K := Pi.single 1 1
  have hli : LinearIndependent K ![b₀, b₁] := linearIndependent_single_zero_one
  obtain ⟨P, hP3, hb₀P, hb₁P⟩ := exists_plane_single_zero_one (K := K) (k := m + 1)
  set B := Submodule.span K {b₀, b₁}
  have hBP : B ≤ P := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hb₀P, hb₁P⟩
  have hb₀B : b₀ ∈ B := Submodule.subset_span (Set.mem_insert _ _)
  have hb₁B : b₁ ∈ B := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨hC, hC₀, hC₁, hCt, -⟩ := perpExtensor_two_pencils (finrank_span_pair_eq_two hli)
    hb₀B hb₁B hBP hBP
  set normal : α → Fin (m + 1 + 2) → K := fun z => if z = x then b₀ else b₁
  have hnB : ∀ z, normal z ∈ B := fun z => by
    simp only [normal]; split_ifs; exacts [hb₀B, hb₁B]
  have hnpanel : ∀ z, ExtensorInPanel (perpExtensor B) (normal z) := fun z => by
    simp only [normal]; split_ifs; exacts [hC₀, hC₁]
  set F : BodyHingeFramework K (m + 1) α β := ⟨G, fun _ => perpExtensor B⟩
  refine ⟨F, normal, fun _ => P, ⟨⟨rfl, fun z _ => ?_, fun _ => hC,
    fun _ u v _ => ⟨hnpanel u, hnpanel v⟩⟩, fun _ _ => hP3, fun z _ => hBP (hnB z),
    fun _ _ _ _ => ⟨hCt, hCt⟩⟩, fun f u v hl => ?_,
    finrank_span_rigidityRows_of_single_edge rfl hxy (hlinks e he) hVG hEe hC⟩
  · simp only [normal]; split_ifs
    · exact hli.ne_zero 0
    · simpa using hli.ne_zero 1
  · rcases hl.eq_and_eq_or_eq_and_eq (hlinks f hl.edge_mem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [normal, hxy.symm] using hli
    · simpa [normal, hxy.symm] using LinearIndependent.pair_symm_iff.mp hli

/-! ## The cut-edge case

Every linear automorphism `g` of `Kⁿ` has a contragredient `h`, its inverse transpose, with
`g x ⬝ᵥ h y = x ⬝ᵥ y` (`exists_contragredient_linearEquiv`). The cut-edge cases in every dimension
move one side of a cut by `g` and its hinges by the screw map of `h` (here and in
`EveryDimension/LiftCutEdge.lean`). The choice of `g` is `exists_reposition_planes`
(`lem:pencil-move-one-side`, `EveryDimension/TwoPencil.lean`). -/

/-- **Every linear automorphism of `Kⁿ` has a contragredient** (used with
`lem:pencil-realization-linear-map` at a cut edge): for
`g : Kⁿ ≃ₗ Kⁿ` there is a linear automorphism `h` with `g x ⬝ᵥ h y = x ⬝ᵥ y` for all `x, y`, the
inverse transpose of `g`: with `A = LinearMap.toMatrix' g`, `h` is `Matrix.toLinearEquiv'` of
`(A⁻¹)ᵀ`. `contragredient` (`MeetHyperplanes.lean`) gives the same map as a linear map; the moves
of a pencil realization in every dimension
(`hasPencilPlaneRealization_mapExtensor_screwEquivOfLinearEquiv`) take `h` as a linear equivalence,
which keeps the hinges nonzero. -/
theorem exists_contragredient_linearEquiv {n : ℕ} (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    ∃ h : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ x y : Fin n → K, g x ⬝ᵥ h y = x ⬝ᵥ y := by
  set A : Matrix (Fin n) (Fin n) K :=
    LinearMap.toMatrix' (g : (Fin n → K) →ₗ[K] (Fin n → K)) with hA
  have hrinv : A * LinearMap.toMatrix' (g.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 := by
    rw [hA, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hAu : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hrinv
  have : Invertible ((A⁻¹)ᵀ) :=
    ((A⁻¹)ᵀ).invertibleOfIsUnitDet (by
      rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero (isUnit_iff_ne_zero.mp hAu))
  refine ⟨Matrix.toLinearEquiv' ((A⁻¹)ᵀ) inferInstance, fun x y => ?_⟩
  have hgx : g x = A *ᵥ x := (LinearMap.toMatrix'_mulVec _ x).symm
  have hhy : Matrix.toLinearEquiv' ((A⁻¹)ᵀ) inferInstance y = (A⁻¹)ᵀ *ᵥ y := rfl
  rw [hgx, hhy, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hAu, Matrix.one_mulVec]

open Classical in
/-- **Gluing pencil realizations across a cut, in every dimension** (a step of
`lem:pencil-reduction-cut`): let `V₁ ⊂ V(G)` be nonempty and crossed by at most one edge, and
`V₂ = V(G) \ V₁`. Pencil realizations of `G[V₁]` and `G[V₂]` whose rows span at least their
deficiency ranks, and a nonzero hinge `C` in the panels of both ends of every link from `V₁` to
`V₂` and through the orthogonals of both subspaces, glue to a pencil realization of `G` at the
deficiency rank: each side's hinges on its own links, `C` on every other label, and each body's
normal and subspace from its own side. The rank is `finrank_span_rigidityRows_cutEdge_eq`
(`lem:block-rank-cut` and `lem:relative-deficiency-rank-bound`), with the deficiency split
`Graph.deficiency_eq_of_cutEdges_ncard_le_one` (`lem:cut-edge-decomposition` (1)). -/
theorem exists_hasPencilPlaneRealization_glue [Finite α] [Finite β] {k n : ℕ} (hk : 1 ≤ k)
    (hn : Graph.bodyBarDim n = screwDim k)
    {G : Graph α β} {V₁ : Set α} (hssub : V₁ ⊂ V(G)) (hne : V₁.Nonempty)
    (hcut : (G.cutEdges V₁).ncard ≤ 1)
    {F₁ F₂ : BodyHingeFramework K k α β} {normal₁ normal₂ : α → Fin (k + 2) → K}
    {plane₁ plane₂ : α → Submodule K (Fin (k + 2) → K)}
    (h₁ : HasPencilPlaneRealization (G.induce V₁) F₁ normal₁ plane₁)
    (h₂ : HasPencilPlaneRealization (G.induce (V(G) \ V₁)) F₂ normal₂ plane₂)
    (hlb₁ : screwDim k * ((V₁.ncard : ℤ) - 1) - (G.induce V₁).deficiency n
      ≤ (Module.finrank K (Submodule.span K F₁.rigidityRows) : ℤ))
    (hlb₂ : screwDim k * (((V(G) \ V₁).ncard : ℤ) - 1) - (G.induce (V(G) \ V₁)).deficiency n
      ≤ (Module.finrank K (Submodule.span K F₂.rigidityRows) : ℤ))
    {C : ScrewSpace K k} (hC : C ≠ 0)
    (hcross : ∀ e u v, G.IsLink e u v → u ∈ V₁ → v ∉ V₁ →
      ExtensorInPanel C (normal₁ u) ∧ ExtensorInPanel C (normal₂ v) ∧
      ExtensorThroughSubspace C (dotPerp (plane₁ u)) ∧
      ExtensorThroughSubspace C (dotPerp (plane₂ v))) :
    ∃ F : BodyHingeFramework K k α β,
      HasPencilPlaneRealization G F (fun v => if v ∈ V₁ then normal₁ v else normal₂ v)
        (fun v => if v ∈ V₁ then plane₁ v else plane₂ v) ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim k * ((V(G).ncard : ℤ) - 1) - G.deficiency n := by
  classical
  set V₂ := V(G) \ V₁ with hV₂def
  obtain ⟨⟨hF₁g, hn₁nz, hS₁nz, hpanel₁⟩, hd₁, hm₁, hthrough₁⟩ := h₁
  obtain ⟨⟨hF₂g, hn₂nz, hS₂nz, hpanel₂⟩, hd₂, hm₂, hthrough₂⟩ := h₂
  set extF : β → ScrewSpace K k := fun e =>
    if ∃ a b, (G.induce V₁).IsLink e a b then F₁.supportExtensor e
    else if ∃ a b, (G.induce V₂).IsLink e a b then F₂.supportExtensor e else C
  refine ⟨⟨G, extF⟩, ⟨⟨rfl, fun v hv => ?_, fun e => ?_, fun e u v hl => ?_⟩, fun v hv => ?_,
    fun v hv => ?_, fun e u v hl => ?_⟩, ?_⟩
  · by_cases h : v ∈ V₁
    · simp only [h, ↓reduceIte]; exact hn₁nz v h
    · simp only [h, ↓reduceIte]; exact hn₂nz v ⟨hv, h⟩
  · simp only [extF]
    split_ifs
    exacts [hS₁nz e, hS₂nz e, hC]
  rotate_left
  · beta_reduce
    by_cases h : v ∈ V₁
    · rw [ite_eq_left h]; exact hd₁ v h
    · rw [ite_eq_right h]; exact hd₂ v ⟨hv, h⟩
  · by_cases h : v ∈ V₁
    · simp only [h, ↓reduceIte]; exact hm₁ v h
    · simp only [h, ↓reduceIte]; exact hm₂ v ⟨hv, h⟩
  rotate_left
  · -- the rank
    have hVcard : V₁.ncard + V₂.ncard = V(G).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_right (Set.toFinite V₁) (Set.toFinite V₂),
        Set.union_sdiff_cancel hssub.subset]
    have hagree₁ : ∀ e u v, (G.induce V₁).IsLink e u v → extF e = F₁.supportExtensor e :=
      fun e u v hl => by
        simp only [extF, Graph.exists_isLink_of_mem_edgeSet hl.edge_mem, ↓reduceIte]
    have hagree₂ : ∀ e u v, (G.induce V₂).IsLink e u v → extF e = F₂.supportExtensor e :=
      fun e u v hl => by
        have hnotE₁ : ¬ ∃ a b, (G.induce V₁).IsLink e a b :=
          fun ⟨a, b, hlab⟩ => absurd (mem_of_induce_isLink_left hl.1 hlab) hl.2.1.2
        simp only [extF, hnotE₁, ↓reduceIte, Graph.exists_isLink_of_mem_edgeSet hl.edge_mem]
    exact finrank_span_rigidityRows_cutEdge_eq hk hn rfl ⟨G, extF⟩ rfl hV₂def hcut
      (fun e _ _ _ => by simp only [extF]; split_ifs; exacts [hS₁nz e, hS₂nz e, hC])
      ⟨hne.some, hssub.subset hne.some_mem⟩ hVcard
      (Graph.deficiency_eq_of_cutEdges_ncard_le_one hssub hcut)
      (span_rigidityRows_eq_of_supportExtensor_agree extF F₁ hF₁g hagree₁)
      (span_rigidityRows_eq_of_supportExtensor_agree extF F₂ hF₂g hagree₂)
      hlb₁ hlb₂
  all_goals
    simp only [extF]
    by_cases hE₁ : ∃ a b, (G.induce V₁).IsLink e a b
    · obtain ⟨a, b, hlab⟩ := id hE₁
      have hu₁ : u ∈ V₁ := mem_of_induce_isLink_left hl hlab
      have hv₁ : v ∈ V₁ := mem_of_induce_isLink_right hl hlab
      have hl' : (G.induce V₁).IsLink e u v := (Graph.induce_isLink G V₁ e u v).mpr ⟨hl, hu₁, hv₁⟩
      simp only [hu₁, hv₁, hE₁, ↓reduceIte]
      first | exact hpanel₁ e u v hl' | exact hthrough₁ e u v hl'
    · by_cases hE₂ : ∃ a b, (G.induce V₂).IsLink e a b
      · obtain ⟨a, b, hlab⟩ := id hE₂
        have hu₂ : u ∈ V₂ := mem_of_induce_isLink_left hl hlab
        have hv₂ : v ∈ V₂ := mem_of_induce_isLink_right hl hlab
        have hl' : (G.induce V₂).IsLink e u v :=
          (Graph.induce_isLink G V₂ e u v).mpr ⟨hl, hu₂, hv₂⟩
        simp only [hE₁, hu₂.2, hv₂.2, hE₂, ↓reduceIte]
        first | exact hpanel₂ e u v hl' | exact hthrough₂ e u v hl'
      · simp only [hE₁, hE₂, ↓reduceIte]
        by_cases hu₁ : u ∈ V₁
        · have hv₁ : v ∉ V₁ := fun hv₁ => hE₁ ⟨u, v,
            (Graph.induce_isLink G V₁ e u v).mpr ⟨hl, hu₁, hv₁⟩⟩
          obtain ⟨h1, h2, h3, h4⟩ := hcross e u v hl hu₁ hv₁
          simp only [hu₁, hv₁, ↓reduceIte]
          first | exact ⟨h1, h2⟩ | exact ⟨h3, h4⟩
        · have hv₁ : v ∈ V₁ := by
            by_contra hv₁
            exact hE₂ ⟨u, v, (Graph.induce_isLink G V₂ e u v).mpr
              ⟨hl, ⟨hl.left_mem, hu₁⟩, ⟨hl.right_mem, hv₁⟩⟩⟩
          obtain ⟨h1, h2, h3, h4⟩ := hcross e v u hl.symm hv₁ hu₁
          simp only [hu₁, hv₁, ↓reduceIte]
          first | exact ⟨h2, h1⟩ | exact ⟨h4, h3⟩

/-- **The cut-edge case, both forms at once** (the step of `lem:pencil-reduction-cut` that its two
forms share): pencil realizations of the two sides of a cut crossed by at most one edge, at their
deficiency ranks, give one of `G`, whose normals are independent at every link when those of the
two sides are. If an edge `uv` crosses, move the second side by the `g` of
`exists_reposition_planes` and its inverse transpose `h` (`exists_contragredient_linearEquiv`,
`hasPencilPlaneRealization_mapExtensor_screwEquivOfLinearEquiv`), after which `b_u` and `g b_v`
are independent and span a plane `B ⊆ Π_u ∩ g Π_v`, and give the edge `C_B`
(`perpExtensor_two_pencils`); if none crosses, the identity and any nonzero hinge. The sides then
glue (`exists_hasPencilPlaneRealization_glue`). The moved side keeps its rank and its independent
normals, and the crossing edge's normals are independent. -/
theorem exists_hasPencilPlaneRealization_of_cutEdges [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} {V₁ : Set α} (hssub : V₁ ⊂ V(G)) (hne : V₁.Nonempty)
    (hcut : (G.cutEdges V₁).ncard ≤ 1)
    {F₁ F₂ : BodyHingeFramework K (m + 1) α β} {normal₁ normal₂ : α → Fin (m + 1 + 2) → K}
    {plane₁ plane₂ : α → Submodule K (Fin (m + 1 + 2) → K)}
    (h₁ : HasPencilPlaneRealization (G.induce V₁) F₁ normal₁ plane₁)
    (hr₁ : (Module.finrank K (Submodule.span K F₁.rigidityRows) : ℤ)
      = screwDim (m + 1) * ((V(G.induce V₁).ncard : ℤ) - 1) - (G.induce V₁).deficiency (m + 2))
    (h₂ : HasPencilPlaneRealization (G.induce (V(G) \ V₁)) F₂ normal₂ plane₂)
    (hr₂ : (Module.finrank K (Submodule.span K F₂.rigidityRows) : ℤ)
      = screwDim (m + 1) * ((V(G.induce (V(G) \ V₁)).ncard : ℤ) - 1)
        - (G.induce (V(G) \ V₁)).deficiency (m + 2)) :
    ∃ (F : BodyHingeFramework K (m + 1) α β) (normal : α → Fin (m + 1 + 2) → K)
      (plane : α → Submodule K (Fin (m + 1 + 2) → K)),
      HasPencilPlaneRealization G F normal plane ∧
      ((∀ e u v, (G.induce V₁).IsLink e u v → LinearIndependent K ![normal₁ u, normal₁ v]) →
        (∀ e u v, (G.induce (V(G) \ V₁)).IsLink e u v →
          LinearIndependent K ![normal₂ u, normal₂ v]) →
        ∀ e u v, G.IsLink e u v → LinearIndependent K ![normal u, normal v]) ∧
      (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
        = screwDim (m + 1) * ((V(G).ncard : ℤ) - 1) - G.deficiency (m + 2) := by
  classical
  set V₂ := V(G) \ V₁
  obtain ⟨u₀, hu₀⟩ := hne
  -- The move `g` of the second side (with `h`, `h x ⬝ g y = x ⬝ y`) and the hinge `C` of the
  -- crossing link: the identity and any nonzero hinge when no edge crosses; otherwise the move of
  -- `lem:pencil-move-one-side` and the hinge `C_B` of `B = span {b_u, g b_v}`.
  obtain ⟨g, h, hgh, C, hCne, hcross⟩ : ∃ g h : (Fin (m + 1 + 2) → K) ≃ₗ[K] (Fin (m + 1 + 2) → K),
      (∀ x y, h x ⬝ᵥ g y = x ⬝ᵥ y) ∧ ∃ C : ScrewSpace K (m + 1), C ≠ 0 ∧
      ∀ e u v, G.IsLink e u v → u ∈ V₁ → v ∉ V₁ →
        (ExtensorInPanel C (normal₁ u) ∧ ExtensorInPanel C (g (normal₂ v)) ∧
          ExtensorThroughSubspace C (dotPerp (plane₁ u)) ∧
          ExtensorThroughSubspace C (dotPerp ((plane₂ v).map
            (g : (Fin (m + 1 + 2) → K) →ₗ[K] (Fin (m + 1 + 2) → K))))) ∧
        LinearIndependent K ![normal₁ u, g (normal₂ v)] := by
    rcases Set.eq_empty_or_nonempty (G.cutEdges V₁) with hC0 | ⟨e_c, he_c⟩
    · refine ⟨LinearEquiv.refl K _, LinearEquiv.refl K _, fun _ _ => rfl,
        panelSupportExtensor (Pi.single 0 1) (Pi.single 1 1),
        (panelSupportExtensor_ne_zero_iff _ _).2 linearIndependent_single_zero_one,
        fun e u v hl hu hv => ?_⟩
      have hmem : e ∈ G.cutEdges V₁ := ⟨hl.edge_mem, u, v, hl, hu, hv⟩
      simp [hC0] at hmem
    · obtain ⟨-, u_c, v_c, hl_c, hu_c, hv_c⟩ := he_c
      have hv_c₂ : v_c ∈ V₂ := ⟨hl_c.right_mem, hv_c⟩
      obtain ⟨g, hli, hbu, hgbv⟩ := exists_reposition_planes (h₁.1.2.1 u_c hu_c)
        (h₂.1.2.1 v_c hv_c₂) (h₁.2.1 u_c hu_c) (h₂.2.1 v_c hv_c₂) (h₁.2.2.1 u_c hu_c)
        (h₂.2.2.1 v_c hv_c₂)
      obtain ⟨h', hgh'⟩ := exists_contragredient_linearEquiv g
      have hBle : Submodule.span K {normal₁ u_c, g (normal₂ v_c)} ≤
          plane₁ u_c ⊓ (plane₂ v_c).map (g : (Fin (m + 1 + 2) → K) →ₗ[K] _) := by
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hbu, hgbv⟩
      obtain ⟨hCne, hCu, hCv, hCtu, hCtv⟩ := perpExtensor_two_pencils
        (finrank_span_pair_eq_two hli) (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) (hBle.trans inf_le_left)
        (hBle.trans inf_le_right)
      refine ⟨g, h', fun x y => by rw [dotProduct_comm, hgh', dotProduct_comm], _, hCne,
        fun e u v hl hu hv => ?_⟩
      obtain ⟨-, rfl, rfl⟩ := Graph.eq_and_eq_of_isLink_crossing hl_c hu_c hv_c hcut hl hu hv
      exact ⟨⟨hCu, hCv, hCtu, hCtv⟩, hli⟩
  -- Move the second side by `g`, and glue.
  obtain ⟨h₂', hrank₂', hli₂'⟩ := hasPencilPlaneRealization_mapExtensor_screwEquivOfLinearEquiv
    g h hgh h₂
  obtain ⟨F, hreal, hrank⟩ := exists_hasPencilPlaneRealization_glue (by omega)
    (Graph.bodyBarDim_add_one_eq_screwDim (m + 1)) hssub ⟨u₀, hu₀⟩ hcut h₁ h₂'
    (hr₁ ▸ le_rfl) (by rw [hrank₂', hr₂]; exact le_rfl) hCne
    (fun e u v hl hu hv => (hcross e u v hl hu hv).1)
  refine ⟨F, _, _, hreal, fun hd₁ hd₂ e u v hl => ?_, hrank⟩
  by_cases hE₁ : ∃ a b, (G.induce V₁).IsLink e a b
  · obtain ⟨a, b, hlab⟩ := hE₁
    have hu₁ : u ∈ V₁ := mem_of_induce_isLink_left hl hlab
    have hv₁ : v ∈ V₁ := mem_of_induce_isLink_right hl hlab
    simp only [hu₁, hv₁, ↓reduceIte]
    exact hd₁ e u v ((Graph.induce_isLink G V₁ e u v).mpr ⟨hl, hu₁, hv₁⟩)
  · by_cases hE₂ : ∃ a b, (G.induce V₂).IsLink e a b
    · obtain ⟨a, b, hlab⟩ := hE₂
      have hu₂ : u ∈ V₂ := mem_of_induce_isLink_left hl hlab
      have hv₂ : v ∈ V₂ := mem_of_induce_isLink_right hl hlab
      simp only [hu₂.2, hv₂.2, ↓reduceIte]
      exact hli₂' u v (hd₂ e u v ((Graph.induce_isLink G V₂ e u v).mpr ⟨hl, hu₂, hv₂⟩))
    · by_cases hu₁ : u ∈ V₁
      · have hv₁ : v ∉ V₁ := fun hv₁ =>
          hE₁ ⟨u, v, (Graph.induce_isLink G V₁ e u v).mpr ⟨hl, hu₁, hv₁⟩⟩
        simp only [hu₁, hv₁, ↓reduceIte]
        exact (hcross e u v hl hu₁ hv₁).2
      · have hv₁ : v ∈ V₁ := by
          by_contra hv₁
          exact hE₂ ⟨u, v, (Graph.induce_isLink G V₂ e u v).mpr
            ⟨hl, ⟨hl.left_mem, hu₁⟩, ⟨hl.right_mem, hv₁⟩⟩⟩
        simp only [hu₁, hv₁, ↓reduceIte]
        exact LinearIndependent.pair_symm_iff.mp (hcross e v u hl.symm hv₁ hu₁).2

/-- **The cut-edge case, in every dimension** (`lem:pencil-reduction-cut`, at the deficiency rank):
if at most one edge crosses a nonempty `V₁ ⊂ V(G)`, and `G[V₁]` and `G[V(G) \ V₁]` have pencil
realizations at the deficiency rank (`HasGradedPencilRealization`), so does `G`
(`exists_hasPencilPlaneRealization_of_cutEdges`). -/
theorem hasGradedPencilRealization_of_cutEdges [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} {V₁ : Set α} (hssub : V₁ ⊂ V(G)) (hne : V₁.Nonempty)
    (hcut : (G.cutEdges V₁).ncard ≤ 1)
    (h₁ : HasGradedPencilRealization K (m + 1) (m + 2) (G.induce V₁))
    (h₂ : HasGradedPencilRealization K (m + 1) (m + 2) (G.induce (V(G) \ V₁))) :
    HasGradedPencilRealization K (m + 1) (m + 2) G := by
  obtain ⟨F₁, normal₁, plane₁, h₁, hr₁⟩ := h₁
  obtain ⟨F₂, normal₂, plane₂, h₂, hr₂⟩ := h₂
  obtain ⟨F, normal, plane, h, -, hr⟩ :=
    exists_hasPencilPlaneRealization_of_cutEdges hssub hne hcut h₁ hr₁ h₂ hr₂
  exact ⟨F, normal, plane, h, hr⟩

/-- **The cut-edge case, adjacent-distinct** (`lem:pencil-reduction-cut`, its second claim): if at
most one edge crosses a nonempty `V₁ ⊂ V(G)`, and `G[V₁]` and `G[V(G) \ V₁]` have adjacent-distinct
pencil realizations (`HasGradedDistinctPencilRealization`), so does `G`
(`exists_hasPencilPlaneRealization_of_cutEdges`). -/
theorem hasGradedDistinctPencilRealization_of_cutEdges [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} {V₁ : Set α} (hssub : V₁ ⊂ V(G)) (hne : V₁.Nonempty)
    (hcut : (G.cutEdges V₁).ncard ≤ 1)
    (h₁ : HasGradedDistinctPencilRealization K (m + 1) (m + 2) (G.induce V₁))
    (h₂ : HasGradedDistinctPencilRealization K (m + 1) (m + 2) (G.induce (V(G) \ V₁))) :
    HasGradedDistinctPencilRealization K (m + 1) (m + 2) G := by
  obtain ⟨F₁, normal₁, plane₁, h₁, hd₁, hr₁⟩ := h₁
  obtain ⟨F₂, normal₂, plane₂, h₂, hd₂, hr₂⟩ := h₂
  obtain ⟨F, normal, plane, h, hd, hr⟩ :=
    exists_hasPencilPlaneRealization_of_cutEdges hssub hne hcut h₁ hr₁ h₂ hr₂
  exact ⟨F, normal, plane, h, hd hd₁ hd₂, hr⟩

/-! ## Parallel edges -/

/-- **The rank after two bodies are identified** (a step of `lem:pencil-reduction-parallel-edges`):
let `F` and `Fc` be frameworks on the bodies `α`, and `a ≠ b` two bodies, such that the motions of
`F` are the motions of `Fc` with `S b = S a` (`hF`), and a motion of `Fc` stays one when its value
at `b` is changed (`hfree`, as when `b` is on no edge of `Fc`). Then the rows of `F` have rank `D`
more than those of `Fc`. The difference `S ↦ S b − S a` maps the motions of `Fc` onto the screw
space, with kernel the motions of `F`, so `F` has `D` fewer motions, and the rank is `D |α|` less
the dimension of the motions (`finrank_span_rigidityRows_add_finrank_infinitesimalMotions`). It
serves the step at parallel edges, where `Fc` realizes the contraction of the two ends. -/
theorem BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify {k : ℕ} [Finite α]
    (F Fc : BodyHingeFramework K k α β) {a b : α} (hab : a ≠ b)
    (hF : ∀ S : α → ScrewSpace K k, F.IsInfinitesimalMotion S ↔
      Fc.IsInfinitesimalMotion S ∧ S b = S a)
    (hfree : ∀ S T : α → ScrewSpace K k, Fc.IsInfinitesimalMotion S →
      (∀ x, x ≠ b → T x = S x) → Fc.IsInfinitesimalMotion T) :
    Module.finrank K (Submodule.span K F.rigidityRows) =
      Module.finrank K (Submodule.span K Fc.rigidityRows) + screwDim k := by
  classical
  -- the difference `S b - S a`, on the motions of `Fc`
  set φ : Fc.infinitesimalMotions →ₗ[K] ScrewSpace K k :=
    ((LinearMap.proj (R := K) (φ := fun _ : α => ScrewSpace K k) b) -
      (LinearMap.proj (R := K) (φ := fun _ : α => ScrewSpace K k) a)).comp
      Fc.infinitesimalMotions.subtype with hφ
  have hφa : ∀ S : Fc.infinitesimalMotions, φ S = (S : α → ScrewSpace K k) b - S.1 a :=
    fun S => rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun c => ?_
    refine ⟨⟨Function.update 0 b c, hfree 0 _ Fc.infinitesimalMotions.zero_mem
      fun x hx => by rw [Function.update_of_ne hx]⟩, ?_⟩
    simp [hφa, hab]
  have hmap : (LinearMap.ker φ).map Fc.infinitesimalMotions.subtype = F.infinitesimalMotions := by
    ext S
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Subtype.exists,
      exists_and_right, exists_eq_right, BodyHingeFramework.mem_infinitesimalMotions, hF S, hφa,
      sub_eq_zero]
    exact ⟨fun ⟨h, hba⟩ => ⟨h, hba⟩, fun ⟨h, hba⟩ => ⟨h, hba⟩⟩
  have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K F.infinitesimalMotions := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have h1 := φ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, hker] at h1
  have h2 := F.finrank_span_rigidityRows_add_finrank_infinitesimalMotions
  have h3 := Fc.finrank_span_rigidityRows_add_finrank_infinitesimalMotions
  have hS : Module.finrank K (ScrewSpace K k) = screwDim k := screwSpace_finrank k
  omega

/-- **Parallel edges, in every dimension** (`lem:pencil-reduction-parallel-edges`; cf. Katoh and
Tanigawa 2011, Lemma 6.2, p. 673): let two edges `e₁ ≠ e₂` join two bodies `a ≠ b` of a multigraph
`G` on at least three bodies, and let `H' = G[{a, b}]`, the subgraph with every edge joining `a` and
`b`. If the contraction `G.rigidContract H' a` has a pencil realization at the deficiency rank
(`HasGradedPencilRealization`), so does `G`. `H'` is a proper rigid subgraph
(`Graph.isKDof_zero_of_vertexSet_eq_pair`), so the contraction has one body fewer and the
deficiency of `G` (`Graph.rigidContract_deficiency_eq`). Give `b` the normal and subspace of `a` in
the contraction's realization (`Graph.collapseTo`), `e₁` and every other edge of `H'` the
independent hinges `C_{B₁}` and `C_{B₂}` of two planes through that normal
(`exists_two_planes_of_mem`, `perpExtensor_two_pencils`, `linearIndependent_perpExtensor_pair`),
and every edge not in `H'` its hinge in the contraction's realization. The rank is that of the
contraction plus `D`, read off the motions
(`BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify`): a motion has `S a = S b`, as
the hinges of `e₁` and `e₂` are independent
(`BodyHingeFramework.eq_of_hingeConstraint_two_parallel`), and the motions with `S a = S b` are
those of the contraction's realization, in which `b` is on no edge. Katoh and Tanigawa read the
count off the block-triangular shape of the rigidity matrix (their eqs. (6.3)–(6.5), the route of
`BodyHingeFramework.le_finrank_span_rigidityRows_of_splice`). The statement asks neither that `G`
be loopless nor that it be two-edge-connected, and it holds at every `m`. -/
theorem hasGradedPencilRealization_of_parallel [Finite α] [Finite β] {m : ℕ}
    {G : Graph α β} {e₁ e₂ : β} {a b : α} (hle : G.IsLink e₁ a b)
    (hlf : G.IsLink e₂ a b) (hef : e₁ ≠ e₂) (hab : a ≠ b) (hV : 3 ≤ V(G).ncard)
    (hc : HasGradedPencilRealization K (m + 1) (m + 2) (G.rigidContract (G.induce {a, b}) a)) :
    HasGradedPencilRealization K (m + 1) (m + 2) G := by
  classical
  have hD3 := Graph.three_le_bodyBarDim_of_two_le (n := m + 2) (by omega)
  have hD : 2 ≤ Graph.bodyBarDim (m + 2) := by omega
  have : NeZero (Graph.bodyHingeMult (m + 2)) := ⟨by rw [Graph.bodyHingeMult]; omega⟩
  -- the subgraph `H'` induced on `{a, b}`, with every edge joining `a` and `b`
  set H' : Graph α β := G.induce {a, b} with hH'_def
  have hVH' : V(H') = {a, b} := rfl
  have hH'a : a ∈ V(H') := Set.mem_insert a _
  have hH'b : b ∈ V(H') := Set.mem_insert_of_mem a rfl
  have hHsub : V(H') ⊆ V(G) :=
    Set.insert_subset_iff.mpr ⟨hle.left_mem, Set.singleton_subset_iff.mpr hle.right_mem⟩
  have hH'leG : H' ≤ G := Graph.induce_le hHsub
  have hH'le : H'.IsLink e₁ a b := (Graph.induce_isLink G _ _ a b).mpr ⟨hle, hH'a, hH'b⟩
  have hH'lf : H'.IsLink e₂ a b := (Graph.induce_isLink G _ _ a b).mpr ⟨hlf, hH'a, hH'b⟩
  -- the ends of an edge of `H'` lie in `{a, b}`
  have hends : ∀ e u v, G.IsLink e u v → e ∈ E(H') → u ∈ V(H') ∧ v ∈ V(H') := by
    intro e u v hl he
    obtain ⟨x, y, hxy⟩ := H'.exists_isLink_of_mem_edgeSet he
    exact ⟨mem_of_induce_isLink_left hl hxy, mem_of_induce_isLink_right hl hxy⟩
  -- `H'` is a proper rigid subgraph
  have hVH'ncard : V(H').ncard = 2 := by rw [hVH', Set.ncard_pair hab]
  have hH'rigid : H'.IsKDof (m + 2) 0 :=
    Graph.isKDof_zero_of_vertexSet_eq_pair hD hab hH'le hH'lf hef hVH'
  have hH'proper : H'.IsProperRigidSubgraph G (m + 2) := by
    refine ⟨⟨hH'leG, hH'rigid⟩, by rw [hVH'ncard], ?_⟩
    refine ⟨hHsub, fun hrev => ?_⟩
    have : V(G).ncard ≤ V(H').ncard := Set.ncard_le_ncard hrev (Set.toFinite _)
    rw [hVH'ncard] at this; omega
  -- the contraction has one body fewer and the deficiency of `G`
  have hKdef : (G.rigidContract H' a).deficiency (m + 2) = G.deficiency (m + 2) :=
    Graph.rigidContract_deficiency_eq hH'proper hH'a
  obtain ⟨Fc, Fc_normal, Fc_plane,
      ⟨⟨hFcg, hFcnz, hFcSnz, hFclink⟩, hFcdim, hFcmem, hFcthru⟩, hFcrank⟩ := hc
  have hKcard : V(G.rigidContract H' a).ncard = V(G).ncard - 1 := by
    rw [Graph.rigidContract_vertexSet_ncard hH'a hHsub, hVH'ncard]; omega
  -- the normals and subspaces of the contraction's realization
  set normal : α → Fin (m + 1 + 2) → K := fun v => Fc_normal (Graph.collapseTo a V(H') v)
  set plane : α → Submodule K (Fin (m + 1 + 2) → K) :=
    fun v => Fc_plane (Graph.collapseTo a V(H') v)
  have hmemK : ∀ v ∈ V(G), Graph.collapseTo a V(H') v ∈ V(G.rigidContract H' a) := by
    intro v hv; simp only [Graph.vertexSet_rigidContract]; exact ⟨v, hv, rfl⟩
  have hn_eq : ∀ v ∈ V(H'), normal v = normal a := by
    intro v hv; simp only [normal, Graph.collapseTo, hv, hH'a, ↓reduceIte]
  have hp_eq : ∀ v ∈ V(H'), plane v = plane a := by
    intro v hv; simp only [plane, Graph.collapseTo, hv, hH'a, ↓reduceIte]
  -- two independent hinges `C_{B₁}`, `C_{B₂}` in the panel of `a`, through `Π_a^⊥`
  have haG : a ∈ V(G) := hle.left_mem
  obtain ⟨B₁, B₂, hB₁, hB₂, hb₁, hb₂, hB₁P, hB₂P, hB₁₂⟩ :=
    exists_two_planes_of_mem (hFcnz _ (hmemK a haG)) (hFcmem _ (hmemK a haG))
      (hFcdim _ (hmemK a haG))
  obtain ⟨hCe_ne, hCe_in, -, hCe_thru, -⟩ := perpExtensor_two_pencils hB₁ hb₁ hb₁ hB₁P hB₁P
  obtain ⟨hCf_ne, hCf_in, -, hCf_thru, -⟩ := perpExtensor_two_pencils hB₂ hb₂ hb₂ hB₂P hB₂P
  have hCEF_li := linearIndependent_perpExtensor_pair hB₁ hB₂ hB₁₂
  set Ce := perpExtensor (k := m + 1) B₁
  set Cf := perpExtensor (k := m + 1) B₂
  -- the framework `F` on `G`
  set extF : β → ScrewSpace K (m + 1) := fun e =>
    if e = e₁ then Ce else if e ∈ E(H') then Cf else Fc.supportExtensor e
  set F : BodyHingeFramework K (m + 1) α β := { graph := G, supportExtensor := extF }
  have hFg : F.graph = G := rfl
  have hFe : extF e₁ = Ce := by simp [extF]
  have hFf : extF e₂ = Cf := by simp [extF, hef.symm, hH'lf.edge_mem]
  have hextF_surv : ∀ e' : β, e' ∉ E(H') → extF e' = Fc.supportExtensor e' := by
    intro e' he'
    have hne : e' ≠ e₁ := fun h => he' (h ▸ hH'le.edge_mem)
    simp [extF, hne, he']
  have hextF_ne : ∀ e, extF e ≠ 0 := by
    intro e; simp only [extF]; split_ifs
    · exact hCe_ne
    · exact hCf_ne
    · exact hFcSnz e
  have hclink : ∀ e u v, G.IsLink e u v → e ∉ E(H') →
      (G.rigidContract H' a).IsLink e (Graph.collapseTo a V(H') u)
        (Graph.collapseTo a V(H') v) := by
    intro e u v hl he
    rw [Graph.rigidContract, Graph.map_isLink]
    exact ⟨u, v, (Graph.deleteEdges_isLink ..).mpr ⟨hl, he⟩, rfl, rfl⟩
  -- a screw assignment with `S b = S a` reads the same at a body and at its image
  have hcol : ∀ S : α → ScrewSpace K (m + 1), S b = S a →
      ∀ v, S (Graph.collapseTo a V(H') v) = S v := by
    intro S hS v
    by_cases hv : v ∈ V(H')
    · rcases hv with rfl | rfl
      · simp [Graph.collapseTo, hH'a]
      · simp [Graph.collapseTo, hH'b, hS]
    · simp [Graph.collapseTo, hv]
  -- the rank: the motions of `F` are the motions of `Fc` with `S b = S a`, and `b` is free in `Fc`
  have hrank : Module.finrank K (Submodule.span K F.rigidityRows) =
      Module.finrank K (Submodule.span K Fc.rigidityRows) + screwDim (m + 1) := by
    refine BodyHingeFramework.finrank_span_rigidityRows_eq_add_of_identify F Fc hab
      (fun S => ⟨fun hS => ?_, fun ⟨hS, hba⟩ => ?_⟩) (fun S T hS hT => ?_)
    · have hba : S b = S a := (F.eq_of_hingeConstraint_two_parallel S
        (by simp only [F]; rw [hFe, hFf]; exact hCEF_li) (hS _ a b hle) (hS _ a b hlf)).symm
      refine ⟨fun e' x y hl => ?_, hba⟩
      rw [hFcg, Graph.rigidContract, Graph.map_isLink] at hl
      obtain ⟨u, v, hGdel, rfl, rfl⟩ := hl
      rw [Graph.deleteEdges_isLink] at hGdel
      have := hS e' u v hGdel.1
      rw [BodyHingeFramework.hingeConstraint] at this ⊢
      rwa [hcol S hba u, hcol S hba v, ← hextF_surv e' hGdel.2]
    · intro e' u v hl
      rw [BodyHingeFramework.hingeConstraint]
      by_cases he' : e' ∈ E(H')
      · obtain ⟨hu, hv⟩ := hends e' u v hl he'
        rw [← hcol S hba u, ← hcol S hba v]
        simp [Graph.collapseTo, hu, hv]
      · have := hS e' _ _ (hFcg ▸ hclink e' u v hl he')
        rw [BodyHingeFramework.hingeConstraint, hcol S hba u, hcol S hba v] at this
        simpa only [F, hextF_surv e' he'] using this
    · intro e' x y hl
      have hl' := hl
      rw [hFcg, Graph.rigidContract, Graph.map_isLink] at hl'
      obtain ⟨u, v, -, rfl, rfl⟩ := hl'
      have hne_b : ∀ w, Graph.collapseTo a V(H') w ≠ b := by
        intro w
        by_cases hw : w ∈ V(H')
        · simpa [Graph.collapseTo, hw] using hab
        · simp only [Graph.collapseTo, hw, ↓reduceIte]; rintro rfl; exact hw hH'b
      have := hS e' _ _ hl
      rw [BodyHingeFramework.hingeConstraint] at this ⊢
      rwa [hT _ (hne_b u), hT _ (hne_b v)]
  have hVcard : (V(G).ncard : ℤ) = (V(G.rigidContract H' a).ncard : ℤ) + 1 := by
    have := hKcard; omega
  have hrank_eq : (Module.finrank K (Submodule.span K F.rigidityRows) : ℤ)
      = screwDim (m + 1) * ((V(G).ncard : ℤ) - 1) - G.deficiency (m + 2) := by
    rw [hrank, Nat.cast_add, hFcrank, hKdef, hVcard]; ring
  -- each hinge in the panels of its ends and through their subspaces' orthogonals: an edge of
  -- `H'` has both ends in `{a, b}`, which have the normal and the subspace of `a`
  refine ⟨F, normal, plane, ⟨⟨rfl, fun v hv => hFcnz _ (hmemK v hv), hextF_ne, ?_⟩,
    fun v hv => hFcdim _ (hmemK v hv), fun v hv => hFcmem _ (hmemK v hv), ?_⟩, hrank_eq⟩
  · intro e u v hl
    simp only [F, extF]
    split_ifs with h1 h2
    · obtain ⟨hu, hv⟩ := hends e u v hl (h1 ▸ hH'le.edge_mem)
      rw [hn_eq u hu, hn_eq v hv]; exact ⟨hCe_in, hCe_in⟩
    · obtain ⟨hu, hv⟩ := hends e u v hl h2
      rw [hn_eq u hu, hn_eq v hv]; exact ⟨hCf_in, hCf_in⟩
    · exact hFclink e _ _ (hclink e u v hl h2)
  · intro e u v hl
    simp only [F, extF]
    split_ifs with h1 h2
    · obtain ⟨hu, hv⟩ := hends e u v hl (h1 ▸ hH'le.edge_mem)
      rw [hp_eq u hu, hp_eq v hv]; exact ⟨hCe_thru, hCe_thru⟩
    · obtain ⟨hu, hv⟩ := hends e u v hl h2
      rw [hp_eq u hu, hp_eq v hv]; exact ⟨hCf_thru, hCf_thru⟩
    · exact hFcthru e _ _ (hclink e u v hl h2)

end CombinatorialRigidity.Molecular
