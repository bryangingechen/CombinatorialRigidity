/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.FlatRank

/-!
# The dimension of the lifting space

The lemmas of `sec:pencil-lifting-space-dim` (`blueprint/src/chapter/pencil-lifting.tex`). Let `G`
be simple, with at least three members in every closed neighbourhood. The theorem on the dimension
of the lifting space (`thm:pencil-lifting-space-dim`) says that at a general picture the bound
`dim L(q) ≥ 3 + def₂(G)` of `lem:pencil-lifting-space-deficiency` is an equality; over the reals it
is Jackson and Jordán's theorem on pin-collinear body-and-pin frameworks, as the section explains.
With the flat rank it settles the case of equal deficiencies (`cor:pencil-equal-deficiencies`, here
at `d = 3`; in every dimension, `EveryDimension/ContractAdditive.lean`), and the contraction and ear
steps use it at the smaller graphs they compare with `G`.

The proof draws the equality from the planar case of KT Theorem 5.6 (`thm:theorem-55-6-rows` at
`d = 2`, `PanelHingeFramework.finrank_span_rigidityRows_genuine_recordsLinks_of_theorem_55_gen`),
which does not ask `G` to have every body as a vertex, and gives a panel-hinge framework on `G` in
the plane of rank `3(|V(G)| − 1) − def₂(G)`. Its rank polynomial is nonzero at some normals whose
third coordinates `c_v` are nonzero. Multiplying each normal by a nonzero scalar keeps the rank
(`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul`), so where the rank polynomial is
nonzero at the normals `c_v · (x_v, y_v, 1)` the plane framework with normals `(x_v, y_v, 1)` has at
least that rank (`lem:pencil-planar-framework-general`), and this is a nonzero polynomial in the
picture coordinates. As the rank is `3|V(G)| − dim L(q)` (`lem:pencil-lifting-planes-motions`),
`dim L(q) ≤ 3 + def₂(G)` there.

The graph `G` sits anywhere in the bodies `α` and the labels `β`, and every polynomial is in the
picture coordinates `α × Fin 2`, so that a step that uses the equality at a smaller graph multiplies
its polynomial with its other conditions on the picture.

## Main results

* `PanelHingeFramework.supportExtensor_ofNormals_smul`,
  `PanelHingeFramework.infinitesimalMotions_ofNormals_smul` and
  `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul`: a step of the proof of
  `lem:pencil-planar-framework-general`, which pins the first two; they are also part (2) of
  `lem:panel-hinge-dual-molecular`, and pinned there too. Rescaling every body's normal by a
  nonzero scalar rescales each hinge and leaves the motions and the rank unchanged.
* `Graph.exists_mvPolynomial_le_finrank_span_rigidityRows_pencilPicturePoint`:
  `lem:pencil-planar-framework-general`.
* `Graph.exists_mvPolynomial_finrank_liftingSpace_eq`,
  `Graph.IsMinLiftingPicture.finrank_liftingSpace_eq` and
  `Graph.exists_isMinLiftingPicture_finrank_liftingSpace_eq`: `thm:pencil-lifting-space-dim`, at a
  general picture, at every regular picture and at one picture.
* `Graph.hasLiftedRank_of_deficiency_two_eq_three`: `cor:pencil-equal-deficiencies`, at `d = 3`.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {k : ℕ}
variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## Rescaling the panel normals (a step of `lem:pencil-planar-framework-general`) -/

/-- **The panel support extensor is homogeneous in its second normal** (a step of
`lem:pencil-planar-framework-general` and of `lem:panel-hinge-dual-molecular`; on the
extensor of `def:panel-support-extensor`):
`panelSupportExtensor n₁ (c • n₂) = c • panelSupportExtensor n₁ n₂`, from
`panelSupportExtensor_smul_left` and antisymmetry (`panelSupportExtensor_swap`). -/
theorem panelSupportExtensor_smul_right (c : K) (n₁ n₂ : Fin (k + 2) → K) :
    panelSupportExtensor n₁ (c • n₂) = c • panelSupportExtensor (k := k) n₁ n₂ := by
  rw [panelSupportExtensor_swap (c • n₂) n₁, panelSupportExtensor_smul_left,
    panelSupportExtensor_swap n₁ n₂, smul_neg, neg_neg]

/-- **Rescaling the normals rescales each hinge** (`lem:pencil-planar-framework-general`, a step of
its proof; `lem:panel-hinge-dual-molecular`, its part (2)): at the normals `c_a · n_a`, the support
extensor at `e` is `c_u c_v` times the one at the normals `n_a`, where `(u, v) = ends e`. -/
theorem PanelHingeFramework.supportExtensor_ofNormals_smul (G : Graph α β) (ends : β → α × α)
    (q : α × Fin (k + 2) → K) (c : α → K) (e : β)
    {hlinks : Graph.RecordsLinks G ends} :
    (PanelHingeFramework.ofNormals G ends (fun p => c p.1 * q p)).toBodyHinge.supportExtensor e
      = (c (ends e).1 * c (ends e).2) •
        (PanelHingeFramework.ofNormals G ends q).toBodyHinge.supportExtensor e := by
  simp only [PanelHingeFramework.toBodyHinge_supportExtensor,
    PanelHingeFramework.ofNormals_normal, PanelHingeFramework.ofNormals_ends]
  have hsm : ∀ a, (fun i => c a * q (a, i)) = c a • fun i => q (a, i) := fun a => by
    funext i; simp
  rw [hsm, hsm, panelSupportExtensor_smul_left, panelSupportExtensor_smul_right, smul_smul]

/-- **Per-body rescaling leaves the motions unchanged** (`lem:pencil-planar-framework-general`, a
step of its proof; `lem:panel-hinge-dual-molecular`, its part (2)): if every `c_a` is nonzero, the
framework at the normals `c_a · n_a` has the motions of the framework at the normals `n_a`, since
each hinge spans the same line (`PanelHingeFramework.supportExtensor_ofNormals_smul`). -/
theorem PanelHingeFramework.infinitesimalMotions_ofNormals_smul (G : Graph α β)
    (ends : β → α × α) (q : α × Fin (k + 2) → K) {c : α → K} (hc : ∀ a, c a ≠ 0)
    {hlinks : Graph.RecordsLinks G ends} :
    (PanelHingeFramework.ofNormals G ends (fun p => c p.1 * q p)).toBodyHinge.infinitesimalMotions
      = (PanelHingeFramework.ofNormals G ends q).toBodyHinge.infinitesimalMotions := by
  refine BodyHingeFramework.infinitesimalMotions_eq_of_isLink_span_supportExtensor _ _ rfl ?_
  intro e _ _ _
  rw [PanelHingeFramework.supportExtensor_ofNormals_smul]
  exact (Submodule.span_singleton_smul_eq (mul_ne_zero (hc _) (hc _)).isUnit _).symm

/-- **Per-body rescaling leaves the rank unchanged** (a step of
`lem:pencil-planar-framework-general`): the rank form of
`PanelHingeFramework.infinitesimalMotions_ofNormals_smul`, through
`BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq`. -/
theorem PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul [Finite α] (G : Graph α β)
    (ends : β → α × α) (q : α × Fin (k + 2) → K) {c : α → K} (hc : ∀ a, c a ≠ 0)
    {hlinks : Graph.RecordsLinks G ends} :
    Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals G ends (fun p => c p.1 * q p)).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K
          (PanelHingeFramework.ofNormals G ends q).toBodyHinge.rigidityRows) := by
  rw [BodyHingeFramework.span_rigidityRows_eq_of_infinitesimalMotions_eq _ _
    (PanelHingeFramework.infinitesimalMotions_ofNormals_smul G ends q hc)]

/-! ## The planar framework at a general picture (`lem:pencil-planar-framework-general`) -/

/-- **The planar framework at a general picture** (`lem:pencil-planar-framework-general`; the planar
case of KT Theorem 5.6, at the normals `(x_v, y_v, 1)`), over an infinite field. For a simple graph
`G` on at least two bodies, anywhere in `α` and `β`, there are a selector `ends` recording every
link and a nonzero polynomial `P` in the picture coordinates such that at every picture `q` off the
zero set of `P` the plane framework at the normals `(x_v, y_v, 1)` has rank at least
`3(|V(G)| − 1) − def₂(G)`.

Proof. The planar case of KT Theorem 5.6, which does not ask `G` to have every body as a vertex
(`PanelHingeFramework.finrank_span_rigidityRows_genuine_recordsLinks_of_theorem_55_gen`,
`thm:theorem-55-6-rows` at `d = 2`), gives a realization `Q₀` at exactly that rank, with a nonzero
extensor at every link. Its rank polynomial `Rk`
(`PanelHingeFramework.exists_rankPolynomial_of_le_finrank_linking`) and the product of the third
normal coordinates have a common non-root `n₁`; put `c a = n₁(a, 2)`. The value of `P` at `q` is
that of `Rk` at the normals `c a · (x_a, y_a, 1)`. So `P ≠ 0`, as at the picture with
`(x_a, y_a, 1) = n₁ a / c a` its value is that of `Rk` at `n₁`. Off the zero set of `P`
the framework at the normals `c a · (x_a, y_a, 1)` has at least the rank of `Q₀`, and so has the one
at `(x_a, y_a, 1)`, which has the same rank
(`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul`). -/
theorem _root_.Graph.exists_mvPolynomial_le_finrank_span_rigidityRows_pencilPicturePoint
    [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hSimple : G.Simple) (hV : 2 ≤ V(G).ncard) :
    ∃ (ends : β → α × α) (P : MvPolynomial (α × Fin 2) K)
      (hlinks : Graph.RecordsLinks G ends), P ≠ 0 ∧
      ∀ q : α × Fin 2 → K, MvPolynomial.eval q P ≠ 0 →
        screwDim 1 * ((V(G).ncard : ℤ) - 1) - G.deficiency 2 ≤
          (Module.finrank K (Submodule.span K (PanelHingeFramework.ofNormals (k := 1) G ends
            (fun p => pencilPicturePoint q p.1 p.2)).toBodyHinge.rigidityRows) : ℤ) := by
  have : Fintype α := Fintype.ofFinite α
  -- The planar case of KT Theorem 5.6, at `(n, k) = (2, 1)`, and its rank polynomial.
  obtain ⟨Q₀, hQ₀g, -, hQ₀C, hQ₀rank⟩ :=
    PanelHingeFramework.finrank_span_rigidityRows_genuine_recordsLinks_of_theorem_55_gen
      (K := K) (k := 1) (n := 2) le_rfl rfl G hV hSimple
  have hQ₀ends : Graph.RecordsLinks G Q₀.ends := PanelHingeFramework.recordsLinks_of_graph_eq hQ₀g
  have hself : PanelHingeFramework.ofNormals (k := 1) G Q₀.ends (fun p => Q₀.normal p.1 p.2)
      = Q₀ := PanelHingeFramework.ofNormals_eq_self_of_graph_eq Q₀ hQ₀g
  obtain ⟨Rk, hRk₀, hRk⟩ := PanelHingeFramework.exists_rankPolynomial_of_le_finrank_linking G
    Q₀.ends hQ₀ends (q₀ := fun p => Q₀.normal p.1 p.2)
    (fun e _ => by rw [hself]; exact hQ₀C e)
    (N := Module.finrank K (Submodule.span K Q₀.toBodyHinge.rigidityRows))
    (le_of_eq (by rw [hself]))
  -- Normals off its zero set whose third coordinates `c a` are nonzero.
  have hRk_ne : Rk ≠ 0 := fun h => hRk₀ (by rw [h, map_zero])
  have hPch_ne : (∏ a : α, MvPolynomial.X (a, (2 : Fin 3)) : MvPolynomial (α × Fin 3) K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => MvPolynomial.X_ne_zero _
  obtain ⟨n₁, hn₁⟩ := MvPolynomial.exists_eval_ne_zero (mul_ne_zero hRk_ne hPch_ne)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hn₁
  obtain ⟨hn₁Rk, hn₁c⟩ := hn₁
  set c : α → K := fun a => n₁ (a, 2)
  have hc0 : ∀ a, c a ≠ 0 := fun a => by simpa using hn₁c a (Finset.mem_univ a)
  -- The rank polynomial at the normals `c a • (x_a, y_a, 1)`, as a polynomial in the picture.
  set P : MvPolynomial (α × Fin 2) K :=
    MvPolynomial.bind₁ (fun p : α × Fin 3 => MvPolynomial.C (c p.1) *
      pencilPicturePointPoly p.1 p.2) Rk with hPdef
  have hP : ∀ q, MvPolynomial.eval q P
      = MvPolynomial.eval (fun p => c p.1 * pencilPicturePoint q p.1 p.2) Rk := by
    intro q
    rw [hPdef, MvPolynomial.eval_bind₁]
    congr 2
    funext ⟨a, i⟩
    rw [map_mul, MvPolynomial.eval_C]
    exact congrArg _ (eval_pencilPicturePointPoly q a i)
  refine ⟨Q₀.ends, P, hQ₀ends, fun h => hn₁Rk ?_, fun q hq => ?_⟩
  · -- At the picture `n₁ a / c a` its value is that of `Rk` at `n₁`.
    have h0 := hP fun p => (c p.1)⁻¹ * n₁ (p.1, Fin.castSucc p.2)
    rw [h, map_zero] at h0
    rw [h0]
    congr 2
    funext ⟨a, i⟩
    fin_cases i
    · exact (mul_inv_cancel_left₀ (hc0 a) _).symm
    · exact (mul_inv_cancel_left₀ (hc0 a) _).symm
    · exact (mul_one _).symm
  · -- The scalars `c a` do not change the rank.
    rw [hP] at hq
    have hle := hRk _ hq
    rw [PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul G Q₀.ends
      (fun p => pencilPicturePoint q p.1 p.2) hc0] at hle
    rw [← hQ₀rank]
    exact_mod_cast hle

/-! ## The dimension of the lifting space (`thm:pencil-lifting-space-dim`) -/

/-- **The dimension of the lifting space at a general picture** (`thm:pencil-lifting-space-dim`;
over the reals, Jackson and Jordán's theorem on pin-collinear body-and-pin frameworks; drawn from
the planar case of KT Theorem 5.6). Let `G` be simple, with at least one body and at least three
members in every closed neighbourhood, anywhere in `α` and `β`. There is a nonzero polynomial `P` in
the picture coordinates such that every picture `q` with `P(q) ≠ 0` is a regular picture with
`dim L(q) = 3 + def₂(G)`.

Proof. The regular pictures contain the non-roots of one nonzero polynomial
(`Graph.exists_mvPolynomial_isMinLiftingPicture`), and the bound on the rank of the plane framework
(`Graph.exists_mvPolynomial_le_finrank_span_rigidityRows_pencilPicturePoint`; `G` has at least two
bodies, as a closed neighbourhood has three members) supplies a second. At a common non-root the
rank of the plane framework is `3|V(G)| − dim L(q)`
(`Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint`), which gives
`dim L(q) ≤ 3 + def₂(G)`; the reverse is `lem:pencil-lifting-space-deficiency`
(`Graph.three_add_deficiency_le_finrank_liftingSpace`). -/
theorem _root_.Graph.exists_mvPolynomial_finrank_liftingSpace_eq [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hSimple : G.Simple) (hV : V(G).Nonempty)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) :
    ∃ P : MvPolynomial (α × Fin 2) K, P ≠ 0 ∧ ∀ q : α × Fin 2 → K, MvPolynomial.eval q P ≠ 0 →
      G.IsMinLiftingPicture q ∧ (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 2 := by
  have hV2 : 2 ≤ V(G).ncard := by
    obtain ⟨v, hv⟩ := hV
    have := (h3 v hv).trans (Set.ncard_le_ncard (G.closedNbhd_subset_vertexSet hv) (Set.toFinite _))
    omega
  obtain ⟨ends, Prk, hends, hPrk₀, hPrk⟩ :=
    Graph.exists_mvPolynomial_le_finrank_span_rigidityRows_pencilPicturePoint (K := K) hSimple hV2
  obtain ⟨Pmain, hPmain₀, hPmain⟩ := G.exists_mvPolynomial_isMinLiftingPicture (K := K)
    hSimple.toLoopless h3
  refine ⟨Pmain * Prk, mul_ne_zero hPmain₀ hPrk₀, fun q hq => ?_⟩
  rw [map_mul] at hq
  have hmain := hPmain q (left_ne_zero_of_mul hq)
  have hrk := hPrk q (right_ne_zero_of_mul hq)
  rw [Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint hmain.1 hends,
    screwDim_one] at hrk
  have hlow := Graph.three_add_deficiency_le_finrank_liftingSpace hmain.1 hV
  refine ⟨hmain, ?_⟩
  push_cast at hrk
  linarith

/-- **The dimension of the lifting space at every regular picture** (`thm:pencil-lifting-space-dim`,
its last claim). Under the hypotheses of
`Graph.exists_mvPolynomial_finrank_liftingSpace_eq`, every regular picture has
`dim L(q) = 3 + def₂(G)`: some regular picture does, regular pictures share the least dimension, and
`lem:pencil-lifting-space-deficiency` bounds it below. -/
theorem _root_.Graph.IsMinLiftingPicture.finrank_liftingSpace_eq [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hSimple : G.Simple) (hV : V(G).Nonempty)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) {q : α × Fin 2 → K}
    (hq : G.IsMinLiftingPicture q) :
    (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 2 := by
  obtain ⟨P, hP₀, hP⟩ := Graph.exists_mvPolynomial_finrank_liftingSpace_eq (K := K) hSimple hV h3
  obtain ⟨q₁, hq₁⟩ := MvPolynomial.exists_eval_ne_zero hP₀
  obtain ⟨hmain₁, hdim₁⟩ := hP q₁ hq₁
  have hle : (Module.finrank K (G.liftingSpace q) : ℤ) ≤ Module.finrank K (G.liftingSpace q₁) := by
    exact_mod_cast hq.2 q₁ hmain₁.1
  have hlow := Graph.three_add_deficiency_le_finrank_liftingSpace hq.1 hV
  linarith

/-- **The dimension of the lifting space at one picture** (`thm:pencil-lifting-space-dim`, the
existential form): some regular picture has `dim L(q) = 3 + def₂(G)`. -/
theorem _root_.Graph.exists_isMinLiftingPicture_finrank_liftingSpace_eq [Infinite K] [Finite α]
    [Finite β] {G : Graph α β} (hSimple : G.Simple) (hV : V(G).Nonempty)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) :
    ∃ q : α × Fin 2 → K, G.IsMinLiftingPicture q ∧
      (Module.finrank K (G.liftingSpace q) : ℤ) = 3 + G.deficiency 2 := by
  obtain ⟨P, hP₀, hP⟩ := Graph.exists_mvPolynomial_finrank_liftingSpace_eq (K := K) hSimple hV h3
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero hP₀
  exact ⟨q, hP q hq⟩

/-- **Equal deficiencies, at `d = 3`** (`cor:pencil-equal-deficiencies`, its second pin):
over an infinite field, if `G` is connected and simple, with at least three members in every closed
neighbourhood, and `def₂(G) = def₃(G)`, then the general configuration of `G` attains. The theorem
on the dimension of the lifting space gives a regular picture with
`dim L(q) = 3 + def₂(G) = 3 + def₃(G)` (`Graph.exists_isMinLiftingPicture_finrank_liftingSpace_eq`),
and `Graph.hasLiftedRank_of_finrank_liftingSpace_le` (`cor:pencil-flat-lifted-rank`, at `d = 3`)
applies. -/
theorem _root_.Graph.hasLiftedRank_of_deficiency_two_eq_three [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.Connected) (hSimple : G.Simple)
    (h3 : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard) (hdef : G.deficiency 2 = G.deficiency 3) :
    G.HasLiftedRank K := by
  obtain ⟨q, hq, hdim⟩ := Graph.exists_isMinLiftingPicture_finrank_liftingSpace_eq (K := K) hSimple
    hG.nonempty h3
  exact Graph.hasLiftedRank_of_finrank_liftingSpace_le hG hq.1 (by rw [hdim, hdef])

end CombinatorialRigidity.Molecular
