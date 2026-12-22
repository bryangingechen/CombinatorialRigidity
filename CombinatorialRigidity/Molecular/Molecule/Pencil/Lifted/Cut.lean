/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.Data.Fin.Basic
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Lifted.Carrier
public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Witness

/-!
# Heights of a subgraph, and paths of bodies

What the steps of the induction on lifted pictures (`blueprint/src/chapter/pencil-induction.tex`)
use of the subgraphs and the paths of `G`: the standing hypotheses of the steps
(`def:pencil-induction-graphs`); the facts that let a step read the rank of a subgraph at a height
of `G` (`lem:pencil-heights-restrict`); the heights of a subgraph that extend to `G`
(`lem:pencil-heights-extend`); `lem:pencil-three-points`; and the sequence of bodies of a path
(`pathVertex`) with the lemmas on it that the bridge, chain and cycle steps and the structural
coverage (`sec:pencil-cases-three`) use. The steps at a cut vertex and along a path of bridges
are in `EveryDimension/Cut.lean`, in every dimension.

Restriction maps `L_G(q)` onto the lifting space of `G[V₁]` as soon as one body `a` of `V₁` has all
the edges that leave `V₁` (`Graph.exists_liftingRestrict_eq`): the affine function that a height of
`G[V₁]` agrees with around `a` extends it to all of `G`. The lemma asks nothing of the picture.

A path of bridges is given by explicit hypotheses: its interior bodies `x : Fin k → α`, its edges
`e : Fin (k + 1) → β`, and the sequence `pathVertex a x b` of its bodies, whose consecutive terms
the edges link in order (`hpath`).

## Main definitions

* `Graph.SimpleConnectedTwoLeDegree`: the standing hypotheses (`def:pencil-induction-graphs`):
simple,
  connected, every degree at least two.
* `Graph.liftingRestrict` and `restrictPoly`: a height restricted to a set of bodies, zero off it,
  and a polynomial in the heights read on the restriction (`lem:pencil-heights-restrict`).
* `pathVertex`: the sequence `a, x 0, …, x (k - 1), b` of the bodies of a path, by which the formal
  statements of `thm:pencil-path-of-bridges` and `def:pencil-chain` give a path.

## Main results

* `Graph.SimpleConnectedTwoLeDegree.three_le_ncard_closedNbhd`: `def:pencil-induction-graphs`,
every
  closed neighbourhood of a graph satisfying the standing hypotheses has at least three members.
* `Graph.liftingRestrict_mem_liftingSpace`, `pencilConfigPoint_liftingRestrict` and
  `eval_restrictPoly`: the two claims of `lem:pencil-heights-restrict` at one height, and the
  polynomial of `eq:pencil-subgraph-general-heights`.
* `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_congr`, a step of the second claim: the
  row rank reads the normals only on `V(G)`, and the selector only up to the orientation of each
  link. `span_supportExtensor_ofNormals_eq`, a step of it: the
  hinge at a recorded link is the panel extensor of its two ends, in either orientation. A selector
  recording every link of `G` records every link of an induced subgraph
  (`Graph.RecordsLinks.induce`), so the steps read the rank of a side at the selector
  of `G`.
* `Graph.IsAdmissiblePicture.exists_dotProduct_of_ncard_closedNbhd_le_three`:
  `lem:pencil-three-points`, three points impose nothing: at an admissible picture every height
  agrees with an affine function on a closed neighbourhood with at most three members.
* `Graph.exists_liftingRestrict_eq`: `lem:pencil-heights-extend`, heights extend past one body.
* `Graph.cutEdges_union_image_of_bridgePath`, `Graph.deficiency_induce_union_range_of_bridgePath` (a
  pin of `thm:pencil-path-of-bridges`) and
  `BodyHingeFramework.add_le_finrank_span_rigidityRows_induce_union_range_of_bridgePath` (also a
  step of `lem:block-rank-path`): the counts along the path. Each path body hangs from the bodies
  before it by one edge, so it adds `1` to the deficiency and at least `D − 1` to the rank.
* `pathVertex_cases`, `pathVertex_eq_of_val_eq_succ`, `pathVertex_rev` and
  `pathVertex_mem_union_image_iff`: the path sequence read by the value of the index, read
  backwards, and against the prefixes `V₁ ∪ {x i | i < j}`. With `pathVertex_last`,
  `pathVertex_injective`, `pathVertex_val_succ`, `pathVertex_eq_x_iff`,
  `pathEdge_injective` (a path of distinct bodies has distinct edges),
  `injective_of_isLink_pathVertex_two` (the two interior bodies of a path in a loopless graph are
  distinct) and the other lemmas on `pathVertex`, they serve the ear and cycle steps
  (`Lifted/Ear.lean`, `Lifted/Orbit.lean`, `EveryDimension/Chain.lean`) and the structural
  coverage.
-/

@[expose] public section

open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## The standing hypotheses (`def:pencil-induction-graphs`) -/

/-- **The standing hypotheses** (`def:pencil-induction-graphs`) of the steps of the induction on
the
general configuration: `G` is simple and connected, and every body has degree at least two. -/
structure _root_.Graph.SimpleConnectedTwoLeDegree (G : Graph α β) : Prop where
  simple : G.Simple
  connected : G.Connected
  two_le_degree : ∀ v ∈ V(G), 2 ≤ G.degree v

/-- **The standing hypotheses from simplicity and 2-edge-connectedness**
(`def:pencil-induction-graphs`): a simple 2-edge-connected graph on at least two bodies is
connected (`Graph.preconnected_of_twoEdgeConnected`) and every body has degree at least two
(`Graph.two_le_degree_of_twoEdgeConnected`). -/
theorem _root_.Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected [Finite β] {G : Graph α β}
    (hS : G.Simple) (htec : G.TwoEdgeConnected) (hV : 2 ≤ V(G).ncard) :
    G.SimpleConnectedTwoLeDegree :=
  { simple := hS
    connected := Graph.connected_iff.mpr ⟨Set.nonempty_of_ncard_ne_zero (by omega),
      Graph.preconnected_of_twoEdgeConnected htec⟩
    two_le_degree := fun _ hv => Graph.two_le_degree_of_twoEdgeConnected htec hv hV }

/-- **Every closed neighbourhood of a graph satisfying the standing hypotheses has at least three
members** (`def:pencil-induction-graphs`, its second sentence), by
`Graph.three_le_ncard_closedNbhd`: in
a simple graph a body has as many distinct neighbours as its degree. -/
theorem _root_.Graph.SimpleConnectedTwoLeDegree.three_le_ncard_closedNbhd [Finite α] {G : Graph α β}
    (hG : G.SimpleConnectedTwoLeDegree) : ∀ v ∈ V(G), 3 ≤ (G.closedNbhd v).ncard :=
  fun _ hv => Graph.three_le_ncard_closedNbhd hG.simple (hG.two_le_degree _ hv)

/-! ## The rank reads only the bodies of the graph (for `lem:pencil-heights-restrict`) -/

/-- **The hinge of an `ofNormals` framework at a recorded link spans the panel extensor of its two
ends**, in either orientation (a step of `lem:pencil-heights-restrict`): swapping the
ends only negates the panel extensor, which does not change its span. -/
theorem span_supportExtensor_ofNormals_eq {k : ℕ} {H : Graph α β} {ends : β → α × α}
    (hends : Graph.RecordsLinks H ends)
    (n : α × Fin (k + 2) → K) {f : β} {u w : α} (hf : H.IsLink f u w) :
    Submodule.span K {(PanelHingeFramework.ofNormals H ends n).toBodyHinge.supportExtensor f} =
      Submodule.span K {panelSupportExtensor (fun i => n (u, i)) (fun i => n (w, i))} := by
  simp only [PanelHingeFramework.toBodyHinge_supportExtensor,
    PanelHingeFramework.ofNormals_normal, PanelHingeFramework.ofNormals_ends]
  rcases hends.eq_or_swap hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, panelSupportExtensor_swap, ← Set.neg_singleton, Submodule.span_neg]

/-- **The rank reads only the bodies of the graph** (a step of `lem:pencil-heights-restrict`, for
its second claim). Two selectors
recording every link of `G`, and two normal assignments agreeing on the bodies of `G`, give the same
row rank: the hinge at a link is built from the normals at its two ends and swapping them negates
it, so the motion spaces agree, and equal motion spaces give equal row spans. -/
theorem PanelHingeFramework.finrank_span_rigidityRows_ofNormals_congr {k : ℕ} [Finite α]
    (G : Graph α β) {ends ends' : β → α × α}
    (hends : Graph.RecordsLinks G ends) (hends' : Graph.RecordsLinks G ends')
    {q q' : α × Fin (k + 2) → K} (hq : ∀ x ∈ V(G), ∀ i, q (x, i) = q' (x, i)) :
    Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals G ends q).toBodyHinge.rigidityRows)
      = Module.finrank K (Submodule.span K
        (PanelHingeFramework.ofNormals G ends' q').toBodyHinge.rigidityRows) := by
  have hmot : (PanelHingeFramework.ofNormals G ends q).toBodyHinge.infinitesimalMotions
      = (PanelHingeFramework.ofNormals G ends' q').toBodyHinge.infinitesimalMotions := by
    refine BodyHingeFramework.infinitesimalMotions_eq_of_isLink_span_supportExtensor _ _ rfl ?_
    intro e u v he
    have hnorm : ∀ x ∈ V(G), (fun i => q' (x, i)) = (fun i => q (x, i)) :=
      fun x hx => funext fun i => (hq x hx i).symm
    rw [span_supportExtensor_ofNormals_eq hends' q' he,
      span_supportExtensor_ofNormals_eq hends q he, hnorm _ he.left_mem, hnorm _ he.right_mem]
  rw [BodyHingeFramework.span_rigidityRows_eq_dualAnnihilator_infinitesimalMotions,
    BodyHingeFramework.span_rigidityRows_eq_dualAnnihilator_infinitesimalMotions, hmot]

/-! ## Heights restrict to a subgraph (`lem:pencil-heights-restrict`) -/

open Classical in
/-- **The restriction of heights to a set of bodies** (the height `z'` of
`lem:pencil-heights-restrict`, at `X = V(G')`): `z` on `X`, zero off it, as a linear map. -/
noncomputable def _root_.Graph.liftingRestrict (X : Set α) : (α → K) →ₗ[K] (α → K) where
  toFun z w := if w ∈ X then z w else 0
  map_add' z₁ z₂ := by funext w; by_cases hw : w ∈ X <;> simp [hw]
  map_smul' c z := by funext w; by_cases hw : w ∈ X <;> simp [hw]

open Classical in
theorem _root_.Graph.liftingRestrict_apply (X : Set α) (z : α → K) (w : α) :
    Graph.liftingRestrict X z w = if w ∈ X then z w else 0 := rfl

/-- **A height of `G` restricts to a height of `G' ≤ G`** (a step of
`lem:pencil-heights-restrict`, its first claim at one height), at every picture: a closed
neighbourhood of `G'` lies in the closed neighbourhood of the same body in `G`, where the height
agrees with an affine function, so its restriction to `V(G')` agrees with that function there
too. -/
theorem _root_.Graph.liftingRestrict_mem_liftingSpace {G G' : Graph α β} (hle : G' ≤ G)
    {q : α × Fin 2 → K} {z : α → K} (hz : z ∈ G.liftingSpace q) :
    Graph.liftingRestrict V(G') z ∈ G'.liftingSpace q := by
  refine ⟨fun w hw => by simp [Graph.liftingRestrict_apply, hw], fun v hv => ?_⟩
  obtain ⟨h, hh⟩ := hz.2 v (hle.vertexSet_mono hv)
  refine ⟨h, fun w hw => ?_⟩
  have hwV : w ∈ V(G') := Graph.closedNbhd_subset_vertexSet hv hw
  have hwG : w ∈ G.closedNbhd v := by
    rcases hw with rfl | ⟨e, he⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he.of_le hle⟩
  rw [Graph.liftingRestrict_apply, ite_eq_left hwV]
  exact hh w hwG

/-- **The configuration points of `z` and of its restriction agree on `X`**
(for `lem:pencil-heights-restrict`: a step of its second claim, for the lifted point at
`d = 3`). -/
theorem pencilConfigPoint_liftingRestrict (X : Set α) (q : α × Fin 2 → K) (z : α → K) {x : α}
    (hx : x ∈ X) (i : Fin 4) :
    pencilConfigPoint q (Graph.liftingRestrict X z) x i = pencilConfigPoint q z x i := by
  fin_cases i <;> simp [pencilConfigPoint, Graph.liftingRestrict_apply, hx]

open Classical in
/-- **A polynomial in the heights, read on the restriction to `X`** (the polynomial `r̂` of
`eq:pencil-subgraph-general-heights`): the variables off `X` are set to zero. -/
noncomputable def restrictPoly (X : Set α) (R : MvPolynomial α K) : MvPolynomial α K :=
  MvPolynomial.bind₁ (fun w => if w ∈ X then MvPolynomial.X w else 0) R

/-- **`restrictPoly` evaluates on the restriction** (a step of
`eq:pencil-subgraph-general-heights`): `restrictPoly X R` at `z` is `R` at the restriction of `z` to
`X`. -/
theorem eval_restrictPoly (X : Set α) (R : MvPolynomial α K) (z : α → K) :
    MvPolynomial.eval z (restrictPoly X R) = MvPolynomial.eval (Graph.liftingRestrict X z) R := by
  rw [restrictPoly, MvPolynomial.eval_bind₁]
  refine congrArg (fun f => MvPolynomial.eval f R) ?_
  funext w
  by_cases hw : w ∈ X <;> simp [hw, Graph.liftingRestrict_apply]

/-! ## Three points impose nothing (`lem:pencil-three-points`) -/

/-- **Three points impose nothing** (`lem:pencil-three-points`): at an admissible picture, every
height agrees with an affine function on a closed neighbourhood with at most three members.
Admissibility gives three members with independent picture points, which are then all of it, and
the heights there are matched by the inverse of the matrix of those points. -/
theorem _root_.Graph.IsAdmissiblePicture.exists_dotProduct_of_ncard_closedNbhd_le_three
    [Finite α] {G : Graph α β} {q : α × Fin 2 → K} (hq : G.IsAdmissiblePicture q) {v : α}
    (hv : v ∈ V(G)) (h3 : (G.closedNbhd v).ncard ≤ 3) (z : α → K) :
    ∃ h : Fin 3 → K, ∀ w ∈ G.closedNbhd v, z w = h ⬝ᵥ pencilPicturePoint q w := by
  obtain ⟨t, ht, hli⟩ := hq.2 v hv
  have htinj : Function.Injective t := fun i j hij => hli.injective (by simp [hij])
  have hrange : Set.range t = G.closedNbhd v := by
    refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact ht i) ?_ (Set.toFinite _)
    rw [Set.ncard_range_of_injective htinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h3
  set M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i => pencilPicturePoint q (t i) with hM
  have hunit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hli
  refine ⟨Matrix.mulVec M⁻¹ (fun i => z (t i)), fun w hw => ?_⟩
  rw [← hrange] at hw
  obtain ⟨i, rfl⟩ := hw
  have hMM : M.mulVec (Matrix.mulVec M⁻¹ (fun i => z (t i))) = fun i => z (t i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      Matrix.one_mulVec]
  have := congr_fun hMM i
  rw [← this, dotProduct_comm]
  rfl

/-! ## Heights extend past one body (`lem:pencil-heights-extend`) -/

/-- **Heights extend past one body** (`lem:pencil-heights-extend`): if `a` is the only body of `V₁`
with a neighbour outside `V₁`, restriction maps `L_G(q)` onto `L_{G[V₁]}(q)`, at every picture `q`.
Extend `z₁ ∈ L_{G[V₁]}(q)` to the bodies outside `V₁` by the affine function `h` that `z₁` agrees
with on the closed neighbourhood of `a` in `G[V₁]`. The closed neighbourhood of a body of `V₁` other
than `a` lies in `V₁`, and the bodies of `V₁` in any other one lie in that of `a`, where `z₁` agrees
with `h`. -/
theorem _root_.Graph.exists_liftingRestrict_eq {G : Graph α β} {V₁ : Set α} (hsub : V₁ ⊆ V(G))
    {a : α} (ha : a ∈ V₁) (hout : ∀ e x y, G.IsLink e x y → x ∈ V₁ → y ∉ V₁ → x = a)
    {q : α × Fin 2 → K} {z₁ : α → K} (hz₁ : z₁ ∈ (G.induce V₁).liftingSpace q) :
    ∃ z ∈ G.liftingSpace q, Graph.liftingRestrict V₁ z = z₁ := by
  classical
  obtain ⟨h, hh⟩ := hz₁.2 a ha
  set z : α → K := fun w => if w ∈ V₁ then z₁ w
    else if w ∈ V(G) then h ⬝ᵥ pencilPicturePoint q w else 0 with hzdef
  have hz : ∀ w ∈ V₁, z w = z₁ w := fun w hw => by simp [hzdef, hw]
  -- a neighbour in `V₁` of a body of `V₁` is a neighbour in `G[V₁]`
  have hnbhd : ∀ x ∈ V₁, ∀ w ∈ G.closedNbhd x, w ∈ V₁ → w ∈ (G.induce V₁).closedNbhd x := by
    rintro x hx w (rfl | ⟨e, he⟩) hw
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, hx, hw⟩
  refine ⟨z, ⟨fun w hw => by simp [hzdef, hw, mt (@hsub w) hw], fun x hx => ?_⟩, ?_⟩
  · by_cases hxa : x ∈ V₁ ∧ x ≠ a
    · obtain ⟨h', hh'⟩ := hz₁.2 x hxa.1
      refine ⟨h', fun w hw => ?_⟩
      have hw₁ : w ∈ V₁ := by
        by_contra hw₁
        rcases hw with rfl | ⟨e, he⟩
        · exact hw₁ hxa.1
        · exact hxa.2 (hout e x w he hxa.1 hw₁)
      rw [hz w hw₁]
      exact hh' w (hnbhd x hxa.1 w hw hw₁)
    · refine ⟨h, fun w hw => ?_⟩
      by_cases hw₁ : w ∈ V₁
      · rw [hz w hw₁]
        by_cases hx₁ : x ∈ V₁
        · obtain rfl : x = a := by_contra fun h' => hxa ⟨hx₁, h'⟩
          exact hh w (hnbhd x hx₁ w hw hw₁)
        · rcases hw with rfl | ⟨e, he⟩
          · exact absurd hw₁ hx₁
          · exact hh w (Or.inl (hout e w x he.symm hw₁ hx₁))
      · simp [hzdef, hw₁, Graph.closedNbhd_subset_vertexSet hx hw]
  · funext w
    by_cases hw₁ : w ∈ V₁
    · rw [Graph.liftingRestrict_apply, ite_eq_left hw₁, hz w hw₁]
    · rw [Graph.liftingRestrict_apply, ite_eq_right hw₁, hz₁.1 w hw₁]

/-! ## The bodies of a path

A path of bridges is given by explicit hypotheses, not by a structure: its interior bodies are
`x : Fin k → α`, and `pathVertex a x b : Fin (k + 2) → α` is the sequence `a, x 0, …, x (k - 1), b`
of its bodies, whose consecutive terms its `k + 1` edges link in order. -/

/-- **The sequence of bodies of a path** (the notation of the formal statements of
`thm:pencil-path-of-bridges` and `def:pencil-chain`): `a`, the interior bodies `x 0, …, x (k - 1)`,
then `b`, as one `Fin (k + 2) → α`. -/
def pathVertex {k : ℕ} (a : α) (x : Fin k → α) (b : α) : Fin (k + 2) → α :=
  Fin.snoc (Fin.cons a x) b

/-- **The path sequence starts at `a`** (a step of `thm:pencil-path-of-bridges` and of the ear and
cycle steps). -/
@[simp] theorem pathVertex_zero {k : ℕ} (a : α) (x : Fin k → α) (b : α) :
    pathVertex a x b 0 = a := by
  simp [pathVertex]

/-- **The path sequence ends at `b`** (a step of `lem:relative-screws-path` and of the ear and cycle
steps): the last index `k + 1` is sent to `b`. -/
theorem pathVertex_last {k : ℕ} (a : α) (x : Fin k → α) (b : α) :
    pathVertex a x b (Fin.last (k + 1)) = b := by
  simp [pathVertex]

/-- The path sequence with one more body `a` in front of `x`, started at `a'`. -/
theorem pathVertex_cons {k : ℕ} (a' a : α) (x : Fin k → α) (b : α) :
    pathVertex a' (Fin.cons a x) b = Fin.cons a' (pathVertex a x b) := by
  rw [pathVertex, pathVertex, Fin.cons_snoc_eq_snoc_cons]

/-- The path edges of the sequence extended by one more body `a` in front, from `a'` along
`g`. -/
theorem isLink_pathVertex_cons {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b a' : α}
    {e : Fin (k + 1) → β} {g : β}
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hg : G.IsLink g a' a) :
    ∀ i : Fin (k + 2), G.IsLink ((Fin.cons g e : Fin (k + 2) → β) i)
      (pathVertex a' (Fin.cons a x) b i.castSucc) (pathVertex a' (Fin.cons a x) b i.succ) := by
  rw [pathVertex_cons]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, pathVertex_zero]
    exact hg
  · rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    exact hpath j

/-- **The three kinds of position in the path sequence** (a step of `thm:pencil-path-of-bridges` and
of the ear and cycle steps): index `0` is `a`, an index of value `i + 1` is the interior body `x i`,
and index `k + 1` is `b`. Read off by value, so index arithmetic goes to `omega`. -/
theorem pathVertex_cases {k : ℕ} (a : α) (x : Fin k → α) (b : α) (m : Fin (k + 2)) :
    (m.val = 0 ∧ pathVertex a x b m = a) ∨
      (∃ i : Fin k, m.val = i.val + 1 ∧ pathVertex a x b m = x i) ∨
      (m.val = k + 1 ∧ pathVertex a x b m = b) := by
  induction m using Fin.lastCases with
  | last => exact Or.inr (Or.inr ⟨by simp, by simp [pathVertex]⟩)
  | cast i =>
    rw [pathVertex, Fin.snoc_castSucc]
    induction i using Fin.cases with
    | zero => exact Or.inl ⟨by simp, by simp⟩
    | succ i' => exact Or.inr (Or.inl ⟨i', by simp, by simp⟩)

/-- The interior body `x i` sits at index `i + 1` of the path sequence. -/
theorem pathVertex_succ_castSucc {α : Type*} {n : ℕ} (a b : α) (x : Fin n → α) (i : Fin n) :
    pathVertex a x b i.succ.castSucc = x i := by
  rw [pathVertex, Fin.snoc_castSucc, Fin.cons_succ]

/-- The path sequence at an index of value `i + 1` is the interior body `x i`. -/
theorem pathVertex_eq_of_val_eq {α : Type*} {n : ℕ} (a b : α) (x : Fin n → α) {idx : Fin (n + 2)}
    {i : Fin n} (h : (idx : ℕ) = i + 1) : pathVertex a x b idx = x i := by
  have : idx = i.succ.castSucc := Fin.ext (by simp [h])
  rw [this]; exact pathVertex_succ_castSucc _ _ _ _

/-- The path sequence is affine in its interior bodies: moving them along `x'` moves the sequence
along `pathVertex 0 x' 0`, the ends fixed. -/
theorem pathVertex_add_smul {α : Type*} [AddCommGroup α] [Module K α] {n : ℕ} (a b : α)
    (x x' : Fin n → α) (t : K) :
    pathVertex a (x + t • x') b = pathVertex a x b + t • pathVertex 0 x' 0 := by
  funext m
  induction m using Fin.lastCases with
  | last => simp [pathVertex]
  | cast i =>
    induction i using Fin.cases with
    | zero => simp [pathVertex]
    | succ i =>
      simp only [pathVertex, Fin.snoc_castSucc, Fin.cons_succ, Pi.add_apply, Pi.smul_apply]

/-- The path sequence of scaled interior bodies is the path sequence scaled, by `1` at the ends and
`c i` at the body `i`. -/
theorem pathVertex_smul_comp {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (pa pb : V)
    (Y : Fin n → V) (c : Fin n → K) (j : Fin (n + 2)) :
    pathVertex pa (fun i => c i • Y i) pb j =
      (Fin.snoc (Fin.cons 1 c : Fin (n + 1) → K) 1 : Fin (n + 2) → K) j • pathVertex pa Y pb j := by
  induction j using Fin.lastCases with
  | last => simp [pathVertex]
  | cast i =>
    induction i using Fin.cases with
    | zero => simp [pathVertex]
    | succ i => simp only [pathVertex, Fin.snoc_castSucc, Fin.cons_succ]

/-- A function carries the path sequence to the path sequence of the images:
`f (pathVertex a x b j) = pathVertex (f a) (f ∘ x) (f b) j`. -/
theorem pathVertex_map {V W : Type*} {n : ℕ} (f : V → W) (a b : V) (x : Fin n → V)
    (j : Fin (n + 2)) : f (pathVertex a x b j) = pathVertex (f a) (f ∘ x) (f b) j := by
  induction j using Fin.lastCases with
  | last => simp [pathVertex]
  | cast i =>
    induction i using Fin.cases with
    | zero => simp [pathVertex]
    | succ i =>
      simp only [pathVertex, Fin.snoc_castSucc, Fin.cons_succ, Function.comp_apply]

/-- Removing the second interior body from the path sequence: `pathVertex a (x ∘ succAbove 1) b j`
is `pathVertex a x b (succAbove 2 j)`. -/
theorem pathVertex_comp_succAbove_one {k : ℕ} (a b : α) (x : Fin (k + 3) → α) (j : Fin (k + 4)) :
    pathVertex a (x ∘ Fin.succAbove 1) b j = pathVertex a x b (Fin.succAbove 2 j) := by
  rcases pathVertex_cases a (x ∘ Fin.succAbove 1) b j with ⟨h, h'⟩ | ⟨i, h, h'⟩ | ⟨h, h'⟩
  · have hj : j = 0 := Fin.ext h
    subst hj
    rw [h']
    have : (Fin.succAbove 2 (0 : Fin (k + 4)) : Fin (k + 5)) = 0 := by
      rw [Fin.ext_iff, Fin.val_succAbove, Fin.val_two]; simp
    rw [this, pathVertex_zero]
  · rw [h', pathVertex_eq_of_val_eq a b x (i := Fin.succAbove 1 i)]
    · rfl
    · rw [Fin.val_succAbove, Fin.val_succAbove, Fin.val_two, Fin.val_one]
      split_ifs <;> omega
  · have hj : j = Fin.last _ := Fin.ext (by simpa using h)
    subst hj
    have : (Fin.succAbove 2 (Fin.last (k + 3)) : Fin (k + 5)) = Fin.last (k + 4) := by
      rw [Fin.ext_iff, Fin.val_succAbove, Fin.val_two]; simp
    rw [h', this, pathVertex_last]

/-! ## A path of bridges: the counts (`thm:pencil-path-of-bridges`)

`thm:pencil-path-of-bridges` counts the rank and the deficiency directly along the path, rather than
apply the step one bridge at a time, which would ask a graph whose only body is a path body to
attain; no picture of such a graph is admissible. It cuts once at the last bridge, whose far side is
`V₂`, and adds up along the prefixes `V₁ ∪ {x i | i < j}` of the path, from each of which the next
body `x j` hangs by the single edge `e j`. -/

/-- A position of the path sequence lying in a set that avoids the interior is an end. -/
theorem val_eq_zero_or_of_pathVertex_mem {k : ℕ} {x : Fin k → α} {a b : α} {V : Set α}
    (hxV : ∀ i, x i ∉ V) {m : Fin (k + 2)} (hm : pathVertex a x b m ∈ V) :
    m.val = 0 ∨ m.val = k + 1 := by
  rcases pathVertex_cases a x b m with ⟨h, -⟩ | ⟨i, -, h⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact absurd (h ▸ hm) (hxV i)
  · exact Or.inr h

/-- The body at a position of value zero. -/
theorem pathVertex_eq_of_val_eq_zero {k : ℕ} (a : α) (x : Fin k → α) (b : α) {m : Fin (k + 2)}
    (hm : m.val = 0) : pathVertex a x b m = a := by
  rcases pathVertex_cases a x b m with ⟨-, h⟩ | ⟨i, h', -⟩ | ⟨h', -⟩
  · exact h
  · omega
  · omega

/-- The body at a position of value `k + 1`. -/
theorem pathVertex_eq_of_val_eq_last {k : ℕ} (a : α) (x : Fin k → α) (b : α) {m : Fin (k + 2)}
    (hm : m.val = k + 1) : pathVertex a x b m = b := by
  rcases pathVertex_cases a x b m with ⟨h', -⟩ | ⟨i, h', -⟩ | ⟨-, h⟩
  · omega
  · omega
  · exact h

/-- Every body of the path sequence is `a`, `b` or an interior body. -/
theorem pathVertex_mem_insert_insert_range {k : ℕ} (a : α) (x : Fin k → α) (b : α)
    (m : Fin (k + 2)) : pathVertex a x b m ∈ insert b (insert a (Set.range x)) := by
  rcases pathVertex_cases a x b m with ⟨-, h⟩ | ⟨i, -, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · exact Or.inl rfl

/-- **An interior position, by value** (a step of `thm:pencil-path-of-bridges` and of the ear and
cycle
steps): an index of value `i + 1` is sent to the interior body `x i`. -/
theorem pathVertex_eq_of_val_eq_succ {k : ℕ} (a : α) (x : Fin k → α) (b : α) {m : Fin (k + 2)}
    {i : Fin k} (h : m.val = i.val + 1) : pathVertex a x b m = x i := by
  rcases pathVertex_cases a x b m with ⟨hm, -⟩ | ⟨i', hm, h'⟩ | ⟨hm, -⟩
  · omega
  · rw [h', show i' = i from Fin.ext (by omega)]
  · omega

/-- **An interior position, by index** (a step of `thm:pencil-chain-long`
and `thm:pencil-cycle`): the index `j + 1` is sent to the
interior
body `x j` (`pathVertex_eq_of_val_eq_succ` at a literal index). -/
theorem pathVertex_val_succ {k : ℕ} (a : α) (x : Fin k → α) (b : α) (j : ℕ) (hj : j < k) :
    pathVertex a x b ⟨j + 1, by omega⟩ = x ⟨j, hj⟩ :=
  pathVertex_eq_of_val_eq_succ a x b rfl

/-- **A path of distinct bodies has an injective sequence** (a step of `lem:block-rank-chain` and of
the ear and cycle steps): with the interior bodies distinct and different from both ends, and
`a ≠ b`, no two positions carry the same body. Read off position by position
(`pathVertex_cases`). -/
theorem pathVertex_injective {k : ℕ} {x : Fin k → α} {a b : α} (hinj : Function.Injective x)
    (hax : ∀ i, x i ≠ a) (hbx : ∀ i, x i ≠ b) (hab : a ≠ b) :
    Function.Injective (pathVertex a x b) := by
  intro m m' h
  rcases pathVertex_cases a x b m with ⟨hm, h1⟩ | ⟨i, hm, h1⟩ | ⟨hm, h1⟩ <;>
  rcases pathVertex_cases a x b m' with ⟨hm', h2⟩ | ⟨i', hm', h2⟩ | ⟨hm', h2⟩ <;>
  rw [h1, h2] at h
  · exact Fin.ext (by omega)
  · exact absurd h.symm (hax i')
  · exact absurd h hab
  · exact absurd h (hax i)
  · rw [hinj h] at hm; exact Fin.ext (by omega)
  · exact absurd h (hbx i)
  · exact absurd h.symm hab
  · exact absurd h.symm (hbx i')
  · exact Fin.ext (by omega)

/-- **The edges of a path of distinct bodies are distinct** (a step of
`thm:pencil-chain-two` and of the structural coverage): the labels `e i` of the
path's
`k + 1` edges are pairwise different, since their pairs of ends differ (`pathVertex_injective`). -/
theorem pathEdge_injective {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b : α}
    {e : Fin (k + 1) → β} (hinj : Function.Injective x) (hax : ∀ i, x i ≠ a)
    (hbx : ∀ i, x i ≠ b) (hab : a ≠ b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ)) :
    Function.Injective e := by
  have hpv := pathVertex_injective hinj hax hbx hab
  intro i j hij
  have h1 := hpath i
  rw [hij] at h1
  rcases h1.eq_and_eq_or_eq_and_eq (hpath j) with ⟨h, -⟩ | ⟨h, h'⟩
  · exact Fin.castSucc_injective _ (hpv h)
  · have e1 := congrArg Fin.val (hpv h)
    have e2 := congrArg Fin.val (hpv h')
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
    omega

/-- **The two interior bodies of a path in a loopless graph are distinct** (a step of
`thm:pencil-chain-two`): the middle edge of the path `a, x 0, x 1, b` links `x 0` to
`x 1`, which are therefore distinct, so `x` is injective. -/
theorem injective_of_isLink_pathVertex_two {G : Graph α β} (hG : G.Loopless) {x : Fin 2 → α}
    {a b : α} {e : Fin 3 → β}
    (hpath : ∀ i : Fin 3,
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ)) :
    Function.Injective x := by
  have h01 : x 0 ≠ x 1 := (hpath 1).ne
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h01 | exact absurd hij.symm h01

/-- **Where an interior body sits in the path sequence** (a step of `lem:pencil-chain-heights` and
of the structural coverage): with the interior bodies distinct and different from both ends, `x i`
sits exactly at the index of value `i + 1`. No injectivity of the whole sequence is needed, so
`a = b` (a closed ear) is allowed. -/
theorem pathVertex_eq_x_iff {k : ℕ} {x : Fin k → α} {a b : α} (hinj : Function.Injective x)
    (hax : ∀ i, x i ≠ a) (hbx : ∀ i, x i ≠ b) (m : Fin (k + 2)) (i : Fin k) :
    pathVertex a x b m = x i ↔ m.val = i.val + 1 := by
  rcases pathVertex_cases a x b m with ⟨hm, h⟩ | ⟨i', hm, h⟩ | ⟨hm, h⟩
  · rw [h]; exact ⟨fun h' => absurd h'.symm (hax i), fun h' => by omega⟩
  · rw [h]; exact ⟨fun h' => by rw [hinj h'] at hm; exact hm,
      fun h' => congrArg x (Fin.ext (by omega))⟩
  · rw [h]; exact ⟨fun h' => absurd h'.symm (hbx i), fun h' => by omega⟩

/-- **The path read from its other end** (a step of the structural coverage):
`pathVertex b (x ∘ Fin.rev) a` is `pathVertex a x b` backwards. -/
theorem pathVertex_rev {k : ℕ} (a : α) (x : Fin k → α) (b : α) (m : Fin (k + 2)) :
    pathVertex b (x ∘ Fin.rev) a m = pathVertex a x b m.rev := by
  have hrev := Fin.val_rev m
  rcases pathVertex_cases b (x ∘ Fin.rev) a m with ⟨hm, h⟩ | ⟨i, hm, h⟩ | ⟨hm, h⟩
  · rw [h]
    rcases pathVertex_cases a x b m.rev with ⟨hm', -⟩ | ⟨i', hm', -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · exact h'.symm
  · rw [h]
    rcases pathVertex_cases a x b m.rev with ⟨hm', -⟩ | ⟨i', hm', h'⟩ | ⟨hm', -⟩
    · omega
    · rw [h', Function.comp_apply]
      congr 1
      ext
      simp [Fin.val_rev]
      omega
    · omega
  · rw [h]
    rcases pathVertex_cases a x b m.rev with ⟨-, h'⟩ | ⟨i', hm', -⟩ | ⟨hm', -⟩
    · exact h'.symm
    · omega
    · omega

/-- The path edges of the sequence read from its other end. -/
theorem isLink_pathVertex_rev {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b : α}
    {e : Fin (k + 1) → β}
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ)) :
    ∀ i : Fin (k + 1), G.IsLink ((e ∘ Fin.rev) i)
      (pathVertex b (x ∘ Fin.rev) a i.castSucc) (pathVertex b (x ∘ Fin.rev) a i.succ) := by
  intro i
  rw [pathVertex_rev, pathVertex_rev, Fin.rev_castSucc, Fin.rev_succ]
  exact (hpath i.rev).symm

/-- **Which path positions lie in a prefix** (a step of `thm:pencil-path-of-bridges` and of
`lem:block-rank-path`): for `j ≤ k`, the prefix `V₁ ∪ {x i | i < j}` contains exactly the path
positions `0, …, j`, that is `a` and the first `j` interior bodies. This needs `a` in `V₁`, the
interior bodies distinct and outside `V₁`, and `b` outside `V₁` and not an interior body. -/
theorem pathVertex_mem_union_image_iff {k : ℕ} {V₁ : Set α} {x : Fin k → α} {a b : α}
    (hxV₁ : ∀ i, x i ∉ V₁) (hinj : Function.Injective x) (ha : a ∈ V₁) (hb : b ∉ V₁)
    (hbx : ∀ i, x i ≠ b) {j : ℕ} (hj : j ≤ k) (m : Fin (k + 2)) :
    pathVertex a x b m ∈ V₁ ∪ x '' {i | i.val < j} ↔ m.val ≤ j := by
  rcases pathVertex_cases a x b m with ⟨hm, h⟩ | ⟨i, hm, h⟩ | ⟨hm, h⟩
  · rw [h, hm]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Or.inl ha⟩
  · rw [h, hm]
    constructor
    · rintro (h1 | ⟨i', hi', hii'⟩)
      · exact absurd h1 (hxV₁ i)
      · rw [hinj hii'] at hi'
        exact hi'
    · intro hij
      exact Or.inr ⟨i, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩
  · rw [h, hm]
    constructor
    · rintro (h1 | ⟨i', -, hi'⟩)
      · exact absurd h1 hb
      · exact absurd hi' (hbx i')
    · intro hkj
      omega

/-- **The only edge leaving a prefix of the path is the next path edge** (a step of
`thm:pencil-path-of-bridges` and of `lem:block-rank-path`): for `j ≤ k`, the one edge of `G` with
exactly
one end in `V₁ ∪ {x i | i < j}` is `e j`, from position `j` to position `j + 1`. Every other edge
lies inside `V₁` or inside `V₂` (`hsep`), and a path edge `e i` with `i ≠ j` has both ends on one
side of the prefix (`pathVertex_mem_union_image_iff`). At `j = k` this is the last bridge, into
`V₂`. -/
theorem _root_.Graph.cutEdges_union_image_of_bridgePath {G : Graph α β} {V₁ V₂ : Set α}
    (hdisj : Disjoint V₁ V₂) {k : ℕ} {x : Fin k → α} (hxV₁ : ∀ i, x i ∉ V₁)
    (hxV₂ : ∀ i, x i ∉ V₂) (hinj : Function.Injective x) {a b : α} (ha : a ∈ V₁) (hb : b ∈ V₂)
    {e : Fin (k + 1) → β}
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u v, G.IsLink f u v → (∀ i, f ≠ e i) →
      (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂))
    {j : ℕ} (hj : j ≤ k) :
    G.cutEdges (V₁ ∪ x '' {i | i.val < j}) = {e ⟨j, Nat.lt_succ_of_le hj⟩} := by
  have hmem := pathVertex_mem_union_image_iff hxV₁ hinj ha
    (fun h => Set.disjoint_left.mp hdisj h hb) (fun i h => hxV₂ i (h ▸ hb)) hj
  ext f
  simp only [Graph.cutEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, u, v, hl, hu, hv⟩
    by_cases hf : ∃ i, f = e i
    · obtain ⟨i, rfl⟩ := hf
      rcases hl.eq_and_eq_or_eq_and_eq (hpath i) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hmem] at hu hv
        simp only [Fin.val_castSucc, Fin.val_succ] at hu hv
        exact congrArg e (Fin.ext (by simp only; omega))
      · rw [hmem] at hu hv
        simp only [Fin.val_castSucc, Fin.val_succ] at hu hv
        omega
    · rcases hsep f u v hl (fun i h => hf ⟨i, h⟩) with ⟨-, hv1⟩ | ⟨hu2, -⟩
      · exact absurd (Or.inl hv1) hv
      · rcases hu with hu1 | ⟨i, -, rfl⟩
        · exact absurd hu2 (Set.disjoint_left.mp hdisj hu1)
        · exact absurd hu2 (hxV₂ i)
  · rintro rfl
    refine ⟨(hpath _).edge_mem, _, _, hpath _, ?_, ?_⟩
    · rw [hmem]; simp
    · rw [hmem]; simp

/-- **The full prefix is every interior body** (a step of `thm:pencil-path-of-bridges` and of
`lem:block-rank-path`): `{x i | i < k} = range x` for `x : Fin k → α`. -/
theorem image_val_lt_eq_range {k : ℕ} (x : Fin k → α) :
    x '' {i | i.val < k} = Set.range x := by
  ext w; simp [Fin.is_lt]

private theorem union_image_val_lt_succ {k : ℕ} (V₁ : Set α) (x : Fin k → α) {j : ℕ}
    (hj : j < k) :
    V₁ ∪ x '' {i | i.val < j + 1} = (V₁ ∪ x '' {i | i.val < j}) ∪ {x ⟨j, hj⟩} := by
  ext w
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inr (congrArg x (Fin.ext hi))
  · rintro ((h | ⟨i, hi, rfl⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, rfl⟩
    · exact Or.inr ⟨_, by simp, rfl⟩

/-- **Each path body adds one to the deficiency** (`thm:pencil-path-of-bridges`, its count of the
deficiency along the path): `def(G[V₁ ∪ {x 0, …, x (k − 1)}]) = def(G[V₁]) + k`. Adding the bodies
one at a time, `x j` hangs from the prefix before it by the single edge `e j`
(`Graph.cutEdges_union_image_of_bridgePath`), so KT Lemma 3.6 in its pendant form
`Graph.deficiency_induce_union_singleton` (`lem:cut-edge-decomposition`, its third claim) adds `1`
at each step. -/
theorem _root_.Graph.deficiency_induce_union_range_of_bridgePath [Finite α] [Finite β]
    {G : Graph α β} [G.Loopless] {n : ℕ} {V₁ V₂ : Set α}
    (hdisj : Disjoint V₁ V₂) {k : ℕ} {x : Fin k → α} (hxV₁ : ∀ i, x i ∉ V₁)
    (hxV₂ : ∀ i, x i ∉ V₂) (hinj : Function.Injective x) {a b : α} (ha : a ∈ V₁) (hb : b ∈ V₂)
    {e : Fin (k + 1) → β}
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u v, G.IsLink f u v → (∀ i, f ≠ e i) →
      (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) :
    (G.induce (V₁ ∪ Set.range x)).deficiency n = (G.induce V₁).deficiency n + k := by
  have hmem := fun j (hj : j ≤ k) => pathVertex_mem_union_image_iff hxV₁ hinj ha
    (fun h => Set.disjoint_left.mp hdisj h hb) (fun i h => hxV₂ i (h ▸ hb)) hj
  have hstep : ∀ j, j ≤ k → (G.induce (V₁ ∪ x '' {i | i.val < j})).deficiency n
      = (G.induce V₁).deficiency n + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjk : j < k := hj
      have hxj : pathVertex a x b (⟨j, by omega⟩ : Fin (k + 1)).succ = x ⟨j, hjk⟩ :=
        pathVertex_eq_of_val_eq_succ a x b (by simp)
      have hl := hpath ⟨j, by omega⟩
      rw [hxj] at hl
      rw [union_image_val_lt_succ V₁ x hjk,
        Graph.deficiency_induce_union_singleton (n := n) hl
          ((hmem _ hjk.le _).mpr (by simp))
          (by rw [← hxj, hmem _ hjk.le]; simp)
          (by rw [Graph.cutEdges_union_image_of_bridgePath hdisj hxV₁ hxV₂ hinj ha hb hpath hsep
            hjk.le, Set.ncard_singleton]),
        ih hjk.le]
      push_cast
      ring
  simpa [image_val_lt_eq_range] using hstep k le_rfl

/-- **Each path body adds at least `D − 1` to the rank** (a step of `thm:pencil-path-of-bridges` and
of
`lem:block-rank-path`): with every hinge nonzero,
`finrank(G[V₁]) + (screwDim d − 1)·k ≤ finrank(G[V₁ ∪ {x 0, …, x (k − 1)}])`. As for the deficiency
(`Graph.deficiency_induce_union_range_of_bridgePath`), with the pendant-body form of
`lem:block-rank-cut`, `BodyHingeFramework.add_le_finrank_span_rigidityRows_induce_union_singleton`,
at each step. -/
theorem BodyHingeFramework.add_le_finrank_span_rigidityRows_induce_union_range_of_bridgePath
    {d : ℕ} [Finite α] {G : Graph α β} (ext : β → ScrewSpace K d)
    (hext : ∀ e u v, G.IsLink e u v → ext e ≠ 0) {V₁ V₂ : Set α}
    (hdisj : Disjoint V₁ V₂) {k : ℕ} {x : Fin k → α} (hxV₁ : ∀ i, x i ∉ V₁)
    (hxV₂ : ∀ i, x i ∉ V₂) (hinj : Function.Injective x) {a b : α} (ha : a ∈ V₁) (hb : b ∈ V₂)
    {e : Fin (k + 1) → β}
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ)) :
    Module.finrank K (Submodule.span K
        (⟨G.induce V₁, ext⟩ : BodyHingeFramework K d α β).rigidityRows) + (screwDim d - 1) * k
      ≤ Module.finrank K (Submodule.span K
        (⟨G.induce (V₁ ∪ Set.range x), ext⟩ : BodyHingeFramework K d α β).rigidityRows) := by
  have hmem := fun j (hj : j ≤ k) => pathVertex_mem_union_image_iff hxV₁ hinj ha
    (fun h => Set.disjoint_left.mp hdisj h hb) (fun i h => hxV₂ i (h ▸ hb)) hj
  have hstep : ∀ j, j ≤ k → Module.finrank K (Submodule.span K
        (⟨G.induce V₁, ext⟩ : BodyHingeFramework K d α β).rigidityRows) + (screwDim d - 1) * j
      ≤ Module.finrank K (Submodule.span K (⟨G.induce (V₁ ∪ x '' {i | i.val < j}), ext⟩ :
        BodyHingeFramework K d α β).rigidityRows) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show x '' {i : Fin k | i.val < 0} = ∅ by simp, Set.union_empty, Nat.mul_zero,
        Nat.add_zero]
    | succ j ih =>
      intro hj
      have hjk : j < k := hj
      have hxj : pathVertex a x b (⟨j, by omega⟩ : Fin (k + 1)).succ = x ⟨j, hjk⟩ :=
        pathVertex_eq_of_val_eq_succ a x b (by simp)
      have hl := hpath ⟨j, by omega⟩
      rw [hxj] at hl
      have hu₀ := (hmem _ hjk.le (Fin.castSucc ⟨j, by omega⟩)).mpr (by simp)
      have hw₀ : x ⟨j, hjk⟩ ∉ V₁ ∪ x '' {i | i.val < j} := by
        rw [← hxj, hmem _ hjk.le]
        simp
      have h1 := BodyHingeFramework.add_le_finrank_span_rigidityRows_induce_union_singleton ext hl
        hu₀ hw₀ hext
      rw [union_image_val_lt_succ V₁ x hjk]
      have := ih hjk.le
      rw [Nat.mul_succ]
      omega
  have := hstep k le_rfl
  rwa [image_val_lt_eq_range] at this

end CombinatorialRigidity.Molecular
