/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Motive

/-!
# The cross product of `K⁴` and the pencil chart

The parametrization of the nondegenerate realizations (`def:pencil-parametrization`,
`sec:pencil-parametrization`), and the cross product it is built from.

For `x, y, z ∈ K⁴`, `cross₃ x y z` is the vector with `cross₃ x y z ⬝ᵥ w = det[x, y, z, w]` for
every `w`: the product `y₁ × y₂ × y₃` of the chapter, and the plane normal of
`lem:pencil-lifted-points-realization`. It is orthogonal to `x`, `y` and `z`, linear in `z`,
and nonzero exactly when the three are linearly independent.

The chart takes, at each body `v`, a vector `hubNormal v` and two triples of padding vectors
(`PencilSeed`), and two selectors, which list the closed hub-neighbourhood and the closed
neighbourhood of each body in three slots (`IsFin3SelectorOf`). The normal of a hub is its
`hubNormal`; the point of a body is the `cross₃` of the `hubNormal`s its hub selector lists, padded
to three vectors; and the normal of a body that is not a hub is the `cross₃` of the points its
neighbour selector lists, padded likewise. At well-formed parameters (`PencilChartWF`: the selectors
list their sets, the padded triples are independent, and so are the points of the two ends of every
link), the points and the normals satisfy the conditions of a nondegenerate pencil realization
(`def:pencil-nondegenerate`), and `EveryDimension/Lift.lean` gives them their hinges
(`mem_steerSet_of_pencilChartWF`).

## Main definitions

* `cross₃`: the cross product of three vectors of `K⁴`.
* `PencilSeed`, `IsFin3SelectorOf`, `pencilChartPoint`, `pencilChartNormal` and `PencilChartWF`: the
  chart.

## Main results

* `dotProduct_cross₃`, `cross₃_dotProduct_fst` and `cross₃_ne_zero_iff_linearIndependent`: the cross
  product.
* `linearIndepOn_pencilChartNormal_closedHubNbhd` and `linearIndepOn_pencilChartPoint_closedNbhd`:
  at well-formed parameters, the normals are independent on every closed hub-neighbourhood, and the
  points on the closed neighbourhood of every body that is not a hub.
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K]
variable {α β : Type*}

/-! ## The cross product of `K⁴`

`cross₃ x y z` is the vector that represents, through the dot product, the linear functional
`w ↦ det[x, y, z, w]` (`Pi.basisFun`'s `toDualEquiv`), so that `cross₃ x y z ⬝ᵥ w = det[x, y, z, w]`
for every `w` (`dotProduct_cross₃`). From this:

* it is orthogonal to `x`, `y` and `z`, as a determinant with two equal rows vanishes
  (`cross₃_dotProduct_fst`, `cross₃_dotProduct_snd`, `cross₃_dotProduct_thd`);
* it is nonzero exactly when `x`, `y` and `z` are linearly independent
  (`cross₃_ne_zero_iff_linearIndependent`).

`cross₃_apply` (`Engine.lean`) writes its coordinates as determinants, polynomials in those of `x`,
`y` and `z`. -/

/-- The linear functional `w ↦ det[x, y, z, w]` that defines `cross₃`, written with
`Matrix.updateRow` at row `3`, so that its linearity in `w` is `Matrix.det_updateRow_add` and
`Matrix.det_updateRow_smul`. -/
def cross₃Functional (x y z : Fin 4 → K) : (Fin 4 → K) →ₗ[K] K where
  toFun w := Matrix.det ((Matrix.of ![x, y, z, (0 : Fin 4 → K)]).updateRow 3 w)
  map_add' w1 w2 := Matrix.det_updateRow_add _ 3 w1 w2
  map_smul' c w := Matrix.det_updateRow_smul _ 3 c w

/-- **The cross product of three vectors of `K⁴`** (the product `y₁ × y₂ × y₃` of
`sec:pencil-parametrization`, and the plane normal of
`lem:pencil-lifted-points-realization`): the vector that represents, through the dot product,
the linear functional `w ↦ det[x, y, z, w]` (`cross₃Functional`). -/
noncomputable def cross₃ (x y z : Fin 4 → K) : Fin 4 → K :=
  (Pi.basisFun K (Fin 4)).toDualEquiv.symm (cross₃Functional x y z)

omit [Field K] in
/-- Replacing row `3` of the matrix with rows `x, y, z, w0` by `a` gives the matrix with rows
`x, y, z, a`, which turns the matrix of `cross₃Functional` into the one with rows `x, y, z, w`
(`dotProduct_cross₃`). -/
private theorem cons_updateRow_three (x y z w0 a : Fin 4 → K) :
    (Matrix.of ![x, y, z, w0]).updateRow 3 a = Matrix.of ![x, y, z, a] := by
  funext i j; fin_cases i <;> simp [Matrix.updateRow_apply]

/-- **The defining property of `cross₃`**: `cross₃ x y z ⬝ᵥ w = det[x, y, z, w]` for every `w`. The
other lemmas on `cross₃` follow from it. -/
theorem dotProduct_cross₃ (x y z w : Fin 4 → K) :
    cross₃ x y z ⬝ᵥ w = Matrix.det (Matrix.of ![x, y, z, w]) := by
  rw [← piBasisFun_toDual_eq_dotProduct, cross₃, ← Module.Basis.toDualEquiv_apply,
    LinearEquiv.apply_symm_apply]
  change Matrix.det ((Matrix.of ![x, y, z, (0 : Fin 4 → K)]).updateRow 3 w) = _
  rw [cons_updateRow_three]

/-- **`cross₃ x y z` is orthogonal to `x`**: `det[x, y, z, x]` has two equal rows. -/
theorem cross₃_dotProduct_fst (x y z : Fin 4 → K) : cross₃ x y z ⬝ᵥ x = 0 := by
  rw [dotProduct_cross₃]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl

/-- **`cross₃ x y z` is orthogonal to `y`**, as `cross₃_dotProduct_fst`. -/
theorem cross₃_dotProduct_snd (x y z : Fin 4 → K) : cross₃ x y z ⬝ᵥ y = 0 := by
  rw [dotProduct_cross₃]; exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl

/-- **`cross₃ x y z` is orthogonal to `z`**, as `cross₃_dotProduct_fst`. -/
theorem cross₃_dotProduct_thd (x y z : Fin 4 → K) : cross₃ x y z ⬝ᵥ z = 0 := by
  rw [dotProduct_cross₃]; exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl

/-- **`cross₃` is nonzero exactly when its arguments are independent**:
`cross₃ x y z ≠ 0 ↔ LinearIndependent K ![x, y, z]`. If `x, y, z` are dependent, so are `x, y, z, w`
for every `w` (`linearIndependent_finSnoc`), so `det[x, y, z, w] = 0`
(`Matrix.linearIndependent_rows_iff_det_ne_zero`) and `cross₃ x y z = 0`. If they are independent,
some `w` lies outside their span, of dimension `3 < 4`; then `x, y, z, w` are independent and
`det[x, y, z, w] ≠ 0`. -/
theorem cross₃_ne_zero_iff_linearIndependent (x y z : Fin 4 → K) :
    cross₃ x y z ≠ 0 ↔ LinearIndependent K ![x, y, z] := by
  constructor
  · intro hne
    by_contra hLI
    apply hne
    rw [← dotProduct_eq_zero_iff]
    intro w
    rw [dotProduct_cross₃]
    have hsnoc : ¬ LinearIndependent K (Fin.snoc ![x, y, z] w) := by
      rw [linearIndependent_finSnoc]
      exact fun h => hLI h.1
    rw [show Fin.snoc (![x, y, z] : Fin 3 → Fin 4 → K) w = ![x, y, z, w] from by
      funext i; fin_cases i <;> simp] at hsnoc
    exact not_not.mp (Matrix.linearIndependent_rows_iff_det_ne_zero.not.mp hsnoc)
  · intro hLI hzero
    obtain ⟨w, hw⟩ : ∃ w : Fin 4 → K, w ∉ Submodule.span K (Set.range ![x, y, z]) := by
      by_contra hcon
      push Not at hcon
      have htop : Submodule.span K (Set.range (![x, y, z] : Fin 3 → Fin 4 → K)) = ⊤ :=
        Submodule.eq_top_iff'.mpr hcon
      have h3 : Module.finrank K
          (Submodule.span K (Set.range (![x, y, z] : Fin 3 → Fin 4 → K))) = 3 := by
        rw [finrank_span_eq_card hLI]; simp
      rw [htop, finrank_top, Module.finrank_fin_fun] at h3
      omega
    have hsnoc : LinearIndependent K (Fin.snoc ![x, y, z] w) :=
      linearIndependent_finSnoc.mpr ⟨hLI, hw⟩
    rw [show Fin.snoc (![x, y, z] : Fin 3 → Fin 4 → K) w = ![x, y, z, w] from by
      funext i; fin_cases i <;> simp] at hsnoc
    exact (Matrix.linearIndependent_rows_iff_det_ne_zero (A := Matrix.of ![x, y, z, w])).mp hsnoc
      (by rw [← dotProduct_cross₃, hzero, zero_dotProduct])

/-! ## The pencil chart

The parameters of the chart (`PencilSeed`) are, at each body `v`, a vector `hubNormal v`, the normal
of `v` when it is a hub, and two triples of padding vectors, `fillHub v` and `fillNbr v`. The
selectors `hubSel` and `nbrSel` list the closed hub-neighbourhood and the closed neighbourhood of a
body in three slots: `some w` puts `w` in a slot, and `none` leaves the slot to padding
(`IsFin3SelectorOf`). The two neighbourhoods are sets, so a selector fixes the order in which their
members enter `cross₃`; a set of at most three members has one
(`exists_isFin3SelectorOf_of_ncard_le_three`).

The point of `v` (`pencilChartPoint`) is the `cross₃` of the three vectors `hubSlotNormal`: the
`hubNormal` of each body that `hubSel v` lists, and `fillHub v` at the empty slots. The normal of
`v` (`pencilChartNormal`) is `hubNormal v` if `v` is a hub, and otherwise the `cross₃` of the three
vectors `nbrSlotPoint`: the point of each body that `nbrSel v` lists, and `fillNbr v` at the empty
slots. For fixed selectors, the coordinates of each are polynomials in the parameters.

`PencilChartWF` asks that the selectors list their sets, that the three vectors of each `cross₃` be
independent, and that the points of the two ends of every link be independent. When the selectors
list their sets, at any parameters, the point of `v` is orthogonal to the `hubNormal` of every body
of its closed hub-neighbourhood, and the normal of a body that is not a hub to the point of every
body of its closed neighbourhood (`dotProduct_pencilChartPoint_hubNormal_of_mem_closedHubNbhd`,
`dotProduct_pencilChartPoint_pencilChartNormal_of_mem_closedNbhd`), by the orthogonality of
`cross₃`. These are the incidences of a pencil realization. -/

/-- **The parameters of the pencil chart** (a step of `def:pencil-parametrization`): at each
body, a vector `hubNormal`, the normal of a hub, and two triples of padding vectors, `fillHub` for
the slots the hub selector leaves empty and `fillNbr` for those the neighbour selector leaves empty.
The normal of a body that is not a hub is the `cross₃` of the points of its closed neighbourhood,
padded by its own triple, so that the two paddings can be chosen independently. -/
structure PencilSeed (K : Type*) [Field K] (α : Type*) where
  /-- At each body, its normal when it is a hub (`pencilChartNormal`). -/
  hubNormal : α → Fin 4 → K
  /-- At each body `v`, the vectors at the slots that `hubSel v` leaves empty (`hubSlotNormal`), in
  the `cross₃` of `pencilChartPoint`. -/
  fillHub : α → Fin 3 → Fin 4 → K
  /-- At each body `v`, the vectors at the slots that `nbrSel v` leaves empty (`nbrSlotPoint`), in
  the `cross₃` of `pencilChartNormal` at a body that is not a hub. -/
  fillNbr : α → Fin 3 → Fin 4 → K

/-- **A selector of a set in three slots** (a step of `def:pencil-parametrization`):
`sel i = some w` puts `w` in slot `i`, and `sel i = none` leaves the slot empty.
`IsFin3SelectorOf s sel` says that every member of a slot lies in `s`, that every member of `s` is
in a slot, and that no member is in two slots; so `s` has at most three members. -/
def IsFin3SelectorOf (s : Set α) (sel : Fin 3 → Option α) : Prop :=
  (∀ i w, sel i = some w → w ∈ s) ∧ (∀ w ∈ s, ∃ i, sel i = some w) ∧
    (∀ i j w, sel i = some w → sel j = some w → i = j)

/-- **A set of at most three members has a selector** (a step of
`def:pencil-parametrization`): the members of `s`, listed by `Finset.toList`, fill the first
slots, and the others stay empty. No member is in two slots, as the list has no repeated entry
(`List.Nodup.getElem?_inj`). -/
theorem exists_isFin3SelectorOf_of_ncard_le_three [Finite α] {s : Set α} (hs : s.ncard ≤ 3) :
    ∃ sel : Fin 3 → Option α, IsFin3SelectorOf s sel := by
  classical
  have := Fintype.ofFinite α
  set l := s.toFinset.toList with hl
  have hlen : l.length ≤ 3 := by
    rw [hl, Finset.length_toList, ← Set.ncard_eq_toFinset_card']; exact hs
  have hnd : l.Nodup := Finset.nodup_toList _
  refine ⟨fun i => l[(i : ℕ)]?, ?_, ?_, ?_⟩
  · intro i w h
    have := List.mem_of_getElem? h
    simpa [hl] using this
  · intro w hw
    have hmem : w ∈ l := by simpa [hl] using hw
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨n, by omega⟩, by simp [hn]⟩
  · intro i j w hi hj
    exact Fin.ext ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp
      (hi.trans hj.symm))

/-- **Selectors of the closed hub-neighbourhoods and closed neighbourhoods** (the fixed order of
`def:pencil-parametrization`): they exist when every closed hub-neighbourhood has at most three
members, as the closed neighbourhood of a body that is not a hub has at most three
(`ncard_closedNbhd_le_three_of_not_pencilHub`). -/
theorem exists_selectors_of_ncard_closedHubNbhd_le_three [Finite α] [Finite β]
    {G : Graph α β}
    (hA : ∀ v, (G.closedHubNbhd v).ncard ≤ 3) :
    ∃ hubSel nbrSel : α → Fin 3 → Option α,
      (∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v)) ∧
      ∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v) := by
  classical
  choose hubSel hHubSel using fun v => exists_isFin3SelectorOf_of_ncard_le_three (hA v)
  choose nbrSel hNbrSel using fun (v : α) (hv : ¬ G.PencilHub v) =>
    exists_isFin3SelectorOf_of_ncard_le_three (ncard_closedNbhd_le_three_of_not_pencilHub hv)
  exact ⟨hubSel, fun v => if hv : G.PencilHub v then fun _ => none else nbrSel v hv, hHubSel,
    fun v hv => by simpa [hv] using hNbrSel v hv⟩

/-- **The slots a selector fills are the members of its set, one each** (a step of
`lem:pencil-parametrization`): if `sel` lists `s`, sending each slot that `sel` fills to its
member is a bijection onto `s`. The member of a slot lies in `s`, every member of `s` is in a slot,
and no member is in two, by the selector's three conditions. Through it a family is independent on
the filled slots exactly when the family of their members is independent on `s`
(`linearIndependent_equiv'`). -/
theorem IsFin3SelectorOf.exists_equiv_isSome {s : Set α} {sel : Fin 3 → Option α}
    (hsel : IsFin3SelectorOf s sel) :
    ∃ e : ↥{i | (sel i).isSome} ≃ ↥s, ∀ i : ↥{i | (sel i).isSome}, sel ↑i = some ↑(e i) := by
  have hex : ∀ i : ↥{i | (sel i).isSome}, ∃ w, sel ↑i = some w :=
    fun i => Option.isSome_iff_exists.mp i.2
  choose w hw using hex
  refine ⟨Equiv.ofBijective (fun i => ⟨w i, hsel.1 i (w i) (hw i)⟩) ⟨fun i j hij => ?_, ?_⟩, hw⟩
  · have h : w i = w j := congrArg Subtype.val hij
    exact Subtype.ext (hsel.2.2 i j (w j) (h ▸ hw i) (hw j))
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := hsel.2.1 x hx
    exact ⟨⟨i, by simp [hi]⟩, Subtype.ext (Option.some_injective _ ((hw _).symm.trans hi))⟩

/-- Slot `i` of `v`'s hub selector as a vector (a step of `def:pencil-parametrization`): the
`hubNormal` of the body in it, or `fillHub v i` if it is empty. -/
def hubSlotNormal (seed : PencilSeed K α) (hubSel : α → Fin 3 → Option α) (v : α) (i : Fin 3) :
    Fin 4 → K :=
  match hubSel v i with
  | some w => seed.hubNormal w
  | none => seed.fillHub v i

/-- **The point of the chart** (the point of `def:pencil-parametrization`):
the `cross₃` of the three slots of `v`'s hub selector (`hubSlotNormal`). -/
noncomputable def pencilChartPoint (seed : PencilSeed K α) (hubSel : α → Fin 3 → Option α)
    (v : α) : Fin 4 → K :=
  cross₃ (hubSlotNormal seed hubSel v 0) (hubSlotNormal seed hubSel v 1)
    (hubSlotNormal seed hubSel v 2)

/-- Slot `i` of `v`'s neighbour selector as a vector (a step of
`def:pencil-parametrization`): the point of the body in it (`pencilChartPoint`), or
`fillNbr v i` if it is empty. -/
noncomputable def nbrSlotPoint (seed : PencilSeed K α) (hubSel nbrSel : α → Fin 3 → Option α)
    (v : α) (i : Fin 3) : Fin 4 → K :=
  match nbrSel v i with
  | some w => pencilChartPoint seed hubSel w
  | none => seed.fillNbr v i

open Classical in
/-- **The normal of the chart** (the normal of `def:pencil-parametrization`): `hubNormal v` at a
pencil hub `v`, and at any other body the `cross₃` of the three slots of `v`'s neighbour selector
(`nbrSlotPoint`). -/
noncomputable def pencilChartNormal (seed : PencilSeed K α) (hubSel nbrSel : α → Fin 3 → Option α)
    (G : Graph α β) (v : α) : Fin 4 → K :=
  if G.PencilHub v then seed.hubNormal v
  else cross₃ (nbrSlotPoint seed hubSel nbrSel v 0) (nbrSlotPoint seed hubSel nbrSel v 1)
    (nbrSlotPoint seed hubSel nbrSel v 2)

theorem pencilChartNormal_of_pencilHub (seed : PencilSeed K α)
    (hubSel nbrSel : α → Fin 3 → Option α) {G : Graph α β} {v : α} (hv : G.PencilHub v) :
    pencilChartNormal seed hubSel nbrSel G v = seed.hubNormal v :=
  ite_eq_left hv

theorem pencilChartNormal_of_not_pencilHub (seed : PencilSeed K α)
    (hubSel nbrSel : α → Fin 3 → Option α) {G : Graph α β} {v : α} (hv : ¬ G.PencilHub v) :
    pencilChartNormal seed hubSel nbrSel G v =
      cross₃ (nbrSlotPoint seed hubSel nbrSel v 0) (nbrSlotPoint seed hubSel nbrSel v 1)
        (nbrSlotPoint seed hubSel nbrSel v 2) :=
  ite_eq_right hv

/-- **Well-formed parameters of the chart** (a step of `def:pencil-parametrization`): the hub
selector lists the closed hub-neighbourhood of every body; the neighbour selector lists the closed
neighbourhood of every body that is not a hub; the three slots of the hub selector are linearly
independent at every body, and those of the neighbour selector at every body that is not a hub, so
that the points and those normals are nonzero (`cross₃_ne_zero_iff_linearIndependent`); and the
points of the two ends of every link are linearly independent, the condition of
`IsNondegPencilRealization` on links.

The conditions on the neighbour selector are asked only where `pencilChartNormal` reads it, at a
body that is not a hub. A selector lists at most three members, and the closed neighbourhood of a
hub can have more (four at every body of `K₄`), while that of a body that is not a hub has at most
three. -/
def PencilChartWF (G : Graph α β) (seed : PencilSeed K α) (hubSel nbrSel : α → Fin 3 → Option α) :
    Prop :=
  (∀ v, IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v)) ∧
  (∀ v, ¬ G.PencilHub v → IsFin3SelectorOf (G.closedNbhd v) (nbrSel v)) ∧
  (∀ v, LinearIndependent K
    ![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
      hubSlotNormal seed hubSel v 2]) ∧
  (∀ v, ¬ G.PencilHub v → LinearIndependent K
    ![nbrSlotPoint seed hubSel nbrSel v 0, nbrSlotPoint seed hubSel nbrSel v 1,
      nbrSlotPoint seed hubSel nbrSel v 2]) ∧
  (∀ e u v, G.IsLink e u v →
    LinearIndependent K ![pencilChartPoint seed hubSel u, pencilChartPoint seed hubSel v])

/-- **The point of the chart is nonzero** (a step of `lem:pencil-parametrization`) when the
three slots of its hub selector are independent (`cross₃_ne_zero_iff_linearIndependent`). -/
theorem pencilChartPoint_ne_zero (seed : PencilSeed K α) {hubSel : α → Fin 3 → Option α} {v : α}
    (hLI : LinearIndependent K
      ![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
        hubSlotNormal seed hubSel v 2]) :
    pencilChartPoint seed hubSel v ≠ 0 := by
  rw [pencilChartPoint]
  exact (cross₃_ne_zero_iff_linearIndependent _ _ _).mpr hLI

/-- **The normal of the chart at a body that is not a hub is nonzero** (a step of
`lem:pencil-parametrization`) when the three slots of its neighbour selector are independent
(`cross₃_ne_zero_iff_linearIndependent`). -/
theorem pencilChartNormal_ne_zero_of_not_pencilHub (seed : PencilSeed K α)
    {hubSel nbrSel : α → Fin 3 → Option α} {G : Graph α β} {v : α} (hv : ¬ G.PencilHub v)
    (hLI : LinearIndependent K
      ![nbrSlotPoint seed hubSel nbrSel v 0, nbrSlotPoint seed hubSel nbrSel v 1,
        nbrSlotPoint seed hubSel nbrSel v 2]) :
    pencilChartNormal seed hubSel nbrSel G v ≠ 0 := by
  rw [pencilChartNormal_of_not_pencilHub seed hubSel nbrSel hv]
  exact (cross₃_ne_zero_iff_linearIndependent _ _ _).mpr hLI

/-- **`cross₃` of a family `f : Fin 3 → Fin 4 → K` is orthogonal to each `f i`** (a step of
`lem:pencil-parametrization`): `cross₃_dotProduct_fst`, `cross₃_dotProduct_snd` or
`cross₃_dotProduct_thd`, as `i` is `0`, `1` or `2`. -/
theorem cross₃_dotProduct_apply_self (f : Fin 3 → Fin 4 → K) (i : Fin 3) :
    cross₃ (f 0) (f 1) (f 2) ⬝ᵥ f i = 0 := by
  fin_cases i
  · exact cross₃_dotProduct_fst _ _ _
  · exact cross₃_dotProduct_snd _ _ _
  · exact cross₃_dotProduct_thd _ _ _

/-- **The point of the chart is orthogonal to the hub normals of its closed hub-neighbourhood** (a
step of `lem:pencil-parametrization`): if `hubSel v` lists `G.closedHubNbhd v`, then
`pencilChartPoint seed hubSel v ⬝ᵥ seed.hubNormal w = 0` for every `w` in it. At `w = v`, a hub,
this is `point v ⬝ᵥ normal v = 0`; at a neighbour `w` it puts the point of `v` in the panel of `w`.
The selector puts `w` in some slot, and `cross₃` is orthogonal to that slot
(`cross₃_dotProduct_apply_self`), at any parameters. -/
theorem dotProduct_pencilChartPoint_hubNormal_of_mem_closedHubNbhd {G : Graph α β} {v w : α}
    (seed : PencilSeed K α) {hubSel : α → Fin 3 → Option α}
    (hSel : IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v)) (hw : w ∈ G.closedHubNbhd v) :
    pencilChartPoint seed hubSel v ⬝ᵥ seed.hubNormal w = 0 := by
  obtain ⟨i, hi⟩ := hSel.2.1 w hw
  have hslot : hubSlotNormal seed hubSel v i = seed.hubNormal w := by
    simp [hubSlotNormal, hi]
  rw [pencilChartPoint, ← hslot]
  exact cross₃_dotProduct_apply_self (hubSlotNormal seed hubSel v) i

/-- **The normal of the chart at a body that is not a hub is orthogonal to the points of its closed
neighbourhood** (a step of `lem:pencil-parametrization`): if `v` is not a hub and `nbrSel v`
lists `G.closedNbhd v`, then the point of every `w` in it is orthogonal to the normal of `v`. At
`w = v` this is `point v ⬝ᵥ normal v = 0`; at a neighbour `w` it puts the point of `w` in the panel
of `v`. The selector puts `w` in some slot, and `cross₃` is orthogonal to that slot
(`cross₃_dotProduct_apply_self`, after `dotProduct_comm`). -/
theorem dotProduct_pencilChartPoint_pencilChartNormal_of_mem_closedNbhd {G : Graph α β} {v w : α}
    (seed : PencilSeed K α) {hubSel nbrSel : α → Fin 3 → Option α} (hv : ¬ G.PencilHub v)
    (hSel : IsFin3SelectorOf (G.closedNbhd v) (nbrSel v)) (hw : w ∈ G.closedNbhd v) :
    pencilChartPoint seed hubSel w ⬝ᵥ pencilChartNormal seed hubSel nbrSel G v = 0 := by
  rw [pencilChartNormal_of_not_pencilHub seed hubSel nbrSel hv, dotProduct_comm]
  obtain ⟨i, hi⟩ := hSel.2.1 w hw
  have hslot : nbrSlotPoint seed hubSel nbrSel v i = pencilChartPoint seed hubSel w := by
    simp [nbrSlotPoint, hi]
  rw [← hslot]
  exact cross₃_dotProduct_apply_self (nbrSlotPoint seed hubSel nbrSel v) i

/-! ## Independence at every body

When a selector lists its set, its filled slots are the members, one each
(`IsFin3SelectorOf.exists_equiv_isSome`), so the independence of the three slots passes to the
members: the normals of the chart are independent on every closed hub-neighbourhood
(`linearIndepOn_pencilChartNormal_closedHubNbhd`), and its points on every closed neighbourhood
(`linearIndepOn_pencilChartPoint_closedNbhd`), as `IsNondegPencilRealization` asks. -/

/-- **The three slots of the hub selector as a triple** (a step of
`lem:pencil-parametrization`): the triple `![f 0, f 1, f 2]` for
`f = hubSlotNormal seed hubSel v` is `f`, so the two are independent together. -/
theorem linearIndependent_hubSlotNormal_iff (seed : PencilSeed K α) (hubSel : α → Fin 3 → Option α)
    (v : α) :
    LinearIndependent K
      ![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
        hubSlotNormal seed hubSel v 2] ↔
      LinearIndependent K (hubSlotNormal seed hubSel v) := by
  rw [show (![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
      hubSlotNormal seed hubSel v 2] : Fin 3 → Fin 4 → K) = hubSlotNormal seed hubSel v from by
    funext j; fin_cases j <;> rfl]

/-- **The normal of the chart at a hub is nonzero** (a step of `lem:pencil-parametrization`):
if `hubSel v` lists `G.closedHubNbhd v` and its three slots are independent, then
`seed.hubNormal v ≠ 0` at a hub `v`. The hub `v` lies in its own closed hub-neighbourhood, so in
some slot, and the members of an independent family are nonzero (`LinearIndependent.ne_zero`). -/
theorem hubNormal_ne_zero_of_pencilHub {G : Graph α β} {v : α}
    (seed : PencilSeed K α) {hubSel : α → Fin 3 → Option α}
    (hSel : IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hLI : LinearIndependent K
      ![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
        hubSlotNormal seed hubSel v 2])
    (hv : G.PencilHub v) :
    seed.hubNormal v ≠ 0 := by
  obtain ⟨i, hi⟩ := hSel.2.1 v ⟨hv, Or.inl rfl⟩
  have hslot : hubSlotNormal seed hubSel v i = seed.hubNormal v := by simp [hubSlotNormal, hi]
  rw [← hslot]
  exact ((linearIndependent_hubSlotNormal_iff seed hubSel v).mp hLI).ne_zero i

/-- **The normals of the chart are independent on a closed hub-neighbourhood** (a step of
`lem:pencil-parametrization`; a condition of `def:pencil-nondegenerate`): if `hubSel v` lists
`G.closedHubNbhd v` and its three slots are independent, then `pencilChartNormal` is linearly
independent on `G.closedHubNbhd v`. The slots that `hubSel v` fills are its members, one each
(`IsFin3SelectorOf.exists_equiv_isSome`), so the independence of the slots passes to the members
(`linearIndependent_equiv'`); and each member is a hub, so its normal is its `hubNormal`
(`pencilChartNormal_of_pencilHub`). -/
theorem linearIndepOn_pencilChartNormal_closedHubNbhd {G : Graph α β} {v : α}
    (seed : PencilSeed K α) {hubSel nbrSel : α → Fin 3 → Option α}
    (hSel : IsFin3SelectorOf (G.closedHubNbhd v) (hubSel v))
    (hLI : LinearIndependent K
      ![hubSlotNormal seed hubSel v 0, hubSlotNormal seed hubSel v 1,
        hubSlotNormal seed hubSel v 2]) :
    LinearIndepOn K (pencilChartNormal seed hubSel nbrSel G) (G.closedHubNbhd v) := by
  obtain ⟨e, he⟩ := hSel.exists_equiv_isSome
  refine (linearIndependent_equiv' e ?_).mp
    (((linearIndependent_hubSlotNormal_iff seed hubSel v).mp hLI).comp _ Subtype.val_injective)
  funext i
  simp only [Function.comp_apply, hubSlotNormal, he i,
    pencilChartNormal_of_pencilHub seed hubSel nbrSel (e i).2.1]

/-- **The three slots of the neighbour selector as a triple** (a step of
`lem:pencil-parametrization`): the triple `![f 0, f 1, f 2]` for
`f = nbrSlotPoint seed hubSel nbrSel v` is `f`, so the two are independent together. -/
theorem linearIndependent_nbrSlotPoint_iff (seed : PencilSeed K α)
    (hubSel nbrSel : α → Fin 3 → Option α) (v : α) :
    LinearIndependent K
      ![nbrSlotPoint seed hubSel nbrSel v 0, nbrSlotPoint seed hubSel nbrSel v 1,
        nbrSlotPoint seed hubSel nbrSel v 2] ↔
      LinearIndependent K (nbrSlotPoint seed hubSel nbrSel v) := by
  rw [show (![nbrSlotPoint seed hubSel nbrSel v 0, nbrSlotPoint seed hubSel nbrSel v 1,
      nbrSlotPoint seed hubSel nbrSel v 2] : Fin 3 → Fin 4 → K)
      = nbrSlotPoint seed hubSel nbrSel v from by funext j; fin_cases j <;> rfl]

/-- **The points of the chart are independent on a closed neighbourhood** (a step of
`lem:pencil-parametrization`; a condition of `def:pencil-nondegenerate`): if `nbrSel v` lists
`G.closedNbhd v` and its three slots are independent, then `pencilChartPoint` is linearly
independent on `G.closedNbhd v`. The proof is that of
`linearIndepOn_pencilChartNormal_closedHubNbhd`, where the slot that holds `w` is the point of `w`
(`nbrSlotPoint`). -/
theorem linearIndepOn_pencilChartPoint_closedNbhd {G : Graph α β} {v : α}
    (seed : PencilSeed K α) {hubSel nbrSel : α → Fin 3 → Option α}
    (hSel : IsFin3SelectorOf (G.closedNbhd v) (nbrSel v))
    (hLI : LinearIndependent K
      ![nbrSlotPoint seed hubSel nbrSel v 0, nbrSlotPoint seed hubSel nbrSel v 1,
        nbrSlotPoint seed hubSel nbrSel v 2]) :
    LinearIndepOn K (pencilChartPoint seed hubSel) (G.closedNbhd v) := by
  obtain ⟨e, he⟩ := hSel.exists_equiv_isSome
  refine (linearIndependent_equiv' e ?_).mp
    (((linearIndependent_nbrSlotPoint_iff seed hubSel nbrSel v).mp hLI).comp _
      Subtype.val_injective)
  funext i
  simp only [Function.comp_apply, nbrSlotPoint, he i]

end CombinatorialRigidity.Molecular
