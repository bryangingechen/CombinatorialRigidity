/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import CombinatorialRigidity.Molecular.Molecule.Pencil.EveryDimension.Nondegenerate
public import CombinatorialRigidity.Molecular.Molecule.Pencil.Reseed
public import CombinatorialRigidity.Mathlib.Algebra.MvPolynomial.Monad

/-!
# Zariski-open sets, and a pencil realization from its incidences

The *polynomial functions* of a coordinate vector (`IsPolyFun`) and the *Zariski-open* sets they cut
out (`IsZariskiOpen`), with their closure lemmas: finitely many nonempty ones have a common point
over an infinite field (`exists_forall_mem_of_isZariskiOpen`). And
`exists_hasPencilPlaneRealization`, which builds a pencil realization from normals and subspaces
with its incidences (`lem:pencil-independent-normals`).
-/

@[expose] public section

open scoped Matrix
open scoped Graph

namespace CombinatorialRigidity.Molecular

variable {K : Type*} [Field K] {α β : Type*}

/-! ## Polynomial functions and Zariski-open sets -/

/-- A function of the coordinates `s : σ → K` that is a polynomial in them. -/
def IsPolyFun {σ : Type*} (f : (σ → K) → K) : Prop :=
  ∃ c : MvPolynomial σ K, ∀ s, f s = MvPolynomial.eval s c

theorem isPolyFun_const {σ : Type*} (a : K) : IsPolyFun (σ := σ) fun _ => a :=
  ⟨MvPolynomial.C a, fun s => by simp⟩

theorem isPolyFun_apply {σ : Type*} (i : σ) : IsPolyFun fun s : σ → K => s i :=
  ⟨MvPolynomial.X i, fun s => by simp⟩

theorem IsPolyFun.add {σ : Type*} {f g : (σ → K) → K} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun s => f s + g s := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨d, hd⟩ := hg
  exact ⟨c + d, fun s => by simp [hc, hd]⟩

theorem IsPolyFun.mul {σ : Type*} {f g : (σ → K) → K} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun s => f s * g s := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨d, hd⟩ := hg
  exact ⟨c * d, fun s => by simp [hc, hd]⟩

/-- **A polynomial of polynomial functions is a polynomial function** (`MvPolynomial.bind₁`). -/
theorem IsPolyFun.comp {σ τ : Type*} (P : MvPolynomial τ K) {f : (σ → K) → τ → K}
    (hf : ∀ t, IsPolyFun fun s => f s t) : IsPolyFun fun s => MvPolynomial.eval (f s) P := by
  choose c hc using hf
  refine ⟨MvPolynomial.bind₁ c P, fun s => ?_⟩
  rw [MvPolynomial.eval_bind₁, show (fun t => MvPolynomial.eval s (c t)) = f s from
    funext fun t => (hc t s).symm]

/-- `cross₃` of vectors with polynomial coordinates has polynomial coordinates. -/
theorem isPolyFun_cross₃ {σ : Type*} {x y z : (σ → K) → Fin 4 → K}
    (hx : ∀ i, IsPolyFun fun s => x s i) (hy : ∀ i, IsPolyFun fun s => y s i)
    (hz : ∀ i, IsPolyFun fun s => z s i) (i : Fin 4) :
    IsPolyFun fun s => cross₃ (x s) (y s) (z s) i := by
  choose X hX using hx
  choose Y hY using hy
  choose Z hZ using hz
  refine ⟨cross₃Poly X Y Z i, fun s => ?_⟩
  rw [cross₃Poly_eval, show (fun j => MvPolynomial.eval s (X j)) = x s from
      funext fun j => (hX j s).symm, show (fun j => MvPolynomial.eval s (Y j)) = y s from
      funext fun j => (hY j s).symm, show (fun j => MvPolynomial.eval s (Z j)) = z s from
      funext fun j => (hZ j s).symm]

/-- **A Zariski-open set of points** of `σ → K`: each of its points has a polynomial nonzero there
whose non-roots all lie in the set (`Graph.HasLiftedRankGrade`'s form of "a Zariski-open subset").
-/
def IsZariskiOpen {σ : Type*} (U : Set (σ → K)) : Prop :=
  ∀ s ∈ U, ∃ R : MvPolynomial σ K, MvPolynomial.eval s R ≠ 0 ∧
    ∀ s', MvPolynomial.eval s' R ≠ 0 → s' ∈ U

theorem isZariskiOpen_univ {σ : Type*} : IsZariskiOpen (Set.univ : Set (σ → K)) :=
  fun _ _ => ⟨1, by simp, fun _ _ => trivial⟩

theorem isZariskiOpen_forall {σ ι : Type*} [Finite ι] {p : ι → (σ → K) → Prop}
    (h : ∀ i, IsZariskiOpen {s | p i s}) : IsZariskiOpen {s | ∀ i, p i s} := by
  classical
  have := Fintype.ofFinite ι
  intro s hs
  choose R hR0 hR using fun i => h i s (hs i)
  refine ⟨∏ i, R i, ?_, fun s' hs' i => hR i s' ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hR0 i
  · rw [map_prod] at hs'
    exact fun h0 => hs' (Finset.prod_eq_zero (Finset.mem_univ i) h0)

theorem isZariskiOpen_imp {σ : Type*} (c : Prop) {p : (σ → K) → Prop}
    (h : IsZariskiOpen {s | p s}) : IsZariskiOpen {s | c → p s} := by
  by_cases hc : c
  · simpa [hc] using h
  · simpa [hc] using (isZariskiOpen_univ (K := K) (σ := σ))

theorem IsZariskiOpen.inter {σ : Type*} {U V : Set (σ → K)} (hU : IsZariskiOpen U)
    (hV : IsZariskiOpen V) : IsZariskiOpen (U ∩ V) := by
  have h := isZariskiOpen_forall (ι := Bool) (p := fun b s => s ∈ if b then U else V)
    (fun b => by cases b <;> simpa)
  convert h using 1
  ext s; simp [and_comm]

theorem IsZariskiOpen.and {σ : Type*} {p q : (σ → K) → Prop} (hp : IsZariskiOpen {s | p s})
    (hq : IsZariskiOpen {s | q s}) : IsZariskiOpen {s | p s ∧ q s} :=
  hp.inter hq

/-- **Independence of a family with polynomial coordinates is open**
(`exists_polynomial_ne_zero_of_linearIndependent_at_reindex`). -/
theorem isZariskiOpen_linearIndependent {σ ι : Type*} [Finite ι] {n : ℕ}
    (f : (σ → K) → ι → Fin n → K) (hf : ∀ i j, IsPolyFun fun s => f s i j) (t : Set ι) :
    IsZariskiOpen {s | LinearIndependent K fun i : t => f s i} := by
  choose c hc using hf
  intro s₀ hs₀
  obtain ⟨R, hR0, hR⟩ := exists_polynomial_ne_zero_of_linearIndependent_at_reindex
    (finCongr (Module.finrank_fin_fun K)) f c (LinearEquiv.refl K (Fin n → K))
    (fun s i j => hc i j s) hs₀
  exact ⟨R, hR0, hR⟩

theorem isZariskiOpen_ne_zero {σ : Type*} {n : ℕ} (f : (σ → K) → Fin n → K)
    (hf : ∀ j, IsPolyFun fun s => f s j) : IsZariskiOpen {s | f s ≠ 0} := by
  have h := isZariskiOpen_linearIndependent (ι := Unit) (fun s _ => f s) (fun _ j => hf j)
    Set.univ
  convert h using 1
  ext s
  simp only [Set.mem_ofPred_eq]
  have : Unique (Set.univ : Set Unit) := ⟨⟨⟨(), trivial⟩⟩, fun _ => Subtype.ext rfl⟩
  exact (linearIndependent_unique_iff (v := fun _ : (Set.univ : Set Unit) => f s)).symm

/-- **Two nonempty Zariski-open sets meet**, over an infinite field
(`lem:pencil-two-polynomials` in the ambient space). -/
theorem IsZariskiOpen.exists_mem_inter [Infinite K] {σ : Type*} {U V : Set (σ → K)}
    (hU : IsZariskiOpen U) (hV : IsZariskiOpen V) {s₁ s₂ : σ → K} (h₁ : s₁ ∈ U) (h₂ : s₂ ∈ V) :
    ∃ s, s ∈ U ∧ s ∈ V := by
  obtain ⟨R₁, hR₁0, hR₁⟩ := hU s₁ h₁
  obtain ⟨R₂, hR₂0, hR₂⟩ := hV s₂ h₂
  obtain ⟨s, hs⟩ := MvPolynomial.exists_eval_ne_zero_of_forall_ne_zero ![R₁, R₂] fun i => by
    fin_cases i
    · exact fun h => hR₁0 (by simp [show R₁ = 0 from h])
    · exact fun h => hR₂0 (by simp [show R₂ = 0 from h])
  exact ⟨s, hR₁ s (by simpa using hs 0), hR₂ s (by simpa using hs 1)⟩

/-- **Finitely many nonempty Zariski-open sets meet**, over an infinite field. -/
theorem exists_forall_mem_of_isZariskiOpen [Infinite K] {σ ι : Type*} [Finite ι]
    {U : ι → Set (σ → K)} (hU : ∀ i, IsZariskiOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ s, ∀ i, s ∈ U i := by
  choose s₀ hs₀ using hne
  choose R hR0 hR using fun i => hU i (s₀ i) (hs₀ i)
  obtain ⟨s, hs⟩ := exists_common_eval_ne_zero_of_forall_exists R fun i => ⟨s₀ i, hR0 i⟩
  exact ⟨s, fun i => hR i s (hs i)⟩

/-! ## A pencil realization from its incidences -/

/-- **A pencil realization from normals and subspaces** (part (1) of
`lem:pencil-independent-normals`, with some framework): nonzero normals on `V(G)`, independent at
the ends of every link, and three-dimensional subspaces containing the normals of the closed
neighbourhoods give a pencil realization. On a nonempty `α` it is `toPatchedBodyHinge` at the
selector `G.endsOf`; on an empty `α`, a constant nonzero hinge. -/
theorem exists_hasPencilPlaneRealization {k : ℕ} [NeZero k] {G : Graph α β}
    {b : α → Fin (k + 2) → K} {plane : α → Submodule K (Fin (k + 2) → K)}
    (hne : ∀ v ∈ V(G), b v ≠ 0)
    (hind : ∀ e u v, G.IsLink e u v → LinearIndependent K ![b u, b v])
    (hdim : ∀ v ∈ V(G), Module.finrank K (plane v) = 3)
    (hmem : ∀ v ∈ V(G), ∀ w ∈ G.closedNbhd v, b w ∈ plane v) :
    ∃ F : BodyHingeFramework K k α β, HasPencilPlaneRealization G F b plane := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨⟨G, fun _ => panelSupportExtensor (Pi.single 0 1) (Pi.single 1 1)⟩,
      ⟨rfl, fun v => isEmptyElim v, fun e => ?_, fun e u => isEmptyElim u⟩,
      fun v => isEmptyElim v, fun v => isEmptyElim v, fun e u => isEmptyElim u⟩
    rw [panelSupportExtensor_ne_zero_iff]
    exact linearIndependent_single_zero_one
  · have : Inhabited α := Classical.inhabited_of_nonempty hα
    exact ⟨_, PanelHingeFramework.hasPencilPlaneRealization_toPatchedBodyHinge
      (PanelHingeFramework.ofNormals G G.endsOf fun p => b p.1 p.2) hne hind hdim hmem⟩

theorem isZariskiOpen_linearIndependent_univ {σ ι : Type*} [Finite ι] {n : ℕ}
    (f : (σ → K) → ι → Fin n → K) (hf : ∀ i j, IsPolyFun fun s => f s i j) :
    IsZariskiOpen {s | LinearIndependent K (f s)} := by
  convert isZariskiOpen_linearIndependent f hf Set.univ using 1
  ext s
  exact (linearIndepOn_univ_iff (R := K) (v := f s)).symm

end CombinatorialRigidity.Molecular
