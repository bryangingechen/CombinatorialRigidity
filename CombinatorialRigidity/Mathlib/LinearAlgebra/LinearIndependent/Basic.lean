/-
Copyright (c) 2026 Bryan Gin-ge Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Gin-ge Chen
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Upstream candidates: independent-family facts

Nine facts about linearly independent families, all upstream-eligible.

`LinearIndependent.disjoint_span_range_ker` is the converse companion of mathlib's
`LinearIndependent.map`: if the composite `f ∘ v` is linearly independent, then the span of
`v` meets `ker f` trivially (`Disjoint (span R (range v)) (ker f)`). `LinearIndependent.map`
supplies the forward direction (span-disjoint-from-kernel makes `f ∘ v` independent when `v`
is); this reads the disjointness back off the composite's independence. The rigidity project's
zero-extension lift (`RigidityMatroid.lean`) uses it to discharge the span-disjointness of the
`LinearIndepOn.union` splitting the square's edge rows into the non-incident block and the star
at the new vertex — the star rows survive a test-motion detector `Ψ` whose kernel contains the
non-incident block, so `Ψ ∘ (star rows)` is independent and this lemma turns that into the
required disjointness.

`linearIndependent_sumElim_unit_iff` is the row-space criterion for appending a
single vector to a linearly independent family: over a division ring, augmenting
an independent `v` with one more vector `x` (packaged as `Sum.elim v (fun _ : Unit
=> x)`) stays independent **iff** `x` is not already in the span of `v`. It is the
`Sum.elim … (fun _ : Unit => x)` companion of mathlib's `LinearIndepOn.notMem_span_iff`
(which is phrased for `insert a s`); the `Sum.elim`-of-a-`Unit`-singleton shape is the
one the rigidity project's block-assembly functionals come in (the new block plus one
augmenting candidate row, `linearIndependent_sumElim_candidateRow_iff` in
`Molecular/RigidityMatrix/Claim612.lean`).

The proof is `linearIndependent_sum` (the iff splitting an `ι ⊕ ι'` family into the two
sub-families plus span-disjointness) specialised to `ι' = Unit`, where the second
sub-family is the singleton `{x}` and span-disjointness `Disjoint (span (range v)) (K ∙ x)`
collapses to `x ∉ span (range v)` by `Submodule.disjoint_span_singleton'`.

`linearIndependent_sum_smul_ne_zero` is the elementary fact that a finite linear
combination `∑ j, c j • v j` of a linearly independent family with at least one
nonzero coefficient `c i ≠ 0` is nonzero (the contrapositive of
`Fintype.linearIndependent_iff`: a vanishing combination forces all coefficients to
vanish, in particular `c i`).

`exists_smul_combination_eq_sub_of_mem_span_image_compl` turns a membership
`w ∈ span (v '' {j ≠ i})` into the explicit unit-normalized vanishing combination it
witnesses: over a nontrivial ring, for an independent family `v` and an index `i`, if
`w` lies in the span of the other vectors `{v j : j ≠ i}` then there is a coefficient
family `lam` with `lam i = 1` and `∑ j, lam j • v j = v i - w` — and this combination is
nonzero (the unit coefficient at `i`, via `linearIndependent_sum_smul_ne_zero`). It is
the coefficient-extraction (`Fintype.mem_span_image_iff_exists_fun` to get the `j ≠ i`
coefficients, extended by `lam i = 1`) the rigidity project's redundant-row decomposition
consumes (KT eqs. (6.24)/(6.25): the redundant row `v i` minus its expansion `w` over the
others is the candidate vector `r̂`, with the redundant index's coefficient pinned to `1`).

`LinearIndepOn.units_smul` is the `LinearIndepOn` companion of mathlib's own
`LinearIndependent.units_smul`/`units_smul_iff` (stated only for the unrestricted
`LinearIndependent`): rescaling each member of an independent-on-`s` family `v` by a
per-index unit `w i` keeps it independent on `s`. Immediate from the mathlib lemma applied
to the restricted family `s.restrict v`, since `LinearIndepOn` unfolds to exactly that. The
rigidity project uses it to transport independence along a pointwise nonzero rescaling
(`linearIndepOn_of_forall_smul`, `Molecular/Molecule/Pencil/Lifted/DistinctPanels.lean`).

`LinearIndependent.pair_map` completes mathlib's `pair_iff`/`pair_symm_iff`/`pair_iff'` family
with the missing functoriality step: an injective linear map carries an independent *pair* to an
independent pair. Mathlib has the general-family form (`LinearIndependent.map'`, kernel-trivial
`f`), but only for `f ∘ v`, and there is no `f ∘ ![x, y] = ![f x, f y]` bridge in
`Data/Fin/VecNotation.lean`, so the general form cannot be used on a `![·, ·]` goal without
hand-rolling that step — which is exactly the friction this lemma removes. The rigidity
project's cut arms (`Molecular/Molecule/Pencil/EveryDimension/TwoPencil.lean`,
`EveryDimension/LiftCutEdge.lean`) use it to push one side's adjacent independence through the
repositioning automorphism.

`exists_extend_linearIndependent` completes a family independent on a finset of indices to an
independent family, when `Fintype.card ι ≤ finrank K M` (no `FiniteDimensional` hypothesis: the
bound forces it once `ι` is nonempty). `finrank_span_pair_eq_two` and
`exists_mem_linearIndependent_pair` are the plane spanned by an independent pair and the
independent partner of a nonzero vector in a subspace of dimension at least two.
`LinearIndepOn.pair_iff_linearIndependent` fuses mathlib's `pair_iff` for `LinearIndepOn` and for
`LinearIndependent` (the rigidity project's pencil files, `Molecular/Molecule/Pencil/`).

Promotion to mathlib: copy-paste into `Mathlib/LinearAlgebra/LinearIndependent/Basic.lean`
(it imports `linearIndependent_sum` there, `disjoint_span_singleton'` from `Span.Basic`,
`Fintype.linearIndependent_iff`, and `Fintype.mem_span_image_iff_exists_fun` from
`Finsupp.LinearCombination`). `LinearIndepOn.units_smul` needs only
`LinearIndependent.units_smul` itself, already in the same file.

See `DESIGN.md` *Mirror directory*.
-/

@[expose] public section

/-- **A linear combination of an independent family with a nonzero coefficient is
nonzero.** Over a ring, for a linearly independent family `v : ι → M` indexed by a
`Fintype` and coefficients `c : ι → R` with some `c i ≠ 0`, the combination
`∑ j, c j • v j` is nonzero. (Contrapositive of `Fintype.linearIndependent_iff`: a
vanishing combination forces every coefficient — in particular `c i` — to be `0`.) -/
theorem linearIndependent_sum_smul_ne_zero {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Fintype ι] {v : ι → M} (hv : LinearIndependent R v) {c : ι → R} {i : ι}
    (hci : c i ≠ 0) : ∑ j, c j • v j ≠ 0 :=
  fun h => hci (Fintype.linearIndependent_iff.1 hv c h i)

/-- **The unit-normalized vanishing combination witnessed by a span-of-the-others
membership.** Over a nontrivial ring, for a linearly independent family `v : ι → M`
(indexed by a `Fintype`), an index `i`, and a vector `w` in the span of the *other*
vectors `{v j : j ≠ i}`, there is a coefficient family `lam : ι → R` with `lam i = 1`
whose combination `∑ j, lam j • v j` equals `v i - w` — and is nonzero (it carries the
unit coefficient `1` at the independent index `i`,
`linearIndependent_sum_smul_ne_zero`). The coefficients on `{j ≠ i}` come from
`Fintype.mem_span_image_iff_exists_fun` (negated), extended by `lam i = 1`. -/
theorem exists_smul_combination_eq_sub_of_mem_span_image_compl {R M ι : Type*} [Ring R]
    [Nontrivial R] [AddCommGroup M] [Module R M] [Fintype ι] {v : ι → M}
    (hv : LinearIndependent R v) {i : ι} {w : M}
    (hw : w ∈ Submodule.span R (v '' {j | j ≠ i})) :
    ∃ lam : ι → R, lam i = 1 ∧ (∑ j, lam j • v j) = v i - w ∧ (∑ j, lam j • v j) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun R).1 hw
  set c' : ι → R := fun j => if hj : j = i then 0 else c ⟨j, hj⟩ with hc'def
  have hc'sum : ∑ j, c' j • v j = w := by
    have key : ∑ j ∈ Finset.univ.filter (· ≠ i), c' j • v j = w := by
      rw [Finset.sum_subtype (p := fun j => j ≠ i) (Finset.univ.filter (· ≠ i))
        (fun x => by simp) (fun j => c' j • v j), ← hc]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [hc'def, dite_eq_right a.2, Subtype.coe_eta]
    rw [← key]
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hc'def, hj]
  set lam : ι → R := fun j => if j = i then 1 else -c' j with hlamdef
  have hlam_i : lam i = 1 := by simp [hlamdef]
  refine ⟨lam, hlam_i, ?_, linearIndependent_sum_smul_ne_zero hv (hlam_i ▸ one_ne_zero)⟩
  rw [eq_sub_iff_add_eq, ← hc'sum, ← Finset.sum_add_distrib,
    show v i = ∑ j, (if j = i then (1 : R) else 0) • v j by simp [Finset.sum_ite_eq']]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← add_smul]
  by_cases hj : j = i <;> simp [hlamdef, hj, hc'def]

/-- **The span of a family meets a linear map's kernel trivially when the composite is
independent.** Over a ring, if `f ∘ v` is linearly independent then
`Disjoint (span R (range v)) (ker f)`. Converse companion of `LinearIndependent.map` (which
proves `f ∘ v` independent from `v` independent and this disjointness); here the disjointness
is read back off the composite's independence: an element of the intersection is a finite
combination `∑ cᵢ • v i` sent to `0` by `f`, so `∑ cᵢ • f (v i) = 0`, forcing every `cᵢ = 0`
by independence of `f ∘ v`, hence the element is `0`. -/
theorem LinearIndependent.disjoint_span_range_ker {R M M' ι : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {v : ι → M} {f : M →ₗ[R] M'} (h : LinearIndependent R (f ∘ v)) :
    Disjoint (Submodule.span R (Set.range v)) (LinearMap.ker f) := by
  rw [Submodule.disjoint_def]
  intro x hx hxk
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [LinearMap.mem_ker, ← Finsupp.linearCombination_apply,
    Finsupp.apply_linearCombination] at hxk
  rw [linearIndependent_iff] at h
  rw [h c hxk]; simp

variable {K M ι : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- **Appending one vector to an independent family stays independent iff the vector is
fresh.** Over a division ring, for a linearly independent family `v : ι → M` and a vector
`x : M`, the augmented family `Sum.elim v (fun _ : Unit => x)` is linearly independent iff
`x ∉ Submodule.span K (Set.range v)`. -/
theorem linearIndependent_sumElim_unit_iff {v : ι → M} (hv : LinearIndependent K v) (x : M) :
    LinearIndependent K (Sum.elim v (fun _ : Unit => x)) ↔
      x ∉ Submodule.span K (Set.range v) := by
  rw [linearIndependent_sum]
  -- The `inr`-side range span is `K ∙ x`; the `inl`-side range span is `span (range v)`.
  have hspan : Submodule.span K (Set.range ((Sum.elim v fun _ : Unit => x) ∘ Sum.inr))
      = K ∙ x := by simp [Set.range_const]
  have hcomp : Submodule.span K (Set.range ((Sum.elim v fun _ : Unit => x) ∘ Sum.inl))
      = Submodule.span K (Set.range v) := by congr 1
  constructor
  · rintro ⟨_, hr, hdisj⟩
    have hx : x ≠ 0 := by simpa using hr.ne_zero (default : Unit)
    rw [hspan, hcomp] at hdisj
    exact (Submodule.disjoint_span_singleton' hx).1 hdisj
  · intro hx
    have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
    refine ⟨by simpa using hv,
      LinearIndependent.of_subsingleton (default : Unit) (by simpa using hx0), ?_⟩
    rw [hspan, hcomp]
    exact (Submodule.disjoint_span_singleton' hx0).2 hx

/-- **An injective linear map preserves independence of a pair.** Over a ring, if
`![x, y]` is linearly independent and `f` is an injective linear map, then `![f x, f y]` is
too. The `![·, ·]` form of `LinearIndependent.map'`, which mathlib states only for `f ∘ v`
(and `Data/Fin/VecNotation.lean` carries no `f ∘ ![x, y] = ![f x, f y]` bridge); proved
directly through `LinearIndependent.pair_iff`, pulling a vanishing combination of the images
back along injectivity. -/
theorem LinearIndependent.pair_map {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {x y : M} (h : LinearIndependent R ![x, y])
    (f : M →ₗ[R] M') (hf : Function.Injective f) :
    LinearIndependent R ![f x, f y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t (hf ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hst

/-- **A unit-rescaling congruence for `LinearIndepOn`.** Over a ring, for a family `v : ι → M`
independent on a set `s` and a per-index unit rescaling `w : ι → Rˣ`, the rescaled family `w • v`
is again independent on `s`. The `LinearIndepOn` companion of mathlib's own
`LinearIndependent.units_smul` (stated only for the unrestricted `LinearIndependent`); immediate
from that lemma applied to the restricted family `s.restrict v`, since `LinearIndepOn R v s`
unfolds to exactly `LinearIndependent R (s.restrict v)` and restriction commutes with the
pointwise `•`. -/
theorem LinearIndepOn.units_smul {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {v : ι → M} {s : Set ι} (hv : LinearIndepOn R v s) (w : ι → Rˣ) :
    LinearIndepOn R (w • v) s :=
  LinearIndependent.units_smul hv fun x : s => w x

/-- **Completing a family independent on a set of indices**: for `g₀ : ι → M` linearly independent
on a finset `s₀` of indices, with `Fintype.card ι ≤ finrank K M`, some `g'` agrees with `g₀` on `s₀`
and is linearly independent. By induction on the number of indices outside the set: one of them is
given a vector outside the span of the vectors at the set, a span of dimension at most the size of
the set (`finrank_span_finset_le_card`), less than `card ι`, and `linearIndepOn_insert` adds the
index to the set. -/
theorem exists_extend_linearIndependent [Fintype ι]
    (hn : Fintype.card ι ≤ Module.finrank K M)
    (g₀ : ι → M) (s₀ : Finset ι) (hs₀ : LinearIndepOn K g₀ (s₀ : Set ι)) :
    ∃ g' : ι → M, (∀ i ∈ s₀, g' i = g₀ i) ∧ LinearIndependent K g' := by
  classical
  suffices H : ∀ (m : ℕ) (g : ι → M) (s : Finset ι),
      (Finset.univ \ s).card = m → LinearIndepOn K g (s : Set ι) →
      ∃ g' : ι → M, (∀ i ∈ s, g' i = g i) ∧ LinearIndependent K g' from
    H _ g₀ s₀ rfl hs₀
  intro m
  induction m with
  | zero =>
    intro g s hcard hs
    have hsub : Finset.univ ⊆ s := by
      rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
    have hsu : s = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ s) hsub
    subst hsu
    rw [Finset.coe_univ] at hs
    exact ⟨g, fun _ _ => rfl, linearIndepOn_univ_iff.mp hs⟩
  | succ m ih =>
    intro g s hcard hs
    have hne : (Finset.univ \ s).Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_sdiff] at hi
    have his : i ∉ s := hi.2
    have hscard : s.card < Fintype.card ι := by
      have hss : s ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        exact fun h => his (h ▸ Finset.mem_univ i)
      have hlt := Finset.card_lt_card hss
      rwa [Finset.card_univ] at hlt
    have hfr : Module.finrank K (Submodule.span K (g '' (s : Set ι))) ≤ s.card := by
      have h1 := finrank_span_finset_le_card (R := K) (s.image g)
      rw [Finset.coe_image] at h1
      exact le_trans h1 Finset.card_image_le
    have hexists : ∃ w : M, w ∉ Submodule.span K (g '' (s : Set ι)) := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      rw [Submodule.eq_top_iff'.2 hcon, finrank_top] at hfr
      omega
    obtain ⟨w, hw⟩ := hexists
    have hEqOn : Set.EqOn g (Function.update g i w) (s : Set ι) := by
      intro x hx
      have hxi : x ≠ i := fun h => his (Finset.mem_coe.mp (h ▸ hx))
      rw [Function.update_of_ne hxi]
    have hLI_s : LinearIndepOn K (Function.update g i w) (s : Set ι) := hs.congr hEqOn
    have himg : (Function.update g i w) '' (s : Set ι) = g '' (s : Set ι) :=
      Set.image_congr (fun x hx => (hEqOn hx).symm)
    have hnotmem : Function.update g i w i ∉
        Submodule.span K ((Function.update g i w) '' (s : Set ι)) := by
      rw [Function.update_self, himg]; exact hw
    have hLI_ins : LinearIndepOn K (Function.update g i w) (insert i (s : Set ι)) :=
      (linearIndepOn_insert (by rwa [Finset.mem_coe])).mpr ⟨hLI_s, hnotmem⟩
    rw [← Finset.coe_insert] at hLI_ins
    have hcard' : (Finset.univ \ insert i s).card = m := by
      have heq : Finset.univ \ insert i s = (Finset.univ \ s).erase i := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      have hmem : i ∈ Finset.univ \ s := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, his⟩
      rw [heq, Finset.card_erase_of_mem hmem]
      omega
    obtain ⟨g', hg'eq, hg'LI⟩ := ih (Function.update g i w) (insert i s) hcard' hLI_ins
    refine ⟨g', fun j hj => ?_, hg'LI⟩
    have hji : j ≠ i := fun h => his (h ▸ hj)
    rw [hg'eq j (Finset.mem_insert_of_mem hj), Function.update_of_ne hji]

/-- **Two independent vectors span a plane**: if `x` and `y` are linearly independent, their span
has dimension two (`finrank_span_eq_card`, as `{x, y}` is the range of `![x, y]`). -/
theorem finrank_span_pair_eq_two {x y : M} (h : LinearIndependent K ![x, y]) :
    Module.finrank K (Submodule.span K {x, y}) = 2 := by
  rw [← Matrix.range_cons_cons_empty, finrank_span_eq_card h, Fintype.card_fin]

/-- **A nonzero vector has an independent partner in a subspace of dimension at least two**: for
`b ≠ 0` and `2 ≤ dim P`, some `c ∈ P` makes `![b, c]` linearly independent. `P` does not lie in the
line `K ∙ b`, of dimension one, and any `c ∈ P` off it will do (`LinearIndependent.pair_iff'`). -/
theorem exists_mem_linearIndependent_pair {P : Submodule K M} {b : M}
    (hb : b ≠ 0) (hP : 2 ≤ Module.finrank K P) :
    ∃ c ∈ P, LinearIndependent K ![b, c] := by
  have hnotle : ¬ P ≤ K ∙ b := fun hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hb] at this
    omega
  obtain ⟨c, hcP, hcb⟩ := IsConcreteLE.not_le_iff_exists.1 hnotle
  refine ⟨c, hcP, (LinearIndependent.pair_iff' hb).2 fun a h => hcb ?_⟩
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)

/-- **A pair of indices is independent iff the pair of vectors is.** Over a ring, for `i ≠ j`,
`f` is linearly independent on `{i, j}` iff `![f i, f j]` is. The bridge between mathlib's
`LinearIndepOn.pair_iff` and `LinearIndependent.pair_iff`, whose two right-hand sides agree. -/
theorem LinearIndepOn.pair_iff_linearIndependent {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {f : ι → M} {i j : ι} (hij : i ≠ j) :
    LinearIndepOn R f {i, j} ↔ LinearIndependent R ![f i, f j] := by
  rw [LinearIndepOn.pair_iff f hij, LinearIndependent.pair_iff]
