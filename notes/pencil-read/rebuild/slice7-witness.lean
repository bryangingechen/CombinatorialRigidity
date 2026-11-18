/-
Phase 45b (GROUNDWORK), package C. Slice 7, finding 1 (banked by slice 8): the `d = 3` cycle,
long-chain and four-body chain steps derived from their every-dimension forms. Copied unchanged
from slice 7's gitignored scratch file `scratch/45b/Slice7Witness.lean`; this header added.
Checked at HEAD 237b4d4e, the parent of the commit that banks it, with `lake lean
notes/pencil-read/rebuild/slice7-witness.lean`: 0 errors and 1 warning, a code line over 100
characters (line 44 of this copy). A read-only witness: nothing imports it, and `lake build` does
not compile it.
-/
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Short
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Chain

/-! Slice 7 witness: the `d = 3` cycle, long-ear and four-body ear steps are the `m = 1` cases
of their every-dimension forms, through `Graph.hasLiftedRankGrade_one_iff`. -/

open CombinatorialRigidity.Molecular
open scoped Graph

variable {K : Type*} [Field K] {α β : Type*}

example [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} (hG : G.SimpleConnectedTwoLeDegree) {V₁ : Set α} {x : Fin 4 → α} {a b : α}
    {e : Fin 5 → β} (hcover : V(G) = V₁ ∪ Set.range x) (hinj : Function.Injective x)
    (hxV₁ : ∀ i, x i ∉ V₁) (ha : a ∈ V₁) (hb : b ∈ V₁) (hab : a ≠ b)
    (hpath : ∀ i : Fin 5,
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    (h₁ : (G.induce V₁).HasLiftedRank K)
    (h₂ : (G.splitOff (x 1) (x 0) (x 2) (e 1)).HasLiftedRank K) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 <|
    Graph.HasLiftedRankGrade.of_openEar_four (n := 0) hG hcover hinj hxV₁ ha hb hab hpath hsep
      (Graph.hasLiftedRankGrade_one_iff.2 h₁) (Graph.hasLiftedRankGrade_one_iff.2 h₂)

example [Infinite K] [Finite α] [Finite β] {G : Graph α β}
    (hG : G.SimpleConnectedTwoLeDegree) {V₁ : Set α} {k : ℕ} {x : Fin k → α} {a b : α}
      {e : Fin (k + 1) → β}
    (hk : 5 ≤ k) (hcover : V(G) = V₁ ∪ Set.range x) (hinj : Function.Injective x)
    (hxV₁ : ∀ i, x i ∉ V₁) (ha : a ∈ V₁) (hb : b ∈ V₁) (hab : a ≠ b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (hsep : ∀ f u w, G.IsLink f u w → (∀ i, f ≠ e i) → u ∈ V₁ ∧ w ∈ V₁)
    (h₁ : (G.induce V₁).HasLiftedRank K) : G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 <|
    Graph.HasLiftedRankGrade.of_openEar (m := 1) hG (by simp [screwDim, Nat.choose]; omega) hcover hinj
      hxV₁ ha hb hab hpath hsep (Graph.hasLiftedRankGrade_one_iff.2 h₁)

example [Infinite K] [Finite α] [Finite β]
    {G : Graph α β} {k : ℕ} {x : Fin k → α} {a b : α} {e : Fin (k + 1) → β} {f : β}
    (hk : 1 ≤ k) (hcover : V(G) = {a, b} ∪ Set.range x) (hinj : Function.Injective x)
    (hxa : ∀ i, x i ≠ a) (hxb : ∀ i, x i ≠ b) (hab : a ≠ b) (hf : G.IsLink f a b)
    (hpath : ∀ i : Fin (k + 1),
      G.IsLink (e i) (pathVertex a x b i.castSucc) (pathVertex a x b i.succ))
    (honly : ∀ g u w, G.IsLink g u w → (∀ i, g ≠ e i) → g = f) :
    G.HasLiftedRank K :=
  Graph.hasLiftedRankGrade_one_iff.1 <|
    Graph.HasLiftedRankGrade.of_cycle (m := 1) hk hcover hinj hxa hxb hab hf hpath honly
