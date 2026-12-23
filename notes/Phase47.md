# Phase 47 — PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word. A Lean cleanup: no new mathematics, and no main result's statement
changes. Nine items; items 1 and 2 are done. **Next: items 3 and 4, in one dispatch of two commits.** Dispatches run in cloud sessions
(`CLOUD.md`), on the branch `cloud/47`. Next phase: LIFT-RANK, then PENCIL-FIGURES (*Decisions*). Summary: ROADMAP §47.

## Current state

The induction on lifted pictures in dimension three (`Lifted/Coverage.lean`, `Graph.StepApplies.hasLiftedRank`) has one step for each
case. Except at one and two interior bodies, each step is a theorem in every dimension, `Graph.HasLiftedRankGrade.…` for `m = d − 2`
heights, applied at `m = 1` through `Graph.hasLiftedRankGrade_one_iff` (`EveryDimension/Carrier.lean`). The steps at one and two interior
bodies are for dimension three alone (`Lifted/Orbit.lean`), and they stay. `Lifted/` lost three files (`Contract.lean`,
`ContractAdditive.lean`, `FlatRank.lean`); the kernel lemma at an additive set is at the end of `Lifted/ContractCurve.lean`.

Files below are in `CombinatorialRigidity/Molecular/Molecule/Pencil/`.

## Checklist

- [x] **1. The cycle, and chains with three or more interior bodies.** The four theorems at `d = 3` are gone.
- [x] **2. The contractions, and equal deficiencies.** The three theorems at `d = 3` are gone, with what they alone used.
- [ ] **3. The additive set by one argument.** `Graph.SimpleConnectedTwoLeDegree.exists_additiveCore` (`Lifted/CoverageTheoremS.lean`, 129 lines) follows
  the text's proof of `thm:pencil-additive-set`, with no split on `def_3(G)`. The note after that theorem goes. The proof compiled on
  2026-12-22, at 105 lines, but the file is not kept (`induction.md`, *Group 7*).
- [ ] **4. A height in place of a family of lifting planes.** `exists_mem_liftingPlanes_extend_ear` (`EveryDimension/PlanesMeet.lean`, 143 lines) and
  `isLink_ear_two` go; the text's height does it, by `Graph.mem_liftingSpace_of_ear`. A note goes (*Group 4, second commit*, 1).
- [ ] **5. The two star lemmas on the affine space of placements**, about 100 lines fewer, and part (2) of
  `lem:pencil-chain-placements` with its proof in the text (*Group 4*, both commits; second commit, 2). By hand only.
- [ ] **6. One and two interior bodies** (`Lifted/Orbit.lean`, `Lifted/Lines.lean`): the hypothesis that `a` and `b` are not adjacent is
  implied, and goes from three theorems and their nodes; `exists_insertion_two` by `exists_insertion_gain_grade`; the step at one body by joins, as
  at two (*Group 5*). By hand only.
- [ ] **7. Nondegenerate realizations** (`nondegenerate.md`, *Findings on the Lean*, and `nondegenerate-reads.md`, last section): the hypothesis `h3` of
  `earFree_of_finrank_baseLiftSpaceTilde_le`, with the note on it; the field `connected` of `Graph.IsPencilGoodEar`, with
  `Graph.preconnected_of_deficiency_two_lt`; `hatt` of `hasNondegLiftRank_of_forall_deficiency_two_ne_zero`; one lemma for the three proofs that
  build `E_Z`. By reading only.
- [ ] **8. The file names** in `Lifted/` and `EveryDimension/`, by a table that the coordinator writes here before it and the PI can
  change. With it, two small findings of Phase 46's close (`notes/pencil-read/unread-by-the-pi.md`, *The findings on the Lean*, the last).
- [ ] **9. The close.**

Items 3 to 7 were added on 2026-12-23, by the PI's rule on shorter proofs (*Decisions*). The accounts named are in `notes/pencil-read/`; without a
file name, `induction.md`. Each item gets its hand-off here before its dispatch, with the labels and names of that day. An item whose
shorter proof turns out not to be shorter, or not to work, is dropped with one line that says so.

## Hand-off / next phase

**The next concrete commit is item 3, then item 4**, each with its own gates. The hand-off for item 5 is below; items 6 and 7 get theirs before
their dispatch, and item 8 its table of names.

**Gates**: `lake build` with no warning; `lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`;
`python3 scripts/check-docstring-labels.py`; `python3 notes/check-phase-note.py`; `git diff --check`; for the pins of each node that changes, the set
before and after, compared; `python3 scripts/blueprint-deps.py` before and after, with every new missing edge explained. The statements of
`Graph.StepApplies` and of `Graph.StepApplies.hasLiftedRank` do not change. No node's text changes unless an item says so. Each changed
passage of the blueprint gets a line in `notes/pencil-read/unread-by-the-pi.md`, section 8.

**Items 3 and 4**, each one commit with the gates above. Written on 2026-12-23 from reading the Lean; nothing was compiled. Search each name again before it
goes, and after each commit search for a declaration that has lost its last user.

**Item 3.** `Graph.SimpleConnectedTwoLeDegree.exists_additiveCore` keeps its statement. Its proof becomes the text's, without a split on `G.deficiency 3`:
- *First* the present `hX₀`: a body `x₀` of degree two and a set `Y` that is rigid at `n = 3` and avoids `x₀` give the set. It never used `def_3(G)`.
- *Then find `x₀` and `Y`.* If two bodies of degree two are adjacent, their chain has two interior bodies. If its ends are not adjacent, `Y ⊆ V₁` is the set of the
  present `hk2`, and `x₀ = x' 0`. If they are, `Y` is the 4-cycle, and `x₀` is off it by `exists_degree_eq_two_notMem`, which has no hypothesis on `def_3(G)`.
  Otherwise the present last case with `hrig` does it for any `x₀` of degree two.
- *Goes*: `hempty`, both `by_cases hrig`, and the uses of `Graph.IsOpenEar.exists_additiveCoreAt_of_deficiency_induce_eq_zero` and
  `Graph.SimpleConnectedTwoLeDegree.exists_core_of_deficiency_three_pos`. Both lemmas stay, as `EveryDimension/TheoremS.lean` and `EveryDimension/Chains.lean` use them.
- *Then* `Graph.SimpleConnectedTwoLeDegree.exists_additiveCore_of_rigidAt` (`EveryDimension/TheoremS.lean`) has no caller at `X₀ = ∅`. State it for one body `x₀ ∈ V(G)`, as its
  node does: `X₀`, `hX₀` and `hprop` go, and `hdeg` and the condition on neighbours are for `x₀`. The proof still uses
  `Graph.partitionDef_induce_id_le_of_maximal_of_three_le_bodyBarDim` at `{x₀}`; that lemma does not change. Its two callers get shorter.
- *Docstrings*: of the three theorems, and the header of `EveryDimension/TheoremS.lean` ("avoids at most one body"). Also the header of `Lifted/Coverage.lean`: the cut vertex
  and the chain of bridges are in `EveryDimension/Cut.lean`, not in `Lifted/Cut.lean`.
- *Blueprint*, `pencil-cases.tex`: the note after `thm:pencil-additive-set` goes; the `\uses` of its proof lose `lem:pencil-chain-additive` and
  `lem:pencil-additive-positive-deficiency`; the comment on the pin of `lem:pencil-maximal-rigid-additive` goes. The second sentence of
  `sec:pencil-additive-sets` ("a maximal set that is rigid in dimension `d` is additive if it is not all of `V(G)`") cites that lemma for the case that
  leaves the Lean. It becomes: "We find it as a maximal set among those that are rigid in dimension $d$ and do not contain a certain body of
  degree two (\cref{lem:pencil-maximal-rigid-additive})." Read the next sentence after it, and the uses of the lemma in `pencil-theorem.tex` and `deficiency.tex`.

**Item 4.** In `EveryDimension/PlanesMeet.lean`, one lemma in place of `exists_mem_liftingPlanes_extend_ear`, with the same hypotheses and `hcover`:
for `h ∈ (G.induce V₁).liftingPlanes q` there is `z ∈ G.liftingSpace q` with `z w = h v ⬝ᵥ pencilPicturePoint q w` for all `v ∈ V₁` and `w ∈ G.closedNbhd v`.
- *The height*: `h a ⬝ᵥ pencilPicturePoint q (y 0)` at `y 0`, `h b ⬝ᵥ pencilPicturePoint q (y 1)` at `y 1`, and `(G.induce V₁).liftingPlanesEval q h` elsewhere.
- *The proof*: first the equation, by `Graph.mem_closedNbhd_induce_of_ear` (`k = 2`) and, inside `G.induce V₁`,
  `Graph.liftingPlanesEval_apply_of_mem_closedNbhd` (move it before the new lemma). Then `Graph.mem_liftingSpace_of_ear`, with `h v` at `v`.
- *In* `Graph.exists_mvPolynomial_planesMeet` the step `hlow` takes the heights from it directly, and no longer turns a family of `G` into a height.
- *Goes*: `exists_mem_liftingPlanes_extend_ear`, `isLink_ear_two`, `eq_zero_of_dotProduct_closedNbhd`. The import of `Lifted/Ear.lean` replaces those of
  `Lifted/Cut.lean` and `Lifted/Flat.lean`, which it has; `Lifted/Ear.lean` imports nothing of `EveryDimension/PlanesMeet.lean`.
- *`[Finite α]`*: `Graph.mem_liftingSpace_of_ear` has it, and `Graph.exists_mvPolynomial_planesMeet` does not. Its one caller has it. Add it to the theorem: a multigraph
  of the text is finite there.
- *Docstrings*: the header of the file ("but for the extension along the ear" and the sentence after it), and that of the theorem.
- *Blueprint*, `pencil-induction.tex`: the note after `lem:pencil-planes-meet` goes. The proof in the text does not change.

**Item 5, after item 4**, one commit with the same gates. Written on 2026-12-23 from reading; nothing was compiled. It changes three nodes' statements.
Now the star lemmas are about vectors, and part (2) of `lem:pencil-chain-placements` scales them to last coordinate one. After it, they are about vectors
with last coordinate one from the start, so the scaling goes.
- *The argument, four or more.* `φ_0` is zero on `ρ + Λ''`, and `y_1`, `y_3` lie in its radical. Move `y_3` only by `w` with last coordinate zero. The present
  step says: if `φ_0(w ∨ y_4) = 0`, then `w` lies in the radical. For `w = y_4 - y_3` this holds, as `y_3` lies in the radical. So `y_4` does too. Then
  every `w` with last coordinate zero lies in the radical, and with `y_3` they span `K^{d+1}`.
- *Three.* Move `y_1` only by `u ∈ Π_a` with last coordinate zero; if `φ_0(p_a ∨ u) = 0`, then `u` lies in the radical. For `u = p_a - y_1` this holds, as
  `y_1` lies in the radical. So `p_a` does, then every such `u`, and with `y_1` all of `Π_a`. The same at `b`. This needs last coordinate one
  at `p_a` and `p_b`: a new hypothesis, which lifted points meet.
- *The points where the polynomial is not zero.* `y_1 ∈ Π_a` and `y_3` with last coordinate one and `y_3 ≠ y_1` are linearly independent. They exist
  if the last coordinate is not zero on `Π_a` and on `Π_b` (four or more: in place of `Π_a ≠ 0`); at three `y_3` has a plane to choose from.
- *Lean, the lemmas under them.* `MvPolynomial.exists_mem_eval_ne_zero₂` (in `Mathlib/Algebra/MvPolynomial/Funext.lean`, 28 lines of source name it), `exists_mvPolynomial_kernel_curve` and
  `exists_mvPolynomial_dual_kernel_curve` have `L : Submodule`, and use only that `L` has the line through two of its points. State them for an
  `AffineSubspace`, with `w` in its direction. The other callers of the first keep a form for a `Submodule`, one line from the general one.
- *Lean, the step to placements, once for both theorems*: `f` in the coordinates of the points `v i`, not zero at some family with last coordinates one and in
  `Π_a`, `Π_b` where asked, gives `g` in the ear data, not zero somewhere, with `eval s g = eval (the points of s) f`. It is
  `MvPolynomial.bind₁` of `earPointPolyGrade`; `exists_earConfigGrade_eq` gives the point. It takes the place of
  `exists_mvPolynomial_earDataGrade_of_smul`. `earConfigGrade_first` and `earConfigGrade_last` say that the points of `s` are such a family.
- *Goes*: `exists_mvPolynomial_earDataGrade_of_smul` and `eval_map_eval_sumAlgEquiv` (`EveryDimension/EarData.lean`), `starsCond_of_smul` and `span_range_smul_eq`
  (`EveryDimension/Short.lean`), `starGrade_smul` (`EveryDimension/Stars.lean`), `pathVertex_smul_comp` (`Lifted/Cut.lean`). None has another caller. `notes/FRICTION.md` has an entry
  that names `span_range_smul_eq`.
- *Blueprint*, `pencil-induction.tex`: `lem:pencil-two-polynomials` for an affine subspace; `lem:pencil-form-moving-family` with `Y` an affine space and `w` a
  direction of it; the two star lemmas and their proofs as above; `lem:pencil-chain-placements` keeps part (1) only, without the list, and loses its second pin
  and the `\uses` of `lem:pencil-two-polynomials`; the end of the proofs of `thm:pencil-chain-four` and `thm:pencil-chain-three` (the sentences on a
  nonzero scalar go: the families of a star lemma are the placements of the chain of `G''`); each `\cref{lem:pencil-chain-placements}(1)`. The overview
  in `pencil-theorem.tex` (*"This applies to `u = p_a`"*) must agree with the new proof.
- *Stop* and report if the Lean gets longer than it was, counted with the lemmas of the third and the fourth point.

**After the phase**: LIFT-RANK opens, by the PI's word below, with a read-only study (`notes/LiftRank.md` §3).

## Blockers / open questions

None. Findings on the Lean that are not taken, by the coordinator's reading:
- *The sum of two stars as a kernel* (`starGrade_sup_starGrade_eq_ker`, part (1) of `lem:pencil-two-stars`): the text counts a basis, and the Lean uses the
  map to `⋀²` of the quotient, with no choice of basis. The Lean's proof has an interest of its own, and stays, with its note.
- *The explicit polygons* (`certPt` and its theorems, no user but their node): they are over every field, where the general lemma needs four
  elements. They stay (the PI, 45b's close).
- *The bound on `dim L(q)`* by the text's count: the Lean's lemma has other users, and the note says so.
- *Nodes with pins that no proof uses*, and `S` for motions: for the PI at PENCIL-FIGURES, as they are about the text.

## Decisions made during this phase

- **The order, and the opens (the PI, 2026-12-23).** Told what is queued (PENCIL-STEPS, PENCIL-FIGURES, LIFT-RANK) and asked "Shall I open
  PENCIL-STEPS once that has landed?", the PI answered: "Yes, let's open each of the 3 listed phases as the previous ones close. I'd put LIFT-RANK
  before PENCIL-FIGURES, since that one might require a lot of my attention."
- **Pushing to GitHub's `master` (the PI, 2026-12-23).** Asked "may I push checked commits to `master` when CI is green, for Phase 47 and the two
  phases after it?" (LIFT-RANK and PENCIL-FIGURES), the PI answered: "Yes, you have my permission to push to master when CI is green."
- **Shorter proofs (the PI, 2026-12-23).** Told that some of the findings on the Lean could be done in this phase if the PI approved a short
  list, the PI answered: "OK, so shorter proofs and other similar improvements to the Lean / math can be approved by you. I would only
  bring the question to me if you judge that the proof that's being replaced has some independent mathematical interest." The coordinator's
  reading: this covers hypotheses that a lemma does not need, and not the statement of a main result.
- **The theorems at `d = 3` go, and are not kept as corollaries** (the coordinator). Each has one caller, and the node's first pin has its statement.
- **Equal deficiencies are in item 2** (the coordinator). The plan of 2026-12-22 did not name that step; it has the same two forms.
