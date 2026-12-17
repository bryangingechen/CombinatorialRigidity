# The second version of `pencil-realizations.tex` against its Lean pins (a read-only recon, Opus, at `31470ead`, 2026-12-08)

The audit of item 26's chapter (`535f9f0c`), commissioned by the coordinator before the PI's
read (work log item 31). The first version's audit is `realizations-lean-audit.md`. The report
is the reader's, as returned, with one local path removed. The harness refused the reader a
report file, so the coordinator wrote this one from the return message. What the coordinator
checked is *The coordinator's checks*, and the sentences item 31 wrote are the last section.

**Verdict: every pinned statement says what its pins state, or less, and the honesty gate holds
at all 18 pinned nodes.** The rewrite introduced no mismatch between a statement and its pins.
Three prose sentences are false or misleading:

- **Fix 1:** "No step of the inductions uses it", in the polarity subsection, is false of both
  the Lean and the blueprint. It predates item 26, and the first audit missed it.
- **Fix 2:** "The lemma on mutually incident bodies" became ambiguous with the new node, and
  under the new reading the sentence at line 40 is false.
- **Fix 3:** one sentence of the note after `lem:pencil-d-two-pencil-extension` is false of one
  family of proofs.

Nine smaller fixes follow. The two pin changes recorded for item 22 are right, and
`dotProduct_point_eq_zero_of_mem_closedNbhd` is the pin for the new lemma's clause at `d = 3`.

**How I checked.** I ran no `lake` and no lean-lsp tool, so nothing is compiler-checked; the two
snippets under *Witnesses wanted* are for the coordinator to run. [V] means verified in source
(a definition's body, a theorem's signature, or a grep over the tree). [I] means inferred from a
grep that could miss a case. I read `Statement.lean` at HEAD through `git show`, to stay clear
of the builder's edit (item 23, which ran beside this read). I also compared every environment
body between `db7746ce` and `535f9f0c` (`python3 notes/pencil-read/envdiff.py OLD NEW`, on the
two versions of the file written out by `git show`). That range is three commits: items 11, 27
and 26. Item 11's statement changes had not been compared with their pins either.

**Scope.** The chapter has 20 labels: 18 pinned environments, the unpinned remark and the
labelled `fmlnote:pencil-claims`. There are 52 pin entries, 51 distinct, with
`normal_mem_plane_of_mem_closedNbhd` on two nodes [V].

## Per node, in chapter order

1. **`def:extensor-through-flat`.** Faithful [V]. The pins are `ExtensorThroughSubspace`,
   `ExtensorThroughPoint` and the span-singleton iff. "Let `d ≥ 3`" assumes more than the Lean,
   which holds at every grade.
2. **`def:pencil-d-realization`.** Faithful [V].
   - `HasPencilPlaneRealization` is coplanar, `finrank (plane v) = 3` and `normal v ∈ plane v`
     on `V(G)`, and every link passes through both `dotPerp (plane ·)`.
   - The reading at `d = 2` is `exists_hasPencilPlaneRealization_one_iff`.
   - At the boundary: the definition now opens "Let `d ≥ 3`", but
     `lem:pencil-d-embed-realization` reads it at `d' = 2`. The sentence "can also be read at
     `d = 2`" covers this, and "Throughout" already said `d ≥ 3` before item 26. Nothing became
     false.
3. **`def:pencil-panel-realization`.** Faithful [V]. Its note's "every result uses it at
   `d = 3`" holds [I]: every signature that takes the predicate is at grade 2.
4. **`lem:pencil-d-agrees-three`.** Faithful [V].
   - The new `p_v ≠ 0` assumes more than the pin, which needs only `hplane`. The second sentence
     is `exists_..._two_iff`.
   - No citation relies on a zero `p_v`. In each citing proof, the points are nonzero by
     definition or because a three-dimensional `Π` forces it.
5. **`lem:pencil-d-mutual-incidence`** (new). The first sentence is faithful to
   `normal_mem_plane_of_mem_closedNbhd (hv : v ∈ V(G)) (hw : w ∈ closedNbhd v)` [V]. The clause
   at `d = 3` is true but has no pin.
   - `dotProduct_point_eq_zero_of_mem_closedNbhd` (`Pencil/Motive.lean:306`) is the proof's
     sentence "`p_v·n_w = 0` for every `w ∈ N[v]`" word for word, at grade 2 with `hv` and `hw`.
   - Applied at `(u,v)` and `(v,u)` it gives the clause, with no extra hypothesis.
   - Its Lean proof goes through the half pinned on the two-pencil lemma, not through
     `agrees-three` as the prose proof does; this is already recorded.
   - Its docstring's "the remark after `def:pencil-nondegenerate` derives it" is stale: that
     paragraph now only cites the lemma.
6. **`rem:pencil-d-strongest`.** I re-derived all three paragraphs; the mathematics is right.
   - The strongest flag condition, the two-dimensional span of the extensors, the motion count
     `D + |V| − 1`, the rank `(D−1)(|V|−1)`, and "only when `def_d = |V| − 1`" all hold. Since
     `def_d ≤ |V| − 1` on a connected graph, "less whenever …" holds too.
   - Two bodies with two edges: deficiency rank `D`, rank `D − 1`.
   - In `K^5`, the three planes meet in `⟨e1⟩`, so no line lies in all three.
   - "Every pencil realization is one" is exactly the new lemma.
   - "The two definitions agree (point-configuration)" is true, but by the lemma's argument, not
     its statement (fix 12).
7. **`lem:pencil-self-dual`.** Faithful [V]. `mapExtensor` is `thm:projective-invariance`'s
   first pin, and `screwComplementIso` is `lem:polarity-join`'s.
8. **`def:pencil-d-rank-hypothesis`.** Faithful [V]. `deficiency n` uses
   `bodyBarDim n = n(n+1)/2`, so `n` is the dimension and `def_3` has `D = 6`. The gloss is
   elliptical (fix 9). The sentence after it is true.
9. **`fmlnote:pencil-claims`.** True [V].
   - The main theorems are at `(m+1, m+2)`, so `d' = d`.
   - The two `_of_le` lemmas keep the deficiency index `n` as the grade rises.
   - The three comparisons at `d = 3` take any `n`.
   - One notation clash with the lemma it cites (fix 10).
10. **`def:pencil-d-distinct-realization`.** Faithful [V].
11. **`def:pencil-distinct-realization`.** Faithful [V].
12. **`lem:pencil-d-point-configuration`.** Faithful [V].
    - Part (1)'s hypotheses `hne`, `hind`, `hdim`, `hmem` are all in the node; `[NeZero k]`
      follows from `d ≥ 3`.
    - Part (2) needs `huv` and `hind`, both in context.
    - The pin `normal_mem_plane_of_mem_closedNbhd` is no longer stated by this node (fix 5).
    - The move left no notation unresolved.
13. **`lem:pencil-d-rank-agrees-three`.** Faithful [V]; both pins hold for every `n`.
14. **`lem:cycle-pencil-realization`.** Faithful [V]: `IsInfinitesimallyRigidOn V(G)` means
    every motion is constant on `V(G)`. The subsection's lead-in claims more than the statement
    and the pin (fix 6). The values `e_3` and `e_{i+2}` after the proof check out.
15. **`lem:pencil-d-two-pencil-extension`.** Faithful [V].
    - Parts (1), (2), (3) are `perpExtensor_two_pencils`, then `exists_eq_smul_perpExtensor`
      with `_iff_grade` (`bu ≠ 0` is in the node), then `linearIndependent_perpExtensor_pair`.
    - The clause at `d = 3` is `exists_extensor_two_pencils_iff`. Its hypotheses `pt_u ≠ 0` and
      the two self-incidences all follow from `Π = p^⊥` being three-dimensional and containing
      `b`.
16. **`lem:pencil-closed-nbhd-det`.** Faithful [V]. `|N[v]| ≥ 4` is counted with `ncard`, so an
    infinite `N[v]` is outside the pin. This is the known item-6 point (L1).
17. **`def:pencil-nondegenerate`.** Faithful [V].
    - `closedNbhd v = {w | w = v ∨ ∃ e, IsLink e v w}` matches the gloss of `N[v]`.
    - `closedHubNbhd` with `PencilHub w = w ∈ V(G) ∧ 3 ≤ degree w` matches the gloss of
      `N_{≥3}[v]`.
    - Conditions (i), (ii), (iii) are conjuncts 2, 3, 4, in order.
18. **`lem:pencil-feasible-hub-conditions`.** Faithful [V]. `|N_{≥3}[v]| ≤ 3` is `ncard`, exact
    under `[Finite α]`.
19. **`def:pencil-d-nondegenerate`.** Faithful [V]. Conditions (i), (ii), (iii) are still the
    Lean's conjuncts 1, 3, 2. `T` is a `Finset` in the Lean against "every set `T`" in the text;
    this was already so and is ambient (L1).
20. **`lem:pencil-d-nondegenerate-three`.** Faithful [V]. `hn : n v ≠ 0` is stated. The new
    sentence is `gradedPencilNondegFeasible_two_iff`. "Same rank" comes from
    `lem:screw-map-rows`, cited in the proof.

## Notes and passages checked

All true [V], except the one sentence in fix 3:

- the zero-extensor paragraph;
- the "two predicates" note;
- the `p_v·n_v` derivation;
- the polarity note: both transport lemmas hold for every `C` with a `C = 0` case; for `C ≠ 0`
  each uses one product, with `screwComplementIso_mk_extensor`,
  `exists_extensor_eq_panelSupportExtensor`, `dotProduct_eq_zero_of_mem_span` and
  `mem_span_of_dotProduct_perp_pair`;
- the paragraph defining the polar;
- the rows-clause note: `toPatchedBodyHinge` with `C(Pi.single 0 1, Pi.single 1 1)` off the
  edges; coplanarity requires `∀ e, … ≠ 0` over all of `β`;
- the openness count `d − 3 + |T|`;
- the three moves: every moved statement's notation is in "Throughout", and no proof cites a
  later subsection.

**The six citations outside the chapter** each cite the lemma for something it states:

- `pencil-theorem.tex` 640, 911 (the clause plus `p_v·n_v = 0` by definition), 3142, and the
  table at 3799 and 3803.
- `pencil-d.tex` 3935, and 4158 (through `v ∈ N[w]`, which "Throughout" states).

## Honesty gate

No failure. Every non-ambient hypothesis of every pin is stated in its node or follows from its
context. The only ambient ones are `[NeZero k]` (`d ≥ 3`) and `[Finite α]` ("finite
multigraph").

## Fixes, most misleading first

1. **Polarity subsection opener** (since `db7746ce`). False [V].
   - As it stands: "The lemma is used twice. … No step of the inductions uses it."
   - In the blueprint, the claim-(c) lift steps cite `lem:pencil-d-nondegenerate-three`, whose
     proof cites `lem:pencil-self-dual`: `-lift-pendant` (`pencil-d.tex:4822`), `-small`,
     `-cut-edge`, `-pendant-triangle`, `-no-rigid`, `-ear`.
   - In the Lean, `IsNondegPencilRealization.toPlane` (`Grade/LiftCases.lean:45`) applies the
     polarity. `hasNondegLiftRank_of_pendant`, `LiftCutEdge.lean` and `LiftNoRigid.lean` call
     it.
   - The reduction and `main-component` do not use the lemma; `MainComponent/` uses only the
     map `*`.
   - Should say: "… Through that comparison the steps of the induction for claim (c) use it, to
     read a nondegenerate realization given by its normals and points as one in dimension three
     (`sec:pencil-d-lift`). The reduction and the induction on lifted pictures do not use it."
2. **Lines 40 and 8, "the lemma on mutually incident bodies"** (made ambiguous by item 26).
   - As it stands (line 40): "…and at `d = 3` it is the lemma on mutually incident bodies."
   - Read as the new `lem:pencil-d-mutual-incidence`, this is false: what the fifth subsection
     describes at `d = 3` is the hinge-existence statement, not the incidence.
   - Should say: "…the lemma on a hinge between mutually incident bodies
     (`rlem:pencil-theorem-cross-incidences`)". Line 914 already has this citation.
   - Line 8: name both lemmas, or cite the restated one.
3. **Note after `lem:pencil-d-two-pencil-extension`.** False as stated [V].
   - As it stands: "The formal proofs that use the mutual incidence of adjacent bodies at
     `d = 3` cite this half…"
   - Why it is false: `LiftCases.lean:1103` gets the incidence at `d = 3` as
     `hndG.toPlane.dotProduct_eq_zero`, which is the polarity followed by
     `normal_mem_plane_of_mem_closedNbhd`. Most other proofs reach the half only through the
     unpinned `dotProduct_point_eq_zero_of_mem_closedNbhd`.
   - Should say: "Most formal proofs that use the mutual incidence of adjacent bodies at `d = 3`
     rest on this half; those that first pass to the polar realization in dimension three use
     `lem:pencil-d-mutual-incidence`. None cites the general statement of part (2)."
4. **New lemma, the clause at `d = 3`** (item 22). Pin
   `dotProduct_point_eq_zero_of_mem_closedNbhd`, which is witness W2. Optionally also pin
   `dotProduct_normal_eq_zero_of_mem_closedNbhd`, the sentence after the lemma. Repoint its
   docstring to the new node.
5. **`lem:pencil-d-point-configuration`** (item 22). Drop the pin
   `normal_mem_plane_of_mem_closedNbhd`, and change its docstring's "part (2)" to the new lemma.
6. **The cycles' lead-in** (since `db7746ce`).
   - As it stands: "…gives the two shortest cycles pencil realizations of this rank, in the
     first form of claim (b), with distinct panels at adjacent bodies."
   - The statement and the pin give only rigidity on `V(G)`; the distinct panels are in the
     proof.
   - Should say, as `pencil-theorem.tex:598` does: "…of this rank. Its proof takes the panels of
     adjacent bodies distinct, as in the first form of claim (b)."
7. **"Throughout", line 141.** "…it has the same rank (`lem:pencil-self-dual`)": the lemma
   states no rank. Cite `lem:screw-map-rows` as well.
8. **"Throughout", line 184.**
   - As it stands: "A statement about a pencil realization given by its normals and points is at
     `d = 3`, and opens by saying so."
   - `lem:pencil-d-mutual-incidence` and `def:pencil-d-rank-hypothesis` open "Let `d ≥ 3`" and
     carry a clause at `d = 3` inside.
   - Should add: "…a statement in dimension `d` with a clause of this kind says 'at `d = 3`'
     where the clause begins."
9. **`def:pencil-d-rank-hypothesis` gloss.** Elliptical, not false; the PI kept it as a gloss.
   - As it stands: "…for a pencil realization given by its normals and points, this is the rank
     `6(|V(G)|−1) − def_3(G)`."
   - Should say: "At `d = 3`, `G` has one given by its normals and points if it has a pencil
     realization with normals `n_v` and points `p_v` of rank `6(|V(G)| − 1) − def_3(G)`."
10. **`fmlnote:pencil-claims`.** "The embedding … is stated for every `d'` … and `d'` does not
    change": in `lem:pencil-d-embed-realization`, `d'` is the lower realization dimension, which
    does change, and the deficiency's dimension is written `d''`. Say "for the deficiency in
    every dimension (`d''` there)".
11. **Line 20.** "the nondegenerate pencil realizations in dimension three" should be "the
    pencil realizations that are nondegenerate in dimension three", to match the new term.
12. **Remark, third paragraph.** "the two definitions agree
    (`lem:pencil-d-point-configuration`)" should be "by the proof of" that lemma. Part (2) is
    stated only for pencil realizations; the agreement needs its argument, which uses
    coplanarity alone, together with part (1)'s.

**Unchanged, for item 6 (L1):** `ncard` behind `|N[v]|` and `|N_{≥3}[v]|`, `Finset` behind `T`,
`[Finite α]` behind "finite".

**Out of scope, noticed:** `cor:pencil-d-claims` and `lem:pencil-d-nondegenerate-feasible` in
`pencil-d.tex` use "adjacent-distinct", "nondegeneracy-feasible" and "generic". This chapter
defines none of them, and neither did `db7746ce`.

## Witnesses wanted

Not compiled by the reader. W1 checks that the prose proof of the clause at `d = 3` closes in
the Lean through the node's own pin; W2 checks the proposed pin.

```lean
import CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Realization
import CombinatorialRigidity.Molecular.Molecule.Pencil.Motive
open scoped Matrix Graph
namespace CombinatorialRigidity.Molecular
variable {K : Type*} [Field K] {α β : Type*}

-- W1: the clause at d = 3, by the chapter's route (agrees-three, then the node's pin)
example {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point) {e : β} {u v : α} (huv : G.IsLink e u v) :
    point u ⬝ᵥ normal v = 0 ∧ point v ⬝ᵥ normal u = 0 := by
  have hp := (hasPencilPlaneRealization_two_iff
    (plane := fun x => dotPerp (K ∙ point x)) fun _ _ => rfl).2 h
  have h1 : normal v ∈ dotPerp (K ∙ point u) :=
    hp.normal_mem_plane_of_mem_closedNbhd huv.left_mem (Or.inr ⟨e, huv⟩)
  have h2 : normal u ∈ dotPerp (K ∙ point v) :=
    hp.normal_mem_plane_of_mem_closedNbhd huv.right_mem (Or.inr ⟨e, huv.symm⟩)
  rw [mem_dotPerp_span_singleton, dotProduct_comm] at h1 h2
  exact ⟨h1, h2⟩

-- W2: the same clause from the unpinned lemma proposed in fix 4
example {G : Graph α β} {F : BodyHingeFramework K 2 α β} {normal point : α → Fin 4 → K}
    (h : HasPencilPanelRealization G F normal point) {e : β} {u v : α} (huv : G.IsLink e u v) :
    point u ⬝ᵥ normal v = 0 ∧ point v ⬝ᵥ normal u = 0 :=
  ⟨dotProduct_point_eq_zero_of_mem_closedNbhd h huv.left_mem (Or.inr ⟨e, huv⟩),
    dotProduct_point_eq_zero_of_mem_closedNbhd h huv.right_mem (Or.inr ⟨e, huv.symm⟩)⟩
end CombinatorialRigidity.Molecular
```

Fix 1 needs no witness: the call chain is in the source at `Grade/LiftCases.lean:45–50` and
`:640–648`, and `Grade/Nondegenerate.lean:156–162`.

**Who decides what.**

- Fixes 4 and 5 are item 22's, since they change docstrings.
- Fix 9's wording is the PI's, since the PI chose to keep the gloss.
- The rest are wording fixes for the next builder of this chapter.

## The coordinator's checks (2026-12-08, at `ce744df0`)

- **Fix 1, in the source**: the polarity subsection says "No step of the inductions uses it"
  (lines 480 to 485); `lem:pencil-d-nondegenerate-three` is in the `\uses` of the lift steps of
  `pencil-d.tex` (lines 4683, 4822, 4907, 5007 and 5249 among them), and that lemma's proof has
  `lem:pencil-self-dual` in its own; `IsNondegPencilRealization.toPlane`
  (`Grade/LiftCases.lean:45`) is built from the polarity lemma's pin and is called in
  `LiftCases.lean`, `LiftNoRigid.lean` and `LiftCutEdge.lean`.
- **Fix 2, in the source**: the overview's lemma is titled "A hinge between mutually incident
  bodies", the new node "Mutual incidence at adjacent bodies", and lines 8 and 40 name "the
  lemma on mutually incident bodies" with no citation.
- **Fix 3, in the source**: the sentence is the note's last; `LiftCases.lean:1103` takes the
  incidence from `hndG.toPlane.dotProduct_eq_zero`, whose proof (line 162) is
  `normal_mem_plane_of_mem_closedNbhd`.
- **The witnesses**: both compile as given above (`lake lean` on a scratch file, exit 0, no
  error and no warning). The second import is the coordinator's: W2's lemma is in
  `Pencil/Motive.lean`.
- **Not checked by the coordinator**: fixes 6 to 12, and the per-node list. The builder of item
  31 checks each of its fixes against the tree before writing it.

## The fixes as written (item 31)

Item 31's builder, 2026-12-08: fixes 1, 2, 3, 6, 7, 8, 10, 11 and 12, in one text commit, each
checked against the tree before it was written. No pin, label or `\uses` changed. Lines are of
`pencil-realizations.tex` after the commit. The reader's "Should say" sentences were proposals:
where the sentence as written differs, the entry says why.

- **Fix 1, the polarity subsection's opening (lines 485 to 497).** Checked: `lem:pencil-self-dual`
  is in the `\uses` of two proofs, `lem:pencil-d-rank-agrees-three` and
  `lem:pencil-d-nondegenerate-three`, both of this chapter. By a walk back along every chapter's
  `\uses`, each other node that reaches it does so through one of these two: among them the steer
  lemma, the lift steps and `thm:pencil-d-generic` of `pencil-d.tex`, `cor:pencil-d-claims`, and
  the overview's theorem; no node of `pencil-reduction.tex` or `main-component.tex`. So "is used
  twice" is true of the direct uses only, and is now "Two proofs of this chapter use the lemma",
  with the claim-(c) use after it. In place of "No step of the inductions uses it": "The steps
  of the induction for claim (c) use the lemma through that comparison
  (`lem:pencil-d-nondegenerate-three`). By the comparison, the polar of a nondegenerate
  realization given by its normals and points is nondegenerate in dimension three, and these
  steps lift such realizations to dimension `d` (`sec:pencil-d-lift`). The reduction and the
  induction on lifted pictures do not use the lemma." The overview says nothing of the kind.
- **Fix 2 (lines 7 to 9 and 40 to 42).** Line 8's list is now "the polarity, the mutual
  incidence of adjacent bodies, and the lemma on a hinge between mutually incident bodies".
  Line 40: "Each construction of the reduction uses this description (`sec:pencil-reduction`).
  At `d = 3` it is the lemma on a hinge between mutually incident bodies
  (`rlem:pencil-theorem-cross-incidences`)." The builder's call: line 928, which had the
  citation, takes the same name, as the bare one now fits two lemmas. The overview's "Where the
  details are" (`pencil-theorem.tex`, line 3761) gave line 8's list, and gives the new one.
  Left: `pencil.tex` line 6 has the old phrase; both lemmas are in this chapter, so it is true
  under either reading, and that file is item 6's.
- **Fix 3, the note after `lem:pencil-d-two-pencil-extension` (lines 1053 to 1060).** Checked in
  the Lean: the half `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint` has one
  caller outside its own iff, `dotProduct_point_eq_zero_of_mem_closedNbhd`, through which (or
  `dotProduct_normal_eq_zero_of_mem_closedNbhd`, derived from it) every proof on a realization
  given by its points gets the incidence. The proofs on a realization given by its subspaces, the
  lift steps at grade 2 in `Grade/` among them, use `normal_mem_plane_of_mem_closedNbhd`,
  directly or through `IsNondegPencilPlaneRealization.dotProduct_eq_zero`, some after passing to
  the polar (`toPlane`, `LiftCases.lean:1103`). `exists_eq_smul_perpExtensor` and `exists_extensor_two_pencils_iff_grade`
  have no caller outside `Grade/TwoPencil.lean`. Now: "The formal proofs that use the mutual
  incidence of adjacent bodies in a pencil realization given by its normals and points rest on
  this half, through the statement that `p_v · n_w = 0` for every `w ∈ N[v]`. The formal proofs
  about a realization in dimension three given by its normals and subspaces, such as the polar
  of one given by its points, use `lem:pencil-d-mutual-incidence` instead. None of them cites the
  general statement of part (2)." The reader's "most" is not written: the sentences sort the
  proofs by the form of the realization, and count none.
- **Fixes 4 and 5**: left, item 22's, as they change a pin and docstrings.
- **Fix 6, the cycles' lead-in (lines 846 to 848).** Checked: the pin concludes a pencil
  realization rigid on `V(G)` and nothing on its normals; the proof makes adjacent normals
  independent. Now: "The lemma of this subsection gives the two shortest cycles pencil
  realizations of this rank. In its proof adjacent bodies have distinct panels, as in the first
  form of claim (b)." The overview's sentence (`pencil-theorem.tex`, line 598) already puts this
  in the proof, and is unchanged; its verb is item 20's.
- **Fix 7, "Throughout" (lines 142 to 144).** Checked: the lemma states no rank, and
  `lem:screw-map-rows` states the equality. Now: "The polar is a pencil realization with normals
  `p_v` and points `n_v` (`lem:pencil-self-dual`). It has the same rank (`lem:screw-map-rows`)."
  The overview's sentences on the polar's rank cite `lem:screw-map-rows` already.
- **Fix 8, "Throughout" (lines 187 to 190).** Checked: three statements open "Let `d ≥ 3`" and
  carry a clause at `d = 3`, `lem:pencil-d-mutual-incidence`, `def:pencil-d-rank-hypothesis`
  and `lem:pencil-d-two-pencil-extension`; the reader named the first two, and the third's
  clause is on vectors, not on a realization. Now: "A statement about a pencil realization given
  by its normals and points is at `d = 3`, and opens by saying so. Every other statement holds
  for all `d ≥ 3`, and a clause of it at `d = 3` says so where the clause begins."
- **Fix 9, `def:pencil-d-rank-hypothesis`.** The audit's wording, the PI's choice on 2026-12-17
  (`item30-the-pi-read.md`, *The sample, and the points left open*). Now: "At `d = 3`, `G` has
  one given by its normals and points if it has a pencil realization with normals `n_v` and
  points `p_v` of rank `6(|V(G)| − 1) − def_3(G)`."
- **Fix 10, `fmlnote:pencil-claims` (lines 660 to 664).** Checked: in
  `lem:pencil-d-embed-realization` `d'` is the lower dimension of the realization and `d''` the
  deficiency's. Now: "The embedding of a lower dimension is stated for the deficiency in every
  dimension, written `d''` there (`lem:pencil-d-embed-realization`). It takes a realization to a
  higher dimension, and the dimension of the deficiency does not change."
- **Fix 11, lines 20 to 22.** Now: "And it takes the pencil realizations that are nondegenerate in
  dimension three to those of claim (c)". The overview does not use the phrase.
- **Fix 12, the remark's third paragraph (lines 467 to 471).** Checked: part (2) is stated for
  pencil realizations, but its argument, like its pin's, uses only that the hinges are nonzero
  and lie in both panels, and part (1)'s argument then puts the flats in the hinges. Now:
  "Where adjacent bodies have linearly independent normals, the two definitions agree, by the
  proof of `lem:pencil-d-point-configuration`. The argument for its part (2) uses only that the
  hinges are nonzero and lie in the panels, so it applies under the definition by the normals
  alone."

## Fixes 4 and 5 as made (item 22)

Item 22's builder, 2026-12-08, one Lean commit with the incidence lemma
`dotProduct_point_eq_zero_of_isLink`.

- **Fix 4.** `lem:pencil-d-mutual-incidence` is pinned by the new lemma and by
  `dotProduct_point_eq_zero_of_mem_closedNbhd`, whose docstrings name it; the stale "as the remark
  after `def:pencil-nondegenerate` derives it" is gone.
  `dotProduct_normal_eq_zero_of_mem_closedNbhd` is not pinned: it is the sentence after the lemma,
  and the node has four pins without it. The
  fourth pin is the half `dotProduct_eq_zero_of_extensorInPanel_of_extensorThroughPoint`, moved
  from `lem:pencil-d-two-pencil-extension`, through which the new pins reach it: pinned on the
  later node, it gave the new node an edge that points forward (`scripts/blueprint-deps.py`).
  The note after the later node keeps its sentences but two: "through the statement that
  `p_v · n_w = 0` for every `w ∈ N[v]`" is now "through the clause of
  `lem:pencil-d-mutual-incidence` at `d = 3`, in the form `p_v · n_w = 0` for every `w ∈ N[v]`",
  and "use `lem:pencil-d-mutual-incidence` instead" is now "use the first statement of that
  lemma instead", as the first group now uses the lemma too.
- **Fix 5.** `normal_mem_plane_of_mem_closedNbhd` is off `lem:pencil-d-point-configuration`; its
  docstring and the header of `Grade/Realization.lean` name the new node.
