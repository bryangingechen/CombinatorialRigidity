# Slice 8: the S2 check, the seven duplication leads and slice 7's two

Phase 45b (GROUNDWORK), package C, read-only. Written for the PI, who scopes RESTRUCTURE from it.
Read at HEAD `237b4d4e`. No chapter and no file under `CombinatorialRigidity/` is changed.

How sure, in each finding: **compiled** (a Lean file checked with `lake lean`, banked beside this
report), **read and checked against the Lean** (the declarations' bodies opened, not their
docstrings), **read**, **unchecked**. Line counts of declarations are spans with their docstrings,
measured by `slice8_lean_graph.py` (below); "net" figures subtract the derivation that would replace
a proof, measured on the witnesses.

**Witnesses and scripts** (all in `notes/pencil-read/rebuild/`; each `.lean` file's header gives
the HEAD and the command; every one gives 0 errors under `lake lean`):

- `slice7-witness.lean`, `slice7-three-at-one.lean`: slice 7's two spikes, banked unchanged (1 and
  0 warnings; the warning is one long line).
- `slice8-witness.lean`: leads 1, 3, 5 and the two leads found in passing (0 warnings).
- `slice8-three-from-one.lean`: `Grade/ShortThree.lean` edited in place to `1 ≤ m ≤ 4`, then the
  `d = 3` step derived from it (0 warnings).
- `slice8-planes-meet-le.lean`: planes-meet with `≤` in place of `=` (0 warnings).
- `slice8_lean_graph.py`: a source scan, no build. `decls` lists a file's declarations and their
  users in other files; `users` counts a name's uses; `imports` walks the import graph; `labels`
  finds the blueprint node that pins a name; `dead` computes what a deletion takes with it (the
  declarations whose every use is inside the deleted set, to a fixed point; `--keep-pinned` keeps
  every declaration a blueprint `\lean{...}` pins). A use qualified by another declaration's
  namespace (`HasLiftedRankGrade.of_cycle` is no use of `HasLiftedRank.of_cycle`) is not counted;
  any other shared name only overcounts uses, so the script does not call a used declaration dead.
  Its results were spot-checked by `grep`. Dead pins were checked with
  `scripts/blueprint-deps.py --label`.

## Findings

### The S2 check (§5.17 item 4)

1. **The range `4 ≤ d ≤ 6` costs nothing in the three lemmas, in the prose or in the Lean.**
   **Read and checked against the Lean.**
   - *Stars-three* (`lem:pencil-d-stars-three`, `exists_mvPolynomial_starsThree`). The dimension
     enters once: the hypothesis `d + κ ≤ 6` (Lean `hdκ : k + κ ≤ 5`, `d = k + 1`) is used in the
     proof's last line, against `6 − κ + 2 ≤ d + 1` (`StarsThree.lean:228`, one `omega`). At
     `d = 4` it reads `κ ≤ 2`: the same hypothesis, the same proof. Saved: 0 sentences, 0 lines.
     The source's `d ≥ 4`, `κ ≤ 1` and independent `p_a, p_b` are already dropped (Cleanup42 R-13).
   - *Glued-ends* (`lem:pencil-d-glued-ends`, `Graph.exists_mvPolynomial_gluedEnds`). The
     statement asks nothing of `d`: the number of heights is quantified in the conclusion
     (`∀ m z`), and `d` enters only through `⋀²π : ⋀²K^{d+1} → K³` in the last paragraph, which
     is uniform. Saved: 0, 0.
   - *Planes-meet* (`lem:pencil-d-planes-meet`, `Graph.exists_mvPolynomial_planesMeet`). `d`
     enters as `min(d − 2, r)`; at `d = 4` this is `min(2, r)`, with the same proof (choose that
     many independent rows, then a minor). Saved: 0, 0.
   - *The step* (`thm:pencil-d-open-ear-three`, `Graph.HasLiftedRankGrade.of_openEar_three`).
     The range is two hypotheses, `hm : 2 ≤ m` (passed to the third condition, where it gives
     `2d − 1 ≥ 7`) and `hm4 : m ≤ 4` (one `omega`, `ShortThree.lean:223`). At `d = 4` they become
     `m = 2`; no line goes. In the prose the range is three clauses ("`2d − 1 ≥ 7`, as `d ≥ 4`";
     "`κ` is 1 at `d = 4` and 0 at `d = 5, 6`"; the closing remark from `d = 7` on), each of which
     a `d = 4` statement keeps in another form.

   So slice 2's check of the theorem holds for the three lemmas too. **Recommendation: keep the
   range**, as the PI expects; a `d = 4` statement would save no sentence and no line.

2. **Slice 7's finding 11 at `d = 4` changes which case needs glued-ends, not its length.**
   **Read.** At `d = 4` stars-three asks `κ ≤ 2`, and planes-meet gives `κ = 3 − min(2, r) ≤ 2`
   as soon as `r ≥ 1`; so glued-ends is needed only at `r = 0` (and its `r ≤ 2` serves `d = 6`,
   where stars-three needs `κ = 0`, so `r = 3`). Glued-ends at `r = 0` has the same proof: the
   merged deficiency, the glued graph and the split of a disconnected part are all still used
   (the split gives `r ≥ 3`, against `r = 0` as against `r ≤ 2`). A shorter argument for
   `dim ρ = 0` at `r = 0` was looked for and not found (a best partition of `G` alone does not put
   `a` and `b` in one part); whether one exists is *unchecked*.

3. **Finding 2 widens the range instead: the step holds for `3 ≤ d ≤ 6`, at a cost of ten Lean
   lines.** **Compiled** (`slice8-three-from-one.lean`). `Grade/ShortThree.lean` edited in place:
   the first alternative of the third condition carries `2 ≤ m` (it is used only there), the theorem
   asks `1 ≤ m`, and at `m = 1` the condition is the second alternative, since `κ ≤ dim Π_a = 3`
   gives `m + 1 + κ ≤ 5`. Net +10 lines (a seven-line branch, the moved hypothesis, one wrapped
   line). The `d = 3` statement of `thm:pencil-lifted-open-ear-three` then follows in four lines
   through `Graph.hasLiftedRankGrade_one_iff`. Slice 7's spike proved the same with a separate copy
   of the condition's stars-three branch (about 50 lines); the in-place edit is the cheaper form. In
   the prose it is one sentence ("at `d = 3` two three-dimensional subspaces of `K⁴` meet in
   dimension at least two, so `d + κ ≤ 6` and stars-three gives the condition for every `ρ`, with no
   split on `r`"). The merge it allows is S8 (finding 13).

4. **What does shorten in the three lemmas is not the range: planes-meet's equality is used only
   as an inequality.** **Compiled** (`slice8-planes-meet-le.lean`). The step needs
   `dim(Π_a ∩ Π_b) ≤ 3 − min(d − 2, r)` (at `r = 3`, `m + 1 + κ ≤ 5`; checked in the same file).
   Stated with `≤`, the proof drops its upper bound on the rank of `L(z)` (`hup`, `hle`, 14 lines)
   and the lemma that feeds it, `exists_mem_liftingPlanes_of_mem_liftingSpace` (30 lines, no other
   user), and the hypothesis `a ≠ b` goes unused: about 44 lines and one hypothesis. In the prose,
   two sentences go ("A family of lifting planes of `G` restricts to one of `G[V₁]`, so `E` lies
   in the space of differences of `G[V₁]`" and "So `L(z)` has rank at most `min(d − 2, r)` at
   every `z`"). **Recommendation: keep the equality**; it is the natural statement ("meet in
   dimension exactly"), and the PI's view that the more general form may stay applies. Listed so
   the PI sees the price.

### The seven leads of `notes/pencil-scenes/simplify-ii.md`

The leads were written on 2026-11-11, before Phase 44 and before 45b's renames. Names and places
as they are now (renames: design doc §8.2, and Phase 44 slice 7 for the lift space):

| In the lead | Now |
|---|---|
| `Graph.x0Attains_of_exists`, `Graph.x0AttainsGrade_of_exists` | `Graph.hasLiftedRank_of_exists` (`MainComponent/Carrier.lean:844`), `Graph.hasLiftedRankGrade_of_exists` (`Grade/Witness.lean:78`) |
| the one-witness lemma for `LiftAttains` | `hasNondegLiftRank_of_least` (`Grade/LiftWitness.lean:337`), for `HasNondegLiftRank` |
| `Graph.x0AttainsGrade_one_iff` | `Graph.hasLiftedRankGrade_one_iff` (`Grade/Carrier.lean:392`) |
| `liftSpace`, `liftSpaceTilde`, `liftSmul_mem_liftSpace_iff`, `liftTransport_mem_liftSpace_iff` | `baseLiftSpace`, `baseLiftSpaceTilde`, `liftSmul_mem_baseLiftSpace_iff`, `liftTransport_mem_baseLiftSpace_iff` (Phase 44 slice 7) |
| `MainComponent/Flat.lean` 627–713 (the four corollaries) | `MainComponent/FlatRank.lean` 76–162 (Phase 44 slice 3b) |
| `Grade/Flat.lean` 84–171 | `Grade/Flat.lean` 88–162 |
| `Graph.liftingMatrix` (`Carrier.lean:520`), `Graph.liftingPlanesZeroMatrix` (`GluedEnds.lean:139`) | `Carrier.lean:525`, `GluedEnds.lean:277` |
| the flat motion count (`Graph.finrank_infinitesimalMotions_pointJoinFramework_flat`, `Graph.linkConstants`) | deleted (Phase 44 slice 3b, `fbfc375f`) |

5. **Lead 1, `planarProj`, `flatPiForm`, `flatPi` against `gradePlanarProj`, `gradePiForm`,
   `gradePi`: verified, the same maps at one height.** **Compiled.** `planarProj = gradePlanarProj
   (m := 1)` and `flatPiForm = gradePiForm (m := 1)` (by `ext` and `fin_cases`), and `flatPi =
   gradePi (m := 1) ∘ ScrewSpace.equivExteriorPower K 2`: the `d = 3` side lives on the carrier
   `ScrewSpace K 2`, the grade side on `⋀²`. There is a third copy: `gradePlanarProj` is already
   `pictureProj m K` (`Grade/Configuration.lean:42`). A merge would delete `planarProj` and
   `flatPiForm` (8 lines). It costs more than it saves: `MainComponent/Flat` would import
   `Grade/Configuration` (no cycle), `gradePiForm` and `gradePi` would move out of
   `Grade/GluedEnds.lean` (which imports `MainComponent/Flat` through `PlanesMeet`), and the 53
   occurrences of `planarProj` (`Flat` 28, `Lines` 25) would sit on `Fin (1 + 1 + 2)`, with friction
   *unchecked*. `flatSigma` and `flatScrewEquiv` (the splitting `⋀²K⁴ = W′ ⊕ W_Π`) have no twin.
   **Recommendation: no merge;** a docstring line on each `d = 3` map naming its twin.

6. **Lead 2, the flat motion count: verified, and already acted on.** **Read and checked against
   the Lean.** Phase 44 slice 3b (`fbfc375f`) deleted the count and its three helpers;
   `Graph.finrank_span_rigidityRows_ofNormals_flat` (`MainComponent/FlatRank.lean:57`) is now
   `…_flat_grade (m := 1)` with a carrier rewrite, and the import order was turned
   (`FlatRank` sits between `Grade/Flat` and `Bridge`). Nothing remains.

7. **Lead 3, the four flat corollaries: verified; two shorten, by about 15 lines.** **Compiled**
   for those two. `Graph.finrank_liftingSpace_eq_three_add_deficiency_three_iff` is
   `Graph.finrank_liftingSpace_eq_three_add_deficiency_iff (n := 3)` (a statement about `L(q)`
   and the deficiency only), and `Graph.hasLiftedRank_of_finrank_liftingSpace_le` is
   `Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le (m := 1)` through
   `hasLiftedRankGrade_one_iff`: one-line proofs in place of 3 and 13 lines. `…_flat_le` and
   `…_flat_eq_iff` are also the `m = 1` cases (**read**), but a derivation needs the carrier
   rewrite that `…_flat` already carries (eight lines), so their three-line proofs are already
   shorter. `Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three` has no twin. No import changes
   (`FlatRank` imports `Grade/Flat`), no caller changes (`Bridge` calls by name). Blueprint: the
   proof of `cor:pencil-flat-lifted-rank` would cite `cor:pencil-d-flat-lifted-rank`, as
   `thm:pencil-flat-rank` already cites `thm:pencil-d-flat-rank`. **Recommendation: do it with
   S7 if RESTRUCTURE tells `d = 3` results as cases;** alone it is not worth a commit.

8. **Lead 4, three polynomial matrices of scene systems: partly verified, mostly refuted.** **Read
   and checked against the Lean.** The "least dimension is open" lemma is not tripled: all use one
   lemma, `Matrix.exists_mvPolynomial_section_mulVec_eq_zero`
   (`CombinatorialRigidity/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean`, 11 uses in 8 files). Of
   the matrices, `Graph.liftingMatrix` (heights and affine coefficients over the picture, with rows
   that zero both off `V(G)`) and `liftMatrixPoly` (heights and forms on `K⁴` over the normals of a
   realization, no support rows) are the same scene system at points of `K³` and of `K⁴`, which is
   `simplify-ii.md`'s "one definition, not one theorem". `liftingPlanesZeroMatrix` is a different
   system: forms only, with a row per link end and the rows of `h_b − h_a` (the eliminated form
   `F(q)`). Glued-ends bounds its kernel at a picture shown admissible only for the glued graph,
   where `Graph.finrank_ker_liftingMatrix`, which asks `G.IsAdmissiblePicture q`, would not compare
   it with `L(q)`. There is a fourth, `Graph.weightedLiftingMatrix` (`Carrier.lean:743`, the
   contraction's `M(t)`). Each proves its own kernel lemma (about 107, 31, 70 and 57 lines). A
   common scene matrix over `Fin n` could share one kernel lemma between the first two, against a
   general definition and adapters; `simplify-ii.md` estimated the common layer at 200–300 lines of
   net growth (*unchecked*). **Recommendation: no merge.**

9. **Lead 5, one argument three times: verified for two, refuted for the third.** **Compiled**
   for the pair. `Graph.hasLiftedRank_of_exists` is `Graph.hasLiftedRankGrade_of_exists (m := 1)`:
   an eight-line derivation (`mem_liftingSpaceGrade` for the height,
   `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_pencilConfigPointGrade_one` for the
   rank, `hasLiftedRankGrade_one_iff`) replaces a 63-line proof, about 75 lines with the
   docstring. The cost: the theorem leaves `MainComponent/Carrier.lean` for `Grade/Witness.lean`
   (or after it), and `MainComponent/Chain`, `Cut`, `Ear` and `Short` gain an import of
   `Grade/Witness` (no cycle; `ContractAdditive`, `FlatRank` and `Orbit` import it already); the
   nine call sites keep the name. Blueprint: `lem:pencil-lifted-one-witness`'s proof becomes
   `lem:pencil-d-lifted-one-witness` at one height, a forward edge like `thm:pencil-flat-rank`'s.
   The third, `hasNondegLiftRank_of_least` (166 lines), is the same technique on another
   parameter space (the normals of a realization in 3-space, `liftMatrixPoly`, and a
   homogenization in each body); it is no special case, and the steps it shares are already
   lemmas (the section above, `PanelHingeFramework.exists_rankPolynomial_of_le_finrank_linking`).
   **Recommendation: merge the pair with S7**, under the same policy.

10. **Lead 6, `pointJoinFramework` against `joinMotions`: refuted as a duplication.** **Read and
    checked against the Lean.** `pointJoinFramework` (`MainComponent/Configuration.lean:200`) is
    a body-hinge framework at grade 2 whose 16 uses are all in its own file: the rank of a
    configuration through the polarity
    (`ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework`) and the `d = 3` collineation
    lemma. Its motions are never taken. `joinMotions` (`Grade/Short.lean:478`) is a submodule of
    `α → ⋀²`, the motions themselves, used only for the relative screws `ρ` (`Grade/Short`,
    `GluedEnds`, `ShortThree`), and tied to the hinge framework by
    `map_relScrews_ofNormals_eq_joinRelScrews`. Through `complementScrew` the one is the motion
    space of the other at every grade, but no proof uses one where the other would serve.
    **Recommendation: nothing to merge.**

11. **Lead 7, `liftSmul` and `liftTransport` against the configuration lemmas: refuted.** **Read
    and checked against the Lean.** The two act on the lift space (pairs `(ζ, φ)`, forms on the
    planes `Π⁰_v`), with membership lemmas that have no counterpart for `L(q)`. Their rank halves
    already reuse the configuration side: `finrank_liftNormal_transport` is the collineation
    lemma `…_linearEquiv_grade` applied (two lines), and `finrank_span_rigidityRows_ofNormals_smul`
    is `span_rigidityRows_eq_of_supportExtensor_proportional`. The scale-and-shift lemmas move the
    heights, a different map. **Recommendation: nothing to merge.** See finding 16 for two dead
    pins found here.

### Slice 7's two leads, priced

12. **S7: the `d = 3` cycle, long-chain and four-body steps as the `m = 1` cases (slice 7,
    finding 1).** **Compiled** (`slice7-witness.lean`). The merge keeps the three pinned names
    (`Graph.HasLiftedRank.of_cycle`, `.of_openEar`, `.of_openEar_four`) as derivations of about
    20 lines each, in the grade files, and deletes their proofs and what only they use. Measured:
    with every pinned declaration kept, 13 declarations, 1020 lines (net about 960); if the pins
    of `d = 3` helper nodes may go too, 29 declarations, 1329 lines (net about 1270), and three
    nodes lose their Lean: `lem:pencil-chain-span-certificates` (4 of 4 pins),
    `lem:pencil-join-independence-open` (2 of 2) and `lem:pencil-join-flat` (1 of 4). Call sites:
    `MainComponent/Coverage.lean` (three calls, names unchanged), and
    `Graph.HasLiftedRank.of_closedEar`, which calls `of_cycle` and so moves after the derivation
    (it is a dead pin, finding 16). Imports: `MainComponent/Coverage` imports `Grade/Chain` and
    `Grade/Short`; neither reaches `Coverage` (import walk). What it loses: the explicit integer
    polygons of the certificates, valid over every field (the grade polygons need four field
    elements; every theorem asks `K` infinite, so nothing formal is lost), and the tetrahedron
    route of the four-body step at `d = 3` (`lem:pencil-tetrahedron` keeps other users). Blockers:
    none found. **Recommendation: merge, in RESTRUCTURE, if the PI accepts the policy that a
    `d = 3` step proved in every dimension is stated as its case.**

13. **S8: the three-body step at `d = 3` by stars-three (slice 7, finding 2).** **Compiled**
    (`slice7-three-at-one.lean`, and in place `slice8-three-from-one.lean`, finding 3). Cost: +10
    lines in `Grade/ShortThree.lean`, the statement's range `3 ≤ d ≤ 6`, one sentence of prose.
    Measured, alone: with pins kept, 8 declarations, 350 lines (net about 320); with helper pins
    going, 18 declarations, 495 lines, and `lem:pencil-bilinear` (2 of 2 pins),
    `lem:pencil-plane-lines` (3 of 3) and `lem:pencil-two-stars` (2 of 3) lose their Lean. Call
    sites: one in `MainComponent/Coverage.lean`; imports: `Coverage` imports `Grade/ShortThree`
    (no cycle). What it loses: the `d = 3` proof by the pairing of lines (two lines pair to zero
    exactly when they meet), the more geometric proof, as formalized Lean. The new chapter's
    section 6 can keep it as prose, but not as a green node without its pins. **Recommendation:
    the PI's call** (the geometric proof's place is the exposition's question); if the `d = 3`
    proof stays in the chapter, keep its Lean.

14. **S7 and S8 together delete more than their sum**, because the factoring they share at
    `d = 3` goes with both: `Graph.exists_earBase_splitOff` (196 lines) and
    `Graph.HasLiftedRank.of_openEar_splitOff` (202). Measured: with pins kept, 28 declarations,
    1838 lines (net about 1750 after four derivations and the ten-line edit); with helper pins
    going, 57 declarations, 2361 lines (net about 2270), and also `lem:pencil-insertion` (1 of 1)
    and `lem:pencil-ear-data-open` (1 of 2) lose their Lean. `MainComponent/Short.lean` would keep
    only `induce_splitOff_ear` (29 lines; used by `Grade/Short`, `ShortThree`, `Orbit`),
    `MainComponent/Chain.lean` only `closedNbhd_cycle_subset` (used by `Grade/Chain`) and the
    dead `of_closedEar`, and most of `Lines.lean`'s pairing machinery goes. Which files remain is
    RESTRUCTURE's. This is the largest simplification the inventory found.

### Found in passing

15. **The `d = 3` collineation and scale-and-shift lemmas are cases of those in every dimension.**
    **Compiled** (`slice8-witness.lean`).
    `PanelHingeFramework.finrank_span_rigidityRows_ofNormals_linearEquiv`
    (`lem:pencil-rank-collineation`) is `…_linearEquiv_grade (k := 2)` as a single term (its
    docstring says as much); its 10-line proof through `pointJoinFramework` goes, and
    `MainComponent/Configuration` imports `Grade/Collineation` (no cycle; that file's closure is 60
    modules). `Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts`
    (`lem:pencil-rank-scale-shift`) is `…_heights_linearEquiv_add_affineLifts (m := 1)` with
    `T = t · id`: a 10-line derivation for a 21-line proof; it would sit after
    `Grade/Carrier.lean`, which its one caller (`MainComponent/ContractAdditive`) already imports.
    About 10 lines each. Neither is among the leads.

16. **Three dead pins.** **Checked with `blueprint-deps.py --label`.**
    `Graph.HasLiftedRank.of_closedEar` (`thm:pencil-lifted-closed-ear`, 109 lines) has no caller
    and its node no user. `liftTransport_mem_baseLiftSpace_iff` and `finrank_liftNormal_transport`,
    the transport half of `lem:pencil-d-lift-realization` (3), are outside every main result's
    closure; with them go `liftTransport`, `liftAut` and `liftAut_liftVec` (no other user, by the
    script; about 55 lines with the two). For RESTRUCTURE: keep as exposition, or drop with their
    sentences.

## The list for the PI

"Net" is Lean lines; "pins kept" keeps every pinned declaration, "pins go" lets the pins of the
`d = 3` helper nodes go with their users.

| Lead | Verdict | Special case of | Net lines | Cost | Blockers | Recommendation |
|---|---|---|---|---|---|---|
| 1. `planarProj`, `flatPiForm`, `flatPi` | verified (compiled) | `gradePlanarProj`, `gradePiForm`, `gradePi` at `m = 1` | about 8 | `Flat` imports `Grade/Configuration`; `gradePi` moves out of `GluedEnds`; 53 uses on `Fin (1+1+2)` | none; friction unchecked | no merge; docstrings name the twin |
| 2. flat motion count | verified | the every-dimension flat rank at `m = 1` | done (`fbfc375f`) | — | — | nothing left |
| 3. the four flat corollaries | verified (2 compiled, 2 read) | `Grade/Flat`'s at `m = 1`, `n = 3` | about 15 | none | none | with S7, if adopted |
| 4. scene matrices | partly; openness already shared | `liftingMatrix` and `liftMatrixPoly` one system; the others not | negative (estimate) | a general scene matrix and adapters | — | no merge |
| 5. one-witness lemmas | verified for 2 (compiled), refuted for the lift one | `hasLiftedRankGrade_of_exists` at `m = 1` | about 75 | moves to `Grade/Witness`; 4 files gain an import; forward edge | none | with S7 |
| 6. `pointJoinFramework` / `joinMotions` | refuted | — (different uses) | 0 | — | — | nothing |
| 7. `liftSmul`, `liftTransport` | refuted | — (rank halves already reuse) | 0 | — | — | nothing; two dead pins (16) |
| S7. cycle, long, four at `d = 3` | verified (compiled) | the grade steps at `m = 1` | about 960 (pins kept) / 1270 (pins go) | `Coverage` imports 2 grade files; `of_closedEar` moves; 3 nodes lose Lean if pins go | none | merge, if the PI adopts the policy |
| S8. three at `d = 3` | verified (compiled, in place) | the grade step at `m = 1`, range `3 ≤ d ≤ 6` | about 320 / 465; with S7, 1750 / 2270 together | +10 lines in `ShortThree`; one sentence; 3 nodes lose Lean if pins go | the PI: the geometric proof's place | the PI's call |
| S2. range `4 ≤ d ≤ 6` | checked: costs nothing | — | 0 | — | — | keep (widen to `3 ≤ d ≤ 6` with S8) |
| Planes-meet `=` (finding 4) | compiled | the `≤` the step uses | about 44, one hypothesis | two sentences | — | keep the equality |
| Collineation, scale-shift (15) | compiled | the grade lemmas at `k = 2`, `m = 1` | about 10 each | 1 import; 1 lemma moves | none | with S7 |
| Dead pins (16) | checked | — | 109 + about 55 | node text | — | RESTRUCTURE's |
