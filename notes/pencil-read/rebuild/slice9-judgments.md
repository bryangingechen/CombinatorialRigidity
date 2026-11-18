# Slice 9: the judgment columns of the node table

Input to `python3 notes/pencil-read/rebuild/slice9_node_table.py table`, which joins these rows
with the script columns and writes the table of `slice9-node-table.md`. One row per environment,
keyed by its label (an unlabelled environment by `chapter.tex:line` at HEAD `0224b71b`). Edit here,
then rerun the script; the report's table is generated.

- **twin**: the node of the other dimension. "Its case m = 1" and the like name the source that
  established it (slice 7 or 8 finding, "compiled" if a Lean witness is banked), "by statement" when
  only the two statements were compared, and "shared" for a node with no twin that both dimensions
  use (the picture, the lifting space and the partition lemmas do not depend on `d`). On a
  `pencil-d.tex` row, "absorbs X under Q1" is the same pair seen from the surviving side.
- **told**: what the new chapter does with it, beyond the citations the script lists: "argued in
  full" and "sketched" come from design doc §5.5 to §5.12 and §5.16; the rest from the citing
  sentences (`slice9_node_table.py cites`). "Not cited" means no citation; the chapter may still say
  it in its own words.
- **fate**: `keep`, `restate`, `move`, `merge`, `drop`; `Q1?a:b` is a if the PI answers Q1 yes and b
  if not, `Q12?a:b` is a only if Q1 and Q2 are both yes (the questions: the report's summary).
- Every node's statement takes the terms of design doc §5.2 in RESTRUCTURE ("attains", "standing
  hypotheses", "configuration", "main picture", "core", "conjunct"). `restate` marks a node whose
  statement needs more than that vocabulary.

## `pencil.tex`

| label | twin | told | fate | reason |
|---|---|---|---|---|
| `def:extensor-through-point` | `def:extensor-through-flat` at a one-dimensional subspace (`lem:extensor-through-flat-point`; by statement) | not cited; §1 says it in words | `Q1?merge:keep` | Q1 yes: one definition, "passes through a subspace", with the point as its case and both pins |
| `def:pencil-panel-realization` | `def:pencil-d-realization`, equivalent at d = 3 by `lem:pencil-d-agrees-three` (pinned) | §1 defines it in words | `restate` | the pinned d = 3 theorem's form, so it stays under every answer; in points and panels (§5.1), not a "per-body nonzero homogeneous point" added to a hinge-coplanar realization |
| `lem:pencil-transport-through-to-in` | – (the polarity is d = 3 only, `rem:pencil-d-point-type`) | not cited | `merge` | into `lem:pencil-self-dual` with its converse: the two halves of one proof |
| `lem:pencil-transport-in-to-through` | – | not cited | `merge` | into `lem:pencil-self-dual`, as its converse |
| `lem:pencil-self-dual` | – (no polarity of hinges for d ≥ 4) | §1 the two forms of (b); §9 "not found stated" | `keep` | the bridge between the two forms of claims (b) and (c); d = 3 under every answer |
| `lem:coplanar-hinges-concurrent` | – | §1: two lines in a plane meet | `drop` | dead pin; a classical fact, one sentence of the cycle lemma's proof |
| `lem:cycle-pencil-realization` | – | §3 the triangle and the 4-cycle | `move` | dead pin; an example off the main line (§2 finding 6): to a closing section of examples |
| `lem:cycle-coplanar-realization` | – | not cited | `drop` | dead pin, no user: the lemma above without its points |
| `lem:two-pencil-extension` | – | not cited | `merge` | dead pin; the forward half of `lem:two-pencil-extension-iff`, which survives |
| `lem:two-pencil-extension-iff` | `lem:pencil-d-two-pencil-extension` (2) at d = 3 (by statement; that node's d = 3 paragraph) | §3 rlem:cross-incidences, argued in full | `Q1?merge:keep` | main pin dead: the formal reduction at d = 3 runs in dimension d. Q1 yes: the cross-incidences become the d lemma's d = 3 reading |
| `def:pencil-rank-hypothesis` | `def:pencil-d-rank-hypothesis`, equivalent at d = 3 by `lem:pencil-d-rank-agrees-three` | not cited | `Q1?merge:keep` | Q1 yes: the d definition with the point form as its d = 3 reading (both pins); "the target ... restricted to the pencil condition" goes |
| `thm:pencil-reduction` | – (dimension-free; `thm:pencil-d-realization-theorem` applies it) | §5 rthm:reduction states the reduction; §9 names it | `restate` | "a property closed under five cases" is the formalization's induction principle (§2 finding 5): say what it reduces, case by case |
| `lem:pencil-cut-nondegeneracy` | `lem:pencil-d-cut-reposition` is its polar at d = 3 (by statement; that node's paragraph) | §5 rlem:move, argued in full | `Q1?merge:restate` | 2 of 3 pins dead; stated through a contragredient pair and pt_1(u): "a projective map moves one side so that both cross-incidences hold". Q1 yes: into the d lemma |
| `lem:pencil-contraction-deficiency` | shared (used at every D) | §2, §5 stated | `move` | the deficiency alone: to `deficiency.tex` beside `lem:contract-deficiency-conservation` (Q4); "without assuming G minimal" is history |
| `def:pencil-nondegenerate` | `def:pencil-d-nondegenerate`, equivalent at d = 3 under the polarity by `lem:pencil-d-nondegenerate-three` | §1, §7 in words | `restate` | claim (c)'s point form, kept under every answer; "pencil hub", "closed hub-neighbourhood" and "nondegeneracy-feasible" written out (§5.2) |
| `pencil.tex:686` | – | – | `drop` | pin order only |
| `def:pencil-nondeg-realization` | the last sentence of `def:pencil-d-nondegenerate` | §9 dictionary only | `merge` | into `def:pencil-nondegenerate` as its last sentence, as the d definition has it; "generic" goes (§5.1) |
| `def:pencil-distinct-realization` | `def:pencil-d-distinct-realization`, equivalent at d = 3 by `lem:pencil-d-rank-agrees-three` | §9 dictionary only | `Q1?merge:restate` | "adjacent-distinct" written out (§5.2). Q1 yes: into the d definition |
| `def:pencil-claims` | – (`cor:pencil-d-claims` states the three claims in dimension d) | §1 the theorem's pin; §9 dictionary | `drop` | "the conditioned pair" is the Lean's conjunction (§5.2 drops it); the theorem states the three claims, and `PencilClaims` stays as its pin's type |
| `fmlnote:pencil-claims` | – | – | `merge` | into the Lean note of `thm:pencil-realization-theorem` (the deficiency at d, the realizations at k = 2) |

## `main-component.tex`

| label | twin | told | fate | reason |
|---|---|---|---|---|
| `def:pencil-admissible-picture` | shared | §4 defined | `keep` | dimension-free |
| `def:pencil-lifting-space` | shared | §4 defined | `keep` | dimension-free, with `Aff(q)` |
| `lem:pencil-lifting-space-affine` | shared | §4 with its reason | `keep` | one pin dead |
| `fmlnote:pencil-lifting-space` | – | – | `merge` | into one note on the ambient sets of bodies and edge labels at the head of the rebuilt chapter (§5.2 keeps them out of the new chapter) |
| `lem:pencil-picture-local` | shared | not cited | `drop` | plumbing of the ambient body set; its 7 users lose a `\uses` edge |
| `def:pencil-configuration` | `def:pencil-d-configuration` at one height (by statement; `thm:pencil-flat-rank`'s proof says so) | not cited; §4 "lifted picture" | `Q1?merge:restate` | "configuration" is "lifted picture" (§5.2); the plane normal from chosen bodies a_v, b_v, c_v is the Lean's device. Q1 yes: into the d definition |
| `lem:pencil-selector-plane-contains-nbhd` | – | not cited | `drop` | plumbing of the chosen bodies: a sentence of `lem:pencil-condition-linear`'s proof |
| `def:pencil-lifted-rank` | `def:pencil-d-lifted-rank`, equivalent at d = 3 by `lem:pencil-d-lifted-rank-three` (pinned; slice 7 F1 derives through it) | §4 "the general lifted picture has rank r"; §9 dictionary | `Q1?merge:restate` | "the general configuration attains" (§5.2); the panel-normal reading said once (§5.17 P5). Q1 yes: into the d definition |
| `lem:pencil-config-point-join-rank` | – (d = 3 polarity; in dimension d the hinge is the complement of the join by definition) | §4, §8, §9: the two readings agree | `keep` | the bridge from the lifted points to the panel reading the Lean computes; one pin dead |
| `fmlnote:pencil-config-point-join-rank` | – | – | `merge` | into the ambient note (labels that are not edges) |
| `lem:pencil-config-distinct-realization` | `lem:pencil-d-config-realization`, read at d = 3 through `lem:pencil-d-agrees-three` and the polarity (by statement) | §4 rlem:lifting, argued in full | `Q1?merge:keep` | Q1 yes: into the d lemma, the point form its d = 3 reading (both pins) |
| `lem:pencil-condition-linear` | `lem:pencil-d-condition-linear` is it at d = 3 (by statement; that node's paragraph) | §4 rlem:lifting, argued in full | `Q1?merge:keep` | one pin dead; the d twin's five pins are all dead, so this is the live one. Q1 yes: one lemma in dimension d |
| `lem:pencil-rank-collineation` | `lem:pencil-d-rank-collineation` at k = 2 (slice 8 F15, compiled; S15) | not cited | `Q1?merge:keep` | Q1 yes: the case, as its docstring says; about 10 Lean lines |
| `lem:pencil-rank-scale-shift` | `lem:pencil-d-rank-scale-shift` at m = 1, T = t id (slice 8 F15, compiled; S15) | §4 a collineation of space | `Q1?merge:keep` | Q1 yes: the case; about 10 Lean lines |
| `def:pencil-lifting-system` | shared | not cited; §4 the linear equations in q | `keep` | dimension-free; the d proofs take one solution per height |
| `main-component.tex:636` | – | – | `merge` | pin order and the ambient set: into the ambient note |
| `lem:pencil-polynomial-section` | shared | §4, §6 (Cramer's rule) | `keep` | linear algebra for the one-witness and contraction steps |
| `def:pencil-min-lifting-picture` | shared | §9 dictionary only | `restate` | ℓ_0 and U are symbols §5.1 drops: "a picture at which dim L(q) is least" |
| `rem:pencil-lifted-main-component` | – | not cited | `drop` | the main component is never formed (§5.2); its sentence on "general" moves to the lifting definitions; 5 places cite it |
| `lem:pencil-lifted-one-witness` | `lem:pencil-d-lifted-one-witness` at m = 1 (slice 8 F9, compiled; S14) | §4 rlem:one-witness, sketched | `Q1?merge:keep` | Q1 yes: the case; about 75 Lean lines, the theorem moving after `Grade/Witness.lean` |
| `def:pencil-weighted-lifting-system` | shared | not cited | `merge` | into `def:pencil-contract-lifting-system`, its only user |
| `lem:pencil-lifted-main-picture-open` | shared | not cited | `restate` | general pictures are pictures of least dim L(q); the label and title say "main picture"; 19 users |
| `fmlnote:pencil-lifted-main-picture-open` | – | – | `keep` | a divergence: the Lean assumes two consequences of the hypotheses |
| `lem:pencil-lifted-fibre-intersection` | shared | §6, §7, §8: two open conditions meet | `keep` | general position on a linear space; 25 users |
| `thm:pencil-lifted-main-component` | – | not cited | `drop` | three lemmas bundled, each claim pinned on its own lemma; "main component" is dropped (§5.2) |
| `main-component.tex:890` | – | – | `drop` | goes with its theorem |
| `ex:pencil-theta` | – (its last paragraph is in dimension four) | §4, the fold argued (slice 6) | `keep` | the one worked example |
| `rem:pencil-maxwell-cremona` | – | §9 tells it | `move` | side material (§2 finding 6) that the new chapter's §9 already tells: there, not here |
| `def:pencil-lifting-planes` | shared | §4 defined | `keep` | dimension-free |
| `lem:pencil-lifting-planes-dim` | shared | §4 stated | `keep` | dimension-free |
| `fmlnote:pencil-lifting-planes` | – | – | `merge` | into the ambient note |
| `lem:pencil-lifting-planes-motions` | shared | §4, §9 | `keep` | the plane framework of the picture |
| `lem:pencil-lifting-space-deficiency` | shared | §4 rlem:lower-bound, argued in full | `keep` | dimension-free |
| `thm:pencil-flat-rank` | `thm:pencil-d-flat-rank` at one height, already in proof and Lean (slice 8 F6) | §4 rthm:flat-rank, argued in full by the flat split | `Q1?merge:keep` | Q1 yes: into the d theorem with no Lean change; 2 of 3 pins dead |
| `cor:pencil-flat-lifted-rank` | `cor:pencil-d-flat-lifted-rank` at m = 1 (slice 8 F7, compiled; S13) | not cited | `Q1?merge:keep` | Q1 yes: the case, about 15 Lean lines with its sibling; one pin dead |
| `cor:pencil-flat-lifted` | – (slice 8 F7: no twin) | not cited | `drop` | dead pin, no user: the case dim L(q) = 3 of `cor:pencil-flat-lifted-rank` |
| `lem:pencil-jj-rescale` | – | §4 one clause | `drop` | plumbing (a multiple of a normal gives the same panel): a clause of `lem:pencil-jj-chart`'s proof |
| `lem:pencil-jj-chart` | shared | §4 the upper bound | `restate` | "in the chart" is the formalization's: at a general picture the plane framework has the rank of KT Theorem 5.6 at d = 2 |
| `fmlnote:pencil-jj-embed-edges` | – | – | `merge` | into the ambient note (spare edge labels) |
| `lem:pencil-jj-embed-edges` | – | not cited | `drop` | plumbing of edge labels |
| `main-component.tex:1509` | – | – | `drop` | pin order only |
| `thm:pencil-jj-equality` | shared | §4 rthm:lifting-dim, the upper bound sketched | `keep` | dim L(q) = 3 + def_2(G) |
| `rem:pencil-jj-count` | – | §9 tells it | `move` | a second derivation over the reals, with no Lean: to the new chapter's §9, which already tells it |
| `cor:pencil-jj-flat` | `cor:pencil-d-jj-flat` with def_d for def_3 (by statement; Lean separate, not priced) | §4, §6 the first row | `Q1?merge:keep` | Q1 yes: the case d = 3 |
| `def:pencil-lifted-hypotheses` | shared | §4 written out in Proposition B; §9 dictionary | `restate` | "the standing hypotheses" (§5.2): simple, connected, every body of degree at least two, under its pin's name |
| `lem:pencil-lifting-restrict` | `lem:pencil-d-lifting-restrict` is built from it height by height (the reverse) | §6 | `Q1?merge:keep` | Q1 yes: one lemma for d − 2 heights; part (3) is polynomial plumbing |
| `lem:pencil-rank-congr` | shared | not cited | `drop` | plumbing: the rank reads only the bodies of G, not the orientation of an edge; 11 users lose an edge |
| `lem:pencil-cut-fibre` | shared | §6 rthm:cut-vertex | `keep` | dimension-free (`thm:pencil-d-cut` uses it) |
| `thm:pencil-lifted-cut` | `thm:pencil-d-cut` is it at d = 3 (by statement; that node's paragraph; Lean separate, not priced) | §6 rthm:cut-vertex, argued in full | `Q1?merge:keep` | Q1 yes: the case; its pin rides on the d node with a note, or takes a derivation (unpriced) |
| `lem:pencil-bridge-fibre` | shared | §6 | `keep` | dimension-free |
| `main-component.tex:1825` | – | – | `drop` | the path encoding (`pathVertex`) |
| `thm:pencil-lifted-bridge` | `thm:pencil-d-bridge` is it at d = 3 (by statement; Lean separate, not priced) | §6 | `Q1?merge:keep` | as the cut vertex |
| `lem:pencil-contract-standing-rigid` | shared | §6 | `keep` | used at every d |
| `lem:pencil-contract-standing` | shared | §6 | `keep` | used at every d |
| `def:pencil-contract-lifting-system` | shared | §6 the curve and M(t) | `keep` | absorbs the weighted lifting system |
| `lem:pencil-contract-lifting-kernel` | shared | §6 | `keep` | – |
| `lem:pencil-contract-kernel-bound` | shared | §6 (its middle term left out, slice 7 F12) | `keep` | – |
| `lem:pencil-contract-limit` | shared | §6 | `keep` | – |
| `lem:pencil-contract-degenerate-rank` | shared (the d proof applies it to the normals b') | §6 | `restate` | the one node of the contraction in panel normals (slice 7 F13): state it with every body of W at the point of r |
| `lem:pencil-contract-magnified-rank` | `lem:pencil-d-contract-magnified-rank` at one height (by statement; Lean separate, not priced) | §6 the homothety | `Q1?merge:keep` | Q1 yes: the case |
| `thm:pencil-lifted-contract-additive` | `thm:pencil-d-contract-additive` follows its proof with d − 2 heights (by statement; Lean separate, not priced) | §6 rthm:contraction, outlined | `Q1?merge:restate` | S11: connectivity and degree two follow from two-edge-connectivity at two or more bodies (Lean change unchecked). Q1 yes: the case |
| `main-component.tex:2342` | – | – | `drop` | says the Lean proves the kernel step by `lem:pencil-contract-additive-kernel`; in one order that lemma is the step's node |
| `cor:pencil-lifted-contract-rigid` | `cor:pencil-d-contract-rigid` is it at d = 3 (by statement; Lean separate, not priced) | §6 | `Q1?merge:keep` | Q1 yes: the case |
| `def:open-ear` | shared | §6 "a chain on V_1"; §9 dictionary | `restate` | "ear" is not used (§5.2): a path on V_1, which `def:pencil-lifted-chain` restricts to interior bodies of degree two |
| `lem:pencil-three-points` | shared | §6 | `keep` | – |
| `lem:pencil-ear-fibre` | shared | §6 rthm:long-chain | `keep` | – |
| `lem:pencil-join-flat` | – (d = 3 coordinates; dimension d reads joins by minors) | §9 one sentence | `keep` | keeps users under every answer (the pairing, the one- and two-body steps); loses 1 of 4 pins under Q1 if helper pins go (slice 8 F12) |
| `lem:pencil-join-independence-open` | `lem:pencil-d-join-independence-open` is it at d = 3 (by statement) | not cited | `Q1?merge:keep` | Q1 yes: its Lean goes if helper pins go (2 of 2; slice 8 F12) |
| `lem:pencil-chain-span-certificates` | `lem:pencil-d-polygons` builds such polygons over fields with four elements; these are explicit, over every field | §6 rlem:polygons, argued by hand | `Q1?drop:keep` | Q1 yes: no user left but the new chapter's (slice 7 F3), and its Lean goes if helper pins go (4 of 4); the explicit polygons can stay as prose in §6 |
| `main-component.tex:2606` | – | – | `drop` | pin order only |
| `lem:pencil-ear-hinge-span` | – (dimension d reads the hinges as complements by definition) | §9 one sentence | `keep` | `thm:pencil-lifted-open-ear-one` keeps it under every answer; one pin dead |
| `thm:pencil-lifted-cycle` | `thm:pencil-d-cycle` at m = 1 (slice 7 F1, compiled; S7) | §6 sketched | `Q1?merge:keep` | Q1 yes: the case; S7's Lean, about 960 net lines with the long and four-body steps |
| `thm:pencil-lifted-open-ear` | `thm:pencil-d-open-ear-long` at m = 1 (slice 7 F1, compiled; S7) | §6 rthm:long-chain, argued in full | `Q1?merge:keep` | as the cycle |
| `thm:pencil-lifted-closed-ear` | – | not cited | `drop` | dead pin, no user (slice 8 F16; S16): a cut vertex and a cycle |
| `rem:pencil-lifted-ear-class` | – | not cited | `drop` | a special case of the coverage, as it says |
| `def:pencil-line-pairing` | – (d = 3: two lines pair to zero exactly when they meet) | not cited | `keep` | the tetrahedron's proof keeps it under every answer (slice 7 F3) |
| `lem:pencil-line-pairing-join` | – | not cited | `keep` | as the pairing |
| `lem:pencil-tetrahedron` | – (stars-four takes its place in dimension d) | §6 | `keep` | the one- and two-body steps keep it under every answer (slice 7 F3) |
| `lem:pencil-two-stars` | `lem:pencil-d-two-stars` (1) at d = 3, with the pairing reading (by statement) | §6 the hyperplane of the two stars | `Q12?merge:keep` | Q2 yes: 2 of 3 pins lose their Lean (slice 8 F13); with Q1 too no user is left: into the d lemma |
| `lem:pencil-plane-lines` | – | not cited | `Q2?drop:keep` | the d = 3 pairing proof of the three-body step; Q2 yes: 3 of 3 pins lose their Lean (slice 8 F13) |
| `lem:pencil-bilinear` | – (dimension d: stars-three, glued ends, planes meet) | §6 | `Q2?drop:keep` | as the plane lines (2 of 2 pins); the argument can stay as prose in §6 |
| `lem:pencil-insertion` | `lem:pencil-d-insertion` runs this proof as it stands, plus the choice of x (by statement) | §6 | `Q12?merge:keep` | with Q1 and Q2 its Lean goes (slice 8 F14) |
| `def:pencil-ear-data` | `def:pencil-d-ear-data` at one height, h_a for σ_a (by statement) | §6 described | `restate` | the two-body step keeps it under every answer; "every body" is the ambient set (slice 7 F9 at d = 3 too) |
| `lem:pencil-ear-data` | `lem:pencil-d-ear-data` (1) at one height | not cited | `keep` | the two-body step keeps it under every answer |
| `lem:pencil-ear-data-picture` | part of `lem:pencil-d-ear-data` (1) | not cited | `merge` | into `lem:pencil-ear-data`, as the d lemma has it |
| `lem:pencil-ear-data-open` | `lem:pencil-d-ear-data-open` with K^4 (slice 7) | not cited | `drop` | plumbing, as its d twin (slice 7 F9) |
| `thm:pencil-lifted-open-ear-four` | `thm:pencil-d-open-ear-four` at m = 1, n = 0 (slice 7 F1, compiled; S7) | §6 sketched | `Q1?merge:keep` | as the cycle; the tetrahedron route at d = 3 goes |
| `thm:pencil-lifted-open-ear-three` | `thm:pencil-d-open-ear-three` holds at d = 3 by stars-three (slice 7 F2, slice 8 F3, compiled; S8) | §6 sketched | `Q2?merge:keep` | Q2 yes: the d step's range widens to 3 ≤ d ≤ 6 (+10 Lean lines) and the pairing proof is no longer the formal one |
| `rem:pencil-lifted-theta` | – | §6 the theta graph walked to its row | `keep` | the worked example of the table |
| `lem:pencil-flag-genericity` | – (d = 3 only: dimension d settles short chains by the count) | §6 | `keep` | d = 3 under every answer |
| `lem:pencil-one-ear-incidence` | – | §6 | `keep` | d = 3 only |
| `lem:pencil-one-ear-base` | – | §6 | `keep` | d = 3 only |
| `thm:pencil-lifted-open-ear-one` | – | §6 sketched | `keep` | d = 3 only |
| `lem:pencil-insertion-two` | – | §6 | `keep` | d = 3 only |
| `thm:pencil-lifted-open-ear-two-orbit` | – | §6 sketched (the close reads' M1) | `keep` | d = 3 only |
| `lem:deficiency-singleton-bound` | shared (every D) | §6 the identity (slice 4) | `move` | partitions of a sparse graph, the deficiency alone: to `deficiency.tex` (Q4) |
| `fmlnote:singleton-bound-split` | – | – | `move` | with its node: a divergence (the Lean splits off one part) |
| `lem:deficiency-add-body` | shared | §6 | `move` | as above (Q4) |
| `lem:deficiency-sparse` | shared | §6, §7, §8 | `move` | as above (Q4) |
| `lem:deficiency-merge-rigid` | shared | §6, §7 | `move` | as above (Q4) |
| `lem:deficiency-tight-rigid` | – | not cited | `move` | as above (Q4) |
| `lem:deficiency-additive-core` | shared | §6 | `move` | as above (Q4); "core" is no noun (§5.2) |
| `lem:deficiency-one-body-chain` | – | §6 | `move` | as above (Q4) |
| `lem:deficiency-two-body-chain` | – | §6 | `move` | as above (Q4) |
| `def:pencil-step-applies` | – (the d coverage applies the steps directly) | §6 the table, not cited | `restate` | "G reduces to P" goes (§5.2): the table of cases, "some step applies" |
| `thm:pencil-step-induction` | – | §6 | `restate` | an induction over a property P: say what it proves |
| `def:pencil-lifted-chain` | shared | not cited; §6 "a chain" | `keep` | – |
| `lem:pencil-lifted-chain-exists` | shared | §6 | `keep` | – |
| `lem:pencil-lifted-chain-standing` | shared | §6 | `keep` | – |
| `lem:pencil-lifted-cycle-reduces` | shared (the d coverage cites its proof) | not cited | `restate` | a graph fact (connected, every degree two: a cycle); "reduces" goes |
| `lem:pencil-lifted-cut-reduces` | shared (as above) | §6 | `restate` | "reduces" goes |
| `def:pencil-lifted-usable-chain` | – | §6; §9 dictionary | `merge` | into the table (`def:pencil-step-applies`): "usable chain" is dropped (§5.2) |
| `lem:pencil-lifted-chain-reduces` | – | not cited | `restate` | "reduces" goes |
| `lem:pencil-lifted-planar-rigid-reduces` | shared | §6 | `restate` | "reduces" goes |
| `lem:pencil-lifted-sparse-count` | – (`lem:pencil-d-chain-count` is the count in dimension d) | §6 | `keep` | – |
| `thm:pencil-lifted-theorem-s` | – (d = 3 only; dimension d uses `thm:pencil-d-chain-or-core`) | §6 rthm:additive-set, stated | `restate` | "core" (§5.2), and its label (slice 2's blockers) |
| `thm:pencil-lifted-coverage` | `thm:pencil-d-coverage` cites it at d = 3: the reverse, not a case (the one- and two-body steps are d = 3 only) | §4 Proposition B; §6 | `restate` | "the structural coverage": "some step always applies", and Proposition B |
| `lem:pencil-feasible-hub-conditions` | – | §1, §3, §7: the two necessary conditions | `keep` | – |
| `lem:pencil-lifted-two-hubs-obstruction` | – | §3, §7: K_{2,3} | `keep` | dead pins (2 of 2), kept as the example that motivates claim (c)'s own induction |
| `rem:pencil-lifted-flatness` | – | §7 | `keep` | no proof uses it: why K_{2,3} degenerates, and an example beyond the lemma |
| `def:pencil-two-ear-graph` | – | not cited | `drop` | plumbing: a sentence of `lem:pencil-lifted-planes-separate`'s proof |
| `fmlnote:pencil-two-ear-graph` | – | – | `drop` | goes with it |
| `lem:pencil-lifted-planes-separate` | shared (`lem:pencil-d-lift-no-rigid` uses it) | §7 | `keep` | – |
| `lem:pencil-lifted-conjunct-three` | – | §7 | `restate` | "conjunct" is coined (§5.2) |
| `lem:pencil-generic-steer` | – | §7 | `keep` | "generic" is in the label only |
| `lem:pencil-rigid-good-ear` | `lem:pencil-d-good-ear` applies it and adds (iii) to (v): not a dimension twin | §7 | `merge` | into `lem:pencil-d-good-ear`, which survives with both pins (the new chapter restates that one) |

## `pencil-d.tex`

| label | twin | told | fate | reason |
|---|---|---|---|---|
| `def:extensor-through-flat` | absorbs `def:extensor-through-point` under Q1 | not cited | `keep` | – |
| `lem:extensor-through-flat-point` | the bridge to `def:extensor-through-point` | not cited | `Q1?merge:keep` | Q1 yes: a sentence of the merged definition |
| `def:pencil-d-realization` | `def:pencil-panel-realization` at d = 3 through `lem:pencil-d-agrees-three` (both stay) | §8 defined | `keep` | one pin dead |
| `rem:pencil-d-point-type` | – | not cited | `merge` | with `rem:pencil-d-strongest`, which survives: one remark on why this definition |
| `lem:pencil-d-agrees-three` | the bridge at d = 3 | §8 | `keep` | – |
| `lem:pencil-d-point-configuration` | – | §8 | `keep` | 5 pins (principle D), one dead |
| `pencil-d.tex:250` | – | – | `merge` | into the ambient note |
| `def:pencil-d-rank-hypothesis` | absorbs `def:pencil-rank-hypothesis` under Q1 | not cited | `keep` | – |
| `def:pencil-d-distinct-realization` | absorbs `def:pencil-distinct-realization` under Q1 | not cited | `restate` | "adjacent-distinct" written out |
| `lem:pencil-d-rank-agrees-three` | the bridge at d = 3 | §1 the theorem's proof; §8 | `keep` | the pinned d = 3 theorem uses it |
| `rem:pencil-d-strongest` | – | §8 | `keep` | absorbs `rem:pencil-d-point-type` |
| `def:pencil-d-configuration` | absorbs `def:pencil-configuration` under Q1 | §4, §8 | `restate` | "configuration" is "lifted picture" |
| `def:pencil-d-affine-heights-map` | – | not cited | `merge` | notation: into `lem:pencil-d-condition-linear`, where it is used (slice 7 F9: glossed only after the definition) |
| `lem:pencil-d-config-realization` | absorbs `lem:pencil-config-distinct-realization` under Q1 | §8 | `keep` | 5 pins |
| `def:pencil-d-lifted-rank` | absorbs `def:pencil-lifted-rank` under Q1 | §8; §9 dictionary | `restate` | "attains" (§5.2) |
| `lem:pencil-d-lifted-rank-three` | the bridge at d = 3 (slice 7 F1's derivations go through it) | not cited | `keep` | – |
| `lem:pencil-d-rank-collineation` | absorbs `lem:pencil-rank-collineation` under Q1 | not cited | `keep` | – |
| `lem:pencil-d-rank-scale-shift` | absorbs `lem:pencil-rank-scale-shift` under Q1 | §8 | `keep` | – |
| `lem:pencil-d-lifted-one-witness` | absorbs `lem:pencil-lifted-one-witness` under Q1 | not cited | `keep` | its proof cites the d = 3 proof; under Q1 yes it is written out here |
| `lem:pencil-d-contract-magnified-rank` | absorbs `lem:pencil-contract-magnified-rank` under Q1 | not cited | `keep` | belongs with the contraction, not the configurations |
| `lem:pencil-d-join-independence-open` | absorbs `lem:pencil-join-independence-open` under Q1 | not cited | `keep` | – |
| `def:pencil-d-embedding` | – | not cited | `keep` | – |
| `lem:pencil-d-embedding-join` | – | not cited | `keep` | – |
| `lem:screw-embedding-rank` | – (a fact about body-hinge frameworks) | not cited | `move` | about any injective map of screw spaces: to `body-hinge.tex` or `rigidity-matrix.tex` |
| `lem:pencil-d-embed-realization` | – | not cited | `keep` | 2 of 3 pins dead |
| `lem:pencil-d-embed-config-rank` | – | §8, §9 | `keep` | – |
| `lem:pencil-d-lifted-rank-of-le` | – | §8 | `keep` | its label puts the suffix after the rank (slice 2's blockers) |
| `lem:pencil-d-lifted-rank-distinct` | – | not cited | `keep` | – |
| `lem:deficiency-planar-nonpos` | – | not cited | `move` | the deficiency alone: to `deficiency.tex` (Q4) |
| `lem:deficiency-rigid-higher` | – | not cited | `move` | as above (Q4) |
| `lem:deficiency-core-bound-d` | – | §6 | `move` | as above (Q4); "core" |
| `lem:deficiency-tight-part` | – | §6 | `move` | as above (Q4) |
| `lem:pencil-d-maximal-rigid-core` | – | §6 | `restate` | "core" and "standing hypotheses" (§5.2); theorem S uses it at d = 3 |
| `lem:pencil-d-core-positive-deficiency` | – | §6, §8 | `restate` | as above |
| `lem:pencil-d-chain-core` | – | §8 | `restate` | as above |
| `lem:pencil-d-condition-linear` | absorbs `lem:pencil-condition-linear` under Q1 | §8 | `keep` | all 5 pins dead (the formal proofs go through `lem:pencil-d-config-realization`); the lifting lemma in dimension d |
| `lem:pencil-flat-split` | – (its d = 3 case is the new chapter's argument for the flat rank) | §9 | `keep` | all 5 pins dead and no node reaches it (§5.4): the geometric argument, not the formal route |
| `thm:pencil-d-flat-rank` | absorbs `thm:pencil-flat-rank` under Q1 (already its case) | §8 | `keep` | 2 of 3 pins dead |
| `cor:pencil-d-flat-lifted-rank` | absorbs `cor:pencil-flat-lifted-rank` under Q1 | not cited | `keep` | 2 of 3 pins dead |
| `cor:pencil-d-jj-flat` | absorbs `cor:pencil-jj-flat` under Q1 | §8 | `keep` | – |
| `rem:pencil-d-flat-class` | – | §8 | `keep` | – |
| `lem:pencil-d-lifting-restrict` | absorbs `lem:pencil-lifting-restrict` under Q1 | §8 | `keep` | 5 pins, one dead |
| `thm:pencil-d-cut` | absorbs `thm:pencil-lifted-cut` under Q1 | not cited; §8 "the steps hold in dimension d" | `keep` | – |
| `thm:pencil-d-bridge` | absorbs `thm:pencil-lifted-bridge` under Q1 | §8 | `keep` | – |
| `lem:pencil-contract-additive-kernel` | shared (one height) | not cited; §6 argues it | `keep` | the contraction's kernel step as a node (the d = 3 proof has it inline) |
| `thm:pencil-d-contract-additive` | absorbs `thm:pencil-lifted-contract-additive` under Q1 | §8 | `restate` | S11's redundancy, by statement (the d pin unchecked) |
| `cor:pencil-d-contract-rigid` | absorbs `cor:pencil-lifted-contract-rigid` under Q1 | not cited | `keep` | – |
| `lem:pencil-d-chain-count` | – (at d = 3, the count of `lem:pencil-lifted-sparse-count` (2)) | §8 | `keep` | – |
| `pencil-d.tex:2270` | – | – | `keep` | a divergence (the Lean counts without segments) |
| `thm:pencil-d-chain-or-core` | – | §8 | `restate` | "core" |
| `lem:pencil-d-two-stars` | absorbs `lem:pencil-two-stars` under Q1 and Q2 | §8 | `restate` | S9: the first sentences of (2) and (3), and the pairing paragraph, are used by no proof and their pins are dead (slice 7 F4); 7 pins |
| `pencil-d.tex:2548` | – | – | `keep` | a divergence (a linear section, not a basis) |
| `lem:pencil-d-insertion` | absorbs `lem:pencil-insertion` under Q1 and Q2 | not cited | `keep` | – |
| `lem:pencil-d-kernel-curve` | – | not cited | `keep` | self-contained, no source cited (slice 7) |
| `lem:pencil-d-stars-four` | replaces the tetrahedron condition at d = 3 (slice 7) | §8 | `keep` | – |
| `lem:pencil-d-stars-three` | holds at d = 3 with no condition (slice 7 F2) | §8 | `keep` | – |
| `def:pencil-d-ear-data` | – (the d = 3 ear data stay for the two-body step) | not cited | `restate` | formalization language: "every body", σ_a glossed late, heights vanishing "at every other body" (slice 7 F9) |
| `lem:pencil-d-ear-data` | – | not cited | `restate` | 9 pins (principle D); (3) is plumbing, for a formalization note (slice 7 F9) |
| `pencil-d.tex:2980` | – | – | `keep` | a divergence in (3)'s proof |
| `lem:pencil-d-ear-data-open` | – | not cited | `drop` | plumbing: the rank's semicontinuity along a parametrization (slice 7 F9) |
| `thm:pencil-d-open-ear-four` | absorbs `thm:pencil-lifted-open-ear-four` under Q1 (its m = 1, n = 0 case) | §8 | `restate` | after a new node for the step both chain theorems share (slice 7 F7): "the step, with stars-four" |
| `pencil-d.tex:3184` | – | – | `merge` | into that new node, which it describes |
| `lem:pencil-d-glued-ends` | – | §8 | `keep` | its statement's forward edge to planes-meet: a definition of the differences before both (slice 7 F6) |
| `pencil-d.tex:3311` | – | – | `keep` | a divergence |
| `lem:pencil-d-planes-meet` | – | §8 | `keep` | S12: keep the equality |
| `pencil-d.tex:3406` | – | – | `keep` | a divergence |
| `thm:pencil-d-open-ear-three` | absorbs `thm:pencil-lifted-open-ear-three` under Q2 (slice 7 F2, slice 8 F3) | §8 | `restate` | its proof cites the four-body proof for the shared step (slice 7 F7); Q2 yes: also its range, 3 ≤ d ≤ 6 (+10 Lean lines) |
| `lem:pencil-d-polygon-normal` | – (at d = 3 the hexagon needs no change of coordinates) | not cited | `keep` | after the insertion, as it is used only at the end (slice 7) |
| `pencil-d.tex:3648` | – | – | `keep` | a divergence |
| `lem:pencil-d-polygon-star` | – | not cited | `keep` | – |
| `lem:pencil-d-polygon-insert` | – | not cited | `keep` | – |
| `lem:pencil-d-polygons` | absorbs `lem:pencil-chain-span-certificates` under Q1 | §8 | `keep` | – |
| `pencil-d.tex:3800` | – | – | `keep` | a divergence |
| `lem:pencil-d-polygon-collapse` | – (at d = 3, the placements in the cycle's and the long chain's proofs) | not cited | `restate` | S10: the edges' distinctness follows from the independence and its pin is dead; 7 pins; the map π_m is the formalization's |
| `thm:pencil-d-cycle` | absorbs `thm:pencil-lifted-cycle` under Q1 (m = 1) | §8 | `keep` | – |
| `pencil-d.tex:3962` | – | – | `keep` | a divergence |
| `thm:pencil-d-open-ear-long` | absorbs `thm:pencil-lifted-open-ear` under Q1 (m = 1) | §8 | `keep` | – |
| `thm:pencil-d-coverage` | uses `thm:pencil-lifted-coverage` at d = 3 | §8 | `keep` | – |
| `lem:pencil-d-distinct-statement` | – | §8, §9 | `keep` | claim (b)'s formal route at d = 3 too |
| `lem:pencil-d-two-pencil-extension` | absorbs `lem:two-pencil-extension-iff` under Q1 | §8, §9 | `keep` | 6 pins, 2 dead |
| `pencil-d.tex:4400` | – | – | `drop` | says only that the Lean is more general |
| `lem:pencil-d-projective-transport` | – | not cited | `keep` | – |
| `lem:pencil-d-cut-reposition` | absorbs `lem:pencil-cut-nondegeneracy` under Q1 (its polar) | §8, §9 | `keep` | – |
| `lem:pencil-d-loop-case` | – | §9 | `keep` | – |
| `lem:pencil-d-base-case` | – | §9 | `keep` | – |
| `pencil-d.tex:4566` | – | – | `keep` | a divergence |
| `lem:pencil-d-cut-case` | – | §8, §9 | `keep` | – |
| `lem:pencil-d-nonsimple-case` | – | §9 | `keep` | – |
| `thm:pencil-d-realization-theorem` | – (at d = 3, claims (a) and (b) through `lem:pencil-d-rank-agrees-three`) | §8, §9 | `keep` | – |
| `def:pencil-d-nondegenerate` | – | §8 | `restate` | its last sentence's "generic pencil realization" (§5.1) |
| `lem:pencil-d-nondegenerate-three` | the bridge at d = 3 | §1 the theorem's proof; §8 | `keep` | – |
| `lem:pencil-d-nondegenerate-maps` | – | not cited | `keep` | – |
| `lem:pencil-d-nondegenerate-feasible` | – | §8 | `keep` | – |
| `lem:pencil-d-steer` | – (a parametrization in K^4, d = 3) | §7 | `keep` | 13 pins (principle D): list them in a formalization note |
| `pencil-d.tex:5260` | – | – | `drop` | a free parameter the Lean carries |
| `def:pencil-d-lift` | – | §8 | `keep` | – |
| `lem:pencil-d-lift-realization` | – | §8 | `restate` | S16: the transport half of (3) has dead pins (slice 8 F16): keep as exposition, or drop with its sentences |
| `def:pencil-d-nondeg-lift-rank` | – | §8, §9 | `restate` | "the general lift attains" |
| `lem:pencil-d-lift-one-witness` | – | §8 | `keep` | – |
| `lem:pencil-d-lift-transfer` | – | §7, §8 | `keep` | – |
| `pencil-d.tex:5616` | – | – | `keep` | a divergence |
| `lem:pencil-d-lift-small` | – | §7, §8 | `keep` | – |
| `pencil-d.tex:5712` | – | – | `keep` | a divergence |
| `lem:pencil-d-lift-cut-edge` | – | §7, §8 | `keep` | – |
| `lem:pencil-d-lift-pendant` | – | §7, §8 | `keep` | – |
| `lem:pencil-d-lift-pendant-triangle` | – | §7, §8 | `keep` | – |
| `pencil-d.tex:6030` | – | – | `keep` | a divergence |
| `lem:pencil-d-lift-no-rigid` | – | §7, §8 | `keep` | 7 pins |
| `lem:pencil-d-good-ear` | absorbs `lem:pencil-rigid-good-ear` | §7 rlem:good-ear | `keep` | – |
| `pencil-d.tex:6256` | – | – | `keep` | a divergence |
| `lem:pencil-d-lift-ear` | – | §7, §8 | `keep` | – |
| `lem:pencil-d-ear-extend` | – | not cited | `keep` | – |
| `lem:pencil-d-ear-free` | – | §7, §8 | `keep` | – |
| `thm:pencil-d-generic` | – | §7 rthm:nondegenerate; §8, §9 | `restate` | "the generic conjunct" is claim (c) (§5.2) |
| `pencil-d.tex:6686` | – | §7 follows this route; §9 "the remark after" | `keep` | the route of the new chapter's §7 at d = 3 (S3) |
| `cor:pencil-d-claims` | – (at d = 3, the three claims through the two bridges) | §1 the theorem; §8 rthm:every-dimension | `restate` | "the conditioned pair" (§5.2) |
