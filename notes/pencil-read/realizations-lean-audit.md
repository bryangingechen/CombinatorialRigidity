# The statements of `pencil-realizations.tex` against their Lean pins (a read-only recon, Opus, at `db7746ce`, 2026-12-03)

**Verdict: item 5's chapter is faithful to its Lean at the statement level.** 15 of the 17 pinned nodes say exactly what their pins state, or a little less where the Lean is more general. One node and two formalization notes need a text fix, and one pin was lost in a merge that neither the commit message nor S22 reports. No pin fails the honesty gate. The tree is untouched (HEAD db7746ce, `git status` clean); the one scratch file I compiled is deleted.

## Per node, in chapter order

Definitions were read from their bodies, theorems from their signatures.

1. **`def:extensor-through-flat`.** `ExtensorThroughSubspace` is "C is the extensor of k vectors whose span contains A". `ExtensorThroughPoint` is the same with a vector q. The `_span_singleton_iff` lemma makes passing through q the same as passing through its span. **Faithful.**
2. **`def:pencil-d-realization`.** `HasPencilPlaneRealization` asks for a hinge-coplanar panel realization, Π_v three-dimensional and containing the normal at each body of G, and every link's hinge passing through Π^⊥ of both ends. **Faithful.**
   - The "can also be read at d = 2" commentary is exactly `exists_hasPencilPlaneRealization_one_iff`: at grade 1, having such a realization for some subspaces is the same as being hinge-coplanar.
3. **`def:pencil-panel-realization`.** `HasPencilPanelRealization` requires a nonzero point at every body, the incidence p_v·n_v = 0 at every body, and hinges through both ends' points. **Faithful.**
   - The note is correct. The Lean definition is stated at any grade, and a scan of every signature found it used only at grade 2 (d = 3).
4. **`lem:pencil-d-agrees-three`.** `hasPencilPlaneRealization_two_iff` takes only the hypothesis Π_v = p_v^⊥ on V(G); the node likewise does not assume p_v ≠ 0. `exists_..._two_iff` matches the second sentence. **Faithful.**
   - Nit: the opening section defines x^⊥ only for nonzero x, but this lemma lets p_v be zero.
   - The remark that follows (`rem:pencil-d-strongest`) has no pin. Its mathematics checks out, including the K^5 example.
5. **`lem:pencil-d-point-configuration`.** Part (1)'s hypotheses on the normals, subspaces and closed neighbourhoods are all stated in the node. Part (2) needs independent normals only for the hinge being a multiple of C(b_u, b_v); the closed-neighbourhood incidence needs none, and the proof says so. **Faithful.**
   - Nit: "has the rows of" is stronger than the pin, which states only that the two row spans are equal.
6. **`lem:pencil-self-dual`.** The pin takes a realization with normals and points to one with them exchanged under `mapExtensor screwComplementIso`. These are the pins of `thm:projective-invariance` and `lem:polarity-join`. **Faithful.**
7. **`def:pencil-d-rank-hypothesis`.** `HasGradedPencilRealization K k n` and `HasPencilRealization K n` take the deficiency index n separately; the note says so. **Faithful, but the note's last sentence is false** (fix 1 below).
8. **`def:pencil-d-distinct-realization`.** `HasGradedDistinctPencilRealization` asks for independent normals at every link. **Faithful.**
9. **`def:pencil-distinct-realization`.** `HasDistinctPencilRealization` asks for independent points at every link. **Faithful.**
   - Keeping 8 and 9 as two nodes is right. They constrain different vectors, and at d = 3 they are linked only through the polarity (`hasGradedDistinctPencilRealization_two_iff` applies the polarity in each direction).
10. **`lem:pencil-d-rank-agrees-three`.** Both iffs hold for every deficiency index n, which is more than the node claims. **Faithful.**
11. **`lem:pencil-d-two-pencil-extension`.** Parts (1)–(3) are `perpExtensor_two_pencils`, `exists_eq_smul_perpExtensor` with `exists_extensor_two_pencils_iff_grade` (which needs only b_u ≠ 0), and `linearIndependent_perpExtensor_pair`. **Faithful.**
    - The new d = 3 clause in (2) is faithful to `exists_extensor_two_pencils_iff`. Its hypotheses (p_u ≠ 0 and the two self-incidences) all follow from the node's context.
    - The note after it overclaims (fix 3 below).
12. **`lem:pencil-closed-nbhd-det`.** The determinant lemma needs v ∈ V(G) and four members of the closed neighbourhood. The polynomial lemma gives a nonzero polynomial in the coordinates of all the points that vanishes at every pencil realization. **Faithful.**
    - Nit: the Lean hypothesis "at least four members" counts with `ncard`, so an infinite closed neighbourhood does not qualify.
13. **`def:pencil-nondegenerate`.** Conditions (i), (ii), (iii) are the three conjuncts of `IsNondegPencilRealization`, in that order. A pencil hub is a body of G of degree at least 3. **Faithful.**
    - `Graph.closedNbhd v` is {w | w = v or some edge links v and w}. So v is always in its own closed neighbourhood, even when v is not a body of G.
    - A loop adds nothing to the set but counts twice toward the degree. It can therefore make a body a hub without enlarging its closed neighbourhood. Condition (i) rules out loops, so the definition is unaffected.
14. **`lem:pencil-feasible-hub-conditions`.** Both conclusions match: at most 3 hubs in each closed neighbourhood, and no triangle with two hubs. **Faithful.** "Finite multigraph" is `[Finite α]`, meaning the type of bodies is finite and the edges are unrestricted; this is an ambient matter.
15. **`def:pencil-d-nondegenerate`.** The node's (i), (ii), (iii) are the Lean conjuncts 1, 3, 2. The bound is written dim + |S| ≤ 4 over finite sets of at least two hubs. **Faithful** under integer arithmetic.
    - I spot-checked the five citations of (i)–(iii) by number in `pencil-d.tex`; all match this numbering.
16. **`lem:pencil-d-nondegenerate-three`.** `isNondegPencilPlaneRealization_two_iff` relates the dimension-three realization (normals b, subspaces n^⊥) to its polar (normals n, points b). The node's assumption b_v ≠ 0 is not needed by the Lean, and n_v ≠ 0 is derived. **Faithful.**
17. **`lem:cycle-pencil-realization`.** **Divergence** (fix 2 below). The pin concludes `IsInfinitesimallyRigidOn V(G)`: every motion is constant on the bodies of G. The node cites `def:trivial-motions-rigid`, whose pin `IsInfinitesimallyRigid` requires every motion to be constant on the whole ambient type of bodies.
    - The restatement dropped the old text's "on all of its bodies V(G)", and no note covers it.
    - I compiled a witness: if some body lies off V(G) and some body lies in V(G), the framework is not `IsInfinitesimallyRigid`. It elaborated with no errors.
    - In the chapter's own model, where the bodies are V(G), the statement is right; only the Lean's ambient body type makes it stronger than the pin.

## Checked in particular

- **"No result of this chapter requires K to be infinite": confirmed.** No pin, and none of the seven Lean files they live in, carries `Infinite K`; everything is `[Field K]` only.
- **Honesty gate: no failure.** Every non-ambient hypothesis of every pin is either stated in its node or follows from the node's context.

## The four drops

Exactly four names lost their pins in this commit (comparing all `\lean{}` entries before and after): `PencilClaims`, `exists_concurrency_point_of_extensorInPanel_pair`, `exists_coplanarPanelRealization_cycle`, and `exists_extensor_two_pencils`.

| Dropped node | Its Lean | What still calls it |
|---|---|---|
| `lem:coplanar-hinges-concurrent` | `exists_concurrency_point_of_extensorInPanel_pair` | `exists_pencilPanelRealization_cycle` (pinned at the cycle lemma, whose proof has the sentence) |
| `lem:cycle-coplanar-realization` | `exists_coplanarPanelRealization_cycle` | nothing |
| `def:pencil-claims` | `PencilClaims` | it is the conclusion type of `pencilClaims_of_nonempty` and `pencil_realization_theorem`, both pinned at `thm:pencil-realization-theorem` |
| the note on pin order | no Lean | — |

Correction to the builder's account in `notes/Phase45-design.md` §6:
- **S23 is correct** and is the account of a drop.
- **S22 is not about a drop.** It is about the merged two-pencil nodes. Its claims check out: `exists_extensor_two_pencils_iff`, `exists_extensor_two_pencils_iff_grade` and `exists_eq_smul_perpExtensor` have no callers outside each other, and the forward half `exists_extensor_two_pencils` is called by Nonvacuity.lean and Pair.lean.
- **What both miss:** `exists_extensor_two_pencils` was pinned by the merged `lem:two-pencil-extension` and is now unpinned. The commit's list of unpinned Lean ("drop (4) … Their Lean stays, unpinned") does not mention it, though the pin count (1231 against 1235) includes it.

## Verdicts

| # | Node | Verdict |
|---|---|---|
| 1 | `def:extensor-through-flat` | faithful |
| 2 | `def:pencil-d-realization` | faithful, d = 2 commentary included |
| 3 | `def:pencil-panel-realization` | faithful, note correct |
| 4 | `lem:pencil-d-agrees-three` | faithful (x^⊥ notation nit) |
| 5 | `lem:pencil-d-point-configuration` | faithful ("rows" against span nit) |
| 6 | `lem:pencil-self-dual` | faithful |
| 7 | `def:pencil-d-rank-hypothesis` | faithful; its note's last sentence is false |
| 8 | `def:pencil-d-distinct-realization` | faithful |
| 9 | `def:pencil-distinct-realization` | faithful |
| 10 | `lem:pencil-d-rank-agrees-three` | faithful (the Lean holds for every n) |
| 11 | `lem:pencil-d-two-pencil-extension` | faithful, d = 3 clause included; its note overclaims |
| 12 | `lem:pencil-closed-nbhd-det` | faithful (infinite-neighbourhood nit) |
| 13 | `def:pencil-nondegenerate` | faithful |
| 14 | `lem:pencil-feasible-hub-conditions` | faithful (ambient `[Finite α]`) |
| 15 | `def:pencil-d-nondegenerate` | faithful |
| 16 | `lem:pencil-d-nondegenerate-three` | faithful |
| 17 | `lem:cycle-pencil-realization` | diverges: "infinitesimally rigid" is stronger than the pin's "rigid on V(G)" |

## Text fixes, most misleading first

1. **`fmlnote:pencil-claims`, "Every theorem takes d′ = d": false.**
   - `lem:pencil-d-embed-realization` in `pencil-d.tex` is pinned to `hasGradedPencilRealization_of_le` and `hasGradedDistinctPencilRealization_of_le`. These keep one deficiency index n while the realization moves from grade k′ to grade k, and the node itself says "for every d''".
   - The three d = 3 comparison lemmas, and a lemma in Arms.lean, are stated for every n.
   - A reader would believe the separate deficiency argument is never used. Suggested wording: the main theorems take d′ = d.
2. **`lem:cycle-pencil-realization`.** Restore "on its bodies V(G)", or add a note on the ambient body type (item 6's pending note could carry it).
3. **The note after `lem:pencil-d-two-pencil-extension`, "proves the statement at d = 3 twice".** No Lean statement is part (2) read at d = 3. `exists_extensor_two_pencils_iff_grade` at grade 2 still concludes membership plus a dimension bound, and the proof's last-paragraph steps are prose only. The honest count is one d = 3 proof plus a general theorem it follows from.
4. **Nits:**
   - "finite multigraph" against `[Finite α]` (#14), and "at least four members" against the finite count (#12). Both are ambient matters for item 6's note.
   - "has the rows" against equal spans (#5).
   - x^⊥ for possibly zero p_v (#4).
   - |V(G)| in the rank definitions for an infinite G, where the Lean count is 0. Ambient.

**Open, for the coordinator or the PI:**
- Whether `exists_extensor_two_pencils` should be pinned again (on `lem:pencil-d-two-pencil-extension`) or recorded beside S22.
- Whether fix 2 waits for item 6's note on the ambient sets.

**Witness:** `lake lean` on a scratch file under `scratch/45d/`. The rigidity example elaborated with 0 errors and 1 lint warning. The file's 2 errors came from doc comments I placed before `#check` lines; the `#check` signatures of `hasGradedPencilRealization_of_le`, `hasGradedPencilRealization_two_iff` and `PencilNondegFeasible.hub_conditions` printed as read.
