# Cold read: `pencil-realizations.tex` (reader A)

Reader profile: knows body-hinge and panel-hinge frameworks, Tay–Whiteley and the
statement of the molecular conjecture; has not studied Katoh–Tanigawa's proof or the
earlier chapters. Line numbers are those of `pencil-realizations.tex` unless marked
"overview", which means `pencil-theorem.tex`.

Overall: the chapter is careful and almost every proof could be reconstructed line by
line. The problems are mostly about objects defined in other chapters (the extensor
`C(x, y)` above all), one overstated sentence in a remark, and a lemma whose commentary
claims more than its statement gives.

---

## 1. Where I lost the thread

1. **L60–79, "The two forms are related in two different ways."** This is the densest
   paragraph in the chapter, and the whole chapter depends on it. Two relations are set
   side by side. In the first, one framework is read in two ways: `n_v = b_v` and
   `Π_v = p_v^⊥`. In the second, the polar framework swaps the roles: normals become
   points. Then comes the remark that the overview reads the lifted point as `p_v` while
   the later chapters read it as `b_v`. The letters `n`, `p`, `b` and `Π` change roles
   between the two relations, and I had to reread the paragraph twice. I only got it
   straight by writing a small table: framework, normals, points or subspaces, and which
   relation connects them. The prose is correct. It just asks the reader to hold four
   identifications in mind at once.

2. **L161–174, "The subspaces Π_v are part of the data."** The paragraph makes four
   points in a row:
   - at independent normals the hinge is forced;
   - at dependent normals it is free;
   - two bodies joined by two edges need dependent normals to reach rank D;
   - a weaker, normals-only definition would admit three non-concurrent lines.

   The claim the paragraph argues for is only stated at its start ("are part of the
   data"). I had to supply the link myself: the `Π_v` constrain the hinges exactly at
   edges with dependent normals, and such edges are needed. Until I did, the
   two-bodies sentence (L168–170) read as a digression.

3. **L240–264, Remark "Weaker and stronger conditions", first paragraph.** It opens with
   a lattice of conditions ("lie in a common flat and contain a common flat") and says
   which one is "the strongest". It then turns, without a signpost, to a rank
   computation for the degenerate case in which all hinges at a body coincide. On a
   first pass I did not see that the computation is there to show that every stronger
   condition loses rank. The sentence at L252–254 adds to the confusion, because it is
   stated unconditionally and then qualified three sentences later (see §4, item 1).

4. **L687–691, and Lemma `pencil-closed-nbhd-det` (L693–716).** The lemma's only stated
   purpose is `rem:pencil-parameter-count`. That remark is in neither file, and the
   overview never cites this lemma (I grepped for it). So I could not tell what the
   "comparison with molecular frameworks" concludes, or whether anything downstream uses
   the lemma.

5. **L820–827, the passage to dimension d.** The sentence "vectors `n_w` with `w ∈ S`
   are linearly independent exactly when the planes `n_w^⊥` meet in dimension `4 − |S|`"
   uses `n_w` for the normals of the *polar* realization. Those are the vectors that
   were called `p_w` a few lines earlier (in the polar, the normals are the old points).
   It took me a moment to see that `n_w^⊥` here is `Π_w`. Lemma
   `pencil-d-nondegenerate-three` (L891–892) then uses `n_v` with `Π_v = n_v^⊥`
   consistently, but the reader meets the switch first in this commentary.

## 2. Terms and symbols used before definition, or never defined

1. **"Hinge-coplanar panel realization"** (`def:coplanar-panel-realization`; L127,
   L185, L342). Not defined in this chapter or in the overview (grep: no occurrence in
   the overview). I reconstructed it from the unpacking at L136–140 (nonzero extensors,
   nonzero normals, each hinge in the panels of both ends), which in practice serves as
   the definition. It would help to say at L136 that this is what the term means.

2. **`C(x, y)`, the "panel-support extensor"** (`def:panel-support-extensor`; first used
   L297, again L305, L312, L367, L517, L963–968). Not defined in either file. Its
   properties are given only for independent arguments: it is the extensor of a basis
   of `x^⊥ ∩ y^⊥` (L311–314, L368–370), and `*(v_0 ∨ v_1) = C(v_0, v_1)` (L366–367).
   Its value at *dependent* arguments is never stated, but two steps rely on it:
   - L517–518: "With independent normals both hinges are multiples of `C(b_u, b_v)`".
     This one is fine.
   - L965: "In particular `n_i` and `n_{i+1}` are linearly independent". This needs
     `C(x, y) ≠ 0 ⇒ x, y` independent, which holds if `C(x, y)` is the Hodge dual of
     `x ∧ y`. The chapter never says that it is.

   I assumed the Hodge-dual reading, and a numerical check (§4) is consistent with it.

3. **"Panel-hinge framework"** (`def:panel-hinge-framework`, L301–302). Not defined in
   either file. Overview L98 uses the phrase loosely, for a framework with a plane at
   each body containing its hinges. Part (1) of Lemma `pencil-d-point-configuration`
   seems to need the specific framework whose hinge at `uv` is `C(b_u, b_v)`.

4. **The product `∨`** (L49 onward). The chapter writes extensors as
   `x_1 ∨ ⋯ ∨ x_{d−1}`, while the overview mostly writes the same object with `∧`
   (overview L52, L371, L1399, L3085, L3283) and only occasionally with `∨` (overview
   L881). A reader from rigidity theory will recognize `∨` as the Grassmann–Cayley join,
   but the chapter never says that the two symbols denote the same product.

5. **"Degree" in a multigraph** (L745, L747, L778, L787–789, L842, L846). Never
   defined, and the chapter is about multigraphs. It is unclear whether degree counts
   parallel edges with multiplicity and how a loop counts. L778 says "of a simple
   graph", which suggests multiplicity. I checked that no argument depends on the
   choice: condition (i) excludes loops, and the proof of
   `lem:pencil-feasible-hub-conditions` works under either reading. Still, the
   definition of nondegeneracy depends on it for multigraphs.

6. **Two senses of "polar".** At L150–159, "the polar" of a pencil realization in
   dimension d means the orthogonal complements of its panels, flats and hinges. These
   are lines, not a framework, once `d ≥ 4`. At L411, "the polar" is a framework, with
   hinges `*C_e`, at `d = 3` only. The two agree at `d = 3`, but the word is defined
   (L411) after its first use in the other sense (L150).

7. **External forward references a reader of these two files cannot follow:**
   `rem:pencil-parameter-count` (L688) and `lem:pencil-d-nondegenerate-feasible` (L934;
   the overview cites it but does not state it). Also `lem:cycle-normals`,
   `lem:cycle-realization` and `lem:cycle-realization-rigid` (L947, L965, L984), whose
   content the chapter paraphrases (L989–991). These are acceptable as pointers, but
   `rem:pencil-parameter-count` is the only stated purpose of a lemma (§1, item 4).

Defined adequately before use, for the record: closed neighbourhood (L41), mutually
incident (L80–83), extensor passing through a subspace (L106–113), lying in a panel
(L55–58), deficiency rank (L451–453, used in the remark at L253 via the overview's
definition).

## 3. Steps I could not reconstruct, or could only reconstruct with outside knowledge

None of these blocks a proof.

1. **"A nonzero extensor determines the span of its vectors"** (L115–118, L321–323,
   L627–629): "the argument of `lem:decomposable-extensor-span-unique` with `d − 1`
   vectors in place of two". The cited lemma is the two-vector case. The general fact
   (the span is `{x : x ∧ C = 0}`) is standard, and I supplied it. But it is invoked
   three times and used in every proof of §§1–4 without ever being stated as a lemma.

2. **L581–582: "On two bodies, at parallel edges and at a loop, the two ends have the
   same subspace."** For a loop and for parallel edges this is clear. For the base case
   of two bodies joined by *one* edge, the overview's construction at `d = 3` (overview
   L1349–1351: distinct points, one panel) becomes "distinct panels, one point", that is
   one `Π`, under the polarity, so the claim holds there. In dimension `d ≥ 4` I cannot
   check it from these two files, since the reduction chapter is not here.

3. **L878–886, openness of condition (ii).** The paragraph says the polynomials are "in
   the coordinates of the normals and of bases of the subspaces". The argument then uses
   minors of bases of the subspaces `Π_w^⊥`. Going from bases of `Π_w` to bases of
   `Π_w^⊥` polynomially is not explained. I could reconstruct openness another way: the
   kernel of `(x_1, …, x_k) ↦ (x_1 − x_2, …)` on `∏ Π_w` has dimension
   `dim ∩ Π_w`, which is a rank condition in the bases of `Π_w`. But that is not the
   chapter's argument.

4. **L379: "the framework on `G` with the hinges `*C_e` (`thm:projective-invariance`)".**
   I could not tell what the citation supports at this point. The statement only needs
   the framework to be defined. Rank invariance is cited separately at L412
   (`lem:screw-map-rows`).

## 4. Things I believe are false or misstated

1. **L252–254 (Remark `pencil-d-strongest`): "Such realizations do not reach the
   deficiency rank …".** As an unconditional statement this is false. The very next
   sentences (L254–261) show that the rank with all hinges equal is `(D − 1)(|V| − 1)`
   for connected `G`, which falls short only when `def_d(G) < |V(G)| − 1`.

   Check: for a tree on `n` bodies, every partition has `d_G(P) ≥ |P| − 1`, so its value
   is at most `|P| − 1`, and the singleton partition attains `n − 1`. So
   `def_d = n − 1`, and the deficiency rank is `D(n − 1) − (n − 1) = (D − 1)(n − 1)`,
   which is exactly the rank of the realization with all hinges one flat. For connected
   `G`, `def_d ≤ n − 1`, with equality only for a spanning tree plus loops, so the claim
   fails exactly there (and at one body). Suggested fix: "Such realizations do not, in
   general, reach …".

2. **L279–287 compared with the statement at L289–309.** The commentary says the second
   part "includes an incidence that holds in every pencil realization, whatever its
   normals". But the lemma's standing hypothesis (L292–293: "with `b_u` and `b_v`
   linearly independent at every edge `uv`") governs both parts. So as stated, part (2)
   gives `b_w ∈ Π_v` only under independence. The general incidence appears only in the
   proof prose (L329–330, "This part does not use the independence") and later at
   L677–680, via Lemma `pencil-d-two-pencil-extension` (2). The first half of (2) does
   need independence: at dependent normals, `C(b_u, b_v)` is presumably zero. The
   commentary claims more than the statement delivers.

3. **L29–30: "Every case of the reduction uses this description."** The case of a
   simple two-edge-connected graph adds no hinge to a given realization (overview
   L1361–1364), and neither do the one-body and two-bodies-no-edge cases. L558–561
   lists the four *constructions* that use it, which is accurate. Suggest "every
   construction".

4. **L20: "The chapter is in the order in which `sec:pencil-theorem` uses its
   results."** Only roughly. The overview uses nondegeneracy (overview L153–166, its
   first subsection) before the polarity (overview L380–391). It also cites the cycle
   lemma (overview L589) before the lemma on mutually incident bodies (overview L612).
   In this chapter, nondegeneracy is the fifth subsection.

5. **L733: "The induction that proves claim (c) is in the later chapters
   (`sec:pencil-theorem-nondegenerate`)."** The cross-reference points to the overview's
   own subsection, not to a later chapter.

6. **L687–688: "wherever a closed neighbourhood has four members"** should be "at least
   four" (the lemma at L701 says "at least four").

7. **L771: "Conditions (ii) and (iii) can hold only for few bodies."** As worded this is
   misleading: in a nondegenerate realization they hold at every body. What is limited
   is how many bodies each condition can ask independence of at once (at most three).

8. **L881 against L884–885**: "bases of the subspaces" against "bases of the subspaces
   `Π_w^⊥`" (see §3, item 3).

**Checks I made that came out right** (with a scratch script over the rationals,
since deleted):

- The two facts in the proof of Lemma `pencil-self-dual` (L383–399), with `*` taken as
  the Hodge star on `⋀²K⁴`:
  - if `C = x ∧ y`, then `*C` is proportional to the extensor of a basis of
    `x^⊥ ∩ y^⊥`, so it lies in the panel `x^⊥`;
  - if `C` lies in `n^⊥`, then `*C` passes through `n`.

  Both held in 200 random trials.
- Lemma `cycle-pencil-realization` and L989–996 with `n_i = e_i`:
  - `m = 3`: the three hinges have rank 3, and every body has the point `e_3`;
  - `m = 4`: the four hinges have rank 4, and the point of `v_i` is `e_{i+2}`. Adjacent
    points are distinct, and opposite bodies are *not* mutually incident
    (`e_2 · e_2 ≠ 0`), consistent with overview L697–708.
- Remark L272–276: in `K⁵`, `⟨e_1,e_2,e_3⟩ ∩ ⟨e_1,e_2,e_4⟩ ∩ ⟨e_1,e_3,e_4⟩ = ⟨e_1⟩`, a
  point, so no line lies in all three. Correct.
- The rank `(D − 1)(|V| − 1)` with all hinges one flat (L257–261); for the triangle at
  `d = 3`: 10 against a deficiency rank of 12. Correct.
- `dim ⋀^{d−1}K^{d+1} = C(d+1, 2) = D` (L51); `dim Π^⊥ = d − 2` lying in `b^⊥`
  (L141–145); the generic meet `max(0, 5 − d)` (L874–876); the equivalence of the two
  forms of (ii) at `d = 3` (L917–925). All correct.
- Lemma `pencil-feasible-hub-conditions` (L791–813): both halves check, including
  `W^⊥ = ⟨n_y, n_z⟩`.
- The path on three bodies with collinear points (L767–769) satisfies (i) and (ii) and
  not (iii). Correct.

## 5. What I would ask the authors

1. What is `C(x, y)`: the Hodge dual of `x ∧ y` for the standard dot product? Is it zero
   when `x` and `y` are dependent? L965 needs that fact. Could a one-line definition go
   near L297?
2. In Lemma `pencil-d-point-configuration`, would you state the incidence
   `b_w ∈ Π_v` without the independence hypothesis, as the commentary (L284–286) and
   the proof (L329–330) say it holds? The lemma would then match its description, and
   L677–680 would have a statement to cite.
3. Why does Lemma `cycle-pencil-realization` stop at `m = 4`? The pencil condition is
   automatic at bodies of degree two (two lines in a plane meet), so the construction
   works whenever `C(n_i, n_{i+1})` are independent. A random-normals check gave
   independent families for `m = 5` and `m = 6` (rank 5 and 6), as the overview's
   deficiency-zero count for `m ≤ 6` would allow. Is the bound only that of
   `lem:cycle-normals` (standard basis vectors)? Since no later proof uses the lemma,
   what is it for, beyond illustrating `fig:pencil-triangle`?
4. What does `rem:pencil-parameter-count` conclude from Lemma `pencil-closed-nbhd-det`?
   For instance, is the set of point configurations of pencil realizations of a simple
   graph a proper subvariety of dimension below that of the molecular frameworks? Does
   any proof use the lemma?
5. How is degree counted in a multigraph (parallel edges, loops) in Definitions
   `pencil-nondegenerate` and `pencil-d-nondegenerate`?
6. In dimension `d ≥ 4`, for two bodies joined by a single edge, does the reduction give
   both ends the same `Π`, as L581 says for "two bodies"?
7. What does `thm:projective-invariance` support at L379?
8. In the openness paragraph (L878–886), is the parameter space given by bases of `Π_w`
   or of `Π_w^⊥`?
9. The fmlnote at L194–199 says the formalization states the "with points" definition
   in every dimension, where it is weaker (Remark, L265–276). Is that general form used
   anywhere at `d ≥ 4`? If not, why state it in general?
10. The Whiteley pointers at L420–431 (Definition 4.1, Definition 4.3 p. 345,
    Theorem 4.1 p. 345 of `whiteley1987`): I could not check them from these files. Is
    "every joint on the sheets attached to it" the definition's wording, or a
    paraphrase?

## 6. Summary in my own words

Setting: a field `K` (not necessarily infinite), `d ≥ 3`, `D = C(d+1, 2)`, and
multigraphs with loops and parallel edges. A hinge is a `(d−2)`-flat of projective
`d`-space, recorded by its extensor in `⋀^{d−1}K^{d+1}`. An extensor "lies in" the panel
`n^⊥` if it is an extensor of vectors of `n^⊥`, and it "passes through" a subspace `A`
if it is an extensor of vectors whose span contains `A`. For a nonzero extensor both
reduce to containments of its hinge, because a nonzero decomposable extensor determines
its span.

**§1, definitions.** A *pencil realization in dimension d* is a body-hinge framework
with:
- a nonzero normal `b_v` at each body (the panel is `b_v^⊥`);
- a 3-dimensional subspace `Π_v ∋ b_v` at each body;
- at each edge, a nonzero extensor that lies in the panels of both ends and passes
  through the `(d−3)`-flat `Π_v^⊥` at each end.

Dually, the polars of the hinges at `v` are lines through the point `b_v` inside the
plane `Π_v`: a flat pencil in every dimension. At `d = 3` the flat `Π_v^⊥` is a single
point `p_v`. The *with-points* definition (normal `n_v`, point `p_v ∈ n_v^⊥`, every hinge
through `p_v`) describes the same frameworks with `Π_v = p_v^⊥` (Lemma
`pencil-d-agrees-three`; the proof just unwinds the definitions using the nondegeneracy
of the dot product).

A remark explains the choice of definition. It is the strongest "lie in a flat /
contain a flat" condition under which the hinges at a body can differ; anything stronger
makes all hinges of a connected graph one flat, of rank `(D−1)(n−1)`. It also shows that
the with-points condition read in dimension `d ≥ 4` is strictly weaker, by three planes
of `K⁵` through a point with no common line.

Lemma `pencil-d-point-configuration` is proved by a direct computation with the
extensor `C(b_u, b_v)` of `b_u^⊥ ∩ b_v^⊥`. Under independent adjacent normals:
- (1) the data `(b, Π)` with `b_w ∈ Π_v` on closed neighbourhoods, and hinges
  `C(b_u, b_v)`, form a pencil realization;
- (2) conversely, every pencil realization has hinges that are multiples of
  `C(b_u, b_v)` and satisfies those incidences. The incidence actually needs no
  independence.

**§2, polarity at d = 3.** The polarity `*` of `⋀²K⁴` sends `v_0 ∨ v_1` to `C(v_0, v_1)`.
Lemma `pencil-self-dual`: the framework with hinges `*C_e` is a pencil realization with
normals and points exchanged. The proof rests on two facts:
- `C` passes through `x` ⇒ `*C` lies in `x^⊥`;
- `C` lies in `x^⊥` ⇒ `*C` passes through `x`.

Both follow because `*C` is the extensor of a basis of `v_0^⊥ ∩ v_1^⊥`. The polar has
the same rank, because `*` is a linear automorphism of the screw space. A comparison
with Whiteley's self-polar jointed sheetworks follows.

**§3, the deficiency rank and claim (b).** Definitions:
- a pencil realization *at the deficiency rank*: rank `D(|V| − 1) − def_d(G)`;
- *with independent adjacent normals* (the every-dimension form);
- *with distinct adjacent points* (the `d = 3` form).

A loop rules out both. Neither condition is part of the definition, for two reasons:
polar symmetry, and the fact that two bodies joined by two edges need coincident
panels and points to reach rank `D`. Lemma `pencil-d-rank-agrees-three`: at `d = 3` the
two forms are equivalent. The first equivalence comes from Lemma `pencil-d-agrees-three`
(one framework). The second takes the polar, which exchanges independent normals and
distinct points and keeps the rank.

**§4, a hinge in two pencils.** Lemma `pencil-d-two-pencil-extension` describes every
hinge that can join `u` and `v` once their `(b, Π)` are fixed: they are exactly the
extensors `C_B` of `B^⊥` for 2-dimensional `B ⊆ Π_u ∩ Π_v` containing `b_u, b_v`.
- (1) Each such `C_B` works.
- (2) Every valid `C` is one of them: take `B = (span C)^⊥`. So one exists iff
  `b_u, b_v ∈ Π_u ∩ Π_v` and that intersection has dimension at least 2, which at
  `d = 3` is mutual incidence (the overview's Lemma on mutually incident bodies).
- (3) Distinct `B` give independent extensors.

Consequences:
- adjacent bodies satisfy `b_u ∈ Π_v`; at `d = 3` they are mutually incident, so each
  panel contains the points of its closed neighbourhood;
- Lemma `pencil-closed-nbhd-det`: any four points of a closed neighbourhood have zero
  determinant, so the point configurations of pencil realizations satisfy a nontrivial
  polynomial when some closed neighbourhood has at least four members.

**§5, nondegeneracy.** At `d = 3`, with points, a realization is nondegenerate if:
- (i) adjacent points are independent;
- (ii) the normals of the degree-≥3 bodies in each closed neighbourhood are independent;
- (iii) at bodies of degree ≤ 2, the points of the closed neighbourhood are independent.

Lemma `pencil-feasible-hub-conditions` follows from mutual incidence:
- at most three degree-≥3 bodies per closed neighbourhood, since their normals lie in
  the 3-space `p_v^⊥`;
- no triangle with two such bodies: the three points fall into the 2-space
  `n_y^⊥ ∩ n_z^⊥`, which contradicts (iii) at `x` or (ii) at `x`.

Hence `K_4` has no nondegenerate realization. In dimension `d`, (i) and (iii) are put on
the normals `b`, and (ii) becomes `dim ∩_{w∈S} Π_w ≤ 4 − |S|` for every set `S` of at
least two degree-≥3 bodies in a closed neighbourhood. The bound does not depend on `d`:
adjacent hubs always meet in dimension at least 2. All three conditions are Zariski-open
(minors). Lemma `pencil-d-nondegenerate-three`: at `d = 3`, a realization in dimension
three with `Π = n^⊥` is nondegenerate iff its polar (normals `n`, points `b`) is
nondegenerate in the with-points sense, with the same rank. The key step is
`dim ∩ n_w^⊥ = 4 − dim span(n_w)`.

**§6, cycles.** Lemma `cycle-pencil-realization`: the triangle and the 4-cycle have
infinitesimally rigid pencil realizations, hence at the deficiency rank `6(m − 1)`.
Normals are chosen with `C(n_i, n_{i+1})` independent (standard basis vectors), each
hinge is the meet of adjacent panels, and each body's point is the intersection of its
two hinges, which exists because two lines in a plane meet. Explicitly, the triangle
gets three panels through `e_3`, and in the 4-cycle `v_i` has the point `e_{i+2}`.

---

*Source-level aside, not part of the rendered text:* the LaTeX comments at L829–832 and
L888 cite internal project notes (a "NONDEG workbook", "the PI's choice"). They do not
render, but they are in the source copy I read. The subsection at L436 has no `\label`,
unlike the others.
