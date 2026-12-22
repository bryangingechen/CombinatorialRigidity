# The lifting chapter: its outline, its groups and their account (Phase 45d, item 6)

`blueprint/src/chapter/pencil-lifting.tex`, "Lifting pictures", is the second of the five chapters
of RESTRUCTURE: the details of the overview's section 4 (`sec:pencil-theorem-lifting`) and of the
embedding of its section 8 (`sec:pencil-theorem-every-dimension`), in every dimension `d ≥ 3`. It
lands in several commits (`notes/Phase45d.md`, *Architectural choices*): an opening commit, by one
hand, with the chapter's opening and each subsection's first paragraph, and then one commit to
each group of subsections, which moves that group's environments out of `pencil.tex`,
`main-component.tex` and `pencil-d.tex` and writes the rest of its text. This file is the plan of
those commits and, as they land, their account, on the model of `realizations.md`, *The rebuild,
(a)* to *(e)*. A group's builder reads the section of its subsections, *The notation* and *The
debts* before it starts, and adds a section *Group n* when it lands: where each node, pin and
statement went, what was cut, its calls.

Rows are those of slice 9's table (`rebuild/slice9-node-table.md`): "mc 12" is row 12 of
`main-component.tex`, "pd 36" row 36 of `pencil-d.tex`. Fates are the table's, read with the ten
decisions of `notes/Phase45-design.md` §9.1 and with what has changed since (MERGE's list (a),
`notes/Phase45c.md` *Hand-off*; items 5, 14, 21, 28 and 35 of the work log). "The builder's call"
marks what the inputs left open.

## The opening commit (item 6, 2026-12-19)

The chapter file is created with its opening, one paragraph of conventions, and seven subsection
headings, each with its first paragraph. No environment moves: every node that the text cites is
still in an old file, and the old files are not touched. The chapter is entered in
`chapter/main.tex` after `pencil-realizations.tex`. Its label is `sec:pencil-lifting`, a new one:
the old labels that it will absorb (`sec:pencil-main-component-route`, `sec:pencil`) stay in
`pencil.tex` until a group takes them. The subsections have no labels yet (*The groups*, the
labels).

**Counts.** The file is 128 lines and 978 words. The opening, before the first subsection, is 42
source lines and 353 words (the exemplar's 46 and 366, the realizations chapter's 26 and 186), and
25 lines of the print build, of a page of about 46. Each first paragraph has at most three
sentences. `scripts/blueprint-deps.py`, against its report on a copy of the parent's TeX
(`--tex-root`): the same line for line, but for the two lines of the consistency checks, which
it skips on a copy; 759 nodes, 1224 pins, 26 missing edges, 176 `\uses` with no Lean basis, 109
reached only through another pinned node, 220 pins that nothing reaches.

**The opening by principle F**, three paragraphs, as the two passed chapters have them.

- *The purpose*: the section of the overview that the chapter supports, in every dimension; the
  object, in two sentences (a picture, `d − 2` heights and the lifted points; with heights in the
  lifting space `L(q)`, a pencil realization with distinct panels at adjacent bodies); what the
  chapter does, in one; and what uses it: the induction on lifted pictures, whose conclusion
  (`thm:pencil-d-coverage`) gives base case (2) of the reduction, and the induction for claim
  (c), which uses the lifting space.
- *The order of the subsections*, six sentences for seven subsections, with no lemma named (one
  level of roadmap) and one formula, the condition `def_2(G) = def_d(G)`.
- *The conventions*: the field, `d` and `D`; a multigraph and a simple graph, as the exemplar has
  them; bodies and `N[v]`; and a pointer to `sec:pencil-theorem-prelim` for `def_d(G)`, the planar
  deficiency and a general point of `K^N`.

**Each mathematical claim of the opening and of the first paragraphs** was read against the
statement of its node and, for the nodes that a group will restate or merge, against the pinned
Lean: the bodies of `Graph.IsAdmissiblePicture`, `Graph.liftingSpace`, `Graph.affineLifts`,
`Graph.IsMinLiftingPicture`, `Graph.HasLiftedRank`, `Graph.HasLiftedRankGrade`,
`Graph.liftingSpaceGrade` and `pencilConfigPointGrade`, and the statement of the pin that each
claim rests on, for `lem:pencil-d-config-realization`, `lem:pencil-d-condition-linear`,
`lem:pencil-d-lifted-one-witness`, `lem:pencil-d-lifted-rank-distinct`,
`lem:pencil-d-rank-scale-shift`, `lem:pencil-d-embed-config-rank`,
`lem:pencil-d-lifted-rank-of-le`, `thm:pencil-d-flat-rank`, `lem:pencil-lifting-space-deficiency`,
`lem:pencil-lifting-planes-motions`, `thm:pencil-jj-equality`, `cor:pencil-d-jj-flat`,
`lem:pencil-config-point-join-rank` and `lem:pencil-config-distinct-realization`. Three points
where the wording follows the Lean and not the overview's: `L(q)` is a space of heights that
vanish off `V(G)` (the note on the ambient sets will have it); the statement "the general lifted
picture has the deficiency rank" fixes the rank, and has no parameter `r`; the lemma that one
lifted picture suffices takes a picture at which `dim L(q)` is least among the admissible
pictures, and no hypothesis on the field. No proof was re-derived: each group reads both proofs
before a merge (design doc §9.3).

## The coordinator's decisions on the outline (2026-12-19)

The outline and the draft were reviewed before the opening landed, and accepted. The coordinator
checked the draft's claims again, against the statements of `lem:pencil-d-config-realization`,
`thm:pencil-d-coverage`, `lem:pencil-d-embed-config-rank` and `thm:pencil-d-flat-rank` and against
the overview's section 4. The PI has read none of it. The ten decisions, C1 to C10 here, bind every
group; the calls they answer are *The builder's calls* below. ("§9.1, decision n" is the design
doc's.)

- **C1. The order of the subsections is accepted** (call 1). The collineation and the changes of the
  heights stay in subsection 3: the proof that one lifted picture suffices uses the lifting
  system, the polynomial section and the realization lemma, so nothing of subsection 2 points
  forward.
- **C2. Calls 2, 3, 4, 5, 12, 13 and 15, and the four changed fates, are accepted.**
- **C3. A lifted picture has any heights** (call 6). Group 1 changes, in the same commit, the
  sentence of the overview's section 8 that defines one with heights in `L(q)`, and lists it for
  the PI.
- **C4. A lifted picture is defined from `d = 2`** (call 7, decided for every group). At `d = 2` it
  has no height and is the planar framework of `q`, with rank `rank(q)`. Statements about pencil
  realizations keep `d ≥ 3`. Group 1 first checks on the body of the Lean definition that at no
  height the lifted points are `(x_v, y_v, 1)` (the definition-faithfulness gate); if they are
  not, it defines the planar framework separately and reports. The call stays for the PI.
- **C5. A first paragraph has at most three sentences.** Four had four in the draft, and call 10 is
  withdrawn.
- **C6. No new term for a picture at which `dim L(q)` is least** (call 11). The chapter has it in
  words, as the overview does ("the least value of `dim L(q)` over the admissible pictures"),
  and the definition's title is in words. The coordinator puts "regular picture" to the PI, and
  group 2 does not wait.
- **C7. `pencil.tex` goes with group 6** (call 14), `sec:pencil` re-aimed.
- **C8. The pins.** Both pins of a merged pair are on one node, within principle D's three: the
  statement in dimension `d`, the statement at `d = 3` where other proofs reach it, and at most
  one more. Helpers are unpinned and their docstrings reworded. Each group reports the pins that
  went and the counts of `scripts/blueprint-deps.py` against its parent. Where unpinning would
  raise the missing edges or the `\uses` with no Lean basis, the pin stays and the group says so
  (35 (c) is the precedent). A declaration left with neither a pin nor a caller is reported to
  the coordinator, and never deleted in a group's commit.
- **C9. Group 1 may land in two commits** if it does not fit one sitting: subsection 1 with its
  merges, then the note on the ambient sets with the debts of items 5 and 28 and the two nodes
  of "Dimension three". Its builder decides at the start and says so in its section.
- **C10. A credit is never cut without its sentence at the node it credits** (root `CLAUDE.md`,
  *Referencing prior work*). The rule on comparisons stands (*The debts*, the sources).

**After the PI's answers of 2026-12-19** (words: `item30-the-pi-read.md`, *After the read*), given
while group 1 was being built:

- **C1, the PI's word**: "This is a bit hard to judge without reading the end result. Let's make
  sure the explanation is clear." The order stands, and the chapter explains it. Group 2: the
  subsection on the general lifted picture says, where it has stated it, that each of the next
  three subsections ends with a case of the statement (a lower dimension, the flat lifted picture,
  equal deficiencies). Group 6 re-reads the opening's paragraph on the order of the subsections
  for the same.
- **C4, the PI's word**: "OK", with a reference to where dimension two is told (C11).
- **C6 is changed by the PI**: "the builders may introduce terminology like 'regular picture' when
  appropriate, e.g. when the same construction or idea is repeated in words a lot." Group 2 may
  define the term for a picture at which `dim L(q)` is least over the admissible pictures, and
  then uses it wherever the old text has "main picture"; the overview takes the term in the same
  commit where it says the same in words.
- **C11. Dimension two is told once, at `lem:pencil-d-embed-realization`** (group 3). The fact: at
  `d' = 2` the flat of a body is empty, `Π_v = K^3`, and a pencil realization is a hinge-coplanar
  panel realization. The credit goes with it, from the opening of `pencil-d.tex`, which item 9
  deletes: the body-and-pin frameworks with collinear pins of Jackson and Jordán
  (`jacksonJordan2008pin`). `exists_hasPencilPlaneRealization_one_iff` is pinned there if the
  node has room (C8). The paragraph at `d = 2` after `def:pencil-d-configuration` points to it.
  The pointers at other places are the work log's item 37, the PI's, after this group.
- **C12. Group 1's first commit is verified**, and its three deviations from the outline are
  accepted (`sec:main-component-carrier` stays until group 6; the lifting lemma's proof no longer
  uses the realization lemma; the projection is `φ`). For the second commit: in the proof of
  `lem:pencil-d-condition-linear` a map "keeps" coordinates, twice, which principle A's dictionary
  rewords. The two declarations that the commit left with neither a pin nor a caller are not
  deleted: `dotPerp_range_gradeSigma` formalizes a clause of that lemma's statement in dimension
  `d`. They are with the PI (the work log, *Blockers*).

## The outline: seven subsections

For each: the title, the main line (principle F, *The main line*, rule (1)), the nodes with their
fates, and what is off the main line.

### 1. Lifted pictures

**The main line**, in its order: a picture `q` of `G` and when it is admissible; a height, the
lifting space `L(q)` and the globally affine heights `Aff(q) ⊆ L(q)`, of dimension three over an
admissible picture; a lifted picture `(q, z)` in dimension `d`, with `d − 2` heights and the
lifted points `b_v = (x_v, y_v, z^1_v, …, z^{d−2}_v, 1)`, and its rank, that of the panel-hinge
framework with normals `b`; over an admissible picture, the lifted points of `N[v]` span a
three-dimensional subspace `Π_v` exactly when every height agrees on `N[v]` with an affine
function of the picture, so for every `v` exactly when `z ∈ L(q)^{d−2}`; then `(C, b, Π)` is a
pencil realization with linearly independent normals at adjacent bodies. Off it: the note on the
ambient sets.

**The nodes.**

- `def:pencil-admissible-picture` (mc 1), `def:pencil-lifting-space` (mc 2),
  `lem:pencil-lifting-space-affine` (mc 3): keep.
- `def:pencil-d-configuration` (pd 12): restate, as the lifted picture in dimension `d`, from
  `d = 2` (C4). It absorbs `def:pencil-configuration` (mc 6, merge), the case of one height. The
  plane normal of that definition, with its two pins, goes to subsection 6, where the one lemma
  that uses it is. Five pins meet here, of which three stay (C8).
- `lem:pencil-d-condition-linear` (pd 36): keep (§9.1, decision 5 (b): it stays with its pins). It
  absorbs `def:pencil-d-affine-heights-map` (pd 13, merge: the map `σ_v` is notation of this
  lemma) and `lem:pencil-condition-linear` (mc 12, merge), its case `d = 3`, whose two pins are
  the ones that other proofs reach. Eight pins meet here.
- `lem:pencil-d-config-realization` (pd 14): keep; five pins, of which three stay. It does not
  absorb `lem:pencil-config-distinct-realization` (*Fates changed*).
- The note on the ambient sets: one formalization note, new, which takes
  `fmlnote:pencil-lifting-space` (mc 4), `fmlnote:pencil-config-point-join-rank` (mc 10), the
  note of the lifting system (mc 16), `fmlnote:pencil-lifting-planes` (mc 31) and
  `fmlnote:pencil-jj-embed-edges` (mc 39), with the three points of `realizations.md`, L1.
- Drop: `lem:pencil-picture-local` (mc 5; §9.1, decision 3). Nine places of the old files cite it,
  in sections that item 7 rebuilds, and lose the citation in the same commit.

**Text of the old files that is this subsection's**: the opener of `sec:main-component-carrier`
and the sketch of `pencil.tex` (cut: the overview's section 4 and the chapter's opening tell the
idea); the paragraph on scene analysis and the two on Whiteley's and Crapo and Ryan's liftings in
higher dimension (subsection 7, or one sentence at the definition); that the hinges are not
linear in the heights from `d = 4` on (one sentence, or out).

### 2. The general lifted picture

**The main line**: the statement that the induction proves, "the general lifted picture of `G`
has the deficiency rank in dimension `d`"; over an infinite field it gives a pencil realization at
the deficiency rank with independent normals at adjacent bodies, which the reduction uses; the
heights of `L(q)` are the solutions of a linear system whose coefficients are polynomials in `q`,
and a solution extends polynomially where the kernel does not grow; the admissible pictures at
which `dim L(q)` is least contain the non-roots of a nonzero polynomial; so one lifted picture
with heights in `L(q)` at the deficiency rank, over such a picture, suffices; two polynomial
conditions that each hold somewhere on a linear space hold together somewhere on it, which the
steps of the induction use to choose their one lifted picture.

**The nodes.**

- `def:pencil-d-lifted-rank` (pd 15): restate. It absorbs `def:pencil-lifted-rank` (mc 8, merge),
  and, by a change of fate, `lem:pencil-d-lifted-rank-three` (pd 16).
- `lem:pencil-d-lifted-rank-distinct` (pd 28): keep.
- `def:pencil-lifting-system` (mc 15) and `lem:pencil-polynomial-section` (mc 17): keep.
- `def:pencil-min-lifting-picture` (mc 18) and `lem:pencil-lifted-main-picture-open` (mc 22):
  restate, without `ℓ_0`, `U` and "main picture", the definition's title in words (C6).
  `fmlnote:pencil-lifted-main-picture-open` (mc 23): keep, unless the restated lemma takes the two
  hypotheses that the note names.
- `lem:pencil-d-lifted-one-witness` (pd 19): keep. It absorbs `lem:pencil-lifted-one-witness`
  (mc 20; MERGE's list (a)): the proof is told once, in dimension `d`, where today the node in
  dimension `d` cites the proof at `d = 3`.
- `lem:pencil-lifted-fibre-intersection` (mc 24): keep.
- Drop: `rem:pencil-lifted-main-component` (mc 19), `thm:pencil-lifted-main-component` (mc 25)
  and its note (mc 26). The remark is cited at five places, one of them in `intro.tex`.

### 3. Linear maps of the lifted points

**The main line**: the hinge `C(b_u, b_v)` is the image of the line `b_u ∨ b_v` under the
complement isomorphism, so a linear map of the normals acts on the hinges through `⋀²`; an
invertible linear map of `K^{d+1}` does not change the rank; hence the rank of `(q, z)` is that of
`(q, Tz + a)` for an invertible matrix `T` and globally affine heights `a`; the embedding of
`K^{d'+1}` in `K^{d+1}`, for `2 ≤ d' ≤ d`, with its screw embedding, an injective map of screw
spaces, which adds `(D − D')(|V(G)| − 1)` to the rank on a connected multigraph; so appending
zero heights adds this to the rank of a lifted picture, and a pencil realization in dimension
`d'` gives one in dimension `d`; so, where `def_{d'}(G) = def_d(G)`, the statement of subsection
2 in dimension `d'` gives it in dimension `d`.

**The nodes.**

- `lem:pencil-d-rank-collineation` (pd 17) and `lem:pencil-d-rank-scale-shift` (pd 18): keep.
  They absorb `lem:pencil-rank-collineation` (mc 13) and `lem:pencil-rank-scale-shift` (mc 14),
  two pairs of MERGE's list (a): the Lean at `d = 3` is derived from the general one.
- `def:pencil-d-embedding` (pd 22; four pins), `lem:pencil-d-embedding-join` (pd 23): keep.
- `lem:screw-embedding-rank` (pd 24): keep, here (the PI, 2026-12-08; the table: move).
- `lem:pencil-d-embed-realization` (pd 25): keep; it takes the sentence on dimension two (*The
  debts*).
- `lem:pencil-d-embed-config-rank` (pd 26; four pins), `lem:pencil-d-lifted-rank-of-le` (pd 27):
  keep.

### 4. The flat lifted picture

**The main line**: the lifting planes `F(q)`, the families of affine functions `h_v` with
`h_u − h_v` zero at `q_u` and `q_v` for every edge `uv`, and `dim F(q) = dim L(q)` over an
admissible picture; the planar framework of `q`, whose motions are `F(q)` and whose rank is
`3|V(G)| − dim L(q)`; a count on partitions, `dim L(q) ≥ 3 + def_2(G)`; the flat lifted picture
is the planar framework with `d − 2` zero heights, so its rank is
`D(|V(G)| − 1) + 3 − dim L(q)`, at most `D(|V(G)| − 1) − def_2(G)`; its motions, by the flat
split, which is the proof of the overview at `d = 3`; if `dim L(q) ≤ 3 + def_d(G)` at an
admissible picture, the statement of subsection 2 holds.

**The nodes.**

- `def:pencil-lifting-planes` (mc 29), `lem:pencil-lifting-planes-dim` (mc 30),
  `lem:pencil-lifting-planes-motions` (mc 32), `lem:pencil-lifting-space-deficiency` (mc 33):
  keep.
- `lem:pencil-flat-split` (pd 37): keep (§9.1, decision 5 (b)); five pins.
- `thm:pencil-d-flat-rank` (pd 38): keep. It absorbs `thm:pencil-flat-rank` (mc 34), already its
  case in the proof and in the Lean. Six pins meet here.
- `cor:pencil-d-flat-lifted-rank` (pd 39): keep. It absorbs `cor:pencil-flat-lifted-rank`
  (mc 35; MERGE's list (a)). Five pins meet here.
- Drop: `cor:pencil-flat-lifted` (mc 36), which nothing cites.

**Text**: about eighty lines on Whiteley's plates, the two eliminations and the reduced plate
framework. Each credit keeps one sentence at the node it credits; the comparisons go to the
remark of subsection 7 or out (*The debts*, the sources).

### 5. The dimension of the lifting space

**The main line**: over an infinite field, a general picture of a simple graph with at least one
body, every body of degree at least two, has `dim L(q) = 3 + def_2(G)`; the upper bound: Katoh
and Tanigawa's theorem in the plane gives a panel-hinge framework of rank
`3(|V(G)| − 1) − def_2(G)`, and at a general picture the planar framework has at least this rank;
so the flat lifted picture over a general picture of a connected graph is short of the deficiency
rank by `def_2(G) − def_d(G)`, and when the two deficiencies are equal the statement of
subsection 2 holds; the equality of the two does not depend on `d`.

**The nodes.**

- `lem:pencil-jj-chart` (mc 38): restate, without "in the chart". It takes
  `lem:pencil-jj-rescale` (mc 37, drop) as a step of its proof; `molecule-modelling.tex` cites
  that lemma once.
- `thm:pencil-jj-equality` (mc 42): keep.
- `cor:pencil-d-jj-flat` (pd 40): keep. It absorbs `cor:pencil-jj-flat` (mc 44).
- `rem:pencil-d-flat-class` (pd 41): keep.
- Drop: `lem:pencil-jj-embed-edges` (mc 40) and its note (mc 41).
- `rem:pencil-jj-count` (mc 43): move, to the overview's section 9 (item 10).

### 6. Dimension three

**The main line**: at `d = 3` a lifted picture has one height and lifted points in `K^4`; in the
overview the lifted point of `v` is its point `p_v`, the hinge of `uv` the line `p_u ∨ p_v`, and
the panel of `v` the plane through the lifted points of `N[v]`, with a normal `n_v`; this is a
pencil realization `(C', n, p)` with distinct points at adjacent bodies; the realization of
subsection 1 is its polar, and the two have one rank; so each result of the chapter at `d = 3` is
a statement of the overview's section 4, a list in the order of the chapter, as the exemplar's
last subsection lists its cases; the overview proves the flat rank by the flat split at `d = 3`;
lifted pictures lose nothing (`lem:pencil-lifted-lose-nothing`, a node of the overview).

**The nodes.**

- `lem:pencil-config-point-join-rank` (mc 9): keep.
- `lem:pencil-config-distinct-realization` (mc 11): keep, by a change of fate. It takes the plane
  normal of `def:pencil-configuration`, with its two pins.
- Drop: `lem:pencil-selector-plane-contains-nbhd` (mc 7), a sentence of that lemma's proof.

### 7. Examples and remarks

**The main line**: no later proof uses the subsection; the theta graph, with its lifting space,
its flat rank, its fold, and two heights at the 7-cycle in dimension four; `dim L(q) ≤ |V(G)|`,
and `3 + def_2(G) ≤ |V(G)|` with equality exactly when every body has degree two, with the count
of parameters of the lifted pictures against all molecular frameworks; one remark on the scenes
of scene analysis.

**The nodes.**

- `ex:pencil-theta` (mc 27): keep.
- `lem:pencil-lifting-space-dim-le`, `cor:pencil-deficiency-count`, `rem:pencil-parameter-count`
  (item 14): keep. They are here as item 14's first node, `lem:pencil-closed-nbhd-det`, is in the
  last subsection of the realizations chapter.
- `rem:pencil-maxwell-cremona` (mc 28): move, to the overview's section 9 (item 10).

## The groups, one commit each, in landing order

Sizes are source lines of the old files (`main-component.tex` 164 to 1,728, `pencil-d.tex` 71 to
626 and 843 to 1,191, `pencil.tex`), 2,477 in all; the work log has "about 2,400".

| group | subsections | rows | old lines |
|---|---|---|---|
| 1 | 1, with the note on the ambient sets, and the two nodes of 6 | mc 1 to 7, 9 to 12; pd 12 to 14, 36; `pencil.tex` | about 600 |
| 2 | 2 | mc 8, 15 to 20, 22 to 26; pd 15, 16, 19, 28 | about 415 |
| 3 | 3 | mc 13, 14; pd 17, 18, 22 to 27 | about 360 |
| 4 | 4 | mc 29 to 36; pd 37 to 39 | about 540 |
| 5 | 5 | mc 37 to 42, 44; pd 40, 41 | about 315 |
| 6 | 6 completed, and 7 | mc 27, 28, 43; item 14's three nodes | about 235 |

- **Group 1 has the two nodes of "Dimension three"**, as 35 (a) had two of the realizations
  chapter's: `def:pencil-configuration` is merged in this group, and the lemma that uses its plane
  normal moves with it. Group 6 writes the rest of that subsection, the list of the chapter's
  results at `d = 3`, once subsections 2 to 5 stand. The group may land in two commits (C9).
- **Every group**: reads both proofs before a merge; compares the pinned names before and after
  (`realizations.md`, L3 (8)); re-aims each absorbed label at every `\cref` and `\uses`, in the
  old files and the overview too; and keeps `scripts/check-docstring-labels.py` at zero, which
  means Lean docstrings in the same commit and so a full `lake build` and `lake lint`. About 110
  docstring mentions name a label that a group absorbs or drops (the largest:
  `lem:pencil-condition-linear` 11, `thm:pencil-flat-rank` 9, `lem:pencil-jj-embed-edges` 9).
- **The largest sets of citations to re-aim**, counted in the three old files and the overview:
  `def:pencil-lifted-rank` 44, `lem:pencil-lifted-one-witness` 26 (group 2);
  `def:pencil-configuration` 16, `lem:pencil-condition-linear` 17 (group 1);
  `cor:pencil-jj-flat` 15 (group 5); `thm:pencil-flat-rank` 9 (group 4).
- **The pins.** Design doc §9.1, decision 1, puts both pins of a merged pair on one node, and
  principle D allows three. More meet at five nodes of subsections 1, 2 and 4: C8 says which
  stay. A node with two or three pins has their roles in a source comment above the
  `\lean` line.
- **The labels.** A subsection takes the every-dimension label of the old subsection that it
  replaces, when its group lands: `sec:pencil-d-carrier` (1; `sec:pencil-main-component-route`
  went with the sketch), `sec:pencil-d-stable` (3), `sec:pencil-d-flat` (4, absorbing
  `sec:main-component-flat`), `sec:main-component-jj` (5). Subsections 2, 6 and 7 have none
  until item 12's table. `sec:pencil-d-induction` stays with item 7's text.
  **Changed by group 1** (*Group 1, first commit*, call 4): `sec:main-component-carrier` is not
  absorbed by subsection 1. It stays on what is left of the old subsection, whose twelve
  citations are of its paragraph on scene analysis and of nodes of groups 2, 3 and 6, until
  group 6 writes the remark and re-aims them. An old label is re-aimed by the group that takes
  the last text it is cited for.
  **Group 6**: `sec:main-component-carrier` and `sec:pencil` are gone, and their citations are
  re-aimed (*Group 6*, the labels).
- **What a group leaves in an old file** stays under a heading and a short lead-in that names the
  item it is for, as item 5 left `sec:pencil-d-nondegenerate`.
- **The last group** removes what is left of this chapter's text in the old openings, and
  `pencil.tex` with its line of `chapter/main.tex` (C7), re-aiming `sec:pencil` (four
  citations).

## Fates changed from the table

1. **`lem:pencil-config-distinct-realization` (mc 11): merge to keep**, as a node of "Dimension
   three". The table merges it into `lem:pencil-d-config-realization` as its reading at `d = 3`.
   It is not the case `d = 3` of that lemma: its pin states that the lifted points are the points
   of a realization `(C', n, p)` whose hinges are the lines through them, which is the polar of
   the realization of the lemma in dimension `d`. Design doc §9.3 keeps a pair that is not a case
   as two nodes, and 35 (b) put the clauses pinned on the realization by points into a node of
   "Dimension three" (`lem:pencil-mutually-incident`), which the PI passed. The overview's
   `rlem:pencil-theorem-lifting` then names a node that states it.
2. **`lem:pencil-d-lifted-rank-three` (pd 16): keep to merge**, into the formalization note of
   `def:pencil-d-lifted-rank`, with its pin. Its statement is that two predicates of the
   formalization agree at one height; in the text there is one definition (*The main line*, rule
   (2): a node that exists only for the Lean's encoding is folded into the note). Five places of
   `pencil-d.tex` cite it.
3. **`lem:pencil-selector-plane-contains-nbhd` (mc 7): dropped in group 1 with the lemma that
   uses it**, as the table has it, but as a sentence of the proof of
   `lem:pencil-config-distinct-realization`, not of `lem:pencil-condition-linear`, whose merged
   proof does not use the plane normal.
4. **`lem:screw-embedding-rank` (pd 24): keep**, the PI's (2026-12-08), recorded here with the
   others.

Not changed, and seen: `def:pencil-weighted-lifting-system` (mc 21),
`lem:pencil-d-contract-magnified-rank` (pd 20) and `lem:pencil-d-join-independence-open` (pd 21)
are in subsections that this chapter empties, and their fates name the contraction and the
chains. They are item 7's, and stay in the old files. `rem:pencil-maxwell-cremona` and
`rem:pencil-jj-count` are item 10's: group 6 moves each to the overview's section 9 if that
section then has its content, and otherwise leaves it in an old file for item 10.

## The notation, for every group

The symbols of the realizations chapter and of the exemplar hold: `(C, b, Π)`, `R(G, C)`,
`Z(G, C)`, `C(x, y)`, `N[v]`, `T` for a set of bodies, `S` for a motion. For this chapter:

| object | written | not |
|---|---|---|
| a picture, its point at `v` | `q`, `q_v = (x_v, y_v)`; `(q_v, 1)` for the vector `(x_v, y_v, 1)` | "homogeneous picture point" as a term |
| heights | `z = (z^1, …, z^{d−2})`, `z^i_v` | |
| the lifting space, its tuples, the globally affine heights | `L(q)`, `L(q)^{d−2}`, `Aff(q)` | `L_G(q)` unless two graphs are compared |
| a lifted picture, its lifted point at `v` | `(q, z)`, `b_v`; flat: `(q, 0)` | "configuration"; `p_v`, which is the point of `v` at `d = 3` (subsection 6) |
| its rank | `rank(q, z)`, defined once as `rank R(G, C)` for the panel-hinge framework `C` with normals `b` | "target", "attains", `tgt` |
| the affine function of a height at `v` | `h_v` (`h^i_v` for the `i`-th height) | `h` for the inverse transpose of a map `g`, as the exemplar has it |
| the map of the affine heights at `v`, the span of the lifted points of `N[v]` | `σ_v : K^3 → K^{d+1}`, `Π_v`; `U` for a span in a proof | `S` for a span |
| the projection to the picture | `φ : K^{d+1} → K^3`, the overview's letter (group 1) | `π`, beside `π_v` for a panel |
| the embedding, the screw embedding | `ι`, `ψ` (group 3); heights with zero heights appended, `(z', 0)` | `φ` for the screw embedding, as the old text has it |
| the lifting planes | `F(q)`, families `h = (h_v)` | |
| the planar framework of `q` | the lifted picture of `q` in dimension two, with no height, and `rank(q)` (C4) | `P_q`, as `P` is a partition |
| polynomials | lower-case letters; none is `D`, `P`, `Z` or `g`; `f` in the picture and `r` in the heights (group 2) | `D` (the dimension of the screw space), `Z(q)` beside `Z(G, C)` |
| the graphs of the induction | "a simple connected graph whose bodies all have degree at least two" | "the standing hypotheses" |
| a picture at which `dim L(q)` is least | a regular picture (group 2; C6 as the PI changed it) | "main picture", `ℓ_0`, `U` |

## The debts, and the group that pays each

- **The note on the ambient sets** (group 1), at the end of subsection 1, one labelled
  formalization note: heights, pictures and families of planes are maps on a fixed set of bodies
  that contains `V(G)`; a height of `L(q)` vanishes off `V(G)`, and a family of `F(q)` is free
  there, with the count that cancels in every rank; a framework has an element of the screw space
  at every edge label; the equality of subsection 5 relabels the edges, as Katoh and Tanigawa's
  theorem is formalized with spare labels (`rem:fresh-edge-supply`); `|V(G)|` is a count of a
  finite set (`realizations.md`, L1: "finite" in `lem:pencil-feasible-hub-conditions`, "at least
  four members", `|V(G)|` for an infinite `G`). Groups 4 and 5 cite it.
- **The overview's section 8** (group 1; C3): its sentence "A lifted picture in dimension
  `d` has a picture `q` of `G` and `d − 2` heights …, each in the lifting space `L(q)`" is changed
  with the definition, and listed for the PI.
- **From item 28** (group 1; the PI, 7.2): the note after `lem:pencil-d-nonsimple-case`, in
  `pencil-reduction.tex`, on why the formalization lets `S(w)` be free, is to point at the note on
  the ambient sets for the fixed set of bodies. It cites `sec:molecular-rigidity-matrix-blocks`
  until that note exists.
- **From item 5** (groups 1 and 6): `pencil.tex` is one subsection, the sketch of lifting
  (`sec:pencil-main-component-route`). Group 1 cuts the sketch, and group 6 removes the file
  (C7).
- **From item 21** (group 3): `lem:screw-embedding-rank` stays with the embedding, beside the two
  lemmas that cite it (the PI, 2026-12-08; the table: move).
- **From item 5, corrected** (group 1): the note after `lem:pencil-d-point-configuration`, in
  `pencil-realizations.tex`, on labels that are not edges (the table's row pd 7). Since 35 (b) it
  is a note on a departure, with its reason, and it cites the note after
  `def:pencil-d-realization` for the labels that are not edges. It cannot merge into the ambient
  note; the two notes of that chapter cite the ambient note for the fact.
- **From item 35 (a)** (group 3; `realizations.md`, *The rebuild, (a)*, *For the later
  commits*): the definition is stated from `d = 3`, and the sentence on dimension two goes to
  `lem:pencil-d-embed-realization`, which takes `2 ≤ d'`. The old opening of `pencil-d.tex` has
  it: there the flat of a body is empty, and a pencil realization is a hinge-coplanar one.
  `exists_hasPencilPlaneRealization_one_iff` is pinned there only if a pin of the node goes.
- **MERGE's list (a)**, four pairs: the flat corollaries (group 4), the lemma that one lifted
  picture suffices (group 2), the collineation and the changes of the heights (group 3).
- **The mark on `lem:pencil-d-lift-realization`** (§9.1, decision 5 (c); the work log had it with
  item 6 "if that node lands here"): the node is of the lifts of nondegenerate realizations, and
  lands in item 9, with its mark. Nothing of it is here.
- **The sources.** The old text has about 230 lines on scene analysis and its sources (Whiteley,
  Sugihara, Crapo and Ryan, Crapo and Whiteley, Jackson and Jordán), sixty of them at the head of
  `sec:main-component-jj`. A credit stays, in one sentence, at the node it credits, and is never
  cut without that sentence (C10). Before a comparison is cut, its group checks that the
  overview's section 9 tells it, and that each `\cite` key in it is still cited (`lint.sh`, check
  2).
- **`pencil-theorem.tex`** (each group, for its rows): the table of "Where the details are", the
  paragraphs "Other proofs in the later chapters" and "The two forms in the later chapters", and
  the dictionary, where they name a node or a subsection that the group moves; the words stay
  until item 10.
- **The docstrings** (the last group, or a commit after it): the module docstrings that name
  `main-component.tex` or `pencil-d.tex` for a node that is now here.

## Group 1, first commit: "Lifted pictures" (item 6, 2026-12-19)

Group 1 lands in two commits, decided at the start (C9). This one has subsection 1 with its
merges. **The second has** the note on the ambient sets, with the debts of items 5 and 28, and the
two nodes that open "Dimension three", with what this commit leaves of
`def:pencil-configuration` and `lem:pencil-selector-plane-contains-nbhd`.

The subsection is 313 lines and 2,417 words, under the label `sec:pencil-d-carrier`. It replaces
428 lines of the three old files (193 of `main-component.tex`, 187 of `pencil-d.tex`, 48 of
`pencil.tex`), which keep 60 new lines of lead-ins and re-aimed citations. The account is of
nodes, pins and statements.

**The main line**, in its order: a picture and when it is admissible, with why a general picture
is; a height, `L(q)` and `Aff(q)`, of dimension three; a lifted picture `(q, z)` from `d = 2`, its
lifted points `b_v` and `rank(q, z)`, with the planar framework at `d = 2`; the lifted points of
`N[v]` span a three-dimensional `Π_v` exactly when the heights are affine on `N[v]`; then
`(C, b, Π)` is a pencil realization with independent normals at adjacent bodies, of rank
`rank(q, z)`. Off it: two formalization notes.

**C4, checked before the definition was stated from `d = 2`.** The body of
`pencilConfigPointGrade` is the vector with coordinates `x_w`, `y_w`, the heights and `1`, so
with no height it is `(x_w, y_w, 1)`. The tree has this as a compiled statement,
`pencilConfigPointGrade_eq_pencilPicturePoint` (its proof is by cases and `rfl`), and the proof
of the flat rank in `Grade/Flat.lean` uses it to rewrite the framework at no height as the
framework with the normals `(x_w, y_w, 1)` that `lem:pencil-lifting-planes-motions` pins. No
`lake lean` witness was run: the claim is the statement of a declaration that builds. The lemma
stays pinned at the definition.

**Where the nodes and the pins went.** Each restated statement was read against the body or the
statement of its pins, and each proof re-derived against the statement as it now stands.

- **`def:pencil-admissible-picture`**, "Admissible picture", for a multigraph; `(q_v, 1)` is
  introduced here. Two pins as before. Against the body of `Graph.IsAdmissiblePicture`: its two
  conditions are the statement's. The cheapest witnesses: every picture of a graph with no body
  is admissible, and none is at a loop or at a body with fewer than two neighbours, which the
  paragraph after the definition says, with why a general picture is admissible otherwise.
- **`def:pencil-lifting-space`**, with `h_v` and `Aff(q)`; two pins. Against the bodies of
  `Graph.liftingSpace` and `Graph.affineLifts`: the Lean's heights vanish off `V(G)`, which the
  note says.
- **`lem:pencil-lifting-space-affine`**, "The globally affine heights"; three pins as before.
- **`fmlnote:pencil-lifting-space`** moved as it was, after that lemma. The second commit writes
  it as the note on the ambient sets.
- **`def:pencil-d-configuration`**, "Lifted picture": from `d = 2`, with any heights (C3, C4),
  the lifted point `b_v` and `rank(q, z)`. It absorbs the lifted point of
  `def:pencil-configuration`. **Four pins**, by the second clause of C8: `pencilConfigPointGrade`;
  `pencilConfigPoint`, the definition at `d = 3`, which the nodes at `d = 3` reach; with no height,
  `pencilConfigPointGrade_eq_pencilPicturePoint`; with one height,
  `…finrank_span_rigidityRows_ofNormals_pencilConfigPointGrade_one`. Unpinning either of the last
  two leaves an edge of the definition with no Lean basis (to `def:pencil-admissible-picture`; to
  `def:panel-hinge-framework` and `def:rigidity-matrix`). The pin that went:
  `pencilConfigPointGrade_eq_pencilConfigPoint`. A note says that the formalization has two
  definitions of the lifted point, and why.
- **`lem:pencil-d-condition-linear`**, "The lifted points of a closed neighbourhood". It absorbs
  `def:pencil-d-affine-heights-map` (the map `σ_v` is in the statement) and
  `lem:pencil-condition-linear`, its case `d = 3`: there `Π_v^⊥` is spanned by
  `n^1 = (a^1, c^1, −1, e^1)`, which is the old lemma's vector `(a, b, −1, c)`. **Three pins**:
  the last sentence, `…mem_liftingSpaceGrade_iff_finrank_span_closedNbhd_le`, which calls the
  statement at one body; at `d = 3`, `…exists_smul_eq_interpolant`, the one pin of the old lemma
  that other proofs reach; and `gradeSigma`, the map, which the pins of five other nodes reach. Five
  pins went. The proof is the old one in dimension `d`, with `φ` for the projection; its
  paragraph on the proof at `d = 3` is cut. Its `\uses` of `lem:pencil-d-config-realization` is
  dropped: the edge rested on a helper that is no longer pinned, the text does not use that
  lemma, and that lemma's proof now uses this one.
- **`lem:pencil-d-config-realization`**, "A lifted picture is a pencil realization": `(C, b, Π)`
  with `C` the panel-hinge framework of the lifted points, its rank `rank(q, z)`, and the
  deficiency rank as a consequence. Against its two statements: they are for every number of
  heights, and the text says `d ≥ 3`, as pencil realizations are defined from there. **Three
  pins**: the realization, that `G` has one at the deficiency rank, and that two lifted points
  over distinct points are independent. Two helpers went, whose docstrings already said "a step
  of".
- **`lem:pencil-picture-local`** is dropped (§9.1, decision 3), with its lead-in. Nine places
  lost the citation, each a `\uses` entry or a parenthesis after a sentence that stands without
  it.
- **`def:pencil-configuration`** stays in `main-component.tex` for the second commit, restated as
  "The plane normal of a lifted picture in dimension three", with its two pins on the normal and
  `\uses{def:pencil-d-configuration}`.

**The pins that went** (C8), ten, 1224 to 1214: `pencilConfigPointGrade_eq_pencilConfigPoint`;
`gradeSigmaPerp`, `dotPerp_range_gradeSigma`,
`…finrank_span_pencilConfigPointGrade_closedNbhd_le_iff`,
`…span_pencilConfigPointGrade_closedNbhd_eq_range` and `…mem_liftingSpace_iff_coplanar`;
`linearIndependent_pencilConfigPointGrade_of_linearIndependent_pencilPicturePoint` and
`finrank_span_pencilConfigPointGrade_closedNbhd_le`; `Graph.isAdmissiblePicture_congr` and
`Graph.liftingSpace_congr`.

**Left with neither a pin nor a caller**, reported to the coordinator and not deleted:
`dotPerp_range_gradeSigma`, with `gradeSigmaPerp` and the three lemmas on it, which only it
calls; and `Graph.IsAdmissiblePicture.mem_liftingSpace_iff_coplanar`. Both were pinned and had no
caller before. The clause of the lifting lemma on `Π_v^⊥` in dimension `d` is the first; only
its case `d = 3` is pinned, and used.

**`scripts/blueprint-deps.py`, against the parent**: nodes 759 to 756; pins 1224 to 1214; nodes
with four pins or more 36 to 34; missing edges 26 to 23; `\uses` with no Lean basis 176 to 170;
reached only through another pinned node 109 and 109; pins that nothing reaches 220 to 215. No
missing or unbacked edge is new: three unbacked edges are the parent's with the absorbed label
replaced. The three missing edges that went were from nodes at `d = 3` to
`def:pencil-d-configuration`, which `def:pencil-lifted-rank` now uses.

**Citations.** `lem:pencil-condition-linear` is `lem:pencil-d-condition-linear` at thirteen
places (six of `main-component.tex`, four of `pencil-d.tex`, three of the overview).
`def:pencil-configuration` is `def:pencil-d-configuration` at eight, where the lifted points are
meant: the opening's list, `def:pencil-lifted-rank`, `lem:pencil-lifting-restrict`,
`def:pencil-ear-data`, `lem:pencil-ear-data`, `lem:pencil-ear-data-open`,
`lem:pencil-lifted-two-hubs-obstruction`, the proof of `thm:pencil-flat-rank`. Four citations
of the plane normal stand. `def:pencil-d-affine-heights-map` is the lemma at one place.

**`pencil-theorem.tex`.** Section 8, two sentences (C3), which the PI has not read: a lifted
picture in dimension `d` "has a picture `q` of `G` and `d − 2` heights", without "each in the
lifting space `L(q)`"; and the heights for which the lifted points of every closed neighbourhood
span a plane are those in `L(q)`, with "With heights in `L(q)`" before the realization. The title
of `rlem:pencil-theorem-lifting` and two places of the proof of `lem:pencil-lifted-lose-nothing`
cite the lemma in dimension `d`. One row of "Where the details are" names
`sec:pencil-d-carrier`.

**The old files.** `sec:main-component-carrier` keeps its label, a lead-in, its paragraph on scene
analysis and the nodes of the second commit and of groups 2, 3 and 6. The old subsection of
`pencil-d.tex` has a lead-in and no label; the paragraph on Whiteley's and Crapo and Ryan's
lifts and the one on the hinges stay there for group 6. `sec:pencil-d-induction` has lost its
lemma. `pencil.tex` is its opening paragraph, which points at this chapter for the sketch.

**Cut**, by rule (1): the old opener's paragraph on the idea, and the sketch of `pencil.tex`; the
lead-ins of the three old lemmas; "homogeneous picture point" as a term; the map `σ` as a node,
with its paragraph; the comparison of the lifting lemma's proof with the proof at `d = 3`; the
paragraph on pictures of a larger set of bodies. **Credits kept at their nodes** (C10): the name
"lifting space" (Whiteley's survey); the trivial scenes and their dimension (Whiteley, twice);
the linearity of the equations of scene analysis (Whiteley, Sugihara); that no face is vertical
(Whiteley).

**Lean, docstrings only**, six files of `Pencil/Grade` and `Pencil/MainComponent`: the mentions
of the three labels that are gone, the leads of the declarations whose pin moved or went, and the
chapter file that three module docstrings name. `scripts/check-docstring-labels.py` is at 0. The
full build rebuilt the six modules and no importer, with no warning; `lake lint` passed.

**The builder's calls, for the PI's read.**

1. *Two commits* (C9), cut where the plane normal is: this one leaves it a node of the old file.
2. *`def:pencil-d-configuration` has four pins*, one over principle D's three, by the second
   clause of C8.
3. *The pins of the lifting lemma*: the statement for all bodies, the vector at `d = 3`, the map.
   Its clause on `Π_v^⊥` is stated in dimension `d`, where only the case `d = 3` is pinned and
   used.
4. *`sec:main-component-carrier` stays on the old heading* until group 6, a change to call 15,
   which the coordinator has not seen (*The groups*, the labels).
5. *The letters*: `φ` for the projection, as in the overview; `U` for the span in the proof;
   `(q_v, 1)` for the vector of a picture point.
6. *The planar framework of `q` is named in the paragraph after the definition*, with
   `rank(q)` (C4), and the two sentences at `d = 3` follow it there (call 2 of the outline).
7. *That a general picture is admissible is prose*, after the definition, with the parabola. Its
   Lean (`Graph.exists_isAdmissiblePicture`, `Graph.IsAdmissiblePicture.exists_mvPolynomial`) is
   not pinned, as before.
8. *The titles* of the six nodes, none with "in every dimension".
9. *Scene analysis in this subsection is eight sentences, each at the node it credits*; the
   comparisons wait for the remark of subsection 7.
10. *The subsection ends on a paragraph of two sentences*: the polar form of the realization, and
    that its rank is at most the deficiency rank.

**For the second commit.** The note on the ambient sets replaces `fmlnote:pencil-lifting-space`
in place; the lifting lemma's source comment cites that note for the heights that vanish off
`V(G)`. `def:pencil-configuration` and `lem:pencil-selector-plane-contains-nbhd` fold into
`lem:pencil-config-distinct-realization`; four citations of `def:pencil-configuration` are left
(the `\uses` of `lem:pencil-selector-plane-contains-nbhd` and of
`lem:pencil-lifted-conjunct-three`, and two sentences on the plane normal), and `Chart.lean`
names it twice.

**For the later groups.** Group 2: `Graph.liftingSpaceGrade`, the space `L(q)^{d−2}`, is pinned at
`def:pencil-d-lifted-rank`, and two lemmas of subsection 1 use that definition for the notation.
Item 9: three places of `sec:main-component-statements` cite the lifting lemma with the letters
`(a, b, −1, c)` of its old statement at `d = 3`. Group 6: `pencil.tex` is titled "a sketch" and
has none.

## Group 1, second commit: the note on the ambient sets, and two lemmas of "Dimension three" (item 6, 2026-12-19)

With this commit group 1 is landed. `pencil-lifting.tex` is 593 lines: "Lifted pictures" ends
with the note on the ambient sets (48 lines, under `fmlnote:pencil-lifting-space`), and
"Dimension three" has its first two nodes, with a lead-in and two paragraphs after them (131
lines with its opener; group 6 adds the list of the chapter's results at `d = 3`).
`main-component.tex` loses 128 lines. The account is of nodes, pins and statements.

**The note on the ambient sets.** It says what the text has and what the formalization has (one
fixed set of bodies and one of edge labels for every multigraph), why (a multigraph, its
subgraphs and its contractions then have one space of heights and one of motions), and five
consequences, each a paragraph: a height of `L(q)` is zero outside `V(G)`; a motion and a family
of `F(q)` are arbitrary at a body outside `V(G)`, which changes no rank and adds three to
`dim F(q)`; a framework has an element at every edge label, so the frameworks of
`lem:pencil-d-config-realization` and `lem:pencil-config-point-join-rank` have a fixed nonzero
one at a label that is not an edge; `lem:pencil-jj-chart` has the hypothesis of a spare label and
`thm:pencil-jj-equality` relabels; `|V(G)|` and `|N[v]|` are counts that are zero for an infinite
set. Read on the Lean for it: the body of `Graph.liftingSpace`; the statement of
`Graph.finrank_liftingPlanes`, which is `3|V(G)^c| + dim L(q)`; the body of
`pencilConfigFramework`; the hypothesis of the pin of `lem:pencil-jj-chart`, and the first lines
of the proof of the pin of `thm:pencil-jj-equality`. Taken from text already checked: the second
framework, from the note after `lem:pencil-d-point-configuration` (35 (b)); that a motion has a
screw at every body of the fixed set, from the note after `lem:pencil-d-nonsimple-case` (item
28) and the proof of `lem:screw-embedding-rank`. It replaces the notes mc 4 and mc 10. The notes
mc 16, mc 31 and mc 39 are still in the old files with their nodes: their groups delete them and
cite this note.

**The debts.** *Item 28*: the note after `lem:pencil-d-nonsimple-case` cites this note for the
fixed set of bodies, where it cited `sec:molecular-rigidity-matrix-blocks`, which this note
cites. *Item 5, as corrected*: the note after `def:pencil-d-realization` has one more sentence,
which points here for the fixed sets; the note after `lem:pencil-d-point-configuration` cites
that note already. Both chapters were read by the PI, and the two places are on the work log's
list of prose not read.

**Where the nodes and the pins went.**

- **`lem:pencil-config-point-join-rank`**, "The lines through the lifted points": the framework
  `C'` with `C'_e = p_u ∨ p_v`; `rank R(G, C') = rank(q, z)`, for every picture, as the pin has
  it; and over an admissible picture `p_u` and `p_v` are independent at every edge and `C'_e` is
  the extensor of the line through them, where the pin says that `C'_e` is nonzero. Three pins
  as before. Its `\uses` has `def:pencil-d-configuration`, where the rank is now defined, for
  `def:pencil-lifted-rank` (an edge with no Lean basis), and `def:pencil-admissible-picture`.
- **`lem:pencil-config-distinct-realization`**, "The lifted points as the points of the bodies".
  It takes the plane normal of `def:pencil-configuration`, which its statement defines: `n_v`
  with `n_v · x = det(p_{w_1}, p_{w_2}, p_{w_3}, x)` for three members of `N[v]` at points not on
  a line. The statement: `n_v` is nonzero and `n_v^⊥` is the plane through the lifted points of
  `N[v]`; `(C', n, p)` is a pencil realization, with `p_u` and `p_v` independent at every edge,
  of rank `rank(q, z)`. **Three pins**: the realization, `pencilNormalOfPicture` and
  `pencilNormalOfPicture_ne_zero_iff`. Against the first: its three bodies are named by a map
  `sel` with exactly the statement's hypothesis, its normals are those vectors (by
  `dotProduct_cross₃`, `cross₃ x y z · w = det[x, y, z, w]`), and its points are the lifted
  points. The independence at an edge and the rank are the first lemma's, which the statement
  cites. The proof is re-derived: `lem:pencil-selector-plane-contains-nbhd` is three sentences
  of it (the lifted points of `N[v]` lie in the image of a linear map of `K^3`), as its Lean has
  it, so the proof does not use the lifting lemma.
- **`def:pencil-configuration`** and **`lem:pencil-selector-plane-contains-nbhd`** are gone. The
  two citations of the first that were left (the `\uses` of `lem:pencil-lifted-conjunct-three`,
  one sentence of the proof of `lem:pencil-generic-steer`) are of
  `lem:pencil-config-distinct-realization`.
- **After the two lemmas**, two paragraphs of text: `(C', n, p)` has distinct points at adjacent
  bodies and is the realization of `rlem:pencil-theorem-lifting`; and the realization
  `(C, b, Π)` of `lem:pencil-d-config-realization` is its polar, as `b = p`, `Π_v = n_v^⊥` and
  `C_e = C(p_u, p_v) = *(p_u ∨ p_v)` (`lem:polarity-join`, `lem:pencil-d-agrees-three`,
  `lem:pencil-self-dual`).

**The pin that went** (C8), 1214 to 1213:
`dotProduct_pencilNormalOfPicture_eq_zero_of_mem_closedNbhd`, which the realization's proof
calls. No declaration is left with neither a pin nor a caller.

**`scripts/blueprint-deps.py`, against the parent**: nodes 756 to 754; pins 1214 to 1213; nodes
with four pins or more 34 and 34; missing edges 23 and 23; `\uses` with no Lean basis 170 to 169
(the edge of the first lemma to `def:pencil-lifted-rank`); reached only through another pinned
node 109 and 109; pins that nothing reaches 215 and 215. No missing or unbacked edge is new.

**C12.** In the proof of `lem:pencil-d-condition-linear`, `φ` "is the projection to the first,
the second and the last coordinate", with its formula, and "the first, the second and the last
coordinate of `σ(ξ, η, ω)` are `ξ`, `η` and `ω`".

**Cut**: the paragraph after the old definition of the plane normal, whose facts are in the
second lemma's statement and proof; the choice of three bodies as a sentence of the old lemma,
now its hypothesis.

**Lean, docstrings only**, three files (`Pencil/Chart.lean`, `MainComponent/Carrier.lean`,
`MainComponent/Configuration.lean`): the three labels that are gone, and the leads of the two
declarations on the plane normal, whose pin moved. `scripts/check-docstring-labels.py` is at 0.
The full build rebuilt the three modules and no importer, with no warning; `lake lint` passed.

**The builder's calls, for the PI's read.**

1. *The note is at the end of "Lifted pictures"* (call 12 of the outline), in six paragraphs, and
   has the facts for nodes of later subsections (the lifting planes, the dimension of the
   lifting space), so that their groups cite it and add nothing.
2. *The note gives a reason for the fixed sets*, one sentence.
3. *Two places change in chapters that the PI has read*: a citation in the reduction chapter, a
   sentence in the realizations chapter.
4. *The letters of "Dimension three"*: `p_v` for the lifted points, as in the overview; `n_v` for
   the normal of the plane through those of `N[v]`; `C'` for the framework of the lines;
   `w_1`, `w_2`, `w_3` for the three chosen bodies, as `b` is the letter of the normals.
5. *The first lemma says that `p_u` and `p_v` are independent*, and that `C'_e` is the extensor
   of their line, for the pin's "nonzero".
6. *The plane normal is defined in the second lemma's statement*, which has its two pins.
7. *That the realization of subsection 1 is the polar is text after the lemmas*, a derivation in
   three sentences, and not a node.

**For group 6.** The opener of "Dimension three" promises each result of the chapter at `d = 3`
beside the overview's statement. Two paragraphs of the old text on these two lemmas are still
after `def:pencil-lifted-rank` in `main-component.tex`: why the normals of a lifted picture are
its lifted points and not the plane normals, and Whiteley's polar reading of scenes.
**For group 2.** The note of the lifting system (mc 16) says that the formal system requires its
heights and coefficient vectors to vanish outside `V(G)`. The note on the ambient sets has this
for the heights only.

## The PI's read of group 1, and the remark "Why lifted pictures" (2026-12-20)

**PI, 2026-12-20:** at the open of a session:

> Let's continue the work on 45d. I've read pencil-reduction.tex's new "Dimension three" section,
> the newly rewritten sections of pencil-lifting.tex, and the small changes in pencil-reduction.tex.
>
> One thought while reading pencil-lifting is that the appearance of liftings in this proof was
> originally rather unexpected to me, but perhaps I'm not aware of the historical context here.
> Perhaps we might add some comments in the chapter introduction or one of the subsections
> commenting on this? E.g. if there's some intuition for why this would be used or if there were
> suggestions / hints in the existing literature, etc.

So the PI has read group 1 of this chapter, the reduction chapter's subsection "Dimension three"
(the work log's item 36) and the small changes of that chapter, with one point, the thought.
**The coordinator's readings, not the PI's words.** (1) The PI did not say "passed"; no other
point was raised, so the calls of the outline and of group 1's two commits stand until the PI
says otherwise. (2) Not said to be read: the two sentences of the overview's section 8 (C3), and
the sentence added to the note after `def:pencil-d-realization`.

**What was done (one text commit, 2026-12-20).** A remark, `rem:pencil-why-lifting`, "Why lifted
pictures", at the end of "Lifted pictures", before the note on the ambient sets, and a clause of
the opening's paragraph on the order of the subsections that names it. Four paragraphs:

1. *A lifted picture is a pencil realization in coordinates.* A pencil realization with
   independent normals at adjacent bodies is given by points `b_v` with a plane `Π_v` through
   those of each `N[v]` (`lem:pencil-d-mutual-incidence`, `lem:pencil-d-point-configuration`); a
   lifted picture gives them by a projection and `d − 2` omitted coordinates; at `d = 3` the
   converse, up to a projective transformation (`lem:pencil-lifted-lose-nothing`, applied to the
   polar, whose points are the `b_v`).
2. *The coordinates make the condition linear.* The normals of a panel-hinge framework are any
   vectors, those of a pencil realization are not, so one must say which pencil realizations an
   induction on the rank is about; over a fixed admissible picture the condition is linear in
   the heights, the induction is about a general picture with general heights in `L(q)`, and one
   lifted picture suffices at each step.
3. *At zero heights the rank is known from the plane*: `(q, 0)` has rank
   `D(|V(G)| − 1) + 3 − dim L(q)`, short by `def_2(G) − def_d(G)` at a general picture; its
   motions modulo the constant ones have dimension `dim L(q) − 3` (from the rank), and the flat
   split identifies them with `L(q)` modulo `Aff(q)`; at `d = 3` over the reals `(q, tz)` is
   `(q, 0)` displaced along a motion (the overview's section 4 has this sentence), exactly and
   not to first order, as the condition is linear.
4. *The literature.* Liftings correspond to stresses (Maxwell–Cremona) and to the motions of a
   plane framework of plates (Whiteley's correspondence); two places near the use here: a lifting
   is an infinitesimal motion of the panel structure on the flat picture (Crapo and Whiteley
   1982, Example 4.4; Whiteley 1982, p. 14); Whiteley 1989, Theorem 5.4, the plane analogue for
   isostatic frameworks, proved by a matroid of the kind the paper introduces for scene analysis,
   with his remark that the methods do not extend to space (pp. 93–94). And: in the sources read,
   liftings are not used to construct hinge frameworks in space (`notes/pencil-scenes/lineage.md`,
   Q3's verdict).

**Read on the PDFs for it** (2026-12-20): Whiteley 1982 p. 14, the page image; Crapo and Whiteley
1982, Example 4.4 (pp. 72–73); Whiteley 1984 §§5.1 to 5.3 (pp. 287–289); Whiteley 1989 §5
(pp. 87–94: Theorems 5.1, 5.2 and 5.4, the Remark and the Conjecture of p. 93, and p. 94). The
statements of the seven nodes of later groups that the remark cites were read in the old files.

**A correction made in the draft.** It said that the normals of a pencil realization "are not in
general position, as those of Katoh and Tanigawa's theorem are". In the blueprint general position
is that every two normals are linearly independent (`def:panel-general-position`), which the
lifted points over distinct picture points satisfy. The remark says instead that any vectors are
the normals of a panel-hinge framework and that those of a pencil realization are not arbitrary.

**The coordinator's calls, for the PI.** (1) *A remark, not the opening*: the opening is the
roadmap alone (principle F, *The opening*, rule (1)), and the realizations chapter has "Why a
`(d−3)`-flat" as a remark after its definition (35 (a), passed). The PI offered "the chapter
introduction or one of the subsections". (2) *Four paragraphs in one remark*, 88 source lines,
where the two remarks of that kind in the realizations chapter have about twenty. (3) *The
overview is not changed*: whether its section 4 says the same at `d = 3` is put to the PI, and is
the work log's item 10 if so.

**Where lifted pictures entered the project**, told to the PI in the session and not in the
chapter, as a route's history is not in a chapter: the re-think of 2026-09-23
(`notes/pencil/W4-reopen-archive.md`, *The reformulation behind P1*, (F1) to (F3)), which read the
pencil configuration in an affine chart to have a parameter space on which a general point is
defined; the sources are Phase 44's (`notes/PencilScenes.md`).

**For the later groups.** *Group 2*: the remark has "an admissible picture at which `dim L(q)`
is least" in words; if the group defines a term for it (C6), the remark takes the term. *Group 4*:
the remark cites `lem:pencil-flat-split` for the heights as motions of `(q, 0)`; the subsection on
the flat lifted picture has the statement and Whiteley's credit, and does not repeat the remark.
*Group 5*: Whiteley 1989, Theorem 5.4, is cited in the remark; the old text at the head of
`sec:main-component-jj` cites it for the independent case, and that sentence, if kept, is at
`thm:pencil-jj-equality`. *Group 6*: the remark of "Examples and remarks" on the scenes of scene
analysis does not repeat it; the group re-reads the remark's seven citations of nodes that have
moved since.

## Group 2: "The general lifted picture" (item 6, 2026-12-20)

One commit. The subsection is 441 lines and 3,305 words, with no label until item 12's table. It
replaces 383 lines of the old files (`main-component.tex` 4,224 to 3,915, `pencil-d.tex` 5,513 to
5,439). The account is of nodes, pins and statements.

**The main line**, in its order: the statement that the induction proves; over an infinite field it
gives a pencil realization with independent normals at adjacent bodies; `L(q)` is the space of the
heights of the solutions of the lifting system `M(q)`, whose coefficients are polynomials in the
picture; a vector of the kernel of a matrix of polynomials extends by polynomials where the
kernel is no smaller; the regular pictures, and that a general picture is regular; one lifted
picture at the deficiency rank over a regular picture suffices; two polynomials that are each
nonzero somewhere on a linear space are nonzero together somewhere on it. Off it: one
formalization note, two paragraphs of credits.

**Read on the Lean before a statement was written**: the bodies of `Graph.HasLiftedRankGrade`,
`Graph.HasLiftedRank`, `Graph.liftingSpaceGrade`, `Graph.IsMinLiftingPicture` and
`Graph.liftingMatrix`; the statements of `Graph.hasLiftedRankGrade_one_iff`,
`Graph.hasLiftedRankGrade_of_exists` (with its proof, step by step), `Graph.hasLiftedRank_of_exists`,
`Graph.HasLiftedRankGrade.hasGradedDistinctPencilRealization`, `Graph.map_ker_liftingMatrix`,
`Graph.finrank_ker_liftingMatrix`, the three pins on the regular pictures,
`Matrix.exists_mvPolynomial_section_mulVec_eq_zero`, `MvPolynomial.exists_mem_eval_ne_zero₂` and
`PanelHingeFramework.exists_rankPolynomial_of_le_finrank_linking`; and, for the paragraph on the
order, the statements of `Graph.HasLiftedRankGrade.of_le`,
`Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le` and `cor:pencil-d-jj-flat`. No `lake lean`
witness was run: each claim is the body or the statement of a declaration that builds.

**Where the nodes and the pins went.**

- **`def:pencil-d-lifted-rank`**, "The general lifted picture has the deficiency rank", from
  `d = 2`, as the body is for every number of heights: a nonzero polynomial `f` in the picture
  such that every `q` with `f(q) ≠ 0` is admissible and has a polynomial `r` in the heights,
  nonzero somewhere on `L(q)^{d−2}`, with `rank(q, z) = D(|V(G)| − 1) − def_d(G)` at every
  `z ∈ L(q)^{d−2}` with `r(z) ≠ 0`. The rank is fixed and there is no parameter `r` for it, as in
  the Lean. The cheapest witnesses are in the text after it: at `d = 2` the statement is about the
  planar framework, and over a finite field `f` can vanish everywhere, so the statement can hold
  with no picture. It absorbs `def:pencil-lifted-rank` and, in its formalization note,
  `lem:pencil-d-lifted-rank-three`. **Three pins**: `Graph.HasLiftedRankGrade`,
  `Graph.HasLiftedRank` (the statement at `d = 3`, which the nodes at `d = 3` reach) and
  `Graph.hasLiftedRankGrade_one_iff`. The note says that the formalization has two statements, as
  it has two lifted points, and why.
- **`lem:pencil-d-lifted-rank-distinct`**, "A pencil realization from the general lifted picture",
  with `K` infinite and `d ≥ 3`; one pin, as before.
- **`def:pencil-lifting-system`**, a definition with a proof, as before: the equations
  `z_w = a_v x_w + c_v y_w + e_v`, `ker M(q)`, that the heights of the solutions form `L(q)`, and
  `dim ker M(q) = dim L(q)` over an admissible picture. Three pins as before. Its old note is gone.
  The note on the ambient sets has one more sentence, that the unknowns of the system are zero at a
  body outside `V(G)`.
- **`lem:pencil-polynomial-section`**: the statement in lower-case letters, with "if equality
  holds" for the Lean's `dim ker M(t_0) ≤ dim ker M(t)`, which under `f(t) ≠ 0` is the same. The
  proof is the old one, re-derived line by line, with the step that `E` is injective on
  `ker M(t)` written out.
- **`def:pencil-min-lifting-picture`**, "Regular picture": admissible, and
  `dim L(q_0) ≤ dim L(q)` at every admissible `q`, which is the body. Without `ℓ_0` and `U`.
- **`lem:pencil-lifted-main-picture-open`**, "A general picture is regular": at a regular `q_0`, a
  polynomial that is nonzero at `q_0` and whose non-roots are regular (no hypothesis on the field
  or on `G`, as its pin has none); with `K` infinite, `G` loopless and `|N[v]| ≥ 3` at every body,
  a regular picture exists, and a general picture is regular. Three pins as before.
  **`fmlnote:pencil-lifted-main-picture-open` is deleted**: the lemma has the two hypotheses that
  the note named, and states what each pin states.
- **`lem:pencil-d-lifted-one-witness`**, "One lifted picture suffices", from `d = 2`, with no
  hypothesis on the field. It absorbs `lem:pencil-lifted-one-witness`. **Two pins**, the lemma
  and its form at `d = 3`. Both proofs were read; the one at `d = 3` was the full one, and the
  other cited it. The proof is told once, in three steps, against the Lean proof: the rank (at
  most the deficiency rank over an admissible picture; a polynomial `s` in the normals off whose
  zeros it is at least that); heights `ẑ(q)` that are polynomial in the picture, one polynomial
  section for each height; the polynomials `f = f_0 f_1 ⋯ f_{d−2} · s(q, ẑ(q))` and
  `r(z) = s(q, z)`, which are the Lean's.
- **`lem:pencil-lifted-fibre-intersection`**, "Two polynomials on a linear space"; one pin.
- **Dropped**: `rem:pencil-lifted-main-component`, `thm:pencil-lifted-main-component` and its
  note. The theorem's three pins are pins of the three lemmas.
- **In group 1's nodes**: `def:pencil-lifting-space` has one more sentence, the notation `L(q)^m`,
  and the pin `Graph.liftingSpaceGrade` (three pins). `lem:pencil-d-condition-linear` and
  `lem:pencil-d-config-realization` no longer `\uses` `def:pencil-d-lifted-rank`, which they cited
  for that notation.

**The pins that went** (C8), 1213 to 1209: `Graph.mem_liftingSpaceGrade`, which has callers, and
the three pins of the dropped theorem, each still a pin of its lemma. Moved, not gone:
`Graph.liftingSpaceGrade`, `Graph.HasLiftedRank`, `Graph.hasLiftedRankGrade_one_iff`,
`Graph.hasLiftedRank_of_exists`. No declaration is left with neither a pin nor a caller.

**`scripts/blueprint-deps.py`, against the parent**: nodes 754 to 750; pins 1213 to 1209; nodes
with four pins or more 34 and 34; missing edges 23 to 12; reached only through another pinned
node 109 to 105; `\uses` with no Lean basis 169 to 162; pins that nothing reaches 215 and 215. No
missing or unbacked edge is new: two unbacked edges are the parent's with the absorbed label
replaced (`cor:pencil-flat-lifted-rank` to the lemma that one lifted picture suffices;
`lem:pencil-ear-hinge-span` to `def:pencil-d-configuration`). The eleven missing edges that went
were to `lem:pencil-d-lifted-rank-three` (five) and from the two nodes of `main-component.tex` that are
gone (six). Four
nodes of `pencil-d.tex` cited `def:pencil-d-lifted-rank` for `L(q)^{d−2}` alone and lost the edge
(`lem:pencil-d-ear-data`, `lem:pencil-d-embed-config-rank`, `lem:pencil-d-lifting-restrict`,
`lem:pencil-d-planes-meet`); each has `def:pencil-lifting-space`.

**Citations.** `def:pencil-lifted-rank` had 42. Twenty-one are `def:pencil-d-lifted-rank` (twenty
of `main-component.tex`, one of the overview). Ten, which cited it for the rank of a lifted
picture, are `def:pencil-d-configuration`, where group 1 defined the rank: eight of
`main-component.tex` (`lem:pencil-rank-scale-shift`, `thm:pencil-flat-rank`,
`lem:pencil-contract-magnified-rank`, `lem:pencil-ear-hinge-span` and one sentence of text) and
two of the overview. Two stood beside the label that takes their place and are removed (a
`\uses` entry of `lem:pencil-ear-data-open`, an entry of the overview's dictionary). Nine went
with their environments. `lem:pencil-lifted-one-witness` is
`lem:pencil-d-lifted-one-witness` at twenty-one places (the title of
`rlem:pencil-theorem-one-witness` among them), and six went with their environments.
`lem:pencil-d-lifted-rank-three`: its five citations in `pencil-d.tex` are removed, as the text
has one statement. `rem:pencil-lifted-main-component`: `intro.tex` cites
`def:pencil-min-lifting-picture`, and the two glossaries of the old chapters end at "We never form
it". `thm:pencil-lifted-main-component`: one `\uses` entry removed. `sec:main-component-carrier`:
the two openings of the old chapters cite `sec:pencil-lifting` for these nodes, and the overview's
table cites the lemma; eight citations are left for group 6, seven of scene analysis and one
in the old opening of `pencil-d.tex`.

**The term "regular picture"** (C6, as the PI changed it). It is defined at
`def:pencil-min-lifting-picture`, with the reason for the name in the text after it. It is used in
ten places of this chapter (the remark `rem:pencil-why-lifting` among them, with a gloss and the
definition's label), in two of the overview (the sentence after `rlem:pencil-theorem-one-witness`
and the dictionary of section 9), in `intro.tex` once, and, by substitution for "main picture",
in about 75 places of the two old chapters. Three sentences of `main-component.tex` that used `ℓ_0`
(`cor:pencil-flat-lifted`, `thm:pencil-jj-equality` and its proof) say the same in words.

**`rem:pencil-why-lifting`, re-read.** Its two sentences on this subsection are exact against the
restated statements: the induction is about a general picture with general heights in `L(q)`, and
one lifted picture at the deficiency rank over a regular picture suffices. One change, the term.

**`pencil-theorem.tex`.** Beside the citations and the term: nothing. Section 4 still says "the
general lifted picture of `G` has rank `r`", with a parameter that the definition it cites does
not have (also in section 8). It is item 10's.

**The old files.** `sec:main-component-carrier` has a lead-in that points here, the paragraph on
scene analysis and two paragraphs for group 6 (the first reworded at its head, as the definition
it followed is gone), the two lemmas of group 3, `def:pencil-weighted-lifting-system` with its
lead-in (item 7), and the two nodes of group 6. The old subsection of `pencil-d.tex` has a
sentence that gives the old words for the statement, and the nodes of group 3 and of item 7.

**Cut**: the old opener's paragraph on this subsection; the remark and the theorem on the main
component; `ℓ_0`, `U`, "main picture", "attains"; the vector bundle; the three Lean names in
`\texttt` in the old proofs. **Credits kept at their nodes** (C10): the equations of scene
analysis (Whiteley, Sugihara), at the lifting system; that the heights determine the planes
(Whiteley 1989, Theorem 3.1), in its proof; the generic degree of freedom (Whiteley 1984,
Definition 2.4), at the regular pictures. **A credit added**: the name "regular" is after the
regular points of Asimow and Roth 1978, read on the PDF (the definition of a regular point of a
smooth map, and of the edge function of a graph); no page is cited.

**Lean, docstrings only**, five files of `Pencil/Grade` and `Pencil/MainComponent`
(`Grade/Carrier.lean`, `Grade/Witness.lean`, `MainComponent/Carrier.lean`, `MainComponent/Cut.lean`,
`MainComponent/Orbit.lean`): the five labels that are gone; the leads of the declarations whose pin
moved; "whose proof names it", which no proof does now; and "regular picture" where a lead said
"main picture", with one sentence in two module docstrings that the other docstrings say "main
picture", "configuration" and "attains". `scripts/check-docstring-labels.py` is at 0. The full
build rebuilt the five modules and no importer, with no warning; `lake lint` passed.

**The builder's calls, for the PI's read.**

1. *The term "regular picture" is defined* (C6), and the two old chapters have it for "main
   picture" by substitution, so that the definition they cite defines their word.
2. *The statement and the lemma that one lifted picture suffices are from `d = 2`*, as the
   formalization has them and as lifted pictures are (C4), with one sentence on `d = 2`.
3. *The explanation of the order* (C1) is one paragraph after the definition: the induction proves
   the statement; three cases of it are at the ends of the next three subsections, each named
   with its hypothesis; and the statement comes first because all three are proved from one
   lifted picture.
4. *That the definition has no hypothesis on the field is a paragraph after it*, as a reader
   expects "Let `K` be infinite" there.
5. *`L(q)^m` is defined in `def:pencil-lifting-space`*, a node of group 1 that the PI has read, and
   its pin moved there. So the definition has three pins, and the lifting lemma no longer depends
   on the statement of the induction in the graph.
6. *The note on the ambient sets*, also read, has one more sentence, on the lifting system.
7. *The lifting system has unknowns `a_v`, `c_v`, `e_v`*, the letters of the lifting lemma, where
   the old text had a vector `h_v ∈ K^3`; `h_v` is the affine function, as in subsection 1.
8. *The letters*: `f` and `r` for the two polynomials of the statement; `s` for the minor, in one
   proof; `t` for the parameters of the lemma on the kernel, `x(t)` for the vector of polynomials,
   `E`, `H` and `J(t)` in its proof; `ẑ(q)` for the heights that are polynomial in `q`, the old
   `Z(q)`.
9. *The titles*: "The general lifted picture has the deficiency rank", "A pencil realization from
   the general lifted picture", "Regular picture", "A general picture is regular", "One lifted
   picture suffices" (the overview's), "Two polynomials on a linear space".
10. *After the last lemma, four sentences*: why the statement has the polynomial `r` and is not
    about one `z`; and, for the dropped remark, that the proofs use the irreducibility of the
    space of pictures and of each `L(q)^{d−2}` and not of the set of all lifted pictures with
    heights in `L(q)`.
11. *The proof of `lem:pencil-polynomial-section` is kept in full* (two paragraphs), as the
    overview only names Cramer's rule.
12. *The polynomial whose non-roots are admissible is built in the proof of
    `lem:pencil-lifted-main-picture-open`*, and the proof that one lifted picture suffices cites
    that proof for it, with no `\uses` entry, which would have no Lean basis.

**Seen and not changed.** The overview's parameter `r` (above). The dictionary of the overview's
section 9 keeps the old chapters' words. `lem:pencil-ear-hinge-span` cites
`def:pencil-d-configuration` for a framework on any points, an edge with no Lean basis as before.
The Lean docstrings say "main picture" at 51 places of 15 files, and "configuration" and
"attains" throughout; the docstring of `MvPolynomial.exists_mem_eval_ne_zero₂` names "the pencil's
`X₀` argument". These are *The debts*, the docstrings.

**For the later groups.** *Every group*: "regular picture" for "main picture" (a substitution in
the old files must skip the label `lem:pencil-lifted-main-picture-open`, which has the old
words); the statement is
"the general lifted picture of `G` has the deficiency rank in dimension `d`", from `d = 2`;
`L(q)^m` is defined in `def:pencil-lifting-space`, and a node that needs only that notation cites
that definition. *Group 3*: `lem:pencil-d-lifted-rank-of-le` is announced after the definition as
the case of a lower dimension `d'` with `2 ≤ d' ≤ d`; its proof takes a regular picture from
`lem:pencil-lifted-main-picture-open`. *Group 4*: `cor:pencil-d-flat-lifted-rank` is announced as
the case `dim L(q) ≤ 3 + def_d(G)`; `cor:pencil-flat-lifted` says "which is then regular".
*Group 5*: `cor:pencil-d-jj-flat` is announced as the case of equal deficiencies;
`thm:pencil-jj-equality` and its proof no longer have `ℓ_0`. *Group 6*: the two paragraphs after
the old definition are still in `main-component.tex`; the opening's paragraph on the order of the
subsections is to be re-read against the paragraph after the definition (C1).

## After group 2: the coordinator's check, the PI's answers on the remark's place, and item 38 (2026-12-20)

**C13. Group 2 is verified** (`f519bdcb`). Re-run by the coordinator on the commit, all green:
`blueprint/lint.sh`, `blueprint/verify.sh`, `scripts/check-docstring-labels.py` (0),
`notes/check-phase-note.py --all`, and `lake build`, which rebuilt nothing. The Lean diff has no
line outside a docstring. Read by the coordinator: the subsection's opener, the two paragraphs on
"general", `def:pencil-d-lifted-rank` with its three paragraphs and its note, and the definition
of a regular picture with the paragraph after it; Asimow and Roth's "regular point" on the PDF
(the points where the derivative has its largest rank, as the paragraph says). **Not read by the
coordinator**: the proofs of the subsection, about 320 lines; item 11's two reads take them. The
builder's twelve calls are accepted, for the PI's read. Two of them change text of group 1 that
the PI has read (a sentence and a pin at `def:pencil-lifting-space`, a sentence of the note on
the ambient sets): the work log lists both as not read.

**The PI's answers on the remark.** Told that the remark was in, and asked two things (a remark
or the opening; whether the overview should have it too):

**PI, 2026-12-20:**

> I think a remark is appropriate. Let's also schedule adding a pointer from the overview as well.
> Actually, if we think that readers would look at the overview first, perhaps we should put the
> remark there (and have a pointer from pencil-liftings.tex) instead? Or some other option?

The coordinator recommended that the overview be the home, but not by moving the remark whole,
in the four parts of *Item 38* below, to be done after group 2 as an item of its own, and said it
would proceed so unless the PI preferred another split.

**PI, 2026-12-20:**

> We're at 350k+ tokens, so after the builder returns, let's handle the pending work from above
> (or record it for a future session) and then start a fresh session.

**The coordinator's readings, not the PI's words.** (1) A remark is settled. (2) The PI asked for
the overview to have the comment or a pointer, and did not change the recommended split; the
split is the plan of item 38, and its session tells the PI what it did when it reports. (3) Item
38 is recorded here and not written in the session of 2026-12-20, by the PI's second answer.

**Item 38, the plan: the overview says why the proof uses lifted pictures.** One text commit,
before group 3. The reasons for the split: the overview's section 4 already has most of the
remark's content in four places (the lemma that lifted pictures lose nothing; the paragraph on
scene analysis; "a lifted picture displaces the flat picture along a motion"; "What the heights
must do"), so the remark moved whole would say them twice; and the remark is in this chapter's
terms (normals `b_v`, `d − 2` heights), where the overview has points and panels at `d = 3`.

1. *The overview's section 4* (`sec:pencil-theorem-lifting`): a paragraph "Why lifted pictures",
   about ten lines, after `lem:pencil-lifted-lose-nothing` and the paragraph that follows its
   proof. In the overview's words, at `d = 3`: adjacent bodies are mutually incident, so a pencil
   realization with distinct points at adjacent bodies is a set of points with those of each
   closed neighbourhood in a plane, and the lemma above says that a lifted picture is such a set
   in coordinates. New there, as a reason: that condition is not linear in the points, so the
   points are not arbitrary, as the normals of a panel-hinge framework are; over a fixed picture
   it is linear in the height, so `L(q)` is a linear space, a general lifted picture is defined,
   and one lifted picture suffices (`rlem:pencil-theorem-one-witness`). For the flat picture and
   the heights it points forward in the section ("The flat picture", "What the heights must
   do"), whose sentences stay where they are.
2. *The overview's section 9*, the paragraph "Lifting pictures": the literature. It has Whiteley
   1982, p. 14. It takes Crapo and Whiteley 1982, Example 4.4, beside it; Whiteley 1989, Theorem
   5.4, with his remark that the methods do not extend to space (pp. 93–94); and the sentence
   that no source read uses liftings to construct hinge frameworks in space, there or in "What is
   new". The sentences are the fourth paragraph of the remark as it stands at `f519bdcb`, each
   read on its PDF on 2026-12-20 (*The PI's read of group 1*, above).
3. *This chapter*: `rem:pencil-why-lifting` keeps what only it has, the form in every dimension
   (its first paragraph; two or three sentences for the second and the third, with `L(q)^{d−2}`
   and the shortfall `def_2(G) − def_d(G)`), and points at the overview's paragraph and at its
   section 9. About 25 source lines for 88. The clause of the opening stays.
4. *The overview's section 1*, the outline of the proof ("The second part places the bodies of
   such a graph at points of a plane"): one clause that points at the new paragraph. The
   coordinator would include it; that paragraph already says why the first part cannot follow
   Katoh and Tanigawa.

For its writer: in the blueprint, normals "in general position" are pairwise linearly independent
(`def:panel-general-position`), so "not in general position" is false of lifted points; the
overview says "an admissible picture with `dim L(q) = 3 + def_2(G)`" where this chapter says
"regular picture", and its dictionary has both; every sentence added to the overview goes on the
work log's list of prose that the PI has not read. Gates: `blueprint/verify.sh`,
`blueprint/lint.sh` (check 2: each of the three `\cite` keys stays cited).

## Item 38: the overview says why the proof uses lifted pictures (2026-12-20)

**What was done (one text commit), by the plan's four parts.** The gates `blueprint/lint.sh` and
`blueprint/verify.sh` are green on it; no Lean file and no node is touched.

1. *The overview's section 4*: a paragraph "Why lifted pictures", 29 source lines, after
   `lem:pencil-lifted-lose-nothing` and the paragraph that follows its proof. At `d = 3`, in
   points and panels: adjacent bodies are mutually incident, so a pencil realization with
   distinct points at adjacent bodies is a family of points with a plane through those of each
   closed neighbourhood; a lifted picture is such a family in coordinates, and the lemma above
   gives the converse; the condition is not linear in the points (four points of a closed
   neighbourhood in a plane, a determinant), where the panels of a panel-hinge framework are any
   planes distinct at adjacent bodies; over a fixed admissible picture it is linear in the
   height, so the induction is about a general height of `L(q)`, and one lifted picture suffices.
   It points down the section for the flat picture and the heights, and at section 9.
2. *The overview's section 9*, "Lifting pictures": Crapo and Whiteley 1982, Example 4.4, beside
   Whiteley 1982, p. 14, with the clause on the panel structure; a third paragraph with Whiteley
   1989, Theorem 5.4, his remark (pp. 93–94), and the sentence that the sources read do not use
   liftings to construct hinge frameworks in space. The sentences are the remark's fourth
   paragraph at `f519bdcb`, reworded only where they join. No PDF was read again for them.
3. *This chapter*: `rem:pencil-why-lifting` is 40 source lines for 88, in three paragraphs: the
   first as it was, without the converse at `d = 3`; one for the linearity and the rank at zero
   heights, with `L(q)^{d-2}` and the shortfall `def_2(G) − def_d(G)`; one that points at the
   overview's sections 4 and 9. It no longer cites `def:pencil-min-lifting-picture`,
   `lem:pencil-d-lifted-one-witness`, `lem:pencil-flat-split` or `lem:pencil-lifting-planes-dim`,
   so groups 4 and 6 have three citations of it to re-read, not seven.
4. *The overview's section 1*: one sentence in "The plan of the proof", after the sentence on
   admissible pictures: over such a picture the condition on the heights is linear, which is why
   the proof uses lifted pictures.

**The writer's calls, for the PI.** (1) The paragraph of section 4 is 29 lines where the plan
said about ten: it has the converse with its hypothesis, and the hypothesis on the picture in
"one lifted picture suffices". (2) The sentence on the sources is in section 9's "Lifting
pictures", beside its evidence, and "What is new" is not changed. (3) Section 1 has a sentence
with the reason, where the plan had a clause with a pointer. (4) The remark keeps a third
paragraph, the pointers, with the two facts that the overview has at `d = 3` alone.

## Group 3: "Linear maps of the lifted points" (item 6, 2026-12-20)

One commit. The subsection is 518 lines and 3,459 words, with its opener of the opening commit,
under the label `sec:pencil-d-stable`. It replaces 366 lines of the old files (`main-component.tex`
3,915 to 3,859, `pencil-d.tex` 5,439 to 5,133). The account is of nodes, pins and statements.

**The main line**, in its order: when the normals of a panel-hinge framework are mapped by a linear
map `g`, its extensors are mapped by the one map `* ∘ ⋀²g ∘ *⁻¹` of the screw spaces; for an
invertible `g` this map is `det(g) Λ_ĝ`, with `ĝ` the inverse transpose, and the rank is the same;
so `rank(q, Tz + a) = rank(q, z)` for an invertible matrix `T` and globally affine heights `a`; the
embedding `ι` of a lower dimension `d' ≥ 2` and the screw embedding `ψ`, which is injective; an
injective map of the screw spaces adds `(D − D')(|V(G)| − 1)` to the rank on a connected
multigraph; a pencil realization in dimension `d'` gives one in dimension `d`, with what a pencil
realization in dimension two is; appending zero heights to a lifted picture adds the same to its
rank; so the statement of subsection 2 in dimension `d'` gives it in dimension `d` where
`def_{d'}(G) = def_d(G)`. Off it: one formalization note, three credits.

**Read on the Lean before a statement was written**: the bodies of `gradeEmbed`, `screwEmbed`,
`BodyHingeFramework.map`, `padHeights`, `HasPencilPlaneRealization` and
`HasGradedPencilRealization`; the statements, and the proofs step by step, of
`panelSupportExtensor_linearEquiv_eq_det_smul`, the two collineation theorems (the one at `d = 3` is
one line from the other),
`Graph.finrank_span_rigidityRows_ofNormals_heights_linearEquiv_add_affineLifts` (the map and its
inverse), its form at `d = 3`, `screwEmbed_injective`,
`screwEmbed_panelSupportExtensor`, `exteriorPower_map_normalsJoin`,
`BodyHingeFramework.finrank_infinitesimalMotions_map_injective`,
`…finrank_span_rigidityRows_map_injective`,
`screwEmbed_extensorInPanel_and_extensorThroughSubspace`,
`HasPencilPlaneRealization.map_gradeEmbed`, the two theorems `…_of_le` on realizations, the three
on `padHeights`, `Graph.HasLiftedRankGrade.of_le` and `exists_hasPencilPlaneRealization_one_iff`. No
`lake lean` witness was run: each claim is the body or the statement of a declaration that builds.

**Where the nodes and the pins went.** Each proof was re-derived against the statement as it now
stands.

- **`lem:pencil-d-rank-collineation`**, "An invertible linear map of the normals", from `d = 2`.
  It absorbs `lem:pencil-rank-collineation`. The statement has two parts:
  `C(gx, gy) = det(g) Λ_ĝ(C(x, y))` for the inverse transpose `ĝ` of `g`, and that the frameworks
  with normals `b` and `gb` have the same rank. **Three pins**: the rank; the rank at `d = 3`,
  which the proofs at `d = 3` call; and the first part, which was pinned as a step. Both old
  proofs were read. The one at `d = 3` went through the lines `p_u ∨ p_v` and the polarity, and
  its Lean is one line from the form in every dimension; the proof is told once, in dimension `d`.
  `def:panel-support-extensor` and `def:induced-screw-map` are in the statement's `\uses`, as the
  statement has both.
- **`lem:pencil-d-rank-scale-shift`**, "Changes of the heights that preserve the rank", from
  `d = 2`: `rank(q, Tz + a) = rank(q, z)`. It absorbs `lem:pencil-rank-scale-shift`. **Two pins**,
  the lemma and its form at `d = 3`, for one height and a nonzero scalar. The proof gives the map
  `g` and its inverse, which are the Lean's.
- **`def:pencil-d-embedding`**, a definition with a proof, as before: `ι`, and
  `ψ = * ∘ ⋀²ι ∘ *⁻¹`. **Three pins** for four: `ι`, `ψ`, and that `ψ` is injective.
- **`lem:pencil-d-embedding-join`**, "The screw embedding of the extensor of two normals". Its
  first statement is the identity `(⋀²g)(x ∨ y) = gx ∨ gy` for every linear map `g`, which was a
  sentence of the old proof with a pin; the second is `ψ(C(x, y)) = C(ιx, ιy)`. Two pins as
  before. The collineation lemma and two nodes of item 7 (`lem:pencil-d-two-stars`,
  `lem:pencil-d-polygon-normal`) use the first statement.
- **`lem:screw-embedding-rank`**, here (the PI, 2026-12-08): for an injective linear map `ψ` of the
  screw spaces and a body-hinge framework `C` on a connected multigraph, whose elements `C_e` may
  be zero, `rank R(G, ψC) = rank R(G, C) + (D − D')(|V(G)| − 1)`. Three pins as before. The proof
  is on `V(G)`: `Z(G, ψC) = ψZ(G, C) + Z_0` with `Z_0` the constant maps, and
  `ψZ(G, C) ∩ Z_0 = ψZ_0'`. The old proof carried the bodies outside `V(G)` of the formalization;
  the note on the ambient sets has them, and a source comment says where they enter the pin on the
  motions.
- **`lem:pencil-d-embed-realization`**, "A pencil realization from a lower dimension":
  `(ψC, ιb, ιΠ)` is a pencil realization, with independent normals at an edge where the given
  ones are, and on a connected multigraph its rank is `rank R(G, C) + (D − D')(|V(G)| − 1)`; in
  particular it is the deficiency rank in dimension `d` when the given one is that in dimension
  `d'` and the two deficiencies are equal. Three pins as before. Against them: the two on the
  rank are statements that `G` has a realization, for a deficiency in any dimension `d''`, and a
  formalization note of four sentences says so and points at `fmlnote:pencil-claims`, which cites
  this lemma for it. The proof is re-derived in the polar form: with `B = A_e^⊥`, the hinge of
  `ψC` at `e` is `(ιB)^⊥`. It cites `lem:meet-two-hyperplanes` and
  `lem:decomposable-extensor-span-unique`, which the Lean reaches, where the old proof cited
  part (2) of `lem:pencil-d-point-configuration`, an edge with no Lean basis.
- **`lem:pencil-d-embed-config-rank`**, "Zero heights add to the rank":
  `rank(q, (z', 0)) = rank(q, z') + (D − D')(|V(G)| − 1)`, and `(z', 0) ∈ L(q)^{d−2}` when
  `z' ∈ L(q)^{d'−2}`. **Three pins** for four: `padHeights`, the rank, the last statement.
- **`lem:pencil-d-lifted-rank-of-le`**, "The general lifted picture in a lower dimension", the last
  node of the subsection (C1); one pin. Its proof takes a regular picture from
  `lem:pencil-lifted-main-picture-open`, as the Lean does.

**Dimension two (C11).** One paragraph before `lem:pencil-d-embed-realization`: the conditions of
`def:pencil-d-realization` at `d = 2`, where a hinge is a point, `Π_v = K^3` and the flat is empty;
so a pencil realization in dimension two is a hinge-coplanar panel realization in the plane; the
credit, Jackson and Jordán's pin-collinear body-and-pin frameworks, with the page (p. 259, read on
the PDF: "We say that a body-and-pin framework is pin-collinear if the pins incident to each body
lie on a common line"), where the old opening had none; and that the planar framework of an
admissible picture is one. The lemma's statement says that the definition is read at `d' = 2` as
it stands. The paragraph at `d = 2` after `def:pencil-d-configuration` has one more sentence, which
points here, and the old opening of `pencil-d.tex` points here in place of its sentence.
**`exists_hasPencilPlaneRealization_one_iff` is not pinned**: the lemma has three pins, and two of
them have no caller, so none can go. A source comment names it. It had neither a pin nor a caller
before, and has neither now.

**The pins that went** (C8), 1209 to 1207: `gradeEmbed_injective` and
`pencilConfigPointGrade_padHeights`, both with callers. Moved, not gone: the two pins of the
lemmas at `d = 3`. No declaration is left with neither a pin nor a caller by this commit.

**`scripts/blueprint-deps.py`, against the parent**: nodes 750 to 748; pins 1209 to 1207; nodes
with four pins or more 34 to 32; missing edges 12 to 10; reached only through another pinned node
105 to 102; `\uses` with no Lean basis 162 to 159; pins that nothing reaches 215 and 215. No
missing or unbacked edge is new. The two missing edges that went were from the lemmas at `d = 3`
to the ones that absorb them, and the six unbacked ones were five of those two lemmas and the edge
of `lem:pencil-d-embed-realization` to `lem:pencil-d-point-configuration`.

**Citations.** `lem:pencil-rank-collineation` is `lem:pencil-d-rank-collineation` at two places
(the proof of `lem:pencil-contract-magnified-rank` and its `\uses`), and two went with their
environment. `lem:pencil-rank-scale-shift` is `lem:pencil-d-rank-scale-shift` at four
(`ex:pencil-theta`, the proof of `thm:pencil-lifted-contract-additive` and its `\uses`, the
overview's section 4), and one went with a lead-in. `sec:pencil-d-stable` has three citations as
before, which now are of this subsection, and one in each of two old lead-ins. One phrase of the
proof of `lem:pencil-d-two-stars` says "the identity for joins in" the lemma, where it said "in the
proof of".

**`pencil-theorem.tex`.** The one citation. Nothing else: its table names `sec:pencil-d-stable`,
which is this subsection now.

**The old files.** `sec:main-component-carrier` has a sentence that points here; its two lemmas,
their lead-in and Sugihara's sentence are gone. The old subsection of `pencil-d.tex` on
configurations has the same sentence, the two paragraphs for group 6 and the two nodes of item 7.
Its subsection "From a lower dimension" is gone whole. The old opening of `pencil-d.tex` says "the
section after the first" for the cores, as its count of sections no longer holds.

**Cut**: the lead-in on the two maps of `K^4`; the statements and the proofs at `d = 3`; the old
opener of "From a lower dimension", which the chapter's opening and the paragraph after
`def:pencil-d-lifted-rank` tell; the sentence "With `d'' = d'`" after the realization lemma; the
set `B` of bodies in the proof of `lem:screw-embedding-rank`. **Credits kept at their nodes**
(C10): Crapo and Whiteley's projective invariance (§3.6, and p. 75 for every dimension), after the
collineation lemma, with one sentence on which collineation it is; Sugihara's transformation (10),
after the lemma on the heights. **A credit moved**, with its page: Jackson and Jordán.

**Lean, docstrings only**, seven files (`Grade/Carrier.lean`, `Grade/Collineation.lean`,
`Grade/Embedding.lean`, `Grade/Realization.lean`, `Grade/ZeroHeights.lean`,
`MainComponent/Configuration.lean`, `MainComponent/ContractCurve.lean`): the two labels that are
gone; the leads of the declarations whose node has a new title or whose pin moved; the chapter
file that three module docstrings name; where dimension two is told; "regular picture" in one
lead; one sentence in `Grade/Embedding.lean` that the chapter writes `ψ` where the docstrings
write `φ`; and one false sentence of `Grade/Collineation.lean`, that the proof at `k = 2` goes
through the lines, which it has not since MERGE. `scripts/check-docstring-labels.py` is at 0. The
full build rebuilt the seven modules and no importer, with no warning; `lake lint` passed.

**The builder's calls, for the PI's read.**

1. *One observation opens the subsection*, in its second paragraph: a linear map of the normals
   moves every extensor by one map of the screw spaces. The invertible maps come first, then the
   embedding.
2. *The collineation lemma states the identity `C(gx, gy) = det(g) Λ_ĝ(C(x, y))`*, which says by
   which collineation the hinges move, and is what Crapo and Whiteley's statement is about. For
   the rank alone a shorter proof exists: `* ∘ ⋀²g ∘ *⁻¹` is invertible, with the inverse that
   `g⁻¹` gives, and no determinant or inverse transpose is needed. The text has the identity, as
   the formalization has. By *The simpler argument wins* this is for the PI: the Lean could prove
   the rank the shorter way and keep the identity as a lemma of its own.
3. *The statements are from `d = 2`*, as the formalization has them (group 2's call 2), and the
   embedding takes `2 ≤ d' ≤ d`.
4. *The letters*: `ψ` is the screw embedding, and the injective map of `lem:screw-embedding-rank`,
   which is applied to it, as `φ` is the projection to the picture; `ĝ` is the inverse transpose
   of `g`, as `h` is an affine function in this chapter (*The notation*); `(z', 0)` for the
   heights with zero heights appended; `y_1, y_2` for a basis of the polar of a hinge.
5. *The identity for joins is the first statement of `lem:pencil-d-embedding-join`*, for every
   linear map, and keeps its pin there. The collineation lemma, which is before it, uses it: the
   second paragraph states it with the lemma's number.
6. *`lem:screw-embedding-rank` is stated for elements `C_e` that may be zero*, as the framework of
   a lifted picture over a picture that is not admissible has them. Its proof has no
   formalization note.
7. *Dimension two is a paragraph of text before the lemma*, with no node, and its Lean statement
   is not pinned (C11).
8. *The realization lemma has the rank as a formula*, then the case of equal deficiencies, where
   the old statement had a dimension `d''` of the deficiency; the note has the `d''`.
9. *The order of the last four nodes*: the rank lemma, the realization, zero heights, and the
   statement about the general lifted picture, so that the subsection ends on its case (C1).
10. *The titles*: "An invertible linear map of the normals", "Changes of the heights that preserve
    the rank", "The screw embedding of the extensor of two normals", "A pencil realization from a
    lower dimension", "The general lifted picture in a lower dimension"; three are as before.
11. *The subsection is longer than the text it replaces*, 518 lines for 366. What it has more: the
    second paragraph, dimension two, the recalled definition of a motion, the proof of
    `lem:screw-embedding-rank` and that of the realization lemma written out, and 23 lines of
    source comments on the pins.
12. *Two places change in text that the PI has read or that is not this group's*: the sentence
    after `def:pencil-d-configuration`, and the old opening of `pencil-d.tex`.

**Seen and not changed.** A line comment in `MainComponent/ContractAdditive.lean` (line 227) names
`lem:pencil-rank-scale-shift`; it is not a docstring, the checker does not read it, and the Lean
diff of this commit is of docstrings alone. `exists_hasPencilPlaneRealization_one_iff` has neither
a pin nor a caller (above). `hasGradedPencilRealization_of_le` and
`hasGradedDistinctPencilRealization_of_le` are pinned and have no caller, as before. The docstring
of `exteriorPower_map_normalsJoin` (`AlgebraicInduction/PanelLayer.lean`) says "a step of" the
lemma whose first statement it now is; the file is not touched. The docstrings of the seven files
say "configuration", "attains" and "adjacent-distinct" in other places. One docstring of
`MainComponent/Configuration.lean` names `thm:pencil-flat-rank`, group 4's label.

**For the later groups.** *Every group*: a `\uses` entry with no Lean basis can be the ancestor
that makes other edges implied, so when one is dropped `scripts/blueprint-deps.py` is run for the
edges that turn missing (here `lem:decomposable-extensor-span-unique`, which the proof now cites).
*Group 4*: the proof of `thm:pencil-d-flat-rank` uses `lem:pencil-d-embed-config-rank` at
`d' = 2`, where there is no height `z'` and the lemma gives
`rank(q, 0) = rank(q) + (D − 3)(|V(G)| − 1)`; this subsection's opener announces it and does not
state it. The proof of `lem:pencil-flat-split` has `π` for the projection, which is `φ` here, and
`ι` at `d' = 2`. The sentence after `lem:pencil-lifting-planes-motions` that the planar framework
is pin-collinear in Jackson and Jordán's sense is told before `lem:pencil-d-embed-realization`.
*Group 6*: `ex:pencil-theta` cites `lem:pencil-d-rank-scale-shift` and
`lem:pencil-d-embed-config-rank`, in the old words; the line comment above goes with the module
docstrings. *Item 7*: `lem:pencil-d-contract-magnified-rank` and its twin at `d = 3` cite
`lem:pencil-d-rank-collineation`, and the opener of this subsection's second lemma names the first
of them. *Item 9*: `lem:pencil-d-nondegenerate-maps` and `-feasible` cite
`lem:pencil-d-embed-realization` for the realization `(ψC, ιb, ιΠ)`, and the lead-in of
`sec:pencil-d-nondegenerate` cites `sec:pencil-d-stable`. *Item 37*: dimension two is told before
`lem:pencil-d-embed-realization`; one pointer to it is after `def:pencil-d-configuration`.

## After group 3: the coordinator's check (2026-12-20)

**C14. Group 3 is verified** (`5d261702`). Re-run by the coordinator on the commit, all green:
`blueprint/lint.sh`, `blueprint/verify.sh`, `scripts/check-docstring-labels.py` (0),
`notes/check-phase-note.py --all`, `lake build`, which rebuilt nothing, `lake lint`, and
`scripts/blueprint-deps.py --summary`, whose totals are the builder's (748 nodes, 1207 pins, 32
nodes with four pins or more, 10 missing edges, 102, 159, 215). The seven Lean files are the
parent's once their comments are stripped. **Read by the coordinator**: the subsection whole;
each statement against the signature of each of its pins, and
`exists_hasPencilPlaneRealization_one_iff` for the paragraph on dimension two; the proofs of
`lem:screw-embedding-rank` and of `lem:pencil-d-embed-realization`, step by step; the display
after `def:meet` that the proof of the collineation lemma cites, which is that proof's identity
at a basis vector; the statement of `lem:deficiency-stable`, and the three nodes of other
chapters that the lead-ins name; the Lean diff, with its two claims about the tree (the theorem
at `k = 2` is one line from the one at every grade; `pointJoinFramework_comp_eq_mapExtensor` is
called in the proof of `HasPencilPanelRealization.exists_liftedPicture`). Nothing was
corrected. **Not checked**: the three credits on their PDFs (Crapo and Whiteley's and Sugihara's
were in the old text; the builder read Jackson and Jordán's page, and the overview cites it for
the same sentence); the other proofs beyond one read.

**C15. The builder's twelve calls are accepted, for the PI's read**, with two remarks. Call 2
is a finding by principle D, *The simpler argument wins*, and is the PI's: the subsection's
second paragraph has the rank from the invertibility of `* ∘ ⋀²g ∘ *⁻¹` alone, and the lemma's
proof, in the text and in the Lean, goes through the identity with the determinant, which has
no caller but the rank (`panelSupportExtensor_linearEquiv_eq_det_smul`). The PI dropped the
identity on 2026-12-21, and both proofs go by the first way since 2026-12-22. Call 5 leaves one forward reference in the subsection, from the collineation
lemma to `lem:pencil-d-embedding-join`; the second paragraph states the identity before either,
and it stands, for item 11's readers to judge.

**C16. Group 4 may land in two commits**, as C9 allowed group 1: its builder decides at the
start and says so in its section. A split by rows, the coordinator's guess and not checked
against the proofs: the lifting planes with the planar framework and the count on partitions
(mc 29 to 33), then the flat split, the flat rank and the flat corollary (pd 37 to 39, with mc
34 to 36).

## Group 4, first commit: the lifting planes, the planar framework and the lower bound (item 6, 2026-12-20)

Group 4 lands in two commits, decided at the start (C16), and cut where the coordinator guessed:
the split by rows was checked against the proofs, and no proof of this commit's four nodes uses
a node of the second. This one has the part of "The flat lifted picture" that is about the plane
(mc 29 to 33). **The second has** the flat lifted picture itself (pd 37 to 39 with mc 34 to 36):
`lem:pencil-flat-split`, `thm:pencil-d-flat-rank` and `cor:pencil-d-flat-lifted-rank` with their
twins at `d = 3` merged in, `cor:pencil-flat-lifted` dropped, the label `sec:pencil-d-flat` on the
subsection, and the four labels that it absorbs or drops.

The subsection is 245 lines and 1,896 words so far, with its opener of the opening commit, and has
no label until the second commit. It replaces 159 lines of `main-component.tex` (3,859 to 3,710),
which has nine new lines of lead-in. `pencil-d.tex` is not touched. The account is of nodes, pins
and statements.

**The main line**, in its order: the lifting planes `F(q)`, the families of affine functions
`h_v` with `h_u − h_v` zero at `q_u` and at `q_v` for every edge `uv`; `dim F(q) = dim L(q)` over
an admissible picture; the motions of the planar framework of `q` are the families of `F(q)`, so
`rank(q) = 3|V(G)| − dim L(q)`; `dim L(q) ≥ 3 + def_2(G)`, by a count on the families that are
constant on the parts of a partition. Off it: one formalization note, three paragraphs of credits.

**Read on the Lean before a statement was written**: the bodies of `Graph.liftingPlanes` and
`Graph.liftingPlanesEval`; the statements, and the proofs step by step, of
`Graph.finrank_liftingPlanes`, `mem_span_panelSupportExtensor_one_iff`,
`Graph.finrank_infinitesimalMotions_ofNormals_pencilPicturePoint`,
`Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint` and
`Graph.three_add_deficiency_le_finrank_liftingSpace`; and the statements of the nodes
`lem:relative-deficiency-rank-bound`, `lem:panel-support-extensor-join` (from `d = 2`) and
`def:D-deficiency`. For the second commit, read and not yet written against: the flat split in
`Grade/GluedEnds.lean` (`joinMotions`, `gradePi`, `gradePiSection` and the five pinned
declarations), `Grade/Flat.lean` and `MainComponent/FlatRank.lean` whole. No `lake lean` witness
was run: each claim is the body or the statement of a declaration that builds.

**Where the nodes and the pins went.** Each proof was re-derived against the statement as it now
stands.

- **`def:pencil-lifting-planes`**, "The lifting planes", for a picture of a multigraph: a family
  `h = (h_v)` of affine functions on `K^2` is a family of lifting planes over `q` if `h_u − h_v`
  vanishes at `q_u` and at `q_v` for every edge `uv`, and these families form `F(q)`. One pin as
  before. Against the body of `Graph.liftingPlanes`: its two conditions at a link are the
  statement's, with `h_v ∈ K^3` and `h_v · (q_w, 1)` for the value at `q_w`. The cheapest
  witnesses: a family with one function at every body lies in `F(q)`, and the condition at a loop
  is empty. The paragraph after the definition gives the reason for the name: at `d = 3` the
  planes `Π_v` of a lifted picture with its height in `L(q)` are the graphs of such a family.
- **`lem:pencil-lifting-planes-dim`**, "The lifting planes and the lifting space":
  `dim F(q) = dim L(q)` over an admissible picture. One pin as before, whose statement has
  `3|V(G)^c|` more on the left (the note on the ambient sets; a source comment says so). The proof
  is the old one, which is the Lean's: `Φ(h)_w = h_w(q_w)` maps `F(q)` onto `L(q)`, and is
  injective over an admissible picture.
- **`fmlnote:pencil-lifting-planes`** (mc 31) is deleted. The note on the ambient sets has its
  content since group 1: a family of `F(q)` is arbitrary at a body outside `V(G)`, each such body
  adds three to `dim F(q)`, and no rank changes.
- **`lem:pencil-lifting-planes-motions`**, "The motions of the planar framework": for the planar
  framework `C` of an admissible picture `q`, with an affine function `aξ + cη + e` identified
  with the vector `(a, c, e)` of the screw space `K^3` of the plane, `Z(G, C) = F(q)`, and
  `rank(q) = 3|V(G)| − dim L(q)`. Two pins as before. Against them: the first states that the two
  spaces have one dimension, and its proof is the linear equivalence, which is the statement of
  the text (a source comment says so); the second is the rank. The proof is re-derived: the
  extensor `C((q_u, 1), (q_v, 1))` is a nonzero vector orthogonal to both normals, and the
  vectors orthogonal to both are its multiples. `lem:pencil-lifting-planes-dim` is in the `\uses`
  of the proof, where it was in that of the statement.
- **`lem:pencil-lifting-space-deficiency`**, "A lower bound on the lifting space", the title of
  the overview's restated lemma; one pin as before. The statement is the pin's, with the formula
  for `def_2(G)`. **The proof is the overview's**, a count on `F(q)`: the families that are
  constant on the parts of a partition `P` form a space of dimension `3|P|`, on which `F(q)` is
  cut out by `2 d_G(P)` conditions. It uses `lem:pencil-lifting-planes-dim` alone. The Lean
  applies `lem:relative-deficiency-rank-bound` to the planar framework. A formalization note says
  so, with the reason (principle D, *A note's reason*): that lemma is proved by the same count on
  motions, and other proofs use it, among them `lem:pencil-d-lifted-one-witness`. The proof's
  `\uses` are the Lean's, as before.

**The pins that went** (C8): none; 1207 and 1207. No node of this commit has more than two. No
declaration is left with neither a pin nor a caller.

**`scripts/blueprint-deps.py`, against the parent**: nodes 748 and 748 (four moved from
`main-component` to `pencil-lifting`); pins 1207 and 1207; nodes with four pins or more 32 and
32; missing edges 10 and 10; reached only through another pinned node 102 and 102; `\uses` with
no Lean basis 159 and 159; pins that nothing reaches 215 and 215. The one line of the full report
that differs, beside the places of the nodes: the edge of `lem:pencil-lifting-planes-motions` to
`def:pencil-lifting-space` is in its `\uses` now, where the report had it as implied.

**Citations.** None is re-aimed: the four nodes keep their labels. `sec:pencil-d-flat` stays on
the old subsection of `pencil-d.tex`, which has its three nodes until the second commit; its four
citations (two of `pencil-d.tex`, two of the overview's table) are of the flat rank and of the
case of equal deficiencies.

**`pencil-theorem.tex`.** Nothing. Its section 4 defines `F(q)` and proves the lower bound by the
same count; its restated lemma has the title that the node now has; its section 9 cites
`lem:pencil-lifting-planes-motions` "and the paragraph after it" for the two bars that are one
pin, and that paragraph is kept after the lemma.

**The old files.** `sec:main-component-flat` keeps its label, a lead-in that points here and says
that the old chapters write `P_q` for the planar framework, its four paragraphs of opener, and
the three nodes of the second commit.

**Cut**: the paragraph on the two eliminations of the lifting system; "plane framework" and
`P_q`; the sentence that the planar framework is pin-collinear, which is told before
`lem:pencil-d-embed-realization` with Jackson and Jordán's page; "the class of frameworks whose
rank `sec:main-component-jj` uses". **Credits kept at their nodes** (C10), with the claims of the
old text: at `lem:pencil-lifting-planes-dim`, that the planes of a scene determine its heights
(Whiteley 1984, §4.1 and the proof of Proposition 4.1, p. 282), that Whiteley 1989 records the
scenes by their heights (Definition 3.2) and that the heights determine the planes (the proof of
Theorem 3.1, p. 84), and Sugihara's statement that the two dimensions agree (p. 84); at
`lem:pencil-lifting-planes-motions`, Whiteley's reduced plate framework, with the bars
(pp. 277, 282, 283, Propositions 3.3 and 4.1); at `lem:pencil-lifting-space-deficiency`,
Whiteley's lower bound (p. 273) and Jackson and Jordán's bound by the same deficiency (2006,
Lemma 4.1).

**Lean, docstrings only**, one file (`MainComponent/Flat.lean`): the three mentions of
`fmlnote:pencil-lifting-planes`, which are of `fmlnote:pencil-lifting-space` now, and the chapter
file that the module docstring names. `scripts/check-docstring-labels.py` is at 0. The diff was
read line by line, and the file is the parent's once the comments of both are stripped (a
throwaway comparison, not committed). The full build is green with no warning, and `lake lint`
passed.

**The builder's calls, for the PI's read.**

1. *Two commits* (C16), cut between the plane and the flat lifted picture.
2. *The lower bound is proved by the count on `F(q)`*, as the overview proves it, and a
   formalization note says that the Lean applies the lemma on the motions of a framework to the
   planar framework, with the reason. By *The simpler argument wins* this is a finding for the
   PI: the Lean could count on `F(q)`, which would be a second proof of the count of
   `lem:deficiency-rank-bound`.
3. *`lem:pencil-lifting-planes-motions` states `Z(G, C) = F(q)`*, with the identification of an
   affine function with a vector of `K^3` in the statement, where its pin states that the two
   spaces have one dimension.
4. *`lem:pencil-lifting-planes-dim` states the equality of the dimensions alone*, as its pin
   does; the isomorphism `Φ` is in the proof.
5. *The paragraph on Whiteley's reduced plate framework is kept after the lemma*, at eleven
   sentences, as the overview's section 9 points at it. The outline has the comparisons go to
   the remark of subsection 7 or out.
6. *A member of `F(q)` is "a family of lifting planes"*, and the reason for the name is a
   paragraph after the definition.
7. *The subsection's second paragraph recalls the screw space of the plane and identifies an
   affine function with its vector of coefficients*; the planar framework is recalled before its
   lemma, with the place where subsection 1 names it.
8. *The titles*: "The lifting planes" and "The lifting planes and the lifting space", as before;
   "The motions of the planar framework"; "A lower bound on the lifting space", the overview's.
9. *The opener of the opening commit is not changed*, and cites `thm:pencil-d-flat-rank`, which
   is in the old file until the second commit.

**Not checked.** No credit was read again on its PDF: each is the old text's, with its page.

**Seen and not changed.** The opener writes `(x_v, y_v, 1)` where the notation has `(q_v, 1)`.
The docstrings of `MainComponent/Flat.lean` say "plane framework", `P_q`, `S_G` and
"configuration" (*The debts*, the docstrings). `notes/BlueprintExposition.md` names
`fmlnote:pencil-lifting-planes` in its account of Phase 40c's close, which is not a live surface.
`scripts/blueprint-deps.py` runs `lake lean` when a Lean file has changed since its cache was
written, so it is run when no build runs.

**For the second commit.** The three nodes and the four labels above. `lem:pencil-flat-split`
has five pins, and its statement is for every number of heights (`joinMotions` is defined from
`d = 2`). The old proofs have `π` for the projection, which is `φ` here, `τ` for the section and
`ι` at `d' = 2`; the proof of `thm:pencil-d-flat-rank` uses `lem:pencil-d-embed-config-rank` at
`d' = 2`, where it reads `rank(q, 0) = rank(q) + (D − 3)(|V(G)| − 1)`. The four paragraphs of
the old opener go then: the idea of the flat split, which the overview's section 4 proves at
`d = 3`; the motions over the reals, with Whiteley 1984, §5.3, and Crapo and Whiteley's Example
4.4, which the overview's section 9 has; the kernel `W'` of `lem:pencil-join-flat`, a node of
item 7. With the old subsection goes its sentence on `P_q`, which twelve places of the two old
chapters still write (seven of group 5's text, one of group 6's, four of item 9's): they take
"the planar framework of `q`", or one sentence in a lead-in that stays. The overview: two rows
of its table, the title of its restated theorem, "Where the details are" and "Other proofs in
the later chapters" (`thm:pencil-flat-rank` three times, `sec:main-component-flat` once). The
docstrings: `MainComponent/FlatRank.lean` (fifteen mentions of the labels that go), one each in
`Grade/Flat.lean`, `MainComponent/Bridge.lean`, `MainComponent/Configuration.lean` and
`MainComponent/Flat.lean`, and the chapter file that `Grade/Flat.lean` and `Grade/GluedEnds.lean`
name for `sec:pencil-d-flat`.

**For the later groups.** *Group 5*: `lem:pencil-lifting-planes-motions` has the planar
framework as `C`, with `Z(G, C) = F(q)` and `rank(q)`; the head of `sec:main-component-jj` cites
it "and the paragraph after it" for the reduced plate framework, and that paragraph stands; the
lead-in of `lem:pencil-lifting-space-deficiency` says that the bound is an equality at a general
picture and cites `thm:pencil-jj-equality`. *Group 6*: the paragraph on the reduced plate
framework is a candidate for the remark on scenes, and the overview's pointer moves with it; the
paragraph after `def:pencil-lifting-planes` names the planes of the faces of a scene.
*Item 7*: `lem:pencil-d-glued-ends` and `lem:pencil-d-planes-meet` cite
`def:pencil-lifting-planes` and `lem:pencil-lifting-planes-dim`; an affine function is identified
with a vector of `K^3` in this subsection's second paragraph. *Item 9*: four places write
`P_q` (`sec:main-component-statements`, `sec:pencil-d-lift`, `sec:pencil-d-generic`). *Item 10*:
the overview's proof of the lower bound and the chapter's are one argument now. *Item 37*:
nothing new; the planar framework is recalled before its lemma with a pointer to the paragraph
after `def:pencil-d-configuration`, which points at where dimension two is told.

## After group 4's first commit: the coordinator's check (2026-12-20)

**C17. Group 4's first commit is verified** (`7909932e`). Re-run by the coordinator on the commit,
all green: `blueprint/lint.sh`, `blueprint/verify.sh`, `scripts/check-docstring-labels.py` (0),
`notes/check-phase-note.py --all`, `notes/phasenote.py 45d --next`, `lake build` of the touched
module after a `touch`, with no warning, and of the project, `lake lint`, and
`scripts/blueprint-deps.py --summary`, whose totals are the builder's (748 nodes, 1207 pins, 32
nodes with four pins or more, 10 missing edges, 102, 159, 215). The Lean diff, read whole, is of
the module docstring and two docstrings of `MainComponent/Flat.lean`. **Read by the
coordinator**: the new text whole, beside the text it replaces; each statement against its pin
(the body of `Graph.liftingPlanes`; the statements of `Graph.finrank_liftingPlanes`, of the two
pins of the lemma on the motions and of `Graph.three_add_deficiency_le_finrank_liftingSpace`);
the four proofs, step by step; the two claims of the formalization note about other nodes (the
statement and the proof of `lem:relative-deficiency-rank-bound`, and its citation in the proof
of `lem:pencil-d-lifted-one-witness`); each credit against the old text's claim and page, which
are as they were; the work log's diff, in which no sentence of the PI's is changed. **Not
checked**: the credits on their PDFs, as the builder says.

**C18. The builder's nine calls are accepted, for the PI's read, with one corrective and three
remarks.**

- *A corrective, for the second commit* (call 3). The statement of
  `lem:pencil-lifting-planes-motions` is `Z(G, C) = F(q)`, with the identification of an affine
  function with a vector of `K^3`, and its first pin states that the two spaces have one
  dimension. The old statement said "isomorphic", which is the pin's strength. The equality is
  what the Lean's proof constructs, and the text keeps it. A source comment is not read by the
  reader, so a formalization note of one or two sentences after the proof says what the
  formalization states (`blueprint/AUTHORING.md`, the process footer: a restated statement has
  the strength of its pin; the precedent is group 3's note at `lem:pencil-d-embed-realization`).
  For the PI, with call 2: whether the Lean should state the identification as a linear
  equivalence, which its proof builds and does not export.
- *Call 2* is in the work log's *Blockers*, for the PI. The coordinator's view, which decides
  nothing: one application of a lemma that other proofs use is the shorter Lean, and the note
  gives that reason.
- *A letter.* In the lemma on the motions, `e` is the constant of an affine function in the
  statement and an edge in the proof. The letters `(a, c, e)` are group 1's, which the PI has
  read. It is put to the builder of the second commit; item 11's readers judge what is left.
- *Call 5* stands until group 6, which has the remark on scenes. *The opener* writes
  `(x_v, y_v, 1)` where *The notation* has `(q_v, 1)`: the second commit completes the
  subsection, and may reword its opener, which the PI has not read.

## Group 4, second commit: the flat rank, the flat split and the corollary (item 6, 2026-12-20)

With this commit group 4 is landed. "The flat lifted picture" is 512 lines and 3,888 words, under
the label `sec:pencil-d-flat`, which absorbs `sec:main-component-flat`. The commit adds 267 lines
to `pencil-lifting.tex` (1,808 to 2,075) for 389 of the old files (`main-component.tex` 3,710 to
3,537, `pencil-d.tex` 5,133 to 4,930); the whole subsection replaces 548. The account is of nodes,
pins and statements.

**The main line** of this half, in its order: the flat lifted picture `(q, 0)` has the heights of
the planar framework with `d − 2` zero heights appended, so its rank, the flat rank, is
`D(|V(G)| − 1) + 3 − dim L(q)`; it is at most `D(|V(G)| − 1) − def_2(G)`, with equality exactly
when `dim L(q) = 3 + def_2(G)`; the motions of a lifted picture, written in `⋀²K^{d+1}`, map to
the lifting planes, onto at zero heights and with the constant maps of `ker ⋀²φ` as kernel on a
connected multigraph, which gives the flat rank a second time; if `dim L(q) ≤ 3 + def_d(G)` at an
admissible picture, the general lifted picture has the deficiency rank. Off it: one credit.

**C18, the three points put to this commit.**

- *The corrective* is made, and I agree with it: a formalization note of three sentences after
  the proof of `lem:pencil-lifting-planes-motions` says that the formalization states only that
  `Z(G, C)` and `F(q)` have the same dimension, and that its proof constructs the identification
  as a linear isomorphism and does not state it. The statement keeps the equality.
- *The letter* has a clean local fix. The subsection's second paragraph and the lemma's statement
  identify an affine function with "the vector `h` of `K^3` for which it is the function
  `(ξ, η) ↦ h · (ξ, η, 1)`", with no letters for the coefficients. So `e` is an edge alone in
  this subsection, and `(a, c, e)` are untouched where group 1 has them.
- *The opener* writes `(q_v, 1)`. It has a third sentence, on what the subsection gives the
  induction (`cor:pencil-d-flat-lifted-rank`) and which graphs the next subsection applies it to.

**Read on the Lean before a statement was written** (in the first dispatch): `Grade/Flat.lean` and
`MainComponent/FlatRank.lean` whole; in `Grade/GluedEnds.lean`, the bodies of `gradePi`,
`gradePiSection` and `joinMotionsPlanes`, the body of `joinMotions` (`Grade/Short.lean`), and the
statements and proofs of `gradePi_comp_mem_liftingPlanes`, `eq_of_gradePi_eq_of_mem_span` and the
five declarations that were pinned; the statements of `lem:deficiency-antitone` and of
`lem:pencil-d-embed-config-rank`, at `d' = 2`. No `lake lean` witness was run: each claim is the
body or the statement of a declaration that builds.

**Where the nodes and the pins went.** Each proof was re-derived against the statement as it now
stands.

- **`thm:pencil-d-flat-rank`**, "The flat rank", the title of the overview's restated theorem,
  from `d = 2`, as the formalization has it for every number of heights. It absorbs
  `thm:pencil-flat-rank`. Both proofs were read: the one at `d = 3` cited this one "at one
  height", and its Lean is this one's at `m = 1`. The statement is the old one. **Three pins**
  (C8): the rank; the rank at `d = 3`, for the lifted point at `d = 3`, which is the statement
  that the overview restates; the bound. The case of equality is stated, and its Lean, which is
  for the deficiency in every dimension, is the corollary's third pin (a source comment). The
  proof is the embedding at `d' = 2` (`lem:pencil-d-embed-config-rank`), as before. Its second
  paragraph, the count through the flat split, is text after that lemma (*Where a proof ends*).
- **`lem:pencil-flat-split`**, "The flat split", from `d = 2` (`joinMotions` is defined from
  there). It is stated for the maps `T = *⁻¹ ∘ S` from the bodies to `⋀²K^{d+1}`, with
  `T(u) − T(v)` a multiple of `b_u ∨ b_v` at every edge, as the formalization has it; the
  paragraph before it says that these are the motions `S` of the framework of `(q, z)` moved by
  the complement isomorphism, and writes `*⁻¹Z(G, C)` for their space. The statement: the
  functions `h_v = (⋀²φ)(T(v))` are a family of lifting planes, at all heights; (1) at `z = 0`
  every family of `F(q)` is one; (2) on a connected multigraph `h = 0` exactly when `T` is
  constant with its value in `ker ⋀²φ`. **Three pins** for five: the first statement
  (`gradePi_comp_mem_liftingPlanes`, which was a helper), (1) and (2). Against them: (1) and (2)
  are about the linear map `joinMotionsPlanes`, which is `T ↦ h`; (2) has "constant on `V(G)`",
  which a source comment gives to the note on the ambient sets. The proof is re-derived, with
  `φ` for the old `π` and `⋀²ι` for the section `τ`; that the affine functions which vanish at two
  distinct points are the multiples of one is in the proof.
- **After the lemma**, a paragraph of text: on a connected multigraph the kernel of `⋀²φ` has
  dimension `D − 3`, so `dim Z(G, C) = D − 3 + dim L(q)` at `(q, 0)`, which is the flat rank again.
- **`cor:pencil-d-flat-lifted-rank`**, "When the flat lifted picture has the deficiency rank",
  from `d = 2`, the last node of the subsection (C1). It absorbs `cor:pencil-flat-lifted-rank`.
  Both proofs were read; the one at `d = 3` was this one with `def_3`. **Three pins** (C8): the
  last statement; the last statement at `d = 3`, which the proof of `cor:pencil-jj-flat` calls;
  the first equivalence. The second equivalence is stated and proved in the text, and its Lean
  is not pinned (a source comment names it).
- **`cor:pencil-flat-lifted`** is dropped, as the plan has it, and its Lean is unpinned.

**The pins that went** (C8), eight, 1207 to 1199 (1196 to 1189 distinct):
`joinMotionsPlanes`, `exists_mem_joinMotions_gradePi_eq` and
`mem_joinMotions_iff_of_gradePi_eq_zero`, each with a caller that is pinned;
`Graph.finrank_span_rigidityRows_ofNormals_flat_eq_iff_grade` at the theorem, which stays a pin of
the corollary; `Graph.finrank_span_rigidityRows_ofNormals_flat_le` and `…_flat_eq_iff`;
`Graph.finrank_liftingSpace_eq_three_add_deficiency_iff` and `…_three_iff`;
`Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three`. One is new,
`gradePi_comp_mem_liftingPlanes`. Moved, not gone: `Graph.finrank_span_rigidityRows_ofNormals_flat`
and `Graph.hasLiftedRank_of_finrank_liftingSpace_le`.

**Left with neither a pin nor a caller**, reported and not deleted, found by a search of the code
with its comments stripped: `Graph.finrank_span_rigidityRows_ofNormals_flat_le`,
`Graph.finrank_span_rigidityRows_ofNormals_flat_eq_iff`,
`Graph.finrank_liftingSpace_eq_three_add_deficiency_three_iff` and
`Graph.hasLiftedRank_of_finrank_liftingSpace_eq_three`, all of `MainComponent/FlatRank.lean`. Each
was pinned and had no caller before. Two more are reached only from these:
`Graph.finrank_liftingSpace_eq_three_add_deficiency_iff`, whose one caller is the third, and the
pinned rank at `d = 3`, whose two callers are the first two. Pinning them would put four pins on
each of the two nodes, and no edge of the graph rests on them.

**`scripts/blueprint-deps.py`, against the parent**: nodes 748 to 745; pins 1207 to 1199; nodes
with four pins or more 32 to 31; missing edges 10 to 9; reached only through another pinned node
102 to 98; `\uses` with no Lean basis 159 to 156; pins that nothing reaches 215 to 206. No missing
or unbacked edge is new (the two reports were compared edge by edge). Gone: the missing edge from
`cor:pencil-flat-lifted-rank` to the corollary that absorbs it, its four edges reached only
through another node and its unbacked edge to `thm:pencil-flat-rank`; the unbacked edge of
`cor:pencil-flat-lifted`; and the unbacked edge from `lem:pencil-d-glued-ends` to
`lem:pencil-flat-split`, which the new pin backs: that proof calls
`gradePi_comp_mem_liftingPlanes`.

**Citations.** `thm:pencil-flat-rank` is `thm:pencil-d-flat-rank` at four places (`ex:pencil-theta`;
in the overview, the title of the restated theorem and two sentences of section 9), and five went
with their text. `cor:pencil-flat-lifted-rank` is `cor:pencil-d-flat-lifted-rank` at two
(the `\uses` and the proof of `cor:pencil-jj-flat`). `sec:main-component-flat` is
`sec:pencil-d-flat` at two (the old opening of `main-component.tex`, the overview's table).
`sec:pencil-d-flat` is on the new subsection: of its four citations, the one for the flat rank
stands (the overview's table), the old opening of `pencil-d.tex` cites it for the flat rank and
`cor:pencil-d-jj-flat` for the graphs with equal deficiencies, and two that meant those graphs
cite that corollary (the old opener of `sec:pencil-d-coverage`, a row of the overview's table).

**`pencil-theorem.tex`.** Six places, all citations but one: the title of the restated theorem
"The flat rank"; in section 9, the sentence of "Where the details are" on what is proved only in
every dimension, which now says that the flat rank of the overview is the case `d = 3` of
`thm:pencil-d-flat-rank`; two rows of its table (the flat rank, with `sec:pencil-d-flat` in both
columns; equal deficiencies); and the label in "Other proofs in the later chapters". The words of
that paragraph stand: the theorem's proof is by the planar framework, and the count through the
flat split follows the lemma.

**The old files.** `sec:main-component-flat` is gone whole, with its opener. The old subsection of
`pencil-d.tex` has its heading, with no label, a lead-in that names group 5's subsection, and
group 5's two rows (`cor:pencil-d-jj-flat`, `rem:pencil-d-flat-class`). The entry "flat
configuration" of each old chapter's list of terms cites the flat rank and says that `P_q` is the
planar framework of `q`, for the twelve places that still write it.

**Cut**: the two old openers (the idea of the flat split, which the overview's section 4 proves at
`d = 3`; the motions over the reals; the summary of the bounds); the statements and the proofs at
`d = 3`; `cor:pencil-flat-lifted`; the paragraphs "At `d = 3` this is" that closed two proofs; the
kernel as the span `W'` of `lem:pencil-join-flat`, a node of item 7. **Credits kept at their
node** (C10), with the claims and the pages of the old text, none read again on its PDF: at the
flat split, Whiteley's plates in a plane that move normal to it (1984, §5.1, p. 288), his reading
of the scenes over a picture as such motions (§5.3, pp. 288–289), Crapo and Whiteley's tetrahedron
(1982, Example 4.4), and that the kernel and the higher dimensions are not in Whiteley's account.

**Lean, docstrings only**, six files (`Grade/Flat.lean`, `Grade/GluedEnds.lean`,
`MainComponent/Bridge.lean`, `MainComponent/Configuration.lean`, `MainComponent/Flat.lean`,
`MainComponent/FlatRank.lean`): the four labels that are gone, at sixteen places; the leads of
the declarations whose pin moved, went or is new; the chapter file that three module docstrings
name; "regular picture" in two docstrings that said "main picture"; and one false clause of
`MainComponent/Configuration.lean`, that `ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework`
is a step of the flat rank, which has not called it since MERGE.
`scripts/check-docstring-labels.py` is at 0. The diff was read whole, and each file is the
parent's once the comments of both are stripped. The full build is green with no warning, and
`lake lint` passed.

**The builder's calls, for the PI's read.**

1. *The order of the second half*: the flat rank, then the flat split, then the corollary, so
   that the subsection ends on its case of the statement (C1). The old chapter had the flat split
   first; the theorem's proof does not use it.
2. *The flat split is stated for maps to `⋀²K^{d+1}`*, the motions moved by the complement
   isomorphism, as the formalization has it, and their space is written `*⁻¹Z(G, C)`. No new
   letter is introduced: the old `π` is `φ`, the old section `τ` is `⋀²ι`, and `⋀²φ` is the map
   to the affine functions by an identification that the statement gives.
3. *The first statement of the flat split is pinned*, where a helper was unpinned, and the linear
   map of the formalization is not: the three pins are the lemma's three statements, and the
   edge from `lem:pencil-d-glued-ends` has a Lean basis.
4. *The pins of the two merged nodes* (C8): the statement in dimension `d`, the statement at
   `d = 3`, and the bound or the first equivalence. The case of equality of the theorem and the
   second equivalence of the corollary are stated with their Lean named in a source comment.
5. *Four declarations are left with neither a pin nor a caller*, the forms at `d = 3` that no
   proof calls and the Lean of the dropped corollary. For the PI, with the three of *Blockers*.
6. *The statements are from `d = 2`*, as the formalization has them (group 2's call 2).
7. *The titles*: "The flat rank", the overview's, with the term defined in the lead-in; "The flat
   split", as before; "When the flat lifted picture has the deficiency rank".
8. *The count of the motions through the flat split is a paragraph after the lemma*, and neither
   a node nor part of the theorem's proof. It is the proof of the overview in dimension `d`.
9. *The credit at the flat split is one paragraph at `d = 3`*, inside subsection 4, as a credit
   stays at its node (C10). It says which framework the maps `T` are motions of at `d = 3`.
10. *The corrective's note, the letter and the opener* (C18), as above.
11. *The corollary's lead-in is one sentence*, that this is the second of the three cases
    announced after `def:pencil-d-lifted-rank`.
12. *Places changed outside the subsection*: six of the overview, one a reworded sentence; the
    entry "flat configuration" of the two old lists of terms.

**Not checked.** The credits on their PDFs. The web page of the subsection was built and not
looked at in a browser.

**Seen and not changed.** The docstrings of the six files write `⋀²π`, "configuration", "attains"
and, in other leads, "main picture"; a section header of `Grade/Flat.lean` says "has the target".
`notes/Phase45-design.md` names `thm:pencil-flat-rank` twice, in the plan of the overview, which
is landed; `notes/scripts/labels/rename_pencil_labels.py` names `cor:pencil-flat-lifted` as the
new name of a rename of Phase 45b. Neither is a live surface.

**For the later groups.** *Group 5*: its two rows are in the old subsection of `pencil-d.tex`,
which has no label now; `cor:pencil-jj-flat` and `cor:pencil-d-jj-flat` cite
`cor:pencil-d-flat-lifted-rank`, whose last statement at `d = 3` is the pin that the first calls;
three places cite `cor:pencil-d-jj-flat` where they cited `sec:pencil-d-flat` for the graphs with
equal deficiencies, and take the new subsection's label if it is better; the opener of subsection
4 ends on "which the next subsection shows for the graphs with `def_2(G) = def_d(G)`"; seven
places of `sec:main-component-jj` write `P_q`. *Group 6*: the list of "Dimension three" has the
flat rank `6|V(G)| − 3 − dim L(q)` (the second pin of the theorem), the corollary with `def_3`,
and the flat split as the proof of `rthm:pencil-theorem-flat-rank`, with the kernel of `⋀²φ` the
span `W'` of `lem:pencil-join-flat` if item 7 has that node by then; the credit paragraph after
the flat split is at `d = 3`; `ex:pencil-theta` cites `thm:pencil-d-flat-rank`;
`rem:pencil-why-lifting` cites it too, and was re-read: its sentence on the shortfall is exact.
*Item 7*: the proof of `lem:pencil-d-glued-ends` sets up `π` and the identification "as for the
flat split" and derives `h ∈ F(q)` again; it can cite the first statement of
`lem:pencil-flat-split`, which is its Lean, with `φ` and the maps `T`. *Item 9*: nothing new;
four places write `P_q`. *Item 10*: the overview's six places; "Other proofs in the later
chapters" can say that the chapter has both proofs of the flat rank. *Item 37*: the theorem, the
flat split and the corollary are from `d = 2`, where the flat rank is `rank(q)` and `⋀²φ` is an
isomorphism; no pointer was added.

## After group 4's second commit: the coordinator's check (2026-12-20)

**C19. Group 4's second commit is verified** (`255585e7`), and with it group 4. Re-run by the
coordinator on the commit, all green: `blueprint/lint.sh`, `blueprint/verify.sh`,
`scripts/check-docstring-labels.py` (0), `notes/check-phase-note.py --all`,
`notes/phasenote.py 45d --next`, `lake build`, with no warning, `lake lint`, and
`scripts/blueprint-deps.py --summary`, whose totals are the builder's (745 nodes, 1199 pins, 31
nodes with four pins or more, 9 missing edges, 98, 156, 206). The Lean diff of the six files,
read whole, has no line outside a docstring. **Read by the coordinator**: the second half of
the subsection whole, with the reworded opener and the note that C18 asked for; each statement
against the signature of each of its nine pins, and the two equivalences that are stated with
their Lean unpinned; the proofs of the theorem, of the flat split and of the corollary, and the
count after the flat split, step by step; the credit at the flat split against the old text of
`pencil-d.tex`, whose claims and page it has; the overview's six places; the lines added to the
old files. **Checked per name at HEAD**: that no `.tex` or `.lean` file names one of the five
labels that group 4 absorbed or dropped; that the four declarations reported as left with
neither a pin nor a caller have neither; that
`ofNormals_toBodyHinge_eq_mapExtensor_pointJoinFramework` has one caller, the proof of the lemma
on the rank of the joins of the points. Nothing was corrected. **Not checked**: the credits on
their PDFs.

**C20. The builder's twelve calls are accepted, for the PI's read**, with two remarks. On calls
4 and 5: `Graph.finrank_liftingSpace_eq_three_add_deficiency_iff` is the Lean of a clause that
the corollary states, its second equivalence, and has no pin; its one caller is one of the four
declarations left with neither a pin nor a caller. If those four are deleted (design doc §9.1,
the decision on Lean with neither a caller nor a node), it takes a fourth pin at the corollary
or goes with them. For the PI, with the list of the work log's *Blockers*. On call 9: the
credit's paragraph has Whiteley's letters `(u, v, w)` for the coordinates of a plate and
`(x, y, 1)` for a point, where the chapter has `u`, `v` for bodies; it is the old text's, for
item 11's readers.

## Item 37: pointers to where dimension two is told (2026-12-20)

**What was done (one text commit).** No Lean file, node, pin or label is touched. The target is
the paragraph before `lem:pencil-d-embed-realization` (C11, *Group 3*). It has no label, so each
pointer names it as the pointer after `def:pencil-d-configuration` does, "described before" the
lemma, and says no more than the paragraph. Two sentences are added, and no other word changes:

1. *`pencil-realizations.tex`, after `def:pencil-d-realization`*, the last sentence of the
   paragraph "At `d = 3` the flat of `v` is a point of its panel", after "Dimension three is the
   subject of `sec:pencil-duality`": "Dimension two, where $\Pi_v = K^3$ and the flat is empty,
   is described before \cref{lem:pencil-d-embed-realization}." The definition says "Let `d ≥ 3`"
   and the paragraph after it names the flat a `(d−3)`-flat, so the reader asks what is left at
   `d = 2`. This paragraph reads the definition at a small dimension, and the sentence stands
   beside its pointer to dimension three. It is the first place in the body where `d ≥ 3`
   matters, so "Throughout" is not lengthened (principle F).
2. *`pencil-theorem.tex`, section 8, the paragraph "Pencil realizations in dimension `d`"*, after
   its sentence at `d = 3` (`lem:pencil-d-agrees-three`): "Dimension two, where the flat is empty
   and the hinges at each body are points of one line, is described before
   \cref{lem:pencil-d-embed-realization}." The section states the theorem for `d ≥ 3`, beside the
   planar deficiency `def_2`, so the reader of the overview asks about `d = 2` at the definition.
   The overview has no term "hinge-coplanar", so the sentence gives the hinges in the target's
   words ("points of one line").

**The places left.** `rem:pencil-d-strongest`: it is on how large the flat is at a fixed
`d ≥ 3`, and sentence 1 is two paragraphs before it. "Throughout" in `pencil-realizations.tex`:
sentence 1 is at the first place in the body where `d ≥ 3` matters. "Throughout" in
`pencil-reduction.tex`, the overview's restated theorem and the first paragraph of section 8: the
question there is whether the theorem holds at `d = 2` (below), which the target does not answer.
In `pencil-lifting.tex`, the first paragraph of "Lifted pictures" ("These are defined from
`d = 2` on … A pencil realization in dimension `d ≥ 3` is as in …"): read by the PI, and the
pointer after `def:pencil-d-configuration` is in the same subsection. The case `d = 2` after
`def:pencil-d-lifted-rank` and the flat rank from `d = 2` (groups 2 and 4): there the reader
meets the planar framework, which that pointer's paragraph defines. The overview's sentences on
pin-collinear frameworks (section 4, after the equality; section 9, "Lifting pictures"): they are
about the planar framework, not about pencil realizations in dimension two. The old opening of
`pencil-d.tex` has a pointer already, which item 9 deletes with the file.

**For the PI: a question that the target does not answer.** At the theorem in every dimension
(section 8's restated theorem, `thm:pencil-d-realization-theorem`, `cor:pencil-d-claims`, and the
opening of the reduction chapter) the reader's question is whether the theorem holds at `d = 2`.
The paragraph says what a pencil realization in dimension two is, not whether one exists at the
deficiency rank, and no node states the theorem at `d = 2`. Its Lean,
`Graph.graded_pencil_realization_theorem`, has the hypothesis `hm : 1 ≤ m` (read from the
signature; whether it is needed was not checked). No pointer is placed there.

**The writer's calls, for the PI.** (1) Two places, where the PI's words were "a few": every
other place either has a pointer a few paragraphs away or raises the question above. (2) The
sentences have the form of the old opening of `pencil-d.tex` ("Dimension two, where the
`(d−3)`-flat is empty, is described before …"), as the target has no label to cite. (3) Sentence
1 is in a paragraph that the PI has passed: it adds a sentence and changes no word.

**C21. Item 37 is verified** (`e539b291`), and its three calls are accepted, for the PI's read.
Re-run by the coordinator on the commit, all green: `blueprint/lint.sh`, `blueprint/verify.sh`,
`scripts/check-docstring-labels.py` (0), `notes/check-phase-note.py --all`,
`notes/phasenote.py 45d --next`. The diff was read whole: two sentences, each against the
paragraph before `lem:pencil-d-embed-realization`, which says what each says; no other word of
the two chapters is changed, and no sentence of the PI's in the work log. The hypothesis
`hm : 1 ≤ m` of `Graph.graded_pencil_realization_theorem` is as the writer read it. The question
at the theorem, whether it holds at `d = 2`, is the PI's; the coordinator has not looked for
the answer.

## Group 5: "The dimension of the lifting space" (item 6, 2026-12-20)

One commit. The subsection is 351 lines and 2,551 words, with its opener of the opening commit,
under the label `sec:main-component-jj`. It adds 336 lines to `pencil-lifting.tex` (2,075 to 2,411),
and the old files have 284 fewer (`main-component.tex` 3,537 to 3,311, `pencil-d.tex` 4,930 to
4,872). The account is of nodes, pins and statements.

**The main line**, in its order: the bound `dim L(q) ≤ 3 + def_2(G)` is the bound
`rank(q) ≥ 3(|V(G)| − 1) − def_2(G)` on the planar framework; KT Theorem 5.6 at `d = 2` gives a
panel-hinge framework in the plane of that rank, and the planar framework of a general picture has
at least that rank; so a general picture of a simple graph with a body, whose bodies all have
degree at least two, is regular with `dim L(q) = 3 + def_2(G)`; over the reals this is Jackson and
Jordán's theorem; the flat lifted picture over a regular picture of a connected such graph has
rank `D(|V(G)| − 1) − def_2(G)`, less than the deficiency rank by `def_2(G) − def_d(G)`; where the
two deficiencies are equal the general lifted picture has the deficiency rank; the equality of
the two does not depend on `d`. Off it: one formalization note, three paragraphs of credits.

**Read on the Lean before a statement was written**: `MainComponent/Bridge.lean` whole, statements
and proofs; `Graph.hasLiftedRankGrade_of_deficiency_two_eq` with its proof
(`Grade/ContractAdditive.lean`); the body of `Graph.IsMinLiftingPicture`; the signatures of
`Graph.finrank_span_rigidityRows_ofNormals_pencilPicturePoint`,
`Graph.three_add_deficiency_le_finrank_liftingSpace`,
`Graph.hasLiftedRankGrade_of_finrank_liftingSpace_le` and
`Graph.exists_mvPolynomial_isMinLiftingPicture`;
`PanelHingeFramework.exists_generalPosition_polynomial` with the polynomial of its proof; and the
statements of the nodes `thm:theorem-55-6-rows`,
`lem:rank-polynomial-of-le-finrank`, `def:panel-general-position`,
`lem:general-position-support-nonzero`, `lem:span-rigidityRows-eq-of-motions-eq`,
`lem:deficiency-antitone`, `rem:fresh-edge-supply`, `lem:embed-edges-simple-deficiency`,
`lem:panel-hinge-dual-molecular` with its note, `cor:pencil-d-contract-rigid` and
`thm:pencil-d-coverage`. The pins were as the coordinator's scope-pin has them. No `lake lean`
witness was run: each claim is the body or the statement of a declaration that builds.

**Where the nodes and the pins went.** Each proof was re-derived against the statement as it now
stands.

- **`lem:pencil-jj-chart`**, "The planar framework at a general picture", without "in the chart":
  for `K` infinite and `G` simple with `|V(G)| ≥ 2`, a nonzero polynomial `f` in the picture with
  `rank(q) ≥ 3(|V(G)| − 1) − def_2(G)` wherever `f(q) ≠ 0`, the planar framework recalled in the
  statement. Against the pin: it has no hypothesis on degrees and none of admissibility, as the
  statement has none, and one more, the supply of spare labels. The proof is the Lean's, step by
  step: normals `n^0` from KT Theorem 5.6; the rank polynomial `s_1`; the polynomial `s_2` whose
  non-roots are in general position, which is the product of the determinants of the first two
  coordinates of two normals and is nonzero at the normals `(1, t_v, t_v^2)`; the product `s_3` of
  the last coordinates; a common non-root `n^1`; the picture `q'` with `(q'_v, 1) = c_v^{-1} n^1_v`;
  the rank lemma a second time, at `q'`. `lem:pencil-jj-rescale` is three sentences of it, with
  the display `C((q'_u, 1), (q'_v, 1)) = c_u^{-1} c_v^{-1} C(n^1_u, n^1_v)`. **Three pins** for
  one: the lemma, and the two declarations of that step that `lem:panel-hinge-dual-molecular` pins
  too (the extensor, the motions). Without them here, `scripts/blueprint-deps.py` reports a
  missing edge from this lemma to that one (9 to 10), so they stay, by the second clause of C8.
  The statement's
  `\uses` are the nodes that the pin's type reaches, so the edge to
  `lem:pencil-lifting-planes-motions`, which had no Lean basis, is gone.
- **A formalization note after the lemma** (C18): the formalization has one more hypothesis, a
  spare edge label, and the theorem has none, with the note on the ambient sets cited for both;
  the formal proof of the theorem relabels the edges; the relabelled graph has the bodies and
  the pairs of adjacent bodies of `G`, so it is simple with the planar deficiency of `G`
  (`lem:embed-edges-simple-deficiency`) and has its closed neighbourhoods, admissible pictures,
  lifting spaces and regular pictures. The last sentence is what `lem:pencil-jj-embed-edges`
  stated. That lemma, its note of pins and `fmlnote:pencil-jj-embed-edges` are gone.
- **`thm:pencil-jj-equality`**, "The dimension of the lifting space", the overview's title: a
  nonzero polynomial `f` whose non-roots are regular with `dim L(q) = 3 + def_2(G)`; so `G` has a
  regular picture, and every regular picture has that dimension. Three pins as before, the
  three statements. Against them: `|N[v]| ≥ 3` at every body is "degree at least two" for a
  simple graph, as the lead-in says. The proof's `\uses` keep `lem:embed-edges-simple-deficiency`,
  which the Lean reaches and the text does not use (a source comment names the note).
- **`cor:pencil-d-jj-flat`**, "Equal deficiencies", from `d = 2`, as its pin is for every number
  of heights. It absorbs `cor:pencil-jj-flat`. Both proofs were read: they are one proof, with
  `def_3` for `def_d`. **Two pins**, the corollary and its form at `d = 3`, which the steps of the
  induction at `d = 3` call. The paragraph after it says what it is at `d = 2`, where the
  hypothesis holds: the bound of the lemma is an equality.
- **`rem:pencil-d-flat-class`**, restated with the same count; it ends on the corollary in
  dimension `d` from its case in a lower dimension `d' ≥ 2` (the old text: from `d' = 3`).
- **`rem:pencil-jj-count`** is not moved: it stays in `main-component.tex`, for item 10.

**The pins that went** (C8), four, 1199 to 1195 (1189 to 1185 distinct):
`PanelHingeFramework.finrank_span_rigidityRows_ofNormals_smul`, `Graph.liftingSpace_embedEdges`,
`Graph.isAdmissiblePicture_embedEdges_iff` and `Graph.isMinLiftingPicture_embedEdges_iff`, each
with a caller in `Bridge.lean`. Moved, not gone: the two rescaling pins and
`Graph.hasLiftedRank_of_deficiency_two_eq_three`. **No declaration is left with neither a pin nor
a caller**, by a search of the code with its comments stripped (a throwaway script, not
committed), which also looked at the unpinned helpers `Graph.closedNbhd_embedEdges`,
`Graph.finrank_liftingSpace_embedEdges` and `panelSupportExtensor_smul_right`.

**`scripts/blueprint-deps.py`, against the parent**: nodes 745 to 742; pins 1199 to 1195; nodes
with four pins or more 31 and 31; missing edges 9 and 9; reached only through another pinned node
98 and 98; `\uses` with no Lean basis 156 to 155; pins that nothing reaches 206 and 206. The two
reports were compared edge by edge: no missing or unbacked edge is new, and one unbacked edge is
gone (above).

**Citations.** `cor:pencil-jj-flat` is `cor:pencil-d-jj-flat` at eleven places (nine of
`main-component.tex`, two of the overview), and three went with their text.
`lem:pencil-jj-rescale` was cited outside its subsection at two places, as the scope-pin says:
the note of `lem:panel-hinge-dual-molecular` (`molecule-modelling.tex`) says of its last two
pins that the proof of `lem:pencil-jj-chart` uses them too, and the overview's sentence on
dividing a normal by its last coordinate has lost the citation, with its reason after it.
`sec:main-component-jj` has its six citations as before (`intro.tex`, `panel-layer.tex`, the two
old openings, two rows of the overview's table) and a module docstring, and each still reads
right.

**`pencil-theorem.tex`.** Three places, all citations (above). The table's rows on the dimension
of the lifting space and on equal deficiencies stand: their labels are this subsection's and the
corollary's.

**The old files.** `main-component.tex`: the old heading, with no label, a lead-in that points
here and says what is left for the last subsection and for the overview, `rem:pencil-jj-count`
(its "as above" is a citation of `sec:main-component-jj`) and item 14's three nodes. `pencil-d.tex`:
the old subsection "The flat rank in every dimension" is gone whole.

**Cut**: the old opener; `lem:pencil-jj-rescale` and `lem:pencil-jj-embed-edges` as nodes, with
the two notes; the statement and the proof at `d = 3`; "in the chart", "plane framework" and
`P_q`; the three Lean names in `\texttt`; the parenthesis of the old proof on the relabelling.
**Credits kept at their node** (C10), three paragraphs after the theorem's proof, 47 lines for
the 58 of the old head: Jackson and Jordán's theorem, with the report's Theorem 7.1, its
rod-and-pin frameworks and the published version's Lemma 4.1 and Theorem 5.1; that their frameworks
are Katoh and Tanigawa's at `d = 2`; why the argument is over the reals; Whiteley's remark on
the correspondence; Whiteley's independent case and his Theorem 5.4, with the report's Theorem
7.4. **Read on the PDFs for them** (2026-12-20, the text layer): the report, pp. 7 (the
deficiency), 9, 12, 21 and 22, with its reference [19]; the published version, pp. 259, 266, 267
and 277; Katoh and Tanigawa, pp. 648, 649 and 670 (Theorem 5.6); Whiteley 1984, p. 287;
Whiteley 1989, Theorem 3.1 (p. 83), p. 84 and Theorem 5.4 (p. 92). No credit of this subsection
is carried without reading. Two wordings follow the pages and not the old text: the theorem of
the report is stated as a rank, with the dimension of the motions from its proof, and the
dimension in the independent case as `v + 3f − i`.

**Lean, docstrings only**, four files (`MainComponent/Bridge.lean`, `MainComponent/Contract.lean`,
`Deficiency/MinimalKDof.lean`, `Pencil/Motive.lean`): the four labels that are gone, at
twenty-three places of the first three; the leads of the declarations whose pin moved or went;
the chapter file in the module docstring of `Bridge.lean`; "regular picture" in the docstrings of that file; "whose proof names
it" in four leads, which no proof does now. `scripts/check-docstring-labels.py` is at 0. Each file
is the parent's once the comments of both are stripped, and no line is over 100 characters (a
throwaway script, not committed). The full build rebuilt the four modules and no importer, with
no warning; `lake lint` passed.

**The builder's calls, for the PI's read.**

1. *`lem:pencil-jj-chart` has three pins*, the lemma and two steps of its proof, so that the
   graph keeps its edge to `lem:panel-hinge-dual-molecular` (C8). The statement states one of
   the three.
2. *The lemma is stated without the spare label*, and a formalization note after its proof says
   so, cites the note on the ambient sets, and has in one sentence what the dropped lemma on
   relabelling stated (C18).
3. *The corollary is from `d = 2`* (group 2's call 2), with a sentence on that case.
4. *The credit is three paragraphs at the theorem*, four fifths of the old head. The outline has
   a credit in one sentence; what is kept beyond that is what the overview's section 9 does not
   tell.
5. *Two credits are reworded from the pages* (above).
6. *The proof of the lemma gives the polynomial of general position*, where the old proof cited
   the definition.
7. *The letters*: `C^n` for the panel-hinge framework with normals `n`; `n^0`, `n^1`; `s_1`, `s_2`,
   `s_3` and `s` for the polynomials in the normals, `f` in the picture; `c_v`, `t_v`, `N`.
8. *The titles*: "The planar framework at a general picture", with KT Theorem 5.6 in the lead-in
   and the proof and not in the title; "The dimension of the lifting space", the overview's;
   "Equal deficiencies", the overview's paragraph.
9. *The shortfall `def_2(G) − def_d(G)` is a paragraph of text* before the corollary, with the
   rank of the flat lifted picture over a regular picture.
10. *The remark ends on a lower dimension `d' ≥ 2`*, and the paragraph after the corollary names
    the two places where the induction uses it.
11. *The opener of the opening commit is not changed*, but for its label.
12. *Places changed outside the subsection*: three citations of the overview; one sentence of a
    note of `molecule-modelling.tex`, a chapter outside Phase 45; one phrase of
    `rem:pencil-jj-count`.

**Not checked.** Whether the minor of `lem:rank-polynomial-of-le-finrank` is homogeneous in each
normal: if it is, the lemma needs neither general position nor the second use of that lemma, in
the text and in the Lean. The web page of the subsection was built and not looked at in a
browser. The PDFs were read by their text layer, not as page images.

**Seen and not changed.** `lem:panel-hinge-dual-molecular` has seven pins, and the two that it
shares with this lemma are declared in `Bridge.lean` and called there alone (`notes/FRICTION.md`
has an open `[blueprint]` entry). The docstrings of `Bridge.lean` say "plane framework", "chart" and "attains"; the docstring of the corollary's first
pin (`Grade/ContractAdditive.lean`) says "main picture". `notes/Phase45-design.md` names
`cor:pencil-jj-flat`, in the plan of the overview, and `notes/BlueprintExposition.md` the two
labels on relabelling, in its account of Phase 40c's close; neither is a live surface. The
outline above says that `molecule-modelling.tex` cites `lem:pencil-jj-rescale` once and does not
name the overview's citation.

**For the later groups.** *Group 6*: item 14's three nodes and `rem:pencil-jj-count` are under the
old heading of `main-component.tex`, which has no label; `lem:pencil-lifting-space-dim-le` says
"homogeneous picture points" and "planar picture", and `cor:pencil-deficiency-count` takes the
polynomial of the theorem over `ℚ`; the list of "Dimension three" has the corollary with
`def_2(G) = def_3(G)`, its second pin, while the lemma and the theorem are about the plane and
have no form at `d = 3`; the opening's sentence on the fourth and fifth subsections was re-read
and stands. *Item 7*: the corollary is from `d = 2`; `cor:pencil-d-contract-rigid` and
`thm:pencil-d-coverage` are named after it as its users, in the old words; the two old
chapters cite the theorem at twenty-five places, three of them in item 14's nodes. *Item 9*:
nothing new; four places write `P_q`. *Item 10*: `rem:pencil-jj-count` is where it was, its lead-in naming the overview's
section 9; that section's paragraph on the dimension of the lifting space and the three
paragraphs of credit here tell much of the same; the overview's restated theorem says
"admissible" where the theorem says "regular". *Item 37*: at `d = 2` the corollary is Jackson and
Jordán's rank for the planar framework; no pointer was added.

## After group 5: the coordinator's check, and dimension two (2026-12-20)

**C22. Group 5 is verified** (`2ced9c52`). Re-run by the coordinator on the commit, all green:
`blueprint/lint.sh`, `blueprint/verify.sh`, `scripts/check-docstring-labels.py` (0),
`notes/check-phase-note.py --all`, `notes/phasenote.py 45d --next`, `lake build`, with no
warning, `lake lint`, and `scripts/blueprint-deps.py --summary`, whose totals are the builder's
(742 nodes, 1195 pins, 31 nodes with four pins or more, 9 missing edges, 98, 155, 206). The
Lean diff of the four files, read whole, has no line outside a docstring or a section comment.
**Read by the coordinator**: the subsection whole; each statement against the signatures of its
pins, which the coordinator had read before the dispatch; the proofs of the lemma, of the
theorem and of the corollary, and the remark's computation, step by step; the statement of
`thm:theorem-55-6-rows`, which is as the proof cites it (a simple graph on at least two bodies,
`d ≥ 2`, normals in general position); the formalization note; the places changed outside the
subsection. **Checked per name at HEAD**: no `.tex` or `.lean` file names one of the four
labels that went. **Read on the PDF's text layer, as a spot check of the main credit**:
Theorem 7.1 of Jackson and Jordán's report ("Let G = (V, E) be a graph with no isolated
vertices. Then r_RP(G) = 3|V| − 3 − def(G)") and their definition of a rod-and-pin framework
and of a generic one, which are as the text has them. Nothing was corrected. **Not checked**:
the other credits on their PDFs, which the builder read.

**C23. The builder's twelve calls are accepted, for the PI's read**, with one remark, for group
6. The comparisons that groups 4 and 5 kept at their nodes, beyond the sentence of credit that
C10 asks for, are the paragraph on the reduced plate framework after
`lem:pencil-lifting-planes-motions` (group 4, first commit, call 5), the paragraph at the flat
split (second commit, call 9) and the second and third paragraphs after
`thm:pencil-jj-equality` (group 5, call 4). The outline has them in the remark of subsection 7
or out. Group 6 writes that remark and decides for each, a credit keeping its sentence at its
node, and the overview's pointers moving with what moves.

**C24. Dimension two: the PI's question, and what the coordinator found (2026-12-20).** The PI,
told of item 37's question: "Is there anything interesting to say about the d=2 case? Are we
missing anything in our formalization there?" Found, on the Lean and by a compiled witness:

- *What the case is.* At `d = 2` the flat is empty and a pencil realization is a panel-hinge
  framework in the plane (the paragraph before `lem:pencil-d-embed-realization`). Claim (b) for
  a simple graph on at least two bodies is then `thm:theorem-55-6-rows` at `d = 2`, whose
  normals are in general position. Claim (a) over the reals is Theorem 7.2 (b) of Jackson and
  Jordán's report, read on its text layer: for a multigraph with no isolated vertices, a
  body-and-pin framework of rank `3|V| − 3 − def(G)` in which the pins of each body are
  collinear. So the theorem at `d = 2` is classical, and the pencil condition adds to the
  panel-hinge theorem from `d = 3` on. In the proof, dimension two is the input: the equality
  `dim L(q) = 3 + def_2(G)` is the planar theorem, and the induction on lifted pictures
  recovers the shortfall `def_2(G) − def_d(G)`, which is zero at `d = 2`.
- *Claims (a) and (b) in the Lean.* `Graph.graded_pencil_realization_theorem` takes
  `hm : 1 ≤ m` and uses it once, in the case of a simple two-edge-connected graph
  (`Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected`). At `m = 0` that case is
  `Graph.hasLiftedRankGrade_of_deficiency_two_eq hG.connected hG.simple
  hG.three_le_ncard_closedNbhd rfl`, the corollary of equal deficiencies with
  `def_2(G) = def_2(G)`; the lemmas of the other cases are stated for every `m`. The witness,
  compiled with `lake lean` on a scratch file that is not committed: the theorem's proof with
  that one line replaced by `rcases Nat.eq_zero_or_pos m with rfl | hm` and the two branches. It
  gives the statement for every `m`, and at `m = 0`
  `HasGradedPencilRealization K 1 2 G ∧ (G.Simple → HasGradedDistinctPencilRealization K 1 2 G)`,
  on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- *Claim (c)* does not extend as defined. Condition (ii) of `PencilNondegConditions` asks
  `dim ⋂_{w ∈ S} Π_w + |S| ≤ 4`, and at `d = 2` every `Π_w` is `K^3`, so it fails for two bodies
  of degree at least three in one closed neighbourhood. Its Lean proof takes `m = r + 1`.
- *Recommended to the PI, and not decided*: `1 ≤ m` dropped from claims (a) and (b) in the Lean
  (the coverage theorem, its two corollaries and the theorem), and one sentence at the theorem
  in every dimension, that at `d = 2` the statement is the planar theorem. Claim (c) stays from
  `d = 3`, with a sentence on why. It is a Lean change, so it waits for the PI's word.

**C25. The PI's two answers of 2026-12-20, after C24, and item 39.** The coordinator put two
questions, each with three options; the PI chose the first of each.

- *Group 6.* "The 5-hour usage window is at 79% and resets in about 3 hours (05:00 UTC). Group
  6, the lifting chapter's last and largest commit, will likely need 25 to 30 points (group 5
  plus item 37 took about 32), so dispatching now would probably pass 100% mid-run and spill
  into your extra usage credits. How should I proceed?" The PI: "Wait for the reset
  (Recommended)", whose description was "I keep this session warm with a small ping every half
  hour and dispatch group 6 just after the window resets, then verify it as usual. Needs this
  session left open." The estimate of 25 to 30 points is the coordinator's, from one group.
- *Dimension two.* "On dimension two: the Lean theorem assumes d ≥ 3, but a scratch proof I
  compiled shows claims (a) and (b) also hold at d = 2 with about five lines changed (there
  they are the classical planar theorem of Katoh and Tanigawa, and of Jackson and Jordán over
  the reals; claim (c) does not extend). Do you want this taken up?" The PI: "Open a Lean item
  (Recommended)", whose description was "A new work-log item: drop the hypothesis from claims
  (a) and (b) in the Lean and add one sentence at the theorem saying that at d = 2 it is the
  planar theorem. Run after group 6, in its own commit."

So **item 39** is opened in the work log, one Lean commit after group 6. What it touches, read
at `f7d8e8bd` by grep (callers and pins; a hypothesis until its builder has re-read them):

- `Grade/Coverage.lean`: `Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade` (it splits
  `m = 1 ∨ 2 ≤ m`; the case `m = 0` is the corollary of equal deficiencies with `rfl`, as C24
  has it), `Graph.HasLiftedRankGrade.of_twoEdgeConnected` and
  `Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected`, which pass `hm` on;
  `Grade/Reduction.lean`: `Graph.graded_pencil_realization_theorem`.
- Callers that pass the hypothesis: `Grade/Generic.lean` (`Graph.graded_pencil_claims`, twice,
  and `hG.hasLiftedRankGrade (by omega)` in the proof of claim (c));
  `MainComponent/Statements.lean` and `Nonvacuity.lean` call `Graph.graded_pencil_claims`, which
  keeps `1 ≤ m` for claim (c) unless its builder splits the claims.
- Nodes pinned on them, whose statements say `d ≥ 3`: `thm:pencil-d-coverage`
  (`pencil-d.tex`, item 7's to rebuild), `lem:pencil-d-distinct-statement` and
  `thm:pencil-d-realization-theorem` (`pencil-reduction.tex`, the exemplar, which the PI has
  read), `cor:pencil-d-claims` (`pencil-d.tex`). A statement changes with its pin, in the same
  commit (`CombinatorialRigidity/CLAUDE.md`, *Forward-mode slices*); the sentence that the PI
  asked for is at the theorem in every dimension, and the overview's section 8 restates it.
- `exists_hasPencilPlaneRealization_one_iff`, which has neither a pin nor a caller, is the
  Lean of what a pencil realization at `d = 2` is: the item may give it a pin.

## Group 6: "Dimension three" completed, and "Examples and remarks" (item 6, 2026-12-21)

One commit, the chapter's last. `pencil-lifting.tex` is 2,833 lines (2,411 before): "Dimension
three" is 262 lines with its two lemmas of group 1, and "Examples and remarks" 327. The old files
have 294 fewer (`main-component.tex` 3,311 to 3,058, `pencil-d.tex` 4,872 to 4,843, and the 12 of
`pencil.tex`, which is deleted with its line of `chapter/main.tex`). The account is of nodes, pins
and statements.

**The main line of "Dimension three"**, after the two lemmas and the two paragraphs of group 1: in
`(C', n, p)` adjacent bodies have distinct points and their panels can coincide, so `C'` is not
the panel-hinge framework with the normals `n_v`; the two realizations have one rank, so each
statement about `rank(q, z)` is one about `(C', n, p)`; a list of five items, one to each of
subsections 1 to 5, each result at `d = 3` beside the statement of the overview's section 4;
`lem:pencil-lifted-lose-nothing`, a node of the overview, as a converse up to a projective
transformation. **Of "Examples and remarks"**: the theta graph, and the cycle on seven bodies in
dimension four; `dim L(q) ≤ |V(G)|` and `3 + def_2(G) ≤ |V(G)|`; the counts of parameters; two
remarks on scene analysis.

**Read on the Lean before a statement was written**: `MainComponent/Parameters.lean` whole; the
signatures of the seven pins at `d = 3` that the list names
(`Graph.IsAdmissiblePicture.exists_smul_eq_interpolant`,
`Graph.finrank_span_rigidityRows_ofNormals_flat`, `Graph.hasLiftedRank_of_finrank_liftingSpace_le`,
`Graph.hasLiftedRank_of_deficiency_two_eq_three`, `Graph.hasLiftedRank_of_exists`,
`Graph.finrank_span_rigidityRows_ofNormals_smul_add_affineLifts`,
`finrank_span_rigidityRows_pencilConfigFramework`) and of
`Graph.IsAdmissiblePicture.hasPencilPanelRealization_pencilConfigFramework`. Read in the text: the
statements of every node of subsections 1 to 5, the proofs of `thm:pencil-d-flat-rank` and of
`lem:pencil-flat-split`, the overview's section 4 whole and its section 9 whole, and the
statements of `lem:block-rank-ear`, `lem:relative-deficiency-rank-bound` and `thm:pencil-d-cycle`.
No `lake lean` witness was run: each claim is the statement of a declaration that builds, or a
computation written out below.

**The list of "Dimension three", item by item**, each claim against the statements above.

- *Lifted pictures.* The first statement of `rlem:pencil-theorem-lifting` is the last of
  `lem:pencil-d-condition-linear` with one height; `Π_v` is `ζ = aξ + cη + eω`, and `n_v` is a
  nonzero multiple of `(a, c, −1, e)` (the lemma's second pin); the second statement is
  `lem:pencil-config-distinct-realization`.
- *The general lifted picture.* The statement at `d = 3`, with the deficiency rank
  `6(|V(G)| − 1) − def_3(G)`; `rprop:pencil-theorem-lifting`; the polar of the realization of
  `lem:pencil-d-lifted-rank-distinct`; and `rlem:pencil-theorem-one-witness` as a case of
  `lem:pencil-d-lifted-one-witness`, since an admissible picture with
  `dim L(q_0) = 3 + def_2(G)` is regular by `lem:pencil-lifting-space-deficiency` alone.
- *Linear maps.* `rank(q, tz + a) = rank(q, z)`, with the map of `K^4` written out, which moves
  the points in the overview and the normals here; the embedding at `d' = 2`, which adds
  `3(|V(G)| − 1)`.
- *The flat lifted picture.* `rank(q, 0) = 6|V(G)| − 3 − dim L(q)` (the theorem's second pin); the
  two proofs, the overview's being that of `lem:pencil-flat-split` at `d = 3` and `z = 0`, where
  the maps `T` are the motions of `C'`, `Σ` is the image of `⋀²ι` and the kernel of `⋀²φ` has
  dimension three; `F(q)` and the lower bound; the corollary with `def_3`.
- *The dimension of the lifting space.* The lemma and the theorem are about the plane; the
  corollary with `def_2(G) = def_3(G)` (its second pin); the shortfall.

Not in the list: the span `W'` of `lem:pencil-join-flat` for the kernel of `⋀²φ`, which the
account of group 4 proposed "if item 7 has that node by then". It is still a node of
`main-component.tex`.

**Where the nodes and the pins went.**

- **`ex:pencil-theta`** (mc 27, keep), restated in the chapter's words, at `d = 3`: the two
  deficiencies, the picture over `ℚ`, `dim L(q) = 4`, that `q` is regular, the flat rank 29, the
  fold, its rank 30, and the general lifted picture over `ℚ`. The computation of the rank of the
  fold is four sentences that cite the overview's section 4, where it is in full, with
  `lem:pencil-config-point-join-rank` and `lem:block-rank-ear`. It no longer cites
  `lem:pencil-three-points`, `def:hinge-constraint` or `def:relative-screws`. The cycle on seven
  bodies has its deficiencies derived (a partition into `k ≥ 2` parts has value at most `k − D`).
  Checked by hand for the account: admissibility of the picture at each closed neighbourhood;
  that the fold is in `L(q)` (`ζ = 0` on `N[a]`, `ζ = ξ` on `N[b]`); the determinant `−1` of
  `p_a, p_3, p_4, p_b`; `5·3 + 3 − 6 = 12`; `35 + 24 = 59 < 60`.
- **`lem:pencil-lifting-space-dim-le`** (item 14), "The lifting space has at most one dimension
  for each body", for a picture of a multigraph: `dim L(q) ≤ |V(G)|`, with equality exactly when
  every height lies in `L(q)`, and over an admissible picture exactly when `|N[v]| = 3` at every
  body. Three pins as before, their roles in a source comment. Against the second pin: its
  heights are those that vanish off `V(G)`, which in the text are all the heights (the note on
  the ambient sets). The proof is re-derived, without "homogeneous picture points", and its first
  paragraph is the inclusion `L(q) ⊆ K^{V(G)}`, where the old one restricted heights to `V(G)`.
- **`cor:pencil-deficiency-count`** (item 14), for a simple graph with a body whose bodies all
  have degree at least two, as `thm:pencil-jj-equality` is stated; `|N[v]| = 3` is kept beside
  "degree two", with the citation of `def:pencil-closed-nbhd`. Two pins as before.
- **`rem:pencil-parameter-count`** (item 14), with its hypotheses said first (`d = 3`, a simple
  graph, degrees at least two; an infinite field for the count over a general picture). "The Lean
  does not state the counts" is "are not formalized". The four counts and the two graphs
  `K_{2,3}` and `K_{3,3}` are the old text's, each re-computed.
- **`rem:pencil-scenes`**, "Scenes", new, three paragraphs: `S_G`, a scene, the equations and
  their sources, `L(q)` as the heights of the scenes, and the scene as `(C', n, p)`; the polar
  form, with Whiteley's polar reading, Crapo's concurrence geometries and the section by
  `ζ = 0`, which is the planar framework of `q`; several heights, with Whiteley's Definition 7.2,
  Crapo and Ryan's lift, and one sentence on the hinges, which are not linear in the heights
  from `d = 4`.
- **`rem:pencil-plates`**, "Scenes as motions of plates", new, two paragraphs: the reduced plate
  framework, and the plates in a plane at `d = 3` and `z = 0`.
- **`rem:pencil-maxwell-cremona`** (mc 28) and **`rem:pencil-jj-count`** (mc 43) are not moved:
  the overview's section 9 does not have its text of item 10 yet. They stay in
  `main-component.tex`, each under a lead-in that names that section, and each now takes `S_G`
  from `rem:pencil-scenes`.

**`scripts/blueprint-deps.py`, against the parent**: every total is the parent's (742 nodes, 1195
pins, 31 nodes with four pins or more, 9 missing edges, 98, 155, 206). The two reports, with the
positions in the files removed, differ in two rows of the table of chapters alone: the two nodes
of item 14 are counted in `pencil-lifting` (36 nodes) and no longer in `main-component` (61). No
pin went, and no declaration is left with neither a pin nor a caller.

**C23, decided for each comparison.**

- *The reduced plate framework* (after `lem:pencil-lifting-planes-motions`): moved, as it was,
  to `rem:pencil-plates`. One sentence of credit is at the lemma, with Whiteley's Proposition 4.1.
- *The plates in a plane* (after the flat split): moved to `rem:pencil-plates`, with its first
  sentence naming `C'`. One sentence of credit is at the lemma. Whiteley's letters `(u, v, w)`
  for the coordinates of a plate are `(α, β, γ)`, as `u` and `v` are bodies (C20).
- *The second and third paragraphs after `thm:pencil-jj-equality`*: not moved. They say whose
  the theorem is over the reals and in the independent case, and why the proof here is another,
  which is the credit of that theorem. Their pointer to the reduced plate framework is to
  `rem:pencil-plates`.
- *The two eliminations* (after `lem:pencil-lifting-planes-dim`), which C23 does not name: not
  moved.

**The old text placed.** The paragraph on scene analysis of `sec:main-component-carrier`: the
first paragraph of `rem:pencil-scenes`, without what the nodes of groups 1 and 2 have (the name,
the trivial scenes, `Aff(q)`). Why the normals are the lifted points and not the plane normals:
the paragraph after the two paragraphs of group 1 in "Dimension three", in four sentences.
Whiteley's polar reading: the second paragraph of `rem:pencil-scenes`, with "the planar framework
of `q`" for `P_q`. The two paragraphs of `pencil-d.tex` on several heights and on the hinges: its
third paragraph. **Credits**, none cut: each `\cite` of the moved text is in the two remarks, and
`blueprint/lint.sh` check 2 passes. **No credit was read again on its PDF**: each is the old
text's, with its page.

**Cut**: the old opener's sentences on scenes and their sources, and the old opening's credit to
Jackson and Jordán, which is at the theorem; the sentence "We end the subsection with an
example"; from the example, the full computation of the rank of the fold; from the lemma's proof,
the restriction of heights to `V(G)`; in `pencil-d.tex`, the sentence on the objects that the
chapter restates.

**The labels.** `sec:main-component-carrier` is gone. Its five citations: two went with their
sentences (the old openings), one with its paragraph (`pencil-d.tex`), and two are of
`rem:pencil-scenes` (the text of `sec:pencil-d-lift`, item 9's, and the overview's section 9).
`sec:pencil` is gone with its file. Its four citations: `sec:pencil-lifting` in `intro.tex`,
twice, and in the overview's first paragraph, and a rewritten sentence in "Where the details
are". Subsections 6 and 7 have no label, as the plan has it.

**`pencil-theorem.tex`.** Its opening lists the five chapters, with `sec:pencil-lifting`. Section
9: "Where the details are" says what `sec:pencil-lifting` has, with the flat split and the flat
rank in every dimension, which the paragraph placed in `sec:pencil-d`; "Lifting pictures" cites
`rem:pencil-plates` for the paragraph that moved; "Several heights, and the lifts" cites
`rem:pencil-scenes`, where it cited `sec:pencil-d-carrier` and `sec:main-component-carrier`.
**`intro.tex`**: the five chapters after the overview are named with the lifted pictures third,
"all three in every dimension, one in dimension three".

**The opening, re-read (C1).** One sentence is added to the paragraph on the order of the
subsections, after the sentence on the second: "Each of the next three ends with a case of this
statement." The paragraph after `def:pencil-d-lifted-rank` says which.
**`rem:pencil-why-lifting`, re-read**: its citations of `thm:pencil-d-flat-rank`,
`thm:pencil-jj-equality` and `lem:pencil-lifted-lose-nothing` are exact against the statements
and against the last paragraph of "Dimension three". Nothing changed.

**The old files.** `main-component.tex`: its opening names `sec:pencil-lifting` for the
configurations, in two shorter paragraphs; the old first subsection has no label, a lead-in, the
lifting system with weights (item 7) and `rem:pencil-maxwell-cremona`; the old subsection on the
dimension has a lead-in and `rem:pencil-jj-count`. `pencil-d.tex`: its opening says that its
configurations are the lifted pictures of `sec:pencil-lifting`; the old subsection on
configurations has a lead-in and the two nodes of item 7.

**Lean, comments only**, three files of `Pencil/MainComponent`: the module docstrings of
`Carrier.lean` and `Configuration.lean`, which named `sec:main-component-carrier`, name the
chapter file and its subsections; a line comment of `ContractAdditive.lean` names
`lem:pencil-d-rank-scale-shift`, where it had the label that group 3 absorbed. No module
docstring names `main-component.tex` or `pencil-d.tex` for a node of this chapter (*The debts*,
the docstrings: by a search of the docstrings that name a chapter file).
`scripts/check-docstring-labels.py` is at 0. The full build rebuilt the three modules and no
importer, with no warning; `lake lint` passed.

**The gates, at the builder's hand** (2026-12-21). Green: `blueprint/lint.sh`,
`scripts/check-docstring-labels.py`, `scripts/blueprint-deps.py`, `notes/check-phase-note.py`,
`lake build` and `lake lint`. `blueprint/verify.sh` did not start at the builder's first run: the
Python interpreter of the blueprint venv was no longer installed on the machine. Its three steps
were then run by hand, and passed: `latexmk` for the print build, with no undefined reference in
its last pass; `plastex` for the web build, with the venv's packages under another Python 3.13,
with no package-load error and `lean_decls` written anew; `lake exe checkdecls`, silent. The coordinator then rebuilt the venv on Python 3.14 with the
same package versions (the PI's call, 2026-12-21), and `blueprint/verify.sh` passed whole on this
tree, as did the coordinator's re-runs of `lake build` of the three modules, `lake lint`,
`blueprint/lint.sh`, `scripts/check-docstring-labels.py` and `notes/check-phase-note.py`.

**The builder's calls, for the PI's read.**

1. *The list has five items, one to a subsection*, where the exemplar's has one to a case. Each
   names the overview's statement and the node, and says what differs.
2. *A paragraph before the list says why `C'` is not the panel-hinge framework of the planes*,
   from the old text, with the flat picture as its example. It introduces the coordinates
   `(ξ, η, ζ, ω)`.
3. *`lem:pencil-lifted-lose-nothing` is the last paragraph of "Dimension three"*, restated in
   four sentences, and stays a node of the overview (call 13 of the outline).
4. *The example cites the overview for the rank of the fold*, with its steps in four sentences.
5. *Two remarks on scenes, not one* (the outline has one): the dictionary with the polar form and
   several heights, 66 lines; the plates, 49 lines. With the two paragraphs moved there (C23),
   one remark would have been over a hundred lines.
6. *The three paragraphs of credit at `thm:pencil-jj-equality` stay* (C23).
7. *The two remarks of item 10 are not moved*, and cite `rem:pencil-scenes` for `S_G`.
8. *The titles*: "The lifting space has at most one dimension for each body" (the old "per
   body"); "Scenes"; "Scenes as motions of plates".
9. *The corollary is stated by degrees*, as the theorem is, with `|N[v]| = 3` beside it.
10. *One sentence is added to the opening*, which the PI has read (C1).
11. *Places changed outside the chapter*: `intro.tex`, two; the overview, four; a sentence each
    in two lead-ins of the old files, and the two old openings.

**Not checked.** The credits on their PDFs. The web pages were built and searched for an
unresolved reference, not looked at in a browser.

**Seen and not changed.** `blueprint/AUTHORING.md` and `blueprint/SETUP-AND-PITFALLS.md` each name
`pencil.tex` once, the first in the PI's words on the audience, the second in a list of older
workarounds. `ROADMAP.md` names it in the rows and sections of closed phases. The glossaries of
the two old openings still define "flat configuration" and `P_q`, which item 9's text uses at
four places. The overview's section 4 says "the general lifted picture of `G` has rank `r`", and
its restated theorem says "admissible" where the theorem says "regular": item 10's. The module
docstring of `Configuration.lean` says `F_p` for the framework `C'`.

**For the later items.** *Item 39*: C24 and C25, above. *Item 11*: the chapter is whole, and its
two reads are due. *Item 7*: `def:pencil-weighted-lifting-system`,
`lem:pencil-d-contract-magnified-rank` and `lem:pencil-d-join-independence-open` are what is left
of the two old subsections; `lem:pencil-join-flat` has the span `W'`, the kernel of `⋀²φ` at
`d = 3`, which the list of "Dimension three" can cite once the node is in the induction chapter;
`ex:pencil-theta` cites `thm:pencil-d-cycle`. *Item 9*: `sec:pencil-d-lift` cites
`rem:pencil-scenes`; four places write `P_q`. *Item 10*: the two remarks, each under a lead-in
that names section 9; "Where the details are" still names `sec:main-component` and
`sec:pencil-d`; the overview's theta graph and `ex:pencil-theta` tell one computation, the
second by citing the first. *Item 12*: labels for subsections 2, 6 and 7.

## The PI's read of groups 2 to 6, and figures (2026-12-21)

**PI, 2026-12-21:** at the open of a session:

> Let's continue Phase 45d. I've read the new lines in blueprint/src/chapter/pencil-lifting.tex and
> they seem OK, though I think a lot of the descriptions could benefit from figures, which I guess
> we're adding later on.

**The coordinator's readings, not the PI's words.** (1) "The new lines" are groups 2 to 6, with
`rem:pencil-why-lifting` as item 38 cut it and the clause of the opening that names it: the PI has
now read the chapter whole. No point is raised on the text, so the calls of groups 2 to 6 stand.
(2) Not said to be read: the places of `pencil-theorem.tex` and `intro.tex` that changed with these
groups, item 38's text and item 37's two sentences (the work log, *Current state*, has the list).
(3) *Figures.* The queued phase PENCIL-FIGURES was scoped to the chain steps alone, so the PI's guess
was only partly true of it. Its entry now has this chapter, with the PI's words and the
coordinator's candidates (`notes/Phase45-design.md` §9.4). No figure is drawn in 45d, and items 7
and 9 leave their figures to that phase too.

## Item 39: claims (a) and (b) from dimension two (2026-12-21)

One Lean commit with its nodes, by the coordinator, from C24 and C25, each re-read on the source.

**The Lean.** `1 ≤ m` is dropped from `Graph.SimpleConnectedTwoLeDegree.hasLiftedRankGrade`,
`Graph.HasLiftedRankGrade.of_twoEdgeConnected`,
`Graph.hasGradedDistinctPencilRealization_of_twoEdgeConnected` and
`Graph.graded_pencil_realization_theorem`. The new case `m = 0` of the first is
`Graph.hasLiftedRankGrade_of_deficiency_two_eq` with `rfl`, as C24 had it. The lemmas of the other
cases of the reduction (`Grade/Arms.lean`) were stated for every `m` already.
`Graph.graded_pencil_claims`, the main result, keeps `1 ≤ m`, which its third conjunct uses, and its
statement is unchanged: no main result's statement changes.

**The nodes.** `thm:pencil-d-coverage`, `lem:pencil-d-distinct-statement` and
`thm:pencil-d-realization-theorem` say `d ≥ 2`. `cor:pencil-d-claims` and the overview's
`rthm:pencil-theorem-every-dimension` stay at `d ≥ 3`, with claim (c). The coverage's proof at
`d = 2` is `cor:pencil-d-jj-flat`. After the theorem's proof, the sentence the PI asked for, a
paragraph: at `d = 2` the theorem is Katoh and Tanigawa's in the plane. In section 8 of the overview,
a paragraph with a pointer to it, and why claim (c) starts at `d = 3` (condition (ii) at
`Π_w = K^3`, C24).

**The credits, read on their sources.** KT Theorem 5.6 (p. 670) is for every multigraph, and
`thm:theorem-55-6-multigraph`, for `d ≥ 2`, every infinite field and every multigraph with a body,
gives a hinge-coplanar panel realization at the deficiency rank: at `d = 2` that is the first claim,
word for word. The second, for a simple graph on at least two bodies, follows from
`thm:theorem-55-6-rows`, whose normals are in general position. Jackson and Jordán's Theorem 7.2 (b)
(the report, p. 21) is the first claim over the reals, for a multigraph with no isolated vertices.

**The calls, for the PI.**

1. *The reduction's other lemmas still say `d ≥ 3`* (at most two bodies, a cut with its two lemmas,
   parallel edges, loops), and the theorem's proof says that they hold at `d = 2` with the same
   proofs. Each proof was read at `d = 2`, where `Π_v = K^3` and `D = 3`, and each pin is for every
   `m`. The other way is `d ≥ 2` in five more statements of the exemplar and in the definitions of
   the realizations chapter, whose text is about a `(d−3)`-flat.
2. *Two statements end with the reading of the definition at `d = 2`*, in the words of
   `lem:pencil-d-embed-realization`, since a statement is read alone in the dependency graph.
3. *A paragraph, not one sentence, at the theorem*: the two claims have different sources.
4. *The openings are not changed*: that of the reduction chapter and the overview's section 8 say
   "in every dimension `d ≥ 3`", which is where the pencil condition says something.
5. *`exists_hasPencilPlaneRealization_one_iff` is still unpinned*: no node of the item is about it.

**The gates** (2026-12-21), all green: `lake build` of the whole project, with no warning;
`lake lint`; `blueprint/verify.sh`; `blueprint/lint.sh`; `scripts/check-docstring-labels.py` (0);
`scripts/blueprint-deps.py`, every total the parent's (742 nodes, 1195 pins, 31, 9, 98, 155, 206);
the instance at `m = 0` compiled, and the axioms of the theorem, the coverage and
`Graph.graded_pencil_claims` are `propext`, `Classical.choice` and `Quot.sound`. Not looked at in a
browser. Two spikes of Phase 43, `N1Spike.lean` and `NormalSpike.lean` in `notes/pencil-natural/`,
pass the dropped hypothesis; they are frozen records of their tree, and are not updated.

## The builder's calls, for the PI's read

The coordinator's decision on each is in parentheses; the PI has read none.

1. *The order of the subsections is the chapter's own.* The statement about the general lifted
   picture, with the lemma that one lifted picture suffices, is second, where the overview's
   section 4 has it last and the old chapters had its parts in three places. Each of subsections
   3 to 5 then ends with what it gives the induction (a lower dimension, the flat corollary,
   equal deficiencies), stated with a definition that the reader has. (Accepted, C1.)
2. *The comments at `d = 3` are one subsection, the sixth*, before "Examples and remarks", as in
   the realizations chapter. It has the two nodes on the lifted points as points, and then each
   result of the chapter at `d = 3` beside the overview's statement, a list, as the exemplar's
   last subsection has since item 36. Subsections 1 to 5 are in dimension `d` alone, but for two
   sentences after the first definition. (Accepted.)
3. *A statement at `d = 3` that is the polar of the one in dimension `d` stays a node, in
   "Dimension three"; one that is the case of one height merges*, with both pins and no clause at
   `d = 3` in the statement (*Fates changed*, 1). (Accepted; the pins by C8.)
4. *`lem:pencil-d-lifted-rank-three` is folded into a note* (*Fates changed*, 2). (Accepted.)
5. *Item 14's three nodes are in "Examples and remarks"*, which no later proof uses. (Accepted.)
6. *A lifted picture has any heights*, as in the overview's section 4 and in the formalization,
   and a statement says "with heights in `L(q)`" where it needs them. The overview's section 8
   defines a lifted picture in dimension `d` with heights in `L(q)`. (Accepted; group 1 changes
   that sentence, C3.)
7. *The planar framework of `q` is the lifted picture of `q` in dimension two*, with no height.
   So lifted pictures are defined from `d = 2` and pencil realizations from `d = 3`, and the flat
   rank is the embedding at `d' = 2`. The first paragraph of subsection 3 has the case `d' = 2`
   in these words, as `lem:pencil-d-embed-config-rank` states it. (Decided by the coordinator for
   every group, C4, with a check for group 1; kept for the PI.)
8. *The titles*: "Lifting pictures", the overview's; "The general lifted picture", the title of
   the overview's proposition; "Linear maps of the lifted points" for the changes of the heights
   with the embedding; no title says "in every dimension".
9. *The opening is 353 words in 42 source lines* (the exemplar's 366 in 46, the realizations
   chapter's 186 in 26). It uses "admissible" and "the general lifted picture" before the chapter
   defines them, as the two passed openings use their terms.
10. *Withdrawn.* The draft had four sentences in four of the seven first paragraphs; each now
    has at most three (C5). What left them: that an invertible linear map of `K^{d+1}`
    does not change the rank, the reason for subsection 3's first sentence; that a lifted
    picture at `d = 3` has one height; the reference to `rem:pencil-parameter-count`. Their
    groups have these in the body.
11. *A picture at which `dim L(q)` is least has no name.* The glossary drops "main picture" for
    the phrase, and the chapter has it in words. A one-phrase name was a candidate ("regular
    picture", as a regular framework is one whose rigidity matrix has the largest rank). (No new
    term, C6; the coordinator puts the candidate to the PI.)
12. *The note on the ambient sets is at the end of the first subsection*, under the label
    `fmlnote:pencil-lifting-space`, the one label of the notes it takes that is cited.
    (Accepted.)
13. *`lem:pencil-lifted-lose-nothing` stays a node of the overview*, and "Dimension three" cites
    it. The table's outline lists it in this chapter. (Accepted.)
14. *`pencil.tex` goes with this item's last group*, where the work log had the three old files
    deleted at item 9's last commit: its one subsection is this chapter's. (Accepted, C7; the work
    log's item 9 says so now.)
15. *The chapter's label is new*, `sec:pencil-lifting`, and the subsections take old labels only
    as their groups land (*The groups*, the labels). (Accepted.)

## Not checked

- No proof was re-derived, in the text or against the Lean. The old text of every row above was
  read whole, statements and proofs.
- Whether the overview's section 9 has every credit and comparison of the old source paragraphs.
- What `scripts/blueprint-deps.py` reports after a merge that leaves a helper unpinned.
- Whether `fmlnote:pencil-lifted-main-picture-open` still records a departure once its lemma is
  restated.
- For C4, read and not run as a gate: `pencilConfigPointGrade_eq_pencilPicturePoint`
  states that with no height the lifted point is `(x_w, y_w, 1)`, and the proof of the flat rank
  in `Grade/Flat.lean` rewrites the lifted points at no height to it. Group 1 runs the gate.
