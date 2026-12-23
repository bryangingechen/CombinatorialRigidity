# The text of Phase 45 that the PI has not read

Phase 45 closed on 2026-12-22, at the PI's word, before the PI had read all of it (`notes/Phase45d.md`, *Decisions*).
This is the list of what is not read, in the order of the blueprint, with the labels of today. **PENCIL-FIGURES takes
the PI's comments on it at its open** (`notes/Phase45-design.md` §9.4), with the findings on the Lean and the two open
points at the end of this file. **Phase 46 (PENCIL-NONDEG) ran first and changed some of this text**, and Phase 47 (PENCIL-STEPS), a
cleanup of the Lean, changes a little: section 8 lists both. LIFT-RANK comes before PENCIL-FIGURES too (the PI, 2026-12-23).

**How to use it.** Three chapters are to be read whole; the rest is passages of chapters that the PI has read. The files
linked here are the accounts of the commits, with every call of a writer. Most were written before the labels were
renamed on 2026-12-22, and `item12-labels.md` has the table of old and new names. Files without a directory are in
`notes/pencil-read/`; chapters are in `blueprint/src/chapter/`.

**In brief**

| Chapter | Not read |
|---|---|
| `pencil-theorem.tex`, the overview | the passages below |
| `pencil-realizations.tex` | four sentences |
| `pencil-lifting.tex` | what the two reads and the later commits changed |
| `pencil-reduction.tex` | dimension two |
| `pencil-induction.tex` | **all** |
| `pencil-cases.tex` | **all** |
| `pencil-nondegenerate.tex` | **all** |
| `intro.tex`, `deficiency.tex`, `molecular-induction.tex`, `rigidity-matrix.tex` | a few sentences each |

## 1. The overview, `pencil-theorem.tex`

Two files list places over the whole chapter, and are to be read beside this section:

- **`item10-overview.md`**: every place changed to follow the six chapters (2026-12-22). In it are three proofs of
  section 6 that are now other proofs (three interior bodies, two interior bodies, the additive set), and the four new
  paragraphs of section 9.
- **`item20-objects.md`**: 105 places reworded so that no mathematical object acts (2026-12-17), eight of them changed
  in content.

By section, what is not in those two files or stands out in them:

- **"The theorem"** (`sec:pencil-theorem-statement`)
  - the note after `thm:pencil-realization-theorem`;
  - in "The plan of the proof", the sentence on why the proof uses lifted pictures (item 38);
  - the places of this section and of section 9 that changed with the end of the lifting chapter (four in the two;
    `lifting.md`, *Group 6*).
- **"Preliminaries"** (`sec:pencil-theorem-prelim`): "Closed neighbourhoods" (item 10).
- **"Examples"** (`sec:pencil-theorem-examples`): "Mutually incident bodies" with
  `rlem:pencil-theorem-mutually-incident`; the caption of `fig:pencil-mutually-incident`; here and later in the
  chapter, the citations of `lem:pencil-mutually-incident`, the lemma on mutual incidence (item 26).
- **"Lifting pictures"** (`sec:pencil-theorem-lifting`)
  - the proof of `lem:pencil-lifted-lose-nothing` (`∧` for `∨`);
  - "Why lifted pictures", a paragraph (item 38, with the writer's four calls: `lifting.md`, *Item 38*);
  - the sentences after `rlem:pencil-theorem-one-witness`, with the term "regular picture".
- **"The reduction"** (`sec:pencil-theorem-reduction`): "Why every multigraph" and the paragraph after it; the proof of
  `rthm:pencil-theorem-reduction`, with its last case "The loops" and the order of the three cases on at least three
  bodies; the caption of `fig:pencil-reduction-cases`.
- **"The induction on lifted pictures"** (`sec:pencil-theorem-induction`): "The class of graphs", moved here from the
  reduction chapter; "Shorter chains", "Some step always applies", and all from `rthm:pencil-theorem-additive-set` to
  the end (`item10-overview.md`, (a), (b) and (d)).
- **"Nondegenerate realizations"** (`sec:pencil-theorem-nondegenerate`)
  - before the definition of nondegeneracy, the sentence on the degree (item 11);
  - "A parametrization", and the account of claim (c) from there on (items 9 and 10; `item10-overview.md`, (c)).
- **"Every dimension"** (`sec:pencil-theorem-every-dimension`)
  - "The reduction", the paragraph on its cases in dimension `d`;
  - in "Pencil realizations in dimension `d`", the sentence on dimension two (item 37, with its calls: `lifting.md`,
    *Item 37*), and in "Nondegeneracy in dimension `d`" the sentence on the bound `4 - |T|` (item 11);
  - the paragraph on claims (a) and (b) at `d = 2`, and why claim (c) starts at `d = 3` (item 39);
  - in "Lifted pictures in dimension `d`", two sentences: that the lifted picture has any heights, and that the
    condition holds exactly when they lie in `L(q)`;
  - "Third", the ranges of the chain steps, and "Claim (c)", on lifts (items 9 and 10).
- **"Classical and new; where the details are"** (`sec:pencil-theorem-sources`)
  - "Lifting pictures": Crapo and Whiteley's Example 4.4, and the last paragraph, on two places in the sources
    (item 38);
  - "What is new"; "How many pencil realizations there are"; "Open questions"; "An earlier proof at three interior
    bodies";
  - "Where the details are", with its table; above all the sentence on the flat rank in every dimension, and three rows
    of the table (item 5);
  - "Where the cases of the reduction are proved"; "Other proofs in the later chapters";
  - "The two forms in the later chapters": the sentences before the dictionary, and the dictionary, with the row on
    regular pictures.
- **"Two remarks on the lifting space"** (`sec:pencil-theorem-remarks`): the subsection is new. Its two remarks,
  `rem:pencil-maxwell-cremona` and `rem:pencil-whiteley-count`, are moved here from an old chapter (`nondegenerate.md`,
  *Outside the chapter*).
- **Citations** re-aimed when the realizations chapter was rebuilt (`realizations.md`, *The rebuild, (a)*, *(b)* and
  *(d)*), and when the last chapter was redrafted, with one row of the dictionary (`nondegenerate-reads.md`, *Outside
  the chapter*).

## 2. `pencil-realizations.tex`

The PI has read the rest whole.

- "The definition" (`sec:pencil-realization-definition`): the sentence on dimension two after
  `def:pencil-d-realization` (item 37); and a sentence of the note after it, not said to be read.
- "The deficiency rank, distinct panels and nondegeneracy": the last two sentences of the paragraph on open conditions,
  before "At `d = 3`". They were wrong, and are corrected (2026-12-22).

## 3. `pencil-lifting.tex`

The PI has read the chapter whole (2026-12-20 and 21). Not read is what changed after that:

- **what the two reads changed**: the lists *Prose that is new or substantially changed since the PI read the chapter*
  of `lifting-reads.md`, one for the first three subsections and one for the last four. The chapter's three examples
  (`ex:pencil-theta`, `ex:pencil-not-regular`, `ex:pencil-seven-cycle`) are in the second;
- `lem:pencil-planar-framework-general`, its lead-in and its proof, which is another proof (`lifting-reads.md`, *The
  Lean commit*);
- the chapter's opening, where it names the two chapters on the induction;
- `def:pencil-lifted-rank`, in two parts since 2026-12-22, with "lifts to full rank over `q`", and the paragraph after
  it on the full rank;
- `lem:pencil-rank-collineation`, which states the rank alone, with its proof and the remark on the inverse transpose
  after it (the PI's answer of 2026-12-21; `induction.md`, *One lemma for two steps*);
- not said to be read: a sentence of the note after `lem:panel-hinge-dual-molecular` (`molecule-modelling.tex`), and a
  phrase of `rem:pencil-whiteley-count`, now in the overview.

## 4. `pencil-reduction.tex`

The PI has read the rest (2026-12-19 and 20).

- Item 39's sentences on `d = 2`, in `lem:pencil-reduction-simple` and `thm:pencil-d-realization-theorem` with their
  proofs, and the paragraph after the second (`lifting.md`, *Item 39*, with its five calls).

## 5. `pencil-induction.tex` and `pencil-cases.tex`: all

Section `sec:pencil-induction`, the steps, and section `sec:pencil-cases`, the case analysis. Written on 2026-12-21 and
22, and redrafted by their two reads. The plan and the writers' calls: `induction.md`. The reads, what they changed and
three calls: `induction-reads.md`.

## 6. `pencil-nondegenerate.tex`: all

Section `sec:pencil-claim-c`, claim (c) in every dimension. Written and redrafted on 2026-12-22. The first version with
nine calls: `nondegenerate.md`. The reads, what they changed and four calls: `nondegenerate-reads.md`.

## 7. Outside the pencil chapters

- `intro.tex`: the sentences that name the pencil chapters and say what each has, in "Organization of the blueprint" and
  "Reading this blueprint".
- `deficiency.tex`: the openings of "The deficiency of a sparse graph" and "The ends of a chain with one or two interior
  bodies", and the words "chain" and "closed ear" before `lem:deficiency-ear`.
- `molecular-induction.tex`, `rigidity-matrix.tex`: the sentences on chains, before the lemmas on suppressing a body and
  before `lem:block-rank-chain`; the title of `lem:deficiency-additive-set`.
- The rules of `blueprint/AUTHORING.md` as they are worded, principle C's *Where a proof ends* among them.

The items of this section on the three older chapters, and the changes of 2026-12-22 in section 3, were not on the work
log's list. They were found at the close, in the history of the files.

## 8. Changed by Phases 46 and 47

- Item 1 (2026-12-22), the characterization at `d = 3`:
  - `pencil-nondegenerate.tex`: `thm:pencil-nondegenerate-characterization` with its proof and the two sentences before it,
    new, after `lem:pencil-parametrization`; the chapter's opening, the sentence on the first subsection;
  - `pencil-realizations.tex`: the sentence after `lem:pencil-nondegenerate-necessary` on the converse, which was open;
  - `pencil-theorem.tex`: in "Claim (c)" of `sec:pencil-theorem-statement`, the last two sentences; in "Open questions" of
    `sec:pencil-theorem-sources`, the first question is deleted, as it is answered, so three are left;
  - `intro.tex`: the sentence on phase 46.
- Item 2 (2026-12-22), the characterization in dimension `d`:
  - `pencil-realizations.tex`, "The deficiency rank, distinct panels and nondegeneracy":
    `lem:pencil-d-nondegenerate-necessary` with its proof, new, in place of the paragraph on `|N_{≥3}[v]| ≤ 3` after
    `def:pencil-d-nondegenerate`;
  - `pencil-realizations.tex`, the subsection on dimension three: `lem:pencil-nondegenerate-necessary` is moved to after
    `lem:pencil-nondegenerate-three`, with a sentence before it, a new proof (the case `d = 3` of the lemma above) and a
    formalization note; the paragraph before `lem:pencil-nondegenerate-three` lost its last two sentences;
  - `pencil-nondegenerate.tex`: `lem:pencil-nondegenerate-dimensions`, a second sentence in the statement and a new proof.
- Item 3 (2026-12-22), the old proof deleted: no passage of the blueprint changed.
- Item 4 (2026-12-22), claim (c) as an equivalence with the two conditions on the graph:
  - `pencil-theorem.tex`, `sec:pencil-theorem-statement`: claim (c) of `thm:pencil-realization-theorem`; the sentence that
    introduces the definition of nondegenerate; in "The plan of the proof", the third part; the paragraph "Claim (c)";
  - `pencil-theorem.tex`, `sec:pencil-theorem-examples`: the last two sentences on `K_4`;
  - `pencil-theorem.tex`, `sec:pencil-theorem-nondegenerate`: the opening, now of two paragraphs; the last sentences of "What the
    conditions require"; the first sentences of "A parametrization"; "The two conditions are sufficient", new, before
    `rthm:pencil-theorem-nondegenerate`; the paragraph after that theorem's proof;
  - `pencil-theorem.tex`, `sec:pencil-theorem-every-dimension`: claim (c) of `rthm:pencil-theorem-every-dimension`; the
    paragraph before "The deficiency in dimension `d`"; the first sentences of "Claim (c)";
  - `pencil-nondegenerate.tex`: the chapter's first two paragraphs; the opening of `sec:pencil-claim-c-theorem`; claim (c) of
    `cor:pencil-claims`, and its proof;
  - `pencil-realizations.tex`, the subsection on dimension three: the sentences before `def:pencil-nondegenerate` and before
    `lem:pencil-nondegenerate-necessary`;
  - `intro.tex`: the last claim in the paragraphs on phases 39 to 40 and 42, and the sentences on phase 46.
- Item 5 (2026-12-22), independent points on paths, and the restriction to every subgraph:
  - `pencil-nondegenerate.tex`, `sec:pencil-smaller-graphs`: the end of "Putting back bodies of degree at most two";
    `lem:pencil-path-independent` with its proof, new; `lem:pencil-nondegenerate-restrict`, a new statement without the hypothesis
    on the neighbours lost, and a new proof; the first sentences after it;
  - `pencil-nondegenerate.tex`: the third and fourth sentences of `rem:pencil-lift-extends`;
  - `pencil-theorem.tex`: in `sec:pencil-theorem-nondegenerate`, the middle of "Putting bodies back"; in
    `sec:pencil-theorem-sources`, the clause on the restriction in the list of lemmas cited with their reasons only.
- Item 6a (2026-12-23), the panels at an edge:
  - `pencil-nondegenerate.tex`, `sec:pencil-claim-c-remarks`: the opening; `lem:pencil-distinct-panels` with its proof, new, and
    the sentences before it; in the chapter's opening, the sentence on the last subsection.
- Item 6b (2026-12-23), distinct points and panels at the deficiency rank:
  - `pencil-nondegenerate.tex`, `sec:pencil-claim-c-remarks`: `thm:pencil-distinct-points-panels` with its proof, new, and the
    sentences around it; the third sentence of the opening; in `sec:pencil-parametrization`, the last sentence of the first
    formalization note;
  - `pencil-theorem.tex`, `sec:pencil-theorem-sources`: the second open question.
- Item 7 (2026-12-23), the finite-field example:
  - `pencil-nondegenerate.tex`, `sec:pencil-parametrization`: `lem:pencil-finite-field` with its proof, new, and the sentence before it;
  - `pencil-theorem.tex`: in `sec:pencil-theorem-statement`, the last sentence of the paragraph "Claim (c)"; in
    `sec:pencil-theorem-prelim`, the sentence on finite fields in "General position".
- The first of the two conditions in its simpler form (2026-12-23), wherever it is stated. The PI approved the sentence in claim (c);
  new beside it:
  - `pencil-realizations.tex`: the paragraph after the note on `def:pencil-closed-nbhd`, on the two forms; the statements of
    `lem:pencil-d-nondegenerate-necessary`, with one sentence of its proof, and of `lem:pencil-nondegenerate-necessary`;
  - `pencil-nondegenerate.tex`: condition (A) of `thm:pencil-nondegenerate-characterization`, and the hypothesis of
    `thm:pencil-distinct-points-panels`;
  - `pencil-theorem.tex`, `sec:pencil-theorem-nondegenerate`: the second sentence of "A parametrization".
- Item 8 (2026-12-23), which multigraphs satisfy claim (b):
  - `deficiency.tex`, `sec:deficiency-sparse`: `lem:deficiency-added-edges` with its proof, new, and the paragraph before it;
  - `pencil-nondegenerate.tex`, `sec:pencil-claim-c-theorem`: `thm:pencil-parallel-edges` with its proof, new, the paragraph before
    it and the one after it; the last sentence of the opening; in the chapter's opening, the sentence on the eighth subsection;
  - `pencil-theorem.tex`, `sec:pencil-theorem-statement`: the paragraph "Parallel edges", now two;
  - `pencil-theorem.tex`, `sec:pencil-theorem-sources`: the first open question is deleted, as it is answered, so two are left;
  - `pencil-realizations.tex`: the last sentence of the paragraph after `def:pencil-d-distinct-realization`, new.
- Item 9a (2026-12-23), the last changes to the Lean:
  - `pencil-realizations.tex`, the subsection on dimension three: the formalization note after
    `lem:pencil-nondegenerate-necessary` is gone, as the Lean now follows the proof;
  - `pencil-nondegenerate.tex`, `sec:pencil-parametrization`: in the proof of `thm:pencil-nondegenerate-characterization`,
    condition (iii) at a body with two neighbours, now in two cases in place of three.
- Item 9b (2026-12-23), the close:
  - `pencil-nondegenerate.tex`: the last sentence of the opening of `sec:pencil-parametrization`, new; the second sentence of the
    opening of `sec:pencil-claim-c-theorem`;
  - `intro.tex`: the sentences on phase 46.
- After the close (2026-12-23), from the coordinator's review:
  - `intro.tex`: the sentence on nondegenerate realizations in phase 46 says that the field is infinite and the multigraph finite;
  - `pencil-nondegenerate.tex`, `sec:pencil-parametrization`: in the proof of `thm:pencil-nondegenerate-characterization`,
    condition (iii), the first case, the reason why each set has at most two members.

- Phase 47, item 1 (2026-12-23), the cycle and chains with three or more interior bodies:
  - `pencil-induction.tex`: the formalization note `fmlnote:pencil-steps-dimension-three`, after its third sentence.
- Phase 47, item 2 (2026-12-23), the contractions and equal deficiencies:
  - `pencil-induction.tex`: the same formalization note again, its last sentence. Otherwise only pins and TeX comments changed,
    there and in `pencil-lifting.tex`.
- Phase 47, item 3 (2026-12-23), the additive set by one argument:
  - `pencil-cases.tex`: in `sec:pencil-additive-sets`, the first paragraph after its first sentence, and the sentence before
    `lem:pencil-maximal-rigid-additive`; the formalization note after `thm:pencil-additive-set` is deleted.
    Otherwise a TeX comment and a `\uses` changed.
- Phase 47, item 4 (2026-12-23), a height for the lifting planes:
  - `pencil-induction.tex`: the formalization note after `lem:pencil-planes-meet` is deleted. No other passage changed.
- Phase 47, item 5 (2026-12-23), the star lemmas for vectors with last coordinate one:
  - `pencil-induction.tex`: `lem:pencil-two-polynomials` is about an affine subspace, no longer only a linear one, and has a new title;
    the first sentence after its proof;
  - `pencil-induction.tex`: in `lem:pencil-form-moving-family`, `Y` is a nonempty affine subspace and `w` a direction of it, where both were
    about a vector space; the last sentences of the proof;
  - `pencil-induction.tex`: `lem:pencil-stars-four`, where all the vectors `y_i` now have last coordinate one, and `Π_a` and `Π_b` each contain
    such a vector, in place of `Π_a ≠ 0`; in its proof, "The family", "The polynomial", the first sentence of "Moving `y_3`", and "The contradiction";
  - `pencil-induction.tex`: `lem:pencil-stars-three`, where `y_1`, `y_3`, `p_a` and `p_b` now have last coordinate one; in its proof, "The
    polynomial", and the first sentence and the last paragraph of "Moving `y_1` in `Π_a`";
  - `pencil-induction.tex`: `lem:pencil-chain-placements` has only its part (1), without a number; part (2), on conditions that do not change when a
    vector is scaled, is deleted with its proof;
  - `pencil-induction.tex`: the end of the proof of `thm:pencil-chain-four`; in the proof of `thm:pencil-chain-three`, the end of the first case.
    The two statements are the same;
  - `pencil-theorem.tex`, `sec:pencil-theorem-induction`: at three interior bodies, the first sentence and the end of the move of `x_1` within `π_a`.
- Phase 47, item 6, first commit (2026-12-23), one and two interior bodies without the hypothesis that the ends are not adjacent:
  - `pencil-induction.tex`: `lem:pencil-chain-one-base`, `thm:pencil-chain-one` and `thm:pencil-chain-two` lose the words "whose ends are not
    adjacent", and nothing else in the statements changes. In "The condition on the ends" of `sec:pencil-chain-one-two`, the first sentence, and
    a new sentence with the reason why the condition implies it. In the proof of the lemma, the first paragraph; in that of
    `thm:pencil-chain-two`, the second sentence;
  - `pencil-induction.tex`: `lem:pencil-insertion-two` is for any two three-dimensional subspaces of `K^4`. It loses the condition that the
    first, the second and the last coordinate are linearly independent on them, which the proof did not use. The proof is the same;
  - `deficiency.tex`: in the opening of `sec:molecular-deficiency-chains`, the sentence on the first lemma, and the sentences around the inequality;
  - `molecular-induction.tex`: the sentence before `lem:splitoff-deficiency-merged`;
  - `pencil-cases.tex`: after `def:pencil-usable-chain`, the sentences on the hypotheses of the steps for `k = 2` and `k = 1`;
  - `pencil-theorem.tex`: the end of the item "A chain" in the list of the steps; in `sec:pencil-theorem-induction`, the opening of the part on one
    or two interior bodies, and after the list of usable chains the clause on `k = 2`.
- Phase 47, item 6, second commit (2026-12-23), one lemma for the end of a step: no passage changed. `def:pencil-chain-placements` has one
  pin in place of two, and a TeX comment there and one at `lem:pencil-chain-placements` changed.
- Phase 47, item 7 (2026-12-23), nondegenerate realizations: no passage changed. In `pencil-nondegenerate.tex`:
  - `lem:pencil-triangle-or-degree-two`: the TeX comment on its pins, and the `\uses` of its proof, without `lem:cut-edge-decomposition`;
  - `lem:pencil-rest-lifts-trivial`: the TeX comment on its pins.
- Phase 47, item 8 (2026-12-23), the names of the Lean files: no passage changed, only the paths in TeX comments.
- Phase 47, the read at the close (2026-12-23):
  - `pencil-induction.tex`, `lem:pencil-chain-one-base`: in the last paragraph of the proof, a new sentence, that `h_a` and `h_b` are also the
    affine functions of the restriction `z'`;
  - `pencil-induction.tex`, `thm:pencil-chain-two`: only the TeX comment on its pin, which named the wrong formalization note;
  - `pencil-theorem.tex`, `sec:pencil-theorem-every-dimension`, before `lem:pencil-stars-four` is cited: at four or more interior bodies, only
    the point of `x_3` is moved, where the sentence said one point after another.
- Phase 47, after that read (2026-12-23): `lem:pencil-stars-four` and `lem:pencil-stars-three` no longer say that `y_1` and `y_3` are linearly
  independent at a general placement, as no proof uses it. The part of each proof that showed it, a second polynomial, is gone, and
  `lem:pencil-two-polynomials` from the `\uses` of both.
- Phase 47, in the same way (2026-12-23): `def:pencil-usable-chain` loses "`a` and `b` are not adjacent" in its case `k = 2`, as the inequality beside
  it implies it, and the sentence after the definition, which says so, is new (`pencil-cases.tex`). In `pencil-theorem.tex`,
  `sec:pencil-theorem-induction`: the same clause in the list of usable chains, and in the paragraph after the table the sentence on one
  interior body.

**Seen in `pencil-nondegenerate.tex` at the close, and not changed.** None is an error.

- (A) and (B) have two meanings: the two conditions of `thm:pencil-nondegenerate-characterization`, cited through the chapter,
  and two steps in the proof of `lem:pencil-triangle-or-degree-two`.
- The last subsection argues twice that a general nondegenerate realization has the deficiency rank at `d = 3`: in the proof of
  `thm:pencil-distinct-points-panels`(1), and in the paragraph "Dimension three".
- The chapter's opening says "planar-rigid" before the paragraph "Throughout" defines it.

## The findings on the Lean

Nothing was changed for these in Phase 45. Each list is short, and says what was compiled and what was only read. On 2026-12-23 the PI
left shorter proofs to the coordinator, but for a proof with some interest of its own: Phase 47 takes most of the list, and its note
(`notes/Phase47.md`, *Checklist* and *Blockers*) says which, and which not.

- **The largest** (done in Phase 47, items 1, 2 and 6): **the steps of the induction at `d = 3` follow from the general ones**, each by one application. At the
  contraction both theorems compile in that form, and about 500 lines would go (`induction.md`, *Group 2*, *Findings on
  the Lean*). The same holds at a cycle and long chains (*Group 3*), at four or more interior bodies (*Group 4, first
  commit*) and at three (*Group 4, second commit*). The names of the Lean files in `Pencil/Lifted/` and
  `Pencil/EveryDimension/` waited for this (`item12-labels.md`, Q3), and changed in item 8.
- The search for an additive set without its split into cases: the shorter proof compiled (`induction.md`, *Group 7*).
  Done in Phase 47, item 3.
- The star lemmas on the affine space of placements, about 100 lines, by hand only (*Group 4*, both commits).
  Done in Phase 47, item 5.
- "Not adjacent" is implied at one and two interior bodies; a simpler insertion (*Group 5*; `induction-reads.md`, last
  section). Done in Phase 47, item 6.
- For claim (c): `nondegenerate.md`, *Findings on the Lean*, and `nondegenerate-reads.md`, last section. Done in Phase 47, item 7: the condition
  `h3`, the field `connected`, and one lemma for `E_Z`.
- In the lifting chapter, statements with pins that nothing uses, and perhaps a term for the graphs "simple, connected,
  every body of degree at least two" (`lifting-reads.md`, *Recorded, not done*). The induction chapters say "graph of the
  induction" since (`def:pencil-induction-graphs`).
- Two small ones from Phase 46's close, done in Phase 47, item 8. The comments in `Lifted/DegreeTwoBody.lean` said (A) and (B) in both of the
  meanings in section 8: the lemma's at `Graph.exists_eq_triple_of_minimal`, as in `EveryDimension/DegreeTwoBody.lean`, and the
  theorem's in the proof of
  `Graph.SimpleConnectedTwoLeDegree.exists_minimalRigid_ear_or_pendantTriangle`. And `Nonvacuity.lean` had
  `pencilNondegFeasible_iff_witness.hub_conditions` twice, where `k23_pencilHubConditions` is the same fact.

## Two open points

From the work log's *Blockers*, not scheduled. The PI, 2026-12-23: both wait until PENCIL-FIGURES opens.

- **`S` for motions** (the PI, 2026-12-08, at 6.7 of `item21-for-the-pi.md`): "S standing for motions might be confusing
  someday given that we also care about spaces of stresses in this area, but we can dea with
  that later."
- **The lower bound on `dim L(q)`** (`lem:pencil-lifting-space-deficiency`; `lifting.md`, C18): the text counts on
  `F(q)`, and the Lean applies `lem:relative-deficiency-rank-bound`. By the rule that the simpler argument wins, the Lean
  would follow the text. With it, whether the Lean states `Z(G, C) = F(q)` as the linear equivalence that its proof
  builds.
