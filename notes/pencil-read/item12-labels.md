# Item 12 of Phase 45d: the table of labels and names, for the PI

Decision 7 of `notes/Phase45-design.md` §9.1 is one table of labels at the end, approved by the PI and applied by a
script. This is the table (2026-12-22). **The labels are renamed**
(2026-12-22, `84f4edf3`), and the two directories of Q2 (`742da177`). A label is not printed: it is the address of a
statement on the published site, the name on a node of the dependency graph, and how the Lean docstrings and the notes
cite the text.

## The rules

1. **A label says what its title says**, in the text's words. The words that the text has dropped go: "ear" (chain),
   "core" (additive set), "steer" (parametrization), "configuration" (lifted picture), "main picture" (regular
   picture), "coverage" and "Theorem S", "conjunct", "motive", "hub", and "main component".
2. **`-d-` goes where no twin is left** (decision 7), as every statement now says "Let `d ≥ 3`".
3. **Four pairs keep it**: the plain name is the form in dimension three, by points, and the `-d-` name is the one in
   every dimension. They are the definition of a pencil realization, distinct points or panels at adjacent bodies,
   nondegeneracy, and the theorem. For the first pair `def:pencil-panel-realization` becomes `def:pencil-realization`,
   as it is the form with points.
4. **`-three` marks a statement or a subsection on dimension three** in a chapter for every dimension.
5. Labels that already say what their title says are kept, and are not in the table. So `lem:deficiency-ear` and
   `lem:deficiency-ear-merge` keep "ear", which `deficiency.tex` defines: a chain is an ear with different ends.

## For the PI to decide

**Answered, 2026-12-22**: Q1 as written; Q2 as proposed; Q3 not now, as proposed (`notes/Phase45d.md`, *Decisions*).

- **Q1. The table as a whole**, or the rows to change. The names most worth a look are those cited most:
  `def:pencil-lifted-picture`, `def:pencil-lifted-rank` (`G` lifts to full rank), `thm:pencil-lifted-rank` (the graphs
  of the induction do) with `thm:pencil-lifted-rank-three`, `def:pencil-regular-picture`, `def:pencil-chain`,
  `def:pencil-induction-graphs`, `thm:pencil-additive-set` and `thm:pencil-nondegenerate-rank`.
- **Q2. The two Lean directories.** `Pencil/MainComponent/` and `Pencil/Grade/` are named after two old phases.
  *Proposed*: `Pencil/Lifted/` and `Pencil/EveryDimension/`. The first has the plane pictures, the lifting space, the
  graph lemmas and the steps for one height; the second has what is stated for every number of heights.
- **Q3. The names of the Lean files in them** (`Orbit`, `CoverageTheoremS`, `Arms`, `Short`, `EarFree` and about
  twenty more). *Proposed*: not now. If the steps at `d = 3` are derived from the general ones (the first finding on
  the Lean, `induction-reads.md`), several of these files shrink or go, and the names are better chosen then.

The names of the seven chapter files say what they are, and stay.

## What the script does

`notes/scripts/labels/rename_pencil_labels_45d.py` holds the table. Without a flag it checks that every old label
exists, that no new one is taken and that no kind changes, and it counts: 2,904 places in 99 files. With `--write` it
renames, in the same files as the script of 45b: the blueprint, the Lean docstrings, and the documents that are not history.
Closed notes and Phase 45's own keep the old labels. It wraps the docstring lines that become too long. It was tried
on a copy of the repository: `blueprint/lint.sh` and `scripts/check-docstring-labels.py` pass there, no line is
over 100 characters, and no word of a Lean file changes but the labels. On a second copy (2026-12-22), with the changes by
hand below, the whole build has no warning, `lake lint` and `blueprint/verify.sh` pass, `scripts/blueprint-deps.py` gives
the same totals, and the 21 main results print the same axioms.

With it, by hand, in the same commit:

- the figure files `figures/pencil-cross-incidences.*` become `figures/pencil-mutually-incident.*`, and
  "cross-incidence" goes into the vocabulary check of `blueprint/lint.sh`;
- one title outside the pencil chapters loses an old word, `lem:deficiency-additive-core`: "The planar deficiencies of a
  subgraph and its contraction add up to at most that of the graph", where it has "of a core";
- the comments `% no label until item 12` go.

## The table

It is the output of the script with `--table`.

### `pencil-theorem.tex`

| Now | Proposed | What it names |
|---|---|---|
| `rlem:pencil-theorem-ear` | `rlem:pencil-theorem-path` | Rank along a path |
| `rlem:pencil-theorem-contract` | `rlem:pencil-theorem-block-bound` | The block-triangular bound; KT eq.~(6.3) |
| `rlem:pencil-theorem-cross-incidences` | `rlem:pencil-theorem-mutually-incident` | A hinge between mutually incident bodies |
| `fig:pencil-cross-incidences` | `fig:pencil-mutually-incident` | figure |
| `rlem:pencil-theorem-lifting` | `rlem:pencil-theorem-lifted-picture` | A lifted picture is a pencil realization |
| `rprop:pencil-theorem-lifting` | `rprop:pencil-theorem-general-lifted-picture` | The general lifted picture |
| `rlem:pencil-theorem-good-ear` | `rlem:pencil-theorem-triangle-or-degree-two` | A pendant triangle, or a body of degree two |
| `rem:pencil-jj-count` | `rem:pencil-whiteley-count` | A second derivation over the reals, by Whiteley's count |

### `pencil-realizations.tex`

| Now | Proposed | What it names |
|---|---|---|
| `sec:pencil-d-realization` | `sec:pencil-realization-definition` | The definition |
| `rem:pencil-d-strongest` | `rem:pencil-why-flat` | Why a $(d-3)$-flat |
| `sec:pencil-extension` | `sec:pencil-hinge-of-edge` | The hinge of an edge |
| `lem:pencil-d-two-pencil-extension` | `lem:pencil-hinge-in-two-pencils` | A hinge in two pencils |
| `lem:pencil-d-two-pencil-hinges` | `lem:pencil-every-hinge-in-two-pencils` | Every hinge in two pencils |
| `lem:pencil-d-mutual-incidence` | `lem:pencil-adjacent-incidence` | The incidence at adjacent bodies |
| `lem:pencil-d-point-configuration` | `lem:pencil-independent-normals` | Realizations with independent adjacent normals |
| `def:pencil-d-rank-hypothesis` | `def:pencil-deficiency-rank` | Pencil realization at the deficiency rank |
| `sec:pencil-duality` | `sec:pencil-realization-three` | Dimension three |
| `def:pencil-panel-realization` | `def:pencil-realization` | Pencil realization in dimension three, by points |
| `lem:pencil-d-agrees-three` | `lem:pencil-realization-agrees-three` | The two definitions in dimension three |
| `lem:pencil-d-rank-agrees-three` | `lem:pencil-claims-three` | Claims (a) and (b) in dimension three |
| `lem:pencil-feasible-hub-conditions` | `lem:pencil-nondegenerate-necessary` | Two necessary conditions |
| `sec:pencil-cycle` | `sec:pencil-realization-examples` | Examples and remarks |
| `lem:cycle-pencil-realization` | `lem:pencil-triangle-and-four-cycle` | Pencil realizations of the triangle and the $4$-cycle |

`-d-` dropped, nothing else (1): `lem:pencil-nondegenerate-three`.

### `pencil-reduction.tex`

| Now | Proposed | What it names |
|---|---|---|
| `lem:pencil-d-base-case` | `lem:pencil-reduction-two-bodies` | At most two bodies |
| `lem:pencil-d-distinct-statement` | `lem:pencil-reduction-simple` | A simple two-edge-connected graph |
| `lem:pencil-d-projective-transport` | `lem:pencil-realization-linear-map` | Moving a pencil realization by a linear map |
| `lem:pencil-d-cut-reposition` | `lem:pencil-move-one-side` | Moving one side of a cut edge |
| `lem:pencil-d-cut-case` | `lem:pencil-reduction-cut` | A cut |
| `lem:pencil-d-nonsimple-case` | `lem:pencil-reduction-parallel-edges` | Parallel edges |
| `lem:pencil-d-loop-case` | `lem:pencil-reduction-loops` | Loops |

### `pencil-lifting.tex`

| Now | Proposed | What it names |
|---|---|---|
| `sec:pencil-d-carrier` | `sec:pencil-lifted-pictures` | Lifted pictures |
| `def:pencil-d-configuration` | `def:pencil-lifted-picture` | Lifted picture |
| `lem:pencil-d-condition-linear` | `lem:pencil-lifted-closed-nbhd` | The lifted points of a closed neighbourhood |
| `lem:pencil-d-config-realization` | `lem:pencil-lifted-picture-realization` | A lifted picture is a pencil realization |
| `def:pencil-min-lifting-picture` | `def:pencil-regular-picture` | Regular picture |
| `lem:pencil-lifted-main-picture-open` | `lem:pencil-general-picture-regular` | A general picture is regular |
| `lem:pencil-d-lifted-one-witness` | `lem:pencil-one-lifted-picture` | One lifted picture suffices |
| `sec:pencil-d-stable` | `sec:pencil-lifted-linear-maps` | Linear maps of the lifted points |
| `lem:pencil-d-embed-config-rank` | `lem:pencil-zero-heights-rank` | Zero heights add to the rank |
| `sec:main-component-jj` | `sec:pencil-lifting-space-dim` | The dimension of the lifting space |
| `lem:pencil-jj-chart` | `lem:pencil-planar-framework-general` | The planar framework at a general picture |
| `thm:pencil-jj-equality` | `thm:pencil-lifting-space-dim` | The dimension of the lifting space |
| `cor:pencil-d-jj-flat` | `cor:pencil-equal-deficiencies` | Equal deficiencies |
| `rem:pencil-d-flat-class` | `rem:pencil-equal-deficiencies-all` | Equal deficiencies in one dimension and in all |
| `lem:pencil-config-point-join-rank` | `lem:pencil-lifted-points-lines` | The lines through the lifted points |
| `lem:pencil-config-distinct-realization` | `lem:pencil-lifted-points-realization` | The lifted points as the points of the bodies |

`-d-` dropped, nothing else (11): `def:pencil-lifted-rank`, `lem:pencil-lifted-rank-distinct`, `lem:pencil-rank-collineation`, `lem:pencil-rank-scale-shift`, `def:pencil-embedding`, `lem:pencil-embedding-join`, `lem:pencil-lifted-rank-of-le`, `lem:pencil-embed-realization`, `sec:pencil-flat`, `thm:pencil-flat-rank`, `cor:pencil-flat-lifted-rank`.

### `pencil-induction.tex`

| Now | Proposed | What it names |
|---|---|---|
| `sec:pencil-d-induction` | `sec:pencil-induction-statement` | The induction |
| `def:pencil-lifted-hypotheses` | `def:pencil-induction-graphs` | The graphs of the induction |
| `lem:pencil-d-lifting-restrict` | `lem:pencil-heights-restrict` | Heights restrict to a subgraph |
| `lem:pencil-lifted-fibre-intersection` | `lem:pencil-two-polynomials` | Two polynomials on a linear space |
| `lem:pencil-cut-fibre` | `lem:pencil-heights-extend` | Heights extend past one body |
| `thm:pencil-d-cut` | `thm:pencil-cut-vertex` | A cut vertex |
| `thm:pencil-d-bridge` | `thm:pencil-path-of-bridges` | A path of bridges |
| `sec:pencil-d-contract` | `sec:pencil-contraction` | The contraction of a rigid set |
| `lem:pencil-contract-standing-rigid` | `lem:pencil-rigid-set-induction-graph` | A rigid set induces a graph of the induction |
| `lem:pencil-contract-standing` | `lem:pencil-contract-induction-graph` | The contraction is a graph of the induction |
| `cor:pencil-d-contract-rigid` | `cor:pencil-contract-planar-rigid` | Contraction at a planar-rigid set |
| `def:open-ear` | `def:pencil-chain` | A chain on $V_1$ |
| `lem:pencil-ear-fibre` | `lem:pencil-chain-heights` | The heights along a chain |
| `sec:pencil-d-long` | `sec:pencil-cycle-long-chains` | A cycle, and long chains |
| `thm:pencil-d-open-ear-long` | `thm:pencil-chain-long` | A chain with at least $D - 1$ interior bodies |
| `sec:pencil-d-short` | `sec:pencil-chain-four` | Chains with four or more interior bodies |
| `lem:pencil-d-kernel-curve` | `lem:pencil-form-moving-family` | A form that is zero on a moving family, to first order |
| `def:pencil-d-ear-data` | `def:pencil-chain-placements` | The placements of a chain |
| `lem:pencil-d-ear-data` | `lem:pencil-chain-placements` | The lifted pictures of the placements |
| `thm:pencil-d-open-ear-four` | `thm:pencil-chain-four` | A chain with four or more interior bodies |
| `lem:pencil-d-glued-ends` | `lem:pencil-relative-screws-bound` | A bound on the relative screws |
| `thm:pencil-d-open-ear-three` | `thm:pencil-chain-three` | A chain with three interior bodies, in dimensions three to six |
| `sec:main-component-orbit` | `sec:pencil-chain-one-two` | Chains with one or two interior bodies, in dimension three |
| `lem:pencil-flag-genericity` | `lem:pencil-end-points-planes` | The lifted point of each end and the plane of the other |
| `lem:pencil-one-ear-incidence` | `lem:pencil-chain-one-incidence` | A point of the incidence off two zero sets |
| `lem:pencil-one-ear-base` | `lem:pencil-chain-one-base` | Lifted pictures at a chain with one interior body |
| `thm:pencil-lifted-open-ear-one` | `thm:pencil-chain-one` | A chain with one interior body |
| `thm:pencil-lifted-open-ear-two-orbit` | `thm:pencil-chain-two` | A chain with two interior bodies |
| `lem:pencil-join-flat` | `lem:pencil-join-coordinates` | The coordinates of a join in dimension three |
| `lem:pencil-chain-span-certificates` | `lem:pencil-four-polygons` | Four closed polygons with independent joins |

`-d-` dropped, nothing else (17): `sec:pencil-cut`, `lem:pencil-contract-magnified-rank`, `thm:pencil-contract-additive`, `lem:pencil-polygon-star`, `lem:pencil-polygon-insert`, `lem:pencil-polygon-normal`, `lem:pencil-polygons`, `lem:pencil-polygon-collapse`, `lem:pencil-join-independence-open`, `thm:pencil-cycle`, `lem:pencil-two-stars`, `lem:pencil-insertion`, `lem:pencil-stars-four`, `lem:pencil-chain-suppressed`, `lem:pencil-form-radical`, `lem:pencil-stars-three`, `lem:pencil-planes-meet`.

### `pencil-cases.tex`

| Now | Proposed | What it names |
|---|---|---|
| `lem:pencil-lifted-cycle-reduces` | `lem:pencil-all-degree-two` | Graphs whose bodies all have degree two |
| `lem:pencil-lifted-cut-reduces` | `lem:pencil-cut-two-sides` | The two sides at a bridge or a cut vertex |
| `lem:pencil-lifted-planar-rigid-reduces` | `lem:pencil-maximal-planar-rigid` | A maximal planar-rigid set |
| `def:pencil-lifted-chain` | `def:pencil-maximal-chain` | A maximal chain |
| `lem:pencil-lifted-chain-exists` | `lem:pencil-maximal-chain-exists` | Every body of degree two lies on a maximal chain |
| `lem:pencil-lifted-chain-standing` | `lem:pencil-maximal-chain-smaller-graphs` | The smaller graphs at a maximal chain |
| `sec:pencil-d-deficiency` | `sec:pencil-additive-sets` | Additive sets |
| `lem:pencil-d-maximal-rigid-core` | `lem:pencil-maximal-rigid-additive` | A maximal rigid set is additive |
| `lem:pencil-d-chain-core` | `lem:pencil-chain-additive` | An additive set at a chain with two or more interior bodies |
| `lem:pencil-lifted-sparse-count` | `lem:pencil-degree-two-count` | Counting the bodies of degree two |
| `lem:pencil-d-core-positive-deficiency` | `lem:pencil-additive-positive-deficiency` | An additive set at positive deficiency in dimension three |
| `sec:main-component-coverage` | `sec:pencil-cases-three` | The theorem in dimension three |
| `lem:pencil-lifted-chain-reduces` | `lem:pencil-chain-one-no-planar-rigid` | A chain with one interior body in a graph without a planar-rigid set |
| `thm:pencil-lifted-theorem-s` | `thm:pencil-additive-set` | An additive set when no chain is usable |
| `thm:pencil-lifted-coverage` | `thm:pencil-lifted-rank-three` | The theorem in dimension three |
| `sec:pencil-d-coverage` | `sec:pencil-cases-higher` | Dimension four and higher, and the theorem |
| `lem:pencil-d-chain-count` | `lem:pencil-chain-edge-count` | Counting edges when every maximal chain has few interior bodies |
| `thm:pencil-d-chain-or-core` | `thm:pencil-chain-or-additive-set` | A chain with more than $\ell$ interior bodies, or an additive set |
| `thm:pencil-d-coverage` | `thm:pencil-lifted-rank` | The graphs of the induction lift to full rank |
| `rem:pencil-lifted-theta` | `rem:pencil-theta-graphs` | Theta graphs |

### `pencil-nondegenerate.tex`

| Now | Proposed | What it names |
|---|---|---|
| `sec:main-component-statements` | `sec:pencil-parametrization` | Nondegenerate realizations in dimension three |
| `def:pencil-d-steer` | `def:pencil-parametrization` | The parametrization |
| `lem:pencil-d-steer` | `lem:pencil-parametrization` | Every nondegenerate realization has parameters |
| `sec:pencil-d-lift` | `sec:pencil-lifts` | Lifts |
| `def:pencil-d-nondeg-lift-rank` | `def:pencil-nondegenerate-lifted-rank` | Nondegenerate realizations that lift to full rank |
| `lem:pencil-d-lift-one-witness` | `lem:pencil-lift-one-realization` | One realization with a family of lifts suffices |
| `sec:pencil-d-no-rigid` | `sec:pencil-no-planar-rigid` | Without a planar-rigid set |
| `lem:pencil-lifted-planes-separate` | `lem:pencil-panels-distinct` | The panels of two bodies are distinct |
| `lem:pencil-lifted-conjunct-three` | `lem:pencil-lifted-picture-nondegenerate` | When a lifted picture is nondegenerate |
| `lem:pencil-d-lift-no-rigid` | `lem:pencil-lift-no-planar-rigid` | Without a planar-rigid set |
| `lem:pencil-d-lift-transfer` | `lem:pencil-lift-smaller-graph` | A smaller graph at a family of lifts of $G$ |
| `lem:pencil-generic-steer` | `lem:pencil-nondegenerate-restrict` | Nondegenerate realizations of a subgraph |
| `lem:pencil-d-lift-pendant` | `lem:pencil-lift-degree-one` | A body of degree one |
| `sec:pencil-d-ear` | `sec:pencil-degree-two-body` | A body of degree two in a planar-rigid set |
| `lem:pencil-d-good-ear` | `lem:pencil-triangle-or-degree-two` | A pendant triangle, or a body of degree two |
| `lem:pencil-d-lift-ear` | `lem:pencil-lift-degree-two` | A body of degree two |
| `lem:pencil-d-ear-extend` | `lem:pencil-rest-points` | The points of $X$ at the parameters of $G$ |
| `lem:pencil-d-ear-free` | `lem:pencil-rest-lifts-trivial` | The lifts of the rest of $W_0$ are trivial |
| `sec:pencil-d-generic` | `sec:pencil-claim-c-theorem` | The theorem in every dimension |
| `lem:pencil-d-nondegenerate-feasible` | `lem:pencil-nondegenerate-dimensions` | Nondegeneracy in dimension $d$ and in dimension three |
| `thm:pencil-d-generic` | `thm:pencil-nondegenerate-rank` | Nondegenerate realizations at the deficiency rank |
| `sec:pencil-nondeg-remarks` | `sec:pencil-claim-c-remarks` | Dimension three, examples and remarks |
| `lem:pencil-lifted-two-hubs-obstruction` | `lem:pencil-three-common-neighbours` | Two bodies with three common neighbours |
| `rem:pencil-lifted-flatness` | `rem:pencil-planar-rigid-one-panel` | A planar-rigid set has one panel over a general picture |
| `rem:pencil-d-lift-cycle` | `rem:pencil-lift-extends` | When the lifts extend to a body of degree two |

`-d-` dropped, nothing else (13): `def:pencil-general-nondegenerate`, `def:pencil-lift`, `def:pencil-lifted-realization`, `lem:pencil-lift-realization`, `lem:pencil-lift-maps`, `lem:pencil-lift-small`, `sec:pencil-smaller-graphs`, `lem:pencil-lift-two-sides`, `lem:pencil-lift-cut-edge`, `lem:pencil-lift-pendant-triangle`, `cor:pencil-claims`, `rem:pencil-lift-scenes`, `lem:pencil-lift-transport`.

### `deficiency.tex`

| Now | Proposed | What it names |
|---|---|---|
| `sec:main-component-sparse` | `sec:deficiency-sparse` | The deficiency of a sparse graph |
| `lem:deficiency-core-bound-d` | `lem:deficiency-maximal-rigid-bound` | A maximal rigid set bounds the singleton values above it, in every dimension |

### `molecular-induction.tex`

| Now | Proposed | What it names |
|---|---|---|
| `lem:deficiency-additive-core` | `lem:deficiency-additive-set` | The planar deficiencies of a core and its contraction add up to at most that of the graph |

### `rigidity-matrix.tex`

| Now | Proposed | What it names |
|---|---|---|
| `lem:block-rank-ear` | `lem:block-rank-chain` | Rank addition along a chain |

### Subsections that have no label

| Chapter | Subsection | Label |
|---|---|---|
| `pencil-reduction.tex` | The induction | `sec:pencil-reduction-induction` |
| `pencil-reduction.tex` | Base case (1): at most two bodies | `sec:pencil-reduction-two-bodies` |
| `pencil-reduction.tex` | Base case (2): a simple two-edge-connected graph | `sec:pencil-reduction-simple` |
| `pencil-reduction.tex` | Step (3): a cut | `sec:pencil-reduction-cut` |
| `pencil-reduction.tex` | Step (4): parallel edges | `sec:pencil-reduction-parallel-edges` |
| `pencil-reduction.tex` | The loops | `sec:pencil-reduction-loops` |
| `pencil-reduction.tex` | The theorem | `sec:pencil-reduction-theorem` |
| `pencil-reduction.tex` | Dimension three | `sec:pencil-reduction-three` |
| `pencil-lifting.tex` | The general lifted picture | `sec:pencil-general-lifted-picture` |
| `pencil-lifting.tex` | Dimension three | `sec:pencil-lifting-three` |
| `pencil-lifting.tex` | Examples and remarks | `sec:pencil-lifting-examples` |
| `pencil-induction.tex` | Chains | `sec:pencil-chains` |
| `pencil-induction.tex` | Chains with three interior bodies | `sec:pencil-chain-three` |
| `pencil-induction.tex` | Dimension three | `sec:pencil-induction-three` |
| `pencil-cases.tex` | Maximal chains | `sec:pencil-maximal-chains` |
| `pencil-cases.tex` | Examples | `sec:pencil-cases-examples` |
| `pencil-nondegenerate.tex` | The cases of the induction | `sec:pencil-claim-c-cases` |
| `pencil-nondegenerate.tex` | The lifts of the rest of the planar-rigid set | `sec:pencil-rest-lifts` |
