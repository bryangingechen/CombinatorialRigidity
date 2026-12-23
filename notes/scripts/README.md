# `notes/scripts` — the Phase-39 PENCIL numerics harness

Exact-ℚ (`fractions.Fraction`; **no floating point anywhere**) stdlib-only
Python — plus, since 2026-08-05, **one Macaulay2 symbolic layer** (`m2/`, the
first stated exception to "stdlib-only Python"; read `m2/README.md` before
touching it), and, stated 2026-11-07 (the PI's D4, `notes/Phase43-design.md` §1),
**nauty's `geng`** as the second: an external graph generator whose graph6 output
a driver reads on stdin, never an import (`w4/coverstruct.py`, `strata/oneclass.py`,
`natural/shortrows.py`, `natural/nondeg.py` and, with nauty's `multig`, `natural/nondeg_suff.py`) — backing the Phase-39 PENCIL research arcs. It is an *audit
trail*: every numeric figure quoted in the two PENCIL workbooks
(`notes/pencil/workbook/`, `notes/pencil/workbook/W4.md`) and in
`notes/Phase39-design.md` is produced by a driver here, and the workbooks'
*Verification* blocks cite the exact command line.

**Read this file before adding or editing anything.** §1 tells you which
primitive already exists (so you don't reimplement one); §2 tells you where a
new module goes; §3 is the reproduce table; §4 is the mandatory discipline;
*Divergences* lists the same-named-but-different functions that must **not** be
merged; *Harness debt* lists the four parked defects and the re-baselining round
that cleared them — **the round is CLOSED (S1–S4, 2026-08-06, all four items
CLEARED)**, and that section now carries the round's standing rules, its
per-slice cost record, and the two prohibitions it **lifts**; *Deliberate
non-goals* lists two things a future session should leave alone. §§1–4 are about the **Python** harness; the M2 layer adds four
conventions of its own on top of them (`m2/README.md`), the first of which is
that its output is *evidence*, never a substitute for a Lean proof.

**Hard rule — every script the project runs is committed.** Standing user
requirement (2026-08-05): *"in general, I would like all of the scripts we run
to be committed for reproducibility"*. A script that produced a figure, a
verdict, or a decision is part of the audit trail, so it is tracked in the
commit that uses it — never left in a scratch directory, never quoted from a
transcript, never described in prose in place of the file. This covers
throwaway probes too: if a probe's answer gets written into a note, the probe
becomes a driver here, or its answer carries the throwaway-probe tag of
`HARNESS.md` *Reproducibility*. Check: `git status --porcelain notes/scripts/` is clean
at commit time, and `git ls-files notes/scripts/` lists every file the commit
message cites.

**Hard rule — invocation paths are frozen.** Drivers are cited as
`python3 notes/scripts/<dir>/<name>.py <flags>` (and `M2 --script
notes/scripts/m2/<name>.m2`), run from the repo root. Do not move or rename a
script file, and do not change a driver flag: that would invalidate recorded
reproduce commands. This is also why the tree is deliberately **not** a Python
package (a package needs `python3 -m`).

**Hard rule — figures do not move.** These outputs are the evidence behind
landed adjudications, and a refactor must never move one. The gate that
enforces this is **triggered by what the commit actually touches** — it is not
an unconditional "re-run everything":

- **No tracked driver modified → the gate discharges by that check alone.**
  Run

  ```
  git diff --name-only -- '*.py' '*.m2'   # and --cached for anything staged
  git status --porcelain notes/scripts/   # staged / untracked additions
  ```

  and record the result as evidence in the commit message. A commit that only
  *adds* a driver, or only edits prose, **cannot** move an existing figure: no
  existing driver's code path changed, so there is nothing for a re-run to
  detect. Baselining all of §3 in that case buys nothing — it cost ~62
  baseline-plus-re-run pairs on the 2026-08-05 `673cfbf3` dispatch and
  established exactly what the one-line `git diff` establishes.
- **A tracked driver IS modified → the full obligation stands.** Baseline
  *before* editing, re-run after, require byte-identical output — for that
  driver **and every driver that imports it**. §2's layering map gives the
  import closure: touching `exactcore.py` or `scriptpath.py` means everything;
  touching `pitch.py` means `kslide`, `kslidecl`, `kslidecomb`, `lambda`, and
  transitively `flanks` / `pure` / `dominance`; touching a leaf driver means
  only that driver.
- **Strictness is unchanged when it fires.** Pin `PYTHONHASHSEED=0` on both
  passes (a few drivers print a `set`, whose iteration order is otherwise
  randomized per process). Byte-identical means byte-identical. The one
  documented exception is the wall-clock seconds a driver prints about itself
  (`flanks.py`) — ignore that line and nothing else. The M2 layer's version
  line is the analogous exception, with its own re-baselining procedure
  (`m2/README.md` convention 2).

The 2026-08-05 rewire that created `scriptpath.py` / `exactcore.py` is the
model of the second bullet firing in full: 67/67 invocations, 65 byte-identical,
2 identical modulo their own timing print, 0 changed figures.

**A SIXTH case, added 2026-09-08 (direction BFOUR), and it is the cleanest instance of the
rule this section states:** `w4/bfour.py --chart` — the commissioned 411-target composite
chart sweep of §(K-bare-ext) (BE-157) — measures **~1 010 s** and does **not** fit. The
driver therefore ships the population **pre-split by side-1 job**, `--charta` (204 points,
**505 s**) and `--chartb` (207 points, **504 s**), whose union is exactly the 411, and the
landing gate ran those **two** foreground invocations plus `--validate` — the YLOC / GGLOB
precedent applied at authoring time rather than discovered at landing. `--validate` (268 s)
deliberately runs `chart` at a **70-point sample** instead and **says so in its own
output**, so no 411-point figure can be quoted from a `--validate` transcript. Recorded
because the split is in the flag surface, not in the runner's head: a future extension of
the population adds a **third** half rather than growing either past the ceiling.

**A FIFTH case, added 2026-09-03 (direction RPOOL), and it is a NEAR-MISS rather than an
over-run:** `w4/rpool.py` has **no `--validate`** at all — its five legs measure
46/484/104/61/18 s and total 713 s, so the all-in-one mode a driver normally carries would
be unrunnable by construction, and the driver says so in its own docstring rather than
offering a mode that cannot be used. `--sweep` alone at **484 s** fits with little room;
that number is recorded here so a future extension of its 102-member population opens a
sixth leg instead of growing that one past the ceiling.

**Two invocations do not fit a 600 s foreground budget** — `flanks.py --limit`
(762 s) and `lambda.py --adv` (536 s); `outerline.py --pool` (358 s) and
`--shapes` (322 s) each fit alone but not together. **A fourth case, added 2026-09-02 (direction GGLOB):** `w4/gglob.py --validate` (~650 s)
does not fit; its six legs measure 140/195/76/3/123/110 s, and the landing gate ran **two**
foreground invocations — `--form --synth` (339 s) and `--filter --matroid --glob --tier`
(305 s). **A third case, added
2026-08-19 (direction YLOC):** `w4/yloc.py --validate` (~890 s, its single
biggest leg `--coll` alone measured 359 s) does not fit; `--coll` and `--loc`
(measured 274.7 s) each fit **alone**, and the remaining five modes
(`--fibre --par --fit --cert --adv`) fit **together** in one invocation
(measured 139.7 s) — so the YLOC landing gate ran three invocations in place
of one `--validate`, per this row's own discipline. Recorded here so a dispatch plans around
it instead of rediscovering it: they are why the "re-run everything" reading of
this rule was not even *completable* on the 2026-08-05 dispatch, in exactly the
case where it was also vacuous. When a driver they depend on **does** change,
the gate is satisfied for them by running each one on its own, in the
foreground, as the commit's last step with nothing else competing, and quoting
its verdict line in the commit message. The obligation is not waivable by
budget: if that does not fit the sitting, the commit does not land.

**A dispatched agent runs an over-ceiling invocation FIRST, backgrounded, with
the foreground work alongside it** — never backgrounded with nothing left to do,
because a subagent's background job is killed when its turn ends (it never
writes its `.rc` and leaves a 0-byte output file). This is the one place the
`phase-builder` core's *all gates foreground* mandate needs a reading rather
than a literal application, and the round validated it twice; see
`notes/dispatch-log.md` (2026-08-06 S1 row) for the failure it replaces.

## 0. The path bootstrap

One mechanism, applied identically in all 29 script files. `scriptpath.py`
puts every layer directory on `sys.path`, so any harness module can import any
other by bare module name from any working directory. **The idiom to copy** —
three lines, directly above the harness imports, below the stdlib ones:

```python
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import scriptpath  # noqa: F401,E402  -- canonical harness path bootstrap
```

The first two lines exist only to solve the chicken-and-egg of *finding*
`scriptpath.py`; they work uniformly because every harness file sits at
`notes/scripts/<layer>/<name>.py`, so the double `dirname` is `notes/scripts`.
Nothing else may hand-roll a `sys.path` edit. (Before this, ten files did, in
three different idioms.) Import order across layers is irrelevant: no two
harness modules share a basename.

## 1. Primitive index — job → canonical function → module

Import from the canonical home. Do **not** reimplement; do not copy a body
into a new file. Names in **bold** live in the base layer.

**One caveat on the `lambda` rows below.** `lambda` is a Python keyword, so
`w4/lambda.py`'s primitives cannot be reached by `import lambda` — a consumer
needs `importlib.import_module('lambda')`. The invocation path is frozen (see
the top of this file), so the file is **not** renamed; if a `lambda` primitive
is needed by a second driver, that is the signal to move it one layer down
(`exactcore` for `span_meet` / `pluck_of`) per §2's rule 2, re-exporting from
`lambda` so its recorded figures do not move. **One correction to that
sentence, found while paying the 2026-08-20 move-down round:** `span_meet`
cannot go to `exactcore` as it stands — it calls `repin.span_basis`, and the
base layer may not import a driver. So `lambda` is itself a *receiving* layer
for span algebra until `span_basis` moves down too, which is why the round put
`meet` (the dimension-asserting wrapper of `span_meet`) **into** `lambda`
rather than into `exactcore`.

### Exact linear algebra

| job | canonical | module |
|---|---|---|
| reduced row echelon form → `(R, pivots)` | **`rref`** | `exactcore` |
| exact rational rank | **`rank`** (re-exported as `rank_exact` by `kbare_common`) | `exactcore` |
| rank over GF(p), a *lower bound* for the rational rank | `rank_modp` | `kbare_common` |
| rank of a rigidity matrix over an **explicit** vertex list (isolated columns kept) | `rank_at_V` | `repin` |
| right nullspace basis | **`nullspace`** | `exactcore` |
| left nullspace basis (self-stress space) | **`left_nullspace`** | `exactcore` |
| basis of a span, via `rref` pivots | `span_basis` | `repin` |
| span membership test | `in_span` | `repin` |
| **meet** of two spans in ℚ⁶ → a basis of the intersection | `span_meet` | `lambda` |
| the same meet **with the Grassmann dimension assert** — the one to use on a sampled pair | `meet` | `lambda` (re-exported by `ocon`) |
| monic GCD in `ℚ[t]` of little-endian coefficient tuples (degree 0 ⟺ no common root in any extension of ℚ); helpers `poly_trim` / `aff_mul` | `poly_gcd` | `ocon` (re-exported by `zneq`) |
| exact **Gaussian rationals ℚ(i)** — the harness's one non-ℚ scalar type | **`Gauss`** | `exactcore` (re-exported by `closure`) |
| coordinate (Euclidean) pairing, any length | **`dot`** | `exactcore` |
| cross product on ℚ³ | **`cross3`** (re-exported as `cross` by `repin`) | `exactcore` |

### Plücker / Klein / exterior algebra

| job | canonical | module |
|---|---|---|
| Λ²ℝ⁴ index order `(01,02,03,12,13,23)` | **`PL`** | `exactcore` |
| wedge of two ℚ⁴ vectors → Plücker ℝ⁶ | **`wedge2`** | `exactcore` |
| homogenize a ℚ³ point → `(x,y,z,1)` | **`hat`** | `exactcore` |
| 5-dim Euclidean perp of one ℝ⁶ vector | **`perp_basis`** | `exactcore` |
| Hodge star on Λ²ℝ⁴ | `hodge_star` | `repin` |
| **Klein form** `B(x,y) = ⟨x, ⋆y⟩` | `klein` | `pitch` |
| Klein quadratic form / pitch `Q(x) = B(x,x)` | `Q` | `pitch` |
| Λ² of a plane at a hub (3-dim) | `lambda2_plane` | `repin` |
| Λ² of the lines through a point (3-dim) | `lambda2_through` | `repin` |
| bracket `[p,q,r,s]` = 4×4 determinant | `bracket` / `det4` | `pitch` |
| Plücker point of a 2-dim subspace inside a 4-dim ambient given by an ordered basis (the `Λ²Y` reduction) | `pluck_of` | `lambda` |

### Rigidity matrices

| job | canonical | module |
|---|---|---|
| rigidity matrix from a **config dict** `{edges, V, pt}` → `(rows, er, C, idx, n)` | `build_rigidity` | `pencil_escape` |
| corank `5|E| − rank` in exact ℚ at an explicit vertex list, rank asserted against its row bound | `corank_at` | `ocon` (re-exported by `zneq`) |
| rigidity matrix from **`(edges, pt)`** (kbare model) | `build_rigidity` | `kbare_common` |
| rigidity rows from **explicit hinge extensors** | `build_rigidity_extensors` | `hybrid_gates` |
| rigidity rows from **explicit hinge lines** (the slide-limit systems) | `rows_from_lines` | `pitch` |
| target rank / max pencil rank of a graph | `pencil_rank`, `pencil_rank_max` | `kbare_common`, `widened` |
| dimension of the projective **bar-and-joint** self-stress space in 3-space, at explicit points (the `R_3` matroid of the hub graph; multigraph-safe) | `bar_stress_dim` | `pure` |
| **augmented** motion system of `H` (`m_x − m_y − ω_e C_e = 0`; polynomial entries, so it can be differentiated) | `motion_system` | `dominance` |
| cycle-condition matrix on hinge rotations (the second, independent motion model) | `cycle_data` | `dominance` |

The two `build_rigidity`s take different arguments and return different tuples
— see *Divergences*.

### Exact deficiency (three independent oracles; they agree)

| job | canonical | module | cost |
|---|---|---|---|
| partition maximum `max_P 6(|P|−1) − 5·d(P)` | `exact_deficiency` | `kbare_common` | `2^|V|` |
| Lee–Streinu `(6,6)` pebble game | `deficiency` (+ `count_matroid_rank`) | `nogood_subdiv` | polynomial |
| matroid-union packing of 6 edge-disjoint spanning forests in `5H` | `treepack_deficiency` (+ `union_rank`) | `saferes` | polynomial, runs at `|V| = 29` |
| rigidity test `def = 0` | `is_rigid` | `nogood_subdiv` | — |

### Pencil-placement samplers

| job | canonical | module |
|---|---|---|
| **robust** in-plane basis — the one to use | `robust_plane_basis` | `repin` |
| robust in-plane point / three plane-spanning points | `rob_in_plane`, `plane_pts` | `repin` |
| pencil-generic placement, **hub-hub adjacency safe** | `place_pencil_general` | `widened` |
| pencil placement for double-subdivision families (no two hubs adjacent) | `place_pencil` | `n9` |
| double-subdivided base + split `G' = G^{ab}_v`, sampled | `sample_pencil_split` | `pencil_escape` |
| fixed radius-1 local block, far data varied (the locality gate) | `sample_local`, `build_cfg` | `localtest` |
| per-seed escape probe (rank, stress, criterion) | `seed_probe` | `repin` |
| transfer certificate (T1)–(T3) + `Q(r)` | `transfer_probe` | `pitch` |
| slide-in degeneration at `ε`, plus its projective limit | `slide_probe`, `slide_line` | `pitch` |
| reduced **slide-support** menu: the slid interiors at one hub / every slid interior | `hub_side_interiors`, `all_slid` | `pure` |
| spider / dangerous-gadget / DZ pencil samplers | `sample_spider_pencil`, `sample_dz_pencil` | `gate1`, `danger` |
| witness check: every conjunct of `HasPencilPanelRealization` | `verify_pencil_witness` | `kbare_common` |
| witness check: all four conjuncts of `IsNondegPencilRealization` (on top of the previous row) | `nondeg_conjuncts` | `flanks` |
| per-vertex closed-**star rank** — `IsNondegPencilRealization`'s fourth conjunct, and **not** a sufficient genericity guard on its own (*Harness debt* item 4) | `star_span_ranks` | `repin` (re-exported by `flanks`) |
| the neighbours of `h` whose hinge line coincides with `C(h,x)` / every coincident pair in a configuration | `hinge_coincidences`, `coincident_hinges` | `repin` |
| **THE composite genericity guard** — every closed star spans its panel ∧ no two hinge lines at a body coincide | `star_generic` | `repin` |
| point on a plane / on the meet line of two planes | `point_in_plane3`, `line_of_two_planes` | `kbare_common`, `gate2` |
| meet line of two planes → `(p0, dir)` | `meet_line` | `localtest` |
| tangent space of the **pencil chart** at a placement (the differentiated pencil condition), with a choice of frozen `a`/`b`/`c` data | `build_chart` | `dominance` |
| rank of the differential of `H ↦ V_bc` in `Hom(V_bc, K⁶/V_bc)` | `dV_rank` (cross-check `dV_rank_cycles`) | `dominance` |
| particular solutions of `A x = rhs` for many right-hand sides in one `rref` | `solve_multi` | `dominance` |
| a **guarded** pencil-chart placement of `G′` (star-rank + `verify_pencil_witness` checks; the parallel-normal draw is rejected upstream by `place_pencil_general` since 2026-08-06) | `chart_point` | `outer` |
| target rank + `dim R_a` at an **arbitrary** (e.g. hand-modified) placement — what `seed_probe` cannot do, since it samples from an integer seed | `stratum_at` | `outer` |
| `lambda.omega_curves`-shaped frame dict at an arbitrary placement | `build_frame` | `outer` |
| the two `ω±` curve families with **no** (Λ0f′) assertion — an independent cross-check of `lambda.omega_curves`' coded criterion | `raw_span_bases` / `raw_spans` | `outer` |

`plane_basis` exists in three degenerate variants — **read *Divergences*
before touching any of them.** `rvec3` likewise.

### Shape generators (tight + `hnoRigid` class members)

| job | canonical | module |
|---|---|---|
| double subdivision of a base graph → `(edges, hubs, chains, allverts)` | `double_subdivide` | `pencil_escape` |
| base graphs `K4`, `K5` minus a perfect matching | `K4`, `K5_minus_matching` | `pencil_escape` |
| θ-graph with given path lengths (`Σℓ = 12` ⟺ tight) | `theta_edges(lengths)` | `pitch` |
| class-shape data + the **class predicate** (tight count ∧ `def = 0` ∧ `hnoRigid`) | `shape_data`, `shape_ok` | `kslidecomb` |
| candidate hub graphs `G°` up to `|V°| ≤ 6`; exhaustive `K4` stratum | `candidate_graphs`, `driver_k4full` | `kslidecomb` |
| `hnoRigid` certification over branch unions | `no_rigid_branch_union` | `kslide` |
| `(K-slide)` battery members (`W4`, `K5−{01,23}`, prism+diagonal, flanks) | `member` | `kslide` |
| length-4-companion habitats, class-predicate-certified at load time (θ(3,4,5), `NT21`, and the two new non-theta shapes **`NT24`** / **`NT30`**) | `habitat_specs` (`nt24` for the shape alone) | `lambda` |
| the `|V| = 19` / `|V| = 29` residual inhabitants | `W19`, `w29` | `widened`, `saferes` |
| companion-length variants of the NT21 hub multigraph: length-3 companion (a (K-res) shape) and length-5 companion (a class shape) | `nt21c3`, `nt16k5` | `dominance` |
| subdivision families D/E/F/G, core-ring, random short-branch | `family_d/e/g`, `family_core_ring`, `random_short`, `random_subdivision` | `nogood_subdiv`, `saferes` |
| spider / theta+center / dangerous / DZ gadgets | `spider`, `dangerous_gadget`, `split_off`, `dz_gadget` | `kbare_common`, `danger` |
| the three two-hub-interior companion witnesses `LT21a`/`LT21b`/`LT26` (§(K-Λ) item (vii), *Step Λ10*) | `WITNESSES` | `ltwo` |

### Habitat combinatorics

| job | canonical | module |
|---|---|---|
| vertex list / degree map / adjacency map | `verts_of`, `degrees`, **`neighbors`** | `kbare_common`, `exactcore` |
| adjacency map pre-seeded over an explicit vertex list | `neighbors_seeded` | `pencil_escape` |
| connectivity / 2-edge-connectivity | `is_connected`, `is_2ec` | `kbare_common` |
| closed hub neighbourhoods (the `hcard` habitat datum) | `closed_hub_nbhds` | `kbare_common` |
| every simple `b`–`c` path of a graph, up to a length bound | `simple_paths` | `dominance` |
| every **length-4** `b`–`c` companion; its outer bracket `g₁₄ = [b,x₁,x₃,c]`; its hub pattern; the (Λ0i) free-end criterion | `companions4`, `outer_bracket`, `hub_pattern`, `free_ends` | `outer` |
| `(a, b, c, G′, H)` at a split whose two chain ends are both hubs | `split_data` | `outer` |
| the parameter along `M` at which a coplanar line crosses it (see *Divergences* vs `span_meet`) | `meet_param` | `outer` |
| class shapes over a hub **multigraph** carrying a length-4 companion; the arithmetic pre-filter; bounded length compositions | `shapes_from`, `has_l4`, `bounded_comps` | `outer` |
| hub-path map for `no_rigid_branch_union`, derived from `branch_decomposition` | `branch_pmap` | `dominance` |
| hub set, triangles, `hcard` test | `hub_set`, `triangles`, `hcard_ok` | `nogood_subdiv` |
| the **hub model** of a (PAIR-5)-class graph — its hub multigraph `M` with each edge tagged `Λ` / subdivided | `to_model` | `wgrow` |
| hub-closed vertex set `U(A)`; `M`-edges leaving `A`; the `Λ`-cut and its outside hubs (`∂_hub`) | `U_of`, `c_of`, `lam_cut` | `wgrow` |
| the weighted partition slack `exc(Q) = 5a + 4b − 6(k−1)`, its minimum over `k ≥ 2` partitions, and the rigidity test read off it ((GROW-2)) | `excess`, `min_excess`, `rigid_by_partition` | `wgrow` |
| seeds (rigid `U`, `3 ≤ |U| ≤ |V|−2`, `|∂_hub U| ≤ 2`) and co-1 rigid sets, by hub-subset search | `seeds`, `co1_rigid` | `wgrow` |
| branch (2-core path) decomposition; rigid vertex sets | `branch_decomposition`, `rigid_vertex_sets` | `nogood_subdiv` |
| induced subgraph / contraction of a vertex set | `induced_edges`, `contraction` | `nogood_subdiv` |
| split-usable / deep split vertices | `split_usable`, `deep_split_vertices` | `saferes` |
| vertex removal / split-off / chain orientation | `removeV`, `splitOff`, `orient` | `widened` |
| matroid partition min-max for the 6-fold base packing ((C6)) | `packing_minmax`, `search_unrestricted` | `kslidecomb` |
| proper / acyclic colourings, chromatic number of `G°` | `colorings`, `chrom`, `split_acyclic` | `kslidecomb` |
| the (Λ4) class predicate on the hub multigraph `G°` alone (tight / `def = 0` / `hnoRigid` as branch-subset inequalities) | `hub_class_ok`, `branch_subsets` | `ltwo` |
| length-4 companions and their hub patterns, computed on `G°` (not the subdivision) | `hub_companions4`, `companion_cycle` | `ltwo` |
| every connected loopless **cubic multigraph** on `n` hubs, one representative per iso class (the fast mirror of `multigraphs`; helper `_canon`) | `cubic_iso_classes` | `gridcol` (re-exported by `aglu`) |
| every **chunk** of a hub multigraph as `(branch-mask, branch tuple, S-degree map)` — connected, bridgeless, S-degrees in `{2,3}` (the multigraph-keyed mirror of `gcap.two_ec_subsets(kmin=1)`) | `chunks_of` | `gridcol` (re-exported by `aglu`) |
| S-degree map of a branch set; the X-hubs of a chunk pair | `degmap`, `xhubs` | `gridcol` (re-exported by `aglu`) |
| the length-free half of the (GR-36)(iii) charge, `Σ_J ⌈m_i/2⌉` over J-components | `jfree` | `gridcol` (re-exported by `aglu`) |
| every **admissible colouring** of a shape as a branch bit vector + its 24-bit A-dart mask (the bit-level mirror of `cflank.admissible`; helper `_bits`) | `admissible_bits` | `gridcol` (re-exported by `aglu`) |
| the 24-bit A-dart mask of one colouring bit vector | `dartmask` | `gridcol` (re-exported by `aglu`) |
| every **crossing chunk pair** of a multigraph, with X-hubs, `T`, `jfree(T)`, `deg_T` (`gorient.leg_kill`'s pair predicate) | `crossing_pairs` | `gridcol` (re-exported by `aglu`) |
| the 5/6-sparsity **slack** `σ(F) = 6·r(F) − Σ_F(6 − ℓ) = Σ_F ℓ − 6·c(F)` and the graphic rank, over every branch subset of a hub multigraph (the bound in (GR-129)'s signing criterion; `gridcol.nash_williams_ok` is the same inequality as a yes/no) | `sigma_table` | `w4/gpack` |
| a partition of a block's classes into three groups with pairwise-acyclic unions — the (GR-9) **tree-triple certificate** | `tree_triple` | `grid` (re-exported by `gridwit`) |

### §(K-out) chart devices (the `ocon` layer)

The shared layer under `zneq` and `oschu`; `zneq` re-exports all of it, so
`zneq.<name>` remains a live path.

| job | canonical | module |
|---|---|---|
| the relative-twist space `D = {m(b) − m(c)}` of `H` at a chart point, and its Euclidean perp `U_H`, with *Step 2*'s `dim D = 3 + σ` / `dim U_H = 3 − σ` asserted | `u_space` | `ocon` (re-exported by `zneq`) |
| `V^{⊥_B}` under the Klein form `B`, dimension asserted | `perp_B` | `ocon` |
| the `2 × dim U_H` matrix of the two placement functionals, its rank, and `dim(U_H ∩ C(ab)^⊥ ∩ C(ac)^⊥)` | `func_matrix` | `ocon` (re-exported by `zneq`) |
| (OC-26)'s `2×2` minors as **quadratics in the meet-line parameter** `t` | `bad_t_polys` | `ocon` (re-exported by `zneq`) |
| (OC-26)'s Schubert quantities `dimK` / `pencil` at one frame | `schubert_data` | `ocon` (re-exported by `zneq`) |
| the parameter `t` with `placed[x] = M0 + t·Md`, or `None` off the meet line | `meet_param_of` | `ocon` (re-exported by `zneq`) |
| `5|E| − rank_modp`, the GF(p) **screen** for a corank (never a witness) | `corank_modp` | `zneq` |

### The `gridbal_common` layer (the `w4` balance layer)

The shared layer under `balb`/`gbal`/`gdesc`/`gflow`/`gpsa`, one level below
those five direction leaves; each re-exports its own moved names, so
`<old home>.<name>` remains a live path for every existing consumer,
`gflip` included.

| job | canonical | module |
|---|---|---|
| the Wagner shape V8: 8-cycle plus four long chords | `v8_specs` | `gridbal_common` (re-exported by `balb`) |
| every odd-carrying habitat shape of the `Λ = ∅`, `D = 0` stratum | `stratum_cases` | `gridbal_common` (re-exported by `balb`) |
| the named large shapes: GUNIF's W-witnesses + GPSA/GADM's necklaces | `named_cases` | `gridbal_common` (re-exported by `gbal`) |
| seeded random cubic bridgeless shapes with prescribed odd counts, an adversarially concentrated fraction | `random_cases` | `gridbal_common` (re-exported by `gbal`) |
| seeded habitat shapes at `n` hubs (`balb.rand_habitat` behind the (GR-25) cut criterion) | `seeded_shapes` | `gridbal_common` (re-exported by `gflow`) |
| the odd-branch indices of a shape | `odd_idx` | `gridbal_common` (re-exported by `gbal`) |
| (GR-50): per-hub bounds `(o, q, d, lo, hi)` for one odd-branch pattern | `bounds_of` | `gridbal_common` (re-exported by `gbal`) |
| (GR-50): the feasibility decision at one pattern — returns `z` or `None` | `feasible_at` | `gridbal_common` (re-exported by `gbal`) |
| is the pattern with one odd branch recoloured (GR-50)-feasible? | `feas_flip` | `gridbal_common` (re-exported by `gflow`) |
| signed imbalance `a − b` of an odd-branch pattern | `imb_of` | `gridbal_common` (re-exported by `gdesc`) |
| hub → the 3 incident branch indices (the widest fan-in recorded: 8 consumers before this move) | `branches_at` | `gridbal_common` (re-exported by `gpsa`) |
| (GR-49): no hub sees three equal dart colours | `z_admissible` | `gridbal_common` (re-exported by `gbal`) |
| (GR-49) forward: z → (m, c) | `z_to_map` | `gridbal_common` (re-exported by `gbal`) |
| the odd-branch majority pattern of z | `z_pattern` | `gridbal_common` (re-exported by `gbal`) |
| (GR-50)/(GR-51) degree-constrained edge-to-endpoint assignment, WITH its infeasibility certificate | `assign_feasible` | `gridbal_common` (re-exported by `gbal`) |
| (GR-49)+(GR-50): rebuild z from a balanced pattern and an even-branch orientation | `z_of_orientation` | `gridbal_common` (re-exported by `gbal`) |
| specs-indices of the majority-side odd branches | `majority_of` | `gridbal_common` (re-exported by `gdesc`) |
| the ends of an odd branch carrying the MINORITY dart (the blocked ends) | `block_ends_at` | `gridbal_common` (re-exported by `gflow`) |
| EXHAUSTIVE enumeration of the admissible-z cube, with (m, c) and odd pattern | `adm_cube` | `gridbal_common` (re-exported by `gflow`) |
| exact per-pattern minimum `dist(., M)` off the exhaustive cube | `f_layers` | `gridbal_common` (re-exported by `gflow`) |
| all perfect matchings of the hub multigraph, as branch-index sets (capped) | `perfect_matchings` | `gorient` |
| (GR-25) the cut criterion for habitat membership at `D = 0` | `cubic_habitat` | `cflank` |

## 2. Layering map, and the rule for new scripts

```
                    scriptpath.py          (path bootstrap; imported by all)
                    exactcore.py           BASE: exact ℚ/Plücker primitives
                                           (+ `Gauss`, exact ℚ(i), since 2026-08-20)
                          |
        +-----------------+-----------------+
        |                                   |
  escape/pencil_escape.py             kbare/kbare_common.py
  MODEL LAYER (escape)                MODEL LAYER (kbare)
  dbl-subdivision model,              partition deficiency, GF(p) rank,
  config-dict rigidity matrix,        (edges,pt) rigidity matrix, gadget
  escape test, base graphs            constructors, witness verifier
        |                                   |
        +-----------------+-----------------+
                          |
                  w4/ DRIVER STACK (deepest last)
   nogood_subdiv -> saferes -> widened -> repin -> pitch -> kslide -> kslidecl
        -> kslidecomb -> {flanks, pure, lambda}  -> dominance, outer, sigma,
                              (siblings; none imports another)     closure, annih,
                                                                   outerline


   m2/  SYMBOLIC LAYER (Macaulay2; no import edge to any of the above)
   lambda1.m2 ...        re-derives the primitives it needs, and pins each
                         re-derivation against its Python original in-driver
```

Three layers, plus one **language island**:

- **Base** — `exactcore.py`. Pure, deterministic, rng-free primitives. No
  harness imports except `scriptpath` — which is why a primitive that calls a
  driver function (`lambda.span_meet` → `repin.span_basis`) **cannot** come
  here, however pure it looks. Exact ℚ except for one type: `Gauss`
  (exact ℚ(i)), moved down from `closure` on 2026-08-20; nothing here returns a
  `Gauss` unless it was handed one.
- **Model** — `escape/pencil_escape.py` and `kbare/kbare_common.py`. Two
  *parallel* carriers of the body-hinge model, not a stack: they were developed
  independently for kernel (K) and kernel (K-bare), and their samplers and
  rigidity-matrix builders differ (*Divergences*). Both import from the base.
- **Drivers** — everything else. `escape/` and `kbare/` drivers sit directly on
  their own model layer. The `w4/` drivers form a genuine chain, each one
  building on the previous arc's machinery: `nogood_subdiv` (oracles) →
  `saferes` (tree-packing oracle, `w29`) → `widened` (hub-hub-safe placement) →
  `repin` (robust sampler, escape criterion) → `pitch` (Klein form, transfer) →
  `kslide` (limit witnesses) → `kslidecl` (tetrahedral collapse) →
  `kslidecomb` (the combinatorial residue) → and then **three sibling leaves**
  on top of it, one per kernel-(K) research fan-out direction: `flanks`
  (direction A — the adversarial rank test at the uncovered flanks), `pure`
  (direction C — the limit carrier's pure condition, the chord obstruction, the
  slide-support menu) and `lambda` (direction B — the (T5) Λ-compression's
  quadric, its two-hyperplane factorization, and companion lengths 5/6; it sits
  on `pitch`, and does **not** import `flanks` or `pure`). None of the three
  imports another, so a further (K)-arc driver goes *beside* them, not through
  them. **`dominance`** (the C1 spike — the differential of `H ↦ V_bc` against
  `dim Gr(3,6)`), **`outer`** (the §(K-Λ) *Step 3a* follow-up — the outer
  companion bracket `g₁₄ = [b,x₁,x₃,c]`) and **`sigma`** (§(K-σ) — the polarity
  as a symmetry of the split, and route σ) sit beside the three rather than on
  them, but each imports catalogued §1 *primitives* from a sibling rather than
  a private helper: `dominance` takes `flanks.star_span_ranks`; `outer` takes
  that plus `dominance`'s `build_chart` / `simple_paths` / `h_edges` and —
  through `importlib`, since `lambda` is a keyword — `lambda`'s
  `habitat_specs` / `omega_curves` / `rows_mnqs`; `sigma` takes
  `flanks.star_span_ranks`, `hybrid_gates.build_rigidity_extensors`,
  `repin`'s `hodge_star` / `span_basis` / `lambda2_through` /
  `rob_in_plane`, `pitch.det4` and `localtest.meet_line` (the last two added
  2026-08-05 by `--hunt`; both are already in the import closure, and
  `meet_line` is used behind the *Harness debt* 1 caller-side guard).
  **`closure`** (§(K-clos) — the polarity over an algebraically closed field:
  the σ-fixed grid locus, the `⋆`-eigen decoupling, the route-σ collapse, the
  char-0 descent) joins them as a fourth such leaf, taking
  `flanks.nondeg_conjuncts` / `star_span_ranks`,
  `hybrid_gates.build_rigidity_extensors`, `repin`'s `hodge_star` /
  `lambda2_through`, `pitch.theta_edges`, `widened.W19`,
  `nogood_subdiv`'s deficiency + habitat oracles and `kbare_common.rank_modp`.
  It is the driver whose scalars are not ℚ: its work is over exact `ℚ(i)`.
  **`Gauss` MOVED DOWN to `exactcore` on 2026-08-20** (the harness move-down
  round; user adjudication 2026-08-19, *Harness debt* item 3 of the OSCHU
  batch). It had been kept private here on the recorded ground that "nothing
  else needs isotropic vectors, and moving it would re-baseline the whole
  chain" — §(K-out)'s residual route now does need exact `ℚ(i)`, which is the
  condition that reasoning made the move conditional on. `closure` re-exports
  it (as do `closure.I` / `closure.g`, which stay here), so `grid`'s import
  list and every recorded figure of both drivers are unchanged.
  **`annih`** (§(K-ann) — the annihilator as a self-stress of the contracted
  framework `H/P`: the reciprocity identity for `dλ`, the named single-vertex
  move, the `k = 4` Tay circuit, the one-bracket recipe) is the **fifth** such
  leaf, and the one that reuses the most: `dominance`'s `cycle_data` /
  `build_chart` / `dV_rank` / `solve_multi` / `dC_along` / `base_seed` /
  `simple_paths` / `h_edges`, `outer`'s `split_data` / `companions4` /
  `named_inventory` / `sweep_shapes`, `repin`'s `hodge_star` / `span_basis` /
  `in_span`, `pitch`'s `klein` / `Q` / `theta_edges` / `paths_graph`,
  `nogood_subdiv`'s `deficiency` / `hcard_ok` / `triangles` /
  `count_matroid_rank`, `kslide.no_rigid_branch_union`, `kbare_common.verts_of`
  and — through `importlib`, `lambda` being a keyword — `lambda.HABITATS4`. It
  reimplements nothing: the `star_span_ranks` genericity guard rides in through
  `dominance.base_seed`.
  **`outerline`** (§(K-out) — (OUT)'s hypothesis measured: the welded
  relative-twist model, the ambient-generic availability map, the never-automatic
  negative (OC-3), and the constructed (OUT)-silent chart point) is the
  **sixth** such leaf and, like `annih`, reimplements nothing: `outer`'s
  `split_data` / `companions4` / `free_ends` / `hub_pattern` / `stratum_at` /
  `build_frame` / `geom_checks` / `lam0d` / `sweep_shapes` / `named_inventory` /
  `eligible_splits`, `nogood_subdiv`'s `deficiency` / `contraction`,
  `widened.place_pencil_general`, `flanks`' `star_span_ranks` /
  `nondeg_conjuncts`, `pitch`'s `H_motions_vbc` / `klein` / `coords_in`,
  `repin`'s `span_basis` / `in_span` / `robust_plane_basis`,
  `pencil_escape.build_rigidity`, `kbare_common`'s `verify_pencil_witness` /
  `verts_of`, and — through `importlib` — `lambda`'s `habitat_specs` /
  `rows_mnqs` / `qpoly` / `span_meet` / `poly_deg`. It also imports
  `localtest.plane_basis` **as a diagnostic, never as a sampler** (aliased
  `DEGENERATE_PLANE_BASIS`): (OC-7) needs to know *when the degenerate basis
  fires*, which is the finding that put *Harness debt* item 4 on the list.
  **`ltwo`** (§(K-Λ) item (vii) — the branch calculus on the hub multigraph
  `G°` alone, the companion-cycle lemma, the size floor and the two-hub-
  interior witnesses) is the **seventh** such leaf, importing
  `kbare_common`'s `exact_deficiency`/`is_2ec`/`verts_of`,
  `nogood_subdiv`'s `hcard_ok`/`triangles`, `saferes.treepack_deficiency`,
  `kslidecomb`'s `candidate_graphs`/`canon`/`relabel`/`shape_data`/
  `shape_ok`, and — through `importlib` — `outer` (for `companions4`,
  `hub_pattern`, `shapes_from`, `chart_point` and friends) and, through
  `outer`, `lambda`'s `HABITATS4`. It imports no private helper and
  modifies nothing.
  **`avoidgen`** (probe C3-AVOID, 2026-08-24 — `notes/pencil/strategy.md` §4.7:
  the *"reduce avoiding `S`"* gate of board option C3) is the **eighth** such
  leaf and the **shallowest**: it sits directly on `nogood_subdiv` (the bottom
  of this chain) plus `kbare_common`, and touches nothing else, because its
  question is purely combinatorial — no rigidity matrix, no sampler, no
  placement. Imports `nogood_subdiv`'s `deficiency` / `is_rigid` /
  `rigid_vertex_sets{,_bruteforce}` / `induced_edges` / `D_BODY` / `MULT` and
  `kbare_common`'s `verts_of` / `degrees` / `is_2ec` / `split_off` /
  `exact_deficiency`, all §1-catalogued; reimplements nothing; adds no debt
  item.
  **`star_span_ranks` MOVED DOWN to `repin` on 2026-08-06** (slice S1 of *The
  build plan*), once it had SIX consumers — past rule 2's own trigger — with a
  re-export from `flanks` so no recorded figure moved. The six: `flanks`
  itself (its `--degen` / `nondeg_conjuncts`) plus five importing modules —
  `dominance.py:93`, `sigma.py:58`, `outer.py:129`, `closure.py:56`,
  `outerline.py:160`; all five still say `from flanks import …` and ride the
  re-export, which is deliberate (repointing them buys nothing and would
  enlarge S2's diff). A **seventh, indirect** consumer is `annih`, which
  reaches the guard through `dominance.base_seed` and reimplements nothing
  (`annih.py:67`). (Counted as *four* here and in *Harness debt* item 3 until
  2026-08-06; `closure` and `outerline` were missing from both lists.)
  The new composite guard `star_generic` lives beside it in `repin`.
  **FIVE MORE MOVE-DOWNS LANDED 2026-08-20** — the harness move-down round,
  paying the five *Harness debt* items the sixth-to-eighth fan-outs
  accumulated. Each is the `star_span_ranks` shape exactly: the name moves one
  layer down and its **old home re-exports it**, so every `from <old> import
  <name>` and every recorded figure is untouched (18 driver modes re-run to
  prove it — see the debt entries). (i) `ocon.meet` → **`lambda`**, beside the
  `span_meet` it wraps (three consumers: `ocon`, `zneq`, `oschu`); not to
  `exactcore`, because `span_meet` itself cannot go there (see the *Base*
  bullet). (ii) Six §(K-out) devices — `corank_at`, `u_space`, `poly_gcd`,
  `schubert_data`, `meet_param_of`, `bad_t_polys`, plus the helpers
  `func_matrix` / `aff_mul` / `poly_trim` — `zneq` → **`ocon`**, which is the
  layer under both `zneq` and `oschu` (`zneq` imports `ocon`); `corank_modp`
  stays in `zneq` (one consumer, and it needs `build_rigidity`). (iii) Seven
  `n_hub`-stratum devices — `cubic_iso_classes`, `chunks_of`, `degmap`,
  `jfree`, `dartmask`, `admissible_bits`, `crossing_pairs`, plus `_canon` /
  `xhubs` / `_bits` and the `_ISO_CACHE` memo — `aglu` → **`gridcol`**, the
  (K-grid) arc's hub-multigraph layer (it owns `multigraphs`, the canonical
  generator `cubic_iso_classes` is the fast mirror of, plus `subdivide` and
  `branch_decomp`), reached by `aglu`, `gtmpl` and `gcoll` alike.
  (iv) `gridwit.tree_triple` → **`grid`** (consumers `gridwit`, `gridcol`,
  `packmm`, plus `oschu`'s local import). (v) `closure.Gauss` → **`exactcore`**,
  above. The relevant order for (iii)/(iv) is the **(K-grid) arc's own chain**,
  which this map does not otherwise draw: `closure` → `grid` → `gridwit` →
  `packmm` → `gridcol` → `cflank` → `gcap` → `gunif` → `gexist` → `gorient` →
  and then the direction leaves (`aglu`, `gtmpl`, `gcoll`, `gdev`, `gadm`,
  `gpsa`, `gbal`, `glaw`, `gdesc`, `yloc`, `balb`, `gflow`, …), each importing
  downward only.
  **A SIXTH MOVE-DOWN LANDED 2026-08-25** — the coordinator-commissioned
  payment of the GFLIP debt item below, its own dedicated dispatch (not a
  side effect of other primary work), with nothing else in flight over
  `balb`/`gbal`/`gdesc`/`gflow`/`gpsa`: eleven read-only devices — `v8_specs` /
  `stratum_cases` (from `balb`), `bounds_of` / `feasible_at` / `odd_idx` /
  `named_cases` / `random_cases` (from `gbal`), `imb_of` (from `gdesc`),
  `feas_flip` / `seeded_shapes` (from `gflow`), `branches_at` (from `gpsa`,
  the widest fan-in recorded — 8 consumers) — moved to a **new** shared
  layer, `gridbal_common`, one level below the five direction leaves that
  used to own them. Same shape as the five above: every old home
  re-exports its moved names, so no consumer's import line changed, and
  every body is byte-verbatim except for the deferred (function-body-local)
  imports five of them needed to reach a name that stayed BEHIND in their
  old home (`gbal.pool_cases`/`rand_cubic`/`assign_feasible`/
  `z_of_orientation`, `balb.rand_habitat`, `gpsa.nkp_specs`/`nk55_specs`/
  `nko2v_specs`) — a top-level import of those would have been a genuine
  cycle, since the old home now imports `gridbal_common` back to
  re-export. Eleven driver invocations re-run at landing, all
  byte-identical modulo wall-clock: `gbal`/`balb`/`gdesc`/`gpsa`/`gflip`
  `--validate`, `gcoll --slack --dem --tf --suff`, `glaw --validate`,
  `gflow --validate`, and `yloc`'s three-invocation split (`--coll`,
  `--loc`, `--fibre --par --fit --cert --adv`) that its own `--validate`
  does not fit in the 600 s budget.
  **EXTENDED 2026-08-25** — the coordinator-commissioned payment of the
  GCHEAP and GPRICE debt items below, paid together per the GPRICE item's
  own text: nine more read-only devices — the rest of the (GR-49)/(GR-50)
  z-form surface, `z_admissible` / `z_to_map` / `z_pattern` /
  `assign_feasible` / `z_of_orientation` (all from `gbal`), `majority_of`
  (from `gdesc`), `adm_cube` / `block_ends_at` / `f_layers` (from
  `gflow`) — moved into the same `gridbal_common`. Same shape again:
  every old home re-exports its moved names, `gcheap`'s and `gprice`'s
  import lines are unchanged, and every body is byte-verbatim except that
  `z_admissible`/`z_to_map` each pick up a fresh function-body-local
  `from gbal import dart_col` (the one (GR-49) device that stays behind),
  while `feasible_at`'s own former deferred import of
  `assign_feasible`/`z_of_orientation` DISSOLVES, both now living beside
  it in the same module. `perfect_matchings` (`gorient`) and
  `cubic_habitat` (`cflank`) are catalogued in §1 in place rather than
  moved — both already have a fan-in this layer's private-device shape
  doesn't fit, but neither touches `gridbal_common` in either direction.
  Nine driver invocations re-run at landing (the four tracked drivers
  actually touched this time are `gbal`/`gdesc`/`gflow`/`gridbal_common`,
  so the closure is `gbal`/`gdesc`/`gflow`/`balb`/`gcheap`/`gflip`/
  `gprice` `--validate`, `gcoll --dfg --adv` (the two modes that reach
  `z_to_map`; its own `--validate` does not fit the 600 s budget either),
  and `yloc`'s three-invocation split — all byte-identical modulo
  wall-clock.
- **The M2 island** — `m2/`. Macaulay2, not Python, so there is **no import
  edge** in either direction: an M2 driver cannot reuse a §1 primitive and must
  re-derive the ones it needs. That is a licensed exception to rule 3 below and
  the reason `m2/README.md` convention 3 requires each re-derivation to name its
  canonical Python home *and* to pin the convention with a check inside the
  driver (`lambda1.m2`'s (M0) and the `cross4` argument-order check in (M1)).
  The island is **additive only**: it exists for questions the exact-pointwise
  Python harness structurally cannot answer, never to re-implement one it
  already answered (`m2/README.md` convention 4).

**The rule for a new script.** Import **downward** only:

1. Reuse the primitive from §1. If it is not there, add it to the layer that
   *owns* the job — a new pure primitive goes in `exactcore`, a model fact in
   the model layer, an arc-specific device in your own driver.
2. Never import **sideways into another driver's private helper**. If you need
   something a sibling driver defines, that is a signal it belongs one layer
   down; move it down (and re-export from the old home so existing consumers
   keep working, as `pitch.cross3` and `localtest.K4` now do — and, since
   2026-08-20, `flanks.star_span_ranks`, `ocon.meet`, `zneq`'s six §(K-out)
   devices, `aglu`'s seven `n_hub`-stratum devices, `gridwit.tree_triple` and
   `closure.Gauss`; and, since 2026-08-25, `gridbal_common`'s twenty
   balance-layer devices out of `balb`/`gbal`/`gdesc`/`gflow`/`gpsa`). **A dispatch
   may not make the move** (it would modify a
   landed file another direction may be importing in flight): record it as a
   *Harness debt* item naming every consumer, and the coordinator pays it in a
   between-waves round. **Cataloguing in §1 is not optional** — every one of
   the 2026-08-20 items was uncatalogued, which is exactly how a second
   consumer arrived without anyone noticing the trigger.
3. Never reimplement a name that §1 already lists. If your version must
   differ, it is a **different function**: give it a different name and add a
   *Divergences* row saying why.

The `w4/` chain is already deep — `pitch` imports from six modules — so a new
`(K)`-arc driver should sit at the *end* of the chain, not inject itself into
the middle.

## 3. Driver invocation table

Run from the **repo root**. Times measured 2026-08-05 on one machine; they are
indicative only. Every driver asserts its own targets and prints a verdict
line; a non-zero exit or a missing `OK`/`PASSED` line is a failure.

### `escape/` — kernel (K), the escape-certificate arc

`pencil_escape.py` is a **pure library** (no `__main__`); it produces no output.

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/escape/run_habitats.py` | 26 s | design doc §"W5-L7 research recon", N7 |
| `python3 notes/scripts/escape/probe_zero.py` | 14 s | ibid., Finding 1 |
| `python3 notes/scripts/escape/localize_zero.py` | 12 s | ibid., Finding 1 |
| `python3 notes/scripts/escape/probe_disjunction.py` | 31 s | ibid., Finding 2 |
| `python3 notes/scripts/escape/localtest.py` | 160 s | ibid., "(K) route-1 gate" |
| `python3 notes/scripts/escape/localtest_zeros.py` | 20 s | ibid., "(K) route-1 gate" |
| `python3 notes/scripts/escape/n9.py` | 3 s | ibid., "(K) non-constancy recon" |

### `kbare/` — kernel (K-bare)

`kbare_common.py` is a **pure library** (no `__main__`).

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/kbare/gate1.py` | 3 s | design doc §"W5-L7 research recon", residue (ii) |
| `python3 notes/scripts/kbare/gate2.py` | 4 s | ibid. |
| `python3 notes/scripts/kbare/stress_extra.py` | 4 s | ibid. |
| `python3 notes/scripts/kbare/danger.py` | 8 s | design doc §"(K-bare) extension-route recon" |
| `python3 notes/scripts/kbare/optc.py c1` | 3 s | ibid., "Option-C results" |
| `python3 notes/scripts/kbare/optc.py c2` | 145 s | ibid. |
| `python3 notes/scripts/kbare/optc.py c3` | 11 s | ibid. |
| `python3 notes/scripts/kbare/breakhunt.py tiers` | 1 s | `notes/pencil/workbook/K-bare-ext.md` §(K-bare-ext) *Step BE7* ((BE-9): no T2 candidate — DZ 114/114 and the cube index-2 gadget 138/138 reproduced through a **different** sampler — plus the degenerate-`plane_basis` disclosure, 4 of 58 recorded DZ seed draws) |
| `python3 notes/scripts/kbare/breakhunt.py calc` | 118 s | ibid. *Step BE2* ((BE-2)/(BE-3): the boundary-load calculus transported — corank identity **192/192** placements over four (gadget, split) cases, the three structure identities 32/32, and `dim U = dim R_a + 1` / `dim R_a = index + 1 − s₀` measured **`def = 0`-only**, 0/8 in the count-independent case) |
| `python3 notes/scripts/kbare/breakhunt.py arith` | 1 s | ibid. *Step BE4* ((BE-6): `index ∈ {1, 2}`, `corank(G′) ≤ 3`; 216 index-1 members / 0 at indices 2–4 over every cubic multigraph skeleton on ≤ 6 hubs; zero index-3/4 candidates at the named 8/10-hub skeletons) |
| `python3 notes/scripts/kbare/breakhunt.py rzero` | 322 s | ibid. *Step BE3* — **the T1 hit** ((BE-4)/(BE-5)): 8 legal target-rank seeds at the cube index-2 gadget's hub-end split where all six minors of `M` vanish identically (observed rank 137 vs target 138, `rank⟨U, Λ²Π̂(b)⟩ = 1` at 8/8), and the `dim R_a = 0` **cap report** (6 strata × 10 seeds × 5 cases, not found) |
| `python3 notes/scripts/kbare/breakhunt.py locus` | 11 s | ibid. *Step BE5* ((BE-7), tier T3: a **constructed** off-line failure at DZ, exact rank 113 = 114 − 1, where option-C C3's 179 random off-line samples found none) |
| `python3 notes/scripts/kbare/breakhunt.py c1b` | 19 s | ibid. *Step BE6* ((BE-8): the second gadget against option-C C1 — four strata × two gadgets; the global-hub-coplanar and local-flat strata are target-compatible) |

`optc.py` with no argument (or `all`) runs c1+c2+c3. `breakhunt.py` with no
argument (or `all`) runs all six modes (~470 s together, so inside a 600 s
foreground budget — but the recorded figures above come from the six separate
invocations, which is what a re-run should reproduce).

### `w4/` — the `hcontract` arm **and** the whole kernel-(K) continuation

Workbooks = `notes/pencil/workbook/` (the kernel-(K) arc) and
`notes/pencil/workbook/W4.md` (the settled W4 residual arc). Note the
directory name is stale (see
*Deliberate non-goals*): `w4/` holds the `(K-tight)`/`(K-pitch)`/`(K-slide)`
arcs too.

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/w4/hybrid_gates.py 6` | 1 s | design doc §"W4 decomposition recon" (gates N8/N9/N10/N10b) |
| `python3 notes/scripts/w4/no_good_search.py` | 5 s | design doc §"W4-L4 identification recon" (**superseded as evidence** by `nogood_subdiv.py`) |
| `python3 notes/scripts/w4/nogood_subdiv.py --validate` | 1 s | W4 workbook §"`hnoGood'` vacuity" |
| `python3 notes/scripts/w4/nogood_subdiv.py --witness` | 1 s | ibid. (the `|V| = 19` inhabitant) |
| `python3 notes/scripts/w4/nogood_subdiv.py --min` | 12 s | ibid. |
| `python3 notes/scripts/w4/nogood_subdiv.py` | 2 s | ibid. (families D/E/F) |
| `python3 notes/scripts/w4/saferes.py --validate` | 1 s | W4 workbook §(SAFE-RES) |
| `python3 notes/scripts/w4/saferes.py --witness` | 2 s | ibid. (the `|V| = 29` refutation) |
| `python3 notes/scripts/w4/saferes.py --search` | 290 s | ibid. |
| `python3 notes/scripts/w4/saferes.py --prime` | 39 s | ibid. (255 residual inhabitants) |
| `python3 notes/scripts/w4/saferes.py --structure` | 8 s | ibid. ((C7), the (C8) dichotomy, (E-κ), (V)) |
| `python3 notes/scripts/w4/wtri.py --validate` | 16 s | ibid. *Step TF6* (pendancy, `deg z ≥ 4`, the (O4) contract-equals-delete identity) |
| `python3 notes/scripts/w4/wtri.py --audit` | 13 s | ibid. (the (T) theorem's configuration on the **blind-spot** family) |
| `python3 notes/scripts/w4/wtri.py --regress` | 48 s | ibid. (does the new (TF-6) certificate dissolve any of the 255 recorded inhabitants? — no) |
| `python3 notes/scripts/w4/weloc.py --validate` | 1 s | ibid. §"widened kernels (routes 1/3)" *Steps EL1–EL6* (direction WELOC; the (EL-2) identities, the minimal-dependent-set branch enumeration against brute force, the Ear Lemma threshold, (EL-1) on 533 `hcard` graphs) |
| `python3 notes/scripts/w4/weloc.py --witness` | 2 s | ibid. (`T32`, the (E-loc) refutation, every `hnoGood'` clause on three rigidity oracles) |
| `python3 notes/scripts/w4/weloc.py --brick` | 33 s | ibid. (the (EL-4) falsification audit — 374 hub-cycle carriers through *Step EL4*'s chain, 0 assertion failures) |
| `python3 notes/scripts/w4/weloc.py --pool` | 54 s | ibid. (the (E-loc) denominator disclosure, 255 → 160 / 95 / **0**) |
| `python3 notes/scripts/w4/weloc.py --hunt` | 8 s | ibid. (the shape-1 family: 24 refuting residuals, mixed `C₄`/`C₅` cores) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wpair.py --validate` | 25 s | ibid. *Steps PR1–PR6* (direction WPAIR; (PAIR-1)'s deficit identity on 33 299 instances, (PAIR-2) on 48 133 rigid sets / 14 521 simple contractions, (PAIR-3)'s monotone invariant over 22 359 chain runs — 0 mismatches) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wpair.py --sub` | 98 s | ibid. ((PAIR-4)'s proved stratum: 220 full subdivisions, 173 836 rigid sets, all with `∂_hub = ∅`, no residual) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wpair.py --hunt` | 93 s | ibid. (the ¬(E-pair) search: 313 candidates, **0 residuals**, seed condition (PAIR-5) 313/313; cap `≤ 16` branches, disclosed in *Step PR5*) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wpair.py --vee` | 23 s | ibid. ((PAIR-6): 432 carriers of (V)'s two `C₄` residues, each a *seed*, none a residual) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wpair.py --pool` | 43 s | ibid. (the (E-pair) denominator disclosure — **0 of 255**, the pool's max `f` being 2) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wgrow.py --validate` | 103 s | ibid. *Steps GW1–GW6* (direction WGROW; (GROW-1) on 196 028 hub subsets, (GROW-2) on 39 989 against **both** oracles plus 4 242 co-1 candidates, the hub closure on 46 024 rigid sets, (GROW-3) on 1 490 parts — 0 mismatches; then readings (2)/(3)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wgrow.py --dich` | 8 s | ibid. ((GROW-4) the seed dichotomy checked on 1 016 class members, 118 of them carrying a `Λ`-cycle of length `≥ 7`; **0** with neither a seed nor a co-1 rigid set; cap disclosed in the mode's own last line) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wgrow.py --k23` | 5 s | ibid. ((GROW-5): `K₂,₃` refutes (PAIR-5) *as stated* — all ten 3-subsets printed with their deficiency — and is the only seedless member of the sweep) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wgrow.py --pool` | 88 s | ibid. (the denominator disclosure, unchanged from WPAIR's: **0 of 255**) |
| `python3 notes/scripts/w4/widened.py --validate` | 70 s | W4 workbook §"widened kernels (routes 1/3)" |
| `python3 notes/scripts/w4/widened.py --witness` | 105 s | ibid. |
| `python3 notes/scripts/w4/widened.py --pool` | 44 s | ibid. |
| `python3 notes/scripts/w4/widened.py --sample` | 245 s | ibid. |
| `python3 notes/scripts/w4/widened.py --ebound` | 39 s | ibid. (the (E) re-route) |
| `python3 notes/scripts/w4/repin.py --control` | 34 s | workbook §(K-tight) |
| `python3 notes/scripts/w4/repin.py --theta` | 2 s | ibid. |
| `python3 notes/scripts/w4/repin.py --witness` | 27 s | ibid. |
| `python3 notes/scripts/w4/repin.py --stratum` | 72 s | ibid. |
| `python3 notes/scripts/w4/repin.py --pointwise` | 21 s | ibid. |
| `python3 notes/scripts/w4/repin.py --hinge` | 1 s | the **adversarial test** for the coincident-hinge guard (F13): a constructed must-REJECT witness, the pinned counter-fact that `star_span_ranks` passes it at all 16 vertices with all four conjuncts holding, and the un-slid negative control. Added 2026-08-06 by slice S1 |
| `python3 notes/scripts/w4/pitch.py --control` | 6 s | workbook §(K-pitch) |
| `python3 notes/scripts/w4/pitch.py --witness` | 8 s | ibid. |
| `python3 notes/scripts/w4/pitch.py --stratum` | 48 s | ibid. |
| `python3 notes/scripts/w4/pitch.py --sweep` | 7 s | ibid. (the `pt(a)` quartic) |
| `python3 notes/scripts/w4/pitch.py --theta336` | 1 s | ibid. (the bracket monomial) |
| `python3 notes/scripts/w4/pitch.py --companion4` | 4 s | ibid. (Λ-compression (T5)) |
| `python3 notes/scripts/w4/pitch.py --slide` | 5 s | ibid. (the slide-in degeneration) |
| `python3 notes/scripts/w4/kslide.py --k4` | 3 s | workbook §(K-slide) |
| `python3 notes/scripts/w4/kslide.py --battery 0` … `3` | 3–15 s | ibid. |
| `python3 notes/scripts/w4/kslide.py --mixed` | 3 s | ibid. (flank (i)) |
| `python3 notes/scripts/w4/kslide.py --flanks` | 7 s | ibid. (flank (ii), `P21`) |
| `python3 notes/scripts/w4/kslidecl.py --k4` | 1 s | workbook §(K-slide-cl) |
| `python3 notes/scripts/w4/kslidecl.py --battery 0` … `3` | 1–8 s | ibid. |
| `python3 notes/scripts/w4/kslidecl.py --mixed` | 1 s | ibid. |
| `python3 notes/scripts/w4/kslidecl.py --hubhub` | 1 s | ibid. |
| `python3 notes/scripts/w4/kslidecl.py --scope` | 11 s | ibid. (dictionary completeness) |
| `python3 notes/scripts/w4/kslidecomb.py --battery` | 2 s | workbook §(K-slide-comb) |
| `python3 notes/scripts/w4/kslidecomb.py --pack` | 2 s | ibid. ((C6)) |
| `python3 notes/scripts/w4/kslidecomb.py --k5` | 1 s | ibid. (the 5-chromatic flank) |
| `python3 notes/scripts/w4/kslidecomb.py --acyclic` | 3 s | ibid. (the acyclicity flank) |
| `python3 notes/scripts/w4/kslidecomb.py --flanks` | 4 s | ibid. |
| `python3 notes/scripts/w4/kslidecomb.py --dict4` | 1 s | ibid. ((C7), 12/12) |
| `python3 notes/scripts/w4/kslidecomb.py --relaxed` | 2 s | ibid. (the repaired menu) |
| `python3 notes/scripts/w4/kslidecomb.py --k4full` | 1 s | ibid. (877 shapes) |
| `python3 notes/scripts/w4/kslidecomb.py --sweep` | 1 s | ibid. (seeded `|V°| ≤ 5`) |
| `python3 notes/scripts/w4/flanks.py --conj` | 10 s | workbook §(K-flank) (half 2 at the 8 named flank shapes) |
| `python3 notes/scripts/w4/flanks.py --degen` | 4 s | ibid. (the sampler-artifact control; since S2 it reports the closed-star rank test and the coincident-hinge clause **side by side** — 11 rank-deficient vs 10 full-rank coincident of 38 placeable) |
| `python3 notes/scripts/w4/flanks.py --strata` | 85 s | ibid. (half 2 over whole strata, 843 shapes) |
| `python3 notes/scripts/w4/flanks.py --split` | 193 s | ibid. (half 1 at both `e₀` ends of all 8 shapes) |
| `python3 notes/scripts/w4/flanks.py --allsplits` | 176 s | ibid. (every eligible split of the 5-chromatic flank) |
| `python3 notes/scripts/w4/flanks.py --pitch` | 65 s | ibid. ((K-pitch) at all 16 flank splits) |
| `python3 notes/scripts/w4/flanks.py --rzero` | 84 s | ibid. (the `dim R_a = 0` stratum at `P21`) |
| `python3 notes/scripts/w4/flanks.py --limit` | 762 s | ibid. (the full-support slide limit at the flanks) |
| `python3 notes/scripts/w4/pure.py --chord` | 45 s | workbook §(K-pure) ((PC1)–(PC3) and the `R_3` census) |
| `python3 notes/scripts/w4/pure.py --flanks` | 385 s | ibid. (full-support (W1)–(W4) at 13 shapes) |
| `python3 notes/scripts/w4/pure.py --support` | 384 s | ibid. (the 5-support menu; 5 of 6 flank shapes rescued) |
| `python3 notes/scripts/w4/pure.py --pure` | 187 s | ibid. (the invariant mismatch; the free-bar contrast) |
| `python3 notes/scripts/w4/pure.py --parallel` | 4 s | ibid. (the corrected parallel-`G°`-edge row) |
| `python3 notes/scripts/w4/lambda.py --witt` | 13 s | workbook §(K-Λ) ((Λ0′) Witt, (Λ1) the rank-2 factorization) |
| `python3 notes/scripts/w4/lambda.py --span` | 20 s | ibid. ((Λ0f′) — the widened criterion since slice S3 — and the two `a`-line spans; 164 frames, `(3,3,3,2)`) |
| `python3 notes/scripts/w4/lambda.py --dichot` | 1 s | ibid. ((Λ2) the two-point dichotomy, (Λ3) `★r ∝ C(bc)`) |
| `python3 notes/scripts/w4/lambda.py --habitat` | 25 s | ibid. (end-to-end at 4 habitats + the `ℓ = 3` corollary at θ(3,3,6)) |
| `python3 notes/scripts/w4/lambda.py --l56` | 0 s | ibid. (`ℓ = 5,6` refuted through the (T5) frame) |
| `python3 notes/scripts/w4/lambda.py --adv` | 536 s | ibid. (the refutation hunt + the constructed (Λ0d)/(Λ0f) witnesses) |
| `python3 notes/scripts/w4/dominance.py --cap` | 20 s | workbook §(K-dom) (path-sum containment, the `min(9, 6k−14)` cap, `hnoRigid ⟹ k ≥ 4`) |
| `python3 notes/scripts/w4/dominance.py --jac` | 57 s | ibid. (the rank table against `dim Gr(3,6) = 9`) |
| `python3 notes/scripts/w4/dominance.py --far` | 28 s | ibid. (the (T5) far block `3(k−3)`, attained) |
| `python3 notes/scripts/w4/dominance.py --validate` | 19 s | ibid. (three models for `V_bc`; two derivative routes; the secant test) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/dsat.py --index` | 114 s | ibid. *Step D9* **(DM-5)**: the C2 conjunct's index set pinned — 350 `(a,{b,c})` triples enumerated, `dim span{C_ax} = 2` at 350/350 whatever the degree, `deg ≥ 3` forced-bad 172/180 with **0** Grassmann exceptions and `dim mot(H/bc) > dim mot(G′)` at 180/180 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/dsat.py --gate` | 178 s | ibid. *Steps D10–D11* **(DM-6)/(DM-7)/(DM-8)**: `dim V_bc = dim mot(G−a) − dim mot(G)` at **255/255** degree-2 indices, 0 violations, the welded space computed independently; the UNSAT gate fires at **54/255**, all with both meets nonzero; census `def₃` gap 3↦201, 4↦54 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/dsat.py --sim` | 88 s | ibid. *Step D12* **(DM-9)**: simultaneous escape witnesses at all 5 class habitats (8/8, 16/16, 11/11, 11/11, 15/15) and UNSAT-proved at both (K-res) habitats; the class-vs-(K-res) split **asserted** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/dsat.py --gen` | 172 s | ibid. *Step D13* **(DM-10)**: 22/85 degree-2 indices with `rank Q\|_{V_bc} = 2` at the max over **6** seeds (θ(3,4,5) 6/8), 6 of them by the `k = 3` theorem — the ordered chain Gram's **shape** asserted, not merely its rank |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/dsat.py --validate` | 74 s | ibid. seven machinery checks: two independent `V_bc` call paths, two independent `α(a)` constructions, a brute-force intersection cross-check, both (PC-Z) spaces totally isotropic, conjunct 4 at 85/85 indices, a **constructed** collinear adversarial witness with its pinned counter-fact and negative control, and `dim V_bc = def₃(H) − def₃(H/bc)` at 85/85 |
| `python3 notes/scripts/w4/outer.py --geom` | 26 s | workbook §(K-Λ) *Step 3a* ((Λ0g); the constructed `g₁₄ = 0` chart point at all 4 habitats). **Its `lambda.omega_curves` line moved in slice S3** — the coded criterion now accepts the point and reports spans `(2,2)` instead of raising |
| `python3 notes/scripts/w4/outer.py --habitat` | 45 s | ibid. (the named inventory, 48 triples) |
| `python3 notes/scripts/w4/outer.py --sweep` | 18 s | ibid. (1357 class shapes, 4280 pairs; the (Λ0i) coverage split) |
| `python3 notes/scripts/w4/outer.py --tangent` | 45 s | ibid. (`d g₁₄ ≠ 0` on the chart tangent space, 684/684) |
| `python3 notes/scripts/w4/outer.py --patterns` | 299 s | ibid. (the coverage boundary: 4 of 8 companion hub patterns realized) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigma.py --transport` | 87 s | workbook §(K-σ) *Step σ4* ((σ1)–(σ6); the 6-dim span; the route-σ witness and its pullback) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigma.py --adv` | 87 s | ibid. (the α/β perp generators, `C(M) ∦ C(bc)`, the `predA` census, pullback legality, the `W19` (K-res) leg) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigma.py --nondeg` | 43 s | ibid. (all four `IsNondegPencilRealization` conjuncts at `σu` and at the witness; the chart point equations) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigma.py --fixed` | 1 s | ibid. *Step σ6* (σ-fixed configurations are degenerate: deficit 1 at 6/6 on `C₆`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigma.py --hunt` | 135 s | ibid. *Step σ4b* (obligation 1: H0–H5 — the conjunct arithmetic, the random leg, the constructed dual-conjunct failure, the steering, and (σ7)). **Runs on three pools of its own, disjoint from the pinned 47** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --fixed` | 2 s | workbook §(K-clos) *Steps Z2/Z3* ((AC-2) the ℚ-vs-ℚ(i) control and the grid conjugacy law; (AC-3) a nondegenerate σ-fixed configuration at the Tay target; **(AC-9)** its four coincident hinge lines, one per hub) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --sweep` | 19 s | ibid. *Step Z4* ((AC-4): `rank = rank₊ + rank₋` at all 64 `ds-K4` colourings; balance, forests, both blocks at `3\|V\|−3`) + **(AC-9)**: the composite guard accepts **0 of 64**, asserted |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --shapes` | 7 s | ibid. *Step Z6* ((AC-6), the 13-shape table — all colourings, ≤ 8 alternation chains) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --flanks` | 15 s | ibid. ((AC-6) at the 8 §(K-flank) flank shapes). **Its `hit` column saturates at the probe cap 6 and is NOT a fraction of `pass`; the load-bearing column is `best`** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --pool` | 21 s | ibid. **THE ONLY PLACE AN AGGREGATE MAY BE READ FROM** — the pinned 21-shape pool (`--shapes` ∪ `--flanks`) in three disjoint groups (tight 15/15, rigid-not-count-tight 1/1, not-rigid 2/5, overall 18/21) plus the habitat attribution of every miss |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --parity` | 1 s | ibid. ((AC-6)'s mechanism: no admissible colouring ⟺ a bare **odd** cycle component; `C3…C14` → exactly `[3,5,7,9,11,13]`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --collapse` | 1 s | ibid. *Step Z5* ((AC-5): at a σ-fixed seed route σ's criterion and route A's coincide **as subspaces**, 32/32) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --char2` | 1 s | ibid. *Step Z8* ((AC-8) the double plane and the non-splitting) + the char-`p` **proxy** table for (AC-7) consequence 3 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/closure.py --validate` | 43 s | ibid. (all eight legs; byte-identical under two `PYTHONHASHSEED` values) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --mech` | 1 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G2* ((GR-2): `ds-K4`'s 20 balanced-forest colourings / 8 below target, every one a mono hub / the 12 filter-passers = the pinned `--sweep`'s 12) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --spline` | 21 s | ibid. *Step G1* ((GR-1): the direction-network/spline rank identity, exact 688/688 through two independent matrices) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --counts` | 6 s | ibid. *Steps G3/G4* ((GR-3)/(GR-4): generic `dim Z` = max of the two count families at 688/688; the 10 component-index-label overshoots; filter-passing 62/62 at generic `dim Z = 0`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --census` | 86 s | ibid. *Step G5* (907/907 — 877 exhaustive `K4` + 6 `\|V°\|≤5` + 21 `\|V°\|=6` + 3 thetas incl. θ(2,5,5); first-hit histogram 835/60/9/2/1; every miss retried at random ruling parameters) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --chart` | 6 s | ibid. *Step G6* ((GR-5): selector correctness + chart-point/normal proportionality + the rank rebuilt from the chart output = Tay target, 5/5 shapes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/grid.py --validate` | ~2 min | ibid. (all five legs; census section byte-identical across runs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/mech.py --flex` | ~4 min | workbook §(K-mech) (MX-6) (6v11e: `dim V_bc = 2`, `dim F = 1`, the flex's hub support `{2,5}`, every ledger containment, 4 supports × 2 guarded seeds; controls `dim F = 0`; (MX-1) asserted per seed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/mech.py --wide` | ~5 min | ibid. (MX-7) (the 9-row prediction table: 5 rescue rows each with a full (W1)–(W4) witness, 4 stuck controls) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/mech.py --inc` | ~4 min | ibid. (MX-3)/(MX-4)/(MX-5) (cluster bound vs measured `dim(Ω ∩ α(pole))` at 3 anomaly shapes + 4 controls; bounds 2/2/3 met with equality, controls ≤ 1; per-load realizability + through-the-pole asserts) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/mech.py --sigma` | ~3 min | ibid. (MX-8) (`V′_bc = σ(V_bc)` as spans; the branch swap to `α(pole π)`; the ℓ1 vs ℓ≥2 starred-chord dichotomy) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/mech.py --sweep` | ~10 min | ibid. (MX-9) (the `\|V°\| ≤ 6` predictor pass, 21 sampled class shapes, 2 disclosed cost-cap skips; asserts no mechanism-fired-yet-pitched row). **Exceeds the 600 s foreground budget — run backgrounded or in its own window** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/shrink.py --census` | 106 s | workbook §(K-ann) *Step A11* ((ANH-10): 26/26 guarded `k = 4` class seeds `dim S_pen = 1` + full support, 58/58 length-5-branch sites `τ_β ≠ 0`, reduced-rebuild cross-check both ways, off-class control finds its drop) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/shrink.py --bad` | 92 s | ibid. *Step A12* ((ANH-11)/(ANH-12): 9/9 exact rational bad-locus witnesses, 9/9 guard-accepted, 8/9 target-rank hard-stratum; the six (ANH-R1)-exact witnesses with `supp` 11 → 6; every stress verified equation-by-equation AND against the independent solve) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/shrink.py --comb` | 12 s | ibid. ((ANH-12)'s combinatorial availability: 4296 triples, 3812 (+8 trivial) with a length-5 branch — matches *Step A9* — 6-cycle form available at 2066/3812; explicitly NOT a success rate) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/shrink.py --validate` | 7 s | ibid. (machinery: contraction bookkeeping vs `annih.contracted_edges`, the trivial θ(3,4,5) case, *Step A4* `--supp` reproduction at 2 habitats, the exact plane-solver, the special-linear-complex fact, the cycle finder). **All four modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --stress` | 30 s | workbook §(K-ann) *Step A1* ((ANH-1): the annihilator is the self-stress space of the contracted `H/P`; `dim = k−3`; `H/P` rigid at the placement and combinatorially; 18 seeds over 9 habitats, `k = 3..6`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --rate` | 20 s | ibid. *Steps A2/A3/A5* ((ANH-2) the reciprocity identity at 276 far-chart directions × 828 motions, against an independent implicit differentiation; (ANH-3) the one-pairing form at 192 single-vertex moves; (ANH-5) **as a subspace identity**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --supp` | 81 s | ibid. *Step A4*, realized side ((ANH-4): `C_pen ⊆ C_gen` at 16 seeds with equality at all, full support at 14/14 class seeds; the far block of `rank dλ` reproducing (D2)'s `3(k−3)`; the off-class control's proper 5-cycle) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --recipe` | 37 s | ibid. *Step A7* ((ANH-7): `κ_β` 1-dimensional, `τ_β ∝ κ_β`, the one-bracket criterion correct at **56/56** sites; `dim U_y` reported 32 / 24) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --census` | 23 s | ibid. *Steps A4/A6/A9* ((ANH-4)'s two corollaries, the *Shared dictionary*'s **(SD-6)** and its past-length-6 stress test, and the 4296-triple coverage 3820/4296 = 89 %) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/annih.py --validate` | 8 s | ibid. (the machinery: the Hodge dictionary, `λ ⊥ π_P(Z)`, `λ ∈ row(N)`, transmissibility off `P`, `V_bc` reconstructed — 4 habitats). **All six modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerline.py --comb` | 14 s | workbook §(K-out) *Step O2* ((OC-2): the ambient-generic availability map over POOL-C — 4296 (split, companion) pairs, `(μ, dim R, A) = (1,5,0)` on both sides). **Ambient-generic; it does NOT discharge (OUT)** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerline.py --pool` | 358 s | ibid. *Steps O1/O4/O5* ((OC-1) the welded model at 46 frames; (OC-5) the POOL-G distribution 322/17/17/1 and (OUT)'s conclusion at 356/356; **(OC-7)** the sampler defect; **(OC-9)** the FIELD half of the guard's adversarial test — the guard rejects 58/357 and strictly contains the two-end diagnostic's 39). **Quote its rates over the 318 coincidence-free frames or the 299 the guard accepts, never the raw 357** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerline.py --shapes` | 322 s | ibid. *Step O7* ((OC-6): POOL-S, 41 shapes / 90 splits / **270 frames, disjoint from POOL-G** — 270/270, no silent pair). **Never aggregate with POOL-G** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerline.py --build` | 10 s | ibid. *Steps O3/O6* ((OC-3) `dim(R ∩ L) = 1` on-chart; (OC-4) the constructed (OUT)-silent nondegenerate point at all 4 habitats, 3 coincidence-free). **All four modes byte-identical under two `PYTHONHASHSEED` values; `--pool` and `--shapes` do not fit one 600 s budget together** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerwide.py --wide` | 122 s | workbook §(K-out) *Step O9* ((OC-10)'s corroboration: POOL-CW, 5226/5226 pairs with the proof's steps asserted per pair) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerwide.py --adv` | 0.2 s | ibid. *Step O9* ((OC-10)'s minimality: POOL-A, 8 adversarial non-class graphs, all four hypotheses load-bearing) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerwide.py --wrench` | 87 s | ibid. *Steps O10/O11* ((OC-11)/(OC-12)/(OC-13)/(OC-15) per end over POOL-W, 146/146 ends, 38/38 degree-3 ends) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/outerwide.py --slide` | 75 s | ibid. *Step O11* ((OC-14): POOL-SL, the hub slide onto `C₀` — 38/38 nondegenerate target-rank points, 34 guard-accepted). **All four modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --types` | 62 s | workbook §(K-ann) *Step A14* ((ANH-13)(ii): the local-type census) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --reduce` | 80 s | ibid. *Step A14* ((ANH-13)(ii) against the full solve) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --size` | 12 s | ibid. *Steps A14/A15* ((ANH-13)(i)/(iii) the size law; (ANH-14)(b) the 1904-site bare-cycle census) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --frame` | 63 s | ibid. *Step A15* ((ANH-14)(a)/(b) at the census sites) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --witness` | 81 s | ibid. *Step A16* ((ANH-15)(c): all 9 (ANH-12) witnesses inside `{C = 0}`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/anhr1.py --validate` | 1 s | ibid. (the machinery). **All six modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridwit.py --formula` | 11 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G8* ((GR-7) 1376/1376; (GR-8) max == max((a),(b),(c)) at all 688 pool blocks) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridwit.py --treetriple` | ~5 min | ibid. *Steps G10/G11* ((GR-9)/(GR-10): 907/907 both-block certificates, first-certified histogram 859/44/2/1/1, target rank asserted per certified shape) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridwit.py --wide` | ~3.5 min | ibid. *Step G9* (cheap kill (ii): 185/4200 overshoots, every one exact against the (GR-8) max, 0 unexplained) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridwit.py --validate` | ~8.5 min | ibid. (all three legs). **Exceeds the 600 s foreground budget — run the legs separately** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/packmm.py --restate` | 2 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G14* ((GR-12): 212/212 balanced pool blocks, both witness directions cross-validated at 158) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/packmm.py --hard` | 10 s | ibid. *Step G15* ((GR-13): 6/6 Γ-chain equivalences; exhaustive `max g = 0` over all 2^18 / 2^15 subsets at `C(K4)`/`C(C5)`; `dim Z = 0` at labels + draws) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/packmm.py --sep` | 118 s | ibid. *Step G16* (exhaustive colouring sweep, 903 shapes: 16600/17772 certified, 1702 counting-visible + **18 separators**, no (GR-10) miss; fast/slow agreement at 532 blocks) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/packmm.py --exemplar` | 1 s | ibid. *Step G16* (the pinned separator: `dim Z = 0` proven at 3 exact points; the 3^11 polychromatic exhaust, DFS-free) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/packmm.py --validate` | ~2 min | ibid. (all four modes). **All modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/framedom.py --rulings` | 2 s | workbook §(K-frame) *Steps FR1/FR2* ((FR-2) + (FR-3) measured: ranks, det law at 20 draws, vanishing controls) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/framedom.py --pattern` | 13 s | ibid. *Step FR4* ((FR-5) availability: 1904/1904 sites, census pin = (ANH-13)'s 1904, 0 caps, 0 hypothesis failures) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/framedom.py --transport` | 25 s | ibid. *Steps FR3/FR4* ((FR-4)/(FR-5): 30/30 exact end-to-end certificates with negative controls) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/framedom.py --outer` | 5 s | ibid. *Step FR5* ((FR-6) at θ(3,4,5): the 8-colouring table, 4/8 on-stratum, strict package 0/8, 16/16 criterion equivalences) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/framedom.py --validate` | 2 s | ibid. (machinery + the cross-language pin 4608). **All five modes byte-identical under two `PYTHONHASHSEED` values** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --frame` | 12 s | workbook §(K-frame) continuation (direction PEX) *Step FR8* ((FR-9): the frame's normal form, every clause asserted per site, 1904/1904 pool sites) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --recipe` | 12 s | ibid. *Step FR10* ((FR-11): the recipe's colouring built and verified, 1904/1904 pool sites, first variant every time) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --strat` | 3 s | ibid. *Steps FR7/FR9/FR11* ((FR-8): the complete bare-cycle stratum enumerated — 22 iso classes / 76 sites / 1976 labelled, all pattern-available; (FR-9) reconfirmed at 1976/1976 stratum sites; (FR-12): 0 collisions over every colouring of every site — (FR-R1) PROVEN) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --recon` | 15 s | ibid. *Step FR7* ((FR-14): the pool and complete-stratum censuses reconciled by isomorphism class, 0 missing, 14/22 swept; the §(K-ann) *Step A14* `c′ ≤ 1` cells re-derived at the class level) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --kill` | 12 s | ibid. *Step FR9* (the one place a refutation could have lived: a constructed odd-`Λ`-cycle graph, 0/1024 legal colourings, vs. 4/4096 on the even-cycle control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/patexist.py --validate` | 12 s | ibid. *Step FR9* ((FR-10)(i)/(ii): the component law and the `Λ`-proper-2-colouring equivalence, 8728 (split, colouring) pairs). **All six modes byte-identical under two `PYTHONHASHSEED` values**. **No Macaulay2 leaf was opened** — `m2/patexist.m2` was reserved and returned unused |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --branch` | 130 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction TCOL) *Step G19* ((GR-16): the branch-level reduction, 57 840 colouring-blocks, identity exact at 115 680/115 680 through two structurally different matrices) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --runs` | 24 s | ibid. *Step G20* ((GR-17): the circuit run law over 1 158 344 (circuit, colouring) instances; binding profiles all at `Σ(ℓ−1) = 4`; constructed `(2,2,3)` carrier + control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --pack` | 98 s | ibid. *Step G21* ((GR-18): Nash-Williams exhaustive at 907/907 shapes; every certificate a 6-tree decomposition of `Ĝ`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --hier` | 98 s | ibid. *Step G22* ((GR-19): collapse order 4 at 18/18 habitat separators; the exemplar's `r = 3` search exhausted, `r = 4` value-independent over 840 tuples) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --wide` | 159 s | ibid. the cheap kill on 11 unswept hub-graph families: 7653/7653 shapes carry a good colouring, no flank |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gridcol.py --validate` | 509 s | ibid. (all five modes). **All six modes byte-identical under two `PYTHONHASHSEED` values**. **No Macaulay2 leaf was opened** — `m2/gridcol.m2` was reserved and returned unused |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --law` | 161 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction CFLANK) *Step G24/G25* ((GR-21)/(GR-22) at 907 census + 4920 constructed `D = 0` pool shapes; (GR-25) equivalence at 16 270/16 270 pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --adv` | 4 s | ibid. *Step G26* ((GR-23) the repair, 222/222; the F13 constructed all-length-2 `K4` witness + pinned counter-fact + `K4(3,3,3,3,3,3)` control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --cubic` | 155 s | ibid. *Step G27/G28* (the `Λ = ∅` hunt: 4920 shapes, 284 512 admissible colourings, (GR-24) hypothesis asserted 4920/4920) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --lam` | 9 s | ibid. (the `Λ ≠ ∅` hunt at `n_hub ≤ 4`: 1294 shapes, all length tuples; (GR-25) with `Λ` included) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --lam6` | 1288 s | ibid. **OVER THE 600 s CEILING (F15)** — `n_hub = 6` at `\|Λ\| ≤ 1`: 39 448 shapes, 34 850 with `Λ ≠ ∅`; started backgrounded first and collected before the turn ends, never waited on |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --dens` | 93 s | ibid. *Step G26* (the kill density: 2570 shapes / 2847 binding circuits, median kill 0.0667, max 1/7 against the proven 1/4 cap) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --tight` | 3 s | ibid. *Step G27* (the 14 named targets, up to 18 hubs / 51 vertices, incl. the ladder `CL8` and the truncated prism carried only by (GR-24)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cflank.py --validate` | 384 s | ibid. (all modes but `--lam6`). **Every figure identical under `PYTHONHASHSEED` 0 and 999; the only differing bytes are the two printed elapsed-time annotations (`cflank.py:726`, `:914`), which are wall-clock and inherently non-deterministic** — a re-runner should expect a non-empty byte diff there and nowhere else. **No Macaulay2 leaf was opened** — `m2/cflank.m2` was reserved and returned unused |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --probe` | ~345 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GCAP) *Step G30* (the 45-shape reproduction 572/1144/16 re-established as evidence; the 907-shape census probe: 955 hits, 675 at `Λ = ∅` — the *Step G23* `Λ`-clause correction; witness classification, 25 core-path profiles) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --law` | 136 s | ibid. *Steps G29/G31* ((GR-27): `g_formula` vs `subgraph_g` at 16 823 seeded pairs, 0 failures; (GR-28): 549 172 NC1-passing blocks of the `Λ = ∅` `D = 0` stratum, `max g ≤ 1`, `a = 0`; 35 minimal-witness profiles at `k ∈ {2,3}`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --cap` | 103 s | ibid. *Step G32* (the certificate-3 target at 4920 + 884 + 972 shapes, no MISS; 68 seeded `dim Z = 0` cross-checks) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --flip` | 137 s | ibid. *Step G32* (repair distance ≤ 2 at 23 950/23 950 binding colourings; the odd-pair flip 178/178 at the constructed `n = 6` item-(v) shapes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --adv` | 2 s | ibid. *Step G33* (323 constructions, no flank, worst binding rate 0.179; the F13 witness `θ(2,4,4)` + pinned counter-fact + `K4(3,3,3,3,3,3)` control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcap.py --validate` | ~15 min | ibid. all five modes in one process. **Exceeds the 600 s foreground budget (F15) — run the modes separately**; every individual mode above sits inside it. Every figure identical under `PYTHONHASHSEED` 0 and 999 except each mode's own printed wall-clock annotation (incl. `--adv`'s `[2s]`/`[1s]`). **No Macaulay2 leaf was opened** — `m2/gcap.m2` was reserved and returned unused |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunif.py --menu` | <1 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GUNIF) *Step G34* ((GR-29): the cost-0/cost-1 dart menu exhaustive over paths of ≤ 5 branches, lengths 2–5, all bits — 3 cost-0 canonical entries, 15 cost-1 canonical entries, ≤ 4 branches each; the 2-circuit kill) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunif.py --ledger` | <1 s | ibid. *Step G34* ((GR-29) corollary: every `n_hub ≤ 6` parameter tuple killed by a named clause — kill histogram 1385 improper-excess/1244 bridge/486 budget/341+288 cut/310 improper-balance/33 inner-cut/18 balance-pool/3 singleton; first survivors `[('singleton', 3)]` at `n_hub = 8`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunif.py --wit` | ~1 s | ibid. *Step G35* ((GR-30): (GR-28)(iv) REFUTED — four constructed habitat witnesses `n_hub = 8, 10, 12, 16`, `k = 3, 3, 4, 5`, exact `g(S) = 2, 2, 2, 3`; the (SD-6) and (K-cut-inner) controls both correctly REJECTED) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunif.py --repair` | ~1 s | ibid. *Step G36* ((GR-31): per-shape (GR-15) HOLDS at all four witnesses (exact `dim Z = 0`, both blocks, both matrices); flip distance 2/2/2/3 — *Step G32*'s measured ≤ 2-flip law false beyond the sweep, breaking at W5) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunif.py --validate` | ~2 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Byte-identical under `PYTHONHASHSEED` 0 and 999 (no differing bytes at all, incl. wall-clock annotations, at these runtimes). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexist.py --exh` | ~12 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GEXIST) *Step G38* ((GR-32): the capacity theorem — the trichotomy at 220 038 chunks of all 4920 pool shapes, the identity chain at 72 120 (colouring, chunk) pairs, whole-graph criticality, the F13/`θ(2,4,4)` anti-flank corollary) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexist.py --charge` | ~9 s | ibid. *Steps G39–G40* ((GR-33): 509 binding (chunk, block) instances all `save ≥ N − 2`; (GR-34): the union-bound REFUTED by CL6/CL8/CL10 (`E[#binding] = 0.20/1.55/3.23`, growing); the rung-minority rule closes all three at exact `dim Z = 0`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexist.py --repair` | ~3 s | ibid. *Step G41* ((GR-35)(iii): the weakness-guided repair realizes the four GUNIF witness distances 2/2/2/3 and *Step G32*'s ≤ 2 law at 120/120 pool binding colourings, weak sites only) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexist.py --adv` | ~5 s | ibid. *Step G41* (W5 priced first: `cap = 8`, cut value 7, `save_A = N = 4`; binding at a constant 43/200, fully good at 35/60; the hot-dart census over 199 pool shapes: 2 hubs at ≥ 2 hot darts, 0 fully hot) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexist.py --validate` | ~30 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Byte-identical under `PYTHONHASHSEED` 0 and 999 except each mode's own printed wall-clock annotation. **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gorient.py --hall` | ~4 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GORIENT) *Steps G43–G44* ((GR-36): the structural charge + path-forest bound at 338 364 (colouring, chunk) pairs, 10 190 AA-adjacent pairs; (GR-37): the (c,m) model round-tripped at 230 colourings, the matching obstruction `= [ℓ even]` at 5409 (matching, branch) pairs, the ladder-parity corollary; the good-PM measurement, 120/120 pool shapes, histogram 7/52/61) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gorient.py --kill` | ~42 s | ibid. *Step G45* ((GR-38): EXHAUSTIVE over all 4920 shapes / 284 512 admissible colourings — 0 crossing same-block binding pairs among 53 740 binding instances (binding is laminar); the slack identity + attachment lemma at 58 495 crossing low-defect pairs; the realized-hot census, 506 hubs at ≥ 2, 0 at 3) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gorient.py --hot` | ~17 s | ibid. *Step G46* ((GR-39): the capacity-tight structure theorem at 2400 chunks; the K4-saturation/digon/corner-set kills (4096 tuples enumerated); the hot-hub census upgraded to EXHAUSTIVE over all 4920 shapes — 32 at ≥ 2 hot darts, 0 fully hot (superseding (GR-35)(iv)'s 199-shape sample); 0 at every named large shape and the capped 10 984-completion digon-frame hunt) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gorient.py --adv` | ~3 s | ibid. *Step G43* (W5 priced first: `m_J = w45 = 0`, the (GR-36) bound charges it nothing, `cap = 8` invisible to the cap-7 census); the census-family correction (252 cap-7-hot vs 2721 binding-capable-hot exit darts, 0 vs 761 fully hot on a subsample); the good-PM measurement at the witnesses (W3M/W4/W5 good at `d = 2`; **W3 has none within `d ≤ 2`**, distance diagnostic 3/5/6) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gorient.py --validate` | ~66 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdev.py --charge` | ~6 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GDEV) *Step G48* ((GR-40): the corner charge asserted in both blocks at 333 282 (colouring, chunk) pairs on top of the (GR-36) bound; the supply case list; the W3M tightness pin and the W5 zero; the binding-capable family recount 815 → 573 under the corner condition) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdev.py --bound` | ~3 s | ibid. *Step G49* ((GR-41): coset membership + weight parity + `φ*` minimality at 373 admissible colourings, `2·dist ≥ wt(μ)` at 1924 (colouring, matching) pairs; the W3 stick layered — 12 parity-consistent of 1608 maps, all balance-killed — and fully-good at `d = 3`; the 131-shape pool layer split with `d_fg = d_adm` at 131/131) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdev.py --adv` | ~5 s | ibid. *Step G50* ((GR-42): the habitat lemma with its F13 prism must-reject witness + 27/27 pool sufficiency control; NK(2)/NK(6)/NK(8)/NK(10) certified habitat, `φ ≥ m` by the pentagon packing, fully-good rank-certified per member — the bounded-deviation form REFUTED) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdev.py --hunt` | ~24 s | ibid. *Step G51* (the (b)-armed control: 40 000 frames, 3526 habitat-gated, 600 armed under BOTH charges and exactly colouring-scanned — no realized-binding fully-hot hub; caps disclosed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdev.py --validate` | ~40 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Byte-identical under `PYTHONHASHSEED` 0 and 999, incl. the wall-clock annotations at these runtimes. **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gadm.py --nk` | ~15 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GADM) *Steps G54–G55* ((GR-43) audited per witness; `d = m` witnesses constructed at every NK member against ONE explicitly-constructed matching each; DP-exact minima over the cycle-syndrome space at NK(2)/NK(6)/NK(8); fully-good RANK-certified at the optimum at all four members — outcome 3 with the (a′) law surviving) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gadm.py --free` | ~4 s | ibid. *Step G55* (the (a′) optimal-class census: W3/CL5/CL6/NK(2) exhaustive, W5 rank-light, 108-shape fresh pool subsample all at `d_fg = d_adm`; per-μ fully-good availability — 107/108 all-μ-good, W3 at 27/34 — and the failing-optima binding profile, all at defect exactly 2) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gadm.py --balance` | ~5 s | ibid. *Steps G53/G56* (the odd-branch cap `≤ 6` asserted; W3 layered EXACTLY — `d_par = 2`, `d_adm = d_fg = 3`, balance gap 1, the record correction; NKo(2)/NKo(6) odd-rich necklaces, gaps 0; 12 odd-6 pool shapes, gaps all 0) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gadm.py --adv` | ~1 s | ibid. *Step G57*'s controls (DP == `min_dev` at NK(2) over all 8 matchings; `mu_in_phi` == `in_coset` at 2000 vectors; doctored-pentagon and non-matching-anchor must-rejects; the W3 balance gap and NK(2) shift excess must-detects; the d_fg cap discriminator — an exhausted cap never prints as infinity) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gadm.py --validate` | ~25 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Coordinator-reproduced at landing: `PYTHONHASHSEED` 0 and 999 both exit 0, outputs differing in exactly one wall-clock `[Ns]` line (`[5s]` vs `[6s]`). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpsa.py --sdr` | ~3 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GPSA) *Step G58* ((GR-44) certified at 415 (shape, matching) pairs: the min-weight M-avoiding representative exists at every pair, the SDR builds under a live max-degree-2 assert, the deviated map is parity-consistent at exactly `wt(x)` deviations, and DP-exact `d_par(M) = w_M` — gap histogram `{0: 415}`, the equality's machine witness; constructive n = 30 demos at NK(6)/NKo(6)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpsa.py --balance` | ~5 s | ibid. *Steps G59–G60* ((GR-45) machine-verified at 264 legal moves — parity preservation, the `c'`-law, the two-end flip formula, T1/T2 corollaries mod swap; EXHAUSTIVE full-`3^n` censuses at 96 shapes — entry 5 holds per shape with `admissible()` ground truth at 3800 configs, the descent lemma's inward form 0 failures, all 132 stuck configs rescued by one {T1, T2} move, 638/1655 μ-classes balance-free) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpsa.py --odd` | ~3 s | ibid. *Step G61* (commissioned stress constructions: NKo2v exhaustive — gap 0, full-cube patterns, 16/16 stuck rescued; NKp(6)/NK55(6)/NKo(6) balanced witnesses at `d_par + 0`; δ-spectra reach `\|δ\| = 4`, refuting the census's internal `\|δ\| ≤ 2` reading — only the structural ≤ 6 is proven) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpsa.py --adv` | ~1 s | ibid. controls (doctored SDR must-reject with the undoctored negative control; illegal-move must-reject with the single-hub pinned counter-fact — a lone hub can never move `μ` by a cut; W3's (12, 0) layering must-detect; the E1 clause-(v) discriminator — the same impossible predicate reports a CAP under a capped search and genuine `∞` at full enumeration, mock disclosed as synthetic; `mu_in_phi == in_coset` at 200 vectors) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpsa.py --validate` | ~10 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Coordinator-reproduced at landing: `PYTHONHASHSEED` 0 and 999 both exit 0, **byte-identical including the wall-clock lines**. Rank-free by design (`fully_good_rank` never called — entry 5 is a pure `(G°, ℓ)` statement). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdesc.py --stuck` | ~5 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GDESC) *Steps G63–G65* ((GR-46) one-move transitivity certified at 769 random parity-map pairs over 99 censused shapes plus an n = 30 NKp(6) demo — legality guards, target sum asserted a cut, arrival at `m′`, the `c' = c + χ` law; (GR-47)'s normal form round-tripped at ALL 6220 censused parity-consistent maps, pattern formula asserted per odd branch; the 148 stuck configs reproduced with blocking profiles (`(1,1)`×116, `(1,1,1)`×16, `(1,2)`×16, all at `\|δ\| = 2`); the commissioned n = 30 hunt — 110 stuck configs at NKp(6), 4 at NK55(6), budgets and caps printed, **a CAPPED sample, not a census**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdesc.py --cases` | ~3 s | ibid. *Step G65* (the escape catalogue's own asserts: which of K1/K2/K3 fires per stuck config — 148/148 fire K1, the 16 `(1,2)` configs also fire K3 — each constructed move applied and its `\|δ\|` reduction recomputed from the applied move, best-reduction histogram `(2, 0): 148`; (GR-48)(iii)'s doubly-blocked kill asserted by `t2_illegal_at_double` at every doubly-blocked majority branch, and the two n = 30 witnesses' exhaustive 0-reducer {T1, T2} scans) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdesc.py --opt` | ~3 s | ibid. *Step G66* ((b′)'s named unmeasured half: `\|δ\|` at parity-OPTIMAL maps, exact off the full `3^n` censuses over all matchings — `{0: 92, 2: 2}` at 94 odd-carrying shapes; exact per-shape `d_par`/`d_adm`/gap `{0: 92, 1: 2}`, 0 violations of the `gap ≤ min-\|δ\|-at-optimum` reading, any gap > 2 asserting a HEADLINE failure; W3 pinned at `(2, 3, 1, 2)` and NKo2v at `(2, 2, 0, 0)`, layers cross-checked against `min_dev`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdesc.py --adv` | ~1 s | ibid. controls (four F13 pairs, each must-reject/-fire with its negative control: a doctored legal-but-non-reducing "escape" REJECTED by `verify_escape` while the true rescue passes; the local-demotion discriminator FIRES on a T1-only restricted scan of a real stuck config — synthetic restriction, disclosed — and not on the full scan; a doctored transit move set with a non-cut target sum REJECTED; the E1 clause-(v) discriminator — the same impossible predicate reports a CAP under a capped search and genuine `∞` at full enumeration, mock disclosed as synthetic, 984-balanced negative control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gdesc.py --validate` | ~10 s | ibid. all four modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Coordinator-reproduced at landing: `PYTHONHASHSEED` 0 and 999 both exit 0, **byte-identical**. Rank-free by design (`gexist.fully_good_rank` never imported or called — the target is entry 5, a pure `(G°, ℓ)` statement). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --zform` | ~8 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GBAL) *Step G68* ((GR-49) the z-form bijection: every `(m, c)` of the FULL `3^n` census at both potentials mapped to an admissible dart-colouring `z` and back — 4923 shapes / 425 762 configurations, `pattern = z\|_O` asserted at every one; the FULL `2^M` admissible-`z` cube enumerated and matched set-for-set at 136 shapes, closing surjectivity; the (GR-45) legality test re-derived in z-coordinates over ALL `2^M` flip sets at 7 shapes — 284 704 (admissible `z`, flip set) pairs, the `\|F\| = 1` case asserted equal to the free-T1 condition at 5016 of them) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --oracle` | ~4 s | ibid. *Steps G69–G70* ((GR-50) the polynomial orientation oracle asserted EQUAL to the exhaustive `2^M` `z`-cube decision at all 4920 pool habitat shapes, 0 disagreements, every shape balanced; (GR-51) the two-sided Hall criterion and its local weight form asserted equal to orientation feasibility at 7248 (shape, balanced pattern) pairs, ALL `2^n` hub sets scanned per pair) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --two` | ~7 s | ibid. *Step G72*'s route-note-(b) correction (the `2k = 2` stratum, 2722 shapes: `onto ⟺ not parallel` asserted shape by shape, 2707 onto / 15 not, all 15 parallel; `{γ₁, γ₂}` a 2-edge cut at a *different* 5 of the 2722, exhibiting the non-coincidence; habitat vacuity — 0 parallel odd pairs at `n ≥ 4` and 0 two-odd-branch 2-edge cuts over 2402 habitat/named shapes; (GR-52)'s hypothesis holds VACUOUSLY at `2k = 2`, 0 monochromatic-pair hubs over 5444 (shape, pattern) pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --split` | ~3 s | ibid. *Step G71* ((GR-52)'s parity-contradiction hypothesis exercised at every shape of this mode and `--thm`; (GR-53)'s exhaustion over ALL maximal constraint structures — 1 / 44 / 4837 at `2k = 2/4/6`, a good balanced split asserted at every one; the bar's tightness — a `2k = 4` structure with NO zero-monochromatic balanced split — exhibited under `--adv` (5)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --thm` | ~22 s | ibid. *Step G72* ((GR-54) the balance theorem end to end — split → orientation → certificate → ground truth — run at all 4920 pool habitat shapes, at W3M/W3/W4/W5/NKo2v, at NK/NKo/NKp/NK55 EXACTLY at `n = 30, 40, 50, 60` (no cap), and at 1680 seeded random cubic bridgeless shapes with NO habitat gate (857 with odd branches deliberately concentrated); every certificate re-verified through `cm_solve`/`odd_balance` and **accepted by `cflank.admissible`**, the (GR-37)(i) ground truth) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --adv` | ~1 s | ibid. six F13 controls, each must-reject/-fire with a negative control: doctored single-bit `z` flips (10/15 rejected, 5 legitimately accepted, `verify_balanced` asserted equal to independent ground truth at all 15); an all-odd-hub all-A pattern bound-infeasible per (GR-50); an infeasible degree-constrained instance certified by its violating hub set, not silently; the all-zero `z` at W3 inadmissible; the (GR-53) bar tight (a structure with no zero-monochromatic split exists); the E1 clause-(v) discriminator agreeing at theta(3,3,2) — a genuine `d_adm = ∞` test, never a cap |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gbal.py --validate` | ~43 s | ibid. all six modes in one process — **inside** the 600 s foreground budget, no F15 shape needed. Coordinator-reproduced at landing: `PYTHONHASHSEED` 0 and 999 both exit 0, **byte-identical modulo the `[Ns]` wall-clock annotations**. Rank-free by design (`gexist.fully_good_rank` never imported or called, no `d_fg` claim anywhere). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --law` | ~7 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GLAW) *Steps G74–G79* ((GR-56) the SPLIT identity `defect_A(S) − defect_B(S) = δ_S − σ_S` and (GR-32)(i)'s sum both asserted at every one of 803 264 (admissible colouring, chunk) pairs, W3M/W3 exhaustive over all `3^n` minority maps plus 91 seeded stratum shapes exhaustive per shape; the one-inequality criterion asserted equal to `gorient.fully_good_scan` at all 6434 admissible colourings; the whole-graph instance (`= the balance rider`) asserted at 9990 instances; full-goodness asserted a function of `m` alone at 3217 complementary `c`-pairs; the forest conjunct's 0-of-census non-bite reported as MEASURED, not proven) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --nf` | ~7 s | ibid. ((GR-55) the `(y, Z, φ)` deviation normal form asserted a bijection onto the distance-`d` parity-consistent maps at 1300 (matching, distance) cells over W3M/W3/48 seeded stratum shapes, both directions with injectivity; the `M`-avoiding coset space asserted affine of dimension `n/2 − 1` at 260 (shape, matching) pairs; the optimal-stratum product formula asserted equal to the enumerated stratum at the same 260 pairs; the layer triple asserted equal to the landed `gdev.min_dev`'s at 52 seeded stratum shapes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --exh` | ~33 s | ibid. ((GR-58)(i)–(ii) `d_fg = d_adm` asserted at EVERY one of the 4920 labelled `n_hub ≤ 6` habitat shapes, no subsample, no deviation cap — a HEADLINE assertion on `d_fg != d_adm`; layer-triple distribution and the 2409-shape non-fully-good-optimum count printed; (GR-59) the per-matching variant's violation count, gap histogram `{2: 1251, 4: 27}` and smallest witness (`n_hub = 4`) asserted and printed over all 24 638 (shape, matching) pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --sdr` | ~19 s | ibid. ((GR-57) the SDR-space component-product formula and the elementary-shift graph's `2^#cycles`-component count asserted at 565 (matching, representative) cells over W3M/W3/W4 plus 49 seeded stratum shapes; all 2459 elementary shifts asserted 2-hub, distance-preserving, and to move `μ` by the two-hub cut (hence cross-μ); the four-rung exchange-axis ladder `3787/6/162/965` computed over the WHOLE 4920-shape stratum) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --big` | ~8 s | ibid. ((GR-58)(iii)–(iv) off-pool exhaustive min-form at W3M/W3/W4/NKo2v/NK(2); rank-certified full-goodness at CL5/CL6/W5; the first ODD-CARRYING `n = 30` tests NKp(6)/NK55(6) — 40 sampled perfect matchings (a disclosed CAP), `d_par(M) = d_adm(M) = d_fg(M) = 6` at the achieving matching, rank-certified; the min over ALL perfect matchings at `n = 30` explicitly NOT claimed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --adv` | ~2 s | ibid. six F13 controls, each must-reject/-fire with a negative control: the (GR-55) verifier PASSES the honest triple and REJECTS a hub-reusing selection and a matching-meeting representative; the `\|δ_S − σ_S\|` term's load-bearing-ness (dropping it misclassifies 30/504 W3 colourings, a must-fire); the `M`-avoiding cycle system's non-degeneracy (dropping one equation raises the solution dimension, a must-fire); the E1 clause-(iv) discriminator (the smallest (GR-59) witness's per-matching triple `(0,0,2)` vs. min-form triple `(0,0,0)`, kept apart); the E1 clause-(v) discriminator (a capped search reports NOT-FOUND-WITHIN-CAP, never `∞`; a synthetic unsatisfiable predicate has 0 solutions at FULL `3^10` enumeration) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glaw.py --validate` | ~81 s | ibid. all six modes in one process — **inside** the 600 s foreground budget. Coordinator-reproduced at landing: `PYTHONHASHSEED` 0 and 999 both exit 0, **byte-identical**. Rank enters only through `gexist.fully_good_rank` (README §4 convention 2), every `d_fg` figure labelled exact-combinatorial or rank-certified. **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ocon.py --validate` | ~0.3 s | workbook §(K-out) continuation (direction OCON) *Step O13* ((OC-20)'s perp identity `dim(A ∩ β) = dim A + 3 − 6 + dim(A^{⊥_B} ∩ β)` asserted at 200 random spans of POOL-OV, `(dim A, dim(A ∩ β))` histogram printed; the constructed shape-level bad case — `T^{⊥_B} ∩ β ≠ 0`, `dim(T ∩ β) = 2` — and 60 negative controls — `T^{⊥_B} ∩ β = 0 ⟹ dim(T ∩ β) = 1` — both asserted) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ocon.py --check` | ~17 s | ibid. *Steps O13–O16*, POOL-OC (4 habitats × seeds 200–201, 6 frames, 12 companion ends): (OC-17)'s ledger `(index(G), def(G′), corank(G′), s₀, dim R_a) = (0,0,1,0,1)` at 6/6; (OC-18)'s `H/X` rigid ⟹ `λᵢ ≠ 0` asserted per end, histogram `(6,True,0,False):11` / `(7,False,1,True):1`; (OC-20)/(OC-21) asserted at all 4 degree-3 ends, histogram `(2,1,0,False,True,False,True):4` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ocon.py --control` | ~4 s | ibid. *Steps O17–O19*, POOL-OZ: (OC-17)'s identity asserted at all 15 unfiltered θ(3,4,5) placements reaching target rank (15 in `Z`, 0 sampled off `Z`, boundary stated as one); the (OC-14) hub slide's **3 constructed** points at seeds 200–202, each `(rank, dim R_a) = (54,1)`, guard-accepted, coincidence-free, `L_b ⊆ R₁`, `dim Mot(H/X) = 7` (not rigid) — the adversarial witness that `Z ≠ ∅` alone does not give (OC-8) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ltwo.py --witness` | ~4 s | workbook §(K-Λ) continuation (direction LTWO) *Step Λ10* ((Λ7) the three two-hub-interior witnesses `LT21a`/`LT21b`/`LT26`: all 6 (witness, split) guarded chart points found on the FIRST draw from `random.Random(20260819)`, each at target rank on the hard stratum (`dim R_a = 1`), (Λ0d) holding and (Λ0g) asserted both ways, `g₁₄ ≠ 0`; class membership certified by `kslidecomb.shape_ok` + `saferes.treepack_deficiency = 0` at all three, and at the two `|V| = 21` witnesses additionally by the `2^{21}` partition oracle `kbare_common.exact_deficiency` — 0 proper subsets with `f = 0`, `max f` over proper `\|W\| ≥ 2` = `−1`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ltwo.py --floor` | ~1 s | ibid. *Step Λ9*/*Step Λ11* ((Λ6)'s size floor attained exhaustively at `t = 1`: all 60/60 length tuples on the wheel `W₄` are class shapes carrying a `j = 2` companion (20 per pattern, `|V| = 21`), all 15/15 on `W₅` carry a `j = 3` companion (`|V| = 26`)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ltwo.py --census` | ~41 s | ibid. *Step Λ11* (the uncapped pattern census over the exact `--patterns` family list at the exhaustive length bound `ℓ ≤ 5`: 7 of 8 hub patterns realized, `(1,1,0)`/`(0,1,1)`/`(1,0,1)` at 80 each on `V5e8`, only `(1,1,1)` absent; (Λ5) asserted at all 58 786 (shape, split, companion) triples, 0 failures; the `--patterns` cap reproduced exactly — `outer.shapes_from('V5e8', 5, E0, lmax=8, cap=400)` returns 400 shapes after 19 041 tuples, `capped = True`, every one at split index 0 of 8) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ltwo.py --validate` | ~18 s | ibid. *Step Λ8* ((Λ4) the branch calculus asserted against the tracked class oracle (`kslidecomb.shape_ok` + `nogood_subdiv.triangles`/`hcard_ok`) at 12 035/12 035 length tuples, 0 disagreements; the companion enumerator cross-checked against `outer.companions4`/`hub_pattern` at every eligible split of all three witnesses (10 splits total)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cirr.py --empty` | <1 s | workbook §(K-chart) (direction CIRR) *Step CH5* ((CH-5)(iv): `Γ_bad`'s Λ-triangle-plus-two-hub-neighbour non-hub placed **0/200**, the twin-plane REASON (`rank(n_{h1},n_{h2},n_x) = 1`) asserted at all 200 draws, not merely the symptom; two controls isolate each half of the obstruction — breaking the Λ-triangle restores placeability (187/200), demoting the non-hub while keeping the triangle also does (174/200)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cirr.py --guard` | <1 s | ibid. *Step CH6* ((CH-6)(i): two constructed legal pencil realizations sitting off `U_H` on which conjunct 3 REJECTS while the fourth conjunct stays green — the TRIANGLE case (`verify_pencil_witness` green, `star_span_ranks` 3 at every body) and, outside the landed Lean theorem's reach, the Λ-PATH case on a graph asserted to have NO two-hub triangle; (CH-8)'s chart-side contrast at 174/174) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cirr.py --fibre` | <1 s | ibid. *Step CH3* ((CH-3): `hcard` keeps `place_pencil_general`'s three-independent-hub-neighbour `None` branch unreachable, asserted at every hub of every sample; `U_H` holds at 188/188 and 189/189 accepted draws; the `π_q`-fibre-is-1-dimensional ⟺ `star_span_ranks = 3` equivalence asserted at 1508 (hub, sample) pairs, both sides witnessed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/cirr.py --all` | ~1 s | all three modes above, in one process |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --loc` | 274.7 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction YLOC) *Step G80* ((GR-61) the four (GR-56) chunk invariants re-expressed in (GR-49)'s `z`-coordinate, asserted equal to `glaw.chunk_inv` at 31 047 708 (admissible `z`, chunk) pairs over the whole 4924-shape inventory, no subsample; the `z`-side criterion asserted equal to `gorient.fully_good_scan` at all 433 938 admissible `z`; the `Z2(S) = ∅ ⟺ S = E(G°)` degeneracy; the 10-shape exceptional family where the localization's premise survives, classified by `(n_hub, #even branches)`; the shape-independent-cap failure of the proper-chunk family). **Coordinator-reproduced at landing**, foreground, exit 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --fibre` | ~36 s | ibid. *Step G81* ((GR-62) the REFUTATION of the pinned route's step 2 by witness: 217 468 balanced admissible `(pattern, in-degree)` fibres, of which 7982 SPLIT on full goodness at 1499/4924 shapes; balance itself constant on every fibre; the smallest split witness at `n_hub = 4`, rank-certified both ways through `gexist.fully_good_rank`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --par` | ~4 s | ibid. *Step G82* ((GR-63)(i) the coordinator's predicted obstruction tested and REFUTED as stated: `Σ_{v∈R} a_v = 2 e_H(R)` asserted at all 305 704 (shape, hub subset) pairs, a per-subset identity available at every `R`, so (GR-52) localizes for free and the chain breaks two links earlier) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --coll` | 359.0 s | ibid. *Step G83* ((GR-64) the collision bound: `z_mono(S) ≥ coll_M(S) − dist(m, M)` asserted at 209 432 030 (shape, admissible `z`, matching, proper chunk) instances (3 449 374 at equality); the per-chunk ceiling `≤ 2` **attained**; the packing bound's per-matching distribution and its `min_M = 0` at all 4924 shapes; the 1250-of-24 671 sound anchor-matching prune (incompleteness 7856); the exact, uncapped `d_adm` distribution; the E1(iv)/E2 detector at 0 shapes; the cap disclosed — `n_hub ≤ 6` plus W3M/W3/W4/NKo2v, W5 and the necklaces out of reach). **Coordinator-reproduced at landing**, foreground, exit 0, 5:59 wall |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --fit` | ~26 s | ibid. *Step G84* ((GR-65) the fit identity: `dist(m, M) = n − #{v : the two non-M darts at v agree}` asserted at 2 270 294 (shape, admissible `z`, matching) instances — `dist(m, M)` and `z_mono(S)` are the SAME statistic, read against two different selections) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --cert` | ~35 s | ibid. *Step G85* ((GR-66) GBAL's own certificate (`gbal.balance_oracle`) measured against (Y)'s two constraints at all 4924 shapes: its deviation distance exceeds `d_adm` at 3514/4924 and equals it at only 1410; it is fully good at 4273/4924; the four named-shape figures (W3M/W3/W4/NKo2v) printed individually) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --adv` | ~38 s | ibid. five F13 controls, each must-fire: a sign-flipped `δ` disagreeing with the oracle (27 647 disagreements); dropping `\|δ_S − σ_S\|` misclassifying 452/23 518 admissible colourings; the per-matching collision bound positive at 323 and vacuous at 1229 (shape, `M`) pairs; dropping disjointness exceeding the sound bound at 38 pairs and outright UNSOUND at 27; the best possible degree-only classifier's irreducible error, 26 of 252 at `n_hub = 8` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/yloc.py --fibre --par --fit --cert --adv` | 139.7 s | the five modes above run together in one process — **inside** the 600 s foreground budget (`--loc` and `--coll` each fit alone but not with the rest; `--validate`, all seven modes, does not fit at all, ~890 s). **Coordinator-reproduced at landing**, foreground, exit 0. Rank enters only through `gexist.fully_good_rank` (README §4 convention 2). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --anchor` | ~19 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction BALB) *Step G86* ((GR-67)(i) the M-anchored identity `dist(m, M) = #{v : the two non-M darts differ}` asserted at 2 188 534 (shape, matching, parity-consistent map, potential) quadruples over 24 661 (shape, matching) pairs, the whole `Λ = ∅`, `D = 0` pool; (GR-67)(ii) the parity law asserted at 1 094 267 (matching, map) pairs, doctored-constant control must fail; (GR-67)(iii) the changeover parity per `F`-cycle; Cor. 3 the cycle floor, tight at 11 266/24 661) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --flip` | ~28 s | ibid. *Step G87* ((GR-68) the general price formula asserted at 508 816 (configuration, legal flip set) pairs — every `2^M` subset filtered by legality at every configuration of every sampled shape and every matching; the single-path specialization at 4 419 364 (admissible `z`, F-path) pairs, 879 560 legal, cost histogram `{-2: 217 008, 0: 445 544, 2: 217 008}` bucketed by path length 1–9; the two free companions — whole-cycle legal at 11 636/122 170 pairs, `M`-branch legal at 167 692 instances, both costing 0) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --ceil` | ~24 s | ibid. *Step G88* ((GR-69) the imbalance ceiling asserted at all 408 688 `Λ = ∅`, `D = 0` stratum configurations and at every configuration of 534 seeded `n_hub = 8/10/12` habitat shapes (219/184/131); the V8 Wagner-graph boundary witness (`\|δ\| = 4` at 4/418 configurations, gated by both `cflank.cubic_habitat` and `gdev.habitat_by_lemma`, re-checked through `cm_solve`/`odd_balance`, all 230 balanced configurations accepted by `cflank.admissible`); the tightness ladder 0/2/2/4/4/6 at `n = 2/4/6/8/10/12`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --exh` | ~7 s | ibid. *Step G89* ((GR-70) the reduction to Clause A′; (b′) verified EXHAUSTIVELY on the whole stratum — 4780 shapes, 23 939 (shape, matching) pairs, shape gaps `{0: 4641, 1: 126, 2: 13}`, per-matching gaps `{0: 23 444, 2: 495}`; Clause A′'s T1 instance discharged at all 96 930 unbalanced parity-optimal configurations, worst per-pair minimum price `{0: 11 183, 2: 4393}`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --big` | ~19 s | ibid. *Step G90* ((GR-71) exact `3^n` censuses past the stratum — `n_hub = 8` (325 shapes, shape gaps `{0: 313, 1: 9, 2: 3}`, T1 instance stuck at 32/15 088), `n_hub = 10` (149 shapes, stuck at 120/16 502), `n_hub = 12` (62 shapes, stuck at 52/15 904) — refuting the landed T1-only clause from `n_hub = 8`; named shapes W3M/W3/NKo2v; cap-free `n = 30` per-matching certificates via `gadm.dp_pref` at NKo(6)/NKp(6)/NK55(6)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --adv` | ~14 s | ibid. *Step G91* six F13/adversarial controls: the parity law's doctored-constant control fails at 36/36; the path-legality criterion never over-accepts (55 186 rejections re-checked); the (b′) assert is live (a synthetic gap-4 verdict fires it); the `n = 30` level-split probe (`dp_walk`, a capped sample) finds no stuck configuration at level 0 in any of NKo(6)/NKp(6)/NK55(6); the `n_hub = 8` stuck-at-optimum audit — 48 configurations with no dart-free majority branch, every one repaired at price 0 by a mixed-pair move (structure `{(1,1,1): 32, (1,2,2): 16}`); (GR-53)'s tight `2k = 4` case (854 stratum shapes) still capped at `\|δ\| ≤ 2` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/balb.py --validate` | 105.2 s | all six modes above run together in one process — **inside** the 600 s foreground budget. **Coordinator-reproduced at landing**, foreground, exit 0: `PYTHONHASHSEED` 0 and 999 both exit 0, **byte-identical modulo the `[Ns]` wall-clock annotations**. Rank-free by design (`gexist.fully_good_rank` never imported or called, no `d_fg` claim anywhere). **No Macaulay2 leaf was opened** — none was expected |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zneq.py --factor` | 97 s | workbook §(K-out) continuation (direction ZNEQ) *Steps O19–O22* ((OC-23) `s₀ = corank R(H)` asserted at 32/32 POOL-ZF frames; (OC-25)'s corank identity and `Z`-membership equivalence asserted per frame; (OC-26)'s three `2×2` minors, their ℚ[t]-GCD (degree 0 at 32/32, no bad `t` in any extension of ℚ), and the disjunction asserted against it; POOL-ZQ's three CONSTRUCTED must-reject cases (A: identical badness with a pencil; B: one bad point; **C: this pass's own first closed form REFUTED** — `dimK = 3`, no pencil, yet identical badness) plus 60 negative controls, `random.Random(20260819)`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zneq.py --sweep` | 242 s | ibid. *Step O23* ((OC-27) POOL-ZN — 19 named class shapes plus 4 shapes/family of `outer.sweep_shapes()` at seed window 400–405 — **138/138** (shape, split) pairs (90 companion-bearing, 48 others) each carrying an exact-ℚ certified point of `Z`, no miss; caps disclosed: shape cap 4/family, seed window 6, stride 4, 142 of 190 non-companion splits and every shape past each family's fourth **not covered**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zneq.py --reject` | 76 s | ibid. *Step O24*(iv) ((OC-28)(iv) POOL-ZR — `P21` (§(K-flank) *F5(d)*'s window, `flanks.P21_SPECS`, seeds 101–140): 30/35 valid seeds at `σ = 0` (in `Z`), **5 at `σ = 1`** (off `Z`, the arc's only recorded class-adjacent `σ = 1` witness — `P21` fails `hnoRigid`, a (K-res) shape not a tight class member); (OC-23)/(OC-25)'s ledger asserted at every seed including the 5 rejecting ones) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zneq.py --transfer` | 106 s | ibid. *Step O24*(i)–(ii) ((OC-28)(i)/(ii) POOL-ZT — the 4 `lambda.habitat_specs` habitats × every eligible split × seeds 500–507 of the whole graph `G`: 30 target-rank `G`-chart points CONSTRUCTED, `pt(a)` slid onto `M` at one of 8 pinned rational parameters, all 30 guard-accepted for `G′` with `corank R(H)` unchanged and the landed point **in `Z`** — 30/30, 0 failures) |

All four re-run **byte-identical** at `PYTHONHASHSEED` 0 and 12345 (modulo
`--sweep`'s per-family `[Ns]` wall-clock progress marks). One driver added
(`w4/zneq.py`), nothing existing modified. **No Macaulay2 leaf was opened**
— none was expected (an exact-ℚ derivation, not a symbolic one).

| invocation | ~time | cited by |
|---|---|---|
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --pool` | 149 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction AGLU) *(no step; the pool count)* — the complete `n_hub = 8` habitat stratum counted exactly: 20 hub-multigraph classes (matching `gridcol.multigraphs` at `n = 2, 4, 6`: 1/2/6) × every excess profile, gated by (GR-25); **39 689** habitat shapes, 11 of the 20 classes carrying any |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --pin` | 120 s | ibid. *Steps G92–G93* ((GR-73)/(GR-74), colouring-free and exhaustive: crossing chunk pairs **92 / 2 675 / 82 201** at `n_hub = 4/6/8`; slack-0 pairs **7 / 285 / 9 263**; `deg_T = 1` hubs at slack 0, 0 of 82 201; at `n_hub = 8`, **44** J-free-intersection slack-0 pairs, all with profile `(8, 4, 4, 10, 1, 1, True)` and nothing else; (GR-76)(ii)/(iii) dart-count identities asserted at every slack-0 pair, `\|X\| ≤ 1` pairs split 5 327/1 942, every one `W = ∅`; the attachment lemma re-asserted through `gorient.attachment_check`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --kill8` | 233 s | ibid. *Step G94* ((GR-75), the exhaustive `n_hub = 8` kill-residual scan, no cap: **39 689** shapes, **39 097** live after the length filter (592 proven residual-free, not skipped), **9 617 854** admissible colourings visited, **1 424** realized crossing same-block binding candidate pairs, slack histogram `{0: 912, 1: 512}`, `defect(T)` histogram `{1: 512, 2: 912}` — residual **0**, AA-glue **0**, kill failures **0**, union binding 1 424/1 424) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --lam8 --slice 0/3` | 184 s | ibid. *Steps G96–G97* ((GR-77)/(GR-78), slice 1 of 3: 4 classes, 7 044 shapes, 1 687 924 admissible colourings, 526 144 binding (chunk, block) instances, nested 84 068 / **crossing 532**; the E1 control fires on 0/7 044 shapes, 1 384 952 fully-good colourings) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --lam8 --slice 1/3` | 200 s | ibid. slice 2 of 3: 4 classes, 9 709 shapes, 2 361 578 admissible colourings, 608 028 binding instances, nested 114 088 / **crossing 586**; E1 fires on 0/9 709, 1 996 304 fully-good colourings |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --lam8 --slice 2/3` | 279 s | ibid. slice 3 of 3: 3 classes, 22 936 shapes, 5 783 520 admissible colourings, 986 272 binding instances, nested 259 088 / **crossing 2 656**; E1 fires on 0/22 936, 5 162 048 fully-good colourings. **Slice sum (the exhaustive partition):** 39 689 shapes, 9 833 022 colourings, 2 120 444 binding instances, 457 244 nested, **3 774 crossing**, 8 543 304 fully-good colourings (86.9 %) — 0 g-flanks over the complete stratum |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --adv` | 145 s | ibid. the three falsification controls, because "0 instances" is worthless without a detector that fires: `K4` (`n_hub = 4`) — 60 crossing pairs, 3 slack-0, first witness `jfree(T) = 2` (the two thetas of `K4` sharing a 4-circuit); `n_hub = 8`, all 20 classes — 9 263 slack-0, 44 J-free (both detectors fire); (GR-30)'s **W3M** — 3 binding (chunk, block) instances found by this driver's own devices (the binding detector fires at `n_hub = 8` too) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/aglu.py --val` | 240 s | ibid. every fast device cross-certified against its canonical counterpart (the graph generator vs `gridcol.multigraphs`; the chunk enumerator vs `gcap.two_ec_subsets(kmin=1)`; the defect vs `gexist.defect_direct`; the admissibility vs `cflank.admissible`, set-equal at all 4 920 `n ≤ 6` pool shapes / 299 420 colourings + 60 seeded `n_hub = 8` shapes; the slack vs `gorient.pair_slack` at 48 675 instances; the (GR-36) bound vs `gorient.jdata` at 229 411 chunk sets; the (GR-76) six-row case table); item 7 reproduces (GR-38)'s own `n ≤ 6` headline **exactly** through this driver's own devices: **4 920 / 284 512 / 53 740 / 0** crossing. Run by the dispatch (not re-run at landing, per the F15/foreground-budget precedent — its item 7 is what licenses the `n_hub = 8` figures above) |

`--pool`/`--pin`/`--kill8`/`--lam8` (all three slices)/`--adv` re-run
**byte-identical** by the coordinator at landing (`PYTHONHASHSEED=0`,
foreground, exit 0, reproducing every figure above exactly); `--val` was run
once by the dispatch and not re-run (240 s, exit 0). One driver added
(`w4/aglu.py`), nothing existing modified. **No Macaulay2 leaf was opened**
— none was expected (exact-integer combinatorics, not a symbolic
derivation). Each mode pays a ~one-time `cubic_iso_classes(8)` enumeration
(memoized per process, ~120–150 s), which is why even the counting-only
`--pool` mode reads 149 s.
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --charge` | 5 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GTMPL) *Step G100* ((GR-81)(i)–(ii), the universal dart identity `bend = e − 2c + 1` and the 2-1 pattern asserted at **2 545 902** (colouring, branch) instances over **284 512** admissible colourings of **4 920** shapes — the complete `n_hub ≤ 6` stratum, reproducing (GR-38)'s own figures exactly, which is what licenses the rest; plus `Σe = 6`, `Σc = 3`, `Σ bend = M`, `#{A-maj hubs} = n_hub/2`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --frame` | 176 s | ibid. *Steps G98–G99* ((GR-79)/(GR-80): crossing chunk pairs **92 / 2 675 / 82 201** and slack-0 **7 / 285 / 9 263** at `n_hub = 4/6/8` — both reproducing `aglu --pin` — with **0 / 0 / 44** J-free intersections, all 44 on profile `(n_2, n_3, |T|, #cc) = (4, 4, 10, 2)` and nothing else, the corner ledger asserted at every such pair, and (GR-80)'s `n_hub = 8` kill asserted at all 44) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --tpl` | 0 s | ibid. *Step G101* ((GR-82)(ii): the three (GR-76)(iv) templates × `q_T ∈ {0,1,2}` — both charges FAIL at all nine cells, and a raw X-hub dart enumeration **with both charges switched off** returns **0** survivors, over **6/2/0**, **11/3/0**, **3/1/0** `(c,e)`-consistent type multisets, so the zeros are non-vacuous; 0 frames at `n_hub = 10, 12, 14`, **3 frames / 59 solutions** at 16 — the falsification control firing) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --min` | 0 s | ibid. ((GR-82): the whole aggregate system walked at every even `n_hub ≤ 40` — a **window**, not the bound, which is proven for all `n` — feasible list from `(16, 3)`, so **16 is the least feasible**, and all three `n_hub = 16` frames forced onto `(n_2, n_3, |X|, q_T, p) = (4, 8, 4, 0, 8)`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --wit` | 0 s | ibid. *Step G102* ((GR-83), the `n_hub = 16` **WITNESS**: `cflank.cubic_habitat` True plus three of `gridcol.class_shape`'s four conjuncts run directly (`5\|E\| = 270 = 6(\|V\|−1)`, `deficiency = 0`, `hcard_ok`, 0 two-hub triangles); `cflank.admissible` True; defect table `(T, S, S′, S∪S′) = (0, 2, 2, 4)` with the union **proper** (22 of 24 branches) hence **not binding** — the **(GR-38) kill FAILING**; slack identity `2+2 = 4+0+0`; all three charges TIGHT; `gridwit.subgraph_g` reproducing `3/1/1/−1` independently of the (GR-28) formula; exact `dim Z = 3 > 0` at generic labels) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --e1` | 10 s | ibid. ((GR-83)(iv), the E1 control: the witness graph's **22 086** chunks, **1 541** binding-capable, **123 740** admissible colourings, a **fully-good** colouring found at the first one tried — so no g-flank — and **8 of 30** parametrized family members realizing the configuration) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --lam` | 2 s | ibid. *Step G103* ((GR-84), exhaustive over all 22 086 chunks in **both** blocks at **ONE** colouring: per block **19** binding / **3** maximal / **66** crossing binding pairs / **11** in the kill residual / **2** AA-glue / **9** kill failures, and **all 3** maximal pairs CROSSING at `(slack, defect(T), defect(union)) ∈ {(0,1,3), (1,0,3)}` — never quote these as an `n_hub = 16` rate) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gtmpl.py --val` | 159 s | ibid. the four device cross-certifications: `chunks_via_complement` **set-equal** to `aglu.chunks_of` at all classes at `n_hub = 4, 6` and at seeded 6-of-20 at `n_hub = 8`; the `(c, e, bend)` table vs `gexist.defect_direct` + `gcap.branch_stats` over all six rows; every enumerated frame at `n_hub ≤ 32` consistent with the closed-form charges; the witness's headline 5-tuple `(0, 2, 2, 4, 0)` recomputed from scratch |

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --model` | 47 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GFLOW) *Step G104* ((GR-85), the changeover-cost model: `dist = #{v : A(v) = 1}` asserted **set-equal** to the deviating set at **2 611 058** forward triples over the exhaustive `n_hub ≤ 6` stratum plus V8 and seeded `n = 8/10`, and the three local conditions asserted **iff**-realized at **1 035 572** converse assignments — converse capped at the first 120 shapes per leg, forward uncapped) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --chain` | 237 s | ibid. *Step G105* ((GR-86), the repair-chain theorem: chain-vs-oracle completeness with **0 disagreements** at **6 459 208** stratum (admissible `z`, odd branch) pairs and 11 704 at V8, 0 caps; price tabulated **by case** (the six-class bounds, `M-double` the only `+4`) **and by chain size `|J|`**, the value set `{−2,0,2,4}` at every size with `4` appearing only from `|J| = 3` — the length-independence claim tested directly) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --exact` | 102 s | ibid. *Steps G106–G107* ((GR-87)/(GR-88), exact `f(p)` by full `z`-cube: per-case price histograms giving sub-clause 1 (`M-free` maxes at 0, the rest at 2) and the `M-double` class reaching **exactly 4** (7472 stratum instances, never 6); the majority-side class census showing `M-double` **absent** on the `n_hub ≤ 6` stratum and first appearing at `n_hub = 8`; BALB's side condition **0/37 424** in its own scope on the stratum, **28/2932** at `n = 8`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --desc` | 73 s | ibid. *Step G108* ((GR-89): clause **(GR-R1)** 0 failures at 701 382 exhaustive stratum configurations (771 530 with the seeded legs); the greedy descent's **worst single step 2** and 0 stalls; the **(GR-C2)** selection census 0 failures at **96 930** parity-optimal configurations; and the targeted hunt at the counting bound's first possible home — 0 of 132, **"not found under cap"**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --big` | 33 s | ibid. cap-free (GR-86) certificates at `n_hub = 30/40/50/60` (one constructed matching + 30 walks per family per rung — **samples, not censuses**, but free of any `2^dim` table and of `d_par`, which is why they reach where GBAL's did not) plus the seeded exact legs |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --adv` | 11 s | ibid. five F13 falsification controls, all firing: the doctored model disagrees (10 441/11 888); the tightened `≤ 2` bound is violated **exactly** in `M-double`; route 2's naive 2-Lipschitz law is **REFUTED** (`0 → 4` at `n_hub = 4`); optimality **caps** `2\|W ∩ S\| ≤ \|W\|` at all 84 368 legal flip sets (route 1 directionally wrong); the (GR-68) price with a random hub set of equal size disagrees at 3378/10 008 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflow.py --validate` | 471 s | ibid. all six above composed in one process, inside the 600 s budget. **Not separately re-run at landing** — the six were each re-run individually instead (the AGLU `--val` precedent), which covers it |

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigz.py --reduce --spans --budget --slack --theta --p21` | 239–292 s | `notes/pencil/workbook/K-out.md` §(K-out) *Steps O31–O36* (direction SIGZ): (OC-35)'s Kirchhoff-flow reduction (flow corank == direct rigidity-matrix corank at 400/400 instances, 10 with corank ≥ 1); the span claim (444 topological paths at `dim S = min(ℓ,6)`); the (OC-36) ledger; **(OC-37)'s search — `slack < 0` would be a combinatorially FORCED stress, i.e. a PENCIL event, and it ENUMERATES rather than samples: 2614 class shapes, 215 906 (support, split) instances, no rng, no cap, `slack < 0` ZERO times, `slack = 0` at 83 634 all of node count 1**; the theta corollary's measured minimum exactly 13; and (OC-38)'s `P21` ledger `(0,1,0)` with the **set equality** `σ`-jump == `plane_basis`-degenerate-at-`c` (seeds 101/111/128/136/138) plus the 360 `star_generic`-gated seeds at `σ = 0` (cap 500) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/sigz.py --hunt` | 454–455 s | ibid. *Step O35* ((OC-39)): the hunt proper — 882 class shapes (`K4` stratum **EXHAUSTIVE** at 877, plus 5 named), **3368** class (shape, split) pairs, an exact-ℚ **full-row-rank certificate at 3368/3368** so `{σ = 0} ≠ ∅` at every one (per-pair proofs by (OC-24)(i), not a sample), 40/40 `G′`-chart cross-checks, **0 pairs unresolved under cap** |

**SIGZ (eighth fan-out, LANDED 2026-08-19).** `--validate` measures **693–747 s**
and does **not** fit the 600 s single-call budget, so it ran — by the dispatch
and again by the coordinator at landing — as the **recorded two-invocation
foreground split** above, one at a time, never backgrounded. One driver added
(`w4/sigz.py`), nothing existing modified; imports downward only. **No Macaulay2
leaf.** One **Divergences** entry belongs to it: **`sigz.topo_reduce` is NOT
`nogood_subdiv.branch_decomposition`** — it reduces an arbitrary *subgraph* at
its own `F`-degree-≥3 vertices, whereas `branch_decomposition` reduces `G` at
its hubs. Different function, correctly given a different name; the distinction
is load-bearing, since the absorption of a degree-2 hub is exactly where
`P21`'s length-6 topological path (and hence its one unit of span deficiency)
lives.

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oschu.py --restate` | 197 s | `notes/pencil/workbook/K-out.md` §(K-out) *Steps O25–O26* (direction OSCHU): (OC-29)'s `M̂ ∧ W = L_b ⊕ L_c` and its Klein perp, plus (OC-30)'s five-row bad-set classification, asserted at **104/104** POOL-OS chart points — every row `(dimK, bad set, #bad, rank(Q\|_D), ruling, deg GCD) = (1, none, 0, 3, False, 0)` — and the classification asserted **equal to ZNEQ's independent ℚ[t]-GCD route** at every frame |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oschu.py --gtarget` | 466–515 s | ibid. *Steps O27–O28* ((OC-31)/(OC-32)): at **292/292** guard-accepted target-rank chart points of the **whole graph `G`** (POOL-OG) plus **174/174** POOL-OC2, every point at `dimK = 1` with `L_b ∩ D = L_c ∩ D = 0`; `corank(G) = 0 ⟹ corank(H) = 0`, `C(vb) ∈ L_b`, `C(ac) ∈ L_c` and the (OC-32) collapse asserted per point. **Runs 466–515 s alone**, which is why the census is a separate pair of modes |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oschu.py --rekey` | 55 s | ibid. *Step O30* ((OC-34), the (a₂) leg): §(K-grid)'s **907** labelled certified shapes reduce to **75** isomorphism classes, covering **19** of §(K-out)'s **174** length-4-companion classes; the other **155 certified DIRECTLY, 155/155, 0 misses, 0 node-cap hits**, class predicate asserted per shape — so the `s₀` half is free at all 174 **without** (GR-10) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oschu.py --census1` | 108–139 s | ibid. the (OC-33) per-class census, part 1 — every 2nd class by `(\|V\|, label)` order, **87** classes, **87** target-rank witnesses, 0 without one in the seed window, all at `(dimK, bad set, rank(Q\|_D), ruling) = (1, none, 3, False)`; a `bad set = none` row is an individual **proof** that input (a) holds at that (shape, split) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oschu.py --census2` | 114–122 s | ibid. part 2 — the complementary **87** classes, same figures, so **174/174** classes carry a witness. Split from part 1 deliberately: a combined census plus `--gtarget` would breach the 600 s foreground budget |

**OSCHU (eighth fan-out, LANDED 2026-08-19).** All five modes re-run in the
foreground by the coordinator at landing, one at a time, explicit timeouts, all
exit 0, every quoted figure reproduced (~979 s total). One driver added
(`w4/oschu.py`), nothing existing modified. **No Macaulay2 leaf** — but see the
`closure.Gauss` design item in *Harness debt*: the residual route needs exact
`ℚ(i)`, which was precisely the scalar class `closure` kept private, so the
move-down was a **design decision**, not a mechanical one. It was adjudicated
(move it down) and **PAID on 2026-08-20**: `Gauss` now lives in `exactcore`, so
the residual route may use exact `ℚ(i)` directly, and `--restate` / `--rekey`
were both re-run byte-identical / figure-identical in that round. Pools POOL-OS / OQ /
OG / OR / OC2 are pinned and disjoint from every earlier pool.

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoll.py --slack --dem --tf --suff` | 75 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GCOLL) *Steps G110–G113*: (GR-91)'s slack form and its **even-`s_M`** parity collapse asserted at **1 126 991** (inventory shape, matching, proper chunk) triples, colouring-free, 0 failures (25 368 at equality); (GR-92)'s demand classification; **(GR-93)'s `2^{c(F)}` criterion set-equal to the landed `2^M` ground truth at all 24 671 (shape, matching) pairs, 0 disagreements**; and (GR-94)'s two sufficient conditions |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoll.py --big8 --bigp` | 467 s | ibid. *Step G115* ((GR-96), the (R1) sweep): `n_hub = 8` complete — 11 of 20 hub-multigraph classes carry a habitat assignment, **39 689** shapes (AGLU's landed count re-asserted), `min_M B(M) = {0: 39689}` with **39 687** covered by (GR-94)(ii)'s **proven** Hamiltonian condition; then Petersen at `n_hub = 10` — **36 860** habitat assignments of 36 960 profiles (the 100 rejects exactly the star-concentrated ones, asserted both ways), `min_M B(M) = {0: 36 680, 1: 180}`, and Hamiltonian coverage **0**, which is the prediction since Petersen is non-Hamiltonian |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoll.py --wit` | 455 s | ibid. *Step G114* ((GR-95), the refutation): the **180** witnesses certified **four** ways — the landed `2^M` scan reproducing `min_M B` with 0 disagreements; **`gridcol.class_shape`**, the canonical habitat certificate with the matroid rank inside, accepting all 180 with 0 rejections; complete matching enumeration (6 of 6, no cap); and the local criterion at all **221 160** (shape, matching) pairs. Exactly two demand-1 mechanisms, `{(5,0,0): 720, (2,3,1): 360}` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoll.py --dfg --adv` | 552 s | ibid. the (a′) by-product and the **seven** F13 controls: `d_adm` (exhaustive `z`-cube, no deviation cap) and `d_fg` both `{2: 60, 3: 120}` at the 180 witnesses, so `d_fg = d_adm` at every one and the E1(iv)/E2 detector reports **0**; control (6) shows the refutation is a property of the **length assignment**, not the graph (36 680 assignments at `min_M B = 0` on the same graph); control (7) cross-checks `good_z` against `gorient.fully_good_scan` at 5640 colourings |

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --supply` | 5 s | strategy §4.7 (AV-1) — the degree-2 supply bound at Case-II nodes, 140 nodes, 0 violations, 6 tight |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --census` | 5 s | ibid. — the Case-II class EXHAUSTIVE for `mu <= 3` (5 / 4 / 127 iso classes at `mu` = 1 / 2 / 3) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --betti` | 4 s | ibid. (AV-2)/(AV-4) — `#leaves = mu`, `capacity <= 2 mu`; 12 pool members + all 476 simple 2EC minimal `0`-dof graphs at `\|V\| <= 6`, 0 violations, 451 attaining equality |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --forced` | 5 s | ibid. (AV-6) — `mu`-invariance over the whole census (0 violations), the contraction-free classification (exactly the cycles), and `def(C_L)` for `L = 2..8` (`0` through `L = 6`, then `1`, `2`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --avoid` | 28 s | ibid. (AV-3)/(AV-5) — the avoidance game: `\|S\| <= 2` avoidable everywhere, `\|S\| = 3` failing (0/20 at `C_6`, independent triples included) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --count` | 4 s | ibid. — the refuted `s <= 4` guess (`s` reaches 10 at `\|V\| = 6`, capacity ratio 80 % at `\|V\| = 5`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/avoidgen.py --validate` | 21 s | ibid. — pebble game vs `exact_deficiency`, branch enumeration vs brute force, both 0 mismatches |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflip.py --form` | 10 s | `notes/pencil/workbook/grid.md` §(K-grid) continuation (direction GFLIP) *Step G116* ((GR-97), the demand form: `demand_ok` over all `2^n` hub sets asserted `==` the (GR-50) oracle at **57 232** (shape, pattern) pairs — the `n_hub ≤ 6` stratum EXHAUSTIVE at both quantifier levels (55 756 pairs), V8, seeded `n = 8/10` — 0 disagreements; the doctored `q = 0`-dropped control wrongly accepts **1648** stratum patterns) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflip.py --lemma` | 25 s | ibid. *Step G117* ((GR-98), the counting lemma: the exact identity and both inequalities asserted at **3 458 768** (shape, pattern, hub set) triples, feasible AND infeasible patterns; the 2991-per-side `o = 3` skips counted, all infeasible by (GR-97)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflip.py --thm` | 10 s | ibid. *Step G118* ((GR-99), the selection theorem: `#blocked ≤` opposite count at **57 586** feasible patterns over six legs incl. beyond-habitat `2k = 8/10`, 0 violations, tight at 18 stratum instances per side; `≥ \|δ\|` feasible majority flips at all 32 822 unbalanced patterns, stratum minimum exactly 2 — (GR-R1)'s pattern form asserted) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflip.py --wit` | 8 s | ibid. witness anatomy: every one of the **32 608** blocked stratum instances has a demand-form violator of the exact proof shape (`s ≤ e_γ − 1`, kept side monotone); the `(s, e_γ, \|S\|)` histogram, singleton (created-B-triple) class dominant at 15 804 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gflip.py --validate` | 44 s | ibid. all four in one process; byte-identical at `PYTHONHASHSEED` 0 and 999 modulo wall-clock |

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcheap.py --cap` | 14 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G120* (direction GCHEAP; (GR-100), the lone-dart identity + blocked-end capacity: the identity asserted at **449 446** admissible configurations of four legs — the stratum EXHAUSTIVE (408 688 configurations over 4 780 odd-carrying shapes, full cube), V8, seeded `n = 8/10` — and the capacity at all **154 750** unbalanced ones, gap 0 attained on every leg; F13 control: the doctored bound (capacity − 1) fails there, so the constant is exact) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcheap.py --sel` | 18 s | ibid. *Steps G121–G122* ((GR-101)/(GR-102): the cheap bound `#cheap ≥ \|δ\| − ⌊(n − 2\|δ\|)/4⌋` and the stall tax asserted at **874 244** unbalanced (configuration, matching) instances — the stratum EXHAUSTIVE at both quantifiers, 23 939 pairs / 701 382 instances reproducing gflow's landed denominators from an independent construction — min slack **0** (tight) on every leg; stratum feasible-doubly-blocked-matching histogram `{0: 701 382}`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcheap.py --bnd` | 5 s | ibid. *Step G123* ((GR-103): the constructed `n_hub = 12` witness — `cubic_habitat`-gated, `δ = 2`, both majority branches feasible doubly-blocked matching branches, 0 cheap, `dist = 4 = d_par(M)`, parity-optimal by full cube — the seeded hunt (3 further witnesses from 400 tries, cap disclosed), and three full `2^{18}`-cube parity audits: per-matching gap 0 at all three, 4 stalls each, stalled one-flip prices `[0, 0]`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcheap.py --validate` | 40 s | ibid. all three in one process; byte-identical at `PYTHONHASHSEED` 0 and 999 modulo wall-clock |

**GCHEAP (single direction, LANDED 2026-08-25).** One driver added
(`w4/gcheap.py`), nothing existing modified; imports downward only — the
**first consumer to import the balance layer directly from `gridbal_common`**
post-move (never via the sibling re-exports). Its remaining sibling imports
are a recorded *Harness debt* item (see below).

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oqrank.py --controls` | 1 s | `notes/pencil/workbook/K-out.md` §(K-out) *Step O38* (direction OQRANK; the (OC-41) must-reject controls: a planted ruling-line generator, a genuine tangent plane (exact derivative), a clean secant/secant pass, and a `(2,1)`-split with a planted isotropic `Y`-line — 4/4 detected) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oqrank.py --range A B` | see note | ibid. *Steps O37–O41* ((OC-40)–(OC-44)): the census over `oschu.out_classes()`'s 174 classes, run as **nine foreground chunks** of the single global class order (`0 30 / 30 60 / 60 90 / 90 115 / 115 140 / 140 150 / 150 160 / 160 167 / 167 174`; 151–557 s each, every one inside the 600 s budget; per-class seeds keyed by GLOBAL class index, so chunk boundaries move no figure — the SIGZ multi-invocation precedent). Aggregate: 174 classes probed, **174 rank-3 witnesses, 0 misses** (hit rows all `(3, T, 2, 1, F, secant, secant)`); naive first-point rows `147 / 7 (wall) / 20 (second confinement)`; every (OC-40)/(OC-41)/(OC-42) clause asserted per standing point |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oqrank.py --census1` / `--census2` | ~19 / ~21 min | ibid. the same 174 split by parity — identical figures, for a re-run under a longer single-call budget; NOT used at landing (the nine chunks were) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/oqrank.py --validate` | ~90 s | ibid. controls + 3 + 3 classes — a smoke gate, **not** the census (the chunks above are the landing gate) |

**OQRANK (single direction, LANDED 2026-08-25).** One driver added
(`w4/oqrank.py`), nothing existing modified; imports downward only, exact
`ℚ(i)` via `exactcore.Gauss` (the first research driver to consume the
2026-08-20 move-down). Its two sibling-import debt items are recorded below.

| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gprice.py --cell` | 5 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G125–G127* (direction GPRICE; (GR-105)/(GR-106)/(GR-107): the reversal-set model `rmodel_f` asserted **equal to the landed cube `f` at every pattern** of the EXHAUSTIVE `n ≤ 6` `O ⊆ M` sub-cell (1 034 pairs), V8 and the (GR-103) control — whose landed `d_par = 4`, gap 0, prices `[0, 0]` row is independently re-derived; gap histogram `{0: …}` and `f`-spread printed per leg; 0 refutation candidates) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gprice.py --seed` | 5 s | ibid. seeded `n = 8/10/12` `O ⊆ M` pairs (22; `n ≤ 10` all cube-asserted, `n = 12` first 6), same asserts, 0 candidates |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gprice.py --hunt` | 53 s | ibid. *Step G128* ((GR-108) hunt: 373 pairs at `n = 12/14/16/18`, `2k ∈ {2, 4}` — seeded pool + the NEW cell-targeted `(F, M)` sampler, every candidate `cubic_habitat`-gated; gap histogram `{0: 373}`, the spec's refutation object NOT FOUND under disclosed caps) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gprice.py --mech` | 4 s | ibid. *Step G128*(iii) ((GR-108)'s strong form: every structurally-maximum reversal set reaches balance at 1 034/1 034 stratum pairs, but 65/101 at the (GR-103) control and worst 32/66 at seeded `n = 12` — the exchange boundary exactly `n = 12`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gprice.py --validate` | 67 s | ibid. all four in one process; byte-identical at `PYTHONHASHSEED` 0 and 999 modulo wall-clock |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gblaw.py --form` | 6 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G130* (direction GBLAW; (GR-110): the arc-transversal normal form asserted **set-equal to the exhaustive labeled enumeration** at 6 294 (pair, sink set) cells — stratum EXHAUSTIVE, V8, the (GR-103) control, seeded `n = 12/14` — and the enumeration itself asserted `== n − f(p)` against the landed `gprice.rmodel_f` at every pattern of 1 072 pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gblaw.py --conn` | 10 s | ibid. *Steps G132–G133* ((GR-112)/(GR-113): the fine-move census at three nested levels over 1 099 pairs; the no-crossing assert rides EVERY edge built; stratum 12 448 labeled maxima, 0 pos/neg-forcing; existential escape 0 failures at L2/L3; the sole no-escape witness (`n = 16`) printed in full) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gblaw.py --recomb` | 8 s | ibid. *Step G131* ((GR-111): recombination asserted at 6 426 seeded `(x, y, T)` triples — every recombinant valid AND maximum; the (GR-111)(v) separation hunt: control 36/36, seeded `n = 12` 75/196, `n = 16` 36/124, neg-partner cap 40 disclosed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gblaw.py --strand` | 1 s | ibid. *Step G133*(iv) (the `n = 16` strand witness in full: components 88 (56 bal + 16 pos + 16 neg) + 32 pure pos + 32 pure neg; the separation hunt EXHAUSTIVE at this pair — 0/32 stranded, 0/16 big-component over ALL 48 neg partners) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gblaw.py --validate` | 25 s | ibid. all four in one process; byte-identical at `PYTHONHASHSEED` 0 and 999 modulo wall-clock |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --ledger` | 4 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G135* (direction GXESC; (GR-115): the reversal-label ledger asserted EXHAUSTIVELY over all `3^n` labeled states of the `n ≤ 6` stratum (39 642 configs / 1 034 pairs), every valid word of the (GR-113) witness (22 876, cross-asserted against the landed σ-model), V8 + the (GR-103) control) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --closure` | 8 s | ibid. *Step G138*(iii) (M-closure coverage at 1 100 pairs; closed-gap histogram `M* − M*_cl ∈ {0, 2, 4}` everywhere swept) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --hunt` | 190 s | ibid. *Steps G136/G138* (the single-cycle hunt: 248 gated pairs at `n = 12`–`20`, gap histogram `{0: 244, 2: 4}` — the FOUR (GR-108) refutations found and printed in full; `all22` = 0 and gap-4 = 0 everywhere, so no (GR-104)(i) refutation and no half-witness-clause counterexample) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --verify` | 50 s | ibid. *Step G136* (the four pinned witnesses re-derived through THREE independent exact models — the word census, the landed `gprice.rmodel_f`, and (at `n = 16`) the landed `gblaw.enum_family` — every figure asserted; mut16's one-transposition provenance from the (GR-113) diagram asserted) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --strand` | 1 s | ibid. *Step G138*(iv)/(v) (the (GR-113) witness anatomy + the interval-flip dip census: all 32 stranded maxima reach bal company at dip 2) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gxesc.py --validate` | 250 s | ibid. all five in one process; byte-identical at `PYTHONHASHSEED` 0 and 999 modulo wall-clock |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ghwit.py --verify` | 32 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G142/G143* (direction GHWIT; the five pinned witnesses through **FOUR** independent exact models — the landed `gxesc` word census, this file's bitset layer, the landed `gprice.rmodel_f` on the shape rebuilt by `specs_of_diagram`, and `naive_family`, a self-contained brute force using **no project device** — every figure asserted, incl. `refut20`'s gap-4 all-(2,2) family and the three `n = 12` (GR-108) refutations) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ghwit.py --census` | 5 s | ibid. *Steps G140/G141* ((GR-120) the (2,2) budget asserted at 13 704 maxima over 1 055 pairs, 0 violations; (GR-121) the slide gate measured 20/40) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ghwit.py --exh` | 71 s | ibid. *Step G143*(ii)/(iv) (EXHAUSTIVE over every `F`-cycle type and every chord diagram at `n ≤ 12` and single-cycle `n = 14` — 6.2M instances, 0 all-(2,2), 0 gap-4; capped legs at `n = 14` all-types and `n = 16` single-cycle disclosed as caps) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ghwit.py --build` | 235 s | ibid. *Step G142* (the (2,2)-fraction climb — a NEW objective; 12 all-(2,2) hits at `n = 20`, 8 habitat-gated, **3 at gap 4**, `refut20` among them) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ghwit.py --validate` | 335 s | ibid. all five in one process; **byte-identical across two runs at `PYTHONHASHSEED=0` modulo the `[Ns]` wall-clock cells** (measured two-run diff: 16 lines, all timing) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --check` | ~45 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G145* (direction GMINM; (GR-125): the twisted reversal-set model cross-asserted **`f`-value by `f`-value** against the landed `gridbal_common.adm_cube` at 24 240 (shape, matching) pairs — 23 203 of them `O ⊄ M`, `2k ∈ {2,4,6}` — plus 236 732 landed-`(GR-49)`-predicate certificates) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --gdev` | ~10 s | ibid. *Step G147* ((GR-127): the ledger's own `(d_par, d_adm, d_fg)` re-derived through `gdev.min_dev`'s shape-level semantics; the W3 separation — ledger gap **1**, odd, which (GR-67) forbids any per-matching gap from being) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --pm` | ~20 s | ibid. *Step G146* ((GR-126)'s escape-matching input exhibited per shape; `perfect_matchings` cap 2000 asserted non-binding, max seen 33) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --min` | ~55 s | ibid. *Step G148* (`min_M` gap and the ledger gap over 4 905 landed pool shapes: `min_M ≤ 2` everywhere, ledger gap ∈ {0,1,2}) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --hunt` | 224 s | ibid. *Step G148* (the `n = 20` all-(2,2) neighbourhood: 25 further habitat-gated pairs, 5 of them new gap-4 (GR-104)(i) refutations — **`min_M` gap 0 and ledger gap ∈ {0,1} at every one**; 2-chord-transposition neighbourhood ONLY, GHWIT's `--build` not re-run) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gminm.py --validate` | 353 s | ibid. all five in one process; **byte-identical across two `PYTHONHASHSEED=0` runs and one at 999**, modulo the `[Ns]` wall-clock cells (measured; stripped diff empty both ways) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpack.py --split` | 16 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G149–G150* (direction GPACK; (GR-129)/(GR-130): the sparsity slack `σ(F) = Σ_F ℓ − 6c(F)` asserted `≥ 0` with `σ(E) = 0` at 907/907 shapes **exhaustively over all `2^M` branch subsets** and agreeing with `gridcol.nash_williams_ok`; the signing criterion `\|s(F)\| ≤ σ(F)` compared with `saferes.union_rank`'s verdict on BOTH sides at **every** balanced signing of every shape — 7 291/7 291 instances, 0 disagreements; a legal signing asserted to exist at 907/907, with the split asserted equitable, length-legal and BALANCED; and the theorem's own matroid step (`H₀` independent in `N₃`, the `rank_M` closed form, Edmonds' `\|S\| ≤ 2 rank_M(S)`) asserted at 200 sampled `S`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpack.py --arb` | 40 s | ibid. *Step G151* ((GR-131): **266 700** 6-tree partitions of `Ĝ` enumerated EXHAUSTIVELY at the first 40 census shapes with `M ≤ 6` — a named subpool, not the census — of which **6 840** admit no legal 3+3 split, **all 6 840** by a non-bipartite split graph; the `K4(1,2,3,4,4,4)` witness printed with its triangle of separation pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpack.py --resid` | 234 s | ibid. *Step G152* ((GR-132): both directions of the hub list-colouring at the first 12 census shapes with `M ≤ 6` and `Λ = ∅` — **229 320/229 320** accepted (packing, split) pairs rebuilt into a colouring and asserted through `gridcol.filter_pass` AND `packmm.fast_triple` in both blocks, and **124/124** certificate-induced pairs asserted split-legal and CSP-feasible, 0 misses) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gpack.py --validate` | 336-402 s | ibid. all three in one process — the landing gate; fits the 600 s foreground budget. **Byte-identical across two `PYTHONHASHSEED=0` runs (394 s, 336 s) and one at 999 (402 s)** — no wall-clock cell is printed, so nothing has to be stripped; the range is machine load, not the driver. The census-wide leg `--split` is **16 s against `gridcol.py --pack`'s 98 s** over the same 907 shapes, because (GR-130) **constructs** the packing instead of searching an exchange neighbourhood around one; the 234 s sits in `--resid`, which enumerates every packing of a 12-shape subpool twice over |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glist.py --support` | 4 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G157* (direction GLIST; (GR-137): the `RESEARCH-ARC.md` §4 support audit of (GR-132)'s evidence — `gpack --resid`'s population rebuilt exactly, with the length-2 subgraph `H`, `t(u) = deg_H(u)` and the PURE hubs per shape (6 of the 12 carry one, so the population **does** present the conflict); the same measurement over the 303 census `Λ = ∅` shapes and, exhaustively, over the `D = 0` stratum at `n_hub ∈ {4, 6}` — 312 and 4 598 class shapes, 28 and 2 623 with a pure hub) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glist.py --local` | 2 s | ibid. *Step G155* ((GR-135): the local criterion checked against brute force EXHAUSTIVELY over the abstract configuration space — 729 configurations at hub degree 3 and 6 561 at degree 4, 0 disagreements — with the degree-3 infeasible set asserted to be exactly the 36 labelled perfect matchings of the six trees, the tree-degree / leaf equivalences asserted at all 576 spanning-realizable configurations, and the **constructed** transversal the criterion must REJECT plus its three one-cell negative controls (F13)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glist.py --csp` | 105 s | ibid. *Steps G154/G156* ((GR-134): the `(α, γ)` orientation normal form compared with `gpack.csp_witness` at **472 680/472 680** legal (packing, split) pairs, 0 disagreements, clause (a) ASSERTED rather than imposed at all 229 320 feasible ones; and the missing denominator — 243 360 pairs REJECTED, of which 44 640 fail (GR-135) at some hub and **198 720 are locally feasible at every hub**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glist.py --rich` | 320 s | ibid. *Step G156* ((GR-136)(iv): every `n_hub = 4` class shape of the `D = 0` stratum — every cubic hub multigraph up to isomorphism × every excess profile × every 6-tree partition × every split — asserted to carry SOME CSP-feasible legal pair, with the conflict realized at 80 640 of 1 013 760 pairs on the 28 pure-hub shapes; plus the constructed `K_{3,3}` `n_hub = 6` control, where a seeded capped DFS finds **0 feasible pairs — reported as *not found under cap* and disproved as a nonexistence claim in the same step** by 60 asserted certificate-induced witnesses) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glist.py --validate` | 530 s | ibid. all four in one process — the landing gate; fits the 600 s foreground budget. No `set` is printed and the one rng is seeded from a literal (`20260902`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --form` | 140 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G159* (direction GGLOB; (GR-139): the two dual normal forms — a **table-driven** solver given one `9 × 9` relation per branch, and the **boolean dual**, each reproducing `csp_orient`'s verdict at **472 680/472 680** legal (packing, split) pairs; the mixed-cell identity at 559 080 (branch, solution) instances and the two head/tail tree identities at 1 375 920; plus `H` simple and triangle-free at 4 910/4 910 `D = 0` class shapes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --synth` | 195 s | ibid. *Step G160* ((GR-140): the packing REBUILT from `(α, γ)` and asserted identical at **229 320/229 320** feasible pairs; then `synth_first` — hub cells, not packings — cross-oracled against `glist.first_feasible` at **312/312** `n_hub = 4` `D = 0` class shapes at 8 903 nodes against 84 898, and deciding the first **150** `n_hub = 6` pure-hub shapes, all POSITIVELY, worst node count 31 926 against a 400 000 cap) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --filter` | 76 s | ibid. *Step G161* ((GR-141): the counting-saturation filter measured — **96 of 227** hub-local tree-degree profile classes carry both a feasible and an infeasible pair, covering 335 520 pairs, with one witness pinned; and the five shape-only identities asserted at 4 910/4 910 `D = 0` class shapes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --matroid` | 3 s | ibid. *Step G162* ((GR-142): the exchange-axiom failure for head-independence, exhibited at an orientation **induced by a CSP-feasible legal pair** of a `D = 0`, `n_hub = 6` class shape, every clause asserted — a witness, so no cap applies to what it claims) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --glob` | 123 s | ibid. *Step G163* ((GR-143)(i)/(ii): arc consistency against feasibility at **472 680/472 680** pairs, 0 disagreements, ≤ 5 rounds — so tier 2 is the whole of (GR-136)(iii)'s 82 % — and the minimal infeasible cores, **198 720/198 720** spanning a cycle of `G°`, none a forest) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --tier` | 110 s | ibid. *Step G163* ((GR-143)(iii)/(iv): the **pinned** `n_hub = 6` witness that is hub-locally feasible, arc-consistent and infeasible, re-verified end to end through three independent solvers, with the E1 guard exhibiting a feasible pair at the same shape; plus the seeded 120-shape census that found it, reported as a lower bound) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gglob.py --form --synth` / `--filter --matroid --glob --tier` | 339 s / 305 s | ibid. — **the landing gate, in TWO foreground invocations**: `--validate` is ~650 s and does not fit the 600 s budget (see *Two invocations do not fit* above). No `set` is printed and the one rng is seeded from a literal (`20260903`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py reduce` | 189 s | `notes/pencil/workbook/bare-ext/BPROPER.md` §(K-bare-ext) *Step BE113* (direction BPROPER; (BE-114): the pendant reduction `ρ̄_i = ⟨p_x ∧ p_c⟩ + A` asserted as an identity of SUBSPACES at **327** legal side draws over 29 topologies of both buckets, blind (coordinate ranges `{3,5,9}`) and planted; the two dichotomy identities and each row's BAD/GOOD classification asserted at every one; and `A` asserted UNCHANGED under **164** legal moves of `p_x` inside `π_c` with the core held fixed — the `p_x`-freeness the whole argument rests on) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py alpha` | 3 s | ibid. *Step BE114* ((BE-115): the α-plane incidence lemma — `Σ_{p₁}+Σ_{p₂}+Σ_{p₃} = Λ²K⁴` at 48 independent triples; clause (a) asserted at every `dim A ≤ 5` draw and clause (b) at every `dim A ≤ 4` draw off its exception, over 6 dimensions × 40 random subspaces × 12 points per plane; the exception `Λ²π ⊆ A` is measure zero, so it is **built** at 24 constructed `A` and its neutralization by `p_c ∈ π_c` asserted there; `dim(Σ_q ∩ Σ_p) = 1` at 288 pairs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py proper` | 58 s | ibid. *Step BE115* ((BE-116): properness exercised ON the bad locus — at **96** planted bad rows over 16 topologies the planted `p_x` is asserted to lie in its own freedom fibre AND to be bad, then `p_x` is swept 16 ways over that fibre with the core (hence `A`) fixed; a GOOD `p_x` asserted at 96/96, and 0 of ~1 500 swept points bad) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py plant` | 116 s | ibid. *Step BE116* ((BE-117): the repaired planter's census — 8 planted draws per topology; the stratum draws at **16 of 16** bucket-A topologies (BSIGMA's `sample_side_config`: 5 of 16) and fires at **11**, eight of them NOT paths, with the three still-undrawable bucket-B topologies named in the output; `a_i = 0` asserted at every PATH hit and `a_i ≥ 1` at every NON-PATH hit) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py peel` | 85 s | ibid. *Step BE117* ((BE-118): **21** full constructed-peel rows over 7 composites × 3 seeds — a non-path bucket-A side glued at two NON-ADJACENT hubs of a subdivided `K₃₃`/prism — every one with `Σ_x ⊆ ρ̄₁` at `ρ₁ = 4`, `c₁(Π_x) = 2` at the closed-star plane and 24 random planes through `p_x`, side 2 R-node-shaped, both gates, and `flag_frame` non-`None`; `margin ≤ 0` ASSERTED at `Π_x`/`Π_y`/`⟨M⟩`; plus the F13 free control on the same seven graphs, `a = (0,0)` and attaining) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py degx` | 41 s | ibid. *Step BE118* ((BE-119): §(K-bare-ext) (BE-113)'s price (d), unmeasured until this pass — the weak inclusion `ρ̄_i ⊆ ⟨p_x ∧ p_{c₁}⟩ + A` asserted at **91/91** rows over 16 `deg_i(x) ≥ 2` topologies (8 blind + 6 planted each), with the `dim A` census printed; `dim A ≥ 5` and `Σ_x ⊆ ρ̄_i` at `ρ_i ≤ 5` both **not found under that cap**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py support` | 0 s | ibid. *Step BE120* ((BE-121): the `RESEARCH-ARC.md` §4 support audit — all six populations named with what each varies and what it holds fixed, and the predecessor's cap located at one line of one function) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bproper.py validate` | 243 s | ibid. all seven in one process — the landing gate; fits the 600 s foreground budget. No wall-clock cell but the driver's own `%.1fs` prints, and every rng is seeded from the literal `20260902` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py hyp` | 0 s | `notes/pencil/workbook/bare-ext/BOPEN.md` §(K-bare-ext) *Step BE122* (direction BOPEN; (BE-123)(iii): (CH-1)'s three hypotheses — `hcard`, min degree 2, girth `≥ 4` — asserted at **9/9** constructed peels, with both terminals asserted to be hubs of the piece ((BE-70)(i)); plus the `d_x` census: `c` is a hub at 7 of 9, and `x` has a side-2 hub neighbour at **0** of 9) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py weak` | 0 s | ibid. *Step BE124* ((BE-125)(iii): the CONSTRUCTED control — `A = ⟨e₁∧e₃, e₂∧e₃, e₃∧e₄⟩` over `π = ⟨e₁,e₂,e₃⟩` with `p_c = e₁` — asserted as an **iff** on a 160-point grid that `Π_p ⊆ ρ̄` exactly off one line of `π`, while `Σ_p ⊆ ρ̄` at the **single** point `p = e₃`, asserted at every one of its 8 hits. Shows the `Π_x` and `Σ_x` loci differ maximally on one fibre) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py amax` | 20 s | ibid. *Step BE125* ((BE-126)(iii): over BSIGMA's 29-topology side library × 5 blind draws, `a_i = dim M_i − 6 − f_i ≥ 0` asserted at every draw — (BE-22)(ii)'s partition cap, which is what makes `{a_i = 0}` equal (BE-69)(i)'s `A_i` — with the generic `a_i` histogram `{0: 29}` and the FIRST draw attaining the minimum at **29/29**, (BE-69)(iii)'s openness signature read for `a_i`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py fibre` | 47 s | ibid. *Step BE123* ((BE-124)(ii): the `p_x`-sweep as a CONSTRUCTION — over 9 composites × 2 free draws × 6 targets, **102/102** targets rebuilt into full legal chart points of the piece with side 1 held byte-fixed and side 2 re-drawn by (CH-2)'s tower; both gates, the core asserted **unchanged as a placement**, `A` asserted **unchanged as a subspace**, and (BE-114)(i)'s identity re-asserted at the new `p_x`. 14 rows are the `π_c` fibre, 4 the `𝔸³` one) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py slide` | 77 s | ibid. *Step BE124* ((BE-125)(i)/(ii): the flag-rotation fibre — `ρ̄₁` asserted CONSTANT as a subspace and `p_x` asserted fixed at every rotation; **every** rotation bad at **16/16** planted rows with `Σ_x ⊆ ρ̄₁`; **no** rotation bad at **20/20** free rows without it; `dim(ρ̄₁ ∩ Σ_x)` census `{1: 16, 2: 4}` there, and at the 4 rows with `dim = 2` the **unique** bad plane `q^{-1}(ρ̄₁ ∩ Σ_x)` is CONSTRUCTED and asserted both bad and inside the legal pencil) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py degx` | 32 s | ibid. *Step BE126* ((BE-127)(iii): over BPROPER's own 16-topology `deg_i(x) ≥ 2` library at its own seeds — **91** rows, reproducing (BE-119)(ii) — (BE-105)(iv)'s `Π_x = ⟨ℓ₁, ℓ₂⟩` re-asserted, and **both halves of `(∗)` certified EXACTLY at 91/91**: `{t : Σ_t ⊆ A}` computed as a LINEAR subspace and asserted to miss `L_c`, and one `t ∈ L_c` with `dim(A ∩ Σ_t) ≤ 1` exhibited. `dim A` census `{1: 16, 2: 34, 3: 41}`; `x` has 0 hub side-neighbours; **no bad row**, so the reduction's assert never fired — disclosed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py price` | 106 s | ibid. *Step BE127* ((BE-128)(i): the shortfall control — over 9 composites × 3 seeds, planted AND free, **54** rows with `margin ≤ 0` ASSERTED at `Π_x`, `Π_y` and `⟨M⟩`, and `reach = min(δ₁+δ₂,6)+a₁+a₂` asserted at all 27 free rows; margin histogram at `Π_x` `{−3: 3, −2: 15, −1: 21, 0: 15}`, **0 shortfalls**, so `notes/Phase39.md` item 0(c) stays open) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py support` | 0 s | ibid. *Step BE127* ((BE-128): the `RESEARCH-ARC.md` §4 support audit — all seven populations named with what each varies, what it holds fixed and which of the claim's own quantifiers it therefore reaches, plus the standing cap that every population is CONSTRUCTED and no figure is a class-level rate) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bopen.py validate` | 281 s | ibid. all eight in one process — the landing gate; fits the 600 s foreground budget. No wall-clock cell but the driver's own `%.1fs` prints, and every rng is seeded from `bunif.SEED` (`20260902`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py classify` | 1 s | `notes/pencil/workbook/bare-ext/BLINE.md` §(K-bare-ext) *Step BE128* (direction BLINE; (BE-129): the classification of `(∗)` asserted as an **iff** — in BOTH its case-split and compact forms, against each other and against the brute-force reading — at **140** random `(A, L_c)` spread over `dim A = 0..6` (20 each), of which 40 FAIL, all at `dim A ∈ {5,6}`; plus **48** CONSTRUCTED `dim A = 3` degeneracies (`A = Σ_t`, `A = Λ²π'`), every one failing, which no random draw ever hits) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py five` | 2 s | ibid. *Step BE129* ((BE-130): `(∗)` asserted to FAIL at **60/60** random `(A, L_c)` with `dim A ∈ {5,6}`, and the reduction asserted VACUOUS at every one — **2 400/2 400** sampled `p_x` satisfy `p ∧ t ∈ A` for some `t ∈ L_c`; plus the contrapositive `(∗) ⟹ dim A ≤ 4` re-asserted at 40 further draws) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py low` | 2 s | ibid. *Step BE130* ((BE-131): `(∗)` asserted to HOLD at **200/200** random draws with `dim A ≤ 2`, with the `|{t : dim(A ∩ Σ_t) ≥ 2}| ≤ 1` mechanism asserted at each rather than inferred; 0/200 random failures at `dim A = 3` and at `dim A = 4` (`dim(A ∩ W)` census `{3: 200}`); **16** CONSTRUCTED `dim A = 4` subspaces inside `W = C_{L_c}^⊥`, every one failing) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py pop` | 31 s | ibid. *Step BE131* ((BE-132): (BE-127)(iii)'s population reproduced independently of `bopen.py` from BPROPER's own `degx_library` at its own seeds — **91** rows, `dim A` census `{1: 16, 2: 34, 3: 41}`, 0 hub side-neighbours, `(∗)` at 91/91 — with each row's DECIDING CLAUSE asserted to be a theorem of (BE-131): 50 rows by `dim A ≤ 2`, 41 by the `dim A = 3` classification) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py reach` | 24 s | ibid. *Step BE132* ((BE-133): **27** NEW `deg_i(x) = 2` topologies with longer cores, drawn by the same `bsigma.sample_side_config`; (CH-1) — `hcard`, min degree 2, girth `≥ 4`, both terminals hubs, side 2 `rnode_shaped` — asserted on **27/27** composites; **270** rows, `dim A` census `{1: 30, 2: 10, 3: 60, 4: 30, 5: 60, 6: 80}`, `(∗)` FAILING at **142**; `rank R_core = 5|E|` asserted at every row (tree core ⟹ `dim A` lower semicontinuous), giving generic `dim A ≥ 5` at **14 of 27**; `(dim A, ρ_i)` census with **109** of the 140 `dim A ≥ 5` rows at `ρ_i ≤ 5`; **90** hub-side-neighbour rows; the clause itself **0/270**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py fibre` | 0 s | ibid. *Step BE133* ((BE-134)(ii): **12** CONSTRUCTED `(A, L_c)` with `(∗)` HOLDING and one `t₀` carrying `dim(A ∩ Σ_{t₀}) = 2`, whose bad fibre `q_{t₀}^{-1}(A ∩ Σ_{t₀})` is a whole PLANE of `P³`, asserted bad pointwise — so `(∗)` alone does not make the bad locus proper in a fibre confined to a plane) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bline.py validate` | 59 s | ibid. all six in one process — the landing gate; fits the 600 s foreground budget comfortably. Every rng is seeded from `bunif.SEED` (`20260902`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py sweep` | 5 s | `notes/pencil/workbook/bare-ext/BDEGTWO.md` §(K-bare-ext) *Step BE135* (direction BDEGTWO; (BE-136): the `k ≥ 2` `p_x`-sweep as a CONSTRUCTION — (CH-1) asserted on **35/35** composites before any target is drawn, then **411/411** targets over 70 free peel draws rebuilt into full legal chart points with the whole core byte-fixed and side 2 re-drawn by (CH-2)'s tower; at every one the pencil witness, the core asserted unchanged, `π_x` asserted to carry the fixed side-`i` star, and the fibre asserted unchanged under its own sweep. All **four** fibre shapes exercised — `𝔸³` 36 peels, `π_{c₁}` 18, `π_x` 10, the line 6) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py exact` | 11 s | ibid. *Step BE136* ((BE-137): `Π_x = p_x ∧ L_{jk}` asserted at **288** pairs over 192 side configurations, so the `C(k,2)` instances of (BE-127)(ii) are one condition; `dim A ≥ 5 ⟹ Bad = P³` asserted at 300 draws; `(∗) ⟹ Bad ≠ P³` at 300 random `(A, L_c)`, which **never separate** them, with the α- and β-rulings **CONSTRUCTED** 30 each to exhibit that they do; and BLINE's own 270 rows re-decided EXACTLY — `dim A` census reproduced, `(∗)` failing at 142, `Bad = P³` at 140 = precisely the `dim A ≥ 5` stratum, so **2** rows are recovered and none that matter) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py fibrebad` | 1 s | ibid. *Step BE137* ((BE-138): the three fibre-relative criteria each asserted as an **IFF** against the exact identically-vanishing-quadric test at **300** draws apiece — one-hub plane ⟺ `Bad = P³` or `Π_{c₁} ⊆ A` (137 planted); `k ≥ 3` plane ⟺ `dim(A ∩ Λ²π_x) ≥ 2` (150 planted); two-hub line ⟺ `dim(A ∩ (M ∧ L_c)) ≥ 3` or `M ∧ t₀ ⊆ A`, with **both** branches separately exercised and `dim B = 3` constructed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py sharp` | 18 s | ibid. *Step BE138* ((BE-139): the exact `k = 2` structure `ρ̄_i = span{s(m) + a(m)ℓ₁ : m ∈ r^{-1}(Π_x)}` asserted as an identity of SUBSPACES at **162/162** rows of the long-core library, with `A_sharp ⊆ A` asserted at every one; `(dim A, dim A_sharp)` census printed, `A_sharp` strictly smaller at **89** rows and `≤ 4` at **30** rows carrying `dim A ≥ 5` — the positive half of the verdict) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py direct` | 194 s | ibid. *Step BE139* ((BE-140): the decisive control — at all **411** swept CHART points both the clause `Π_x ⊆ ρ̄_i, ρ_i ≤ 5` (**0**, *not found under this cap*) and the relaxed condition (165) are evaluated, per fibre shape; the relaxed condition holds at EVERY swept point of the fibre on **28 of 70** peels; **0** of the 96 confined-fibre points are even relaxed-bad; and `margin ≤ 0` is ASSERTED at `Π_x`/`Π_y`/`⟨M⟩` on the first swept point of each peel, histogram `{−3: 24, −2: 46}`, **0 shortfalls**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py support` | 0 s | ibid. *Step BE140* ((BE-141): the `RESEARCH-ARC.md` §4 support audit — all seven populations named with what each varies, what it holds fixed and which of its own claim's quantifiers it therefore reaches, plus the standing cap that every population is CONSTRUCTED and no figure is a class-level rate) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdegtwo.py validate` | 229 s | ibid. all six in one process — the landing gate; fits the 600 s foreground budget. Every rng is seeded from `bunif.SEED` (`20260902`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py support` | 0 s | `notes/pencil/workbook/bare-ext/BSCOND.md` §(K-bare-ext) *Step BE141* (direction BSCOND; (BE-142): the `RESEARCH-ARC.md` §4 support audit read at SOURCE via `inspect.getsource` — the global distinctness filter `len(set(pt.values())) != len(V)` asserted PRESENT in both `bearcase.sample_piece_config` and `bsharp.sample_piece_config_adj`; `binduc.assert_generic_star` asserted to test distinctness on EDGES only; `kbare_common.verify_pencil_witness` asserted to reject only ADJACENT coincidence, with a legal 3-edge-path witness whose two ENDS coincide accepted by both; and `bwin.resweep` measured at **0 of 60** end draws over a constructed coincident middle) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py incid` | 0 s | ibid. *Step BE142* ((BE-143): the incidence lemma at **80** constructed coincidence configurations over **20** shape-seeds — `p_{w₁} ∈ π_u`, `p_{w₂} ∈ π_v`, `p ∈ L`, `L = π_u ∩ π_v` and `ℓ_u ∩ ℓ_v = p` each asserted as an identity or incidence of SPACES, with `π₁ ≠ π₂` asserted at every one so the rows are NOT (BE-55)(iii)'s case; two of BWIN's twelve `wide` shapes fall outside the sampler's shape guard and are reported SKIPPED) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py cover` | 1 s | ibid. *Step BE143* ((BE-144): the coplanar-boundary lemma's five space identities — `span(ℓ_u ∧ ℓ_v) = Λ²σ`, `(Λ²σ)^{⊥K} = Λ²σ`, `λ^{⊥K} ∩ Λ²σ = q ∧ σ = ⟨ℓ_u, ℓ_v⟩`, `L ⊄ σ`, `q = ℓ_u ∩ ℓ_v` DERIVED from (BE-56)(ii) — at **60** synthetic `π₁ = π₂` trials, **60** synthetic ARBITRARY non-skew trials (the population that establishes *plane-agnostic*, since `σ` is no boundary plane there) and **60** configurations over the 20 real coincident shape-seeds, where `σ = p ∨ M` is asserted distinct from both boundary planes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py crit` | 0 s | ibid. *Step BE144* ((BE-145): both readings of the skewness criterion — `L ∩ π₁ = L ∩ π₂` and *`L` meets `π₁ ∩ π₂`* — asserted EQUAL to the skewness fact at **200/200** draws with `π₁ ≠ π₂`, non-skew at **0**; plus the `2 × 2` forcing table `(π₁ = π₂?, p₁ = p₂?)` **ENUMERATED**, mechanism 1 at 80/80 lines, mechanism 2 at 25 configurations over 5 shapes, and the `(=, =)` cell claimed a fortiori with no independent witness) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py pin` | 17 s | ibid. *Step BE145* ((BE-146): `𝒬` asserted to SPAN `Λ²K⁴`; then the free-`L` census — admissible `L` with `λ ∈ W^{⊥K}` at **0 of 120** for every `t = 1..5` and 120/120 at the vacuous `t = 0`, with `dim V = t − 1` asserted off the perp and `V = W` on it; then the coincidence equivalence *pinned at every admissible `L` ⟺ `W ⊆ Σ_p`* asserted at **60** configurations, **16** shape-seeds inside `Σ_p` and **4** outside, no middle mixed) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py law` | 57 s | ibid. *Step BE146* ((BE-147): the coincidence excess law, both branches — **80** abstract `W ⊆ Σ_p` and **80** abstract `W ⊄ Σ_p` with the pinning asserted at every / not every line through `p`, plus **80** real coincident configurations at which case (a) asserts `V = W`, `dim ρ̄₁ ≤ 3` and `excess = dim ρ̄₁ − 2`, and case (b) asserts `dim V = t − 1` and `excess ≤ max(0, dim ρ̄₁ − 3)`; census `{('a',2,0,0): 40, ('a',3,1,1): 16, ('a',3,2,1): 8, ('b',5,3,2): 16}`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py ident` | 143 s | ibid. *Step BE147* ((BE-148): **100** coincidence configurations through `coin_measure` — every assertion of (BE-54)(i)/(ii)/(iii), (BE-55)(i), (BE-144), (BE-56)(i), both (BE-147) branches and `W ∩ Z = ker(φ|_V)` — with `dim Z = 4` at **100/100**, the identity **and** (b1) at **all 80** rows with `dim ρ̄₁ ≤ 4`, the identity failing at **all 20** rows with `dim ρ̄₁ = 5` as (BE-56)(iv) requires, and `bwin.full_measure`'s own `(BE-56)(ii)` assert FIRING at **30 of 100**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py board` | 0 s | ibid. *Step BE147*, continued ((BE-148), the price and the board): seven populations named with what each varies, holds fixed and therefore reaches, plus the five standing caps — bwin's pendant-terminal cap, the sampler shape guard (two of BWIN's twelve `wide` rows outside it), no coincident row at `δ₁ = 4` (a THEOREM in case (a), not-found-under-cap in case (b)), no coincident middle claimed `δ₁`-attaining, and every figure a count over CONSTRUCTED populations) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bscond.py validate` | 229 s | ibid. all eight in one process — the landing gate; fits the 600 s foreground budget. Every rng is seeded from `bwin.SEED` (`20260829`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py graph` | 41 s | `notes/pencil/workbook/bare-ext/BARCH.md` §(K-bare-ext) *Step BE148* (direction BARCH; (BE-149): the identity `rho_bar_i cap Pi_x = phi_p(Gamma cap (Pi (+) Pi))` asserted as **SUBSPACES** at 99/99 with the clause <=> `phi_p`'s surjectivity, `Gamma` asserted UNCHANGED under moves of `p_x` inside its own fibre at 99/99, (BE-139)(i) reproduced through `bdegtwo.sharp_data`, and (BE-149)(v)'s three Klein-geometry facts — `Pi_x = Sigma_{p_x} cap Lambda^2 pi_x`, total singularity, (BE-115)(i)'s lift to rank 12 — asserted at 60/60 off the graphs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py two` | 13 s | ibid. *Step BE149* ((BE-150): the PATH bound `rho_bar(H;u,v) <= sum_P <l_e>` asserted as a subspace containment for both `(c_1,c_2)` and `(c_1,y)` at 99/99, giving `dim R <= dist_core(c_1,c_2)` against `dim A <= dist_core(c_1,y)`; the two-subspace certificate `(l_1 not in A) and (Pi_x cap R_0 = 0) => GOOD` fires at 63 of 99 — exactly the `dim A <= 5` rows — and is asserted SOUND at 63/63) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py cert` | 63 s | ibid. *Step BE150* ((BE-151): 99 configurations, 783 swept fibre points; the RELAXED certificate fires on 45 and NOWHERE on 54, the GRAPH certificate `dim Gamma_Pi <= 1` on 84 and on **39 of those 54** (18 at `dim A = 5`, 21 at `dim A = 6`); both asserted SOUND at every firing) |
| `python3 notes/scripts/w4/binsert.py routeb` | 330 s | `notes/pencil/workbook/K-ins--INSJOINT.md` §(K-ins) *Step INS4* (direction BINSERT; (INS-2)/(INS-3): **KT's route B fails at ALL 8 of (BE-5)'s hit seeds**, cap-free — all six `2x2` minors of route B's own criterion matrix vanishing IDENTICALLY on `Pihat(c)`, `rank<U, Lambda^2 Pihat(c)> = 1` at 8/8 — with DZ's two splits as corank-2 controls (0 route-A hits there); the `rho` edge-set identity, the pullback's legality as a `G'_B` witness, `rkA == rkB`, the pulled-back seed's target-rank and grid-vs-exact agreement are all ASSERTED, not argued) |
| `python3 notes/scripts/w4/binsert.py strata` | 65 s | ibid. *Step INS6* ((INS-5): the local-flat (`cycleflat`) stratum per index — target-**INCOMPATIBLE** at `index = 1` (0 of 20 legal witnesses across DZ's two splits reach `target(G')`) and target-**COMPATIBLE** at `index = 2` (8 of 9, every one a uniform failure); this is the row §(K-bare-ext) (BE-8)'s four-stratum table omits, and it is what confines the refutation to `corank(G') = 3`) |
| `python3 notes/scripts/w4/binsert.py combined` | 80 s | ibid. *Step INS5* ((INS-4): the **panel collapse** — `dim(Lambda^2 Pihat(b) + Lambda^2 Pihat(c)) = 3` and `rank<U, sum> = 1` at 8/8 hits against **5** and **4** at 19/19 non-hit target-rank controls, so `Pihat(b) = Pihat(c)` at every hit; the controls independently reproduce §(K-tight) *Step 2.6*'s *5 of KT's 6* at a different kernel, and every `Lambda^2` panel is asserted 3-dimensional) |
| `python3 notes/scripts/w4/insjoint.py uprime` | 149-153 s | `notes/pencil/workbook/K-ins--INSJOINT.md` §(K-ins) *Steps INS8/INS9* (direction INSJOINT; (INS-9)/(INS-10): `U'` for the **TWO**-vertex-deleted shared framework `G - v - a` -- the same construction as `binsert`'s `U` with the deleted vertex's two NEIGHBOURS `(a,b)` replaced by the deleted path's two ENDS `(b,c)`, so it is independent of `pt(a)`, which is what the joint sweep needs -- plus its corank identity `corank R(G) = s0' + dim U' - rank M'` with `M'` **3 x dim U'** and its middle row BILINEAR, CHECKED against the exact rank of `R(G)` at 48/48 sampled joint placements; `s0' = s0`, `dim U = 4 -> dim U' = 5`, `need = 2 -> need' = 3` at 8/8, all asserted per seed) |
| `python3 notes/scripts/w4/insjoint.py pairing` | 159-160 s | ibid. *Step INS10* ((INS-11): **THE MEASUREMENT** the `§(K-ins)` close-it cell asked for -- `rank<U', Lambda^2 Pihat> = 2` at 8/8 against `need' = 3`, so shape 4 is EXCLUDED at 8 of 8; `rank<U, Lambda^2 Pihat> = 1` is reproduced and **asserted equal to `breakhunt.pairing_rank`'s own return** at each seed, and the panel collapse is re-verified on the `pt(a)`-EXCLUDED reading of `Pihat(c)`, which is a sharper check than (INS-4)'s) |
| `python3 notes/scripts/w4/insjoint.py deficit` | 240 s | ibid. *Step INS11* ((INS-12): the DEFICIT-PRESERVATION inequality tested as its own sentence -- valid on 400 random `(U in U', L)` triples, **ATTAINED** on 200 constructed ones of the measured shape (the random family is *slack*, both pairings saturating at `dim L`, so it tests validity and NOT tightness), and **SATISFIED** on 200 constructed deficit-ZERO triples, so the bound does not reject an escape that exists; deficit `-1` at 8/8 hits against `+2` at 19/19 non-hit target-rank controls) |
| `python3 notes/scripts/w4/insjoint.py sweep` | 277-320 s | ibid. *Step INS12* ((INS-13): the DIRECT joint sweep -- 160 sampled `(pt v, pt a)` in `Pihat(b) x Pihat(c)` are all LEGAL pencil witnesses of `G` (so the domain is inhabited and the exclusion is not vacuous) and every one has exact rank 137 against `target(G) = 138`, with `rank M' = 2` at 160/160; **negative control**: the identical sweep at the non-hit target-rank seeds ATTAINS at 20/20) |
| `python3 notes/scripts/w4/insjoint.py dz` | 424-439 s | ibid. *Step INS13* ((INS-14): the *proved* claims (INS-9)/(INS-10) on a SECOND gadget -- 117/117 DZ seeds across 4 chains at `index = 1`, `corank(G') = 2`, varying the two axes the Q3 generator cannot (gadget, corank); both branches of `dim U' - dim U in {0,1}` witnessed. Also prints the **recorded observation** that at 3 of 117 draws a chain end of degree >= 3 has closed-star rank 2, where `hub_domain`/`panel_l2` return an arbitrary plane rather than the panel) |
| `python3 notes/scripts/w4/bseries.py peel` | 82 s | `notes/pencil/workbook/bare-ext/BSERIES.md` §(K-bare-ext) *Step BE163* (direction BSERIES; **(BE-164)**: the ONE-END peel `rho_1 = <l_u> + W'` with `W' = rho_bar_{w1,v}(H - u)` as an identity of SPACES at 64 guarded configurations, `W'` recomputed DIRECTLY on `H - u`; plus `Z = mu^perpK cap lambda^perpK` and the modular factorization `rho_1 cap Z = <l_u> + (W' cap Z)`, and the peel count `dim(W' cap <l_u>) = t' + 1 - delta_1` — every one ASSERTED, and the two-end Grassmann count of (BE-56)(i) shown to have NO one-end analogue) |
| `python3 notes/scripts/w4/bseries.py conf` | 42 s | ibid. *Step BE164* (**(BE-165)**: the TWO confinements the one-end geometry forces — `lambda` in `Lambda^2 pi_v`, `mu` in `Sigma_{p_v}`, both codimension 3 — both SELF-CONJUGATE, `Lambda^2 pi_v cap Sigma_{p_v} = Pi_v` exactly, and the sweep's survivor space `W' cap Lambda^2 pi_v cap Sigma_{p_v} = W' cap Pi_v`; asserted at 32 guarded rows and at 39 of 40 synthetic exact-Q flags off any graph) |
| `python3 notes/scripts/w4/bseries.py sweep` | 355 s | ibid. *Step BE165* (**(BE-166)**: the ONE-END RESWEEP — `W'` is INVARIANT under it, asserted as an identity of spaces at **256** resweep draws over 32 pieces, every draw re-gated after the end is replaced; the drawn `lambda`s span `Lambda^2 pi_v` EXACTLY and the `mu`s `Sigma_{p_v}` EXACTLY at 32/32, and the full two-dimensional kill is realized at 32/32) |
| `python3 notes/scripts/w4/bseries.py tools` | 22 s | ibid. *Step BE166* (**(BE-167)**: BSCOND's two tools tested for an INSTANCE — (BE-144) has NO OBJECT (no second leading line, 32/32) and (BE-147)'s cap NO INSTANCE (`l_u` not in `Sigma_{p_v}`, asserted 32/32); the tool that BREAKS is (BE-146)(i), the admissible `lambda`s spanning exactly `Lambda^2 pi_v` (dim 3) and never `Lambda^2 K^4`, at 30/30 synthetic flags) |
| `python3 notes/scripts/w4/bseries.py budget` | 277 s | ibid. *Step BE167* (**(BE-168)**: THE ONE-END EXCESS LAW `min dim(W' cap Z) = max(dim(W' cap Pi_v), t' - 2)`, `t' - 1` in the pinned case — **180 of 180 ABSTRACT rows** with `W` an arbitrary subspace of every dimension 0..6 in cases (a')/(b') and a planted (c'), the lower bound asserted at EVERY admissible pair of every row, plus 32/32 battery pieces) |
| `python3 notes/scripts/w4/bseries.py b1` | 75 s | ibid. *Step BE168* (**(BE-169)**: (BE-110)(i)'s corank identity at the CLEAN end, floor `max(0, delta_1 - 3)` against a series end's `max(1, .)`; `Pi_v = <l_e, l_e'>` determined by side 1 ((BE-105)(iv)); the no-peel habitat at 7/7 rows including all three (BE-45)(iv) rows; two hunts, both capped and both empty) |
| `python3 notes/scripts/w4/bseries.py board` | 0 s | ibid. *Steps BE169–BE170* ((BE-170)/(BE-171): the verdict, the re-scoping of (BE-58)(iv) to two items plus a corner, the prediction classified, the caps and the priced successors) |
| `python3 notes/scripts/w4/bseries.py validate` | 310 s | ibid. all eight in one process — the landing gate; **256 guarded configurations** gated by `one_end_measure`, every one through `assert_generic_star` AND `verify_pencil_witness` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --crit` | 6 s | `notes/pencil/workbook/bare-ext/BSTEER.md` §(K-bare-ext) *Step BE171* (direction BSTEER; **(BE-172)**: the REDUCTION -- `Pi_x = Sigma_{p_x} cap Lambda^2 pi_x` AND `Pi_x` TOTALLY SINGULAR (`Q == 0` and the polarized Klein form `B == 0` on it) asserted at 10/10 `delta_2 = 1` rows over three skeletons, so `rho_bar_2 <= Pi_x` at `rho_2 = 1` splits EXACTLY into `Q(w) = 0` AND `w ^ p_x = 0` AND `w in Lambda^2 pi_x` -- a PITCH condition first, not an incidence one) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --free` | 84 s | ibid. *Step BE172* (**(BE-173)**: the coordinator's stated reason -- *"no shared freedom"* -- tested as the claim about sampler support that it is, and REFUTED: at a FIXED bad plane with side 1 asserted byte-untouched, `rho_bar_2` takes **144 DISTINCT lines in 144 rows**, 48 at each of K4/prism/K33, a different line at every resweep. The freedom is total; the TARGET is empty) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --pitch` | 31 s | ibid. *Step BE173* (**(BE-174)**: the three conditions measured SEPARATELY at 56 `delta_2 = 1` R-node rows with side 1 asserted BAD at every one -- `Q(rho_bar_2) = 0` at **0/56**, the line through `p_x` at **0/56**, the line inside `pi_x` at **0/56**, containment **0/56** -- all three failing INDEPENDENTLY, with (BE-172)'s split asserted as an `iff` pointwise so it cannot drift from the containment it decomposes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --habitat` | 0 s | ibid. *Step BE174* (**(BE-175)**: the PROOF, by construction rather than sampling -- (BE-45)(i)'s series-end hinge lands in `Pi_x` FREE by (CH-1), so the containment is automatic at `deg_2(x) = 1`; `rnode_shaped` REJECTS `deg_2(x) = 1` as an S-node at **12/12** constructed pendant shapes; (BE-105)'s bad plane needs `deg_1(x) = 1`; together `deg(x) = 2`, where NEITHER side is R-node-shaped at **6/6** full peels and the flag is DETERMINED by its own 3-point star -- jointly unsatisfiable) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --snode` | 1 s | ibid. *Step BE175* (**(BE-176)**: the mechanism measured just OUTSIDE the habitat -- one NAMED constructed S-node peel (side 1 the 5-path, side 2 a pendant 2-path into a doubled arc; `deg(x) = 2`, `deg_2(x) = 1`, `rnode_shaped(side2)` FALSE), where the forced hinge is asserted in BOTH `rho_bar_2` and `Pi_x` and `c_2(Pi_x) >= 1` at **9/9** rows, against `c_2(Pi_x) = 0` at ALL 56 R-node rows. DISCLOSED as outside (E4)'s habitat, so NOT a refutation of (BE-E4')) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --bound` | 0 s | ibid. *Steps BE176–BE177* (**(BE-177)**: the second count -- **72** constructed peels with a side-2 series end at `x` whose `x`-neighbour is MOVABLE, `delta_2` census `{2: 36, 3: 36}`, **minimum 2** asserted, so `delta_2 = 1` is not reachable that way and `rho_2 = 1` at a series end needs an IMMOVABLE hub neighbour, i.e. `deg(x) = 2` again; plus the board and the E-rider) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --support` | 0 s | ibid. (the `RESEARCH-ARC.md` section 4 support audit: six populations with what each VARIES, HOLDS FIXED and therefore REACHES -- including the one sentence it exists for, that the verdict rests on a PROOF (`habitat`) plus a census (`pitch`) and NOT on the census alone, since with freedom this large a census would leave the clause one lucky draw from death) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsteer.py --validate` | 120 s | ibid. all six in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgprop.py geom` | <1 s | `notes/pencil/workbook/bare-ext/BGPROP.md` §(K-bare-ext) *Steps BE180–BE181* (direction BGPROP; **(BE-181)(i)/(BE-182)**: the `K^4` facts read OFF the graphs entirely -- Lemma A's dichotomy (`{p : u in Sigma_p}` recovered as the SUBSPACE `<a,b>` at 60/60 decomposable draws and EMPTY at 60/60 non-singular ones), `Pi_p = Sigma_p cap Om^perp` asserted as a subspace at 60/60 draws off the line with the degenerate `p` ON the line exhibited at 60 CONSTRUCTED draws, `Sigma_p` totally singular (`Q = 0` and `B = 0`) at every draw, and (BE-149)(v)(b)'s lift to alpha-plane PRODUCTS re-asserted at rank 12) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgprop.py reduce` | 10 s | ibid. *Steps BE180/BE183/BE184* (**(BE-181)(ii)**, **(BE-184)**, **(BE-185)**: on BARCH's own 99 configurations and 783 swept fibre points -- `Pi_x(p) = Sigma_p cap Om^perp` and `Gamma_Pi(p) = Gamma_Om cap (Sigma_p (+) Sigma_p)` asserted as SUBSPACE identities at 783/783 by two independently computed cuts agreeing with `barch.gamma_cut`'s rank at every point; `dim Gamma = dim A + dim R_0` at 99/99; the extension bound and the codimension-6 floor at 783/783. `g_Om` census `{2:2, 3:17, 4:22, 5:15, 6:18, 7:15, 8:7, 9:3}`, fibre shapes `A^3` 72 / plane `pi_{c_1}` 27) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgprop.py crit` | 55 s | ibid. *Steps BE182/BE183/BE185* (**(BE-183)**, **(BE-184)**, **(BE-186)**: the incidence bound computed per configuration -- properness PROVED class-uniformly at **53 of 99** (sweep-consistent 53/53), `Delta_Om = 0` at 70/99, `g_Om >= 8` PROVING the certificate dead at **10 of 99** (sweep-consistent 10/10) so (BE-149)(v)'s lemma is REFUTED, the sharpened floor `>= 2` at every swept point of exactly the 15 non-firing configurations, and the reframe: the containment FORCED at 80/80 with `rho_i = 6`, `dim Gamma_Pi >= 2 <=> Pi_x <= rho_bar_i <=> rho_i = 6` at 783/783, true BAD 0 of 120. **CAP**: `dim X_1`'s proportional part over a six-point lambda grid) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgprop.py validate` | 66 s | ibid. all three in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brankv.py ceil` | 51 s | `notes/pencil/workbook/bare-ext/BRANKV.md` §(K-bare-ext) *Step BE188* (direction BRANKV; **(BE-189)**: the two proved ceilings `rho_i <= 1 + dim A_sharp` and `rho_i <= dist_{side_i}(x,y)` asserted at 783/783 on BARCH's own 99 configurations, with BOTH clause conjuncts read separately -- containment 120, `rho_i = 6` 120, **violation 0** -- plus the `dist` census at the containment points (`{8: 72, 9: 48}`), `dim A_sharp = 6` at 120/120, (BE-190)'s combinatorial exclusion measured (9 of 99 configurations have `c_j ~ y`, containment at 0 of their points), `q_y in pi_x` at **2 of 783** so (BE-193)'s condition is proper AND inhabited, and the coverage price: **15 of 99** configurations at `dist(x,y) <= 3`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brankv.py arc` | <1 s | ibid. *Steps BE189–BE190* (**(BE-190)**, **(BE-191)**: the arc theorems checked OFF the graphs -- the collinear collapse at 60/60 with a non-collinear control at 60/60; the arc-3 Gram rank 2 with a single off-diagonal entry at 60/60, its RADICAL asserted to be the MIDDLE hinge and the isotropic cone asserted to be exactly `a c = 0`; the coplanar branch totally singular and equal to `Lambda^2 tau` at 60/60. **The radical form REPLACES a first draft whose assert was VACUOUS** -- it drew random 2-spaces, which are never isotropic, `RESEARCH-ARC.md` section 4) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brankv.py hunt` | 3 s | ibid. *Steps BE191–BE192* (**(BE-192)**: the constructed short-arc family -- the axis `bline.longcore_library`'s own docstring says it never moves -- planted at (BE-191)'s forced incidences, its arc-3 span asserted totally singular and equal to `Lambda^2 pi_x` at 118/118; then **the GATED test**: 3 composite peels through `bline.legal_peel` (every (CH-1) hypothesis on `H`, `x !~ y`, both terminals hubs, side 2 `rnode_shaped`) at `binduc.flat_config` configurations, giving `c_i(Pi_x) = 2` **and** `rho_i = 3` at **24 of 24** -- the POINTWISE clause REFUTED -- with `q_y in pi_x` asserted at every violation. The 118 bare-side rows are DISCLOSED as not (CH-1)-gated and are not the finding) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brankv.py validate` | 53 s | ibid. all three in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/blongarc.py form` | <1 s | `notes/pencil/workbook/bare-ext/BLONGARC.md` §(K-bare-ext) *Steps BE195-BE197* (direction BLONGARC; **(BE-196)**, **(BE-197)**, **(BE-198)**: the arc BAND (`B(l_k,l_k) = B(l_k,l_{k+1}) = 0`) asserted at 75/75 arcs of lengths 2..6 with EVERY consecutive pair asserted to span a totally singular 2-space, 225/225 -- CONSTRUCTED over the whole pair family; the arc-4 Gram identities `det = (ac)^2` and `rank = 2 rank(Y)` at 60/60 with the rank asserted EVEN and `a = 0`/`c = 0` asserted EQUIVALENT to the coplanarity of four CONSECUTIVE arc bodies; **the dispatch's question answered NO** -- `rank(B|_U) = 4` at 60 of 60 generic draws with `rad(U) = 0`; and the UNCONDITIONAL hyperbolic splitting `U = <l_1,l_2> + <l_3,l_4>` at 30/30 with **300 CONSTRUCTED ruling members** each asserted totally singular and inside `U`, the two rulings meeting in a line at 150/150) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/blongarc.py perp` | 1 s | ibid. *Steps BE198-BE199* (**(BE-199)**, **(BE-200)**: `Pi_x <= U cap l_j^perp` with `dim = 3`, `rad = <l_j>` and `rank = 2` at 40/40; the arc-4 candidate list asserted to be EXACTLY TWO, ENUMERATED over 30 points of `P^1` per draw with the cone asserted `= {al ga = 0}`; the identity `a l_4 - b l_3 = p_z ^ (a p_y + b p_w)` and the forced `q_z in pi_x` plus `coplanar(q_x,q_w,q_z,q_y)` at 40/40; the containment locus asserted EMPTY at a generic arc-4 draw over **960/960** swept second star points; then **the GATED arc-4 test** -- 3 composite peels through `bline.legal_peel` at `binduc.flat_config` configurations, every one asserted to carry an arc of length exactly 4, giving `c_i(Pi_x) = 2` **and** `rho_i = 3` at **24 of 24** with `q_z in pi_x` at 24/24, so the POINTWISE clause is REFUTED at arc 4 as well. CAP: the witness is FULLY PLANAR, one skeleton, 3 peels) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/blongarc.py ladder` | 1 s | ibid. *Steps BE200-BE201* (**(BE-201)**, **(BE-202)**: the MASTER INVARIANT `dim(U cap alpha_x) = max(1, min(n,6) - 3)` asserted at every arc length 2..7, 24 draws each; `dim Ubar = min(n,6) - 2`; the CONSTRUCTED cone census of `Ubar` -- 1 line at n = 2,3, **2 lines at n = 4**, a CONIC at n = 5 (>= 5 members BUILT per draw from the rational point `l_2` by the secant parametrization) and a quadric at n >= 6 -- with the binary case counted in closed form by an exact rational-square discriminant test; the determinantal readings `rank([l_1..l_n] ++ alpha_x)` and `rank([l_1..l_n, l_{j'}])`, the latter `n + 1` at n <= 5 and `6` at n >= 6; and the containment verdict asserted to flip **exactly** at n = 6, 144/144. **The boundary `|arc| = 6` is (BE-189)(iii)'s own threshold**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/blongarc.py pop` | 49 s | ibid. *Step BE202* (**(BE-203)**: the closure PRICED on BARCH's own 99-configuration / 783-point population -- the per-configuration `dist` census reproduced identically (`{2: 9, 3: 6, 4: 21, 5: 12, 6: 21, 7: 12, 8: 12, 9: 6}`), `dist = min_j |arc_j|` **asserted** at every configuration, coverage **15 of 99** at arc <= 3 / **36** at arc <= 4 / **48** at arc <= 5, `dim U = min(|arc|, 6)` at 783/783, properness WITNESSED (`l_{j'} in U` at **0 of 378** arc-<=5 points and at **405 of 783** overall -- exactly the `dist >= 6` points), BOTH clause conjuncts read (containment 120, **violation 0**), and the (BE-189)(ii) ceiling re-asserted at every point so the population identity with BRANKV's is CHECKED) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/blongarc.py validate` | 51 s | ibid. all four in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/befourp.py arith` | 0 s | `notes/pencil/workbook/bare-ext/BEFOURP.md` section (K-bare-ext) *Steps BE203-BE204* (direction BEFOURP; **(BE-204)**, **(BE-205)**: EXHAUSTIVE over all 6 400 tuples, no sampling and the seed printed UNUSED -- (BE-162)(iii)'s **245** (BE-E4') escapes reproduced and censused by `min delta_i` (`{1: 170, 2: 68, 3: 7}`), firing-side `rho_i` (`{2: 120, 3: 108, 4: 72, 5: 30}`), other-side `e_j`, `(c_1,c_2)` (the `(2,2)` corner **85**) and `e_1+e_2`; every escape asserted to have `rho_i <= 5` at every firing side, so a (BE-E4') violation IS a (PENCIL-SATURATES) violation there, with (PENCIL-SATURATES) => (BE-E4') at 0 escapes and (BE-104)(i)'s witness `(5,3,0,0,5,3,2,0)` asserted both-flexible, clause-violating and (BE-E4')-satisfying; the 25-cell `(BE-F_f)` x `(BE-G_g)` grid ENUMERATED, minimal sufficient pairs asserted to be `(2,4)/(3,3)/(4,2)/(5,1)/(6,0)` i.e. `f+g >= 6`, with `(BE-F_5)` alone leaving 10 and `(BE-G_1)` alone 165; and the `dist` reading -- `min(rho_1+rho_2) = 6` but `min max_i rho_i = 3` over the 1 835 satisfying firing tuples, so (BE-189)(iii)'s PER-SIDE threshold does not transfer -- plus `e_i = 4` at all 540 tuples with `rho_i = 6` at every firing side. Every headline an `assert`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/befourp.py gated` | 10 s | ibid. *Step BE207* (**(BE-208)**: SIDE 2 measured for the FIRST time at BRANKV's (BE-192) gated arc-3 family and BLONGARC's (BE-200)(iv) gated arc-4 family -- both constructions re-issued VERBATIM (`bline.legal_peel` + `binduc.flat_config`, 3 peels x 8 draws each, 24 + 24 points), with a SCOPE CHECK side 1 never needed: the two side edge sets asserted to PARTITION `H` and `bpeel.delta_pair`'s own split asserted to REPRODUCE them. Result `rho = (3,3)`, `c(Pi_x) = (2,2)`, `e = (1,1)`, (BE-E4') margin **-2** at 24/24 and 24/24, with `(delta_1,delta_2)` in `{(1,3),(2,3),(3,3),(4,3)}` so BOTH sides flexible at every one -- **and `flag_frame` None at 48/48**, so the rows are REPORTED and NOT a refutation, the disposition (BE-110)(iv) gave its own `rho_i = 4` hit) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/befourp.py peel` | 47 s | ibid. *Steps BE205-BE206* (**(BE-206)**, **(BE-207)**: (BE-118)(ii)'s `bproper.plant_peel` construction re-run verbatim, 21 rows, `flag_frame` non-None ASSERTED at every one; `alpha_x` built BLONGARC's way and asserted EQUAL to `bsatur.sigma_at(p_x)` -- two names, ONE space; (BE-110)(i)'s corank identity re-asserted at every firing side (`dim(rho_bar_1 cap Sigma_x) = 3` at 21/21) together with the new exact grading `e_i = dim(rho_bar_i ^ p_x) + [Sigma_x <= rho_bar_i]` (grading `1` at 21/21, so `e_1 = 2`); hence `(BE-F_5)` and `(BE-F_6)` FALSE in the regime at a LANDED witness; and side 2 measured for the first time -- `rho_2 = 3`, `c_2(Pi_x) = 0`, `e_2 = 3` at 21/21, so (BE-E4') HOLDS at 21/21 with margin `+1`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/befourp.py validate` | 58 s | ibid. all three in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgtwoa.py arith` | <1 s | `notes/pencil/workbook/bare-ext/BEFOURP.md` section (K-bare-ext) *Steps BE209/BE212/BE214/BE215* (direction BGTWOA; **(BE-210)**, **(BE-213)**, **(BE-215)**, **(BE-216)**: EXHAUSTIVE over all 6 400 tuples, no sampling and the seed printed UNUSED -- the ambient cap `c_j(Pi_x) <= dim Pi_x = 2` asserted, hence `e_j >= rho_j - 2` at 6 400/6 400, `(BE-G_2)` asserted TRUE at the **2 124** firing tuples with `rho_j >= 4` and FALSE at all **250** with `rho_j <= 1`, and the restricted repair asserted **EQUIVALENT** (not merely sufficient) to `(BE-G_2)` at all **3 375** firing tuples; then the missing Grassmann floor `c_i >= rho_i - 4` -- only **3 600** of the 6 400 tuples realizable, **2 800** not -- with all **245** escapes asserted floor-legal and the 25-cell frontier grid asserted IDENTICAL cell by cell under both spaces, minimal members `(2,4)/(3,3)/(4,2)/(5,1)/(6,0)` asserted unmoved; each `g >= 2` frontier member asserted to IMPLY `(BE-G_2)`; `e_j <= 1` asserted to occur at NO tuple with `rho_j >= 4`; and the replacement `e_i = rho_i - 2` at every firing side with (BE-E4') asserted at all **1 575** firing both-flexible tuples having `rho_1 + rho_2 >= 8`, the escapes' own sum census `{3:8, 4:32, 5:76, 6:85, 7:44}` asserted to MAXIMUM 7. Every headline an `assert`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgtwoa.py rungs` | <1 s | ibid. *Steps BE210-BE211* (**(BE-211)**, **(BE-212)**: the realizable range and the grading, **CONSTRUCTED in exact Q from the named basis `e_1..e_4` -- nothing sampled**, which is the point: a random 2-space is never isotropic, the vacuous-assert trap of `RESEARCH-ARC.md` section 4 that fired at BRANKV and at one of BEFOURP's own drafts. `Sigma_x = p_x ^ K^4` asserted dim 3 and **TOTALLY SINGULAR** (Klein form asserted `0` on its basis AND every pairwise sum, one distinct value), `Pi_x` asserted dim 2 and inside it at codimension 1; the six subspaces of `Sigma_x` up to `(dim, dim cap Pi_x)` each BUILT and extended by complement basis vectors to **23** shapes, every one asserted to be the intended shape, with rank-nullity for `q_hat` re-asserted at 23/23; the realizable range asserted to be EXACTLY `[max(0, rho-4), min(2, rho)]` rung by rung, so `c_j = 0` is asserted **0-realizable** at `rho_j >= 5` and `c_j = 2` **forced** at `rho_j = 6`; and (BE-206)'s grading asserted to FAIL at **8 of 23** shapes, every failure asserted to have `c < 2`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgtwoa.py hunt` | 191 s | ibid. *Step BE213* (**(BE-214)**: THE KILL. `bproper.plant_peel` re-run with **exactly one axis moved** -- the skeleton profile length, which `PEELJOBS` and `bline.legal_peel` both hardcode at 3 -- at profile 4 and 5, side 1 the bucket-A piece `2 pendants + theta(3,3,3)`, giving `rho = (2,6)`, `c(Pi_x) = (1,2)`, `e = (1,4)`, `delta = (2,6)` at **4 of 4** peels on TWO skeletons and THREE hub pairs, with the whole `bline.legal_peel` gate set asserted at every one -- `hcard_ok`, min degree `>= 2`, girth `>= 4`, `x !~ y`, both terminals hubs of `H`, side 2 `rnode_shaped`, the two sides asserted to PARTITION `H`, `verify_pencil_witness`, **`flag_frame` asserted NON-None**, and `delta_1, delta_2 >= 1` -- so `(BE-G_2)` is asserted FALSE **inside** the generic flag regime; the mechanism asserted to be **(BE-175)(i) itself**, `deg_1(x) = 1` and `ell = p_x ^ p_c` asserted in `rho_bar_1` AND in `Pi_x` separately; the firing side asserted to be side **2** (a side-1-firing witness would exhibit BEFOURP's configuration, not the asymmetry) and `rnode_shaped(side 1)` asserted **False**; then the **90-row** in-regime census (2 skeletons x 5 hub pairs x 3 profile lengths x 6 bucket-A pieces, one seed each) with `(BE-G_2)` failing at **5** firing both-flexible rows and **(BE-E4') failing at 0**, the latter asserted as a GUARD because a failure there would be a strictly bigger claim than this direction makes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgtwoa.py validate` | 191 s | ibid. all three in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bnonuni.py map` | 56 s | `notes/pencil/workbook/bare-ext/BNONUNI.md` section (K-bare-ext) *Step BE217* (direction BNONUNI; **(BE-218)**: the PROFILE AXIS. `delta_2` for the subdivided skeleton asserted QUANTIZED to `{0, 3, 6}` along the UNIFORM profile axis every landed driver varies, at `plen` 1..7 on BOTH skeletons and EVERY non-adjacent hub pair -- which is why BGTWOA's 90-row census has `rho_2 in {0,3,6}`; then EXHAUSTIVE over **all 512** profiles with entries in `{2,3}` at each of the 6 (skeleton, pair) cases, `delta_2` asserted to reach EVERY value in `{0,1,2,3}` with census `{0:466, 1:36, 2:9, 3:1}`, and the closed form `delta_2 = max(0, #{length-3 branches} - 6)` asserted at all **3 072** profiles. Plus the length-1 rung MEASURED as a PARTIAL exclusion -- topologically legal at every peel job, placed by `bproper.plant_peel` at **1 of 6** (job, seed) pairs at 40 tries, asserted NEITHER 0 NOR 6, so the claim is *reachable and unreliable*, not *excluded*. **CAP: 3 jobs x 2 seeds x 40 tries** for that last figure) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bnonuni.py arith` | <1 s | ibid. *Steps BE218/BE219/BE222* (**(BE-219)**, **(BE-220)**, **(BE-223)**: EXHAUSTIVE over all 6 400 tuples, no sampling and the seed unused. The HYPOTHESIS-FREE rewriting `e_1 + e_2 >= 4 <=> c_j(Pi_x) <= rho_1 + rho_2 - 6` (and `<=> rho_1 + rho_2 >= 8` when both sides fire) asserted tuple by tuple against `barch.e4` at all **3 375** firing tuples, hence (BE-E4') asserted **FALSE at all 297** firing tuples with `rho_1 + rho_2 <= 5`, all 297 asserted Grassmann-floor-legal; at `a_1 = a_2 = 0` and `delta_1 + delta_2 >= 6` the clause asserted **IDENTICAL** to the `Pi_x` obligation `barch.violates(c1,c2,2,d1,d2)` at all **120** such firing tuples, and asserted FALSE at all **35** with `delta_1 + delta_2 <= 5` where the obligation HOLDS at 20; the **1 270** relaxation tuples (clause true, obligation false) each asserted to carry `a_1 + a_2 > 0`, to break the `Lambda^2 K^4` inequality, and to have `min(delta_1+delta_2,6) + a_1 + a_2 > 6` so the composite CANNOT attain there, with the **688** attainment-compatible firing tuples asserted to split **538** clause-equals-obligation / **150** clause-strictly-stronger and nothing else; (PENCIL-SATURATES) asserted to imply the obligation at all **324** `a = 0` tuples with the converse failing at 98; plus (BE-216)(ii)'s escape census `{3:8, 4:32, 5:76, 6:85, 7:44}` and (BE-153)(ii)'s `a = 0` figures REPRODUCED, and an F13 negative control asserting the two conditions differ at 1 420 firing tuples, 1 400 at `a > 0` and the other 20 all at `delta_1 + delta_2 <= 5`. Every headline an `assert`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bnonuni.py hunt` | 91 s | ibid. *Steps BE220-BE221* (**(BE-221)**, **(BE-222)**: THE KILL. `bproper.plant_peel` re-run with **exactly one axis moved** -- side 2's branch PROFILE, from the hardcoded uniform `[3]*n` (`delta_2 = 3`) to `[2,2,3,3,3,3,3,3,3]` (`delta_2 = 1`) by (BE-218)'s closed form -- side 1 being BEFOURP's own (BE-118)(ii)/(BE-207)(i) firing piece BYTE-UNCHANGED, giving `rho = (4,1)`, `c(Pi_x) = (2,0)`, `e = (2,1)`, `delta = (2,1)`, `a = (2,0)` and `e_1 + e_2 = 3 < 4` at **14** refuting rows of **42** fully-gated firing in-regime rows. The gate set is `bline.legal_peel`'s OWN, CALLED rather than re-implemented, plus `verify_pencil_witness`, `flag_frame` asserted NON-None, `delta_1, delta_2 >= 1`, `deg_1(x) = 1` (a series end, so (BE-175)(i) gives `c_1(Pi_x) >= 1` free), and a SCOPE CHECK asserting the two sides both PARTITION `H` and are DISTINGUISHABLE BY EDGE COUNT so the per-side numbers cannot be swapped. `rho_i = delta_i + a_i` is MEASURED PER ROW and REPORTED, never assumed -- **4 of the 14** carry it at both sides, so they are inside `barch.all_tuples`' space, which is (BE-208)(ii)'s second disqualifier; the other 10 are printed marked False. Then the boundary asserted EXACT IN BOTH DIRECTIONS over the 42 rows: every `rho_1 + rho_2 <= 5` row FAILS and every `rho_1 + rho_2 >= 6` row HOLDS, with the `delta_2 = 3` column reproducing (BE-207)(ii) (`e = (2,3)`, margin `+1`) as the negative control on the construction. **CAPS: 2 skeletons, 7 side-1 pieces, 1 hub pair per job, `delta_2 in {1,2,3}`, 2 seeds, one canonical profile per `delta_2`; and `deg_1(x) >= 2` on the firing side is UNREPRESENTABLE, `plant_peel` returning None unless `deg_1(x) = 1`**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bnonuni.py validate` | 147 s | ibid. all three in one process -- the landing gate. **FITS the 600 s foreground ceiling**, so this driver adds NO over-ceiling case to section 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --arith` | 0 s | `notes/pencil/workbook/bare-ext/BFOUR.md` §(K-bare-ext) *Step BE155* (direction BFOUR; **(BE-156)**: the CONTAINMENT THEOREM by EXHAUSTION over all 6 400 tuples — every one of the **535** (E4)-violating tuples is a (PENCIL-SATURATES-CHART) counterexample, **535/535 ASSERTED**, so the (BE-154)(iv) hunt is a STRICT SUB-HUNT of one already run at 0/772; the `Pi_x` margin histogram `{0: 150, 1: 234, 2: 151}` making **385 of 535** also [MARGIN] shortfalls and only 150 clean, 50 attaining; exactly **3** tuples reachable at the sweep's own side-2 signature, all forcing `rho_bar_1 = Pi_x` at `rho_1 = 2`; plus BARCH's 970 / 0 / 0 / 287 REPRODUCED as the divergence guard) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --charta` | 505 s | ibid. *Steps BE156–BE157* (**(BE-157)**/**(BE-158)**, half A: 204 composite chart points over 34 peels, both sides measured, the lean per-side row CROSS-ASSERTED against `bsatur.row_of` plus the three margin controls at 34/34 peels; side 2's signature the single value `(delta_2, a_2, rho_2, c_2) = (3,0,3,0)` at 204/204; `c_1(Pi_x) <= dim Gamma_Pi` ASSERTED 204/204 and the exact (BE-149)(i) identity 204/204; 0 (E4) falsifiers) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --chartb` | 504 s | ibid., half B: 207 points over 36 peels reaching the **three fibre shapes** the long-core library cannot (plane `pi_{c1}` 18, plane `pi_x` at `k >= 3` 10, the line 6); same single side-2 signature at 207/207, the bound 207/207, the identity 147/147 at its `k = 2` points, 0 falsifiers. **Union with half A is exactly (BE-136)'s 411/411 over 70 peels**, hypothesis met 72x, certificate firing 375/411, identity 351/351 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --gen` | 38 s | ibid. *Step BE158* (**(BE-159)**: the GENERATOR AUDIT, `RESEARCH-ARC.md` section 4's RPOOL sharpening — `sweep_points`' two EXPOSED side-2 axes `skname` x `xy` give ONE signature over all 12 realizing (skeleton, hub-pair) combinations, so moving them changes NOTHING; the HARDCODED `pr = [3]*n`, reached through `bproper.free_peel`, moves `e_2` through **0 / 3 / 4**, and `e_2 = 0` at `pr = [2]*n` is exactly what (BE-154)(iii)'s falsifier criterion needs) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --wit` | 3 s | ibid. *Step BE159* (**(BE-160)**: **§(K-bare-ext) (E4) IS FALSE**. BSATUR's own `K4(5,3,3,3,3,3)` witness MEASURED at `e = (3,3)`, upgrading (BE-153)(iii) from asserted-at-its-own-numbers, 5/5 draws; then the same generator ONE PARAMETER ALONG, `K4(5,2,2,2,2,2)` reflagged, giving `(delta,a,rho,c)(Pi_x) = (5,0|0,0|5,0|2,0)`, `e = (3,0)`, `e_1+e_2 = 3 < 4` at 7/7 draws — girth 6, `hcard`, `rnode_shaped(side2)`, `verify_pencil_witness`, `deg_1(x) = 1`, F13 control `c = 1 < 2`, margins `Pi_x`/`Pi_y`/`<M>` = 0/-1/-1, `a_1 = a_2 = 0`, and the quotient `(rho_1+rho_2+Pi_x)/Pi_x` at dimension 3 < 4 so (E4)'s OWN *equivalently* reading fails too — every one an `assert`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --repair` | 31 s | ibid. *Steps BE160–BE161* (**(BE-161)**/**(BE-162)**: the `delta_2` LADDER at three skeletons, 57 rows over 12 profiles — `delta_2 = 0/1/2/3` giving `e_2 = 0/1/2/3` and `e_1+e_2 = 3/4/5/6`, (E4) failing at every `delta_2 = 0` rung (15 rows) and holding at every `delta_2 >= 1` rung (42 rows), **TIGHT at `delta_2 = 1`** — so the refutation is CONFINED to (BE-22)(vi)'s proved rigid-side collapse; and the repair **(BE-E4')** = (E4) + `delta_i >= 1` leaving **158** escapes of 6 400 with **all 158** at `min(delta_1, delta_2) = 0` ASSERTED, separating tuples 1160, `Pi_x` violations at `a_1 = a_2 = 0` still 0) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --support` | 0 s | ibid. (the `RESEARCH-ARC.md` section 4 support audit: five populations, each with what it VARIES, what it HOLDS FIXED and which quantifier of its own claim it therefore reaches — including the one sentence the audit exists for, that `bdegtwo.run_direct`'s 0/772 and `barch.run_cert`'s 663 firings are both true of every draw those runs made and both hold side 2 at a single point of its parameter space) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bfour.py --validate` | 268 s | ibid. six modes in one process — the landing gate; **`chart` runs at a 70-point SAMPLE here and says so in its own output** (section 0's sixth over-ceiling case), so the 411-point figures come only from `--charta` + `--chartb` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py arith` | 0 s | ibid. *Steps BE151–BE152* ((BE-152)/(BE-153): EXHAUSTIVE over all 6 400 tuples — the per-side floor family leaves 313/164/74/24/0 escapes at `f = 2..6`, the two-sided **(E4)** leaves **0**, `PS => (E4)` with 0 counterexamples, 970 separating tuples, 0 attaining `Pi_x` violations under (E4), the 287-escape corner patch, and (BE-104)(i)'s own witness satisfying (E4). No sampling, no seed used) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py support` | 0 s | ibid. *Step BE154* ((BE-155): the `RESEARCH-ARC.md` §4 support audit read at SOURCE — `bsigma.sample_side_config`'s independent-set guard, `binduc.assert_generic_star`'s edge-only distinctness, `bimage.pt_in`'s width 4 and `bimage.span`'s `d == 6` special case all asserted present, plus the per-mode can/cannot-see reading. Discloses that no geometric mode varies `k`: every row is `k = 2`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/barch.py validate` | 117 s | ibid. all five in one process — the landing gate; fits the 600 s foreground budget. Exact Q; the single seed is `20260902` (`bunif.SEED`), printed by every sampling mode (`arith` prints it and does not use it) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --validate` | 10 s | `notes/pencil/workbook/K-mech.md` §(K-out) *Steps O52–O57* (direction OBAR): the machinery — `B(x,y) = <x,star y> = <star x,y>`, `star^2 = id`, `star` orthogonal (200 draws) — and **(OC-57)** asserted at 21 attachment draws with `A` random of **every** dimension `0..6`, the identity's own quantified variable over its full range |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --admis` | 33 s | ibid. *Step O52* (**(OC-56)**: the U3 admissibility gate, NEGATIVE at 18/18 seeds — `bc` not an edge of `G` with `dist_H(b,c)` in {3,4,5,6}, `pt(b)`/`pt(c)` both OFF the meet line `M`, and `H` itself min-degree `>= 2` so the suspected degree-1 hazard does not arise) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --onerow` | 55 s | ibid. *Steps O53–O54* (**(OC-57)**/**(OC-58)**: the bar along `M`, corank jump `= [V_bc perp_B C(M)]` and "bar in a support" the SAME predicate as (T3)'s `critA or critB`, at 18/18 — with three controls, a redundant generalized bar firing the indicator POSITIVE at 18/18, a genuine redundant line at 5/18, a random line negative at 18/18) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --hinge` | 45 s | ibid. *Step O55* (**(OC-59)**: the five-row hinge reading — jump `= 6 - dim(V_bc + <C(M)>) = 2` with the hinge ALWAYS in the support, 18/18, so U3's non-existence statement is FALSE pointwise under that reading) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --conic` | 33 s | ibid. *Step O56* (**(OC-60)**: `star(r)` inside the 3-space `V_bc^{perp B}`, `Q(star r) = Q(r)`, `rank B\|V_bc^{perp B} = rank B\|V_bc` reproducing §(K-Delta) (M1)'s 3-or-2 dichotomy — 3 at 13/18, 2 at 5/18 on the `k = 3` serial chain — and `C(M) perp_B V_bc` equal to `C(M) prop star(r)` at 18/18, a second r-side derivation of (T3); the SIGNATURE varies within one shape, so it is not combinatorial) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/obar.py --splits` | 439 s | ibid. all of *Steps O52–O57* with the **SPLIT** varied rather than held — the `RESEARCH-ARC.md` §4 BSATUR sharpening applied to this direction's own population: all 48 eligible splits attempted over 4 shapes, 36 with a usable target-rank seed in a 12-wide window (the other 12 reported under cap), `dist_H(b,c)` in {3,4,5,6,7,9}. The only mode near the 600 s foreground budget, and a single run rather than chunked |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ogeom.py --bound --dom --core --cert` | 288 s | `notes/pencil/workbook/K-mech.md` §(K-out) *Steps O42–O45* (direction OGEOM; (OC-45) the `ℓ ≤ 5` + bridgeless class-shape check that turns `sigz.k4_stratum`'s `{1..5}^6` from a cap into a theorem (re-enumerated at `{1..12}^6`, 877 = 877); (OC-46) restriction-dominance, 1482 + 222 extensions, 0 failures; (OC-47) the live-core reduction; (OC-49) the census — 271 974/271 974 pairs settled, and (OC-39)'s 3 324 + 44 = 3 368 pairs shown to lie in exhausted cells) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ogeom.py --hunt` | 357 s | ibid. *Step O45* ((OC-48): the exhaustive iso-reduced live-core hunt at `n(F°) ∈ {2,3}` (all `\|E°\|`) and `n(F°) = 4` (`\|E°\| ≤ 8`) — 21 086 classes here, all free, **0 candidates**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/ogeom.py --huntn 5 8 8 <PART> 3` | 318 s each | ibid. *Step O45*, the `n(F°) = 5`, `\|E°\| = 8` cell in three deterministic slices (70 174 classes, all free) — the parts together with the two rows above make the pass's **91 260** cores |
| — (no `--validate` row) | 645 s | **`--validate` does NOT fit the 600 s foreground budget** and is deliberately not the gate invocation; the two-invocation split above is the reproduction recipe and is recorded in the driver's own docstring |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/battain.py validate` | 72 s | `notes/pencil/workbook/bare-ext/BATTAIN.md` §(K-bare-ext) *Steps BE9–BE13* (direction BATTAIN; all 11 modes in one process — (BE-10) the motive characterized off the Lean bodies and cross-asserted against `kbare_common.build_rigidity` at equal exact rank 114; (BE-11) unconditional bare realizability; (BE-12) the hub determinants; (BE-13) the cone rank law `6(\|V\|−1) − def₂(G)` exact at 68/68 and the decidable T2 criterion; (BE-14) the 774 attainment certificates, **0 shortfalls surviving 8 independent `Y` draws**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bzavoid.py validate` | 17 s | `notes/pencil/workbook/bare-ext/BZAVOID.md` §(K-bare-ext) *Steps BE14–BE18* (direction BZAVOID; seven of eight modes in one process — (BE-15) the generalized forced-class cap and its **cap-free** closure of the falsification arm; (BE-16) the planar-atom molecular identification read off `rigidityRows`/`hingeRowBlock`, DZ at exact rank **114 by both carriers**, and the structural impossibility of the dimension count; (BE-17) the coplanar-`K₄` rank `5` vs `6`, `6/6` DZ hubs violating `IsGeneralPositionPlacement`, and the `G²` dictionary gaps **5/4/1**; (BE-18) **907** 1-cut gluings). **`validate` runs `tri` only at `n ≤ 6`** — the exhaustive `n = 7` tier is the separate row below |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bzavoid.py tri` | 73 s | ibid. *Step BE14*, the **EXHAUSTIVE** tier: all edge sets on `n ≤ 7`, **375 719** connected spanning triangle-covered graphs, **ZERO** with `def₂ > 0` (`n = 7` alone contributes 370 437 of `2²¹`), plus 1 200 sampled connected triangle-unions on 8–10 vertices. Split out of `validate` deliberately — it is the one mode that does not fit alongside the others |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zshear.py --validate` | 356 s | `notes/pencil/workbook/K-shear.md` §(K-shear) *Steps SH1–SH5* (direction ZSHEAR; all four modes in one process — (SH-1)/(SH-2) the **symbolic** identities `Q = 2 dir·mom`, `Φ_S = Λ²(T_{−s})` and `Φ_Sᵀ★Φ_S = ★` in `ℚ[…]` with no sampling; (SH-3)/(SH-4) the guarded `P21` bed and the equivariance theorem — criterion matrix equal **entry-for-entry** in the pushed basis 150/150, exact rank equal 222/222, `dim R_a` moved at **0 of 45**; (SH-5) the per-body repair decided, defect exhibited and the carrier family's dim **49 of 63**). **Fits the 600 s foreground budget** (the bed is cached once per process — standalone `--inv` alone is 426 s) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zjacob.py --validate` | 249 s | `notes/pencil/workbook/K-jac.md` §(K-jac) *Steps JC1–JC5* (direction ZJACOB; three modes in one process — `--sym` **sampling-free**, giving the polynomial presentation's Jacobian `[0 | A(y)]` at the zero section (108/108 `y`-entries identically zero in `ℚ[pts]`, fibre block 240/240 against an independently-built copy) and the fibre-quadratic blindness (84/84); `--tan` the 218 exhibited zero-section points, 112 smooth / 106 singular, with the `P21` bed asserted against *Step F5(d)*'s `(30,5,5)` before use; `--codim` the classical bounds evaluating to the graph-independent constant **7** at 8/8 shapes plus the two input-dependence exhibitions). **Fits the 600 s foreground budget**; no Macaulay2 leaf exists or is needed — see §(K-jac) *Step JC5* for why one is barred twice over |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/binduc.py validate` | 114 s | `notes/pencil/workbook/bare-ext/BINDUC.md` §(K-bare-ext) *Steps BE19–BE23* (direction BINDUC; seven of eight modes — (BE-20) 3-connected ⇒ `def₂ = 0` with the `\|∂S\| ≥ 3` step swept separately and the worst `partitionDef₂` measured at exactly the proved `−3`; (BE-21) the exact 2-cut `max`-law against an independent oracle; (BE-22) the composition criterion and its free sub-cases; (BE-23)(i)/(ii) the hub-plane construction and the generalized-forcing hunt). **`validate` runs reduced tiers** — the two exhaustive headlines are the separate rows below |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/binduc.py base` | 411 s | ibid. *Step BE19*, the **EXHAUSTIVE** tier: all connected graphs on `n = 4…7`, **226 891** 3-connected labelled graphs, **ZERO** with `def₂ > 0` (`n = 7` alone contributes 225 096), plus the contrapositive sweep — **16 214** connected graphs with `def₂ > 0`, **none** 3-connected. Split out of `validate` (which runs `n ≤ 6`) for the same reason `bzavoid.py tri` is |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/binduc.py twocut` | 3 s | ibid. *Step BE20*, the full **10 804**-gluing tier: the exact `max`-law holds at every one, while BZAVOID's asserted `f₁+f₂−6` is correct at only **54** (0.5 %) and **impossible** (negative) at **9 425** (87.2 %) — the refutation's headline figure |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/btwocut.py validate` | 117 s | `notes/pencil/workbook/bare-ext/BTWOCUT.md` §(K-bare-ext) *Steps BE24–BE28* (direction BTWOCUT; reduced tiers of all eight modes — the pinned strengthened statement's checks, the ear fix, the moduli count, the cross-pair battery and the obstruction hunt). **`binduc` imported read-only.** The three exhaustive headlines are the rows below |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/btwocut.py spqr` | 403 s | ibid. *Step BE24*, the **EXHAUSTIVE** leaf-base tier: **19 696** (3-connected `B`, edge `uv`) leaf blocks `B − uv` on `n = 4…6`, **ZERO** with `def₂ > 0` or `def₃ > 0`, bound measured **tight** at `−1`, plus 6 721/6 721 carrying S1. Its own disclosure: this is base 1's argument confirmed, **not** independent evidence about the flexible case |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/btwocut.py crosspair` and `hunt` | 404 s + 190 s | ibid. *Steps BE27–BE28*: the cross-pair welding clause at **13/13** battery graphs (21–91 pairs each) and **1 200/1 200** census instances with zero violations, two deficiency oracles cross-checked at **408 080** (graph, pair) instances; and the obstruction hunt, **13 484/13 484** both-`δ`-positive instances attaining (11 896 exhaustive + 1 588 both-sides-hubbed), zero shortfalls, under an explicit **F27 escalation** (one cheap draw, residuals only multi-seeded). **Run these two separately — together they exceed the 600 s foreground budget** 
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bimage.py validate` | ~125 s | `notes/pencil/workbook/bare-ext/BIMAGE.md` §(K-bare-ext) *Steps BE29–BE33* (direction BIMAGE; reduced tiers of all nine modes). **`btwocut` and `binduc` imported read-only.** The two enumerating headlines are the rows below |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bimage.py combi` | 36 s | ibid. *Step BE31*, the **EXHAUSTIVE** combinatorial tier: all connected labelled graphs on `n = 3…6` (27 474 graphs / 408 080 pairs) plus 3 000 seeded masks at each of `n = 7, 8` — **542 893** `(graph, pair)` instances, five predicates, **ZERO** violations, including the necessary condition **`δ_{uv} ≤ dist(u,v)`** for S-all/S-mark. Cap: exhaustive to `n = 6` only, so it reads *not found under the cap*, never *none exists* |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bimage.py probe` | 282 s | ibid. *Step BE33*, the **F27 escalation**: **607/607** distinct trapped `(side 1, m)` rows reach the criterion **and** the whole-graph target under 2 independent ladder seeds × 16 ear draws — every apparent trap a **configuration artifact**. Cap: the census is subsampled to 420 instances (seed printed), so the 607 are that subsample's trapped rows, not the census's ||

**GPRICE (single direction, LANDED 2026-08-25).** One driver added
(`w4/gprice.py`), nothing existing modified; imports downward only — the
balance layer directly from `gridbal_common` (never via the sibling
re-exports). Its five sibling-import arrivals are recorded below.

**GBLAW (single direction, LANDED 2026-08-26).** One driver added
(`w4/gblaw.py`), nothing existing modified; imports downward only — the
balance layer directly from `gridbal_common` (never via the sibling
re-exports), `cflank.cubic_habitat`, and five `gprice` devices whose
second-consumer arrival is recorded below (*Harness debt*).

**GXESC (single direction, LANDED 2026-08-26).** One driver added
(`w4/gxesc.py`), nothing existing modified; imports downward only — the
balance layer directly from `gridbal_common`, `cflank.cubic_habitat`, and
the twelve `gprice`/`gblaw` sibling devices recorded below (*Harness debt*,
the GBLAW item's extension).

**GHWIT (single direction, LANDED 2026-08-26).** One driver added
(`w4/ghwit.py`), nothing existing modified; imports downward only — the
balance layer directly from `gridbal_common`, `cflank.cubic_habitat`, and
the four `gprice` + five `gxesc` sibling devices recorded below (*Harness debt*,
the GBLAW/GXESC item's extension). Its fourth verification model
(`naive_family`) is deliberately **project-device-free** and lives in the
driver, so the "four independent models" claim is driver-produced rather
than attested.

**GMINM (single direction, LANDED 2026-08-26).** One driver added
(`w4/gminm.py`), nothing existing modified; imports downward only — the
balance layer and the `adm_cube`/`f_layers` cube oracle directly from
`gridbal_common`, and **one** sideways import (`gxesc.specs_of_diagram`,
third consumer, recorded below). **It does not import `ghwit.py`** — the
five witness diagrams are re-entered locally, so the two drivers are
independent carriers.

**GLIST (single direction, LANDED 2026-09-02) — a §2 rule 2 SECOND-CONSUMER arrival, UNPAID and deliberately so.** One driver added (`w4/glist.py`), nothing existing modified; it imports downward (`gridcol`, `cflank`, `closure`, `grid`, `packmm`, `kbare_common`) **and sideways from `w4/gpack.py`** — `all_packings`, `csets`, `legal_splits`, `csp_witness` and `shape_rows`, the five devices GPACK's own entry below calls *direction-local and deliberately not catalogued (one consumer each)*. They now have two consumers, which is exactly §2 rule 2's move-down trigger. **It is recorded here and NOT paid**, for one stated reason: `csp_witness` and `all_packings` *are* the objects GLIST cross-oracles against, so the value of importing them is that they are the **shipped GPACK code**, byte for byte; moving them to a shared layer would re-baseline `gpack.py`'s whole import closure (README's *figures do not move*) to serve a single new consumer. Pay it when a **third** consumer arrives, moving all five to `gridcol` (the layer they all sit above) with re-exports from `gpack` so no recorded figure moves. GLIST's own new primitives — `csp_orient`, `local_ok_brute` / `local_ok_criterion`, `tree_deg`, `pure_hubs`, `split_data`, `some_packings`, `first_feasible`, `d0_shapes` — are direction-local, one consumer each, and are deliberately not catalogued.

**GPACK (single direction, LANDED 2026-09-02).** One driver added (`w4/gpack.py`), nothing existing modified; imports downward only — `gridcol` (`pool_shapes` / `branch_decomp` / `branch_classes` / `filter_pass` / `nash_williams_ok`), `grid` (`block_data`), `packmm` (`fast_triple`), `closure` (`colourings` / `cycle_rank`), `saferes` (`union_rank`) and `kbare_common` (`verts_of`), all §1-catalogued or catalogued here, and the rest of the chain through them. It is the **first `w4/` consumer of `saferes.union_rank`**, which it uses as an oracle *independent of* the `σ` criterion the direction derives — the whole point of the `--split` cross-check. Its one new primitive is `sigma_table` (§1, *Habitat combinatorics*); `all_packings`, `legal_splits` and `csp_witness` are direction-local and deliberately not catalogued (one consumer each).

**OGEOM (single direction, LANDED 2026-08-26).** One driver added
(`w4/ogeom.py`), nothing existing modified. It is the arc's **widest
fan-in** driver — thirteen read-only imports (`exactcore`, `kbare_common`,
`pencil_escape`, `nogood_subdiv`, `dominance`, `widened`, `repin`, `flanks`,
`pitch`, `kslide`, `outer`, `sigz`, and `scriptpath`) — all of them **§1
primitives or already-catalogued layer devices**, so the fan-in is downward
and adds **no** sibling-import debt. Its `--validate` runs 645 s and so
exceeds the 600 s foreground budget; the two-invocation split is the
recorded gate recipe.

**BATTAIN (single direction, LANDED 2026-08-26).** One driver added
(`w4/battain.py`, eleven modes), nothing existing modified. **It is the first
`w4/` consumer of the `kbare/` set** and the first import edge from the `w4/`
stack into `kbare/` *drivers* — previous `w4/` consumers reached only the
`kbare_common` model layer — so the recorded `kbare/` *Harness debt* item
gains its first cross-stack consumer (below). Its positive results are
**deterministic proofs, not cap reports**: `rank ≤ target` is universal and
the conclusion existential, so an exhibited certificate settles a shape.

**C3-AVOID (probe, LANDED 2026-08-24).** All seven modes (`--all`, ~36 s total,
inside the 600 s foreground budget in one call) run by the dispatch, exit 0,
**byte-identical at `PYTHONHASHSEED` 0 and 12345**. One driver added
(`w4/avoidgen.py`), **nothing existing modified** — so the *figures do not move*
gate discharges by the `git diff --name-only -- '*.py' '*.m2'` check alone
(empty), per the first bullet of that rule. **No Macaulay2 leaf** — none
expected, none reserved. It imports **downward only** — `nogood_subdiv`'s
`deficiency` / `is_rigid` / `rigid_vertex_sets{,_bruteforce}` / `induced_edges`
(the bottom of the `w4/` chain, all catalogued in §1) and `kbare_common`'s
`verts_of` / `degrees` / `is_2ec` / `split_off` / `exact_deficiency` (the model
layer) — reimplements nothing, and adds **no** *Harness debt* item: the
`annih` / `outerline` / `ltwo` precedent is exactly this import shape. Its one
local device, a **deterministically-named** contraction (`contract`, merge
vertex keyed by the contracted set), exists because
`nogood_subdiv.contraction`'s fixed `'v*'` label collides under **nested**
contraction and would silently corrupt a memo key; it is arc-specific and stays
in the driver per §2 rule 1, and it is **not** a *Divergences* case (different
name, and its docstring says why).

**GCOLL (eighth fan-out, LANDED 2026-08-19).** `--validate` is **~1530 s** and
does **not** fit a sitting, so it ran — by the dispatch and again by the
coordinator at landing — as the **recorded four-invocation foreground split**
above, one at a time, all exit 0, every quoted figure reproduced. One driver
added (`w4/gcoll.py`), nothing existing modified. **No Macaulay2 leaf.** Its
(GR-94)(iv) rests on **Plesník 1972** (*Connectivity of Regular Graphs and the
Existence of 1-Factors*, Matematický časopis 22 (1972), no. 4, 310–318),
coordinator-verified at EUDML; the theorem is stated for **graphs** while
habitat shapes are **multigraphs**, which is a **named gap** and is not
load-bearing — the avoiding matching is exhibited at every shape the pass
touches.

**GTMPL (eighth fan-out, LANDED 2026-08-19).** All **eight** modes re-run in the
foreground by the coordinator at landing (`PYTHONHASHSEED=0`, explicit timeout,
one at a time, all exit 0, every quoted figure reproduced) — ~352 s in total,
each mode inside the 600 s budget, so no split was needed. One driver added
(`w4/gtmpl.py`), nothing existing modified. **No Macaulay2 leaf** — none
expected. It imports read-only from eleven modules, including **seven devices
from the sibling leaf `aglu.py`** (all seven MOVED DOWN to `gridcol` on
2026-08-20, `aglu` re-exporting them, so this driver's import line and figures
are unchanged); see the *Harness debt* item below, and
note the two local devices (`chunks_via_complement`, a `2^n` replacement for
`aglu.chunks_of`'s `2^M` prefix table at `M = 24`, and the `(c, e, bend)`
table) are both `--val`-certified against canonical counterparts rather than
taken on trust.

**GFLOW (eighth fan-out, LANDED 2026-08-19).** The six modes re-run
**individually** by the coordinator at landing (foreground, one at a time,
explicit timeout, all exit 0, every quoted figure reproduced); `--validate` is
those same six in one process and was not separately re-run. One driver added
(`w4/gflow.py`), nothing existing modified. **No Macaulay2 leaf** — none
expected. It imports downward only and reimplements nothing; note it
**deliberately renames** (GR-68)'s overloaded `F` (the 2-factor keeps `F`,
every flip set is written `J`), a notation fix recorded at its *Notation* block
rather than a divergence.

### `m2/` — the Macaulay2 symbolic layer

Not Python: these run under `M2`, still from the repo root, and their output is
**evidence, never a substitute for Lean** (`m2/README.md` convention 1). The
pinned M2 version is **1.26.06**, printed by every driver as its second output
line and treated as part of the figure.

| invocation | ~time | cited by 
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearcase.py validate` | 117 s | `notes/pencil/workbook/bare-ext/BEARCASE.md` §(K-bare-ext) *Steps BE34–BE37* (direction BEARCASE; reduced tiers of all seven modes). **`bimage`, `btwocut` and `binduc` imported read-only** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearcase.py twostep` | 38 s | ibid. *Step BE34*, the **ENUMERATING** tier for the 2-step lemma that closes (α): **2 205** `(W, M)` comparisons of predicted against measured reach over seven structured families, **0 mismatches**, and the `(dim W, dim C, gain)` shape set **enumerated** — 14 feasible triples, 14 realized, **0 missing, 0 unpredicted** (a forbidden triple would `assert`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearcase.py greedy` and `corners` | 41 s + 90 s | ibid. *Step BE35*: the reordering-and-slide chain **constructed**, reaching the classification's predicted maximum at **1 432/1 432** with **every restart count 1** and 0 excess (an excess would refute the classification); and **1 067** targeted `m ≤ 2` instances with `A` *built* to hit each named corner, agreeing at 1 067 — **no fourth trapping mechanism found under that cap** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearcase.py betahunt` | 165 s | ibid. *Step BE37*, the falsification arm on a sampler **independent of the BTWOCUT ladder** (a free parametrization of the pencil stratum for subdivisions, so it owes the constructor nothing): 24 pieces × 14 generic draws, including **R-node** pieces (subdivided `K₄` / `K_{3,3}` / prism), **ZERO candidates**. Cap: excludes pieces with **adjacent branch vertices**, and `δ₁` is the measured max, which **over**-reports candidates — the conservative direction ||
|---|---|---|
| `M2 --script notes/scripts/m2/lambda1.m2` | 1 s | workbook §(K-Λ) *Step 2* ((Λ1) as an identity over the function field) 
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearfull.py validate` | 467 s | `notes/pencil/workbook/bare-ext/BEARFULL.md` §(K-bare-ext) *Steps BE38–BE42* (direction BEARFULL; reduced tiers of all eight modes). **`bearcase`, `bimage`, `btwocut`, `binduc`, `bzavoid` imported read-only** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearfull.py merge` and `cycles` | 39 s + 24 s | ibid. *Steps BE38–BE39*, the partition-lattice layer: the **quotient sparsity law** at **130 331 ENUMERATED** part-subsets of **28 633** optimal partitions, **0 violations**, **61** tight, girth histogram `forest: 28 572, 6: 61` with **0** below 6; the **join lemma** and `δ_uv = 0 ⟺` same block of `P_max` at **435 072** pairs; and the **SHORT-CYCLE LAW** — **241 771 ENUMERATED** `(cycle ≤ 5, optimal partition)` incidences with **0** splits, **294 500** `≤6`-cycle-class pairs with **0** having `δ ≠ 0`, and **61 770** non-adjacent pairs with `≥ 2` common neighbours (which (BE-32)(iii) does *not* cover) **0** with `δ ≠ 0` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearfull.py forced` and `chain` | 9 s + 1 231 s | ibid. *Steps BE40*: (BE-32)(+) for the **named** aggressive closure — **401 489 of 401 544** forcing steps and **196 043 of 203 723** forced pairs **PROVED**, **100 % of the exhaustive `n ≤ 6` tier**; the **55** SPREAD steps are the residue. `chain` locates the boundary (a triangle-chain family whose admitting step is **asserted** genuine and whose shortest cycle is 7 or 8, `δ = 0` anyway) and runs a blind hunt in the `def₃ > 0` band at `n = 9…13`, **27 414** forced pairs, **0** escapes. **Run these two separately — `chain` alone exceeds the 600 s foreground budget** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearfull.py eardec` and `chord` | 3 s + 25 s | ibid. *Step BE42*, the routing verdict: **12 620** 2-connected graphs **decided** per graph, **6 968** chord-free and **every one** with a degree-2 vertex, **2 084** 3-connected graphs with **ZERO** chord-free; plus `def₃(G+uv) = max(def₃(G) − δ_uv, def₃(G) − 5)` **EXHAUSTIVE** at **189 587** `(graph, non-edge)` instances, **0** violations, and **128** generic pencil draws **DECIDED** exactly with **0** admitting the chord |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bearfull.py bgrass` | 394 s | ibid. *Step BE41*: the Grassmann bound held as an **exact** inequality at every draw of **19** pieces, all with `dist_{G₁}(u,v) ≥ 5` — the regime (BE-38)(ii) does **not** reach — **TIGHT at 144** draws, **0** failures of (b2). Cap: bearcase's sampler shape guard, and `δ₁` measured (the conservative direction) ||
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsharp.py validate` | 282 s | `notes/pencil/workbook/bare-ext/BSHARP.md` §(K-bare-ext) *Steps BE43–BE47* (direction BSHARP; reduced tiers of all five modes). **`bearfull`, `bearcase`, `bimage`, `binduc`, `bzavoid` imported read-only** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsharp.py red` and `split` | 46 s + 61 s | ibid. *Steps BE43–BE44*: the reduction, and the DICHOTOMY. **37** pieces, one guarded draw each; the per-path invariant `dim⟨P⟩ = min(\|P\|,6)` and `dim(⟨P⟩ ∩ Π_u) = 1 ⟺ dim⟨P⟩ ≤ 5 ⟺` the factor **is** `⟨ℓ_first⟩` **ASSERTED** at every path of every piece; the reduction proves `0` at **8** and is loose at **6**. `split` **ASSERTS** the dichotomy — a mechanism fires **iff** `dim(ρ̄₁ ∩ Π_u) ≥ 1` — with **0 mismatches**: (M1) alone at 3, (M2) alone at 17, both at 6, neither at 11 (8 of those proved, 3 measured only) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsharp.py gen` | 456 s | ibid. *Step BE45*, the genericity proviso: **37 pieces × 8 independent draws = 296** guarded configurations, **11** exhibiting `ρ̄₁ ∩ Π_u = 0` (each a proof of that shape's stratum, by openness + irreducibility), **0** pieces whose value varies over the attaining draws |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsharp.py hyp` and `adj` | 66 s + 24 s | ibid. *Steps BE46–BE47*: the coverage classification over **49** pieces — **0** fail (b2), **0** unclassified, **5** in the named residual window, where `ρ̄₁ ∩ Z = ⟨ℓ_u, ℓ_v⟩` is verified as an **identity of spaces** at 5 of 5. `adj` is the **first parametrization past bearcase's shape guard** (adjacent branch vertices): **12** pieces × **6** draws, **0** dichotomy mismatches. Cap: branch subgraph of max degree `≤ 2` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brule.py validate` | 330 s | `notes/pencil/workbook/bare-ext/BRULE.md` §(K-bare-ext) *Steps BE48–BE52* (direction BRULE; reduced tiers of all five modes). **`bsharp`, `bimage` imported read-only, and `bearfull` / `bearcase` / `btwocut` / `binduc` / `bzavoid` / `kbare_common` through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brule.py dom` and `domin` | 1 s + 1 s | ibid. *Steps BE48 / BE50*: (b3)'s honest domain and the (R)/(Z) dominance. `dom` **ASSERTS** the ruling geometry as identities of spaces at 12 flag draws (`Π_u = p_u ∧ L`, `E = M ∧ L`, `M`/`L` skew, all same-/opposite-ruling incidences, the vertex-based shape test, and `other` impossible), plus **278** coplanar-pencil meetings certifying that at `π_u = π_v` the trap is (Z) and (b3) must be **struck**. `domin` builds 3- and 4-dimensional `W ⊆ E` **containing** a `y ∧ L` and checks the LANDED `bimage.bad_predicate` against `reach_measured` at **8/8 + 8/8** — the equality test's under-report of (R) is absorbed by (Z), so no landed figure moves |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brule.py sep` | 58 s | ibid. *Step BE49*, the SEPARATION THEOREM: **49** pieces, one guarded draw each (47 on the honest domain), the shape of `ρ̄₁ ∩ E` computed by the **Klein-form + vertex** test and the theorem **ASSERTED** per row. **0** (b3) failures; **0** rows where a 2-dimensional `ρ̄₁ ∩ E` is even totally singular; the corrected containment form fires at **11** rows, all `dim(ρ̄₁ ∩ E) = 4` with `δ₁ = 6` (the vacuous corner). The contrapositive guard fires non-vacuously at **33** rows |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brule.py wit` and `hunt` | 228 s + 415 s | ibid. *Steps BE51–BE52*: **49 pieces × 4 = 196** guarded configurations exhibiting (b3) — each a proof of that shape's stratum by openness + **properness** + irreducibility — with **0** pieces varying over draws; and the falsification arm at 8 seeds, **392** guarded draws, **111** at the no-mechanism pieces the separation theorem leaves open, **3** discarded as cross-incident, **0** failures. Caps: bearcase's shape guard on 37 pieces, (BE-48)(i)'s branch-degree-`≤ 2` guard on 12, `δ₁` measured per draw. **Run these two separately** ||
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bwin.py validate` | 112 s | `notes/pencil/workbook/bare-ext/BWIN.md` §(K-bare-ext) *Steps BE53–BE57* (direction BWIN; reduced tiers of all five modes). **`bsharp`, `bimage`, `bearcase`, `binduc` imported read-only, and `bearfull` / `btwocut` / `bzavoid` / `kbare_common` through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bwin.py cls` and `sweep` | 164 s + 100 s | ibid. *Steps BE54/BE56*: the theorem's construction run literally — the window identity, (b1) and `dim Z = 4` **asserted at 160/160** fresh end draws over fixed middles (each re-gated through both gates), and the per-`L` criterion (identity ⟺ `excess ≤ 1`) asserted at 84/84 resweeps with the three MUST-FAIL `δ₁ ≥ 5` controls failing at every end draw; the end-choice lemma `(ℓ_u ∧ ℓ_v)^{⊥K} = ⟨ℓ_u, ℓ_v⟩` asserted at every skew resweep. **Run these two separately** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brnode.py validate` | 17 s | `notes/pencil/workbook/bare-ext/BRNODE.md` §(K-bare-ext) *Steps BE58–BE62* (direction BRNODE; reduced tiers of all four modes — `carve`'s `n = 6` tier there is named shapes + a disclosed 300-graph sample). **`bwin` (`dehom`), `bsharp`, `bimage`, `binduc` imported read-only, and the rest of the chain through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bspread.py validate` | 54 s | `notes/pencil/workbook/bare-ext/BSPREAD.md` §(K-bare-ext) *Steps BE73–BE77* (direction BSPREAD; reduced tiers of all three modes — the block-absorption lemma enumerated over every optimal partition and block, the strong form of (BE-32)(+) under four closure operators with the threshold-2 SHARPNESS control asserted to FAIL, job 0's boundary-family correction re-derived off `bearfull`'s own objects, and the peel factorization + the `δ₁ = δ₂ = 1` confinement). Full tiers `lemma` 67 s, `chain` 3 s, `peel` 33 s. **`bearfull` (incl. `optimal_partitions`), `bpeel`, `btwocut`, `bimage` (`forced_same_plane`), `bzavoid` imported read-only, and the rest of the chain through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/boneone.py validate` | 54 s | `notes/pencil/workbook/bare-ext/BONEONE.md` §(K-bare-ext) *Steps BE78–BE82* (direction BONEONE; all three modes — the per-side FACTORIZATION asserted at 400/400 glued pairs against the whole-graph oracle, the two witnesses `WIT11` / `WIT16`, the SIZE bound checked by exhaustive enumeration of 38 580 R-node-shaped sides, the path-side law and the structural zero-chances assertion run over `bpeel.constructed_tier` itself, and the exhaustive forcing census at n = 11, 12). Modes `side` 1 s, `bound` 52 s, `force` 1 s. **`bspread` (`closure_trace`), `bpeel` (`rnode_shaped` / `peel_scan` / `pair_forced` / `constructed_tier` / `subdivided` / `SKELETONS` / `hubs_of`), `bearfull` (`step_shape`), `btwocut`, `binduc` (`split_at_pair`) imported read-only, and the rest of the chain through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bunif.py validate` | 66 s | `notes/pencil/workbook/bare-ext/BUNIF.md` §(K-bare-ext) *Steps BE93–BE97* (direction BUNIF; reduced tiers of all five modes — the flag pair's stabilizer with the four-block direct sum, flag fixity and `Λ²g`-equivariance and the ONE-SIDED reglue through both gates all ASSERTED; the block CAP and the degeneration bound bracketing the measured `dim(ρ̄₁+ρ̄₂)` at every peel row of two populations, with `cap == deg` counted as the law proved at that row; the violation-margin histogram ASSERTED `≤ 0`, the per-side non-generic census and job 2's stress test of (BE-38)(iii)'s third clause; the coincident-regime degeneration identities with two-sided (Z) exhibited on ear pairs; and the abstract `max_g dim(V₁+gV₂) = cap` test off the graphs). Full tiers `equiv` 41.6 s, `law` 48.4 s, `bind` 30.4 s, `coin` 0.2 s, `abst` 103.2 s. **`bdecor` (`R_BATTERY` / `nested_piece` / `sample_by_branches` / `assemble` / `d3` / `weld_d3`), `bpeel` (`peel_sides` / `constructed_tier`), `bimage` (`rho_bar_of` / `plane_at` / `plane_meet` / `pencil_space` / `lam2` / `sample_flags` / `sample_ear_span` / `span` / `dim` / `isect` / `same_space` / `contains`), `binduc` (`split_at_pair`), `bwin` (`dehom`) and `kbare_common` imported read-only, and the rest of the chain through them.** The only new primitives are the four-block flag frame, `Λ²g`, and the two bounds. Exact ℚ; the single printed seed is `20260902` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsatur.py validate` | 137 s | `notes/pencil/workbook/bare-ext/BSATUR.md` §(K-bare-ext) *Steps BE103–BE107* (direction BSATUR; reduced `scan` tier, all five modes — the PINNED REFUTATION of (PENCIL-SATURATES) at `K4(5,3,3,3,3,3)` peeled at its 5-branch, with the constructed plane ASSERTED equal to `plane_at`'s closed-star plane of `x` in the whole graph, both `bdecor.assemble` gates, the GENERIC flag regime, `Π_x ⊆ ρ̄₁` as SPACES at `ρ₁ = 5`, attainment, and the F13 negative control that the sampler's own random plane gives `c₁ = 1`; the THRESHOLD `dim(ρ̄ ∩ Σ_x) = max(1, ρ − 3)` ASSERTED at every degree-1 terminal of BEARCASE's 24-piece battery and `Π_u = ⟨ℓ_e, ℓ_{e'}⟩` as spaces at every degree-`≥2` one; the bad-flag SCAN over subdivided `K₄`/prism/`K_{3,3}` with `margin ≤ 0` at four blocks and `reach = min(δ₁+δ₂,6)+a₁+a₂` ASSERTED at every row; the enumeration of what the refutation costs (BE-101)(i), with both controls reproducing its own `300/300, 0` and `313`; and job 2's `⟨M⟩` hunt over BUNIF's two populations). Full tiers `witness` 1.6 s, `mech` 77.8 s, `arith` 0.0 s, `mhunt` 26.5 s, `scan` 131.7 s. **`bunif` (`battery_rows` / `tier_rows` / `measure_row` / `blocks_of` / `flag_frame` / `profile` / `SEED`), `bearcase` (`piece_battery` / `sample_piece_config`), `bpeel` (`SKELETONS` / `subdivided` / `delta_pair` / `rnode_shaped`), `bdecor` (`assemble` / `d3` / `draw_branch` / `flag_assignment` / `hubs_and_branches` / `weld_d3`), `bimage` (`rho_bar_of` / `plane_at` / `pencil_space` / `span` / `dim` / `isect` / `contains` / `same_space`), `binduc` (`split_at_pair`) and `exactcore` imported read-only, and the rest of the chain through them.** The only new primitives are `Σ_x`, the wedge inverse and the bad plane. Exact ℚ; the single printed seed is `20260902` |
| `python3 notes/scripts/gapdiff.py [gap-key] [git-ref]` | 1 s | **A GATE, not a figure source.** The scripted label set-diff F21 requires when a `notes/pencil/workbook/gapmap.md` gap-map row is recomputed: it reads the row at `git-ref` and in the working tree through `check-gapmap-cells.py`'s own `iter_row_cells`, so the two agree on what a row and a cell are, and exits 1 if any label was DROPPED (added labels are reported, never an error). Its label regex is stated in its docstring so the count is reproducible. Shipped 2026-09-02 with BSATUR because BDOUBLE's equivalent probe was **not retained** and the next landing had to write one again |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdouble.py validate` | 33 s | `notes/pencil/workbook/bare-ext/BDOUBLE.md` §(K-bare-ext) *Steps BE98–BE102* (direction BDOUBLE; reduced tiers of all four modes — the exhaustive arithmetic behind reading (1)'s equivalence and its `δ₁+δ₂ ≤ 6` threshold, the REDUNDANCY THEOREM (every `Π_x` violation is a `U = Λ²K⁴` violation under (PENCIL-SATURATES), 300/300 caught, 0 escaping) with its F13 negative control at 313 escapes, and the `a = 0` denominator correction to (BE-97)(i)'s triage; the PINNED double-pencil witness at `K4 + th(6,6,6)/ab + ear4/ua` peel `(a,b)` with `ρ̄₂ = Λ²K⁴` asserted as a SPACE and the margin `−1` at both 2-blocks; the double-pencil hunt over BUNIF's two populations with `margin ≤ 0` and `slack` ASSERTED at every hit; and reading (2)'s weak link refuted against `bimage.dist_in`, with (BE-30)'s `ρ_i ≤ min(dist_i, 6)` ASSERTED at 184/184 sides). Full tiers `arith` 0.0 s, `witness` 3.9 s, `hunt` 28.5 s, `price` 26.2 s. **`bunif` (`battery_peels` / `battery_rows` / `tier_rows` / `measure_row` / `SUBS` / `CAP` / `SEED`), `bimage` (`dist_in` / `contains` / `dim` / `same_space`), `bdecor` (`sample_by_branches`), `bpeel` (`peel_sides`) imported read-only, and the rest of the chain through them** — the FIRST external consumer of any `bunif` device. No new primitive: the block frame, the profile `c_i(U)` and both bounds are BUNIF's. Exact ℚ; the single printed seed is `20260902` |
| `python3 notes/scripts/w4/bbase.py validate` | 33 s | `notes/pencil/workbook/bare-ext/BBASE.md` §(K-bare-ext) *Steps BE88–BE92* (direction BBASE; reduced tiers of all five modes — the `B_real` census over the class tier with job 2's transport identity asserted per vertex, the complete-intersection dimension by exact-ℚ Jacobian rank, the flag tower's constant-dimension fibre `F_Π` with reading (3)'s constructed `p₁ = p₂` coincidence, the short-cycle reducibility certificates with their F13 adversarial pair, and cross-sampler agreement with `bdecor.flag_assignment`). Full tiers `census` 120 s, `dim` 1 s, `forest` <1 s, `tri` <1 s, `cross` <1 s. **`bdecor` (`hubs_and_branches` / `hub_adjacency` / `flag_assignment` / `girth` / `R_BATTERY` / `nested_piece`), `bpeel` (`SKELETONS` / `split_at_pair` / `constructed_tier`), `gridcol` (`class_shape`), `cflank` (`length_tuples`), `bimage` (`v4` / `pt_in`), `kbare_common` (`verts_of`) imported read-only, and the rest of the chain through them** — the first `w4/` driver to import **both** `gridcol`'s class filter and `bpeel`'s peel machinery, which is what makes the class-tier census possible. Exact ℚ; the single printed seed is `20260902`; no `set` is printed unsorted, so no `PYTHONHASHSEED` pin is needed |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgenuine.py validate` | 145 s | `notes/pencil/workbook/bare-ext/BGENUINE.md` §(K-bare-ext) *Steps BE83–BE87* (direction BGENUINE; all four modes — the hinge-pair certificate census over BONEONE's whole 928-member family with the geometric rank re-checked at a guarded draw per forced witness, the flat-`A` chart parametrization with its confinement (3 580/3 580) and freedom (1 100/1 100) controls and the (CH-1) clause census, the shortfall at all 392 forced witnesses with `dim(ρ̄₁+ρ̄₂) = 2+a₁+a₂` / `ρ̄₁ ∩ ρ̄₂ = 0` as spaces / `ρ_i = δ_i+a_i` / `dim M(H) = 6+def₃(H)` all four ASSERTED, and the new `(10,5)` row at `n = 13`). Modes `cert` 1 s, `chart` 4 s, `bite` 106 s, `wider` 35 s. **`boneone` (the factorized generator and `wit11`), `bspread` (`closure_trace`), `bpeel` (`hubs_of` / `rnode_shaped`), `bearfull` (`step_shape`), `bdecor` (`girth`), `bimage` (`rho_bar_of` / `plane_at` / `isect` / `same_space` / `span` / `dim` / `v4` / `pt_in`), `bwin` (`dehom`), `btwocut` (`g_exact`), `binduc` (`assert_generic_star`) and `kbare_common` imported read-only, and the rest of the chain through them.** Exact ℚ; the single printed seed is `20260902` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bpeel.py validate` | 39 s | `notes/pencil/workbook/bare-ext/BPEEL.md` §(K-bare-ext) *Steps BE68–BE72* (direction BPEEL; reduced tiers of all five modes — the dichotomy's semicontinuity signature, the peel-independence CROSS-MIX test, the 2-cut `δ` law, the forced-coincidence enumeration with its non-vacuity check, and the proviso-`G` control). Full tiers `open` 39 s, `indep` 40 s, `law` 5 s, `force` 12 s, `gate` 2 s. **`bdecor`, `btwocut`, `binduc` (incl. `flat_forcing_closure`), `bimage`, `bzavoid` imported read-only, and the rest of the chain through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bdecor.py validate` | 182 s | `notes/pencil/workbook/bare-ext/BDECOR.md` §(K-bare-ext) *Steps BE63–BE67* (direction BDECOR; reduced tiers of all five modes — the branch-product theorem both ways incl. the MIX converse, the theta child's generic law, the small-branch confinement, the (CH-1) hypothesis check + cross-sampler agreement, and half (B) at R-node peels with theta children). Full tiers `prod` 33 s, `theta` 22 s, `small` 20 s, `chart` 166 s, `attain` 15 s. **`brnode`, `bsharp`, `bimage`, `binduc`, `bwin` (`dehom`), `widened` (`place_pencil_general`), `nogood_subdiv` (`deficiency`) imported read-only, and the rest of the chain through them** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/brnode.py carve full` | 4 s | ibid. *Step BE60*: the (BE-61)(ii) enumeration, EXHAUSTIVE at `n = 4, 5, 6` — 1 + 26 + 1 768 labelled 3-connected skeletons (cross-checking btwocut's 1 795 census), 198 360 `(B, uv, e)` triples, `δ_{xy}(B − uv − e) = 0` at 20.0 % / 70.9 % / 84.8 % |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/resgrid.py --audit` | <1 s | `notes/pencil/workbook/grid.md` §(K-res) *Step RS1* (direction RESGRID; the habitat table for `W19`/`S29`/`NT21c3` + the θ(2,3,7) control; (RS-3)(ii) `max f(W) ≤ index + def` asserted per shape; the (GR-18)/(GR-25) sparsity input asserted to FAIL at the `W19`/`S29` cores, `Σ(6−ℓ) = 8 > 6`). **`grid`, `gridwit`, `closure`, `widened`, `saferes`, `dominance` imported read-only** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/resgrid.py --dimz` | ~40 s | ibid. *Step RS6*: the EXHAUSTIVE colouring sweeps — `W19` 256/52 passing/**28** at generic `(0,0)`, `S29` 16 384/1 140/**468**, `NT21c3` 128/54/**24**; the (RS-2)=(GR-7) identity asserted at all **2 492** passing blocks; the forced core witness `g ≥ 1` asserted per block at `W19`/`S29` with min `dim W` exactly **1** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/resgrid.py --rank` | ~17 s | ibid. *Steps RS2/RS6*: (RS-1) `rank = 6(\|V\|−1) − dim Z₊ − dim Z₋` asserted at 24 matched parameter draws per shape (a cap on asserts, not enumeration); exact rational TARGET points **108/168/120** — the three per-shape PROOFS of (RS-5) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/resgrid.py --theta` | <1 s | ibid. *Step RS8* ((RS-6)): θ(2,3,7) exhaustive over its 4 admissible colourings — the parameter-free floor `dim W_± ≥ 1` + zero slack prove `rank ≤ 58 < 59 = target` at every colouring; measured max 58 (3 draws/colouring corroborate) — §(K-clos) *Z6*'s recorded miss retired as a theorem |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/rpool.py --pool` | 46 s | `notes/pencil/workbook/grid.md` §(K-res) *Step RS12* (direction RPOOL): the 255-residual pool census — **102** `def = 0` members (51/51/51 at `def = 1,2,3`), all `hcard` and triangle-free, `index ∈ {0,1,2}`, and `index = f(core)` at **102/102**. **`wtri.recorded_pool()` reached read-only** (third consumer of `saferes.prime()`'s generator list — *Harness debt*) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/rpool.py --sweep` | 484 s | ibid. *Steps RS11/RS13*: the FULL exhaustive colouring census at all 102 — **72 SATISFY (RS-5), 30 REFUTE it**, 0 undecided, 0 skipped; `h₊ = h₋ = c(G)` and the two slacks summing to `index` asserted at every passing colouring of every member; the (RS-2) identity + (GR-8) floor asserted at every drawn block of every tenth. **Measured at 484 s it FITS the 600 s budget with little room** — a future extension of the pool belongs in a sixth leg |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/rpool.py --proof` | 104 s | ibid. *Step RS13*: **72/72** exact rational Tay-target points at the satisfying members (per-shape PROOFS by semicontinuity); the miss set asserted **equal** to `--sweep`'s proven-flank set, keyed `(index 1, C₅ core, f = 1)` — the two legs cross-check each other |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/rpool.py --witness` | 61 s | ibid. *Step RS13*: the exhibited flank **`R20` = `family_g(5,(0,0,2),(4,4,4))`** end to end — `widened.W19` asserted `= family_g(4,(0,0,2),(4,4,4))`, two deficiency oracles at `def = 0`, the whole 256-colouring space broken down by rejecting clause, a positive proven floor at all **64** passing colourings with the (GR-7)/(RS-2) identity + `a + M = m` + (GR-8)'s `dim W ≥ g` asserted at **both blocks of all 64** (the sweep's own asserts are vacuous on a flank, whose `drawn` is 0 — RESEARCH-ARC §4), rank cap `113 < 114`, and the monochromatic-hub **loophole check** (all 192 excluded colourings measured, none at `(0,0)`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/rpool.py --law` | 18 s | ibid. *Steps RS14/RS15*: the covering law `flank ⟺ index < 2·g_forced`, **0 counterexamples** at 51 systematically generated off-pool shapes (32 385 built, 13 990 in band) — **15 further PROVEN flanks**, 36 satisfying. Cap disclosed in-driver, including the **0 in-band residual `def = 0` shapes from 20 000 `random_short` draws** that forced the systematic generator |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bcorner.py arith` | 0 s | `notes/pencil/workbook/bare-ext/BOBLIG.md` §(K-bare-ext) *Steps BE233–BE236* (direction BCORNER; **(BE-234)**–**(BE-237)**: CAP-FREE, complete enumeration of `barch.all_tuples()`, no sampler. The Grassmann floor `c_j ≥ max(0, ρ_j − 4)` asserted hypothesis-free; `(BE-OBL)` asserted IDENTICAL to the `Π_x` obligation at `Σδ ≤ 6` (0 disagreements over 141 tuples, 26 of the 30 residue); the over-strength census 72 failure tuples of 324, obligation holding at 42, **34 on rung 1** counted SEPARATELY from the Grassmann-legal 34; and the `Σδ ≤ 7` restriction asserted still sufficient over all 324, 0 escapes. Reproduces BOBLIG's own 56, 30 and `max ρ ≤ 5` as a predicate cross-check) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bcorner.py kill` | 101 s | ibid. *Steps BE230–BE232* (**(BE-231)**/**(BE-232)**: THE REFUTATION. `bsigma.degenerate_peel` over `bsigma.price_jobs()` — (BE-109)'s own LANDED construction, no harness edit, no new builder — 78 fully-gated rows, `(BE-OBL)` FAILING at **62**, first witness `K4(5,3,4,3,3,4)` edge 0, `ρ=(5,5)`, `c(Π_x)=(2,1)`, `a=(0,0)`. Every row asserts `ρ₁ = 5`, `c₁(Π_x) = 2`, `Σ_x ⊆ ρ̄₁`, `flag_frame` non-None, `verify_pencil_witness`, R-node-shaped. The obligation asserted to HOLD at 62/62 and every refuting row asserted at `Σδ ∈ [10,11]` — rung 1. **CAPS: 39 constructed profiles × 2 draws, `s = 20`, `tries = 400`; `ρ₁ = 5` and `c₁ = 2` are BUILT IN, so the population is a refutation witness and worthless as evidence for a proof; `deg₁(x) = 1` is STRUCTURALLY FORCED, which is why `(BE-OBLK)` survives**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bcorner.py degfree` | 81 s | ibid. *Step BE232* (**(BE-233)**: at 62/62 refuting rows `c₂(Π_x) ≥ 1` is supplied by the **Grassmann floor** — series-end mechanism 0, incidental 0 — which is the mechanism (BE-228)(iii) never named) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bcorner.py cell` / `validate` | 0 s / 183 s | ibid.; `cell` proposes the `(K-bare)` recompute against the LIVE row via `check-gapmap-cells.iter_row_cells` and checks label preservation with `gapdiff.py`'s own regex (2 828 → 2 780 w, 0 dropped, 11 added). `validate` runs all four and **FITS the 600 s ceiling** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoind.py --unfence` | 12 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G181* (direction GCOIND; **(GR-161)**: `gridcol.collapse_search`'s `want=1` early return exposed — the landed `257 of 20 967` are PREFIX counts; un-fenced the pinned exemplar gives **3 128 co-independent of 175 275, 1 536 certifying**, with `S(11,≤4) = 175 275` asserted as the completeness cross-check. The `r = 3` half needs no correction: with 0 certificates the fence never fires) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoind.py --r4` | 151 s | ibid. *Steps G183–G184* (**(GR-163)**/**(GR-164)**: the criterion `dim W_coll = 0 ⟺ Σ_j C(H₊−E_j) = C(H₊) ⟺ ⋂_j span(E_j) = 0` asserted at every one of 3 128 partitions × 4 value tuples, **0 disagreements**, 1 536 certify / 1 592 do not; (GR-19)(v)'s 840-tuple value-independence extended from ONE partition to 80 of BOTH labels, **0 deviations of 67 200**. Parameter-free, so at `r = 4` **a negative is a proof**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoind.py --tt` / `--vand` / `--comb` / `--r5` | 34 s / 41 s / 51 s / 12 s | ibid. *Steps G185–G188* (**(GR-165)** any certificate at any `r` forces an UNCONSTRAINED tree-triple, all 18 separators carrying one, with a bridged negative control at **0 certificates for every `r` up to #classes, exhaustively**; **(GR-166)** `det M(a)` as a signed sum over ordered tree-triples, and the difference product at 120/120; **(GR-167) REFUTED** — the counting/closure rule is necessary (both halves proved) and separates the exemplar's 3 128 perfectly but fails at **4 of 9** separator blocks, FALSE POSITIVES ONLY, with four exhibited WITNESS PAIRS; **(GR-168)** the first `r = 5` run, 0 value-dependent partitions **under its cap**. **CAPS: one eigen-block, two carrier shapes, balance assumed; the V6m11 blocks are SAMPLED 800 of `S(13,≤4) = 2 798 251`, so deviation COUNTS are seed-dependent — the witness pairs' existence is not**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gcoind.py --reform` / `--validate` | 4 s / 63 s | ibid. *Step G182* (**(GR-162)**: `W_coll = ker M(a)` for `M(a) = [B \| DB \| D²B]`, asserted against the landed `gridwit.dim_W`; squareness holds at EVERY `r` at balance, correcting *Step G22*). `validate` **FITS the 600 s ceiling** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gisland.py --island` | 110 s | ibid. *Steps G173/G178* (direction GISLAND; **(GR-153)**/**(GR-158)**: the island re-censused over ISOMORPHISM CLASSES — 40 742 labelled shapes reproduced EXACTLY, the 1 608 island reproduced as 1 430 + 166 + 12 by `\|Λ\|`, and (GR-26)(iii)'s two-profile list **REFUTED**: four profiles over (GR-26)'s own population, eight over the extended one, island 1 608 → **3 571**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gisland.py --deep` | 322–369 s | ibid. *Step G177* (**(GR-157)**: THE REFUTATION HUNT and the round's largest measurement. `LAM6_PLAN`'s `lamcap = 1` fence removed — **6 008 isomorphism classes = 125 346 labelled shapes**, **324 218** admissible colourings, exhaustive over all `2^M` bits, **0 NC1 misses (landed AND every-circuit) and 0 (GR-15) rank misses**, every shape rank-certified at an exact rational point, **orbit control 40/40**. Total population **166 088**; ***Step G28* residual item 4 CLOSED**. **CAPS: `n_hub ∈ {2,4,6}`, `1 ≤ ℓ ≤ 5`, `D = 0`; `lamcap = 99` is UNBOUNDED here since `Σℓ = 24` forces `\|Λ\| ≤ 5`; the orbit control is 40 seeded orbits, not exhaustive**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gisland.py --pair` / `--chain` / `--wide` | 260 s / 351 s / 414 s | ibid. *Steps G174–G176*, *G179–G180* (**(GR-154)**/**(GR-155)** the ODD-PAIR FLIP repairing **2 492/2 492** violated island circuits, its (GR-24)-analogue hypothesis at **1 344/2 492**; **(GR-156)** (GR-86)'s chains even-only hence balance-neutral, needed **0/2 492**, composing as stage 3; **(GR-159)** the landed NC1 detector's binding-circuit restriction sound IN FACT, 0 misses over **425 744** colourings with a `Λ = ∅` negative control; **(GR-160)** the labelled pool a **20.9×** cover of its isomorphism classes) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gisland.py --validate` | ≈ 1 500 s | ibid., all five in one process. **OVER the 600 s foreground ceiling — an F15 case, alongside `cflank.py --lam6`.** Note the quotient makes `--deep` 322 s where the landed `--lam6` (1 288–1 340 s) sweeps a strictly SMALLER stratum: `--lam6` is **21× redundant** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gforce.py --sound` / `--sep` | ~90 s / ~40 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G197–G198* (direction GFORCE; **(GR-177)**: the (a)/(b) closure is monotone, parameter-free and **SOUND** — 0 unsound certificates over **7 224** balanced blocks, the suppressed model asserted identical to the landed `gridwit.dim_W` at **14 448/14 448** exact-ℚ draws. **(GR-178)**: the first slice — the fixpoint certifies **4 of the 18 separators**, `leaf`/`cut`/`full` giving the same 4, and the dispatch's own tell fired at **14**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gforce.py --pool` / `--tt` | ~150 s / ~60 s | ibid. *Steps G200–G201* (**(GR-180)**/**(GR-181)**: over **10 828** balanced pool blocks the scheme certifies **7 767** against (GR-9)'s **10 203** — **INCOMPARABLE**, 2 436 witnesses one way and 4 the other, and NOT a restatement since 1 181 unconstrained-triple blocks fail to certify. **CAPS: a non-random sample — 907 shapes, `col_cap 4096`, `per_shape 6` — of ~18 320 blocks; the 4 reverse witnesses are the separators, which sit OUTSIDE this cut, and the driver says so**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gforce.py --kappa` | ~110 s | ibid. *Step G201* (**(GR-182)**: §8's rank-3 twin answered **NO** without a dispatch spent on it — of **625** blocks with generic `dim Z ≠ 0`, **all 625** carry a **PROVEN (GR-8) bound `g(P) ≥ 1`** (so `κ = ∞` by (GR-19)(iv)) and **621** nevertheless carry an unconstrained tree-triple; witness `K4(1,2,2,5,5,3)`/A, `m = 9`, `h = 3`, `g(P) = 1` at `P = {β₀,β₁,β₃}`. **Note the instrument: positivity comes from a PROVEN bound, since `dim_Z_generic` can only certify `= 0`.** CAP: (GR-8) maximised over whole-branch `P` only; `m > 18` skipped, 48 blocks) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gforce.py --sat` / `--rank3` / `--strat` | ~50 s / ~60 s / ~40 s | ibid. *Steps G199*, *G202–G203* (**(GR-179)** no support case-split strengthens the fixpoint, a PROOF; **(GR-183)** a THIRD handle not in *Step G19* — local rank at a hub — is a **THEOREM** by four-pattern determinant exhaustion, lifting **4/18 → 14/18** and **71.7% → 88.6%** with 0 unsound; **(GR-184)** the residual splits 567 + 41 = **608/608**. **CAP: `--sat` capped at 14 branches**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gforce.py --validate` | ≈ 4 min | ibid., all eight in one process — the landing gate. **FITS the 600 s foreground ceiling.** Standing blind axis for the whole driver, **CORRECTED 2026-09-11 (GLAMPROP, (GR-201)/(GR-202))**: `Λ ≠ ∅` was never *unmeasured* — it is **7 248 of the 10 828** swept blocks — only never **broken out**; the real blind axis is `Λ ≠ ∅` at **`n_hub ≥ 5`** (1 shape at 5, 2 at 6, seeded). The 18 separators come from just **two** carrier shapes, and both are now measured **`Λ = ∅`** |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glamprop.py --cover` | ~77 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G225* (**(GR-205)**: coverage by `Λ` stratum, with the `n_hub = 4` control) and *Step G227* (**(GR-207)**). Re-reports GFORCE's landed `--pool`/`--strat` streams and **asserts** the strata sum back to `{10 828, 10 203, 7 767, 9 595}` / `{608, 567, 41}` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glamprop.py --sound` / `--pop` `--sep` `--multi` `--mech` | ~79 s / ~129 s | ibid. *Steps G221–G224*, *G226* (**(GR-201)**–**(GR-204)**, **(GR-206)**); `--multi` and `--mech` carry the per-block asserts |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/glamprop.py --validate` | ~64 s | ibid., all six modes at reduced caps — the landing gate. **FITS the 600 s foreground ceiling.** Standing blind axis for this driver: `Λ ≠ ∅` at **`n_hub ≥ 5`** (the census supplies 1 shape at 5 and 2 at 6, all seeded), and `|Λ| ≥ 4` is not reached at all |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gnonadd.py --wit` / `--cut` | ~0.1 s / ~34 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G215–G216* (**(GR-195)**: the Y→Δ witness, BOTH ends through the canonical `gridcol.class_shape`; **(GR-196)**: the complement cut does NOT extend — 194 325 instances, 0 violations) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gnonadd.py --contract` | ~420 s | ibid. *Step G218* (**(GR-198)**: 80/80 and 7 892/7 892 Y-reducible at `n_hub = 4, 6` with `Λ` unrestricted; 16 969/16 969 of the cut-3-triangle-carrying shapes at `n_hub = 8`). Fits the 600 s foreground ceiling alone |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gnonadd.py --law` `--blind` `--chain` `--ladder` | ~0 s / ~0 s / ~1 s / ~34 s | ibid. *Steps G214, G217, G219–G220* (**(GR-194)**, **(GR-197)**, **(GR-199)**, **(GR-200)**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gnonadd.py --validate` | **≈ 490 s** | ibid., the landing gate. It runs **every** mode at FULL cap — including the 420 s `--contract` census — so it is NOT a reduced-cap gate and it clears the 600 s foreground ceiling by only ~110 s; a slower machine will exceed it, in which case run the modes separately. **FITS the 600 s foreground ceiling.** Standing blind axes: `|A| ∈ {3,5}` only (`|A| ≥ 7` unsearched), `Δn = 0` non-additive moves unsearched, `D > 0` untouched, and `--chain` certifies with `cubic_habitat` above `n_hub = 8` because `class_shape` does not return in reasonable time there |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsixrung.py arith` / `validate` | ~0.4 s / ~5 s | `notes/pencil/workbook/bare-ext/BSIXRUNG.md` *Steps BE238, BE240–BE241* (**(BE-239)**: 141 rung-3 tuples, 26 violations, CAP-FREE; **(BE-241)**/**(BE-242)**). `validate` = `arith` + `path` + `cycle` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsixrung.py sat` | ~88 s | ibid. *Step BE243* (**(BE-244)**: 236 196 R-node-shaped sides, path-saturated at **0**). Seedless; capped by `bpeel.SKELETONS` × branch lengths in `{1,2,3}` — *not found under that family*, never *does not exist* |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsixrung.py census` | ~300–600 s | ibid. *Step BE242* (**(BE-243)**: 108 fully-gated rows, 84 at rung 3, 0 violations; Grassmann floor tight 108/108 both sides; `d_min₁ ≥ 4` at 88/108). **1 seed per job**, inherited un-un-fenced from `boblig.run_degtwo`'s `nseed=1` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gsimul.py --pop` | 328 s | `notes/pencil/workbook/grid.md` §(K-grid) *Step G205* (direction GSIMUL; **(GR-185)**/**(GR-189)**: the population the SIMULTANEOUS question is about — 2 100 island isomorphism classes, **108 866** admissible colourings, `\|violated binding\|` per colouring **never `≥ 3`** (`{1: 8006, 2: 26}`), **0** colourings mixing an island with a non-island violation, and GISLAND's **2 492** reproduced by an INDEPENDENT walk as `2440·1 + 26·2`. Also closes (GR-153)(a)'s merge gap by measurement: **0 of 127 116** (circuit, colouring) pairs. **CAP: `n_hub ≤ 6`, lamcap un-fenced**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gsimul.py --tell` / `--simul` | ~300 s / ~340 s | ibid. *Steps G206–G208* (**(GR-186)**: the tell FIRES — 24 of 2 492 repairs violate a clean circuit — and then **INVERTS**, since at all 24 another `(β,δ)` pair is interference-free, so the odd pair **searched** rather than taken is **2 492/2 492**, better than the landed 2 468; the defect is `island_repair`'s tier ordering. **(GR-187)**: all 26 multi-circuit colourings settled by ONE **shared** pair, `δ` unblocked free from (GR-153)(d) at the second violated circuit. **(GR-188)**: the DISJOINT composition theorem, proved and firing **0/26** — the wrong hypothesis for this population) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gsimul.py --n8` | 323 s | ibid. *Steps G210–G212* (**(GR-190)**: no all-`Λ` binding circuit below `n_hub = 10` — `2∂(W′)+exc ≤ r−s` forces `r−s ≥ 7`, the excess law gives `r ≤ 7` at `n = 8` and darts give `s ≥ 2`, so `r−s ≤ 5`; **(GR-153)(d)'s corollary EXTENDS verbatim to `n_hub = 8`** and first opens at 10. Cross-checked EXHAUSTIVE and UNPRUNED over all 20 `gridcol.cubic_iso_classes(8)` classes, every simple cycle, **900** length assignments through the landed `cflank.cubic_habitat`, **0 feasible**, with a prune-soundness control. **(GR-191)**/**(GR-192)**: four `Σ_γ(ℓ−1) = 2` profiles turn feasible exactly at `n = 8`, where `h_≠ = 2` leaves `runs = 2` — so (GR-154)(ii) needs a hypothesis its preamble omits; the `n_hub = 6` control reproduces (GR-158)'s eight profiles **by a different route**. **CAP: profiles are FEASIBLE, never shown to OCCUR — no colouring sweep at `n = 8`, ≈9.55e6 tuples/class**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gsimul.py --validate` | ≈ 625 s | ibid., all four in one process. **OVER the 600 s foreground ceiling — an F15 case**, disclosed in-driver, alongside `cflank.py --lam6` and `gisland.py --validate` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexpand.py --law` / `--moves` | 1 s / 3 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G189–G191* (direction GEXPAND; **(GR-169)**: cubicity + tightness make zero-net-excess an **IDENTITY**, `Δexc = 3Δn − 3Δn = 0` asserted at every `Δn ≤ 40` — so it is not a design choice a move can be tuned to satisfy. **(GR-171)**: THE REFUTATION — 0 surviving gadget families at `k ≤ 3` with layer-3 complement slack exactly `−1` at every `(k, s)`; and the enumeration is the INDEPENDENT CHECK, not the proof, which is that (GR-25)(i) at the complement of the brand-new hubs forces `Σ_{E_ss} ℓ ≥ 6\|E_ss\| + 1` against (SD-6)'s `ℓ ≤ 5` for every `\|E_ss\| ≥ 0`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexpand.py --cap` / `--hub` | 287 s / 212 s | ibid. *Steps G190*, *G192* (**(GR-170)**: the EXCESS-BOUNDARY CAP `exc_B ≤ 2∂(B) − 1`, derived from (GR-25)(i) at a hub set's complement plus (GR-21)'s budget of 6, and **tight at min slack 0** over 80 (`n_hub = 4`), 7 892 (`n_hub = 6`) and 39 689 (`n_hub = 8`) landed shapes. **(GR-173)**: the one-hub case, caps every hub's branch-sum at 11 for `n ≥ 4` — **note the `n ≥ 4`: at `n_hub = 2` the hub-sum of 12 is (GR-25)(i)'s hypothesis boundary, not a violation**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexpand.py --reach` | 281 s | ibid. *Step G193* (**(GR-174)**: the INHERITANCE TEST — **0 of 39 689** `n_hub = 8` class shapes admit ANY connected reduction to a smaller class shape, so all 39 689 are irreducible. **Its F13 control is what makes that a measurement rather than a silent failure**: relax **(SD-6) alone** to `ℓ ≤ 6` and the H-operation reappears, the same search recovering a parent at **1 314/1 314**. **CAPS: the population is `aglu._pool8()`, the `Λ = ∅` stratum — `Λ ≠ ∅` at `n_hub = 8` is NOT swept; reductions searched at `k = 1,2,3` with `kmin = 1`, so the measurement does not presuppose the `k = 1` kill**) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gexpand.py --irred` / `--validate` | 32 s / ~19 min | ibid. *Step G194* (**(GR-175)**: the ladder family `CL_m` proven in-habitat for **all `m ≥ 4`**, so the `D = 0` stratum is INFINITE and the negative has teeth; the boundary bound is asserted at 3 600 random hub sets over `m = 4..12` and **proven** beyond `cubic_habitat`'s `2^n` reach at `n_hub ≤ 22`). `--validate` runs all six and is **OVER the 600 s ceiling** — an F15 case |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsixteen.py table` / `cert` / `trace` / `arith` / `pop` / `mech` | ~3 s / ~1 s / ~3 s / ~1 s / ~6 s / ~0 s | `notes/pencil/workbook/bare-ext/BSIXTEEN.md` *Steps BE277–BE284* (**(BE-278)**–**(BE-285)**: the block-sum lemmas, the sixteen-column table `B(m,U)`, the rung-3 arithmetic, (BLOCK-GP), the population) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsixteen.py side` | **~230–370 s** | ibid. *Step BE281* (**(BE-282)**: the carrier reading, 13 664 cells; note the mode runs `run_side()` at FULL defaults — the fenced `ndraw=1, maxarc=4, maxtheta=4` call is inside `run_validate()`, which discloses it in-band) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/goddrung.py` (legs `cut` / `rho` / `repair` / `far` / `save` / `oddm` / `consumer`) | varies | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G269–G276* (**(GR-249)**–**(GR-256)**: the cut-space criterion, the repaired rule, 18/18 at even `m = 6…40`). Caps: `leg_far(hi=40)` against `leg_repair(rank_hi=12, nc1_hi=12, shape_hi=6)` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bpropcl.py pop` / `gp` | ~4 s / varies | `notes/pencil/workbook/bare-ext/BPROPCL.md` *Steps BE290–BE297* (**(BE-291)**–**(BE-298)**: properness as a ONE-DRAW certificate, 375/375; the `⟨P₀⟩`-relative law at 1 281/1 281) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bcoflag.py blocks` / `conf` / `prof` / `losers` / `side` | ~0.1 s / ~0.1 s / ~6 s / **~145 s** / ~39 s | `notes/pencil/workbook/bare-ext/BCOFLAG.md` *Steps BE308–BE312* (**(BE-309)**–**(BE-313)**: the 11-element lattice and indecomposability, the `Λ²π` confinement at 392/392 draw-free, the 292-not-392 correction, the consumer). `losers` un-fences `bgenuine.run_bite`'s `nwit=4` **plus its hardcoded `range(4)`** to 1 200 draws by wrapping the imported primitives — no landed driver edited |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgplaw.py targets` / `dom` / `reach` / `gp` / `orbit` | ~0 s / **~162 s** / varies / ~66 s / ~9 s | `notes/pencil/workbook/bare-ext/BGPLAW.md` *Steps BE298–BE307* (**(BE-299)**–**(BE-308)**: `Chart(H) → Chart♭(side_i)` SURJECTIVE over the generic flag regime by a single-PGL₄-orbit argument, 39 glued peels / 351 assertions; (BLOCK-GP) at 6 384 composite cells, 0 violations, 0 of 32 targets reached) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bgplaw.py validate` | ~57 s | ibid., the landing gate |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunizero.py --rule` / `--triple` / `--tail` / `--spread` / `--consumer` | ~40 s / ~1 s / ~5 s / ~60 s / ~0 s | `notes/pencil/workbook/grid.md` §(K-grid) *Steps G277–G286* (**(GR-257)**–**(GR-266)**: the balance rider in closed form, the rule as a genuine formula, the tree-triple as a formula in `m` at 35/35 even `m` in 12…80, and uniform `dim Z = 0` for all `m` at the clumped placement). Caps: `--hi 60`, `--triple-hi 80`, `--rank-hi 40`, `--nc1-hi 12`, `--dz-hi 60` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/gunizero.py --validate` | ~110 s | ibid., the landing gate |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsmark.py cancel` | ~0 s, **draw-free and seedless** | `notes/pencil/workbook/bare-ext/BSMARK.md` *Steps BE313–BE316* (**(BE-314)**–**(BE-317)**: the restatement identity — the `a`-terms CANCEL at 1 344/1 344 — plus the dropped-hypothesis defects in (BE-22)(iv)/(vi)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsmark.py rigid [stride]` | ~72 s at the default `stride 8`; **~14 min at `stride 1`** | ibid. *Step BE314* (**(BE-315)(ii)**: 1 064 members, **984 forced**, 972 drawing, **44 rows with `ρ₂ ≥ 1` on a `δ₂ = 0` side**). **`stride` is a CLI argument** — the landed figure is the `stride 1` sweep, and `rigid` alone runs the cheap subsample. Read the mode's **two-quantity** reading before quoting the 44: the same rows carry `a₂ ≥ 1`, which by (BE-255)(i) row 3 certifies nothing |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsigfour.py fence` / `widen` / `theory` / `blame` / `cover` / `w9alt` | ~4 s / ~17 s / ~14 s / ~3 s / **~307 s** / ~0 s | `notes/pencil/workbook/bare-ext/BSIGFOUR.md` *Steps BE323–BE332* (**(BE-324)**–**(BE-333)**: **486** forced peels at `Σδ ≥ 4` with **0** confined; **(BE-77)(ii) REFUTED** at 372 rows; *confinement ⟹ `δ_i ≤ 3`*) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bsigfour.py reach` / `rand` | **over-ceiling** | ibid. — `reach`'s two EXHAUSTIVE tiers complete before its random tier and are the ones quoted; its default random tier and `rand` were both killed at the harness ceiling and **no figure is quoted from them**. The completing invocation is named in (BE-333)(iii) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/bnest.py arith` / `perp` / `fifth` / `wide` / `delta` | ~0 s (**draw-free**) / **~669 s** / ~50 s / varies / varies | `notes/pencil/workbook/bare-ext/BNEST.md` *Steps BE333–BE342* (**(BE-334)**–**(BE-343)**: `L+M+Π_x` **is** `Π_x^⊥`, so the rung-3 generic-flag residue of (BLOCK-GP) **⟺ `ρ̄_i^⊥ ∩ Π_x = 0`**; `rank K(ρ̄_i, Π_x)` maximal at 1 281/1 281; the fifth side family spent at 0 of 32) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --selftest` | ~9 s | `notes/pencil/workbook/K-main.md` §(K-main) (W4-reopen P1), *The census — spec*: the `def₂`/`def₃` pebble oracles against brute-force partition maxima (and `def₃` against `exact_deficiency`) on 84 graphs; the stdlib canonical-form enumerator's counts = OEIS A001349 (connected) and A007146 (connected bridgeless) through `n = 8` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --pool battery --gain --list-b2 40` / `--pool thetas …` / `--pool smark …` | ~3 s / ~41 s / ~49 s | ibid. *The census — results* ((MC-7)–(MC-8)): `X₀` ATTAINS at 9/9, 109/109, 78/78 (`smark` imports smark's `sideprof`/`adversarial`/`earcompose` read-only); first-order gain = the needed gain everywhere; the `K_{2,3}` A-prime row |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --pool peels --gain --list-b2 40` / `--pool habitats …` / `--pool residuals …` | ~370 s / ~360 s / ~335 s (run in parallel; less alone) | ibid.: 928/928 (every one W4 branch 2 with `def₂ > def₃`; the 392 forced peels asserted), 888/888 (all nondegenerate), 260/260 (the 255 recorded residuals + five named; all nondegenerate) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --pool exh8 --gain --list-b2 40` | **~3 200 s** (measured beside six other jobs) — **OVER the 600 s foreground ceiling**, run backgrounded (an F15 case) | ibid.: every isomorphism class of simple 2EC graphs on 3–8 vertices — **7 980/7 980 ATTAIN**, first-order gain = needed at 135/135, 28 A-prime graphs (all with a proper rigid subgraph), per-`n` summaries |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --pool battery,thetas,smark,peels,habitats,residuals,exh8 --jjprobe` | ~60 s | ibid.: the four first draws where `dim L(q) > 3 + def₂` (2 peels, 2 in `exh8`) are unlucky `q`; one fresh `q` exhibits equality at each and the point of `B` over it ATTAINS — so every member has an attaining point over a certified `q ∈ U` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --pool battery,thetas,smark,peels,habitats,residuals,exh8 --draw0` | ~230 s | ibid.: the 6 members whose FIRST census draw falls short by 1 and a retry absorbed (`θ(1,3,7)`, `pool210`, `pool218`, `pool228`, `T32`, `x7_1986081`; only the last at a jump `q`) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/maincomp.py --k23 --draws 20` | ~1 s | ibid. (MC-9): `K_{2,3}` — on `X₀` flat, attaining, conjunct 3 failing; on the collinear jump stratum `dim L = 4`, attaining and nondegenerate; 20/20 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/exactgain.py --battery --exh 6 --thetas 9 --jump 200` | ~50 s | ibid. *After the census*, (MC-11)(ii): the exact-gain identity `rank R(q,z) = rank R(q,0) + rank β(Ψz,·)` holds, exact ℚ, at 1 830 points, 131 of them jump points `q`, special `z` included |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/exactgain.py --battery --exh 5 --thetas 8 --molecular --scales 1,2,30` | ~4 s | ibid. (MC-11)(i): at arbitrary heights and edge-injective `q`, `rank R = 6(\|V\|−1) − dim(H(ℓ) ∩ H(a(z)))` at 204 points |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/nondegx0.py --exh 8` / `--battery --thetas 10 --exh 6 --list` | ~170 s / ~1 s | ibid. (MC-12)–(MC-14): the combinatorial nondegeneracy criterion agrees with `flanks.nondeg_conjuncts` at every graph; `exh8`: 7 934 predicted = 7 934 observed degenerate on `X₀` (7 701 fail `hcard`, 233 have a rigid hub pair) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earstep.py --chains` / `--thetas 5` / `--lamcap` | ~0.2 s / ~0.6 s / <1 s | ibid. Step MC10, (MC-19), (MC-21)(b), (MC-25)/(MC-26): chain-span certificates 16/16; the 30 θ-graphs with `p₃ ≤ 5` attain on `X₀`; span and intersection of `Λ_ear` per flag orbit and `k` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earstep.py --rdelta 6` / `--rdelta 7` | ~31 s / **~570 s** | ibid. (MC-23), (MC-18): `r = δ` at all 1 031 / 11 573 vertex pairs (certificates at an attaining draw); `dim U = 1` at 71 / 241 pairs |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/splitext.py --exh 7` / `--exh 8` / `--thetas 10` / `--thetas 13 --smin 11` / `--control --exh 6` | ~15 s / **~220–265 s** / ~3 s / ~9 s / ~3 s | ibid. Step MC11, (MC-28)–(MC-32): the split-off step on `X₀` — rank(special) = rank(`G″`) + 5 asserted; `X₀`-membership certified in exact ℚ at 417 / 4 751 / 65 / 99 / 63 instances; `Δdef₃ = [δ ≥ 5]`, `Δdef₂ = [δ₂ ≥ 2]` asserted; first-order gain `≥` needed at all; along-line control gain 0 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/jjchar.py --selftest` / `--exh 7` / `--exh 8` / `--battery --thetas 12` | ~0.4 s / ~3 s / ~40 s / ~0.5 s | ibid. *Jackson–Jordán beyond ℝ*, (MC-33)(ii): `dim L(q) = 3 + def₂` exhibited at 7 980/7 980 simple 2EC graphs on ≤ 8 vertices in each of GF(2¹⁶), GF(3¹⁰), GF(101), GF(10 007); the field guards reject 5 non-fields (primitivity asserted). Exact finite-field arithmetic is the object here, not a proxy for ℚ |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/coreshrink.py --family` / `--collapse` | ~6 s / ~1 s | ibid. Step MC12, (MC-34)–(MC-40), (MC-42)(a): the two-scale contraction family on W19/R20 (64/64 rows at the target at certified `q(t) ∈ U`, core rigid, (MC-34) asserted); the `θ(3,4,5)` point collapse (leading order 58 < 60, refined limit `X^⊥`) against the slide-in (lossless) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/coreshrink.py --pool named,smark,thetas` / `--pool exh7` / `--pool peels --stride 8` / `--pool residuals --stride 13` | ~89 s / ~47 s / ~132 s / ~105 s | ibid. (MC-37)–(MC-41): the linear-system two-scale family per (member, maximal rigid `W`, `G/H` simple); attains at every run where (i) core-free and (ii) no-jump are certified; every (X₀-∂) failure at `def₂(G) = 0`; strides are caps |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earante.py --orbits` / `--frames` | ~0.2 s / ~0.3 s | ibid. Step MC13, (MC-46) / (MC-43), (MC-46), (MC-47): the flag-stabiliser orbit-dimension table on `P(Λ₂)` in orbits (i), (ii), certified by exact symbolic minors; the named bad families bad and a random `ρ` good in every orbit, `k ≤ 3`, `r ≤ 3` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earante.py --exh 6` / `--thetas 14` | ~46 s / ~11 s | ibid. (MC-45), (MC-46), (MC-48), with (MC-16)/(MC-22) asserted pointwise: 354 / 50 instances, 0 with `(P_{k−1})` but not `(P_k)`; `exh6` is all `r = 0` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earante.py --habitats --stride 8` / `--habitats` | ~200 s / **~1 400–1 500 s** (OVER the 600 s ceiling, run backgrounded) | ibid.: the class shapes decomposed at their `k = 2, 3` chains — 342 / 2 811 instances, all orbit (i), flag-generic, `r = δ` certified, `(P_k)` at every one |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earante.py --chord 6` / `--chord-thetas 14` / `--chord-habitats --stride 4` / `--chord-habitats` | ~22 s / ~8 s / ~185 s / **~730 s** (over the ceiling, run backgrounded) | ibid. (MC-44), (MC-49), (MC-50): the chord-point identities asserted at 354 / 35 / 269 / 1 075 pairs; `k = 1` limit pencils reach the target at 13/13 computable θ-instances and at 269/269 and 1 075/1 075 habitat instances |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/x0arms.py --lemmas` / `--exh 7` / `--exh 8 [--ear23 antecedent] [--delta0 off]` / `--exh 8 --contract off [--ear23 antecedent] [--delta0 off]` / `--exh 8 --contract cert-core --delta0 off` / `--round1 [--ear23 antecedent] [--delta0 off] [--contract off]` / `--tree NAMES` | ~4 s / ~2 s / ~17–24 s / ~17–20 s / ~24 s / ≤ 6 s / < 1 s | ibid. Step MC14, (MC-52)–(MC-57): the cut-vertex, bridge-path and leaf identities asserted on glued instances; the coverage of every simple 2EC graph on ≤ 8 vertices (7 980/7 980 with or without Step MC13's cells; `x8_60101824` left without (MC-54), in (MC-51)(c) at `δ = 0`); the uncovered graphs' cells; the hybrid recon's 48 no-arm graphs re-covered. A measurement, not a coverage theorem ((MC-61)) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/x0arms.py --pool habitats` / `--pool battery,thetas,smark` / `--pool peels,residuals`, each also with `--ear23 antecedent [--delta0 off]` | ~3–9 s / ~2–9 s / ~51–142 s | ibid. (MC-58): per population, covered members by first step, the terminal uncovered graphs and their cells (one structural class under `--ear23 none`, stuck at (MC-45)/(MC-46)); every population covered with `--ear23 antecedent` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/x0arms.py --necklace 8 [--ear23 antecedent]` / `--flatcore 8` | ~15–18 s / ~171 s | ibid. (MC-59), (MC-60): `N(3..8)` covered and attaining (`maincomp.census`); the flat-core kernel identity asserted at 2 080 pictures, with no jump |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earspan.py` | < 1 s | ibid. Step MC14's `a ≁ b` reading and (MC-54), second reading 2026-09-24: generic `λ` = 2 3 4 5 at `k = 1..4` in orbits (i), (ii), (ii′), (iv) and 1 3 4 5 in (iii); `⋂Λ₄ = 0` over 12 placements in every orbit. Independent of `earstep.py` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/orbitrule.py --cells8 --split7 60 --sparse 8` | ~16 s | ibid. Step MC15, (MC-73): `dim U = min(δ₂, 3)` and the orbit rule at all 491 `k = 2` cells on ≤ 8 vertices (0 mismatches) and 60/60 split-off instances; (MC-65) at 612/612 ordered pairs of the 19 tight graphs on ≤ 8 vertices |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/contractcheck.py --named --extra --hunt 8 --runs 6 --maximal 8` | ~28 s | ibid. (MC-74): additivity against `coreshrink`'s (i)/(ii) at the named cores and `K4pend`; (MC-67)(c) = the count at 291/291 pairs; 815/815 maximal simple-quotient pairs additive |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/kerm0.py` | ~14 s | ibid. (MC-69)(a)'s kernel identity asserted at 287 instances; `ε = 0` ⟹ no jump at 270/270 |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/coverstruct.py --necklaces` / `--exh 8` / `--witness 14` / `--witness 16 --smax 4 --cores K4,dC4` / `--additivity --witness 14` / `--additivity --witness 15 --smax 4 --cores K4,dC4` / `--pairs 7` | < 1 s / ~5 s / ~12 s / ~40 s / ~8 s / ~15 s / ~1.5 s | ibid. Step MC16, (MC-75)–(MC-89): the stuck families (0 usable chains, bead additivity asserted); (MC-77)–(MC-80) asserted on 16 / 990 / 1 061 𝒮-members; (MC-87) at 410 / 1 723 cores; (MC-88) at every pair on ≤ 7 vertices |
| `geng -C -d2 -t -q n 0:⌊(3n−4)/2⌋ \| PYTHONHASHSEED=0 python3 notes/scripts/w4/coverstruct.py --hunt -`, `n = 9..14` (nauty's `geng`, external) | `n = 14`: ~140 s | ibid. (MC-83): no stuck 𝒮-graph on ≤ 13 vertices; exactly one (`QsQsQ`) of 411 045 at `n = 14` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/deltapairs.py --witness` / `--exh 7 --minY --brute` / `--akb`; `splitcells.py --exh 8`; `splitdu.py --exh 8`; `lamguard.py [--replay \| --hand]`; `cellwit.py`; `aprime.py --u 6 7` | 0.2 s / ~30 s / 0.2 s; ~6 s; ~52 s; < 1 s; < 1 s; ~1 s | ibid. Step MC17, (MC-90)–(MC-107): the `(δ, δ₂)` relation at 11 693 pairs; Step MC11's histogram explained; the (MC-26) erratum's guarded intersections; `W1`, `W2`, `A⁶`, `A⁷` attain |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/chordprobe.py --exh 7` / `--exh 8 --nmin 8` / `--habitats --stride 12` / `--subdiv K4 --maxlen 5 --nsample 40` / `--random 60 --nmin 10 --nmax 14 --extra 4 --mindelta 3`; `thetapairs.py 13 1` / `15 3`; `apredraw.py`; `limitcheck.py`; `lamcap_recount.py`; `deltacount.py 7 300`; `starcap.py`; `lamab.py` | ~7 s / ~100 s / ~30 s / ~20 s / ~55 s; ~60 s / ~290 s; < 1 min each | ibid. Step MC18, (MC-108)–(MC-118): chord-point profiles; the last open ear cell's tested populations |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/relmax.py --lemma 8` / `--families` / `--witness 14` / `--witness 16 --smax 4 --cores K4,dC4` / `--pairs88 400` / `--cert`; `betaprime.py --cert` | ~52 s / ~31 s / ~11 s / ~47 s / ~13 s / ~57 s; ~1 s | ibid. Step MC16's second reading, (MC-119)–(MC-122): relative maximality gives additivity at every tested core; the `C6pend` refutation (MC-121) |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zsurvey.py --exh 8 --list`; `e3check.py --exh 8`; `zears.py --exh 8`; `zlemma.py --exh 8 --stuck 1500`; `zdirect.py --draws 1500`; `zk2k.py`; `zrand.py --seed S` / `zstuck.py --seed S`, `S = 1..3` | ~6 s; < 60 s; ~6 s; ~17 s; < 60 s; < 5 s; < 5 min total | ibid. Step MC19, (MC-123)–(MC-132): 79 feasible `exh8` graphs, 33 A′, nondegenerate attaining `Z`-points at 79/79; (MC-129)/(MC-130) asserted; `K_{2,3..10}` |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/zbridged.py --n1 8 --n2 8 --p3 3000 --seed 1`; `--n1 2 --n2 3 --p3 3000 --seed S`, `S = 2, 3` | ~12 s; ~2 s each | ibid. Step MC19's second reading, (MC-158): (MC-123)(⇐) at 376/376 feasible connected simple graphs on ≤ 8 vertices; 9/9 feasible non-2EC (H) graphs on ≤ 8 and 151/114/133 sampled, reduced and certified |
| `python3 notes/scripts/w4/mc15check.py --allgraphs 7`; `--exh 7`; `--mc66 7`; `--blowup 60`; `--tight 10 60`; `--tight 12 20`; `--mc67 6 300` | ~41 s; ~33 s; ≤ 5 s each | ibid. Step MC15's second reading, (MC-161): (MC-62)–(MC-67) at every simple graph on ≤ 7 vertices, seeded blow-ups to 31 vertices, tight graphs; 0 failures |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/wsearch.py`; `geng -C -d2 -t -q 13 0:17 \| PYTHONHASHSEED=0 python3 notes/scripts/w4/c1check.py` | < 1 s; ~24 s | ibid. Step MC21's second reading, (MC-163), (MC-165): 3 of 6 Case II-cyclic chains have an (MC-143) `W`; 46/46 C′-I chains certified |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/charcheck.py`; `thetareplay.py`; `lamreplay.py`; `rowcheck.py`; `M2 --script notes/scripts/m2/earbad_p{2,3,5}.m2` | ~35 s; < 1 s each; ~1.3 s each | ibid. Step MC20's second reading, (MC-167), (MC-168): characteristic-2/3/5 certificates, 123 OK; the `--thetas` draws were in `U`; `--lamcap`'s span-generic draws give the hand values |
| `python3 notes/scripts/w4/mc10indep.py all`; `bkwit.py`; `PYTHONHASHSEED=0 python3 notes/scripts/w4/rdreplay.py 7`; `dUreplay.py 7` | ~35 s; < 1 s; ~6 s; ~7 s | ibid. Step MC10's second reading, (MC-169), (MC-170): Steps MC1–MC6/MC10 re-checked, 0 failures; `q ∈ U` at 577/577; generic `dim U` = (MC-62)'s bound at 11 573/11 573 pairs |
| `python3 notes/scripts/w4/capcheck.py`; `nbarcheck.py`; `iffwit.py`; `PYTHONHASHSEED=0 python3 notes/scripts/w4/replay_odd.py` | < 1 s each | ibid. Steps MC17–MC18's second reading, (MC-171): guarded intersections agree with (MC-137)(c); the `W̄₄` limit at 20/20; the (MC-111)(d) witness; the two span-deficient draws `lamcap_recount.py` keeps |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/jjbuild.py --run`; `--selftest` | ~1 s; < 1 s | `notes/w4-pending/JJ-field-general/` (staged): 75/75 constructions non-degenerate at rank `t(G)` over GF(2¹⁶), GF(3¹⁰), GF(10 007); the Lemma 4.2 witness |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/certhand.py`; `certguard.py --lamcap` / `--replay` / `--thetas 5`; `orbitaudit.py`; `certsearch.py` | < 1 s; < 5 s / < 2 s / ~2 s; < 5 s; ~10 s | ibid. Step MC20, (MC-134)–(MC-141): (MC-89)'s certificate leaves by hand; the guarded `--lamcap` (all 16 cells equal the hand values) and `--thetas 5` (30/30 at certified `q ∈ U`); `--orbits`' characteristic-2 blind spot |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/earcover.py --necklaces`; `geng -C -d2 -t -q n 0:⌊(3n−4)/2⌋ \| … earcover.py --hunt - --full`, `n = 9..13`; `blobcount.py --necklaces` and with `geng` input, `n = 11..13`; `rigidclose.py`; `ringprobe.py`; `foldcheck.py`; `geng -C -d2 -t -q 13 0:17 \| … findcyc.py`; `cycprobe.py`; `cellclasses.py --exh 8` | ~20 s; 0.2–33 s; 8 s, < 1 min; ~1 s; ~85 s; < 1 s; < 1 min; ~2 s; < 1 min | ibid. Step MC21, (MC-142)–(MC-156): EAR covers 𝒮 at the stuck necklaces; the (c′) chain cells on 9–13 vertices; the class ring's folded point; the six Case II-cyclic chains certified |
| `PYTHONHASHSEED=0 python3 notes/scripts/w4/orbitlink.py --link` / `--witness` / `--e2e` | ~6 s / 0.3 s / ~21 s | ibid. Step MC13, (MC-173)–(MC-176), the Phase-40 ORBIT recon (2026-09-26): the refined 2-ear link certified at 1 500/1 500 adversarial orbit-(i) trials, and orbit (ii)'s families span only a 5-space; the subdivided-`K₄` witness (𝒮, no (MC-80) core, six `k = 2`, `a ≁ b`, `δ = δ₂ = 3` chains); (MC-176) end to end at 30 chains (6 witness + 24 capped) over certified-main pictures |
| `M2 --script notes/scripts/m2/lambda0.m2` | 0.1 s | workbook §(K-Λ) *Standing notation* + *Step 3* ((Λ0) and the `a`-line spans at the generic point; the widened span criterion) |
| `M2 --script notes/scripts/m2/anhr1.m2` | 1 s | workbook §(K-ann) *Steps A15/A16* ((ANH-14)(c)(d)(e), (ANH-15)(a)(b): the universal degree-12 polynomial, irreducibility, `det Gram = −C²`) |
| `M2 --script notes/scripts/m2/outerwide.m2` | 0.5 s | workbook §(K-out) *Step O12* ((OC-16): `Δ ≢ 0` at the local frame's generic point; the factorization `Δ = [a,u,b]·C₀(pt b)`) |
| `M2 --script notes/scripts/m2/framedom.m2` | 1 s | workbook §(K-frame) *Steps FR1/FR2* ((FR-M0)–(FR-M3): the determinant law over the function field, the pinned instance 4608, the Veronese ranks) |
| `M2 --script notes/scripts/m2/earbad.m2` | ~2 s | workbook §(K-main) Step MC13, (MC-45), (MC-46), (MC-47): the bad sets `B_k(r)` as Grassmannian subvarieties per flag orbit — `B₃(2) ⊆ B₂(2)` in all four orbits; `B₂` in orbits (i), (ii) is exactly the three families of (MC-46), inside `B₁`; orbits (iii), (iv) classified |

### `strata/` — body-hinge rank on realization subloci (2026-10-29)

A driver directory on the base layer, outside the PENCIL arcs. It imports
catalogued §1 primitives only (`exactcore`, `kbare_common.exact_deficiency`,
`pitch`'s `klein` / `det4` / `theta_edges`, `hybrid_gates.build_rigidity_extensors`).
Its per-mode prose is its module docstring, and its reading is
`notes/Strata.md`, which is also the evidence of PENCIL-D (Phase 42, `notes/Phase42-design.md`).
`oneclass.py` (2026-10-29) is a second driver here that imports `strata.py` (`core_def` and the
coverage helpers), so a change to `strata.py` obliges re-running `oneclass.py` too.

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/strata/strata.py --linear --mixed --perbody --examples --selftest --seed N`, `N ∈ {1, 2, 3}` | 20 s | `notes/Strata.md` *Evidence* (Results 1, 3, 5, 6, 7) |
| `python3 notes/scripts/strata/strata.py --complexes --residual4 --d4 --lifting --seed N`, `N ∈ {1, 2, 3}` | 20 s | `notes/Strata.md` *Evidence* (Results 3, 4, 8, 9, 11); its helpers `span_cap`, `det_exact`, `ext`, `fund_cycles`, `lovasz_rank`, `rig_rank_dot` are direction-local and deliberately not catalogued |
| `python3 notes/scripts/strata/strata.py --pd --seed N`, `N ∈ {1, 2, 3}` | 4 s | `notes/Strata.md` *Evidence* (Results 15, 16, 18: the pencil of `Pᵈ` at `d = 2..6`, the stable range and the deficiency lemma); `pd_pencil`, `subdivide` and `PD_PAST_CAP` are direction-local |
| `python3 notes/scripts/strata/strata.py --content --seed N`, `N ∈ {1, 2, 3}` | 4 s | `notes/Strata.md` *Evidence* (Results 20–22: Phase 42a's T1, T2 and the content-range graphs); `cert_search`, `cert_top` and `elementary_divisors` are direction-local |
| `python3 notes/scripts/strata/strata.py --oneear --seed N`, `N ∈ {1, 2, 3}` | 1 s | `notes/Strata.md` *Evidence* (Result 23: Phase 42a's T4, first half) |
| `python3 notes/scripts/strata/strata.py --short --seed N`, `N ∈ {1, 2, 3}` | 70 s | `notes/Strata.md` *Evidence* (Result 24: Phase 42a's T3, the short ears' danger cells); `def_certified` (a partition matched by a generic rank, past the DP cap), `rel_screws` and the ear specs are direction-local |
| `python3 notes/scripts/strata/strata.py --orbit --seed N`, `N ∈ {1, 2, 3}` | 60 s | `notes/Strata.md` *Evidence* (Result 25: Phase 42a's T4, second half, the orbit ears); `orbit_search`, `orbit_meet` and `orbit_cell` are direction-local |
| `python3 notes/scripts/strata/strata.py --coverage --seed N`, `N ∈ {1, 2, 3}` | 110 s | `notes/Strata.md` *Evidence* (Result 26: Phase 42a's T5, the coverage read at `D`); `core_def` (exact `def_D` of a subdivision, a DP over its core), `cov_cell` and `cov_core` are direction-local |
| `python3 notes/scripts/strata/oneclass.py --cores --necklaces`; `(for n in 4 5 6 7 8; do geng -C -d3 -q $n 0:12; done) \| python3 notes/scripts/strata/oneclass.py --g6 -` (nauty's `geng`, external) | 20 s; 50 s | `notes/Strata.md` *Evidence* (Result 27: Phase 42a's ONE-CLASS, a core at every `D ≥ 6` when `def_6 > 0` and no two bodies of degree two are adjacent); `least_rigid`, `necklace` and `BLOBS` are direction-local |

### `natural/` — the PENCIL-NATURAL recon's coverage probe (2026-11-07)

A driver directory on the base layer, banked in Phase 43a (`notes/Phase43a.md`, the PI's D4)
from the recon's track T2 and two of 43a's fresh reads. `shortrows.py` imports catalogued §1
primitives only (`nogood_subdiv.count_matroid_rank`, `kbare_common.exact_deficiency`), and
`check_sprime.py` (S′'s read) imports `shortrows.py`. The flatness read's four drivers are
stdlib-only and call `geng` by `subprocess`; `flatprobe.py` is their base, imported by the other
three, and each invocation's seeded stream runs across its `n` values, so the rows below fix the
grouping. Per-mode prose is in each module docstring; the readings are `notes/PencilNatural.md`
§3 (N3, N4) and `notes/Phase43a.md`. Exact arithmetic throughout. `shortrows.py` was banked
byte-identical to the recon's outputs but for
one line format: a set of rows printed in hash order now prints in the table's order, so two
lines of `--hub … --maxk 2` changed order, no figure. The recon's track T1 (N1) is Lean, a
spike and its stdlib inventory scripts, outside this harness: `notes/pencil-natural/`, where
Phase 43b's open extended the spike (its item 5) and added `n1c_graph.py`, and Phase 43c's open
added `NormalSpike.lean` (NORMAL's restated reduction and its caller), and SPRIME's pin
`SprimeSpike.lean` (Theorem S′, a kernel transport of its consumers, the liveness walk) with
`sprime_walk.py` (the walk's blueprint side and sweep, reading the spike's output), each with its
invocation in its own docstring (`notes/Phase43b.md`, `notes/Phase43c.md`).

| invocation | ~time | cited by |
|---|---|---|
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --validate` | 2 s | the deficiency oracles: pebble-game `def_D` and merged `def_D` against brute-force partition maxima at `D = 3, 6, 10`, and `def_6` against `kbare_common.exact_deficiency`, 286 random graphs |
| `(for n in $(seq 5 12); do geng -C -t -d2 -q $n $n:$(( (3*n-4)/2 )); done) \| PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --g6 --show 6` (nauty's `geng`, external) | 41 s | `notes/PencilNatural.md` §3 N3: the census at `n ≤ 12`, 10,310 class members |
| `geng -C -t -d2 -q 13 13:17 \| PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --g6 --show 4` (nauty's `geng`, external) | 155 s | ibid., the census at `n = 13`, 32,191 class members (42,501 with the row above; 0 stepless once open-ear-two and the split-off are dropped) |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --hub theta3,theta4,theta5,K4,K4+,tri21,tri2,C4dbl,W4,K5-e,prism,K33 --maxk 2 --show 6 --gap` | 22 s | ibid., the first hub sweep (4,781 class members; not exhaustive), with the 14-body `K₄` family where two-orbit is the only step, and N4's per-step gap table |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --hub K4,theta3,theta4 --maxk 6 --show 2 --gap` | 7 s | ibid., the second hub sweep (5,964; not exhaustive) |
| `(for n in $(seq 5 12); do geng -C -t -d2 -q $n $n:$(( (3*n-4)/2 )); done) \| PYTHONHASHSEED=0 python3 notes/scripts/natural/check_sprime.py`; `geng -C -t -d2 -q 13 13:17 \| PYTHONHASHSEED=0 python3 notes/scripts/natural/check_sprime.py` (nauty's `geng`, external) | 103 s; 209 s | `notes/Phase43a.md`, Theorem S′'s fresh read: S′ in its usable form, its P1 (a rigid `Z ∋ a, b` and a core avoiding `x₁`) and its `k = 2` adjacent-ends case at `def₃ = 0`, over the census's 10,310 and 32,191 class members; 0 failures. Imports `shortrows.py` (a sibling), so a change there obliges a re-run here |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/check_sprime.py --hub theta3,theta4,theta5,K4,K4+,tri21,tri2,C4dbl,W4,K5-e,prism,K33 2 < /dev/null`; `… --hub K4,theta3,theta4 6 < /dev/null` | 24 s; 7 s | ibid., the two hub sweeps (4,781 and 5,964; not exhaustive); 0 failures |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/dpcheck.py 3 4 5 6` | < 1 s | `notes/Phase43a.md`, the flatness read: `flatprobe`'s deficiency DP against brute-force partitions at `D = 3, 6` on every induced subgraph, 76 graphs (`geng -c -d2`, `n = 3..6`) and 4 witnesses, 0 mismatches; `def₂(K_{2,3}) = 0` |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/flatprobe.py 3 4 5 6 7`; `… flatprobe.py 8` | 4 s; 85 s | ibid.: (F) flat, the panel classes and the count at all 8,025 graphs of `geng -c -d2`, `n = 3..8`, exhaustive; a bad pair degenerate at 7,970 of 7,970; of 55 with none, one degenerate, infeasible |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/flatprobe.py witnesses` | 1 s | ibid.: `K_{2,3}`, the doubled triangle (its explicit nondegenerate realization), the bowtie, the triangle and `C₅` with a pendant triangle, with ranks against the target and the `d = 4` planes |
| `PYTHONHASHSEED=0 python3 notes/scripts/natural/specialprobe.py 4 5 6 7`; `… specialpanel.py 4 5 6` | 156 s; 6 s | ibid.: flatness at main pictures of `G` not admissible for `G[W]`, 23,259 of 24,446 cases found, affine at all; one plane at every body at all 1,371 |
| `(for n in 4 5 6 7 8 9 10; do geng -c -d2 -q $n $n:$((2*n)); done) \| PYTHONHASHSEED=0 python3 notes/scripts/natural/nondeg.py`; `… nondeg.py --validate`; `(for n in 4 5 6 7; do geng -c -d2 -q $n; done) \| … nondeg.py --converse` (nauty's `geng`, external) | 10 s; < 1 s; < 1 s | `pencil-theorem.tex`, *Open questions* (Phase 45d item 10; 2026-12-22): the 933 simple two-edge-connected graphs on 4 to 10 bodies that satisfy the two conditions of `lem:pencil-feasible-hub-conditions` (1, 3, 6, 16, 52, 175, 680) each have a nondegenerate realization over ℚ, exhaustive; none found at the 553 connected graphs of minimum degree two on 4 to 7 bodies that do not satisfy them. Stdlib-only |
| the five runs in the docstring of `notes/scripts/natural/nondeg_suff.py`: `g6 cert real`, `mg cert real`, `g6 real d4`, `g6 conv` (nauty's `geng` and `multig`, external), and `random 20000` | ~1 min each; ten bodies in four parts at once | `notes/PencilNondeg.md` §3 (Phase 46's open; 2026-12-22): at every multigraph tried that satisfies the two conditions, a nondegenerate realization over ℚ and the index choices of the proof; at `d = 4`, a random lift; none found at graphs with (A) and without (B). No rank is computed. Stdlib-only |

### `scenes/` — the PENCIL-SCENES recon and its worked examples (2026-11-09)

A driver directory, stdlib-only like `natural/`'s flatness drivers, banked with the recon of the
queued phase PENCIL-SCENES (`notes/PencilScenes.md` §4–§5). `q1_count.py` and `q1_sweep.py` were
written by the recon's Q1 agent and banked byte-identical (`q1_count.py`'s output reproduced
byte-identical); `q1_sweep.py` imports `q1_count.py`. `example.py` is the planning session's worked
examples. Exact ℚ throughout; `q1_count.py` also computes dim L(q) over GF(1000003) and GF(2¹⁶)
beside its exact-ℚ computation, as a cross-check of field generality, never in place of it.

| invocation | ~time | cited by |
|---|---|---|
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/q1_count.py` | 2 s | `notes/pencil-scenes/q1-count.md` §4: on 30 named and random graphs, def₂ = the vertex-boundary deficiency = 4n − 3 − rank of Whiteley 1989's count matroid, and dim L(q) = 3 + def₂ over ℚ, GF(1000003) and GF(2¹⁶); seed 20261109 |
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/q1_sweep.py` | 46 s | ibid., the sweep: 34,188 graphs (every labelled simple graph on n ≤ 6, 320 random on 7–10, one hand-made), no mismatch; dim L(q) at a picture on 81 of them; 126 random graphs needing the merge; seed 1109 |
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/example.py theta` | < 1 s | `notes/PencilScenes.md` §4: θ(2,2,3) at a fixed picture, its deficiencies, dim L(q), the ranks of P_q and of the flat, affine and fold configurations at d = 3 and 4, the fold's face planes and O3's bar condition; the admissibility guard's adversarial witness and negative control |
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/example.py cycle7` | < 1 s | ibid.: C₇ at seed 2, the ranks with zero, one and two heights at d = 3 and 4 (seed 1 draws an inadmissible picture, which the guard rejects) |
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/o3_check.py` | < 1 s | `notes/pencil-scenes/refs-liftings.md`, appendix, and `notes/PencilScenes.md` §4 O3: at θ(2,2,3) the face gradients of the scenes are motions of the bar framework (G, q); image of rank 3 in a 5-dimensional motion space, containing the translations and not the rotation. Written by the 2026-11-11 recon agent, banked with a docstring added |
| `PYTHONHASHSEED=0 python3 notes/scripts/scenes/lift_cycles.py` | < 1 s | `notes/pencil-scenes/simplify-i.md`, Step 1: at general points of ℚ⁴ on C₄–C₇ and K₂, the dimension of Part C's lift space against the motions of the body-hinge structure in 3-space; C₅ and C₆ are rigid with non-trivial lifts, K₂ flexes with none; seed 7. Written by the 2026-11-11 simplification recon agent, banked with its docstring's run line changed |

### `lifts/` — general lifts of general flat pictures (2026-12-22)

Stdlib-only, importing nothing from the harness; the main driver, `genlift.py`, was banked with the study of ORIGAMI and IDENT-PANEL
(`notes/Origami.md`, *A study before the open*). Exact arithmetic over the field of 2147483629 elements at random parameters, not
ℚ: its docstring says why an accident can only make a rank smaller. `--control` must report every case.

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/lifts/genlift.py ident2 --cases 4000 --seed 20261222` | 30 s | `notes/Origami.md`, *A study before the open*, and `notes/IdeaBacklog.md`, IDENT-PANEL: identified panel-hinge frameworks at d = 2, no exception |
| `python3 notes/scripts/lifts/genlift.py ident3 --cases 800 --seed 20261222`, and seed 20261223 | 30 s each | ibid., d = 3, no exception |
| `python3 notes/scripts/lifts/genlift.py origami --cases 4000 --seed 20261222` | 50 s | ibid., block-and-hole graphs, a general lift of a general picture, no exception |
| `python3 notes/scripts/lifts/genlift.py planes --cases 3000 --seed 20261222`, and seed 20261223 | 25 s each | ibid., a general plane for every block, no exception |
| `python3 notes/scripts/lifts/genlift.py free --cases 4000 --seed 20261222` | 40 s | ibid., flat bodies and bars without planarity, no exception |
| `python3 notes/scripts/lifts/genlift.py origami --formula --cases 1000 --seed 1`, and `free` | 10 s each | `notes/LiftRank.md` §2: the motions at a lift computed in the plane, no disagreement |
| the same with `--general` | 2 s each | ibid.: the same formula at general heights, for the general framework, no disagreement |
| `python3 notes/scripts/lifts/onebody.py --cases 60000 --seed 1`, and `--cases 25000 --seed 2 --free 8 16 --pins 4 9` | 35 s each | `notes/LiftRank.md` §2.1: a framework pinned at points of one plane, against pins in general position, no difference |
| the same with `--five --cases 25000 --seed 1 --free 8 12 --pins 4 6`, and `--five --cases 12000 --seed 2 --free 12 20 --pins 4 9` | 35 s each | ibid.: graphs with at least five bars at every free joint, no difference |
| `python3 notes/scripts/lifts/smallbody.py 8`, and `9 --part i/16` for `i = 0..15` | 2 s; 65 s each | ibid.: every framework with 8 or 9 free joints that a smallest exception could be, 5,340 and 1,537,861, no difference |
| `python3 notes/scripts/lifts/pieces.py --cases 12000 --seed s --free 8 12`, `s = 1, 2, 3`, and `--free 12 18`, `s = 11, 12, 13`; `--control` | 1 to 2 min each | ibid.: frameworks from `K_{4,6}`, `K_{5,5}`, bananas and others, no difference in 68,022, of which 5,852 could be smallest |
| `python3 notes/scripts/lifts/forced.py --cases 150 --seed 1` | 1 s | ibid. §2.2: four joints that every lift puts on one plane are rigid to each other, 4,754 of 4,754 |
| `python3 notes/scripts/lifts/hingeform.py --cases 1000 --seed 1`, and `--cases 3000` with seeds 21 and 22 | 3 s; 8 s each | ibid. §2.3: the formula for panels at hinges, right in 7,000, and no difference of the ranks |
| the same with `--cases 100 --seed 1 --control`, for each family | 2 s each | the control: 100 of 100 reported |
| `python3 notes/scripts/natural/parallel_rigid.py` | 25 s | `notes/Phase46.md`, item 8: claim (b) for multigraphs, the statement on graphs at d = 3 and 4 |

### `labels/` — the Phase-45b blueprint label rename (2026-11-18)

Not a numerics driver: a one-shot, stdlib-only text rewrite, committed because every script the
project runs is (`notes/Phase45b.md` slice 2). It holds the 54-entry old-to-new label list of
`notes/Phase45-design.md` §8.2 explicitly, matches whole labels only, and refuses to run on a
collision. It produces no figure.

| invocation | ~time | cited by |
|---|---|---|
| `python3 notes/scripts/labels/rename_pencil_labels.py --check` | < 1 s | `notes/Phase45b.md` slice 2: lists the files and counts it would rewrite; without `--check` it rewrites them (already run, 1121 replacements in 49 files). |
| `python3 notes/scripts/labels/rename_pencil_labels_45d.py`; `… --table` | < 1 s | `notes/pencil-read/item12-labels.md` (Phase 45d item 12): checks the 167 proposed names and counts the places; prints the table. `--write` applies it, after the PI's answers. Imports the script above, whose rules it follows. |

Per-driver prose — *what* each mode asserts — stays in the four per-directory
READMEs (`escape/README.md`, `kbare/README.md`, `w4/README.md`,
`m2/README.md`). This table is the canonical **invocation** list; those are the
canonical descriptions.

## 4. Conventions — mandatory

**Convention 0 (2026-09-02, direction BPROPER) — round-trip an ASSEMBLED table row through
the gate's own parser before quoting its numbers.** A gap-map row built programmatically
(fold a string, splice a new tail, rejoin the cells) can be *malformed* rather than merely
wrong: BPROPER's first assembly omitted the row's trailing `` ` |` `` delimiter, so
`notes/check-gapmap-cells.py` resolved only the status cell and **passed**, while
`notes/scripts/gapdiff.py` reported *3 DROPPED* — three labels that in fact live in the
close-it cell the parser never saw. The set-diff is therefore a **shape** check as well as a
content check, and neither gate alone certifies a row: re-read the edited row back through
`iter_row_cells` (or simply run both gates) before recording any figure from it.

1. **A degeneracy guard and a rank/dimension assert on every sampled object.**
   Not "usually"; every one. A sampled placement must assert its rank, a
   sampled span its dimension, a sampled normal that it is nonzero and that the
   basis it generates is independent. *This is the `plane_basis` precedent:* a
   sampler that silently returned two **parallel** in-plane directions whenever
   a normal's third coordinate was `0` produced a whole family of false
   "escape failures" (`widened.py --validate` 11/12, `--sample` 94/96, seed
   442). Nothing failed, nothing asserted, and the defect survived multiple
   dispatches until the `(K-tight)` re-pin found it. An assert on the sampled
   in-plane basis' rank would have caught it on the first run.

   **That precedent is NOT closed by `flanks.star_span_ranks`, and this
   paragraph used to read as though it were** (corrected 2026-08-06, *Harness
   debt* item 4; measurement in workbook §(K-out) **(OC-7)**). The `plane_basis`
   family struck **a second time**: `widened.place_pencil_general` still routes
   every *single-hub interior* through it, so at ≈ 9 % of habitat frames every
   such interior of one hub lands on **one line** — and there
   `star_span_ranks`, whose own docstring calls itself *"the genericity guard
   against the `plane_basis` artifact"*, still returns rank 3, because a
   *third* neighbour (placed by a different branch) spans the panel. So a green
   `star_span_ranks` is evidence about the hub's **star**, never that the
   sampler drew generically; the guard that catches this class is *no two hinge
   lines at a body coincide*, and a new sampler or battery **must** assert it.

   **ADOPTED 2026-08-06 (slice S2), and this is now a positive rule.** The
   composite `repin.star_generic` is the acceptance gate at every `w4/` site
   that used to test `star_span_ranks`; write new gates against it, never
   against the star-rank test alone. Consequence for how output is read: **a
   `place_pencil_general`-sampled battery may be quoted as a rate exactly when
   its acceptance gate is `repin.star_generic`** — which, after S2, is every
   battery except `outerline --pool` and `--build`, whose whole subject is the
   coincidence and which report it instead (each says so in its own output).
   How big the blind spot was, measured twice on different shapes:
   **32 of 357** POOL-G frames (≈ 9 %, (OC-7)) and **10 of 38** placeable
   samples at the 5-chromatic flank (26 %, `flanks --degen`), every one of the
   latter at the FULL target rank with all four conjuncts green.

   **`localtest.meet_line` now SIGNALS rather than raising (fixed 2026-08-06,
   slice S1).** It had been *documented* to signal "the two planes have no meet
   line" by returning a **zero direction** — and `widened.place_pencil_general`
   tested for exactly that — but with parallel normals every `2×2` minor
   vanishes, its base-point loop never bound `p0`, and it raised
   `UnboundLocalError`, so the caller's guard was unreachable in the one case
   it was written for. The loop now has an `else` branch returning a zero `p0`
   with the (already zero) `d`; the three pivot determinants **are** `±d`'s
   components, so "no pivot" and "`d = 0`" are the same condition and the
   signal is exact. The three caller-side `UnboundLocalError` catches
   (`outer.chart_point`, and `sigma.py --hunt`'s `coplanar_chain_placement` /
   `sidecond_placement`) are **retired**: at each, the signal path reaches a
   rejection with the identical return value the catch produced.

   **A caller MUST test `d`, and after the fix that is the whole guard.** The
   sites that already did: `widened.py:202`, `lambda.py:261/281/566`,
   `outer.panel_frame`. The sites that did **not**, and gained an explicit
   `assert` in the same commit rather than silently returning a zero direction
   — `localtest.sample_local`, `n9.place_pencil`, `pitch.py`'s (T3) block and
   `sweep_one`, `repin.control`'s meet-line print, and `lambda.py`'s seed-345
   panel-incidence witness. That last one is the instructive case: its
   neighbouring `rank([hat(M0), hat(M0+Md), hat(pt b)]) == 2` assert looks like
   a guard and is **not** one — at `Md = 0` its second entry equals its first,
   so it passes vacuously.
2. **Exact ℚ only.** `fractions.Fraction` throughout; no floating point, not
   even for a heuristic pre-filter. A GF(p) rank is allowed *only* as a
   certified lower bound for the rational rank, always with an exact-ℚ recheck
   of the attaining sample (`rank_modp` + `rank`).
3. **Seed every source of randomness.** `random.Random(<literal seed>)`, never
   the module-level `random`. Print the seed. A figure that cannot be
   reproduced from the printed seed is not evidence. If a driver prints a
   `set`, pin `PYTHONHASHSEED=0` when comparing runs, or sort before printing.
4. **Each headline claim needs a driver that tests *that sentence*.** Not a
   driver that tests a neighbouring proposition and is *believed* to cover it.
   If the workbook asserts "the transmitted wrench has pitch at every
   target-rank seed on the hard stratum", there must be a mode that enumerates
   target-rank seeds on the hard stratum and asserts `Q ≠ 0` on each. When a
   claim is refined, refine its driver in the same commit.
5. **Don't rewrite history to match a correction.** When a figure is found
   wrong, leave the script that produced it alone and record the correction —
   the way `widened.py` is "left unchanged as the record of what was measured"
   with the corrected reading in its README entry, and `saferes.py --prime`'s
   255/216/39 supersedes the workbook's original transcription. A superseded
   driver keeps running and keeps reproducing its old numbers.

   **What convention 5 does NOT say, stated because a docstring got it wrong**
   (`outer.py`'s module docstring until slice S3, 2026-08-06: *"never repaired
   — §4 convention 5 forbids touching `lambda.py`"*). Convention 5 forbids
   *rewriting a script so its old numbers look right*. It does **not** freeze a
   defective driver: a deliberate re-baselining commit that re-runs the
   modified driver's whole import closure and **repoints every moved figure in
   its owning workbook section, in the same commit**, is the sanctioned way to
   repair one. Convention 5 *prices* such a commit; it never vetoes it. (The
   2026-08-06 round is the worked example — and `widened.py` still went
   untouched, because there the freeze was the right call on its own merits,
   not because convention 5 compelled it.)
6. **A guard needs an adversarial witness it must reject** (dispatch-log
   **F13**: a guard observed only passing is untested). Landing a genericity /
   degeneracy guard is not complete until a driver mode *constructs* an object
   the guard must reject and asserts the rejection, together with the **pinned
   counter-fact** — what the previously-documented guard says on that same
   witness, which is what records why the new one was needed — and a **negative
   control** (the un-degenerated object must pass). Prefer a constructed
   witness to a sampled one: it does not depend on a lucky seed and it survives
   a later change to the sampler. The worked example is `repin.py --hinge`
   (constructed) plus `outerline --pool`'s field test (sampled), for
   `repin.star_generic`; see *The build plan* → *The adversarial test for scope
   (1)*.
7. **No `outer.sweep_shapes` count anywhere in the arc is a count of
   mathematical objects.** The pool overlaps named families
   (`theta3`/`theta4`/`K4`/`K4+par` plus simple `\|V°\| ≤ 5` graphs) and
   re-lists named habitats by design, so it carries isomorphic duplicates —
   measured at **433 labelled shapes for 14 isomorphism classes** (~31×
   average duplication, one class carried 49-fold; §(K-frame) continuation
   *Step FR7*, (FR-14)). Every figure quoted straight off `sweep_shapes` (or a
   census built on it) is therefore a **labelled-instance** count; read an
   "N of M" or "N/M %" from it as a pool ratio, never a class-level one, until
   it is re-keyed by isomorphism class — the correction §(K-ann) *Step A14*'s
   histogram needed.
8. **A cap/stride/sample bound must be disclosed wherever its result is
   quoted — everywhere, not just in the driver's own output.** A mode that
   truncates a search (a shape count, a stride, a sampled subset) can only
   report on what it actually covered; a "not realized in scope" / "N of M"
   reading taken from a capped mode is **evidence about the cap's boundary,
   never about the family beyond it**, until the same search is re-run
   uncapped or shown to be exhaustive by an independent argument. This has
   now bitten the arc **twice**, in two different mechanisms, which is why it
   is a standing rule and not a one-off fix: **(i)** the `notes/Phase39.md`
   gates paragraph's *check-gapmap-cells.py* cell-size cap (recorded
   2026-08-18/19) — a gap-map row silently approaching its character cap is
   the same hazard shape (a bound whose exhaustion would have silently
   constrained what the row could say) one level up, in documentation rather
   than in a driver; **(ii)** §(K-out)'s `outer.py --patterns` (direction
   LTWO, 2026-08-19, workbook §(K-Λ) *Step Λ11*): its recorded "only 4 of 8
   companion hub patterns realized in scope" was quoted for two weeks as
   evidence about the *family* of class shapes, when it was in fact evidence
   about `outer.shapes_from`'s `cap=400` argument — the `V5e8` leg capped at
   400 of 19 041 length tuples and never left split index 0 of 8, so 3 of the
   4 "unrealized" patterns were sitting inside the very shapes the sweep
   walked past. Uncapped at the exhaustive length bound the same family list
   realized 7 of 8. **Do not repeat the fix by re-baselining the capped
   driver** (`outer.py` was left untouched, per convention 5); the fix is a
   **new, uncapped** driver mode plus a corrected reading in the workbook,
   which is what *Step Λ11* did. (This convention's rule — "an exhausted cap
   is not a proof of nonexistence" — is promoted for any research-shaped
   phase to `RESEARCH-ARC.md` §5; this file stays the canonical detail for
   the numerics harness.)

## Divergences — same name, different semantics: **do not merge**

**`sample_side_config` (`w4/bsigma.py`) vs `plant_side` (`w4/bproper.py`).** The same
signature-shaped job — a legal pencil configuration of a *side* with §(K-bare-ext)
(BE-109)'s stratum planted — and **one line apart**: BSIGMA gives a hub inside the planted
plane a *random* flag through its point and then intersects, which collapses that hub's
neighbours onto a line and fails `assert_generic_star`; BPROPER gives such a hub **the
planted plane itself**. That one line is the whole of (BE-117): it takes the planted stratum
from 5 of 16 bucket-A topologies to 16 of 16. **Do not merge, and do not "fix" the BSIGMA
version** — its recorded figures ((BE-110)(iv)'s 668/544-row census) are landed evidence
taken under that distribution, and the disclosure that the distribution was the binding
constraint is (BE-117)'s own finding.

Consolidating any row below would change recorded figures. They are separate
functions that happen to share a name; each is reachable from §1 under its own
row.

**This discipline extends across the language boundary.** Every primitive
re-derived on the M2 side is a **divergence candidate**: it cannot import its
Python original, so it is a genuine second implementation of a §1 row, and
nothing but a check makes the two agree. The rule (`m2/README.md` convention 3)
is that each re-derivation names its canonical Python home at the definition
*and* is pinned by an explicit in-driver check — `lambda1.m2`'s (M0) pins the
bracket dictionary `B(C(uv), C(pq)) = [u,v,p,q]` that ties its Plücker order,
`hodge_star` and `klein` to `exactcore` / `repin` / `pitch`, and its (M1) pins
`cross4`'s sign and argument order. If an M2 re-derivation is ever found to
*differ* from its original, it becomes a row in the table below like any other
same-name-different-semantics pair — **do not** silently "fix" either side: the
Python figures are frozen, and §4 convention 5 applies.

| name | the divergence | ruling |
|---|---|---|
| `plane_basis` | Three copies of a **degenerate** construction: `localtest.plane_basis(n)` projects `eᵢ` onto the plane; `probe_zero`'s nested clone is the same formula over a closure; `kbare_common.plane_basis` is that formula *cleared of denominators* — a **different scalar multiple**, so it samples different points. All three return two **parallel** directions when a coordinate of the normal is `0`. | Left in place, each carrying a warning docstring. New work uses `repin.robust_plane_basis`. |
| `rvec3` / `rquat` / `rint` | `pencil_escape.rvec3` draws 3 × `rquat` = **6** rng values (numerator + denominator each); `kbare_common.rvec3` draws 3 × `rint` = **3** (integers only). Same name, different distribution *and* different rng consumption — swapping them reseeds every downstream sample. | Left in place. Check which model layer you are in before calling `rvec3`. |
| `build_rigidity` | `pencil_escape.build_rigidity(data)` takes a config dict and returns `(rows, er, C, idx, n)`; `kbare_common.build_rigidity(edges, pt)` takes two arguments and returns a different tuple. Different models, different call shapes. | Left in place. |
| `neighbors` | `exactcore.neighbors(edges)` keys only vertices the edge list touches; the 2-arg variant pre-seeds a key for **every** vertex of an explicit list, so isolated vertices survive as empty sets. | Merged where identical (`kbare_common`, `n9` now import the canonical 1-arg form); the 2-arg variant **renamed** to `pencil_escape.neighbors_seeded`. |
| `theta_edges` | `n9.theta_edges()` takes no argument and returns the hard-coded θ(4,4,3) on named vertices; `pitch.theta_edges(lengths)` is the general constructor. | Left in place (different arity). |
| `provably_infeasible` | `no_good_search` returns a **bool**; `nogood_subdiv` returns a **reason string or `None`** (`'no-hcard'`, `'two-hub-triangle'`). Truthiness coincides, the values do not. | Left in place. `no_good_search` is superseded as evidence; use `nogood_subdiv`. |
| `hcard_ok`, `is_spanning_c3`, `provably_feasible` | Same pair of files, independently written: `no_good_search`'s route through `kbare_common.closed_hub_nbhds` / `has_triangle`, `nogood_subdiv`'s through its own `hub_set` / `triangles`. Believed extensionally equal on the swept habitats; **not verified equal in general**. | Left in place. Do not assume equality; use `nogood_subdiv`'s. |
| `chn_sets` (`framedom`) | Set-valued closed hub neighbourhoods; the catalogued `kbare_common.closed_hub_nbhds` returns **cardinalities only** — same predicate family, different value type. | Left in place (the set structure is what `framedom`'s component tests consume). Prefer the catalogued form when only counts are needed. |
| `validate`, `witness`, `control`, `stratum`, `sweep`, `main`, `run_member`, `classify` | Driver-**mode entry points**, one per driver, named after the flag that selects them (`--validate`, `--witness`, …). Not primitives; each means something different per module. | Module-local by design. |
| `dot3` (`kslidecl`) | A 3-vector special case of `exactcore.dot`, kept local to the tetrahedral-basis code. | Harmless; prefer `exactcore.dot` in new work. |
| `build_fixed_config_params` (`grid`) vs `build_fixed_config` (`closure`) | Same job — build the σ-fixed grid configuration from a ruling colouring — but `grid.build_fixed_config_params` takes the per-class ruling parameters as **arguments** instead of hard-coding component indices; needed because the component-index point is **not generic** (§(K-grid) (GR-4): 10/688 special-value overshoots) and every census miss must be retried at random parameters before being called structural. | Left in place. `closure.build_fixed_config` figures are frozen; parameter-sensitive work uses the `grid` variant. |
| `span_meet` (`lambda`) vs `meet_param` (`outer`) | Same *job* — "where do these two subspaces meet" — different ambient and different return. `span_meet` intersects two subspaces of **ℚ⁶** (it is hard-coded to that ambient, `for r in range(6)`) and returns a basis; `meet_param` meets two **coplanar lines of ℚ³** and returns the *parameter* of the meet along the second line, or `None` for a meet at infinity. `span_meet` cannot be called on the ℚ⁴/ℚ³ data, so this is rule 3's "it must differ, so give it a different name". | Both stay. Use `span_meet` for Λ²-level meets, `meet_param` for the two marked points on the meet line `M`. |
| `repin.lambda2_plane` vs `sigma.lambda2_perp` | Same *space* — `Λ²` of a plane, 3-dimensional — from different data. `lambda2_plane(pt_h, nrm_h, rng)` takes an **affine** hub point + 3-normal, samples three in-plane points through `plane_pts`, and **consumes rng**; `lambda2_perp(nu)` takes a **homogeneous** 4-covector and wedges a basis of `nu^⊥`, deterministically. `sigma.py` works entirely in homogeneous data (at `σu` the "points" are another configuration's normals, which no affine hub datum expresses), so it cannot call the first; and swapping either way changes the rng stream. | Both stay. Use `lambda2_plane` inside the affine samplers, `lambda2_perp` in homogeneous code. |
| `flanks.nondeg_conjuncts` vs `sigma.nondeg_conjuncts_hom` | Both test all four conjuncts of `IsNondegPencilRealization`. `nondeg_conjuncts(edges, placed)` takes an **affine placement** and *derives* the normals itself (through `kbare_common.verify_pencil_witness`), returning `(True, normals)` or a named failure; `nondeg_conjuncts_hom(edges, V, P, N, hubs)` takes homogeneous points **and** normals as independent inputs and returns a 4-tuple of bools. The first cannot express `σu` at all, since there the points *are* another configuration's normals and no affine placement produces them. | Both stay. The `_hom` suffix marks the homogeneous model; do not merge. |
| pencil-frame samplers: `lambda.sample_local_frame` vs `widened.place_pencil_general` | Both place a pencil-generic configuration, and they are **not** interchangeable in two independent ways. **(a) Different in-plane sampler.** `sample_local_frame` uses the **robust** `repin.rob_in_plane` for every panel-constrained interior; `place_pencil_general` routes a **single-hub** interior through the *degenerate* `localtest.in_plane_point` (the `plane_basis` family above). Swapping either way changes which points are drawn, and in the degenerate direction it reintroduces exactly the defect that silently contaminated several passes' recorded escape figures. **(b) Different object.** `place_pencil_general` places a **whole graph**; `sample_local_frame` places only the *local frame* of a companion split (`b, x₁..x_{k−1}, c, a`, the two panels, the meet line `M`) and models the far graph by **synthetic** far-hub-neighbour normal constraints — which is precisely what §(K-Λ)'s class-uniformity claim over the 38 local strata needs, and what a whole-graph placement cannot express. | **Do not merge, and do not "unify" the sampler.** Habitat-level (K-Λ) frames go through `lambda.habitat_frame`, which calls `repin.seed_probe` (hence `place_pencil_general`) deliberately, so both samplers appear in one driver by design. |
| skeleton habitat checks: `optc.skeleton_check` vs `breakhunt.skel_ok_multi` | Same predicate (every PROPER closed whole-path sub-multigraph has `f <= -1`) on **different data**. `skeleton_check(skel, apex, lengths)` keys lengths by the edge **pair**, so a parallel skeleton edge silently overwrites its twin — fine for the four **simple** skeletons `optc` probes, wrong for a multigraph. `skel_ok_multi(skel, lens)` takes lengths as a **list parallel to `skel`**, so it sees parallel edges, which is what `--arith`'s sweep over `gridcol.cubic_iso_classes` (whose classes are multigraphs) needs. | **Do not merge and do not "fix" `optc`.** Its recorded C2 figures are keyed to its own signature, and the two agree on every simple skeleton — which is the only input `optc` ever passes. A new multigraph consumer uses `skel_ok_multi`. |
| pencil samplers, third member: `danger.sample_dz_pencil` vs `breakhunt.sample_pencil_bfs` | Both place a whole-graph pencil configuration in the `kbare` carrier. `sample_dz_pencil` hard-codes the apex name `'h0'`, places its hub neighbours through the **degenerate** `kbare_common.point_in_plane3`, and gives every other hub a panel through whatever is placed **already** — so it is correct only when no other hub has three already-placed hub neighbours, and it fails loudly otherwise. `sample_pencil_bfs` propagates panels by **BFS over the hub-hub adjacency graph** (so any hub-adjacency topology works), never calls the degenerate family, and takes a `degen=` stratum selector. | **Do not merge.** Swapping `sample_dz_pencil` for the BFS sampler would move every recorded DZ/C2 figure of `danger.py` and `optc.py`; the two agree on the *verdicts* at DZ (114/114, 138/138 reproduced independently in `breakhunt.py tiers`), which is the cross-check, not on the points drawn. |

**One TRANSIENT exact duplicate — CLOSED by S2 (2026-08-06).**
`repin.hinge_coincidences` (added by slice S1) and `outerline.hinge_coincidences`
(written locally when (OC-7) measured the defect) were the **same predicate with
the same signature and the same semantics** — the second was not a second
implementation to be reconciled, it was the first one's origin. S1 could not
retire it because `outerline.py` was outside S1's edit list; **S2 deleted the
local copy and `outerline` now imports `repin`'s**, in the same commit that
adopted the guard. `outerline.degenerate_sampler` stays local by design: it is
a question about `widened`'s **sampler**, not about a configuration, so it does
not belong among the configuration guards. (Kept as a row here because a reader
meeting the retired name in git history would otherwise look for a semantic
difference — there was none.)

Merged in the 2026-08-05 rewire (verified semantically identical, then gated
figure-invariant): `rref`, `rank`/`rank_exact`, `nullspace`, `left_nullspace`,
`dot`, `PL`, `wedge2`, `hat`, `perp_basis` (two copies each, `pencil_escape` ⊕
`kbare_common`); `cross`/`cross3` (three copies: `gate2`, `pitch`, `repin`);
`neighbors` (`kbare_common`, `n9`); `K4`/`K5_minus_matching` (three copies:
`localtest`, `probe_zero`, `run_habitats`).

## Harness debt — four rounds PAID (S1–S4 2026-08-06; the move-down round 2026-08-20; the GFLIP balance-layer move-down 2026-08-25; the GCHEAP/GPRICE balance-layer extension 2026-08-25), **thirteen items outstanding**, plus FOUR *Recorded observations* deliberately unfixed (one of them NARROWED by BNONUNI's `prof=` thread, 2026-09-09)

**Twelve items are outstanding** — the eleventh added 2026-09-03 (direction
BDEGTWO, the **silent `bimage.span` width defect**, its own section at the
end of this list, and the **second** silent-correctness hazard here after
`bimage.pt_in`'s truncation), the **twelfth** the same day (direction DSAT,
`dominance.py`'s split-seed and habitat device set, its own section below).
*(This sentence read "Eleven" until 2026-09-08 while the heading said twelve;
enumerated at the BINSERT landing — ten UNPAID `### New item` subsections, plus
`bimage.pt_in` and BLINE's pair, which this prose carries without subsections
of their own — and the **heading** was the correct half.)* **The first ten: `zneq.ledger`** (deliberately deferred to a
round that can re-run `oschu --gtarget` / `--census1` / `--census2`), **the
`kbare/` sibling-import set** that probe KBARE-FALSIFY created,
**OQRANK's two arrivals** (`out_classes`/`shape_key`/`tree_triple`),
**the GBLAW + GXESC reversal-model sibling imports**, **WTRI's duplicate of
`saferes.prime()`'s pool** (**OVERDUE since 2026-09-03**: RPOOL is its third consumer), **`bsigma.wedge3`'s second consumer** (BPROPER, **OVERDUE since 2026-09-08**: BSERIES is its third —
*this list had omitted it; added at the BOPEN landing, 2026-09-02*),
**GLIST's five-device sibling import of `gpack.py`**, **BOPEN's second
consumer of `bproper.py`'s peel constructors** and, added at the **BLINE**
landing (2026-09-02), **`bimage.pt_in`'s silent `K⁴` truncation** and
**BLINE's third consumer of `bproper.py`'s peel constructors plus its first of
`bopen.sat_locus`** — **UNPAID** by the same rule that forbids a dispatch from
moving a landed name. The **eleventh**, added at the **BDEGTWO** landing
(2026-09-03), is **`bimage.span`'s silent width-6-only special case**, its own
section at the end of this list; the same landing adds a *fourth* consumer of
`bproper.composite`/`core_of`, a *second* of `bopen.chart_data`/`sides_of`/
`slide` and of `bline.longcore_library`/`rand_line`/`rand_subspace`/`star_ok`,
all folded into the same standing sibling-import item rather than opened as
new ones. **BARCH (2026-09-03) adds the next `w4/` consumer of the same chain** —
`barch → bdegtwo → bline → bopen → bproper → bsigma → bsatur → … →
kbare_common`, eleven deep — plus a **fifth** consumer of `bproper.core_of`, a
**second** of `bdegtwo.fibre_k`/`fibre_kind`/`sharp_data`, a **fourth** of
`bline.longcore_library`, a **first** of `bline._arc` (a *private* helper —
recorded as such) and the next of `bsigma.sample_side_config` /
`binduc.assert_generic_star`/`motion_space` / `pitch.klein`/`Q`, **all folded
into the same standing item, NO MOVE MADE**. It opens **no new hazard item**:
all three recorded silent hazards were navigated (no `Λ²`-side draw through
`pt_in`; no width-12 object through `span`/`dim`/`isect`; `bwin` not imported
and `barch._aff3` returns a TUPLE), and its own `bimage.span` finding is a
**second face of the existing eleventh item**, not a twelfth.
**OBAR (2026-09-03, arc ordinal 78) RE-DATES the `pitch` move-down
trigger at a SIXTH consumer.** `w4/obar.py` imports `pitch.H_motions_vbc`
(after `outerwide`, `dominance`, `lambda`, `outer`, `outerline` — six now) plus
`pitch.klein`/`pitch.Q`/`pitch.theta_edges`, `repin`'s `seed_probe`/
`hodge_star`/`span_basis`/`in_span`, and `localtest.meet_line`. **NO MOVE
MADE**, by the standing rule that a dispatch does not move a landed name;
folded into this same item rather than opened as a new one. It opens **no new
hazard item**: `bimage` and every `kbare/` module are **not imported at all**,
so the `pt_in` truncation, `bimage.span`'s width-6 special case and
`bwin.dehom`'s list return are all unreachable from it rather than merely
avoided; and every `localtest.meet_line` call is followed by an explicit
`assert` on the returned direction, §4 convention 1's signal-not-raise
contract, the idiom `pitch.transfer_probe` already uses.

**BSCOND (2026-09-03) adds the next `w4/` consumer of the same
chain** — `bscond → bwin → bsharp → bearfull → bearcase → bimage → btwocut →
binduc → bzavoid → kbare_common`, ten deep — plus a *second* consumer of
`bwin.k4_span`/`k4_isect`/`resweep`/`full_measure`/`boundary_plane`/
`pt_on_line`/`dehom`/`series_data`/`theta_chain`/`window_battery`, **all
folded into the same standing item, NO MOVE MADE**. It opens **no new hazard
item**: both recorded silent hazards were navigated (no `Λ²`-side draw
through `pt_in`; every `K⁴` subspace through `bwin.k4_span`/`k4_isect`, the
pre-existing guards, so `bdegtwo.k4span`/`k4meet` are left alone), and its
own `dehom` finding is a *Recorded observation* rather than a debt item
because the fix is at the call site.

**BSERIES (2026-09-08, arc ordinal 83) adds the next `w4/` consumer of the same
chain** — `bseries → bscond → bwin → bsharp → bearfull → bearcase → bimage →
btwocut → binduc → bzavoid → kbare_common`, **eleven deep** — plus a **THIRD**
consumer of `bsigma.wedge3` (its own item above, now **OVERDUE**), a **first**
of `bscond.aff`/`pt_in_plane`/`rand_lam2_sub`, a **first** of
`bwin.d_min_of`/`theta4`, a **second** of `bimage.alpha_plane`/`lam2`, a
**first** of `bsharp._relabel` (a *private* helper — recorded as such, the same
disclosure BARCH made for `bline._arc`), and the next of
`bsharp.guarded_draw`/`is_series_end`/`usable_first_edges` and
`bearfull.dist_in_graph`. **All folded into the standing sibling-import item, NO
MOVE MADE.** It opens **no new hazard item**: all three recorded silent hazards
were navigated — no `Λ²`-side draw through `bimage.pt_in`; every `K⁴` subspace
through `bwin.k4_span`/`k4_isect`, never `bimage.span`/`isect`, so the width-6
special case is unreachable with a `K⁴` input; and **every point the module
writes into a configuration goes through `bscond.aff`**, so `bwin.dehom`'s list
return cannot defeat `assert_generic_star`'s tuple comparison. That last one is
the first time the `aff` fix has been **consumed by a later direction** rather
than re-derived, which is what recording it at the call site was for.

**The `pt_in` item, stated once because it is SILENT.** `bimage.pt_in` builds
its return with `for k in range(4)`: it is a `K⁴` helper, and calling it on a
subspace of `Λ²K⁴` (a `sigma_at`, a `klein_perp`, any 6-column span)
**truncates every basis row to its first four coordinates** and returns a
vector in the wrong space, with **no assert firing anywhere** — the caller
just gets a subspace of the wrong dimension and, typically, silently builds
zero witnesses. It bit twice while `w4/bline.py` was written. `bline.sub_pt`
is the widened local version and carries the warning in its docstring. The
right fix is a width parameter on `pt_in` itself, which touches every consumer
and re-baselines their figures, so **no move made**; until then, **a `Λ²`-side
draw must not go through `pt_in`**. Everything else is paid: the first round's four items are in the
*ALL FOUR CLEARED* block immediately below (kept in the past tense as the record
of what was wrong), the five §2-rule-2 move-downs the sixth-to-eighth
fan-outs accumulated are in the three *New item* subsections after it, each
marked **PAID 2026-08-20** with the round's own write-up after them, the
eleven-device GFLIP balance-layer move is marked **PAID 2026-08-25**, its
own dedicated payment commit, and the GCHEAP + GPRICE items (paid together,
per the GPRICE entry's own instruction) are marked **PAID 2026-08-25**
directly below it — nine more devices folded into the same
`gridbal_common`, plus two in-place §1 cataloguings. Two
*Recorded observations* also remain deliberately unfixed and say so.

### Round one — four items, **ALL FOUR CLEARED**; **CLOSED** (S1–S4, 2026-08-06)

Named as a list (2026-08-05; item 4 added 2026-08-06) so a successor does not
rediscover them one at a time. **The debt was one-directional and it
accumulated**: every item was parked because *"figures do not move"* and *"fix
the bug"* point in opposite directions, and each new driver that depended on the
current state raised the price of the eventual fix. The re-baselining round
below is the deliberate commit sequence that paid it once; it **closed
2026-08-06** with all four items cleared. The per-item entries are kept in the
past tense as the record of what was wrong and what replaced it — read the
**CLOSED** block for the rules that bind new work.

1. **CLEARED (S1, 2026-08-06) — `localtest.meet_line` raised instead of
   signalling.** It was documented to signal "the two planes have no meet line"
   by returning a **zero direction**, and `widened.place_pencil_general` tested
   for exactly that — but when the two normals are **parallel** every `2×2`
   minor vanishes, its base-point loop never bound `p0`, and it raised
   `UnboundLocalError`, leaving the caller's guard **unreachable in the one case
   it was written for**. It now returns a zero `(p0, d)`; the three caller-side
   catches (`outer.chart_point`, `sigma.coplanar_chain_placement`,
   `sigma.sidecond_placement`) are retired, and the six direct callers that
   tested nothing gained an explicit `assert`. Full detail in §4 convention 1.
   `meet_line` (`escape/localtest.py:57`) is imported by **seven** modules —
   `n9`, `widened`, `repin`, `pitch`, `lambda`, `outer`, `sigma` — plus its own
   internal use in `sample_local`; `widened` is the one usually forgotten, and
   it is the one that mattered, since `place_pencil_general` is where the raise
   escaped into the whole `w4/` chain.
2. **CLEARED (S3, 2026-08-06) — `lambda.omega_curves` codes the widened
   (Λ0f′).** It used to code the **superseded** (Λ0f), whose bracket
   equivalence carries the two middle brackets but not the three Gram factors
   `g₁₃g₁₄g₂₄`, so it raised at a `g₁₄ = 0` frame — a point that became
   *reachable* only when `outer.py --geom` constructed it (2026-08-05), and
   which the driver could then only catch and report (workbook §(K-Λ)
   *Step 3a*). The two asserts now test `Π± ≠ 0` in full, so the criterion
   *predicts* the drop rather than contradicting it; with `strict=False` the
   returned off-pattern dict carries `gram = (g₁₃, g₁₄, g₂₄)` so a consumer
   can tell a middle-bracket failure from a Gram one. One figure moved,
   `outer.py --geom`'s, repointed in the same commit.
3. **CLEARED (S1, 2026-08-06) — `star_span_ranks` moved down to `repin`.** It
   had six consumers — `flanks` itself plus the five modules that import it
   (`dominance.py:93`, `sigma.py:58`, `outer.py:129`, `closure.py:56`,
   `outerline.py:160`), and a seventh indirectly through `dominance.base_seed`
   (`annih`) — past §2 rule 2's own trigger. `flanks` re-exports it, so all
   five importers are unchanged and no figure moved. (**Recorded as four until
   2026-08-06**, here and in §2; `closure` and `outerline` were missing from
   both lists. The count is the *trigger* for rule 2, so an undercount is not
   cosmetic.)
4. **CLEARED (S1 defines the guard, S2 adopts it; 2026-08-06).** The guard
   `repin.star_generic` — *no two hinge lines at a body coincide*, on top of
   the star-rank test — exists with a **constructed** adversarial test at
   `repin.py --hinge` and, since S2, a **sampled** one at `outerline --pool`
   ((OC-9)). It is the acceptance gate at every `w4/` site that had the
   star-rank test, with **two deliberate exceptions that are recorded, not
   silent**: `outerline --pool`'s (OC-7) diagnostics and `outerline --build`'s
   coincidence-freeness report, which *measure* the coincidence — a hard reject
   there would have deleted the measurement that opened this round. **The
   standing rule below is replaced, not merely lifted**: a
   `place_pencil_general`-sampled battery may be quoted as a rate exactly when
   its acceptance gate is `repin.star_generic`; the two measuring modes say so
   in their own output. All four F13-falsified claims are repaired
   (`star_span_ranks`' docstring in S1; `dominance.base_seed`'s "rejected, not
   measured", `flanks --degen`'s two, `outer.chart_point`'s and `flanks`' module
   docstring in S2).
   The original entry: **`widened.place_pencil_general`'s in-plane sampler
   degenerates at ≈ 9 % of
   habitat frames, the degeneracy FORCES `λᵢ = 0`, and `flanks.star_span_ranks`
   — the documented guard against exactly this — does not catch it** (added
   2026-08-06; measured by `outerline.py --pool`, workbook §(K-out) **(OC-7)**,
   the canonical home). It routes every *single-hub interior* through
   `localtest.in_plane_point`, whose `plane_basis` is the degenerate member of
   the *Divergences* table, so when it fires at a hub **every** such interior of
   that hub lands on one line and the hub becomes a free rotor: **32 of 357**
   POOL-G frames, and the implication *degenerate ⟹ `λᵢ = 0`* holds 15/15 on the
   `b` side and 18/18 on the `c` side. No `IsNondegPencilRealization` conjunct
   excludes it either. **This is the second recorded `plane_basis` contamination
   — the first is the 2026-08-02 `(K-tight)` re-pin's phantom escape failures,
   `notes/dispatch-log.md` — and the FIRST in which the documented guard
   failed**, which is why §4 convention 1's precedent paragraph no longer reads
   as though `star_span_ranks` closes this class. The correct cheap guard is
   *no two hinge lines at a hub coincide*, which `outerline.py` implements
   locally. **Standing consequence, binding now and not waiting for the fix
   (§(K-out) states it as a rule): no `place_pencil_general`-sampled battery may
   be quoted as a *rate*, or as evidence about a *generic* chart point** — quote
   POOL-G-style figures over the coincidence-free sub-pool. Negatives (`0 hits`)
   and positive existence witnesses are unharmed, one-directionally: a
   degenerate draw creates neither a false hit nor a false witness. *(That
   prohibition is **superseded** — the CLOSED block's rule (i) is what binds
   now. It is quoted here verbatim only as the original entry.)*

**No defect on this list corrupts a recorded figure — items 1–3 fail loudly,
and item 4 is one-directional** (it can only manufacture `λᵢ = 0` events, so it
touches *rate* readings and nothing else) — and item 3 is placement, not
correctness. But each fix touches a module the whole `w4/` stack
imports, i.e. it owes the full re-baseline of *figures do not move* (second
bullet), including the two invocations that exceed a 600 s foreground budget.
**The recorded option is one deliberate re-baselining commit clearing all
four at once**, which pays that cost exactly once; opening it is a coordinator
decision, not something a research dispatch should do on the side. Item 4 is
the one that most raises the price of waiting: every new habitat battery drawn
through `place_pencil_general` inherits the exposure, and its figures then have
to be re-read under the coincident-hinge guard rather than simply re-run.

*(That paragraph is the pre-round assessment, kept because it is the argument
for the round's shape. One clause is now known to have been too generous: item
1 "fails loudly" was true only **before** its fix — the whole point of the S1
addendum below is that making it signal instead of raise would have converted
that loud failure into a **silent wrong answer** at six unguarded call sites,
which is why they were guarded in the same commit.)*

> **OPENED 2026-08-06 — user-adjudicated, verbatim: *"let's fix the harness and
> clear any debt there while you're at it."*** The trigger was item 4: a
> *mitigation for a recorded defect turning out ineffective* is a different
> event from a latent bug, because it means the recorded defensive story is
> false wherever it is quoted (dispatch-log **F13**). The round clears **all
> four items in one commit sequence**, which is the whole point of the
> "one deliberate re-baselining" framing — a partial fix pays the re-baseline
> cost without buying the invariant back.
>
> **Scope, in the order the price is paid.** (1) Fix `star_span_ranks`, or add
> the guard it fails to supply, so the coincident-hinge / free-rotor
> configuration is *rejected, not measured* — and give it an **adversarial
> test** (a witness it must reject), per F13: a guard observed only passing is
> untested. (2) `localtest.meet_line` to signal rather than raise, retiring the
> caller-side `UnboundLocalError` catches. (3) `lambda.omega_curves`' coded
> (Λ0f) equivalence at the newly-reachable `g₁₄ = 0` points, whose underlying
> cause is that it codes the superseded (Λ0f) rather than (Λ0f′). (4) Move
> `flanks.star_span_ranks` down to `repin` (six consumers, past §2 rule 2's
> own trigger) — do this *with* item 1, since both touch that function.
>
> **Then the re-baseline itself, and it is the expensive half.** Every recorded
> figure re-runs; each change is either **byte-identical** (state it) or a
> figure that **moved**, in which case the workbook section owning it is
> repointed **in the same commit** and the movement is explained — a moved
> figure is a mathematical event, not a chore. Budget for the two invocations
> exceeding a 600 s foreground budget (`flanks.py --limit`, `lambda.py --adv`)
> and run them in separate foreground calls. Expect figures to move **only**
> where item 1 bites; if a figure moves elsewhere, stop and surface it.
>
> **Read F13's figure classification before deciding what to re-read rather
> than merely re-run:** *rates* drawn through `place_pencil_general` are
> exposed; *identities* and *pointwise existence witnesses* are conservative
> under the defect and do not move. `§(K-out)` is already restricted to its 318
> coincidence-free frames; `§(K-ann)` is flagged for a check and expected clean
> on this classification, but the check is owed, not assumed.

> **CLOSED 2026-08-06 by slice S4.** All four items cleared, every recorded
> figure re-baselined, every moved figure repointed in its owning workbook
> section in the commit that moved it. This block is what binds new work; the
> per-slice detail is in *The build plan* below and its three addenda.
>
> **Cost against prediction.** The plan's re-baseline arithmetic was accurate
> and its *mathematical* predictions held; what it under-called was its own
> edit lists. Row/figure ledger: **S1** 96 invocations, 95 byte-identical + 1
> identical modulo its own wall-clock print, **0 moved** (predicted 90/90
> identical, and any movement would have been a bug *in S1*); **S2** 41
> invocations, 21 identical, **20 moved** (predicted "rates move; identities,
> ranks and pointwise witnesses do not" — held **exactly**, not one identity,
> rank or attainment changed its verdict, and three figures *improved to their
> bound* because the contaminated draws were precisely the ones that had missed
> it); **S3** 21 invocations, 20 identical, **1 moved** (predicted: exactly
> `outer.py --geom`). Total **260** completed invocations (96 baseline + 96 S1
> + 41 S2 + 6 + 21 S3) against the chaining licence's **254** projection (its
> "242 driver runs" counted §3 *rows*) — the +6 is S3's cross-closure
> re-capture of the six `lambda` rows at S2's HEAD, which was itself a check
> and confirmed S2 stayed
> inside its declared closure. Every slice found something the plan had not
> (S1: a **sixth** unguarded `meet_line` caller; S2: the guard's site is
> `clean_pencil_seed`, not `nondeg_conjuncts`, and the field test's expected
> *equality* is refuted in the safe direction; S3: the moved print widened on
> purpose), all recorded in the addenda rather than absorbed. **F13's figure
> classification is now a validated triage tool, not a hypothesis.**
>
> **TWO PROHIBITIONS ARE LIFTED. Both were quoted in several places, so a
> reader meeting an un-repointed copy should treat it as stale.**
> **(i) The rate prohibition** — item 4's *"no `place_pencil_general`-sampled
> battery may be quoted as a rate, or as evidence about a generic chart
> point"*. **Replaced, not merely lifted**, by the positive rule in §4
> convention 1: **a battery may be quoted as a rate exactly when its acceptance
> gate is `repin.star_generic`** — which, after S2, is every battery except
> `outerline --pool` and `--build`, whose subject *is* the coincidence and
> which report it instead (each says so in its own output). §(K-out)'s POOL-G
> rates are quoted over the 318 coincidence-free frames, or the 299 the
> composite guard accepts ((OC-9)), never the raw 357.
> **(ii) `outer.py`'s "§4 convention 5 forbids touching `lambda.py`"** — false
> as stated, repaired in S3, and now answered in convention 5 itself:
> convention 5 forbids rewriting a script so its old numbers look right, and
> **prices** a deliberate re-baselining repair rather than vetoing it. The
> freeze that *does* still hold is `widened.py`'s, on its own merits (it is the
> record of what was measured, and the round deliberately declined the sampler
> repoint — *Scope (1)* below).
>
> **THE NEW POSITIVE RULES.** (a) **`repin.star_generic` is what a new sampler
> or battery tests** — closed stars of full rank 3 **and** no two hinge lines
> coinciding at a body. Never the star-rank test alone: `star_span_ranks` is
> evidence about a hub's *star*, never that the sampler drew generically —
> its own docstring claimed otherwise, and that claim is what F13 falsified.
> (b) **A guard needs an
> adversarial witness it must reject** — now §4 convention 6, with the pinned
> counter-fact and the negative control that make the test say why the *old*
> guard was insufficient. (c) The **round shape itself** is the sanctioned way
> to repair a driver defect: fix, re-run the whole import closure, repoint each
> moved figure in the same commit, and treat a moved figure as a mathematical
> event owing an explanation. Two of this round's twenty-one moves were exactly
> that — **(AC-9)** and **(OC-9)** are findings, not chores.
>
> **What the round did NOT buy.** No gap-map row moved and class uniformity is
> untouched; the round was a precondition to the research queue, never a
> substitute for it. The declined sampler repoint (`place_pencil_general`'s
> single-hub interior onto `repin.rob_in_plane`) stays declined and is **not**
> re-opened here: should a later pass want it, it opens as a **new** debt item
> with its own re-baseline, per *Scope (1)*.

### The build plan — four slices, with exact file lists

Settled 2026-08-06 by a decomposition pass, grounded in the code rather than in
the prose above. The OPENED block gives the scope and the price order; this
subsection turns it into slices a build dispatch can run against. **Every claim
below is a claim about the landed source, and the line numbers are the
witnesses.** Nothing here re-opens the round.

> **Read the numbering carefully — there are two.** The OPENED block's *scope*
> order **(1)–(4)** is by price, and is **not** the numbered *Harness debt* list
> above it. This subsection uses the OPENED block's, written **scope (n)**.
> The map: scope (1) = the coincident-hinge guard = debt item **4**; scope (2) =
> `localtest.meet_line` = debt item **1**; scope (3) = `lambda.omega_curves` =
> debt item **2**; scope (4) = move `star_span_ranks` = debt item **3**.

#### Scope (1) — the fix shape: a GUARD, not a sampler repoint

The block offers "fix `star_span_ranks`, **or** add the guard it fails to
supply". A third option exists and is **declined**: repointing
`widened.place_pencil_general`'s single-hub interior (`widened.py:207`) off the
degenerate `localtest.in_plane_point` onto `repin.rob_in_plane`. The decision is
**add the guard**, for four reasons, the first of which is decisive:

1. **A repoint cannot discharge scope (1) as written.** It requires the
   configuration to be *rejected, not measured*, plus an adversarial test naming
   a witness the guard must reject. A sampler that never *draws* a bad point does
   not *reject* one, and the coincident-hinge configuration remains perfectly
   constructible afterwards (`sigma.coplanar_chain_placement`,
   `outer.slide_x1_onto`, and `outerline --build`'s own θ(3,4,5) point all
   build one on purpose). A repoint answers a different question.
2. **The repoint is import-blocked at the layer it would need.** `repin` imports
   `widened` (`repin.py:50`), so `widened` cannot import `repin` — the swap first
   requires relocating `robust_plane_basis` (`repin.py:95`) down to `exactcore`,
   and §2's own rule says touching `exactcore.py` *means everything*: all 114 §3
   rows, including `escape/` and `kbare/`, which the guard route never reaches.
3. **The repoint moves every `w4/` figure and destroys the F13 triage.** rng
   consumption is identical either way (`in_plane_point` and `rob_in_plane` each
   draw exactly two `rquat`), so seeds stay aligned — but every single-hub
   interior lands on a *different point of the same panel*, so every printed
   coordinate, bracket and zero-parameter downstream of `place_pencil_general`
   changes. "Byte-identical" then stops being available as the discharge for the
   whole `w4/` chain, and F13's *rates-exposed / identities-conservative* split —
   the tool the round is supposed to triage with — no longer separates anything.
   Under the guard route the split is exactly right.
4. **The repoint leaves the round's headline event unrepaired.** F13 is *a
   documented mitigation turning out ineffective*: `star_span_ranks`' docstring
   (`flanks.py:201`) calls itself "the genericity guard against the `plane_basis`
   artifact", `dominance.base_seed` promises "a seed failing this is rejected,
   not measured" (`dominance.py:554`), and both are quoted at every consumer. A
   repoint silences one sampler and leaves the false claim standing.

**What the repoint would have cost, stated so the choice is auditable:** the
`exactcore` relocation in (2) plus a re-baseline of all 114 §3 rows in which
essentially no `w4/` row can be discharged as byte-identical — i.e. ~90 moved
figures to *re-read* rather than re-run, against the guard route's handful.

**On §4 convention 5 (asked explicitly, and the answer is "it prices, it does
not veto").** Convention 5's canonical example *is* this defect —
`widened.py` is "left unchanged as the record of what was measured" precisely
because of the `plane_basis` family — so the reading that convention 5 governs
only *wrong figures* and not *genuine sampler defects* is refuted by its own
example. But convention 5 forbids *rewriting a script so its old numbers look
right*; a deliberate re-baselining commit that re-runs everything and repoints
each moved figure is the sanctioned way out, and this round is exactly that. So
convention 5 is **not** the reason the repoint is declined — reasons 1–4 are.
The *Divergences* row "pencil-frame samplers" is likewise not a veto: it forbids
*merging* `sample_local_frame` and `place_pencil_general`, and warns that
swapping changes drawn points; it does not rule on the robust direction. Should
a later pass want the repoint anyway, open it as a **new** debt item, not as
part of this round.

#### The slices

Row counts are §3 table rows (114 total); the two `--battery 0 … 3` rows are
four invocations each. Reverse-import closures computed from the landed
`import` lines, not from §2's prose.

| # | edits | re-baseline obligation | expected |
|---|---|---|---|
| **S1** ✅ **LANDED 2026-08-06** | `escape/localtest.py`, `w4/repin.py`, `w4/flanks.py`, `w4/outer.py`, `w4/sigma.py` — **plus `escape/n9.py`, `w4/pitch.py`, `w4/lambda.py`** for the addendum below (all three already inside the closure, so no extra obligation) | `localtest`'s closure: **90 rows / 96 invocations** (everything except `escape/{localize_zero,probe_disjunction,probe_zero,run_habitats,pencil_escape}`, all of `kbare/`, `w4/{hybrid_gates,no_good_search,nogood_subdiv,saferes}`, `m2/`). ~99 min per pass. | **90/90 byte-identical.** Any non-identical row is a bug *in S1*. **Achieved:** 96/96 invocations `rc=0`, 95 byte-identical, `flanks.py --conj` identical modulo its own wall-clock print (`flanks.py:316`, the rule's one documented exception), **0 figures moved**. |
| **S2** ✅ **LANDED 2026-08-06** | `w4/flanks.py`, `w4/dominance.py`, `w4/outer.py`, `w4/sigma.py`, `w4/closure.py`, `w4/annih.py`, `w4/outerline.py` + every owning workbook section | `flanks`' closure: **41 rows** (`flanks`, `dominance`, `outer`, `sigma`, `closure`, `annih`, `outerline`). ~55 min per pass. | **Rates move; identities, ranks and pointwise witnesses do not.** **Achieved:** 41/41 `rc=0`, **21 byte-identical**, **20 moved** — and the prediction held exactly: not one identity, rank or attainment changed its verdict, three *improved to their bound* once the contaminated seeds were rejected, and the moves are (a) seed relabelling, (b) the σ pool re-pin 63 → 47, (c) two repaired claims and two new measurements ((AC-9), (OC-9)). All five `outer` rows byte-identical, so S3's "one moved row: `outer --geom`" is preserved. |
| **S3** ✅ **LANDED 2026-08-06** | `w4/lambda.py`, `w4/outer.py` + `pencil/workbook/K-Λ.md` *Step 3*/*Step 3a* | `lambda`'s closure: **21 rows** (`lambda`, `outer`, `annih`, `outerline`). ~32 min per pass. | **One row moves:** `outer.py --geom`. **Achieved exactly that:** 21/21 `rc=0`, **20 byte-identical, 1 moved** — `outer.py --geom`, four lines (one per habitat), from the coded equivalence *firing* to it *accepting* with spans `(2, 2)` and `(g₁₃, g₁₄, g₂₄) ≠ 0 = (True, False, True)`. All six `lambda` rows byte-identical as predicted. |
| **S4** ✅ **LANDED 2026-08-06 — the round CLOSES** | docs only (this file, the per-directory READMEs, `notes/Phase39.md`, `notes/dispatch-log.md`) — **plus one deliverable that is not about the harness at all: compress `notes/Phase39.md`** (added 2026-08-06 by S2). | **None** — discharged by `git diff --name-only -- '*.py' '*.m2'` coming back empty, per the *figures do not move* first bullet. **Discharged exactly that way.** | n/a. **Delivered:** the CLOSED block above (cost-vs-prediction, the two lifted prohibitions, the three new positive rules), §4 convention 6, the per-directory README sync, `Phase39.md` 601 → under the ~500-line tripwire, and three dispatch-log rows + two Findings lines. |

**S4's phase-note compression — DONE, and what the tripwire was hiding.**
`notes/Phase39.md` reached **601 lines** (554 at S2's open), past
`notes/CLAUDE.md`'s ~500-line tripwire, having grown in every slice of this
round; the per-commit *Compress in-commit* rule slipped three times inside it,
because each slice's honest hand-off edit is additive while the round is
running. S4 was the right home — docs-only, no re-baseline owed, and closing
the round means the note could be compressed against its *final* state rather
than an intermediate one. The tripwire's own warning ("almost always a
swallowed promotion — stop and investigate, don't just trim") was accurate: the
swallowed promotion was **this section**. Four *Decisions made* entries and a
five-paragraph *Hand-off* narrative were re-telling a round whose canonical
home is here; they collapsed to one ≤8-line entry and a pointer, with the
*Blockers* harness-debt bullet cut to the same. **Nothing was summarized away:**
the verbatim standing adjudications, the route-σ blockquote, the (a)–(g)
contenders and the *Deliberate non-goals* list are untouched by design.

**S1 — the plumbing, and the only slice that must be byte-identical.** Carries
scope **(2)** and **(4)** and the *definition* of scope (1)'s guard, because all
three sit inside one closure and paying it once is the whole point of the round.
Concretely: (a) `localtest.meet_line` gains an `else` branch binding a zero
`p0`/`d` instead of falling out of its loop unbound (`localtest.py:62–72`);
(b) the three caller-side `UnboundLocalError` catches retire (`outer.py:239`,
`sigma.py:742`, `sigma.py:841`) — **provably figure-invariant**, since at each
site the signal path reaches a rejection with the identical return value
(`None`, or the reason string `'meetline'`), and `widened.py:202`'s
`if all(x == 0 for x in d): return None` is the already-written guard that
becomes reachable; (c) `star_span_ranks` moves `flanks.py:201` → `repin.py`
(re-exported from `flanks`, `neighbors` added to `repin`'s `exactcore` import;
the five importers may repoint or ride the re-export); (d) the new guard —
*no two hinge lines at a hub coincide*, i.e. the `hinge_coincidences` predicate
`outerline.py:257` already implements locally — is **defined** in `repin`
beside it, and (e) `repin.py` gains a `--hinge` mode carrying the adversarial
test. **Nothing in S1 adopts the guard**, so no acceptance set changes and no
figure moves; (d) and (e) are additive code no existing path reaches. S1 adds
one **new** §3 row (`repin.py --hinge`), which is an addition, not a movement.
Note `widened.py` is **not** edited: convention 5's freeze holds, and it needs
no edit.

> **S1 ADDENDUM — the six unguarded direct callers (coordinator-opened
> 2026-08-06, folded into S1 and landed with it).** (a) and (b) above address
> the sites that *catch* the raise; they do not address the sites that merely
> *call* `meet_line`, and those split two ways. Already testing the zero
> direction, so no action: `widened.py:202`, `lambda.py:261/281/566`,
> `outer.panel_frame`. **Not testing it — six sites**, each of which today
> fails **loudly** on a parallel-normal pair and would, after (a), return
> `d = [0,0,0]` and proceed **silently**: `pitch.py`'s (T3) block (a degenerate
> `CM` from `m0 == m1`) and `sweep_one` (`pa` frozen at the origin, so `q(t)`
> interpolates a constant), `repin.control`'s meet-line print (`CM = 0`, and
> `in_span(0, ·)` is `True` — it would print a spurious `True`),
> `n9.place_pencil` (the vertex placed at the origin), `localtest.sample_local`
> (returns `d` into its dict), and **`lambda.py`'s seed-345 witness**. Each
> gained an explicit `assert` — figure-invariant **by construction**, since a
> firing assert marks exactly the input on which the old code raised, so no
> recorded run can reach one.
>
> **The sixth site is a correction to the addendum as opened, not an execution
> of it.** The coordinator's grep named five and classified `lambda.py` as
> "already tests the zero direction" on the strength of `:260/:280/:565`; there
> is a **fourth** `lambda.py` call, at `:1110` inside the seed-345
> panel-incidence witness, absent from both lists. It is unguarded, and its
> neighbouring `rank([hat(M0), hat(M0+Md), hat(pt b)]) == 2` assert does **not**
> stand in for a guard: at `Md = 0` the second entry equals the first, so it
> passes vacuously at rank 2. Hence `w4/lambda.py` joins S1's edit list. It is
> inside `localtest`'s closure (all six `lambda` rows are among the 90), so the
> re-baseline obligation is unchanged — and S3, which also edits `lambda.py`,
> is unaffected by a one-line assert.
>
> **One further S1 deviation, recorded rather than silently absorbed.** The
> plan assigns the repair of `star_span_ranks`' false docstring to S2, with the
> other two F13-falsified claims. It landed in S1 instead, because (c) *moves*
> that function: transcribing a known-false claim into a new home and repairing
> it one slice later is worse than repairing it in the commit that moves it. No
> §3 row prints a docstring (`print(__doc__)` is the no-flag branch in every
> driver), so this is figure-invariant. `dominance.base_seed`'s "rejected, not
> measured" and `flanks.py --degen`'s two claims are **untouched** and remain
> S2's, as does every adoption.

**S2 — adoption, and the only slice where a figure legitimately moves.** Swaps
each `if any(r != 3 for r in star_span_ranks(...))` acceptance gate for the
composite guard, at the **14 sites**: `flanks.py:235` (the same test inlined
inside `nondeg_conjuncts`) and `:367`, `dominance.py:556`, `sigma.py:197` and `:762`,
`outer.py:256`, `:394`, `:440`, `:497`, `:701`, `:885`, `closure.py:605`,
`outerline.py:464` and `:978`. **Adoption is a per-site judgement, not a sweep**
— `outerline --pool`'s (OC-7) diagnostics and `outerline --build`'s
coincidence-freeness report *measure* the coincidence and must keep seeing it;
a hard reject there would delete the measurement that opened this round. S2 is
**one** commit and not seven, because `flanks` is inside every other adopter's
closure: any split re-pays the same 41 rows. S2 also repairs the claims that
F13 falsified — `dominance.base_seed`'s
"rejected, not measured", `flanks.py --degen`'s "the guard is exact on this
shape" / "the guard detects exactly them" (`flanks.py:73–79`, whose printed
output therefore moves), and — **a fourth instance, spotted during S1 and not
on the original list** — `outer.chart_point`'s docstring, which calls
`star_span_ranks` "the `plane_basis` genericity guard" verbatim; `flanks`' own
module docstring (`flanks.py:39–53`) makes the same claim in prose. (The
list's first entry, `star_span_ranks`' own docstring, was repaired early in S1
— see the S1 deviation note above.) S2 also adds the **field** half of the adversarial test:
`outerline --pool` asserts the guard's rejection set *equals* the 32 frames its
`degenerate_sampler` ∨ `hinge_coincidences` diagnostic finds, so §(K-out)'s
318-of-357 restriction becomes the guard's output rather than a hand-restriction.
**Owed here, not assumed:** the §(K-ann) check the OPENED block names — every
`annih` figure re-read under the guard, expected clean because its claims are
identities and pointwise attainments (conservative), never rates.

> **S2 ADDENDUM — what LANDED, and the three places it deviated from the plan
> above (2026-08-06).** The gate: **41/41 invocations `rc=0`, 21
> byte-identical, 20 moved**, baseline chained off S1's committed post-edit
> capture per the licence below. Every moved row is repointed in its owning
> workbook section in this same commit.
>
> **Deviation 1 — the guard is NOT adopted inside `nondeg_conjuncts`, and the
> plan's first site is wrong.** `flanks.py`'s inlined star-rank test sits
> inside `nondeg_conjuncts`, whose contract is *exactly* the four conjuncts of
> the Lean `IsNondegPencilRealization`. Adding a fifth, non-Lean clause there
> would make the harness's headline predicate diverge from the statement it
> mirrors — and, concretely, would have **broken `outerline --build`**, whose
> (OC-4) construction asserts `nondeg_conjuncts` at a point that is
> coincident-hinge on purpose (that is the whole content of "3 of 4 are
> coincidence-free"). The composite guard is adopted one level up, at this
> module's actual acceptance site `flanks.clean_pencil_seed`, which is where
> the word "GENERIC" already appeared in the docstring. Twelve sites take the
> hard reject; `outerline`'s two report, as the plan required.
>
> **Deviation 2 — the field test's expected equality is REFUTED, in the safe
> direction.** The plan predicted `--pool` would assert the guard's rejection
> set *equals* the diagnostic's. It is **strictly wider**: the guard rejects
> **58 of 357**, the two-end diagnostic 39, and the extra **19** carry a
> coincidence elsewhere in the configuration (all printed). The assert that
> landed is therefore the containment — which is a theorem about the two
> predicates, so it tests something real — plus the printed cross-tab and the
> guard-clean sub-pool's own distribution. §(K-out)'s 318 restriction is
> **not** thereby wrong (every `λᵢ = 0` frame carries a coincidence at its own
> hub, so the 19 extras all have both outer coordinates nonzero); it is simply
> not the guard's output, and the strictest certifiable denominator is 299.
> Recorded as **(OC-9)**.
>
> **Deviation 3 — one moved figure is a MATHEMATICAL finding, not a
> re-baseline, and it was surfaced rather than repointed.** `closure.py`'s
> `starOK` column became the composite guard, and every σ-fixed configuration
> of `ds-K4` fails it — **0 of 64 colourings**, including the (AC-3) witness,
> with a coincidence at every hub. That is not sampling: at a point of the
> quadric the tangent plane meets it in exactly **two** lines, so a body of
> degree `≥ 3` must repeat one, and §(K-clos) *Step Z3* had already written
> down the cap without drawing the consequence. Landed as **(AC-9)**, proven
> by pigeonhole and measured by the driver's own assert. It **qualifies (AC-3)
> without weakening it** — the four conjuncts and the Tay target still hold —
> and it forbids reading any σ-fixed witness as generic.
>
> **The §(K-ann) re-read is DONE and CLEAN**, exactly as F13's classification
> predicted: `--census`/`--validate` byte-identical, three modes differing only
> in which seed integer each habitat's first clean draw is, and one figure
> *improved* (`--supp`'s far block now attains (D2)'s `3(k−3)` at every seed).
> The same improvement shape appears in `dominance --jac` (FIXED rank 9 at
> every `k ≥ 4` seed, three seeds used to say 8) and `--far`: **the
> contaminated draws were exactly the ones that missed the bound.**
>
> **The σ pool re-pin, the largest single movement.** `sigma.py`'s pinned pool
> is asserted (`totals['seeds'] == 63`), and 16 of the 63 carried a
> coincidence, so the assert fired on the first run. Re-pinned to **47**
> (`23 + 24`); every `n/n` check survives verbatim, and the `--hunt` counts
> moved with it (H2 `53` → `45`). §(K-σ) is repointed throughout, with the
> three surviving `63/63`s explicitly marked as references to the 2026-08-05
> F11 defect rather than to this pool.

**S3 — scope (3), and it is independent of scope (1)/(4) but sequenced
last-but-one.** No code path is shared with scope (1)/(2)/(4); the ordering is
by *risk*, not by dependency. `lambda.omega_curves`' coded (Λ0f) equivalence is the pair of
asserts at `lambda.py:644` and `:646`; the fix codes the widened **(Λ0f′)**
instead, whose statement is already **proven and landed** — `pencil/workbook/K-Λ.md`
§(K-Λ) *Step 3* (`m2/lambda0.m2`), `span_t ω⁺ = 3 ⟺ p⁺₂p⁺₃·g₁₃g₁₄g₂₄ ≠ 0` — so
S3 is a coding task, not a research one, and the three Gram brackets are
computable in place from `fr['C']` (`g₁₄ = klein(C₁, C₄)`). **The one moved
figure is `outer.py --geom`**: `outer.spans_at` (`outer.py:327`) catches the
`AssertionError` today and reports the raise; with (Λ0f′) coded the assert
passes, `strict=False` returns the off-pattern dict, and the report becomes
spans `(2,2)`. Its owning workbook line is `pencil/workbook/K-Λ.md` §(K-Λ)
*Step 3a*'s verification table row *"`outer.py --geom`: the constructed
`g₁₄ = 0` point"*, repointed in the same commit. `lambda`'s own six rows are
expected byte-identical (no recorded `lambda` frame reaches `g₁₄ = 0`; the
`--adv` histogram's six off-pattern frames fail on a *middle* entry, which
(Λ0f′) still catches) — **verify, do not assume**, and `--adv` runs alone.

> **S3 ADDENDUM — what LANDED (2026-08-06).** The gate: **21/21 invocations
> `rc=0`, 20 byte-identical, 1 moved**, the move being `outer.py --geom` and
> nothing else. Every prediction in the paragraph above held, including the
> ones stated as *verify, do not assume*.
>
> **The `lambda` baseline was re-captured, and that was itself a check.** S2's
> capture does not cover `lambda` (it sits outside `flanks`' closure), so the
> six `lambda_*` rows were re-run at S2's committed HEAD before any S3 edit
> and compared against S1's post-edit capture: **6/6 byte-identical**. That
> confirms S2 stayed inside the closure it declared — a movement there would
> have been an S2 finding, not S3 headroom — and it is the shape any future
> slice should copy when the baseline-chaining licence spans a closure gap.
>
> **The one moved row, in full.** Four lines, one per habitat, all identical
> in form: `lambda.omega_curves' coded (Lambda-0f) equivalence FIRES: span
> w+ = 2 but p+ middle entries (True, True)` becomes `… coded (Lambda-0f')
> equivalence ACCEPTS the point: spans (w+, w-) = (2, 2), gram = (True,
> False, True) nonzero`. The `gram` triple is the substantive addition: it
> shows `g₁₃, g₂₄ ≠ 0` and `g₁₄ = 0`, i.e. the *isolated* Gram degeneration
> (Λ0f′) predicts, distinguishing it from the middle-bracket failure (Λ0f)
> already knew about. So the harness's own criterion now **confirms** the
> `g₁₄` half of (Λ0f′) at four real class habitats, where before only
> `outer.raw_spans` — the deliberately un-guarded independent measurement —
> did.
>
> **Deviation from the plan's wording, recorded rather than absorbed.** The
> plan predicted the report "becomes spans `(2,2)`", i.e. the existing `else`
> branch printing unchanged. The landed print instead names the criterion and
> the `gram` triple. This is a deliberate widening *inside the one row already
> expected to move*: the round's headline event is a documented defect being
> repaired, and a driver whose output still said only `spans (2, 2)` would not
> record that the coded criterion is now the thing agreeing. No other row is
> affected.
>
> **Three stale claims repaired in the same commit** (the F13 discipline —
> a defect's *defensive story* is false wherever it is quoted). All three are
> docstrings/comments, and no §3 row prints a docstring, so all three are
> figure-invariant: `outer.py`'s module docstring, which said the raise is
> "caught and reported, never repaired (§4 convention 5 forbids touching
> `lambda.py`)" — convention 5 never forbade this round, it *prices* it (see
> *Scope (1)* above); `outer.py`'s `importlib` comment, which said "`lambda.py`
> is READ, never modified"; and `outer.spans_at`'s own docstring, whose catch
> is now a guard against `omega_curves`' *other* asserts rather than the
> expected path.
>
> **What S3 did NOT do, deliberately.** `lambda.py --adv`'s printed verdict
> still reads "every off-pattern frame has a vanishing middle bracket (the
> named (Λ0f) failure), and nothing else". That sentence is a true statement
> *about the sample* and re-wording it would have moved a second row for no
> mathematical content; the code comment beside it now says explicitly that a
> Gram factor could break the span instead, that the frame's dict records
> which, and that no draw here realizes the `g₁₄` branch — only `outer.py
> --geom`'s construction does.

**Ordering rationale.** S1 first because it is the only slice with a *clean
signal*: mixed with a figure-moving slice, an accidental movement hides inside
an expected one. S2 second because the per-site reject-vs-report judgement needs
the guard to exist. S3 second-to-last because it also edits `outer.py`. S4 last.

**One deviation from the OPENED block, recorded so a dispatch does not stop on
it.** The block says *"expect figures to move only where item 1 bites; if a
figure moves elsewhere, stop and surface it."* Read against the decomposition
that is **scope (1)** — and S3 moves `outer.py --geom` for **scope (3)**, which
is a predicted movement, not the surfacing trigger. The trigger stands
everywhere else, and in particular **any** movement in S1 fires it.

**Baseline chaining — a licence, so the round is not re-run four times over.**
The gate compares against the *immediately preceding committed state*, so S2's
baseline **is** S1's committed re-run output over S2's 41-row subset, and S3's
is S2's. Capture each slice's post-edit output and keep it for the next slice.
Total: 90 + 90 + 41 + 21 = **242 driver runs**, against 304 if every slice
re-baselines from scratch. Capture S1's baseline as the dispatch's *first*
action, before any edit.

**The licence is an optimisation, not a dependency, and S1 proved it needs to
be.** A dispatch's scratchpad does not survive the dispatch, so S2 should not
*rely* on inheriting S1's files: the committed tree at S1's commit **is** S2's
baseline by definition, so a lost capture costs one 55-minute re-run, not
correctness. Two S1 mechanics worth reusing: write every invocation's output to
its own file named after the invocation, and compare with `cmp`, so the
comparison is mechanical and survives a compaction — and run `flanks.py
--limit` (the one invocation past the 600 s foreground ceiling) **backgrounded
first**, with the foreground work running alongside it, never backgrounded with
nothing to do afterwards. A subagent's background job is killed when its turn
ends; S1's first attempt lost the run that way.

#### The adversarial test for scope (1) (F13: a guard observed only passing is untested)

Two witnesses, deliberately of different provenance, plus a negative control.

- **Must-REJECT, constructed (the unit test, `repin.py --hinge`) — ✅ LANDED in
  S1.**
  Take a clean `place_pencil_general` sample; pick a hub `h` with a single-hub
  interior `x` and another `G′`-neighbour `u`; slide `pt(x)` onto the line
  through `pt(h)` and `pt(u)`. **Legal**, because both endpoints lie in `Π(h)`
  so the whole line does — the same legality argument as
  `sigma.coplanar_chain_placement` (`sigma.py:715–764`) and
  `outer.slide_x1_onto` (`outer.py:334`). The result is a *bona fide* pencil
  realization with `C(h,x) = C(h,u)`. Constructed rather than sampled on
  purpose: it does not depend on a lucky seed and it survives any future change
  to the sampler, which a sampled witness would not. **As realized:**
  double-subdivided `K4`, `place_pencil_general` seed 6, hub `0`, single-hub
  interior `4` slid onto `line(pt(0), pt(6))` at parameter 2. The hub and the
  slide parameter are pinned; `(h, x, u)` is *searched for* by the stated
  structural conditions rather than hard-coded, so the test states its own
  hypotheses.
- **The pinned counter-fact, asserted in the same test.** On that witness,
  `star_span_ranks` must return **3 at every vertex** and all four
  `IsNondegPencilRealization` conjuncts must hold. This is the assertion that
  records *why* the old guard was insufficient; without it the test proves only
  that the new guard fires, not that it fires where the documented one did not.
  **Constraint on the construction, derived from (OC-7)'s mechanism, not
  optional:** `h` must keep a third neighbour **off** the line `pt(h) pt(u)`,
  since that third neighbour is exactly what lets `h`'s star still span its
  panel. If the counter-fact fails, the construction picked the wrong hub — that
  is a bug in the test, not a finding about the guard. **Confirmed on the
  realized witness:** all 16 vertices at star rank 3, all four conjuncts hold,
  and hub `0`'s third neighbour `8` is the one holding the star up.
- **Negative control, same test.** The un-slid sample must **pass** — it does,
  with no coincident hinge anywhere in the configuration.
- **Must-REJECT, sampled (the field test, `outerline --pool`, lands in S2).**
  The provenance is measured, not invented: **32 of 357** POOL-G frames, and the
  named one is **θ(3,4,5) placement seed 233**, degenerate at *both* `b` and `c`
  and simultaneously §(K-out)'s single (OUT)-silent frame — `pencil/workbook/K-out.md`
  §(K-out) *Step O5* **(OC-7)**, the canonical home.

### Recorded observations, so a later pass does not trip on them

None is a debt item: the first is a reconciliation nobody has done, the second
a latent defect on an unreachable path, the third a call-site fix, the fourth a
missing determinacy check in a shared oracle whose error direction is provably
safe. All four are **recorded, not fixed**. *(This preamble said "Neither ...
Both" while the list already carried three; corrected 2026-09-09 at the fourth.)*

1. **`outer.py --patterns` and `--sweep` are not comparable.** The coordinator
   re-ran `--patterns` on 2026-08-05 and confirmed its headline (4 of 8
   patterns realized): it reports **1006** companions in the uncovered
   `(0,1,0)` pattern while `--sweep` reports **652** uncovered pairs. The two
   modes run over different denominators (7002 vs 4280 pairs), so this is
   **expected rather than contradictory** — but it was **not reconciled**, and
   neither figure should be quoted as the other.
2. **`outer.py --geom`'s `sp['gram']` read is unreachable, not safe** (flagged
   by S3, 2026-08-06; deliberately not fixed there, since S4 touches no `.py`).
   The `--geom` print reads `sp['gram']` (`outer.py:502`), and `gram` is a key
   of `lambda.omega_curves`' **off-pattern** dict only (`lambda.py:681`), not of
   its full return. The path is unreachable as the code stands — at the
   constructed `g₁₄ = 0` point the coded (Λ0f′) equivalence forces the spans to
   drop, so `omega_curves` always takes the off-pattern branch — and the worst
   case is a loud `KeyError`, never a silent wrong answer, so it moves no
   figure. **The next commit that touches `outer.py` should add `gram` to the
   full return dict** (a `.py` edit inside `lambda`'s closure, so it owes that
   closure's re-baseline; expected byte-identical, since no §3 row reads the
   full dict's `gram`).

**Third observation (2026-09-03, direction BSCOND) — `bwin.dehom` returns a
LIST, and that silently DEFEATS a guard rather than giving a wrong answer.**
Every sampler in the tree stores a point as a **tuple**; `bwin.dehom` returns
`[x0/x3, x1/x3, x2/x3]`. Two consequences, the second the dangerous one:
a `len(set(pt.values()))` check **raises** (a list is unhashable), and a list
compares **unequal to an equal tuple**, so `binduc.assert_generic_star`'s
`pt[u] != pt[v]` edge check **silently passes** for any edge with one
endpoint written by `dehom` and the other by a sampler. **No landed figure is
affected** — `bwin` writes only the two terminals `u`, `v` through `dehom`,
and their adjacent distinctness is separately implied by the
cross-incidence-freeness checks in `resweep` — but a future module that
writes an **interior** vertex that way loses the guard with no error.
`bscond.aff` is the one-line fix (`tuple(dehom(x))`) and carries the warning
at its definition. **Deliberately NOT a new debt item**: unlike the two
silent `bimage` hazards, the fix is at the *call site*, not in the shared
device, so it costs no re-baselining and no consumer sweep — a module that
needs hashable points wraps, as `bscond` does.

**Fourth observation (2026-09-09, direction INSJOINT) — `breakhunt.hub_domain`
and `binsert.panel_l2` do not check that the panel is DETERMINED, so at a
degenerate draw they silently return AN arbitrary plane rather than THE
panel.** Both build the anchor list `[hat(pt h)] + [hat(pt w) for w in
N_G(h) \ {v}]` and take `nullspace(anchors)[0]`, guarding only that the
result is non-empty and has a nonzero spatial part — never that the nullspace
is **1-dimensional**. When the anchors have rank **2** (a hub whose closed
star minus `v` is collinear) the nullspace is 2-dimensional and `ns[0]` is one
arbitrary plane through that line, so `hub_domain`'s "placement domain" is a
proper subset of the true one. Measured: **3 of 117** DZ `cycleflat` draws in
`insjoint dz`, at chain ends of degree `>= 3`. This is the `plane_basis`
family of §4 convention 1 firing one level up — on the **anchors**, not on the
in-plane basis — which is why `repin.star_generic` does not catch it either
(it is a statement about the star of *every* vertex at a *sampled* placement,
not about the anchor list a panel is built from).

**It cannot have flipped any recorded verdict, and the argument is
one-directional rather than a hope.** Where the anchors have rank `< 3` the
*true* placement domain is the **whole chart** (three or fewer collinear fixed
points plus one free point are coplanar for free), and the arbitrary plane `P`
the devices return is **contained** in it. Every affected population reports
**zero** uniform failures, so only the safe direction occurred: an escape
found inside `P` is a genuine escape, hence "no uniform failure on `P`"
implies "no uniform failure on the chart". The unsafe direction — reading
uniform failure on `P` as uniform failure on the chart — never arose.
**None of the 8 Q3 hit seeds is affected**: both star ranks are 3 there,
asserted in `insjoint pairing`. `insjoint.panel_of` is the version that
checks, returning `(None, rank)` and treating the end as unconstrained, and
`insjoint.domains` derives the constraint from `verify_pencil_witness` rather
than assuming a panel. **Recorded, NOT fixed** — a dispatch does not edit a
landed driver another direction may be importing in flight, and unlike the two
silent `bimage` hazards the honest repair here is an `assert` inside a shared
oracle, which would re-baseline every figure measured through it.

### New item (2026-08-19, direction ZNEQ) — `ocon.meet` needs to move down; **PAID 2026-08-20**

This is a **new, separate** debt item, opened after the S1–S4 round above
**CLOSED** — it does not reopen that round. `ocon.meet` (the
dimension-asserting wrapper of `lambda.span_meet`, added at OCON's landing)
now has **two** consumers — OCON itself and `w4/zneq.py`, which imports it
read-only — past §2 rule 2's own move-down trigger (the same trigger that
moved `star_span_ranks` in S1 above). ZNEQ's own dispatch may not modify a
landed file, so the move was recorded rather than made. **Unpaid**: the
reason a move-down debt this small stays open is that `ocon.meet` is a
*landed* file, and a move it touches is imported by at least one concurrent
direction's driver (`zneq.py`), so the fix is a coordinator action between
directions, not something either dispatch could do on its own.

**PAID 2026-08-20:** `meet` moved to **`lambda`**, beside the `span_meet` it
wraps; `ocon` re-exports it. Not to `exactcore` — `span_meet` cannot live there
(it calls `repin.span_basis`, and the base layer imports no driver), which is a
correction to §1's own `lambda` caveat, made in the same commit.

### New items (2026-08-19, direction OSCHU) — three more, one of them a DESIGN item; all **PAID 2026-08-20**

Recorded, not paid, for the standing reason: a dispatch may not modify a landed
file, and the targets are landed files that concurrent directions of the same
fan-out import.

1. **`ocon.meet` gains a THIRD consumer** — OCON, `zneq.py`, and now
   `oschu.py`. The item below/above is **re-dated**, not duplicated; its
   move-down trigger was already tripped at two.
2. **Six `zneq` primitives and `gridwit.tree_triple` each gain a SECOND
   consumer** (`oschu.py`), tripping §2 rule 2 the same way `aglu.py`'s seven
   devices did one landing earlier. The honest discharge is the same
   catalogue-and-move, and it should be folded into one pass with the
   `aglu.py` and `ocon.meet` moves once the eighth fan-out closes — three
   separate small moves into one landed file are worse than one deliberate
   round.
3. **`closure.Gauss` — the design question is now ADJUDICATED: MOVE IT DOWN to
   `exactcore`.** §(K-out)'s residual route (`rank(Q|_D) = 3` via `⋆`-eigen
   splitting) needs exact **`ℚ(i)`**, and `closure` was deliberately *the only*
   driver whose scalars are not `ℚ` — §2 records that `Gauss` was **not** pushed
   down on purpose ("nothing else needs isotropic vectors, and moving it would
   re-baseline the whole chain"). Something else now does, which is exactly the
   condition that reasoning made the move conditional on. **User adjudication,
   2026-08-19:** offered "decide it when the route is dispatched" / "keep the
   route ℚ(i)-local inside `closure`" / "move `Gauss` down to `exactcore`", the
   user selected **move it down**, accepting the re-baselining cost so the
   residue's route — and anything later needing exact `ℚ(i)` — can use it
   directly. Binding constraint on the move: **figures do not move.** `Gauss`
   goes to `exactcore` with a **re-export from `closure`** so every existing
   consumer keeps working and every recorded figure stays byte-identical at its
   pinned `PYTHONHASHSEED`; that is the `star_span_ranks` precedent (slice S1),
   and it is what makes a base-layer move safe rather than a re-baselining in
   practice.

**PAID 2026-08-20, all three.** (1)+(2): `corank_at`, `u_space`, `poly_gcd`,
`schubert_data`, `meet_param_of` and `bad_t_polys` moved from `zneq` to
**`ocon`** — the layer under both `zneq` and `oschu` — with their private
helpers `func_matrix` / `aff_mul` / `poly_trim`; `corank_modp` stayed (one
consumer, needs `build_rigidity`). `gridwit.tree_triple` moved to **`grid`**.
(3): `Gauss` moved to **`exactcore`** as adjudicated; `closure.I` / `closure.g`
stayed beside the re-export, being one-liners over the moved class. Every old
name is re-exported, and all five items are catalogued in §1 — which is where
this whole batch went wrong in the first place.

### New item (2026-08-19, direction GTMPL) — `aglu.py`'s combinatorial devices need to move down; **PAID 2026-08-20**

The same shape as the ZNEQ item above, one landing later and larger. `w4/gtmpl.py`
imports **seven** read-only devices from the sibling leaf `w4/aglu.py` —
`admissible_bits`, `chunks_of`, `crossing_pairs`, `cubic_iso_classes`,
`dartmask`, `degmap`, `jfree` — **none of which is catalogued in §1**, so each
now has two consumers and each trips §2 rule 2's move-down trigger.

**Why it was recorded rather than paid, and why it is nonetheless in policy.**
The sibling-import pattern is the documented practice of every recent `w4/`
leaf (§2's layering narrative: `dominance`←`flanks`, `outer`←`dominance`+
`lambda`, `annih`←`dominance`+`outer`, `outerline`←`outer`, …), and
reimplementing these devices would have created exactly the same-name-different-
semantics divergence rule 3 forbids — so GTMPL's choice was right, and the
coordinator confirmed it deliberately rather than by default. What is owed is
the **catalogue-and-move**: these are general `n_hub`-stratum combinatorics for
the whole (GR-38)/(K-grid) sub-arc, not AGLU-private helpers, and they belong
one layer down with a re-export from `aglu` so no recorded figure moves. The
move is **unpaid** for the ZNEQ reason exactly: `aglu.py` is a landed file and
two concurrent directions of the eighth fan-out (GFLOW, GCOLL) may import from
it while in flight, so it is a coordinator action **between** waves, not
something a dispatch may do. Cheapest honest discharge: fold it in with the
`ocon.meet` move once the eighth fan-out is complete.

**PAID 2026-08-20**, exactly that way: all seven moved to **`gridcol`** — the
(K-grid) arc's hub-multigraph layer, which already owns the canonical
`multigraphs` that `cubic_iso_classes` is the fast mirror of, plus `subdivide`
and `branch_decomp` — together with the private helpers `_canon` / `xhubs` /
`_bits` and the `_ISO_CACHE` memo, since a moved body may not reach back up.
`aglu` re-exports all ten names, so its own modes and `gtmpl`'s and `gcoll`'s
import lines are unchanged. `chunk_cache` / `fast_defects` / `set_defects` /
`_pool8` stayed in `aglu`: one consumer each.

### The move-down round — what it did, and the acceptance test it passed (2026-08-20)

Second structural round, slice 2; the coordinator action the three items above
each said they were waiting for. One commit, **five items, ten-plus names, zero
new mathematics**: every moved body is byte-verbatim except `meet`, whose
`LAM.span_meet(A, B)` became `span_meet(A, B)` — the same function object, now
local to its new home. Full move list in §2's layering narrative; §1 catalogues
every moved name in the layer that now owns it.

**The gate was figure invariance, not the imports resolving.** Eighteen driver
modes were re-run in the foreground, one at a time, `PYTHONHASHSEED=0`, and
every one exited 0:

- **byte-identical against a pre-edit baseline run of the same mode** (timing
  annotations excepted, which §4 convention 3 already treats as
  non-deterministic): `ocon --validate` / `--check` / `--control`,
  `grid --mech` / `--chart`, `packmm --restate`, `gtmpl --charge` / `--frame`,
  `closure --validate` (all eight legs), `zneq --factor`, `aglu --pin`,
  `oschu --restate`;
- **figures checked against this file's §3 row** (no pre-edit baseline taken):
  `gridwit --treetriple` (907/907, first-certified histogram 859/44/2/1/1),
  `grid --census` (907/907, histogram 835/60/9/2/1), `gridcol --pack`
  (907/907), `oschu --rekey` (907 → 75 classes, 19 + 155 of 174),
  `gcoll --big8 --bigp` (11 of 20 classes, 39 689 shapes),
  `framedom --rulings` / `--validate` (the 4608 cross-language pin).

That set covers **every consumer of every moved name**, not just one mode per
primitive.

**Two things the round found, recorded because neither was predicted.**
(i) A moved body's *imports* do not move with it: `cubic_iso_classes` uses
`combinations_with_replacement`, which `aglu` imported and `gridcol` did not, so
the first post-move run of `gtmpl --charge` died with a `NameError`. It was a
loud failure at the first driver run, not a silent figure move — but it is the
reason the acceptance test is *runs*, not *imports resolve*: a static
re-export check passes on that tree. The generalization now applied to all
twenty-one moved bodies: every global a moved body reads must resolve in the
new module (checked mechanically, not by eye). (ii) `ocon.perp_B` has had **two**
consumers (`ocon`, `oschu`) since OSCHU landed and was never recorded as a
rule-2 item — but it needs no move, since `ocon` is now itself the shared layer
and `oschu` imports it downward. It is catalogued in §1 with the rest.

### New item, noticed while paying the round (2026-08-20) — `zneq.ledger`; **UNPAID, deliberately**

The OSCHU debt item above lists **six** `zneq` names, and so does `oschu.py`'s own
docstring: `u_space` / `bad_t_polys` / `poly_gcd` / `corank_at` / `schubert_data` /
`meet_param_of`. The workbook's copy of the same item
(`notes/pencil/workbook/K-out.md`, OSCHU's *Steps O25–O30* debt paragraph) lists a
**different six** — it has `ledger` and not `u_space`. The union is **seven**:
`zneq.ledger` has two consumers (`zneq`, and `oschu.py:447`) and trips §2 rule 2
exactly like the six that moved.

**It was NOT moved, on purpose**, and the reason is the acceptance test rather
than the mechanics: `ledger` reads only `verts_of`, `corank_at` and `u_space`
(all of which now live in `ocon`), so the move is a two-line edit — but its
consumers are `oschu --gtarget` (466–515 s) and `--census1` / `--census2`, whose
pre-edit baselines this round did not take, and *figures do not move* is
discharged by re-running, not by inspection. Pay it in the next round that has
room for those three modes, or fold it into a commit that has reason to re-run
them anyway. Recording it here also fixes the list discrepancy: **seven** names,
six moved 2026-08-20, `ledger` outstanding.

### New item (2026-08-20, probe KBARE-FALSIFY; **EXTENDED 2026-08-26, direction BATTAIN — first cross-stack consumer; RE-DATED 2026-09-08, direction BINSERT — SECOND; RE-DATED 2026-09-09, direction INSJOINT — THIRD, so this item is OVERDUE by its own rule**) — the `kbare/` sibling imports; **UNPAID**

**BINSERT (2026-09-08, arc ordinal 82) is the second `w4/` consumer of this set, and it
reaches DEEPER than BATTAIN did.** `w4/binsert.py` imports twelve names from
`kbare/breakhunt.py` (`split_ctx`, `seed_calculus`, `uniform_failure_exact`,
`uniform_failure`, `need_rank`, `hub_domain`, `pairing_rank`, `certify_uniform`,
`observed`, `q3_gadget`, `sample_pencil_bfs`, `BATTERY`), plus `danger.dz_gadget`,
`repin`'s `lambda2_plane`, and six `kbare_common` primitives — so it pulls the whole
`breakhunt -> {kbare_common, gate2, danger, optc, repin}` chain across the layer
boundary. **NO MOVE MADE**, by the standing rule that a dispatch does not move a landed
name; folded into this same item rather than opened as a new one. It opens **no new
hazard item**: `bimage` is **not imported at all**, so `bimage.pt_in`'s silent `K⁴`
truncation and `bimage.span`'s width-6 special case are **unreachable** from it rather
than merely avoided, and every `lambda2_plane` / panel return is asserted non-`None`
and rank-3. One defect of its own, caught in the coordinator's verification and fixed
before landing: a `... or True` assert that could not fire, replaced by a real assert on
the `ρ` edge-set identity (§(K-ins) (INS-2)) — §4 convention 1's *a guard that passes
vacuously is not a guard*, one level down.

**INSJOINT (2026-09-09, arc ordinal 90) is the THIRD `w4/` cross-stack consumer, which
makes this item OVERDUE by the rule this file applies to its own siblings** (used verbatim
on the WTRI, BPROPER and GLIST rows: *"the THIRD consumer has now ARRIVED, so this item is
OVERDUE by its own rule"*). Verified at `HEAD` rather than asserted:
`git grep 'from breakhunt import'` returns exactly `w4/battain.py`, `w4/binsert.py` and this
driver. `w4/insjoint.py` imports ten names from `kbare/breakhunt.py` (`split_ctx`,
`seed_calculus`, `need_rank`, `hub_domain`, `pairing_rank`, `uniform_failure_exact`,
`observed`, `q3_gadget`, `sample_pencil_bfs`, `BATTERY`), plus `danger.dz_gadget`,
`repin.lambda2_plane` and eight `kbare_common` primitives. **NO MOVE MADE**, for
(BE-83)(iii)'s reason and not merely by the standing rule: what this direction borrows are
the arc's **oracles** — the corank calculus, the hit battery and the panel domain — and
moving an oracle re-baselines every landed figure measured through it. It opens **no new
hazard item**, and that is load-bearing here rather than routine: `bimage` is **not imported
at all**, so `bimage.pt_in`'s silent `Λ²K⁴ → K⁴` truncation and `bimage.span`'s width-6
special case are **unreachable** rather than merely avoided — and **every draw in this
direction is a `Λ²` draw**. It does add one *Recorded observation* about two landed panel
devices (below) and one new consumer row (`w4/binsert`, next).

`kbare/breakhunt.py` imports from four **sibling leaves** of its own layer, which
is the documented sibling-import pattern and in policy, but trips §2 rule 2's
move-down trigger. Recorded here with every consumer named, per that rule; a
dispatch may **not** make the move (it would edit a landed driver another
direction may be importing in flight).

| name | current home | consumers |
|---|---|---|
| `line_of_two_planes` | `gate2` | `danger`, `optc`, **`breakhunt`** (3) |
| `two_core` (the `T32` witness family) | **`w4/weloc`** | **`w4/wpair`** (1 — the **FIRST external consumer of any `weloc` device**, recorded 2026-09-02 at the WPAIR landing, the day after `weloc` landed; below the §2 rule-2 threshold, recorded so the second consumer trips it rather than rediscovering it. `wpair` imports it **read-only**, for the `--pool` and `--vee` regression rows only) |
| `dz_gadget`, `sample_dz_pencil` | `danger` | `optc`, **`breakhunt`**, **`w4/battain`**, **`w4/bzavoid`**, **`w4/binduc`**, **`w4/btwocut`**, **`w4/bimage`**, **`w4/bearcase`**, **`w4/bearfull`** (9 — BATTAIN was the FIRST `w4/` consumer of a `kbare/` *driver*; earlier `w4/` consumers reached only the `kbare_common` model layer, so this is a **cross-stack** edge, recorded 2026-08-26. BZAVOID is the **second**, which settles the question the BATTAIN row left open: the cross-stack edge is a **pattern, not a one-off**, so the move-down is now load-bearing rather than tidy. **BEARFULL, 2026-08-27, is the ninth and the chain is SEVEN deep** — `battain → bzavoid → binduc → btwocut → bimage → bearcase → bearfull`. **BSHARP, 2026-08-28, is the tenth and the chain is EIGHT deep**, `… → bearfull → bsharp`; **BRULE, 2026-08-28, is the eleventh and the chain is NINE deep**, `… → bsharp → brule`; **BWIN, 2026-08-29, is the twelfth and the chain is TEN deep**, `… → brule → bwin`; **BRNODE, 2026-09-01, is the thirteenth and the chain is ELEVEN deep**, `… → bwin → brnode`; **BDECOR, 2026-09-01, is the FOURTEENTH and the chain is TWELVE deep**, `… → brnode → bdecor`; **BPEEL, 2026-09-01, is the FIFTEENTH and the chain is THIRTEEN deep**, `… → bdecor → bpeel`; **BSPREAD, 2026-09-01, is the SIXTEENTH and the chain is FOURTEEN deep**, `… → bpeel → bspread`; **BONEONE, 2026-09-01, is the SEVENTEENTH and the chain is FIFTEEN deep**, `… → bspread → boneone`; **BGENUINE, 2026-09-01, is the EIGHTEENTH and the chain is SIXTEEN deep**, `… → boneone → bgenuine`; **BBASE, 2026-09-02, is the NINETEENTH (SEVENTEEN deep)**, **BUNIF the TWENTIETH (EIGHTEEN deep)**, **BDOUBLE the TWENTY-FIRST (NINETEEN deep)** and **BSATUR the TWENTY-SECOND (TWENTY deep)**, `… → bgenuine → bbase → bunif → bdouble → bsatur`, and BONEONE's job 3 returned the verdict this list had been owed since 2026-08-20 — *fifteen deep is a **de-facto shared layer**, not a device chain, and has not been one since roughly the tenth link*: rule 2 is about a **device** with two consumers, whereas what `w4/` borrows are the arc's **oracles** (the deficiency oracle, the closure, the peel scan, the R-node stand-in, the step classifier). A helper moved down is a refactor; an **oracle** moved down re-baselines every landed figure measured through it, which is why every dispatch has correctly declined. The actionable debt is an **interface decision** (does the layer get a name and an acceptance test?), a coordinator/user call — see `notes/pencil/workbook/` (BE-83)(iii); still **no move made** — a dispatch may not edit a landed driver another direction may be importing in flight) |
| `SKELETONS`, `build_from_skeleton` | `optc` | **`breakhunt`**, **`w4/battain`** (`SKELETONS` only, 2 — cross-stack, recorded 2026-08-26; `build_from_skeleton` stays at 1) |
| `def3_exact`, `flat_witness`, `two_cut_law` and the `bzavoid` deficiency oracles | **`w4/bzavoid`** | **`w4/binduc`**, **`w4/btwocut`**, **`w4/bimage`**, **`w4/bearcase`**, **`w4/bearfull`**, **`w4/bsharp`**, **`w4/brule`** (7 — the FIRST external consumer of any `bzavoid` device, recorded 2026-08-26 at the BINDUC landing; the `battain → bzavoid → binduc → btwocut → bimage` chain is now **five** deep, which is the shape the §2 rule-2 threshold watches) |
| `def2_exact`, `sample_Y`, `solve_schedule`, `closed_star`, `span_dim`, `necklace`, `target_of`, `rows_from_W` | **`w4/battain`** | **`w4/bzavoid`**, **`w4/binduc`**, **`w4/btwocut`**, **`w4/bimage`**, **`w4/bearcase`**, **`w4/bearfull`**, **`w4/bsharp`**, **`w4/brule`** (8 — the FIRST external consumer of any `battain` device, recorded 2026-08-26 at the BZAVOID landing. A one-consumer row is **not** yet debt by the §2 rule-2 threshold; it is recorded so the next consumer trips it rather than rediscovering it, and so that if the `kbare/` move-down happens `bzavoid.py` joins the acceptance test alongside `battain.py`) |
| `deltas_at`, `delta_all_pairs`, `extended_construction`, `g_exact`, `split_battery`, `two_cut_census` | **`w4/btwocut`** | **`w4/bimage`**, **`w4/bearcase`**, **`w4/bearfull`**, **`w4/bsharp`**, **`w4/brule`**, **`w4/bpeel`**, **`w4/bspread`**, **`w4/boneone`**, **`w4/bgenuine`** (9 — the **FIRST external consumer of any `btwocut` device**, recorded 2026-08-27 at the BIMAGE landing; a second arrived the same day at the BEARCASE landing, which **trips the §2 rule-2 threshold** — recorded, no move made) |
| `a_battery`, the flag-regime builders, `loss_of`, `reach_pred`, **`bad_predicate` / `reach_measured` / `pencil_vertex` / `sample_flags` (BRULE)** | **`w4/bimage`** | **`w4/bearcase`**, **`w4/bearfull`**, **`w4/bsharp`**, **`w4/brule`**, **`w4/bwin`**, **`w4/brnode`**, **`w4/bdecor`**, **`w4/bpeel`**, **`w4/bgenuine`** (9 — the **FIRST external consumer of any `bimage` device**, recorded 2026-08-27 at the BEARCASE landing. Recorded so the next consumer trips the §2 rule-2 threshold rather than rediscovering it) |
| `sample_piece_config`, `subdivide`, `piece_battery` | **`w4/bearcase`** | **`w4/bearfull`**, **`w4/bsharp`**, **`w4/brule`**, **`w4/bwin`** (`subdivide` only), **`w4/bsatur`** (5 — BSATUR, 2026-09-02, is the fifth and the **first external consumer of `piece_battery`**, which it uses as the population the (BE-105)(ii) threshold is asserted on. The FIRST external consumer of any `bearcase` device was BEARFULL, recorded 2026-08-27; BSHARP is the second, 2026-08-28, which **trips the §2 the **FIRST external consumer of any `bearcase` device** was BEARFULL, recorded 2026-08-27; BSHARP is the second, 2026-08-28, which **trips the §2 rule-2 threshold** — recorded, no move made. `bsharp.sample_piece_config_adj` is a **successor**, not a replacement: the old sampler stays the one every landed figure was measured on) |
| `dist_in_graph`, `far_piece_battery`, **`step_shape` / `optimal_partitions` / `cycle_classes` / `def3_fast` / `forcing_derivation` / `short_cycles` / `tri_chain` (BSPREAD)** | **`w4/bearfull`** | **`w4/bsharp`**, **`w4/brule`**, **`w4/bspread`**, **`w4/boneone`**, **`w4/bgenuine`** (`step_shape` only for the last two) (5 — the **FIRST external consumer of any `bearfull` device**, recorded 2026-08-28 at the BSHARP landing; BRULE the second the same day, which **trips the §2 rule-2 threshold** — recorded, no move made. BSPREAD, 2026-09-01, is the third and reaches the forcing/partition devices; BONEONE the fourth and BGENUINE the fifth, both 2026-09-01, taking only `step_shape` — and BGENUINE reports it beside its own finer hinge-pair test rather than using it) |
| `battery`, `adj_battery`, `sample_piece_config_adj`, `guarded_draw`, `measure`, `simple_paths`, `usable_first_edges` | **`w4/bsharp`** | **`w4/brule`**, **`w4/bwin`**, **`w4/brnode`**, **`w4/bdecor`** (4 — the **FIRST external consumer of any `bsharp` device** was BRULE, recorded 2026-08-28; BWIN, 2026-08-29, is the second, also consuming the shape builders (`barbell`, `_relabel`, `K4`/`K33`) and `lines_of_path`; BRNODE, 2026-09-01, is the third, consuming `guarded_draw`, `sample_piece_config_adj` and `_relabel` only; BDECOR, 2026-09-01, is the fourth, consuming `guarded_draw` and `sample_piece_config_adj`. `brule` consumes `sample_piece_config_adj` unchanged, so BSHARP's successor sampler now has a second measurer and must not move either) |
| `dehom` | **`w4/bwin`** | **`w4/brnode`**, **`w4/bdecor`**, **`w4/bgenuine`** (3 — the **FIRST external consumer of any `bwin` device** was BRNODE, recorded 2026-09-01; BDECOR the second the same day, which **trips the §2 rule-2 threshold**; BGENUINE the third — recorded, no move made) |
| `build_piece`, `K4_named`, `PRISM_named` | **`w4/brnode`** | **`w4/bdecor`** (1 — the **FIRST external consumer of any `brnode` device**, recorded 2026-09-01 at the BDECOR landing. Recorded so the next consumer trips the §2 rule-2 threshold rather than rediscovering it; BPEEL reaches these only *through* `bdecor`, so the count is unchanged) |
| `R_BATTERY`, `nested_piece`, `d3`, `weld_d3`, `girth`, `hubs_and_branches`, `sample_by_branches`, `assemble`, `flag_assignment`, `draw_branch` | **`w4/bdecor`** | **`w4/bpeel`**, **`w4/bgenuine`**, **`w4/bbase`**, **`w4/bunif`**, **`w4/bdouble`**, **`w4/bsatur`** (6 — BSATUR, 2026-09-02, is the sixth and the **first external consumer of `flag_assignment` / `draw_branch`**, which it uses to re-place ONE side's branches against a modified hub plane, the (BE-105) construction; BDOUBLE is the fifth, taking `sample_by_branches` only; BBASE, 2026-09-02, is the third and BUNIF the fourth, the latter taking `R_BATTERY` / `nested_piece` / `sample_by_branches` / `assemble` / `d3` / `weld_d3`. The count was 2 — the **FIRST external consumer of any `bdecor` device** was BPEEL, recorded 2026-09-01, the same day `bdecor` itself landed; BGENUINE the second the same day (`girth` only), which **trips the §2 rule-2 threshold** — recorded, no move made. BGENUINE also records a **negative** about this module: `sample_by_branches` **cannot** draw the charts of a forced-coincidence witness, because its flag stage never discovers the forced coplanarity — see (BE-85)(i)) |
| `assert_generic_star` (the `plane_basis`-class guard: no two hinge lines coincide at a body) | **`w4/binduc`** | **`w4/bdecor`**, **`w4/brnode`**, **`w4/bgenuine`**, and every `w4/` sampler through `bsharp.guarded_draw` (recorded 2026-09-01 at the BGENUINE landing, which is the first direction to use it as a **premise** rather than as a gate: (BE-84)(i) reads its body as the assertion that a vertex and any two of its neighbours are affinely independent, and that is what makes the aggressive forcing genuine. A move-down would re-baseline nothing numerically, but every landed figure in the arc is measured on its locus — so it is an **oracle**, not a helper, in (BE-83)(iii)'s sense) |
| `flat_forcing_closure` (the aggressive plane-class closure) | **`w4/binduc`** | **`w4/bpeel`** (1 — the **FIRST consumer of this device outside `binduc` itself**, recorded 2026-09-01 at the BPEEL landing. BPEEL does **not** move or edit it: it re-implements the same growth rule locally as `closure_from` to expose the *admitted hubs* a pair question needs, and **asserts** its own flat verdict equal to this one at 4 000 graphs. A second consumer would trip the §2 rule-2 threshold) |
| `rnode_shaped`, `peel_scan`, `pair_forced`, `constructed_tier`, `subdivided`, `SKELETONS`, `hubs_of`, `closure_from`, `peel_sides`, `delta_pair` | **`w4/bpeel`** | **`w4/bspread`**, **`w4/boneone`**, **`w4/bgenuine`**, **`w4/bbase`**, **`w4/bunif`**, **`w4/bdouble`**, **`w4/bsatur`** (7 — BSATUR, 2026-09-02, is the seventh and the first consumer of **`delta_pair`**, and the first to build its own peel population out of `SKELETONS` + `subdivided` + `rnode_shaped` rather than take `constructed_tier` whole; BUNIF is the first consumer of **`peel_sides`** and BDOUBLE the second the same day; the count was 3 — the **FIRST external consumer of any `bpeel` device** was BSPREAD, recorded 2026-09-01; BONEONE the second the same day, which **trips the §2 rule-2 threshold** — recorded, no move made. `rnode_shaped` is the load-bearing one: it is the arc's only computable stand-in for *“`uv` is a virtual edge of a simple 3-connected SPQR skeleton”*, and BONEONE's (BE-79)(ii) turns on reading it as **per-side**) |
| `battery_peels`, `battery_rows`, `tier_rows`, `measure_row`, `blocks_of`, `flag_frame`, `profile`, `blockcap`, `blockdeg`, `SUBS`, `CAP` | **`w4/bunif`** | **`w4/bdouble`**, **`w4/bsatur`** (2 — both recorded 2026-09-02, the day `bunif` itself landed, the same shape as the `bdecor`→`bpeel` edge one day earlier. BSATUR is the **second consumer and the first of `flag_frame`/`blocks_of`**, which **trips the §2 rule-2 threshold** — recorded, **no move made**, for the same reason every dispatch since the tenth link has declined ((BE-83)(iii)); noted because the borrowed set is the arc's block frame and profile instrument — an **oracle**, not a helper — so a second consumer would trip the same interface decision (BE-83)(iii) parks, not a cheap move-down. `bdouble` adds no primitive of its own) |
| `closure_trace` (the aggressive closure with its derivation recorded) | **`w4/bspread`** | **`w4/boneone`**, **`w4/bgenuine`** (2 — the **FIRST external consumer of any `bspread` device** was BONEONE, recorded 2026-09-01, the same day `bspread` itself landed; BGENUINE the second the same day, which **trips the §2 rule-2 threshold** — recorded, no move made. BGENUINE reads the `trace` component, which is what a genuineness question needs and what `binduc.flat_forcing_closure` does not expose) |
| `k4_rsides`, `free_sides`, `wit11` / `wit16`, `rside`, `side_delta` (the factorized `(1,1)` R-node peel generator) | **`w4/boneone`** | **`w4/bgenuine`** (1 — the **FIRST external consumer of any `boneone` device**, recorded 2026-09-01 at the BGENUINE landing, the same day `boneone` itself landed. Recorded so the next consumer trips the §2 rule-2 threshold rather than rediscovering it; BGENUINE re-runs the generator only to obtain the graphs, and **asserts** BONEONE's 928 / 392 rather than re-reporting them) |
| `chain_partner`, `panel_l2`, `verdict` | **`w4/binsert`** | **`w4/insjoint`** (1 — the **FIRST external consumer of any `binsert` device**, recorded 2026-09-09 at the INSJOINT landing. Taken rather than cloned, deliberately: `verdict` is BINSERT's own hit predicate, so INSJOINT's 8-seed set is **identical by construction** rather than by reproduction, and `panel_l2` supplies the **same panel bases** (BE-5)'s figures were measured on — which is what lets `rank⟨U, Λ²Π̂⟩ = 1` be *asserted* equal to `breakhunt.pairing_rank`'s return instead of merely agreeing with it. Recorded so the next consumer trips the §2 rule-2 threshold rather than rediscovering it; **no move made**) |
| `report_graph` | `gate1` | `danger` (1 — pre-existing, unchanged) |

**Where they should go:** `kbare_common`, the layer both `kbare/` leaves and
`breakhunt` sit directly on. `line_of_two_planes` is the clear case (three
consumers, pure geometry, no rng-free objection — it already takes an `rng`).
`dz_gadget` is a **gadget constructor** and `kbare_common` already owns that job
(`spider`, `dangerous_gadget`), so it belongs beside them; `sample_dz_pencil` is
a **sampler**, and the layer already owns sampler primitives. Acceptance test if
the move is made: re-run `danger.py` (8 s), `optc.py c1|c2|c3` (3 + 145 + 11 s)
and all six `breakhunt` modes, byte-identical at `PYTHONHASHSEED=0`.

**Also uncatalogued and worth a §1 row when it moves:** `breakhunt`'s own
`need_rank` / `uniform_failure_exact` (the scope-free required-rank criterion)
and `coplanar_closure` (the pencil propagation rule) are the two devices a
second consumer would want; they are arc-specific today and stay in the driver
per §2 rule 1.

### New item (2026-08-25, direction GFLIP) — the `w4/` balance-layer device set; **PAID 2026-08-25**

`w4/gflip.py` imports **eleven** read-only devices from **five sibling
leaves** — the documented sibling-import pattern, in policy, but tripping §2
rule 2's move-down trigger, and this time the trip is not marginal: **none of
the eleven is §1-catalogued and most already had 2+ consumers before GFLIP
arrived** (the exact "second consumer arrived without anyone noticing"
mechanism the 2026-08-20 write-up warned about). Recorded with every consumer
named, per the rule; a dispatch may **not** make the move.

| name | current home | consumers (besides the home) |
|---|---|---|
| `stratum_cases`, `v8_specs` | `balb` | `gflow`, **`gflip`** (2 each) |
| `bounds_of` | `gbal` | `balb`, **`gflip`** (2) |
| `feasible_at` | `gbal` | `gflow`, **`gflip`** (2) |
| `named_cases` | `gbal` | `balb`, **`gflip`** (2) |
| `odd_idx` | `gbal` | `balb`, `gflow`, `yloc`, **`gflip`** (4) |
| `random_cases` | `gbal` | **`gflip`** (1 — under the trigger, listed because the move of the other `gbal` devices would naturally take it) |
| `imb_of` | `gdesc` | `balb`, `gflow`, **`gflip`** (3) |
| `feas_flip`, `seeded_shapes` | `gflow` | **`gflip`** (1 each — same rider as `random_cases`) |
| `branches_at` | `gpsa` | `balb`, `gbal`, `gdesc`, `gcoll`, `gflow`, `glaw`, `yloc`, **`gflip`** (**8** — the widest uncatalogued fan-in in the harness) |

**Where they should go:** a `w4/` **balance-layer common module** (working
name `gridbal_common`) one layer below the per-direction leaves — the pool /
shape suppliers (`stratum_cases`, `v8_specs`, `named_cases`, `random_cases`,
`seeded_shapes`), the (GR-49)/(GR-50) oracle surface (`bounds_of`,
`feasible_at`, `odd_idx`, `feas_flip`), and the pattern combinatorics
(`imb_of`, `branches_at`) are one coherent job (the `G°` balance layer that
every direction since GBAL consumes). Each moves with a re-export from its
old home so no consumer changes (`star_span_ranks` precedent), and **each
gets a §1 row** — cataloguing is not optional. Acceptance test if the move is
made: re-run the six consumers' full validate modes (`gbal`, `balb`, `gdesc`,
`gflow`, `gcoll --slack --dem --tf --suff`, `glaw`, `yloc`, `gpsa`, `gflip`)
byte-identical at `PYTHONHASHSEED=0` against pre-move baselines.

**PAID 2026-08-25**, exactly that way, as its own dedicated payment commit
(nothing else in flight over the five old homes, so — unlike KBARE-FALSIFY
above — this one did not have to wait for a between-waves round): all
eleven moved to **`gridbal_common`**, byte-verbatim, with the three-way
grouping above kept as its module docstring's structure and as this
section's own §1 subsection (*The `gridbal_common` layer*). Five of the
eleven needed a **deferred** (function-body-local, not top-level) import
to reach a name that stayed behind in their old home — `gbal.pool_cases`
(read by `stratum_cases`), `gbal.rand_cubic` (by `random_cases`),
`gbal.assign_feasible` / `z_of_orientation` (both by `feasible_at`), and
`balb.rand_habitat` (by `seeded_shapes`) and `gpsa.nkp_specs` /
`nk55_specs` / `nko2v_specs` (all three by `named_cases`) — because the
old home now imports `gridbal_common` back to re-export, and a top-level
import in the other direction would have been a genuine cycle at
module-load time; `WITNESSES` (`gunif`), `nk_specs` (`gdev`) and
`nko_specs` (`gadm`) are not cyclic and stay top-level. The nine driver
invocations named above all re-ran byte-identical modulo wall-clock at
`PYTHONHASHSEED=0`; `yloc`'s own `--validate` does not fit the 600 s
foreground budget (README's standing note), so it ran as the
already-documented three-invocation split (`--coll`, `--loc`, `--fibre
--par --fit --cert --adv`) instead, covering the same ground.

### New item (2026-08-25, direction GCHEAP) — `gcheap.py`'s residual sibling imports; **PAID 2026-08-25**

`w4/gcheap.py` imports the moved balance layer **directly from
`gridbal_common`** (the intended post-move pattern) but also pulls **ten**
read-only devices from **five sibling leaves** — the documented
sibling-import pattern, in policy, recorded here per §2 rule 2 with every
consumer named (a dispatch may not make the move):

| name | current home | consumers (besides the home) |
|---|---|---|
| `assign_feasible`, `z_of_orientation` | `gbal` | `gridbal_common` (deferred import, from the move-down), **`gcheap`** (2 each — the move-down write-up predicted exactly this "second consumer" arrival) |
| `z_admissible`, `z_pattern`, `z_to_map` | `gbal` | **`gcheap`** (1 each) |
| `majority_of` | `gdesc` | `gflow`, **`gcheap`** (2) |
| `adm_cube`, `block_ends_at`, `f_layers` | `gflow` | **`gcheap`** (1 each) |
| `perfect_matchings` | `gorient` | `gdesc`, `gflow`, `yloc`, **`gcheap`** (4) |
| `cubic_habitat` | `cflank` | many (the standing habitat gate — arguably already canonical-by-usage, but never §1-catalogued) |

**Where they should go if paid:** the (GR-49)/(GR-50) z-form surface
(`assign_feasible`, `z_of_orientation`, `z_admissible`, `z_pattern`,
`z_to_map`) belongs beside `bounds_of`/`feasible_at` in `gridbal_common`
(the deferred-import wrinkle dissolves if the whole surface moves);
`majority_of`, `adm_cube`, `block_ends_at`, `f_layers` are pattern/cube
combinatorics of the same layer; `perfect_matchings` and `cubic_habitat`
are candidates for §1 cataloguing in place. Same acceptance test as the
2026-08-25 payment: re-run every consumer's validate mode byte-identical
at `PYTHONHASHSEED=0` against pre-move baselines.

### New items (2026-08-25, direction OQRANK) — two second/third-consumer arrivals; **UNPAID**

`w4/oqrank.py` imports from ten modules, downward only and in policy; two
of its imports trip §2 rule 2's move-down trigger (recorded with every
consumer named, per the rule; a dispatch may not make the move):

| name | current home | consumers (besides the home) |
|---|---|---|
| `out_classes`, `shape_key` | `oschu` | **`oqrank`** (the isomorphism-class key and pinned-split population — a SECOND consumer for what is becoming the §(K-out) class registry) |
| `tree_triple` | `gridwit` | `grid`, `oschu`, **`oqrank`** (a THIRD consumer, re-dated — the certificate-colouring filter every grid-point pass needs) |

**Where they should go if paid:** the class key + pinned splits are a
§(K-out)-side analogue of the `gridbal_common` balance layer (a
`outclasses_common` or a §1-catalogued promotion in place);
`tree_triple` is a `grid`-layer primitive and a candidate for §1
cataloguing in place. Same acceptance test as the 2026-08-25 payment.

### New item (2026-08-25, direction GPRICE) — five further-consumer arrivals; **PAID 2026-08-25**

`w4/gprice.py` imports the balance layer directly from `gridbal_common` (the
intended post-move pattern) plus **five** read-only devices from **four
sibling leaves** — every one already on GCHEAP's table above, so this item
records the new consumer arrivals rather than new names (per §2 rule 2; a
dispatch may not make the move): `z_admissible` (`gbal` — **`gprice`** joins
`gcheap`), `adm_cube`, `f_layers` (`gflow` — **`gprice`** joins `gcheap`),
`perfect_matchings` (`gorient` — **`gprice`** is the FIFTH consumer),
`cubic_habitat` (`cflank` — the standing habitat gate). **Where they should
go if paid:** unchanged from GCHEAP's item — pay the two items together; the
consumer lists there should be read as including `gprice` from this date.

**PAID 2026-08-25**, exactly that way, GCHEAP and GPRICE together as their
own dedicated payment commit (nothing else in flight over `gbal`/`gdesc`/
`gflow`, and OQRANK's own item above is left untouched — it names a
different pair of homes, `oschu`/`gridwit`, and is not part of this
instruction): the rest of the (GR-49)/(GR-50) z-form surface
(`z_admissible`/`z_pattern`/`z_to_map`/`assign_feasible`/`z_of_orientation`)
moved beside `bounds_of`/`feasible_at` in `gridbal_common`, `majority_of`
joined `imb_of`/`branches_at` in the pattern-combinatorics group, and
`adm_cube`/`block_ends_at`/`f_layers` opened a new cube-combinatorics group
in the same module — nine devices, all byte-verbatim, `gcheap`'s and
`gprice`'s import lines unchanged. `z_admissible`/`z_to_map` pick up a
fresh function-body-local `from gbal import dart_col` (the one (GR-49)
device that stays behind — one consumer, this deferred import, the same
shape as `pool_cases`/`rand_cubic`); `feasible_at`'s own former deferred
import of `assign_feasible`/`z_of_orientation` DISSOLVES instead, exactly
as this item's own "where they should go" text predicted, since both now
live beside it in the same module. `perfect_matchings` (`gorient`) and
`cubic_habitat` (`cflank`) are catalogued in §1 in place, not moved — the
"§1 cataloguing in place" candidacy this item's own table already flagged,
confirmed on inspection: both have a fan-in this layer's private-device
shape does not fit, but neither reads nor is read by `gridbal_common`.
**Gate: figures do not move.** Four tracked drivers modified (`gbal.py`,
`gdesc.py`, `gflow.py`, `gridbal_common.py`), so the full re-run obligation
applies to their import closure. Baselined every affected consumer's
validate mode before editing (via `git stash`), re-ran after,
`PYTHONHASHSEED=0`, foreground, one command at a time: `gbal`/`gdesc`/
`gflow`/`balb`/`gcheap`/`gflip`/`gprice` `--validate`, `gcoll --dfg --adv`
(the two modes that reach `z_to_map`; `gcoll`'s own `--validate` does not
fit the 600 s budget either, same standing note as `yloc`), and `yloc`'s
documented three-invocation split (`--coll`, `--loc`, `--fibre --par --fit
--cert --adv`) — all nine byte-identical modulo the wall-clock `[Ns]`
exception, mechanically confirmed (every differing line reduces to the
timing annotation alone once it is stripped).

### New item (2026-09-02, direction WTRI) — `wtri.py`'s duplicate of `saferes.prime()`'s pool; **UNPAID — and the THIRD consumer has now ARRIVED (2026-09-03, direction RPOOL), so this item is OVERDUE by its own rule**

`w4/wtri.py --regress` must re-classify the residual inhabitants `saferes.py --prime`
sweeps, but `prime()` builds its pool inline and returns nothing, so `wtri.recorded_pool()`
**re-states that generator list**. This is the §2-rule-2 shape (a second consumer of a
device that lives inside one driver's `main`-level function), and the move-down is to
factor `prime()`'s pool into an accessor `saferes.prime_pool()` that `prime()` then calls.
It is **not paid here** for the reason the rule itself gives: `--prime` is a landed-figure
mode (255 / 216 / 39), and this direction's own conclusion does not depend on touching it.
`wtri.py` already probes for `saferes.prime_pool` and would use it if it existed. **The
duplication is verified faithful**: `--regress` reproduces the recorded **255** exactly.
Pay it in the next round that can re-run `saferes.py --prime`.

**Third consumer, 2026-09-03 (direction RPOOL).** `w4/rpool.py` needs the same pool and
did **not** restate the generator list a third time: it calls `wtri.recorded_pool()`, and
asserts the result is exactly **255** so a drift in either copy fails loudly rather than
silently changing a denominator. That is the right call for a leaf driver, but it makes the
sibling-import shape worse, not better — `rpool` now depends on a `main`-level helper inside
`wtri`, which itself duplicates a `main`-level helper inside `saferes`. **The move-down is
unchanged and now has three consumers**: factor `prime()`'s pool into `saferes.prime_pool()`,
have `prime()` and `wtri.recorded_pool()` call it, and delete the duplicate. Cost when paid:
one function body, two call sites, and a re-run of `saferes.py --prime` (39 s),
`wtri.py --regress` (48 s) and `rpool.py --pool` (46 s) — all three expected
byte-identical, since the pool's *contents* are what is being preserved.

### New item (2026-09-02, direction BPROPER) — `bsigma.wedge3` reaches its SECOND consumer; **UNPAID — and the THIRD consumer has now ARRIVED (2026-09-08, direction BSERIES), so this item is OVERDUE by its own rule**

`wedge3` (the map `ω ↦ ω ∧ p_x` on `Λ²K⁴`, whose kernel is exactly `Σ_p`) was minted by
BSIGMA as a leaf-driver primitive and is now imported by `w4/bproper.py` as well. By §2
rule 2 a second consumer is the signal to **move it down** — here to `exactcore`, where
`wedge2` and the `PL` index order already live and where it has no upward dependency (it
needs only `Fraction` and `PL`), re-exporting from `bsigma` so that direction's recorded
figures do not move. **No move made**, deliberately: the move touches a tracked driver and
would fire the full re-baseline obligation across the `kbare/` chain, and BPROPER ran
draft-only beside a committing dispatch. Cost when paid: one function body, two import
lines, and a byte-identical re-run of `bsigma.py mech`/`floor` plus `bproper.py` — the only
two consumers. **BSERIES (2026-09-08) is the THIRD**, importing `wedge3` for
(BE-169)(i)'s corank identity at a *clean* end rather than at a degree-1
terminal; the rule that made a second consumer a signal makes a third one
**overdue**, and the cost when paid is unchanged (the move target is still
`exactcore`, and the re-run set grows by `bseries.py b1`).

### New item (2026-08-26, directions GBLAW + GXESC + GHWIT + GMINM) — the reversal-model sibling imports on `gprice.py`/`gblaw.py`/`gxesc.py`; **UNPAID**

`w4/gblaw.py` imports the balance layer directly from `gridbal_common` (the
intended post-move pattern) and `cflank.cubic_habitat` (§1-catalogued in
place at the GCHEAP/GPRICE payment), plus **five** read-only devices from
one sibling leaf; `w4/gxesc.py` (2026-08-26) then imported the same five
plus **seven** `gblaw` devices — the documented sibling-import pattern, in
policy, recorded here per §2 rule 2 with every consumer named (a dispatch
may not make the move):

| name | current home | consumers (besides the home) |
|---|---|---|
| `cell_data`, `cell_shapes`, `pairs_of`, `rmodel_f` | `gprice` | **`gblaw`**, **`gxesc`**, **`ghwit`** (3 each — the 2-factor cycle extraction, the cell-targeted `(F, M)` sampler, the pair iterator, and the `2^n` reversal-set `f`; the "second consumer arrived" mechanism, a third at GXESC's landing and a fourth arrival at GHWIT's) |
| `gr103_specs` | `gprice` | **`gblaw`**, **`gxesc`** (2 each — the (GR-103) witness; **`ghwit` does not import it**) |
| `cls_of`, `enum_family`, `safeflips`, `slides`, `strand_witness`, `teleports`, `valid_pats` | `gblaw` | **`gxesc`** (1 each — the class map, the labeled maximum family (a landed independent model for witness verification), the L1–L3 move generators, the (GR-113) witness, and the validator; extension recorded 2026-08-26 at GXESC's landing) |
| `specs_of_diagram` | `gxesc` | **`ghwit`**, **`gminm`** (2 — the landed habitat-shape recipe; GMINM's only sideways import, recorded 2026-08-26 at its landing) |
| `refut_specs`, `word_census`, `word_stats`, `word_valid` | `gxesc` | **`ghwit`** (1 each — the four pinned (GR-116) witnesses, the landed habitat-shape recipe, and the single-cycle orientation-word census with its stats/validator; extension recorded 2026-08-26 at GHWIT's landing) |

**Where they should go if paid:** the (GR-106)-model surface (`rmodel_f`,
`pairs_of`, `cell_data`, and now `gblaw`'s `valid_pats`/`cls_of`/
`enum_family` and move generators) and the samplers (`cell_shapes`,
`gr103_specs`, `strand_witness`) belong in a reversal-model common layer
beside the (GR-49)/(GR-50) surface in `gridbal_common` (or §1 cataloguing
in place for the pinned witnesses). Same acceptance test as the 2026-08-25
payments: re-run every consumer's validate mode byte-identical at
`PYTHONHASHSEED=0` against pre-move baselines.

### New item (2026-09-02, directions GLIST then GGLOB) — the sibling imports of `gpack.py` and of `glist.py`; **UNPAID — and the third consumer has now ARRIVED, so this item is OVERDUE by its own rule**

`w4/glist.py` imports `all_packings`, `csets`, `legal_splits`, `csp_witness` and
`shape_rows` from `w4/gpack.py`. GPACK's own §2 entry calls all five *"direction-local and
deliberately not catalogued (one consumer each)"*; they now have two consumers, which is
§2 rule 2's move-down trigger, so the item is recorded.

**Why it is not paid here, stated so the next round does not re-litigate it.** Two of the
five — `csp_witness` and `all_packings` — are not merely reused, they are the **oracles**
GLIST cross-checks its own (GR-134) normal form against, at 472 680 instances. The value of
the import is precisely that they are the *shipped GPACK code*, byte for byte; a move-down
would put a copy in a shared layer and re-baseline `gpack.py`'s whole import closure
(*figures do not move*) to serve one new consumer. **Pay it at the third consumer**, moving
all five down to `gridcol` — the layer all of them already sit above — with re-exports from
`gpack` so no recorded figure moves, exactly as the 2026-08-20 round did for its five.

**Not a divergence candidate.** Nothing is re-implemented: GLIST calls the originals. Its
own devices (`csp_orient`, `local_ok_brute`/`local_ok_criterion`, `tree_deg`, `pure_hubs`,
`split_data`, `some_packings`, `first_feasible`, `d0_shapes`) are new, one consumer each,
and stay direction-local. Two of them carry an explicit *local device* docstring saying what
they are deliberately **not**: `tree_deg` is not `gridcol.degmap`, and `some_packings` /
`first_feasible` are not `gpack.all_packings` (which is exhaustive by design and is the
(GR-131) enumerator).

**THE THIRD CONSUMER ARRIVED ONE DIRECTION LATER (2026-09-02, direction GGLOB), and the debt
is recorded as OVERDUE rather than silently deferred.** `w4/gglob.py` imports the same five
devices from `gpack.py` — so the paragraph above's *"pay it at the third consumer"* trigger
has now fired — **and** it imports eight more sideways from `w4/glist.py` (`csp_orient`,
`d0_shapes`, `first_feasible`, `incidence`, `local_ok_criterion`, `pure_hubs`,
`some_packings`, `split_data`, `tree_deg`, `K33`), each of which GLIST's own paragraph above
calls direction-local with one consumer. **Two move-down triggers, both UNPAID.** The reason
is unchanged and is now stronger, not weaker: the imported devices are again the **oracles**
GGLOB cross-checks against (`csp_orient` at 472 680 instances, `first_feasible` at 312
shapes), so the value of the import is that they are the shipped code byte for byte; and the
target layer `gridcol` has a very large import closure, so a move-down there re-baselines
essentially the whole harness (*figures do not move*) inside a docs-only landing. **What a
successor should do, stated concretely so this is not re-litigated a third time:** run the
move-down as its **own** commit — five devices from `gpack` and the eight from `glist` down
to `gridcol`, with re-exports from both so no invocation path or recorded figure moves — and
budget the full re-run of `gridcol`'s import closure for it. GGLOB's own new devices
(`cellmap`, `orientation`, `relation_tables`, `binary_solve`, `bool_solve`, `_list_colour`,
`branch_options`, `synth_pack`, `synth_first`, `is_packing`, `ac_closure`, `csp_sub`,
`minimal_core`, `core_shape`, `degkey`, `head_indep`, `exchange_failure`, `hbranches`,
`h_girth_data`) are one-consumer and stay direction-local; `cellmap` and `synth_first` carry
explicit *local device* docstrings saying what they are deliberately **not**
(`gpack.pair_graph`, and `glist.first_feasible` respectively).

### New item (2026-09-02, direction BOPEN) — `bproper.py`'s peel constructors reach their SECOND consumer; **UNPAID, and deliberately so**

`w4/bopen.py` imports **nine** names from `w4/bproper.py` read-only —
`PEELJOBS`, `composite`, `core_of`, `degx_library`, `free_peel`, `plant_peel`,
`plant_side`, `reduction_data`, `side_named` — and reimplements none of them.
By §2 rule 2 a primitive with a second consumer is a **move-down** signal, and
the natural destination is a `w4/` peel-construction layer beside
`bdecor`/`bpeel`.

**No move is made, and the reason is priced.** These devices are **one
direction old**; a move-down would re-baseline **eight** recorded BPROPER
figures (`reduce` 327/164, `alpha`, `proper` 96/~1 500, `plant` 16/16 and 11,
`peel` 21, `degx` 91, and the two `validate` totals) for no mathematical gain,
and convention 5 **prices** such a commit rather than requiring it. The item
is recorded so a third consumer triggers it rather than re-discovering it —
the same disposition GLIST's five-device import of `gpack.py` took.

Three **new** devices are added by `bopen.py` and are noted here in case they
reach a second consumer:

- **`bopen.slide`** — rebuild a chart point with `x`'s flag replaced, side 1
  byte-fixed and side 2 re-drawn by the tower. The **first** device in the
  harness that constructs a *move within `Chart(H)`* rather than a fresh draw.
- **`bopen.chart_data`** — `(P, B, pts)` read off a configuration
  (`plane_at` at every hub); a pure read, and the inverse of
  `bdecor.flag_assignment`'s output shape.
- **`bopen.bad_plane`** — the **constructive** inverse of (BE-105)(i)'s
  `q : t ↦ p_x ∧ t`, i.e. the unique bad plane at a `dim(ρ̄ ∩ Σ_x) = 2` row.
  No driver had it, because no sampler can reach that plane.
- **`bopen.sat_locus`** — `{t : Σ_t ⊆ A}` as a **linear** subspace, which is
  what makes half one of `(∗)` exactly certifiable rather than sampled.

**No `Divergences` entry is created**: none of the four is a same-named
variant of an existing device.

### New item (2026-09-03, direction BDEGTWO; **second face added 2026-09-03, direction BARCH**) — `bimage.span` returns DIMENSION 0 on a full-rank non-`Λ²` input, and `I6` on a width-12 input of rank 6; **SILENT, UNPAID**

**This is a correctness hazard, not a tidy-up, and it is the second one in
this file** — `bimage.pt_in`'s truncation (recorded at the BLINE landing) is
the first. `bimage.span` is a `Λ²K⁴` helper:

```python
def span(rows):
    if not rows:  return []
    d = dim(rows)
    if d == 6:    return [r[:] for r in I6]
    return nullspace(nullspace(rows))
```

The `d == 6` special case exists precisely because `nullspace(nullspace(·))`
cannot represent a **full-rank** space — `nullspace(rows)` is empty and
`nullspace([])` is empty again. That special case covers width **6 only**, so
on width-4 input at full rank `span` returns **`[]`**, i.e. `dim(span(I4))`
is **`0`**, with no assert firing anywhere. `bimage.isect` inherits the same
defect through `perp_std`, which returns `I6` on an empty argument regardless
of the caller's width, so `isect(A, B)` with a full-rank `K⁴` argument is
also wrong.

**A SECOND FACE OF THE SAME DEFECT, found 2026-09-03 (direction BARCH) — width
12, and it is worse than a zero.** `w4/barch.py` is the first driver to work in
`Λ²K⁴ ⊕ Λ²K⁴`, and there the `d == 6` branch is not a *rescue* but a *lie*:
`span(rows)` on **width-12** input of rank 6 returns `I6`, i.e. a **width-6
answer to a width-12 question**, again with no assert firing anywhere. So the
item's shape is not "width 6 works, other widths return 0" — it is "the width-6
special case fires on *rank*, not on *width*". `barch.py` navigates it by
routing **every** 12-wide measurement through `exactcore.rank` (width-agnostic)
and computing its `Gamma_Pi` cut in motion-space coordinates, so no width-12
subspace is ever round-tripped through `span`. **Same device, same unpaid fix**
(a width parameter on `span`/`perp_std`); this is an addition to this item, not
a twelfth item. The acceptance test below already covers it once it reads
"every width `1..12`" rather than `1..6`.

**Why it is silent.** Every existing consumer of `span`/`isect` works in
`Λ²K⁴`, where the special case fires; the `K⁴`-side uses in the tree
(`bopen.fibre_of`, `bproper.px_freedom`) hand-build `I4` rather than calling
`span`, which is why nothing has ever failed. A new `K⁴`-side consumer that
*does* call it gets a silently empty answer — it bit twice while
`w4/bdegtwo.py` was written, in both cases producing **zero draws** from a
loop rather than an error.

**The workaround in tree, and it is local.** `bdegtwo.k4span` and
`bdegtwo.k4meet` are guarded wrappers (full-rank check first, `I4`
otherwise), documented at their definition and named so that they cannot be
mistaken for variants of `span`/`isect`. **No `Divergences` entry**: they are
guards around the canonical devices, not competitors to them.

**Why UNPAID.** The right fix is a width parameter on `span`/`perp_std` (and
on `pt_in`, the first hazard's), which touches **every** consumer in the `w4`
and `escape` layers and re-baselines their recorded figures — a deliberate
round, exactly as the `pt_in` item concluded. Doing it here would move
figures this landing has no business moving.

**Acceptance test when it is paid.** `dim(span(rows)) == rank(rows)` for
random `rows` of every width `1..6` and every rank `0..width`, and the same
identity for `isect` against a brute-force intersection, plus a byte-identical
re-run of every driver in §3.

### New item (2026-09-08, direction BLONGARC) — the chain reaches FIFTEEN deep, `brankv` becomes an imported LIBRARY, and a DOC DEFECT is recorded in a landed driver; **UNPAID, NO MOVE MADE**

`w4/blongarc.py` (the arc-ladder boundary verdict, workbook §(K-bare-ext)
*Steps BE195–BE202*) imports **`brankv`**, **`barch`**, **`bline`**,
**`binduc`**, **`bproper`** and **`bdegtwo`**, and sits **fifteen deep** on the
standing sibling-import chain — `blongarc → brankv → barch → bdegtwo → bline →
bopen → bproper → bsigma → bsatur → … → kbare_common`. Folded into the same
standing item; the new consumer counts are a **fifth** consumer of
`barch.graph_data`/`gamma_cut`/`library`/`side_row`/`star_holds`, a **third** of
the private `barch._aff3`, a **second `w4/` consumer of
`binduc.flat_config`**, the next of `bline.legal_peel` and `bproper.composite`,
a **fifth** of `bdegtwo.fibre_k`, and the next of `pitch.Q`/`klein`,
`bimage.plane_at` and `kbare_common.verify_pencil_witness`.

**`brankv.py` becomes the arc's first successor-imported-as-a-LIBRARY, and it
is the standing rule working.** `arc_through`, `gram`, `gram_rank` and `hinge`
are imported from it verbatim rather than re-derived, which is what makes
`blongarc`'s `pop` mode measure the *same* 99 configurations and 783 points
BARCH, BGPROP and BRANKV measure — an identity that would be unverifiable had
`brankv.py` been touched. **At four instances the *"a follow-up direction
imports its predecessor, it does not extend it"* rule is no longer merely
standing but load-bearing**: BSTEER recorded it, BGPROP applied it, BRANKV was
the third, and this landing is the fourth *and* the first where the
predecessor's own helpers — not just a two-generations-back library's — are the
imported surface.

**A DOC DEFECT IN `w4/brankv.py`, RECORDED AND DELIBERATELY NOT FIXED.** Its
header docstring's first `(BE-191)` paragraph states

```
(BE-191) ARC LENGTH 3 IS A QUADRIC CONDITION ... `Pi_x` is totally singular
         and 2-dimensional, so it embeds in `U` only if `rank(B|_U) <= 1`
```

which is the **refuted first-draft inference** the *same docstring* corrects
two paragraphs later (*"A rank-2 form on a 3-space DOES admit totally singular
2-spaces -- an earlier draft of this driver asserted otherwise and the assert
PASSED"*). The **conclusion** (`β = 0`) is correct and correctly proved in the
workbook ((BE-191)(ii)) and in the driver's code; only that one sentence still
presents the refuted linear-algebra step as a fact, and it does so **before**
the correction, with no forward pointer. A reader who stops at the summary gets
the refuted claim.

**Why UNPAID.** Editing a tracked driver — even a comment — forfeits the
one-line *No tracked driver modified* discharge of the figure-invariance gate
and puts `brankv.py`'s whole import closure (`barch`, `bdegtwo`, `bline`,
`bopen`, `bproper`, `bsigma`, `bimage`, `pitch`, `binduc`, `kbare_common`) into
the baseline-and-re-run obligation, for zero change in any figure. That is a
deliberate coordinator slice, not a dispatch's. **Fix when paid:** insert
*"(the corrected form is two paragraphs below; this summary states the refuted
draft)"* or, better, replace the summary sentence with the radical statement
`(BE-191)(ii)` actually proves. **Acceptance test:** `brankv.py`'s three modes
byte-identical at `PYTHONHASHSEED=0` (modulo timing), which a comment-only edit
must satisfy trivially.

**It opens NO new hazard item, and all three recorded silent hazards are
navigated.** `bimage.pt_in` is called **only** on the width-4 fibre basis
`bdegtwo.fibre_k` returns. **No width-12 object is built at all**, so
`bimage.span`/`dim`/`isect`'s rank-triggered width-6 special case is
**unreachable** rather than merely avoided — and the one width-4 incidence
question this driver asks (`q_z ∈ π_x` in `pop`) is routed through
`exactcore.rank` **instead of** `span`/`contains`, which is the first time a
driver has avoided that hazard by *construction at authoring time* rather than
by the `bdegtwo.k4span`/`k4meet` guards. `bwin` is **not imported**; the one
dehomogenization goes through `barch._aff3`, which returns a **tuple**.

**One naming fix, made rather than recorded — the SECOND consecutive landing to
hit it.** The first draft carried locals `P1`, `P2`, `U1`, `v2`, so an (L6)
whole-repository grep over the file returned `(P1)`/`(P2)`/`(U1)`/`(v2)` —
call-parenthesis strings, of which `(P1)` and `(P2)` have **16** and **13** hits
elsewhere in the tree and so collide *in appearance* with live label families,
exactly as BRANKV's `(E1)`/`(E2)` did. They were renamed (`Pca`, `Pcb`,
`Uperp`, `vsec`) with figures unchanged. The incident and the check's now-stated
**scope** — `(X<digit>)` in, bare single-letter call parentheses like `(P)` /
`(U)` out, since those appear in ten-plus landed drivers for zero collision
risk — are recorded in `notes/pencil/labels.md`'s BLONGARC block.

**`validate` FITS** — **51 s** (`form` 0.3, `perp` 1.0, `ladder` 0.6, `pop`
49) against the 600 s foreground ceiling — so this landing adds **no**
over-ceiling case to §0.

**This subsection adds NO item to the heading's twelve** — it records consumers
of a standing item, as BARCH's, BSTEER's, BFOUR's, BGPROP's and BRANKV's do,
**plus one doc defect logged against an existing file rather than a new
device**. `grep -c '^### New item'` now returns 21 (six **PAID**); the last
landing to add an *item* remains DSAT (2026-09-03, the twelfth).

### New item (2026-09-08, direction BRANKV) — the chain reaches FOURTEEN deep, and `binduc.flat_config` acquires its first `w4/` consumer; **UNPAID, NO MOVE MADE**

`w4/brankv.py` (the pointwise-clause verdict, workbook §(K-bare-ext) *Steps
BE187–BE194*) imports **`barch`**, **`bline`**, **`binduc`** and
**`bproper`**, and sits **fourteen deep** on the standing sibling-import chain
— `brankv → barch → bdegtwo → bline → bopen → bproper → bsigma → bsatur → …
→ kbare_common`. Folded into the same standing item; the new consumer counts
are a **fourth** consumer of `barch.graph_data`/`gamma_cut`/`library`/
`side_row`/`star_holds` and a **second** of the private `barch._aff3`
(BGPROP's was the first), the **first `w4/` consumer of
`binduc.flat_config`**, the next of `bline.legal_peel` and
`bproper.composite`, a **fourth** of `bdegtwo.fibre_k`, and the next of
`pitch.Q`/`klein`, `bimage.plane_at` and
`kbare_common.verify_pencil_witness`.

**Why UNPAID, and the rule now has its THIRD instance.** BSTEER recorded it
(*"a follow-up direction imports its predecessor, it does not extend it"*),
BGPROP applied it, and this landing is the third: `barch.py`, `bline.py` and
`binduc.py` all carry recorded figures, so extending any of them forfeits the
one-line *No tracked driver modified* discharge. **At three instances the rule
is promoted from observed to standing**, and it is worth stating why it keeps
paying: this driver's `ceil` mode reuses `barch.side_row` **and** BARCH's own
fibre seed formula verbatim, so its 99 configurations and 783 points are the
**same population** (BE-151) and (BE-181) measure — an identity that would be
unverifiable had `barch.py` been touched.

**`binduc.flat_config` is the load-bearing import and deserves a sentence.**
The refutation in (BE-192) rests entirely on that helper being what its
docstring says — *"a legal pencil configuration at EVERY graph"*, with
`assert_generic_star` and `verify_pencil_witness` asserted inside it — so the
witness is a **chart point** rather than a construction of this direction's.
`verify_pencil_witness` is re-asserted at every row here anyway, on the
*docstrings-are-not-evidence* rule.

**One naming fix, made rather than recorded.** The first draft carried locals
`E0`, `E1`, `E2`, `U2`, so an (L6) whole-repository grep over the file
returned `(E1)`/`(E2)` — call-parenthesis strings that collide *in appearance*
with §(K-grid)'s **live** termination-ledger family. They were renamed
(`Eside`, `Es1`, `_Es2`, `Ucop`) with figures unchanged; the incident is
recorded in `notes/pencil/labels.md`'s BRANKV block, and the standing lesson
is that a fresh local costs nothing to rename while `(E4)`'s ~74 references
cost a coordinator round.

**It opens NO new hazard item, and all three recorded silent hazards are
navigated.** `bimage.pt_in` is called **only** on the width-4 fibre basis
`bdegtwo.fibre_k` returns. **No width-12 object is built at all**, so
`bimage.span`/`dim`/`isect`'s width-6 special case is **unreachable** rather
than merely avoided — every subspace here is width 6 or width 4. `bwin` is
**not imported**; the one dehomogenization goes through `barch._aff3`, which
returns a **tuple**.

**Acceptance test when the sibling-import item is paid.** Unchanged, plus:
`brankv`'s three modes byte-identical at `PYTHONHASHSEED=0` (modulo timing),
`validate` still under 600 s, and `ceil`'s 99/783 figures still matching
`barch.py cert`'s.

**This subsection adds NO item to the heading's twelve** — it records
consumers of a standing item, as BARCH's, BSTEER's, BFOUR's and BGPROP's do.
`grep -c '^### New item'` now returns 20 (six **PAID**); the last landing to
add an *item* remains DSAT (2026-09-03, the twelfth).

### New item (2026-09-08, direction BGPROP) — `barch` acquires its *third* consumer and `repin.hodge_star` its next; **UNPAID, NO MOVE MADE**

`w4/bgprop.py` (the `Γ`-properness verdict, workbook §(K-bare-ext) *Steps
BE179–BE186*) imports **`barch`** and sits **twelve deep** on the standing
sibling-import chain — `bgprop → barch → bdegtwo → bline → bopen → bproper →
bsigma → bsatur → … → kbare_common`. Folded into the same standing item; the
new consumer counts are a **third** consumer of
`barch.graph_data`/`gamma_cut`/`library`/`side_row`/`star_holds` (after `barch`
itself and `bfour`) and its **first** of the private `barch._aff3`, a **third**
of `bdegtwo.fibre_k`/`fibre_kind`, the next of `pitch.Q`/`klein`, and the next
of **`repin.hodge_star`** reached through `pitch` rather than through `repin`'s
own consumers.

**Why UNPAID, and the rule BSTEER recorded is what decided the shape here.**
BSTEER's item states it as a rule — *"a follow-up direction imports its
predecessor, it does not extend it"* — and the coordinator's dispatch for this
direction restated it as a hard instruction. `barch.py` carries recorded
figures (the 99-row `graph`/`two`/`cert` census), so extending it would forfeit
the one-line *No tracked driver modified* discharge and force a re-run. **The
second instance in two landings**, so the rule is now load-bearing rather than
observed once.

**And this driver depends on that non-edit for a stronger reason than the
gate:** it reuses `barch.side_row` *and* BARCH's own fibre-draw seed formula
`SEED + 7717·sd + 29·j + len(name)` verbatim, so its 99 configurations and 783
swept points are the **same population** (BE-151) measures — which is what
makes (BE-151)'s 84/99 and 120/783 *reproduce* rather than merely agree. Had
`barch.py` been edited, that identity would have been unverifiable.

**One local helper set, disclosed rather than folded.** `bgprop._sp`/`_cap`/
`_same`/`_rk` are width-agnostic re-implementations of `bimage.span`/`isect`/
`same_space`/`dim`, existing **only** because `bimage`'s versions hardwire `I6`
on a full-rank input (the eleventh item below). They are **not** §1 primitives
and are not re-exported; they are recorded here so the round that finally pays
`bimage.span`'s width defect finds this call site and deletes them rather than
merging them.

**It opens NO new hazard item, and all three recorded silent hazards are
navigated.** `bimage.pt_in` is called **only** on the width-4 fibre basis
`bdegtwo.fibre_k` returns — its intended use — and **no `Λ²`-side draw** goes
through it. **No width-12 object** touches `span`/`dim`/`isect`: every 12-wide
measurement goes through `exactcore.rank` or the four local helpers above, and
every `Γ`-level cut is computed in `M°`-coordinates exactly as
`barch.gamma_cut` does. `bwin` is **not imported**; the one dehomogenization
goes through `barch._aff3`, which returns a **tuple** for exactly that reason.

**Acceptance test when the sibling-import item is paid.** Unchanged, plus:
`bgprop`'s three modes byte-identical at `PYTHONHASHSEED=0` (modulo each mode's
own timing line), `validate` still under 600 s, and the 99/783 population
figures still matching `barch.py cert`'s.

**This subsection adds NO item to the heading's twelve**, and the reason is
worth stating because a reader counting `### New item` headings will get a
different number: it records **consumers of a standing item**, exactly as
BARCH's, BSTEER's and BFOUR's do, and opens no new defect. **So the subsection
count is NOT the item count** — `grep -c '^### New item'` returns 19 (six of
them **PAID**), against twelve outstanding items, and the drift is structural
rather than an error. The list's own repaired-count note applies: **name the
last landing, never a count** — the last landing to add an *item* was DSAT
(2026-09-03, the twelfth).

### New item (2026-09-08, direction BSTEER) — the chain reaches THIRTEEN deep, and `bfour` acquires its first consumer; **UNPAID, NO MOVE MADE**

`w4/bsteer.py` (the (BE-162)(iii) verdict, workbook §(K-bare-ext) *Steps
BE171–BE177*) imports **`bfour`** and takes the standing sibling-import chain
**thirteen deep** — `bsteer → bfour → barch → bdegtwo → bline → bopen →
bproper → bsigma → bsatur → … → kbare_common`. Folded into the same standing
item; the new consumer counts are `bfour.witness_rows`/`RUNGS`-shaped data
(**first** consumer of `bfour` by anything), a **third** consumer of
`bsatur.bad_plane`/`draw_peel`/`reflag`/`peel_of`, the next of
`bsatur.row_of`/`sigma_at`, `bpeel.rnode_shaped`/`delta_pair`/`subdivided`,
`bdecor.girth`/`hcard_ok_piece`, `pitch.Q`/`klein` and
`kbare_common.verify_pencil_witness`/`verts_of`.

**Why UNPAID.** The move-down would modify `bfour.py`, `barch.py` and
`bsatur.py`, all of which carry recorded figures — including `bfour`'s two
~505 s chart halves. **That is also exactly why this driver imports `bfour`
rather than extending it**: BFOUR's own hand-off had said *"one `bfour.py`
leg"*, and the coordinator corrected it at dispatch, because editing a now-tracked
driver forfeits the one-line *No tracked driver modified* discharge and forces a
re-run of its own figures. Recorded as the first instance in this arc where the
**tracked-ness of a driver changed the shape of the next direction's work**, and
it is a cheap rule: **a follow-up direction imports its predecessor, it does not
extend it.**

**It opens NO new hazard item, and all three recorded silent hazards are
UNREACHABLE rather than navigated.** `bimage.pt_in` is **not called** from
`bsteer.py`; **no width-12 object** goes through `span`/`dim`/`isect` (every
subspace built here is width 6 in `Λ²K⁴` or width 4 through
`nullspace`/`plane_at`, and no `Γ`-level object is round-tripped); and `bwin`
is **not imported**, so `dehom`'s list-vs-tuple guard defeat cannot fire — the
one place an interior vertex is written goes through
`bsatur.reflag`/`bdecor.draw_branch`.

**One local helper, disclosed rather than folded.** `bsteer._arc` duplicates the
four-line path builder that `bdegtwo._arc` and `bline._arc` already carry
privately. It is **not** a §1 primitive and `bfour` does not re-export it;
duplicating four lines is cheaper than either importing a third module's private
name or moving a landed one, and it is recorded here so a future round that
catalogues `_arc` finds all three call sites.

**Acceptance test when the sibling-import item is paid.** Unchanged, plus:
`bsteer`'s seven modes byte-identical at `PYTHONHASHSEED=0` (modulo each mode's
own timing line) and `--validate` still under 600 s.

### New item (2026-09-08, direction BFOUR) — the next `w4/` consumer of the same chain, and a *Recorded observation* on `bdegtwo.sweep_points`' docstring; **UNPAID, NO MOVE MADE**

`w4/bfour.py` (the (E4) refutation, workbook §(K-bare-ext) *Steps BE155–BE161*) is
the next `w4/` consumer of the standing sibling-import chain — `bfour → barch →
bdegtwo → bline → bopen → bproper → bsigma → bsatur → … → kbare_common`, **twelve
deep** — and adds, all folded into the same standing item rather than opened as new
ones:

| device | consumers |
|---|---|
| `barch.graph_data` / `gamma_cut` | `barch` itself, **`bfour`** — second |
| `barch.all_tuples` / `e4` / `ps_full` / `pair_patch` / `escapes` / `slack_of` / `violates` | **`bfour`** — second, counting `barch` |
| `bdegtwo.all_jobs` / `peel_of` / `sweep_points` | `bdegtwo` itself, **`bfour`** — second |
| `bsatur.bad_plane` / `draw_peel` / `reflag` / `peel_of` | `bsatur` itself, **`bfour`** — second |
| `bsatur.row_of` | `bdegtwo`, `bline`, **`bfour`** — next |
| `bproper.core_of` | **`bfour`** — sixth |
| `bproper.free_peel` | `bdegtwo`, **`bfour`** — next |
| `bopen.sides_of`, `bpeel.SKELETONS`/`delta_pair`/`rnode_shaped`, `bdecor.d3`/`girth`/`hcard_ok_piece`/`weld_d3`, `bunif.SEED`, `kbare_common.verify_pencil_witness`/`verts_of` | next of each |

**Why UNPAID.** §2 rule 2 is explicit — *"A dispatch may not make the move"* — and
this landing ran as one of three concurrent directions, two of which imported the
same chain in flight. Beyond that, `barch`/`bdegtwo`/`bsatur` all carry recorded
figures, so a move-down re-baselines three drivers' output for a comment-level
benefit.

**It opens NO new hazard item, and two of the three are UNREACHABLE rather than
avoided.** `bimage.pt_in` is **not called at all** from `bfour.py` — the only calls
in its import closure are `sweep_points`' own, on the width-4 `p_x` fibre, which is
what the helper is *for* — so the `Λ²K⁴ → K⁴` truncation cannot fire from it. `bwin`
is **not imported**, so `dehom`'s list-vs-tuple guard defeat is likewise
unreachable. `bimage.span`'s width-6-on-*rank* case is **navigated**: no width-12
object goes through `span`/`dim`/`isect` here, the one 12-wide measurement being
inside `barch.gamma_cut` (which routes it through `exactcore.rank` and works in
motion-space coordinates), and every `K⁴`-side subspace `bfour` builds comes from
`nullspace`/`plane_at` rather than `span`, so `bdegtwo.k4span`/`k4meet` are left
alone.

**One new device, and it is a cross-check rather than a *Divergences* row.**
`bfour.side_nums`/`e_row` compose `bimage.rho_bar_of` + `bdecor.d3`/`weld_d3` to
give `bsatur.row_of`'s per-side arithmetic **without** its 16-block `profile` call,
which costs ~16 subspace intersections a row and is why `row_of` costs seconds.
`--charta`/`--chartb` **assert the two agree** — `ρ`, `δ`, `a`, `c(Π_x)`, `c(Π_y)`,
`slack` — at the first swept point of **every** peel (70/70), together with the
three margin controls. So the two cannot silently diverge, and no `Divergences`
entry is proposed.

**One call-site guard, recorded because the pair is a real *Divergences* hazard.**
`bsatur.peel_of(skname, prof, ei)` and `bdegtwo.peel_of(E1t, skname, xy)` are
same-named and different — different signatures, different side orientation.
`bfour.py` reaches the former through a named local wrapper `_bs_peel` and the
latter as `BD.peel_of`, and never interchanges them.

**Acceptance test when the sibling-import item is paid.** Unchanged from the
standing item, plus: `bfour`'s seven modes byte-identical at `PYTHONHASHSEED=0`
(modulo each mode's own timing line), and `--charta` + `--chartb` still summing to
411 points over 70 peels.

### *Recorded observation* (2026-09-08, direction BFOUR) — `bdegtwo.sweep_points`' docstring is STALE by five fields; **deliberately unfixed**

`bdegtwo.sweep_points`' docstring advertises

> *"Yield (aff0, aff2, kind, cs, side1, E, x, y)"*

— **nine** fields. Its body yields **fourteen**:
`(name, aff, got[3], kind, cs, side1, side2, E, x, y, fib, nh, dW, (name, sd))`.
The five it omits include **`side2`**, which is precisely the field a two-sided
measurement needs, so a consumer written against the docstring would unpack the
wrong tuple *and* believe side 2 unavailable.

**Caught by CLAUDE.md's *docstrings are not evidence* rule**, before it became an
unpacking bug: BFOUR derived its consumption from the **body**. Recorded here as
prose and **not fixed**, on the same reasoning BSCOND's `bwin.dehom` observation
uses — editing a landed driver, even only its comment, converts this landing's
one-line *No tracked driver modified* discharge into the full *figures do not move*
obligation for `bdegtwo` and every driver importing it. The fix belongs to the next
round that touches `bdegtwo` for its own reasons. **Until then: read the body.**

### New item (2026-09-03, direction DSAT) — `dominance.py`'s split-seed and habitat device set reaches its SECOND and THIRD consumers; **UNPAID**

`w4/dsat.py` (the C2 satisfiability trace, workbook §(K-dom) *Steps D8–D14*)
imports `HABITATS`, `seeds_for`, `simple_paths`, `path_span`,
`bad_locus_meets` and `class_status` from `dominance`. Only **`simple_paths`**
is catalogued in §1 (owner `dominance`), so that one import is rule 1 rather
than rule 2; the other five are **uncatalogued**, which is exactly the
condition §2's own text names as *"how a second consumer arrived without
anyone noticing the trigger"*. Consumer counts, this landing included:

| device | consumers |
|---|---|
| `HABITATS` | `outer.py:138`, `annih.py:102`, **`dsat`** — third |
| `seeds_for` | `annih.py:102`, **`dsat`** — second |
| `base_seed` | `annih.py:102` directly; **`dsat` indirectly through `seeds_for`**, which is where the composite `repin.star_generic` acceptance gate enters |
| `simple_paths` | `outer.py:137`, `annih.py:104`, **`dsat`** — third (**catalogued**, so rule 1) |
| `h_edges` | `outer.py:137`, `annih.py:104` — unchanged; `dsat` does not use it |
| `path_span`, `bad_locus_meets`, `class_status` | **`dsat`** — second, counting `dominance` itself |

**Why UNPAID, and it is the `ocon.meet` shape exactly.** §2 rule 2 is
explicit: *"A dispatch may not make the move"* — it would modify a landed file
a concurrent direction may be importing in flight, and this landing ran as one
of four concurrent directions. Beyond that, `annih` already reaches
`star_span_ranks` *through* `dominance.base_seed`, so a move-down of
`base_seed`/`seeds_for` drags the seed-acceptance gate with it and
re-baselines both consumers' recorded figures. That is a deliberate
coordinator round between directions, not something either dispatch could do
on its own.

**Acceptance test when it is paid.** `HABITATS`, `base_seed`, `seeds_for`,
`h_edges`, `path_span`, `class_status` and `bad_locus_meets` catalogued in §1
(whatever their home), re-exported from `dominance` so no import line moves,
and `dominance`'s four modes, `outer`'s and `annih`'s validate modes and
`dsat`'s five modes all byte-identical.

**Not a *Divergences* row.** `dsat.escape_at` generalizes
`dominance.bad_locus_meets` to an arbitrary `(a, b, c)` and builds `α(a)`
through the canonical `repin.lambda2_through` rather than a perturbed third
point — a different name for a generalization, and `dsat --validate` check 2
asserts the two **agree** at the split triple of every habitat. That is a
cross-check, not a divergence.

**And a positive record, because it is a stronger statement than "avoided".**
All three of this section's recorded **silent** hazards — `bimage.pt_in`'s
`Λ²K⁴ → K⁴` truncation, `bimage.span`'s width-6-only full-rank case (with
BARCH's `I6`-on-width-12 second face), and `bwin.dehom`'s list-vs-tuple guard
defeat — are **unreachable** from `dsat.py`, not merely navigated around: the
file imports **no** `bimage`, `bwin` or `binduc` device at all, so none of the
three can be called from it. Every subspace it builds goes through
`repin.span_basis` / `repin.lambda2_through` / `exactcore.nullspace` with a
dimension assert, and its acceptance gate is `dominance.base_seed`'s composite
`repin.star_generic`, re-asserted in-file at every accepted seed. **No new
guard wrapper is minted.**

### New item (2026-09-08, direction BGTWOA) — the chain reaches SEVENTEEN deep, and a REAL DEFECT is recorded in `barch.all_tuples`; **UNPAID, NO MOVE MADE**

`w4/bgtwoa.py` (the `(BE-G_2a)` verdict, workbook §(K-bare-ext)
*Steps BE209–BE216*) imports **`bfour`**, **`barch`**, **`bproper`**,
**`bpeel`**, **`bline`**, **`bsatur`**, **`bsigma`**, **`bunif`**, **`bimage`**
and **`kbare_common`**, and sits **seventeen deep** on the standing
sibling-import chain — `bgtwoa → bfour → barch → bdegtwo → bline → bopen →
bproper → bsigma → bsatur → … → kbare_common`. It is a **second** consumer of
`bfour.e_row`, a **fourth** of `bproper.plant_peel`/`side_named`, a **fifth**
of `bsigma.wedge3` (its own **OVERDUE** item), a **second** of
`bline.hcard_ok_piece` outside `bline`, and the **first** `w4/` consumer of
`bpeel.girth`. **All folded into the standing sibling-import item, NO MOVE
MADE**, by the rule that a dispatch does not move a landed name. It opens
**no new hazard item** of its own.

**AND IT RECORDS A DEFECT RATHER THAN AN OBSERVATION, which is new for this
series.** `barch.all_tuples` enumerates the 6 400-tuple space every
`(BE-F_f)`/`(BE-G_g)` figure from (BE-153) onward is stated over, and its
docstring and body enforce `c_i <= min(dim Pi_x, rho_i)` — **the upper cap
only**. The matching **lower** bound is forced by Grassmann in `Lambda^2 K^4`:
`c_i >= dim rho_bar_i + dim Pi_x - 6 = rho_i - 4`. Without it **2 800 of the
6 400 tuples are geometrically unrealizable** (`(0,0,0,0,6,6,0,0)` among
them), so the space is exhaustive over a **strict superset** of the arithmetic
it is cited as enumerating — workbook (BE-213)(i).

**Why NO MOVE IS MADE, and it is the strongest case in this section for that
answer.** *(a)* The defect is **inert on every landed figure**: (BE-213)(ii)
asserts all **245** (BE-E4') escapes are floor-legal and the 25-cell frontier
grid **identical** cell by cell under both spaces, same five minimal members.
*(b)* `all_tuples` is a **tracked driver** cited by ~30 recorded reproduce
commands; editing it fires the *figure-invariance* gate's full obligation
(baseline, re-run, byte-identical, for it **and every driver that imports
it**, which by §2's layering map is most of `w4/`) for a change that provably
moves no figure. *(c)* A dispatch does not edit a landed driver. **The
compliant repair, priced for whoever wants it:** add the one conjunct
`c1 >= max(0, r1 - 4) and c2 >= max(0, r2 - 4)` as a guard in `all_tuples`,
then re-baseline `barch` and its import closure — a deliberate coordinator
round, and it would **change** the printed tuple count 6 400 → 3 600 in every
driver that prints it, which is exactly the kind of figure the gate exists to
protect. Until then the floor is applied as a **FILTER** at the point of use
(`bgtwoa.floor_legal`), which is how this landing used it.

### New item (2026-09-08, direction BEFOURP) — the chain reaches SIXTEEN deep, `bfour` and `blongarc` become imported LIBRARIES; **UNPAID, NO MOVE MADE**

`w4/befourp.py` (the (BE-E4') decomposition, workbook section (K-bare-ext)
*Steps BE203–BE208*) imports **`bfour`**, **`brankv`**, **`blongarc`**,
**`barch`**, **`bline`**, **`binduc`**, **`bproper`**, **`bsatur`**, **`bpeel`**
and **`bsigma`**, and sits **sixteen deep** on the standing sibling-import
chain — `befourp → blongarc → brankv → barch → bdegtwo → bline → bopen →
bproper → bsigma → bsatur → … → kbare_common`. Folded into the same standing
item. New consumer counts: a **first** consumer of `bfour.e_row`/`e4_at`/
`side_nums` (so `bfour` joins `brankv` and `blongarc` as an imported *library*
rather than a leaf), a **second** of `brankv.arc_through`/`short_library` and of
`blongarc.arc4_library`, a **sixth** of `bproper.composite`, a **third** of
`bproper.plant_peel`/`PEELJOBS`/`side_named`, a **fourth** of `bsigma.wedge3`
(its own **OVERDUE** item above, now at four consumers) and the next of
`bsatur.sigma_at`, `bline.legal_peel`, `binduc.flat_config` and
`bpeel.delta_pair`/`rnode_shaped`. **NO MOVE MADE**, by the standing rule that a
dispatch does not move a landed name.

**It opens no new hazard item, and two of the three recorded silent hazards are
UNREACHABLE rather than navigated.** `bimage.pt_in` is **not called anywhere**
in the module, so its `K^4` truncation cannot fire. `bwin` is **not imported**,
so `dehom`'s list-vs-tuple guard defeat cannot fire — and, one step stronger,
**every point the module reads comes from a predecessor's own configuration
builder** (`binduc.flat_config`, `bproper.plant_peel`), so nothing it writes can
defeat `assert_generic_star`'s tuple comparison. `bimage.span`'s rank-triggered
width-6 special case is **navigated**: no width-12 object is built, every
`span`/`dim`/`isect` call takes width-6 rows, and the one `K^4`-side dimension
(the independent-point basis for `alpha_x`) goes through the width-agnostic
`exactcore.rank` instead — the same device BLONGARC used for its width-4
incidence test.

**BLONGARC's recorded `brankv.py` doc defect is NOT fixed here**, for the same
reason BLONGARC did not fix it: editing a tracked driver forfeits the
figure-invariance gate's one-line *No tracked driver modified* discharge and
would force baselining `brankv.py`'s whole import closure. It stays a
harness-debt doc item.

### New item (2026-09-25, W4-reopen P1, Step MC20's second reading) — three certificate drivers behind §(K-main) (MC-89) are unguarded; **UNPAID, superseded for proof purposes**

The figures of these drivers must not move, so the fixes belong in a deliberate driver-edit
commit. Each landed claim they certified now has a hand proof over every infinite field
(§(K-main) (MC-134)–(MC-139)), so none of them is a proof input any more.
- `earstep.py --lamcap` has no span guard. Its docstring's "an intersection of 0 is a proof" is
  false without one, and it prints a wrong `0` at orbit (ii), `k = 1` ((MC-97), (MC-140)). Guarded
  re-runs: `lamguard.py` (Step MC17) and `certguard.py --lamcap` (Step MC20).
- `earstep.py --thetas` has no `q ∈ U` assert. `certguard.py --thetas 5` and `thetareplay.py`
  show the 30 accepted draws were in `U` anyway ((MC-167)).
- `earante.py --orbits` is silent in characteristic 2 at one stratum, and checks semi-invariance at
  only 5 group elements; (MC-138) proves all three of its outputs in every characteristic.

The invocation-table rows for these three modes stay as figures, not as proofs.

## Deliberate non-goals

Two things look like defects and are not. Leave them alone.

1. **The directory names are stale — do not rename.** `w4/` was opened for the
   `hcontract` (W4) arm but now holds the whole kernel-(K) continuation
   (`(K-tight)`, `(K-pitch)`, `(K-slide)`, `(K-slide-cl)`, `(K-slide-comb)`),
   and (K) work is split across `escape/` and `w4/`. A rename is pure churn
   until the (K) arc closes: every path here is cited by a workbook
   *Verification* block and a design-doc pointer, and the invocation paths are
   frozen (see the top of this file). Revisit only when (K) closes.
2. **`notes/Phase39-design.md` is frozen — do not compress it.** It carries
   119 live Lean doc-comment anchors across 17 files; a body-shrink would
   dangle them. This is the `Phase23-design.md` precedent (kept frozen as a
   live-cited technical archive for the same reason — `notes/Phase29.md`), and
   it is an explicit exception to the `notes/CLAUDE.md` ~1500-line
   design-doc tripwire.

### New item (2026-09-09, direction BNONUNI) — the next `w4/` consumer of the same chain, **and the FIRST SIGNATURE CHANGE to a landed driver in the `w4/` `(BE-14)` sub-arc**; **UNPAID, NO MOVE MADE**

**The sibling-import arrival, folded into the standing item.** `w4/bnonuni.py`
is the next `w4/` consumer of the standing chain (`bnonuni → barch → bdegtwo →
bline → bopen → bproper → bsigma → bsatur → … → kbare_common`), a **first**
consumer of `bproper.NONADJ` and of `bpeel.subdivided` from `w4/`, a **third**
of `bfour.e_row`, a **fifth** of
`bproper.plant_peel` / `PEELJOBS` / `side_named`, and a further consumer of
`bdecor.d3` / `weld_d3`. **All folded into the standing sibling-import item,
NO MOVE MADE**, by §2 rule 2's clause that *a dispatch may not make the move*.
It opens **no new hazard item**, and it does **not** repair (BE-213)(i)'s
`barch.all_tuples` defect.

**What is new in kind: a landed driver's SIGNATURE changed.** Every previous
`(BE-14)` sub-arc landing either consumed landed names unchanged or
re-implemented what it could not reach — BGTWOA reached the profile axis by
copying `bline.legal_peel`'s gate list into its own `_one_peel`, the third such
copy. BNONUNI instead threads a **defaulted** `prof=None` through
`bline.legal_peel`:

```python
def legal_peel(side1, skname='K33', xy=('A', 'B'), prof=None):
    pr = list(prof) if prof is not None else [3] * len(SKELETONS[skname])
```

**Why this is the cheaper of the two dispositions, and why it is not a
*Divergences* row.** It is **additive** — the parameter is defaulted to the
constant the function has always hardcoded, so no landed caller's behaviour can
move — and it removes the reason a fourth copy of the gate list would have been
written. A *Divergences* row is for two names with different semantics; here
there is one name with one semantics and one more knob.

**THE DISCHARGE, and it is asserted rather than argued.** Convention 5's
re-baselining clause prices a change to a landed driver at *re-running its whole
import closure and repointing every moved figure*. Nothing moved, and that is
**measured at every consumer of the changed function**, not just at the driver
itself. `bline.legal_peel`'s consumers are `bline` itself, `brankv`, `blongarc`
and `befourp`; all four re-run byte-identical at `PYTHONHASHSEED=0`:

| invocation | recorded figures reproduced |
|---|---|
| `bline.py validate` | 140/140 with 40 failing + 48 constructed; 60/60 and 2 400/2 400; 200/200, 0/200, 16 constructed; **91** rows, `dim A` census `{1:16, 2:34, 3:41}`, 0 hub side-neighbours; **270** rows, census `{1:30, 2:10, 3:60, 4:30, 5:60, 6:80}`, `(*)` failing at **142**, **14/27** generic, **109** of 140, **90** hub rows, the clause **0/270**; 12 constructed |
| `brankv.py hunt` | the gated arc-3 family at **24/24** with `q_y in pi_x` |
| `blongarc.py perp` | the gated arc-4 family at **24/24** with `q_z in pi_x`, cone asserted exactly two candidates |
| `befourp.py gated` | (BE-E4') margin **-2** at 24/24 and 24/24, `flag_frame` None at **24/24**, `a = (3,12)` |

**So no recorded figure moved, and the claim is a MEASUREMENT of four
invocations rather than an inference from the diff.** That is the discharge
shape any future defaulted-parameter change to a landed driver should copy:
enumerate the changed function's consumers from the import graph, re-run each,
and table the figures.

**One *Recorded observation* is NARROWED, not retired.** The observation this
file carries about *"the `pr` axis"* — that `bdegtwo.peel_of` and
`bdegtwo.sweep_points` hardcode `pr = [3] * len(SKELETONS[skname])` while
`bproper.composite` / `free_peel` and `bsatur.peel_of` take it as a parameter —
had a third member, `bline.legal_peel`, which hardcoded it **with no parameter
at all** and was therefore the one consumer of `composite`'s `prof` argument
that could not reach it. That member is now a parameter-taker. **The two
`bdegtwo` hardcoders remain**, so the observation stands with its scope reduced
by one; do not read it as retired. The axis itself is what BGTWOA's kill and
BNONUNI's both turned on, which is the standing argument for the
*grep-the-generator-for-hardcoded-constants* clause of convention 8 and of
`RESEARCH-ARC.md` §4: **`delta_2` for the subdivided skeleton is quantized to
`{0, 3, 6}` along the uniform axis and reaches every value of `{0,1,2,3}`
non-uniformly**, so two directions' worth of "exhaustive" sweeps were blind to
half the rungs of a parameter that was already a legal input one call down.

### New item (2026-09-09, direction BOBLIG) — the next `w4/` consumer of the same chain, and **the first landing on this thread that modifies NO tracked script**; **UNPAID, NO MOVE MADE**

**The sibling-import arrival, folded into the standing item.** `w4/boblig.py`
is the next `w4/` consumer of the standing chain (`boblig → barch → bdegtwo →
bline → bopen → bproper → bsigma → bsatur → … → kbare_common`), a **first**
consumer of `bproper.free_peel` from `w4/` and of `bgtwoa.KILLJOBS`, a
**second** of `bline.longcore_library` from outside `bline`, a **fourth** of
`bfour.e_row`, a **sixth** of `bproper.plant_peel`/`PEELJOBS`/`side_named`,
and a further consumer of `brankv.short_library`/`arc_through`,
`blongarc.arc4_library`, `binduc.flat_config` and `bunif.flag_frame`. **All
folded into the standing sibling-import item, NO MOVE MADE**, by §2 rule 2's
clause that *a dispatch may not make the move*. **The outstanding-item count
does not move** — thirteen, unchanged: this landing opens no new item and no
new hazard.

**What is new in kind: no tracked script changed.** BNONUNI's entry above
records the thread's first **signature change** to a landed driver. This
landing is the complementary case and it is worth recording as such: it
reaches the axis BNONUNI disclosed as its **largest blind spot** —
`deg₁(x) ≥ 2` on the firing side, fenced by `bproper.plant_peel`'s
`len(neighbors(<side 1>)[x]) != 1` early return — **by calling a different
landed function**, `bproper.free_peel`, which is the F13 negative control of
the same peel and carries no degree gate at all. So the un-fencing cost
**zero** tracked edits, against BNONUNI's one defaulted parameter and
BGTWOA's third copy of `legal_peel`'s gate list.

**THE DISCHARGE, and it is the diff.** Convention 5's re-baselining clause
prices a change to a landed driver at re-running its whole import closure.
Nothing was changed: `git diff --name-only -- '*.py' '*.m2'` names only the
**new** file `notes/scripts/w4/boblig.py`, so no landed figure can move, and
that check **is** the discharge (the disposition `notes/pencil/structure.md`
*Gates for any continuation* states for exactly this case). The driver's own
four modes were re-run to a clean `validate` at `PYTHONHASHSEED=0` after the
last edit.

**The ordering lesson this pair leaves, stated once because it is a ranking
rule and not a debt item.** Two consecutive landings opened a fenced axis, and
the two costs were **one defaulted parameter** and **zero**. The cheaper one
was available because the harness already contained a *second builder for the
same object with a different gate set* — `free_peel` beside `plant_peel`,
written as an F13 negative control and never used as an axis. So the
blind-axis list should be searched **twice**: once for a hardcoded constant
that a keyword argument would open (BGTWOA/BNONUNI's form), and once for a
**sibling builder whose gate set differs in exactly the fenced predicate**.
The second search is cheaper and leaves no debt.

**The two recorded observations this direction navigated, unchanged.**
`bimage.pt_in` is never called, so its silent `K⁴` truncation is unreachable
rather than merely avoided; no width-12 object is built, every
`span`/`isect`/`dim` going through `bfour.e_row`/`side_nums`, whose rows are
width 6, so `bimage.span`'s `d == 6` special case is the only branch reached;
`bwin` is not imported. The *"`pr` axis"* observation stands exactly as
BNONUNI narrowed it: `bdegtwo.peel_of` and `bdegtwo.sweep_points` still
hardcode the profile, and this direction reaches the axis through
`bline.legal_peel`'s now-defaulted `prof=` rather than around it.
