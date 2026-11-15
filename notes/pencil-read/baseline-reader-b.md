# Cold read B: the pencil chapters (baseline)

Reader persona: a rigidity theorist who knows Tay–Whiteley, panel-hinge and
body-hinge frameworks, the statement of Katoh–Tanigawa (KT), and has not
studied KT's proof. Only `pencil.tex`, `main-component.tex` and
`pencil-d.tex` were read. Line numbers are those of the copies in the
reader directory.

**How far I got.**

- `pencil.tex`: all of it, in order.
- `main-component.tex`: all of it, in order. I checked the arguments line by
  line up to about line 2400. From the ear data (2635) on I read every
  statement and proof but checked only the counts, not the geometry. I read
  the long remark at 4110–4244 diagonally.
- `pencil-d.tex`: lines 1–840 in order, then only what I needed to close the
  theorem at d = 3: the flat rank (1151–1292), the coverage (3649–3830), the
  reduction (3832–4282), and the openings and final statements of the last
  three sections (4284–4405, 4546–4648, 5027–5160, 5930–6022). Roughly 3,900
  of its 6,000 lines I did not read. I stopped for good at 5160.

## 1. The theorem, in my own words

Over an infinite field K, in projective 3-space: every multigraph G with at
least one body has a body-hinge realization in which, at each body v, all
hinges at v lie in one plane (the panel of v) and pass through one point of
that plane, and whose rigidity matrix has rank 6(|V|−1) − def(G̃), the
maximum possible rank (KT's deficiency rank). Three refinements:

1. no condition on G: such a realization exists, but the points of adjacent
   bodies may coincide;
2. G simple: the points of adjacent bodies can be taken distinct;
3. G simple and admitting some "nondegenerate" pencil realization (adjacent
   points distinct; panel normals independent on each closed
   hub-neighbourhood; at a body of degree ≤ 2 the points of its closed
   neighbourhood independent): one such nondegenerate realization has the
   deficiency rank.

The same holds in every dimension d ≥ 3, with "plane and point" replaced by
"hyperplane and a (d−3)-flat in it".

**How far I had to read.** The gist is in `pencil.tex:4–17`. A statement I
could defend needed `pencil.tex:1054` together with five definitions spread
over 425–1001 (pencil realization, deficiency rank, nondegenerate,
adjacent-distinct, generic, conditioned pair). So: the whole first chapter.

**Still unsure of.**

- What def(G̃) is. Neither G̃ nor the deficiency is defined in these
  chapters (`def:D-deficiency` is external). I filled it in from KT
  (max over partitions of D(|P|−1) − (D−1)d_G(P)), confirmed only by the
  formula at `main-component.tex:1068`.
- What exactly a "hinge-coplanar panel realization" requires
  (`def:coplanar-panel-realization`, external). I inferred: nonzero hinges,
  each lying in both end panels, panels allowed to coincide.
- "Spanning multigraph" (`pencil.tex:10`) and "on the whole ambient body
  set" (`pencil.tex:1056`). I take these to be formalization artefacts with
  no mathematical content, but the theorem statement leads with them.
- Which side is "the" theorem. Chapter 1 has panels with normals n_v and
  points q_v, adjacent *points* distinct. Chapter 3 states everything in the
  polar form, adjacent *normals* independent. I believe the cleanest reading
  for a rigidity theorist is the polar one: *every simple graph has a
  panel-hinge framework in KT's sense (adjacent panels distinct, hinge = their
  intersection) at the deficiency rank in which the hinges on each panel are
  concurrent.* The text never says this sentence, and I am not certain it is
  intended.
- Whether the result says anything about molecular frameworks proper. The
  "molecular reading" at `pencil.tex:421–423` is one sentence.

## 2. The proof, in my own words

Three parts (road map, `pencil.tex:62–75`).

**Part A, reduction (understood; read in `pencil-d.tex:3832–4282`).**
Induction on (|V|, |E|) over all multigraphs. Loop: add any hinge in the
pencil, nothing changes. At most two bodies: by hand. Cut edge: realize the
sides, move one side by a linear map so that the two cross-incidences hold,
add the hinge; ranks and deficiencies add. Parallel edges: contract the two
parallel edges as in KT Lemma 6.2, give them two different lines of the
pencil. Simple and 2-edge-connected: no induction, Part B applies to the
whole graph. The reason one cannot follow KT (realize a minimal subgraph, add
edges) is the K4 / 4-cycle example at `pencil.tex:765–780`, which I verified.

**Part B, main-component induction (understood at d = 3 except the last
case).** For G simple, connected, min degree ≥ 2: put the bodies at points
q_v of the plane, lift by heights z_v, take the lifted points as the
concurrency points and the joins as hinges. This is a pencil realization iff
each closed neighbourhood is coplanar, a linear condition on z; solutions
form L(q), which is the space of scenes over q of the incidence structure
"points = bodies, faces = closed neighbourhoods". Claim: for general q and
general z ∈ L(q) the rank is the deficiency rank. Tools: (i) one witness over
a picture with dim L(q) minimal suffices (semicontinuity plus a polynomial
section of the kernel); (ii) the flat configuration z = 0 has rank
6|V| − 3 − dim L(q); (iii) dim L(q) = 3 + def_2(G) generically, from the
d = 2 case of KT's theorem. So z = 0 already works when def_2 = def_3, and
otherwise the heights must recover def_2 − def_3. Strong induction on |V|
with steps: cut vertex, chain of bridges (ranks add); cycle (explicit
hexagon); open ear with k ≥ 5 interior bodies (six ear hinges span the screw
space); k = 3, 4 (compare with G minus one interior body, put it back on a
line through a neighbour's point to gain one dimension); k = 1, 2 under a
merged-deficiency hypothesis; contraction of a rigid set W by shrinking W to
a point along a curve t → 0 and taking a general member of a polynomial
family, with KT's block-triangular bound. A case analysis ("coverage",
table at `main-component.tex:3573–3618`) shows some step always applies.

Half-understood: the last row of the table (no usable chain ⇒ an additive
core exists, `thm:pencil-x0-theorem-s`). I followed its case structure but
its three key lemmas are in chapter 3 and I did not read them.

**Part C, generic conjunct (only the outline).** Separate induction on |V|
over simple nondegeneracy-feasible graphs, on "lifts" of a nondegenerate 3D
realization to dimension d. Small cases, cut edge, pendant vertex, pendant
triangle by hand; no planar-rigid set ⇒ use Part B's configuration (shown
nondegenerate by `lem:pencil-x0-planes-separate` and
`lem:pencil-x0-conjunct-three`); otherwise remove a degree-two body x with
hub neighbours inside a minimal planar-rigid set and put it back on the line
where the panels of its neighbours meet. Guess: at d = 3 this is just the
short argument in the remark at `pencil-d.tex:5983–6001`; I did not verify
the lift machinery.

**Dimension d ≥ 4.** I understood only the strategy: d − 2 heights in the
same L(q); embed d = 3 when def_3 = def_d; otherwise long chains or a core.

## 3. Where I lost the thread

1. `pencil.tex:4–8`. First sentence: "KT Theorem 5.6 in the hinge-coplanar
   model of §molecular-coplanar-multigraph". Three external objects before
   any content. I carried on by guessing.
2. `pencil.tex:49–383`, the road map. 330 lines before the first
   definition. I followed to about line 160. From "Each step of B…" (179) to
   the end I was reading words: standing hypotheses, main picture, additive
   core, usable chain, planar-rigid, coverage, flat split, pencil hub, lift,
   nondegeneracy-feasible are all used and none is defined yet. The "six
   observations" (298–383) meant nothing on first reading. After chapter 2 I
   went back and they were the best summary in the text.
3. `pencil.tex:448–666`. Two subsections announced as not used (polarity,
   cycles) sit between the definition and the first lemma that matters. I
   skimmed the proofs. A reader in a hurry will wonder why they are here.
4. `pencil.tex:806–828`, `thm:pencil-reduction`. An induction principle
   stated as a theorem about an abstract property P that is "handed" things.
   I had to read it three times to see it is content-free.
5. `pencil.tex:893–1011`. Hub, closed hub-neighbourhood, nondegenerate,
   feasible, generic, adjacent-distinct, conditioned pair in 110 lines. I
   kept the first two conjuncts and parked the third.
6. `main-component.tex:346–367`. The rank of a configuration is defined by
   the panel-hinge framework whose panel *normals* are the points p_v. I
   stopped here for some minutes: chapter 1 said p_v is the concurrency
   point and n_v the normal. The paragraph after explains it (polarity),
   but from here on "normal", "point", "plane of v", "panel of v" need
   constant re-translation.
7. `main-component.tex:1293–1324`. A formalization note about spare edge
   labels followed by a lemma about relabelling edges. Not mathematics; I
   skipped.
8. `main-component.tex:1806–1872` (rows of M(0), kernel bound). First
   place I stopped checking and took the proof on trust. The preceding prose
   overview (1670–1737) is what kept me going.
9. `main-component.tex:2635–2900` (ear data; ears with 4 and 3 interior
   bodies). I started skimming proofs here. Two-stage choice, three
   polynomial conditions, Lean identifiers in the proof text, and "the new
   edge carries the label of the deleted edge". I followed the count and the
   insertion idea, not the bookkeeping.
10. `main-component.tex:3182–3231`, `lem:pencil-insertion-two`. Could not
    follow the last paragraph of the proof (see §5).
11. `main-component.tex:3886–3952`, `thm:pencil-x0-theorem-s`. The proof
    says the conclusion is "a core in dimension three
    (§pencil-d-deficiency)" and gets every core from three lemmas of
    chapter 3. The d = 3 proof is not closed inside chapter 2.
12. `main-component.tex:3986–4500`. Nondegeneracy lemmas for a theorem
    proved 5,000 lines later. I read the K_{2,3} discussion, skimmed the
    remark 4110–4244 (announced as "which no proof uses"), read the
    statements of the rest.
13. `pencil-d.tex:292–530`. Restatements "in every dimension" of things
    just read. Skimmed.
14. `pencil-d.tex:840`. Stopped reading in order. From here I looked up
    only what the d = 3 theorem needs.
15. `pencil-d.tex:5160`. Stopped. The cut-edge lemma for lifts was the
    point at which continuing would have meant learning a second apparatus
    (lifts, Γ(G), U(G), "general lift attains") for the third conjunct,
    which I had already seen a five-line argument for at d = 3.

## 4. Terms used before or without definition

Standard in the field, but defined outside these chapters and never
recalled:

| Term | First use | Defined |
|---|---|---|
| def(G̃), G̃, D-deficiency | `pencil.tex:12` | never (external) |
| D = C(d+1, 2) | `pencil.tex:302` | `pencil.tex:1008`, in a formalization note |
| screw element, extensor, supporting extensor, link | `pencil.tex:388–433` | never |
| grade k (k = d − 1) | `pencil.tex:398` | implied at `pencil.tex:461` |
| rigid subgraph, k-dof-graph, minimal | `pencil.tex:65` | never |
| splitting off, "suppressing" a body | `pencil.tex:224` | `main-component.tex:2419` (in passing) |
| merged deficiency def(G; a, b) | `main-component.tex:16` | `main-component.tex:2946` (in passing) |
| relative screws | `main-component.tex:85` | `main-component.tex:2097` (in passing) |
| 2-edge-connected, cut edge | `pencil.tex:149` | never |
| polarity, panel-support extensor C(·,·), complement isomorphism | `pencil.tex:455` | never |

The text's own coinages:

| Term | First use | Defined |
|---|---|---|
| hinge-coplanar model / realization | `pencil.tex:5` | never (external) |
| pencil realization | `pencil.tex:6` | `pencil.tex:425` |
| conditioned pair (it has three conjuncts) | `pencil.tex:34` | `pencil.tex:993` |
| adjacent-distinct | `pencil.tex:57` | `pencil.tex:971` |
| nondegeneracy-feasible | `pencil.tex:58` | `pencil.tex:919` |
| generic conjunct / generic realization | `pencil.tex:72` | `pencil.tex:953` ("generic" explicitly not in the usual sense) |
| lifting space L(q), picture, heights | `pencil.tex:83` | `main-component.tex:248` |
| standing hypotheses | `pencil.tex:168` | there, inline; formally `main-component.tex:1474` |
| "attains", "the general configuration attains", target | `pencil.tex:179` (as "the claim") | `main-component.tex:33–54, 346` |
| planar-rigid, planar deficiency, additive core, core | `pencil.tex:186–190` | there, inline; `main-component.tex:57–70` |
| chain; usable chain | `pencil.tex:192`; `main-component.tex:2930` | `main-component.tex:3714`; `3813` |
| structural coverage | `pencil.tex:193` | `main-component.tex:77` |
| main picture, main component | `pencil.tex:210` | `main-component.tex:607` |
| sparse (means: 2G is (3,4)-sparse) | `pencil.tex:235` | there; `main-component.tex:3324` |
| pencil hub | `pencil.tex:260` | `pencil.tex:910` |
| flat split | `pencil.tex:316` | `pencil-d.tex:1189` |
| admissible picture | `pencil.tex:310` | `main-component.tex:228` |
| lift (of a realization) | `pencil.tex:250` | `pencil-d.tex:4728` (not read) |
| value, singleton value s_D, tight | `main-component.tex:71` | `main-component.tex:3309–3334` |
| ear data, base data | `main-component.tex:2451` | `main-component.tex:2642` |
| "pins" (in formalization notes) | `pencil.tex:925` | never |

Symbol collisions that cost me time: q_v is a point of K⁴ in chapter 1 and
of K² in chapter 2; ρ is a space of relative screws and also a linear map
(admitted at `main-component.tex:94`); σ is an index set, a flat coordinate,
a scalar (3216) and a map (`pencil-d.tex:326`); D is a dimension, a
polynomial (582) and a linear map (3057); W is a set of bodies and a span of
screws (2426); P is a partition, a polynomial, and in P_q a framework; k is
the grade and the number of interior bodies; h is an affine function and a
contragredient.

## 5. Steps I could not reconstruct

1. Every rank-addition lemma is external: `lem:block-rank-ear`,
   `lem:block-rank-cut`, `lem:block-rank-cut-vertex`,
   `lem:block-rank-contract`, `lem:block-rank-two-cut`. The ear formula is
   at least stated and motivated (`main-component.tex:2093–2112`); the
   contraction bound is only named "KT eq. (6.3)".
2. Deficiency lemmas used as black boxes: `lem:deficiency-ear`,
   `lem:splitoff-deficiency-reuse`, `lem:splitoff-deficiency-merged`,
   `lem:deficiency-ear-merge`, `lem:pencil-contraction-deficiency` (its
   "proof" at `pencil.tex:883–888` describes other proofs),
   `lem:separated-partition-value`, `lem:deficiency-zero-connected`. I could
   rederive the ear bound k − 5; not the others quickly.
3. `thm:theorem-55-6-rows` at d = 2 over an arbitrary infinite field
   (`main-component.tex:1231–1244`). The whole proof rests on it. I do not
   know whether KT's proof covers d = 2 and fields other than ℝ, and the text
   asserts both without saying where that is established.
4. `main-component.tex:829–831`: "A direct computation, in exact
   arithmetic, gives the fold the rank 30." Nothing to check.
5. `lem:pencil-chain-span-certificates` (2248): "a maximal minor equal to
   ±1" in each of four cases, not exhibited.
6. `lem:pencil-insertion-two`, last paragraph (3224–3230): "and of
   p_a ∨ u_0 for the same curve with the two planes exchanged". The
   construction (x_1 = y + tu in π_a, x_2 on the line y p_b) is not symmetric
   in a and b as written, and I could not see what the exchanged curve is.
7. `thm:pencil-x0-theorem-s`: the lemmas `lem:pencil-d-maximal-rigid-core`,
   `lem:pencil-d-chain-core`, `lem:pencil-d-core-positive-deficiency`. This
   is the one case the road map says has no counterpart in KT, and it is the
   one I cannot vouch for.
8. `lem:pencil-contract-degenerate-rank` (1903): proof is three citations.
9. An inconsistency I could not resolve: `pencil.tex:543–544` says the
   proof of the theorem does not use the self-duality lemma, but
   `pencil-d.tex:262–264` uses `lem:pencil-self-dual` to prove
   `lem:pencil-d-rank-agrees-three`, which the proof of the theorem cites at
   `pencil.tex:1068`.

## 6. What helped

- The K4 / 4-cycle computation (`pencil.tex:765–780`). It is the reason the
  proof has the shape it has, and it is checkable in two minutes.
- The two-body, two-edge example (rank 5 versus 6), which explains why
  distinctness is not in the definition.
- `main-component.tex:164–181`: the lifting idea in one paragraph.
- The identification with scene analysis and with Jackson–Jordán
  pin-collinear frameworks. For me this was the moment the construction
  stopped looking ad hoc.
- The theta-graph example with the "fold" (`main-component.tex:792–846`).
- "The heights recover a gap" (`pencil.tex:300–307`), once I could read it.
- The three-part scheme picture / height / count
  (`main-component.tex:1415–1456`) and the fact that every later subsection
  says how it varies the scheme.
- The prose overview of the contraction step (1670–1737).
- The table of cases (3573–3618).
- The K_{2,3} discussion (4039–4108): why Part C must be separate.
- Systematic comparison with KT's cases; even without knowing KT's proof it
  told me which parts are inherited.
- `pencil-d.tex:3791–3811`: "the dimension enters in three places".
- The remark at `pencil-d.tex:5983–6001`, which is the d = 3 proof of the
  third conjunct in a dozen lines.

## 7. What I would ask the authors

1. Can you state the theorem once, in one self-contained paragraph, with the
   deficiency written out, in the form a panel-hinge person would quote? Is
   the polar reading in §1 above correct?
2. Why should I care about hinges both coplanar and concurrent? Is there a
   class of molecules or mechanisms, or is this a stepping stone to
   something else?
3. Where is KT Theorem 5.6 at d = 2 over an arbitrary infinite field
   proved? Is that the Jackson–Jordán theorem reproved, or a by-product of
   KT's induction?
4. Is there a self-contained path through the d = 3 proof? At present the
   flat rank, the last coverage case, all of Part A and all of Part C are in
   the every-dimension chapter.
5. In the d = 3 coverage, how often does the last row (no usable chain,
   additive core that is not planar-rigid) occur? One example is named
   (theta graph 1, 3, 3) but not worked.
6. Is the third conjunct needed for anything? It consumes about a third of
   the text. What goes wrong downstream with only adjacent-distinct?
7. Is "nondegeneracy-feasible" characterized combinatorially? Two necessary
   conditions are given (`lem:pencil-feasible-hub-conditions`); are they
   sufficient?
8. What do "spanning", "ambient body set", "edge labels" and "pins" mean
   for the mathematics? If nothing, can they leave the statements?
9. What is the exchanged curve in `lem:pencil-insertion-two`?
10. Is self-duality used in the proof or not (§5 item 9)?

## 8. Overall

A rigidity theorist gets through chapter 1 and the first 2,400 lines of
chapter 2 with real profit: the lifting idea, the scene-analysis dictionary,
the flat rank, the dimension of L(q), and the first steps are clear,
correct as far as I could check, and well attributed. Sentence-level writing
is plain and exact. After that the same reader will skim the ear steps, take
the coverage on trust, and not read chapter 3 beyond its reduction section.
I do not think a reader in my position reaches the end, and I do not think
they can certify the d = 3 theorem from what they read, because its proof is
not contained in any contiguous part of the text.

The changes that would help most:

1. **State the theorem and its prerequisites up front, self-contained.**
   One page: G̃ and the deficiency with the formula, D, what a
   hinge-coplanar realization is, the pencil condition, the rank, and the
   theorem in both forms (points distinct / panels distinct). Drop
   "spanning" and "ambient body set" from it.
2. **Cut the road map to one page and move the rest.** Keep the three parts
   and the dependency paragraph before the definitions. Put the comparison
   with KT, the "six observations" and the coverage description after
   chapter 2's setup, where their vocabulary exists.
3. **Give d = 3 a closed proof.** Either prove the flat rank, the core
   lemmas, the reduction and the third conjunct at d = 3 in place, or say at
   the start exactly which numbered results of the every-dimension chapter a
   d = 3 reader must read, in order.
4. **Fix one convention for point versus normal and one symbol per object.**
   The change from (n_v, q_v) in chapter 1 to "panel normals are the points
   p_v" in chapter 2 to (b_v, Π_v) in chapter 3 is the largest single source
   of friction. Resolve the collisions listed in §4.
5. **Take the formalization out of the mathematical line.** About seventy
   formalization notes, Lean identifiers inside proofs, a lemma about
   relabelling edges, "carries the label of the deleted edge" in theorem
   statements, definitions followed by proofs. Each is small; together they
   make the reader distrust which sentences are mathematics. An appendix or
   margin would do. In the same spirit, move the material declared unused
   (polarity and cycles in chapter 1, the closed ear, the flatness remark)
   out of the path.
