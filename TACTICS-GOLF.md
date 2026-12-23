# Tactics — golf reference

This file is the project's **golfing reference**: proof patterns we
use repeatedly and the "always do X" rules that turn verbose
first-draft proofs into idiomatic ones. Read this when reviewing,
shrinking, or polishing a proof — at the `simplify` skill / cleanup
pass time, **not** during first-draft writing.

For **rescue / build-failure recovery** (when a `lake build` fails
with a mysterious Lean error), see `TACTICS-QUIRKS.md` instead — it's
symptom-indexed and lighter.

> **Friction vs. idiom.** This file holds *general* lessons — rules
> that apply across the project. One-shot frictions (a specific
> missing lemma, a specific bug) live in `notes/FRICTION.md`. Don't
> mix them: a "use X instead of Y" rule belongs here; a "I needed
> lemma Z and mirrored it" entry belongs in FRICTION.

## Sections

1. **`grind` workflow** — when to reach for `grind`, how to feed it
   hints, how to debug it when it fails.
2. **`Set.ncard` and the `toFinite_tac` autoparam** — never stage
   `.Finite` witnesses by hand.
3. **Mirror-first rule** — if you needed a lemma upstream-eligible,
   mirror it before landing the proof; search mathlib (and, for walk
   surgery, the vendored `Matroid` package) before hand-rolling.
4. **`refine ⟨?_, ?_⟩` for our `def`s** — `IsLaman`, `IsTight`,
   `IsSparse`, `IsKDof`, `IsMinimalKDof`, `edgesIn` are non-reducible;
   expose their structure manually (also blocks `linarith`).
5. **Lifting Subtype-Sym2 equalities** — prefer `congrArg (Sym2.map
   Subtype.val)` over `rw [Subtype.mk.injEq]; subst`.
6. **`fun_prop` for continuity / differentiability** — replace explicit
   `Continuous.add` / `Continuous.comp` chains with `by fun_prop` and tag
   project helpers `@[fun_prop]` so they participate in the search.
7. **Lean LSP MCP** — when to use `lean_*` tools vs. the `Read` + `lake
   build` workflow, the local-first search order, and known-broken
   external services.
8. **`linear_combination` with rational coefficients** — pass
   `(norm := (field_simp; ring))` when the combination's scaling factor
   is a rational function (`a/(s-1)`) of an in-scope free variable; the
   default `ring` post-check fails on such denominators.
9. **Bake let-bound predicate shapes into helper signatures** — when
   factoring a cross-`.induct`-case helper that consults a `let`-bound
   predicate `P`, bake `P`'s specific lambda directly into the helper's
   parameter type instead of taking `P` abstract + an `hP_def` equation.
   The `.induct` case-binder defeq-reduces, so unification fires without
   any explicit equation argument.
10. **Collapsing indicator sums** — factor a constant out with
    `← Finset.mul_sum` before `Finset.sum_ite_eq'`; the collapse fires
    only when the `if` is the whole summand.
11. **Strong induction on a derived measure** —
    `induction hN : m G using Nat.strong_induction_on generalizing G`;
    `generalizing` is mandatory, the IH threads the measure-equation
    first (`IH _ hlt G' rfl …`), and don't `subst hN`.
12. **Iterating `+1` around a cyclic `Fin m`** — to propagate a
    consecutive-equality `f i = f (i+1)` to a global one, induct over
    `Fin.ofNat m j` on `ℕ` (not `(j : Fin m)` ascription, not
    `Fin.induction`); `Fin.ofNat_val_eq_self` returns to `i`. To carve a
    **sub-arc** of a `Fin m` cycle out as a cycle on `Fin (a+1)`, bridge the
    two moduli with `Fin.castLE` — only the two boundary index identities
    need proof.
13. **State a ℕ count `a − b + c` as `a + c − b`** — subtraction
    last, so the single truncating `−` lands on a provably-large-enough
    quantity (otherwise the statement is off-by-one at a boundary and
    `omega` can't prove it).
14. **"Polynomial with coefficients in a subring `R₀ ⊆ S`"** — carry as
    `(map (algebraMap R₀ S)).range` membership, not `coeffs ⊆ range`;
    the subring chains through every ring operation.
15. **LI family of `finrank`-many vectors spans `⊤`** — `LinearIndependent`
    + `Fintype.card ι = finrank` ⟹ `span (range v) = ⊤`, via
    `basisOfLinearIndependentOfCardEqFinrank` + `coe_…` + `Basis.span_eq`.
16. **`(∑ i, f i).comp g` — go pointwise** — no `LinearMap.sum_comp` exists and
    `map_sum` won't fire on `· ∘ₗ g`; discharge a `∘ₗ`-outside-`Finset.sum`
    identity with `LinearMap.ext` + `LinearMap.congr_fun` + `LinearMap.sum_apply`.
17. **`nlinarith` over huge atoms — feed `linarith` the one product** — when a goal is
    linear except for one product of two atoms (`D * (n−1)`) and the atoms are large
    structured terms (`finrank (span …)`), supply that product as a `have` and call
    `linarith [it]`; `nlinarith` blind-squares all hypothesis pairs and its
    `linearFormsAndMaxVar` pays a quadratic cost over the huge atoms. Profile first.
18. **Distinct `k`-subsets of an LI family give LI exterior-power elements** — for the LI of
    two grade-`k` extensors built from overlapping `Fin k`-tuples, restrict
    `exteriorPower.ιMulti_family_linearIndependent_field` to the wanted subsets via `.comp`;
    don't hand-roll a left-multiplication argument (it doesn't generalize off `k = 2`).
19. **Re-orienting a proportionality `c • x = y` into `c⁻¹ • y = x`** — use the
    equation-level `inv_smul_eq_iff₀ hcne` on the goal, not `rw [← hc, smul_smul, …]`;
    the nested-`•` `rw` chain fails to find its pattern on `⋀`-subtype elements (and
    `module` mis-atomizes the term).
20. **An explicit small graph by iterated star `0`-extensions** — build it as
    `⊥ ⊔ star₁ ⊔ … ⊔ starₙ`, each star attaching one fresh vertex, and carry the property with a
    step lemma and an isolation-propagation lemma instead of case-bashing one `fromEdgeSet`
    literal; write the edge literal in the orientation the construction produces (`Sym2.mk`'s
    two orders are only propositionally equal).
21. **`simp_all` in a big-hypothesis proof is a heartbeat multiplier** — it re-simplifies every
    hypothesis, so its cost scales with the context: simplify only the goal (`simp only
    [Fin.forall_fin_two, …]`, then `exact`), or extract a context-free `have` to a top-level
    lemma.
22. **Transport a span membership along a `LinearEquiv` by its linear combination** — not by
    `Submodule.map_span`, whose `⇑↑g` coercion does not meet `Set.range_comp`'s `⇑g`: take the
    coefficients from `Submodule.mem_span_range_iff_exists_fun`, then `map_sum`/`map_smul`. For
    `span (f '' s)` with an unbundled `f`, rewrite `f` to the bundled form with `Set.image_congr'`
    first.
23. **A GL automorphism sending one independent pair to another** — compose two frame maps,
    `exists_linearEquiv_basisFun_pair` twice (`g₁.symm.trans g₂`), rather than hand-rolling
    `Basis.span` and `Basis.equiv`.
24. **A conjunction both destructured and passed whole** — take its conjuncts by projection
    (`hWF.1`, `hWF.2.2.1`): `obtain` clears the hypothesis, and a later call that needs it whole
    fails with *"unknown identifier"*.
25. **"Injective near `q₀`, with a polynomial inverse" — left-multiply by a left inverse at
    `q₀`** — for a matrix of polynomials whose specialization at `q₀` is injective, don't hunt
    for a nonzero maximal minor: a constant left inverse `H` at `q₀` makes `H · A(q)` square with
    `det = 1` at `q₀`, and its adjugate is the polynomial inverse off `det = 0`.
26. **`push_neg` is deprecated — use `push Not`.** The tactic is now a thin wrapper over a
    generic `push <head>` combinator; `push_neg at h` still compiles but rides a deprecation
    warning into the build.
27. **A `change` that only unfolds a `set`/`let`-bound local or a plain `def`** — write
    `simp only [F]` / `rw [Def]` with the bare name instead; keep the `change` only for a bundled
    morphism's structure literal (coe-defeq).
28. **A set equality consumed only by `.mono` — prove the one inclusion.** When `s = t` only
    transports a fact antitone in the set (`LinearIndepOn`, finiteness), prove `s ⊆ t` and close
    with `.mono`; the reverse inclusion is dead weight.
29. **A nonzero polynomial from a nonzero value — `ne_zero_of_map`.** From `hP : eval q P ≠ 0`,
    `ne_zero_of_map hP : P ≠ 0`; the lambda `fun h => hP (by rw [h, map_zero])` does not elaborate
    as an argument whose type is not yet fixed (`mul_ne_zero`'s).
30. **Match the list recursor to which end the fold's base case sits on** — a `List.foldr`
    anchored at the *tail* inducts with `cons` + `generalizing`; a `List.foldl` anchored at *index
    0* inducts with `List.reverseRec`, peeling the **last** element, and does **not** generalize
    the chain family.

---

## 1. `grind` workflow

Most closing tactics here are `grind`. This section is the practical
reference: when to reach for it, how to feed it hints, how to debug it
when it fails, and the iteration loop we use to land proofs.

For the full reference see the Lean manual, chapter
*The `grind` tactic*. This document is the project-specific subset
plus tricks we've actually used.

### TL;DR workflow

Replace any closing `omega` / `simp` / `linarith` with `grind` first.
If it works, you're done. If it doesn't:

1. Stage facts as `have` lines so they sit on `grind`'s "whiteboard."
2. If `grind` still fails, switch to `grind?` and inspect:
   - **The suggestion line** — `grind?` prints a `grind only [...]`
     call with exactly the lemmas it actually used.
   - **The diagnostics** — when `grind` fails it dumps the whiteboard:
     known equalities, the cutsat assignment, the E-matching theorems
     it considered. Read this to see *what `grind` thinks is true*.
3. Once `grind` succeeds with hints, run `grind?` once and replace it
   with the suggested `grind only [...]` form. That's the final shape.

`grind only` is preferred over `grind` for landed proofs: it pins the
exact lemma set, doesn't drift if mathlib re-tags `@[grind]` lemmas,
and runs faster.

### Invocation forms

| Call | Effect |
|---|---|
| `grind` | Use ambient `@[grind]`-annotated library + heuristics. Default for exploration. |
| `grind [foo, bar]` | Same, plus `foo`, `bar` as one-shot hints. |
| `grind only` | Use *only* what's listed (and a small core). More deterministic. |
| `grind only [foo, bar]` | The form `grind?` recommends; what we land on. |
| `grind?` | Run, then print a `grind only [...]` suggestion. The iteration tool. |

The hint list accepts prefix tags `=`, `←`, `→`, `_=_`, `!`. These tell
`grind` how to use that particular lemma — `=` for left-to-right
rewrite, `←` for backwards reasoning, etc. (see "Annotations" below).
You don't normally write these yourself; copy them verbatim from the
`grind?` suggestion.

### How `grind` works (one paragraph)

`grind` maintains a "whiteboard" of known facts. Cooperating engines
read from and add to it: congruence closure (equality propagation),
constraint propagation, E-matching (instantiates `@[grind]`-annotated
quantified lemmas when patterns match), guided case analysis,
and theory solvers — `cutsat` for linear integer arithmetic and a
commutative ring solver. It always proves goals by deriving a
contradiction; conclusion and premises are treated symmetrically.

What this buys us beyond `omega`:
- Equational reasoning across multiple terms (congruence closure).
- Library lemmas fire automatically once their pattern matches a term
  on the whiteboard (E-matching).
- Mixed arithmetic + equational goals close in one step.

What it *doesn't* do:
- It does **not** unfold non-`abbrev` definitions. See § 4.
- It does **not** automatically apply `@[simp]` lemmas. They need a
  separate `@[grind =]` annotation — **but we don't add `@[grind]`
  annotations project-wide, and this is a *measured* decision, not a
  style preference** (Phase 36, v4.30.0-rc2). Our landed idiom is `grind
  only`, and **`grind only` ignores ambient `@[grind]`/`@[grind =]`
  attributes** — so a global tag on a project `def` or lemma is a *no-op*
  for every `grind only` proof (it would only ever affect the handful of
  bare-`grind` sites, at the cost of the whole-downstream E-matching
  change). Pass the def/lemma as an explicit hint instead — `grind only
  [Def]`, `grind only [lemma]`. (See § 4 for the `grind only [DefName]`
  unfold idiom; `notes/Phase36.md` *Recon verdicts A* for the probes.)
- It is **not** for goals with combinatorially explosive case-split
  structure (large pigeonhole, N-queens, SAT-like). Different tools
  exist for those (`bv_decide`, etc.).

### Reading a `grind` failure

When `grind` can't close, it prints its whiteboard. Two sections matter:

```
[cutsat] Assignment satisfying linear constraints
  [assign] Fintype.card (Fin 2) := 5
  [assign] s.card := 2
```

This shows the *integer assignment* `cutsat` found that satisfies all
the constraints `grind` knew about. If something obviously wrong is
assigned a "free" value (e.g. `Fintype.card (Fin 2) := 5`), `grind`
didn't have the fact pinning it. Add the missing lemma as a hint
(`Fintype.card_fin`, in this case).

```
[ematch] E-matching patterns
  [thm] Nat.card_eq_fintype_card: [Nat.card #1]
  [thm] Sym2.rel_iff': [Sym2.Rel #2 #1 #0]
```

Theorems whose patterns `grind` considered. If a lemma you think
should fire doesn't appear here, its pattern didn't match (often
because of a hidden coercion, or the relevant term hasn't reached the
whiteboard yet — try a `have` to surface it).

### Annotations (reference)

We don't add these attributes project-wide (see § 1 — `grind only`
ignores them, so they're a no-op for our proofs; we pass lemmas as
hints), but you'll see them in `grind?` output and may need them in
upstream PRs.

| Attribute | Pattern from | Meaning |
|---|---|---|
| `@[grind =]` | LHS | Rewrite LHS → RHS when LHS appears. Use for simp-style lemmas. |
| `@[grind _=_]` | both sides | Bidirectional rewriting. |
| `@[grind ←]` | conclusion | Try the lemma when its conclusion matches a goal. |
| `@[grind →]` | hypotheses | Fire when the hypotheses match the whiteboard. |
| `@[grind]` | (default) | Heuristic combination of above. |
| `@[grind <=]` | conclusion, then hypotheses | Multi-pattern; conclusion-first. |

Custom patterns:
```lean
grind_pattern foo => pat₁, pat₂ where guard cond, x =/= y
```
Fires `foo` only when both `pat₁` and `pat₂` match simultaneously.

### Tricks we've found useful

**Stage facts on the whiteboard with `have`.** If a closing `grind`
fails, lifting an intermediate fact to a `have` line (even with a
trivial proof) often makes it succeed. Example from
`IsTight.not_isSparse_of_lt`:

```lean
fun hH => by
  have := hG.edgeSet_ncard
  have := hH.edgeSet_ncard_add_le (by grind only)
  have := Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr h) (Set.toFinite H.edgeSet)
  grind only
```

The three `have` lines surface facts grind couldn't synthesize on its
own (a strict subset relation, an arithmetic precondition). Once they
are on the whiteboard, the closing `grind only` finishes by linear
arithmetic alone.

**Use `(by grind)` in argument positions.** When applying a lemma like
`hH.foo (precondition)`, write `hH.foo (by grind)` rather than
`have h := …; hH.foo h`. Saves a line.

**Inject finite-cardinality facts directly.** `grind` will not derive
`Fintype.card (Fin 2) = 2` on its own. Pass `Fintype.card_fin`,
`Nat.card_fin`, or `Nat.card_eq_fintype_card` as hints whenever the
goal involves cardinalities of concrete finite types. The `[cutsat]`
diagnostic will tell you when it's missing — it'll assign a wrong
value to the cardinality.

**`grind` doesn't always pick up coercions.** A goal with `↑s` where
`s : Finset V` may need `Finset.coe_univ` (or whichever coercion lemma
applies) as an explicit hint. The `grind?` suggestion will show a `!`
prefix on lemmas it found via this kind of pattern matching.

**When in doubt, run `grind?` and copy the answer.** It is, by
construction, the minimal hint set that works for the current proof.
The `=`/`←`/`→`/`!` prefixes in the suggestion are syntactically valid
in `grind only` calls — paste verbatim.

**Default `simp` before `grind` can subsume `change` + multi-`rw` staging.**
If you find yourself writing `change ... ; rw [lemma_A] ; simp only [B, C]
; split_ifs <;> grind` to shape a goal into `grind`-ready form, try
collapsing the prologue to `simp [lemma_A]` (default simp set, not
`simp only`, and with just the lemma that's not in `@[simp]`). The
default set tends to absorb the wrapper / coercion boilerplate that
`change` was unfolding by hand, and `grind` itself does the `split_ifs`
work. `elemSkewMap_ofLp_inr_apply` in `TrivialMotions.lean` went from
6 tactic lines to 1 this way:

```lean
-- Was: change ... ; rw [elemSkewMap_apply] ; simp only [PiLp.ofLp_single,
--      Pi.single_apply] ; rcases ... <;> split_ifs <;> grind
rcases eq_or_ne i a with rfl | hia <;> simp [elemSkewMap_apply] <;> grind
```

**Keep `omega` in the back pocket.** For goals that are pure linear
integer arithmetic with no equational reasoning to do (and where you
don't need any lemma hints), `omega` is faster and more readable. We
default to `grind` because most of our goals mix arithmetic with
equational steps, but `omega` is the right call for purely arithmetic
ones.

> Three more `omega`/`grind`/`nlinarith` quirks that show up at
> first-draft time (set-aliased atoms, commutativity/distributivity,
> ℕ-quadratic bounds) live in `TACTICS-QUIRKS.md` §§ 1–3, where
> they're indexed by symptom for mid-proof lookup.

### Examples in this directory

Search the `.lean` files for `grind only` to see worked instances. The
ones worth reading first:

- `Sparsity.lean` — `IsSparse.edgeSet_ncard_add_le` exemplifies the
  "stage `Finset.univ` instantiation, then close with `grind only`"
  pattern.
- `Sparsity.lean` — `IsTight.not_isSparse_of_lt` shows the
  multi-`have` whiteboard-staging idiom.
- `Laman.lean` — the `K₂` example shows `grind only [Fintype.card_fin]`
  closing a concrete cardinality computation.
- `Henneberg.lean` — the `typeI_isLaman` / `typeII_isLaman` tightness
  branches close in one `grind only` line each (one rewrite lemma +
  one cardinality identity + one Laman fact). The typeII version
  shows that `grind` can pull in `Set.ncard_diff_singleton_of_mem`
  via E-matching from a local `s(a, b) ∈ G.edgeSet` hypothesis,
  saving an explicit `Set.ncard_ne_zero_of_mem` staging line.

### Where `grind` doesn't help

For symmetry with the above: it is also useful to know what `grind`
*won't* close, so you don't waste a cycle trying.

- **Disjointness on Sym2 patterns.** Goals like
  `Disjoint (Sym2.map some '' …) ({s(none, some a), s(none, some b)} : Set _)`
  bottom out in a case-split on the pair structure that `grind` does
  not perform. Use `rw [Set.disjoint_left]; rintro e he hpair; rcases
  hpair <;> simp at he`.
- **Pure linear arithmetic with staged `have`s.** When the closing
  step is just chaining the staged facts via `+` / `≤`, `omega` is
  faster and the proof is more readable. Reserve `grind` for goals
  that mix arithmetic with a rewrite or with E-matching against a
  library lemma.

---

## 2. `Set.ncard` and the `toFinite_tac` autoparam

**Rule of thumb:** never stage `.Finite` witnesses by hand for a
`Set.ncard_*` call. The autoparam already finds them.

Almost every cardinality lemma in `Mathlib.Data.Set.Card` takes its
finiteness premise as an *autoparam*:

```lean
theorem ncard_union_eq (h : Disjoint s t)
    (hs : s.Finite := by toFinite_tac)
    (ht : t.Finite := by toFinite_tac) : …
theorem ncard_le_ncard (hst : s ⊆ t)
    (ht : t.Finite := by toFinite_tac) : …
theorem ncard_eq_zero
    (hs : s.Finite := by toFinite_tac) : …
theorem ncard_pos
    (hs : s.Finite := by toFinite_tac) : …
theorem ncard_ne_zero_of_mem (h : a ∈ s)
    (hs : s.Finite := by toFinite_tac) : …
theorem ncard_diff_singleton_of_mem (h : a ∈ s)
    (hs : s.Finite := by toFinite_tac) : …
```

`toFinite_tac` calls `Set.toFinite`, which finds the witness from the
ambient `[Finite V]` instance. So under `[Finite V]`, every `Set` of
elements drawn from `V` (or `Sym2 V`, `Sym2 (Option V)`, etc.) is
visible as finite without preamble.

### Anti-pattern (don't do this)

```lean
have hG_fin : G.edgeSet.Finite := G.edgeSet.toFinite
have hImg_fin : (Sym2.map some '' G.edgeSet).Finite := hG_fin.image _
have hPair_fin : ({s(none, some a), s(none, some b)} : Set _).Finite :=
  Set.toFinite _
…
rw […, Set.ncard_union_eq hDisj hImg_fin hPair_fin, …]
```

Three `have` lines that the autoparam would have produced for free.
Earlier versions of `typeI_edgeSet_ncard` and `typeII_edgeSet_ncard`
each had ~9 lines of this preamble; deleting it dropped the proofs to
9 and 12 lines respectively.

### Pattern (do this)

```lean
rw […, Set.ncard_union_eq hDisj, …]
```

That's it. The autoparam fires on each missing finiteness argument.

### The one trap: `.mpr` on iff lemmas

Autoparams need to be at the call site to fire. When you grab `.mpr`
off an iff lemma, the autoparam doesn't get a chance:

```lean
-- Doesn't compile: `Set.ncard_pos` still wants its hs argument first.
have : 0 < s.ncard := Set.ncard_pos.mpr ⟨_, hmem⟩
```

Two fixes:
- Pass the witness manually:
  `(Set.ncard_pos s.toFinite).mpr ⟨_, hmem⟩`.
- Or rephrase: `Set.ncard_ne_zero_of_mem hmem` is single-argument and
  the autoparam fires. Often what you actually wanted (omega doesn't
  care about `0 <` vs `≠ 0`).

### Why this matters

The pattern `.Finite` witnesses → `Set.ncard_*` arguments was the
single biggest line-saver in the Phase 3 cleanup pass: ~14 lines
deleted across `Henneberg.lean`, with no logic touched. If you find
yourself writing `have hX_fin : X.Finite := …`, stop and check whether
the consumer has an autoparam.

### `Fintype.card s = s.ncard` in one step — don't chain two bridges

`Set.ncard_eq_toFinset_card'` then `Set.toFinset_card` (or
`Nat.card_eq_fintype_card` then `Nat.card_coe_set_eq`) is a two-lemma
chain for exactly the fact mathlib already states directly:
`Set.fintypeCard_eq_ncard [Fintype s] : Fintype.card s = s.ncard`
(`@[simp]`, `Mathlib.Data.Set.Card`). Reach for it (or its `.symm`)
first; `simpa using h` also fires since it's tagged `@[simp]`. Cost:
40-cleanup B5 found four two-step chains doing exactly this
(`Lifted/LiftingPlanes.lean`, `Pencil/Motive.lean`, `Pencil/Witness.lean`).

### A `Set` of a polynomial's roots — use `Polynomial.finite_setOfPred_isRoot`, not `.roots.toFinset`

`(P.roots.toFinset.finite_toSet).subset …` is `Finset`-land laundering
to state a `Set.Finite` fact about a root set. Mathlib already has the
`Set`-native form: `Polynomial.finite_setOfPred_isRoot (hp : p ≠ 0) :
Set.Finite {x | p.IsRoot x}`. Swapping in the direct lemma also drops
the `Multiset.mem_toFinset` / `Polynomial.mem_roots hp` unfold pair
from the membership step — `Set.mem_ofPred_eq` (or nothing at all)
is enough once the target is stated over `{x | p.IsRoot x}` instead of
`↑p.roots.toFinset`. Two sites, same shape, in 40-cleanup B5
(`Lifted/LiftingSpaceDimension.lean` and a file since deleted; Phase 43c deleted both sites).

---

## 3. Mirror-first rule

If a proof would benefit from a lemma that morally belongs upstream
(`SimpleGraph`, `Set.ncard`, `Finset`, `Sym2`, etc., not specific to
rigidity), put it under `Mathlib/<exact mathlib path>` in the same
commit and refactor the proof to call it. Don't inline a
hand-rolled version in a project file — that loses the upstream-able
artifact.

Concretely:
- The Lean namespace stays the upstream one (`Set`, `SimpleGraph`,
  `Sym2`, etc.). The mirror file imports the upstream module and adds
  alongside it.
- File path mirrors the upstream path exactly: a future PR is then
  copy-paste.
- The directory `CombinatorialRigidity/Mathlib/` is created
  lazily; don't pre-populate.
- Each mirrored lemma also gets a `[mirrored]` entry in
  `notes/FRICTION.md` with its mirror-file path.

See `DESIGN.md` "Mirror directory" for the full mechanics.

Why we go to this trouble: the resolved entries in
`notes/FRICTION.md` are the running list of "lemmas the project found
mathlib should have." They mature into upstream PRs. Inlining a
hand-rolled version skips that pipeline.

### Search mathlib before mirroring

Before reaching for a mirror, sweep `lean_loogle` (type pattern) or
`lean_leanfinder` (concept). The "mirror it ourselves" instinct
bloats the project surface, and mathlib's API is denser than it
looks. Cases where a planned mirror dissolved into a one-line
upstream find:

- `linearIndependent_pair_of_det_ne_zero` (dim-2 LI from determinant
  ≠ 0) → mathlib already ships
  `Matrix.linearIndependent_rows_of_det_ne_zero` (d-general).
- A bridge `Module.Dual ℝ M →ₗ[ℝ] (M → ℝ)` → mathlib ships
  `LinearMap.ltoFun R M N A`, instantiate with `R = N = A = ℝ`.
  `lean_loogle` against `(_ →ₗ[_] _) →ₗ[_] (_ → _)` returned it on
  the first try.
- An `{x : Fin 3 // x ≠ 0} ≃ Fin 2` reindex → mathlib ships
  `finSuccAboveEquiv` (`Mathlib.Logic.Equiv.Fin.Basic`).
- `LinearMap.ext_on` already packages "linear maps agree on a
  spanning set → equal", saving the explicit `LinearMap.ext fun x =>
  …; …; LinearMap.eqOn_span` block.
- "Vector `u` orthogonal to a spanning set is zero" → don't
  hand-roll `Submodule.span_induction` on the orthogonal complement;
  `Submodule.isOrtho_span` says `span 𝕜 s ⟂ span 𝕜 t ↔ ∀ u ∈ s, ∀ v
  ∈ t, ⟪u, v⟫ = 0` directly. Combined with `isOrtho_top_left` (`⊤ ⟂
  V ↔ V = ⊥`) and `span_singleton_eq_bot`, "orthogonal to a
  size-`finrank` LI family ⇒ zero" closes in ~10 lines instead of
  20+ (cf. `eq_zero_of_orthogonal_dim_two` in
  `HennebergRigidity.lean`).
- "`2 ≤ s.card` from two distinct witnesses `u ≠ v ∈ s`" → don't
  build `({u, v} : Finset _).card = 2` by hand, then `card_le_card`
  with a `Finset.mem_insert` case-split for `{u, v} ⊆ s`. Mathlib
  ships `Finset.one_lt_card : 1 < s.card ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b`
  directly, so the entire ~10-line block collapses to
  `Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩`. The Phase 9 pebble
  game shipped two copies of the hand-rolled form in
  `PebbleGame/Correctness.lean`
  (`independent_brings_pebble_simpleGraph_form`
  and case-5 of `tryAddEdgeWith_eq_none_imp_exists_witness`),
  collapsed in Phase 9-cleanup C2; the `.mp` direction was already
  in use at `SparsityIComponents.lean:112, 184`.

Rule of thumb: search by *type pattern of what you need*, not by
your guess of what mathlib calls it — names drift, types don't.

### …and search the vendored `Matroid` package before transcribing a template

The same instinct bites one level down, where the "upstream" is the
vendored `apnelson1/Matroid` walk API rather than mathlib. A walk-surgery
proof is normally written line-by-line against an existing template in the
tree — and a template can be **older than the package API it stands on**, so
transcribing its hand-rolled steps re-derives lemmas the package now ships.
Phase 39's M1 (`ForestSurgery/MaximalChain.lean`, deleted by `40-simplify` task 10i,
`1e7d78a9`) copied three such steps from the Phase-23 `chainWalk_trichotomy`:

- the induction cap `|V(P)| = P.length + 1` — `Graph.IsPath.ncard_vertexSet`
  and `Graph.IsPath.length_le_encard` state it outright (the hand-rolled
  form was `Set.ncard_def` + `WList.encard_vxSet_of_nodup` + `simp`);
- the closing walk's `C.tail.vertex.Nodup` obligation of
  `Graph.IsWalk.isCyclicWalk_of_closed_nodup` — `Graph.IsPath.concat_isCyclicWalk`
  produces the whole `IsCyclicWalk (P.concat e P.first)` from `hP`, the
  closing `G.IsLink e P.last P.first` and `e ∉ P.edge`;
- unfolding `WList.IsClosed` by hand — `WList.concat_isClosed_iff`.

Grep `.lake/packages/Matroid/Matroid/Graph/Walk/{Path,Cycle}.lean` and
`Graph/WList/` for the **result** you want (`IsPath.`, `IsCyclicWalk.`,
`concat_`, `ncard_`), not for the template's intermediate step. Same rule of
thumb, one directory over.

---

## 4. `refine ⟨?_, ?_⟩` for our `def`s

`IsLaman`, `IsTight`, `IsSparse`, `IsKDof`, `IsMinimalKDof`, `edgesIn`, and
`Graph.PencilHub` are non-reducible `def`s. `grind` and `linarith` will *not*
unfold them. Consequences:

- `grind` will not see through `IsLaman G ↔ G.IsTight 2 3` on its own.
  Expose the structure with `refine ⟨?_, ?_⟩` (using the `And.intro`
  for `IsTight`'s pair shape) before letting `grind` finish each
  branch.
- `linarith` / `omega` / `▸` / `rw` will not see through `IsKDof` or
  `IsMinimalKDof`: to surface `G.deficiency n = k` from a hypothesis
  `hG : G.IsMinimalKDof n k` (or `hG : G.IsKDof n k`), use the body-surfacing
  accessor `hG.deficiency_eq` (`IsMinimalKDof.deficiency_eq` /
  `IsKDof.deficiency_eq`, both in `Deficiency.lean`) — e.g. `have hGk :=
  hG.deficiency_eq`, `rw [hG.deficiency_eq]`, `hG.deficiency_eq ▸ …`. Prefer it to
  the manual `hG.1` / `rw [IsKDof]` (Phase-38 T3d swept the ~35 surfacing sites to
  it; original friction Phase-22i, `splitOff_isMinimalKDof_of_pos`). Passing
  `hG.1 : G.IsKDof n k` *as a k-dof value* to a lemma is unaffected — keep `.1`
  there; the accessor is only for surfacing the deficiency *equation*.
- A goal like `(G.edgesIn ↑Finset.univ).ncard ≤ …` won't be touched
  by `grind` until you either rewrite via `edgesIn_univ` first or
  pass `edgesIn_univ` as a hint.
- The same holds for a *hypothesis*, not just a goal: `rw [foo] at hcon`
  fails with "did not find an occurrence" when `hcon : G.PencilHub v` even
  though `foo` rewrites a `.degree` term nested inside `PencilHub`'s `And`
  — `rw` doesn't unfold the def to look inside. Destructure first
  (`obtain ⟨-, hdeg⟩ := hcon`), then `rw [foo] at hdeg` (Phase 39 W5-L5,
  `hasGenericPencilRealization_of_cutEdges_eq_empty`).

If we ever decide to make any of these `abbrev`, the proofs would
contract further. For now they stay `def` — see `DESIGN.md`
*Predicates are `def`s, not `abbrev`s* for the trade-off (and the
Phase-36 measured confirmation that `@[grind]`-tagging them changes
nothing under the `grind only` idiom).

### Unfold via `grind only [DefName]` hint

`grind only [IsTightOn]` (passing the `def` name as a hint) tells
`grind` to unfold the def on the whiteboard. This collapses
`unfold IsTightOn at h; ...; omega`-shaped bodies to one line — the
commit-18 grind-default sweep landed three such collapses on
`IsSparse.isTightOn_of_le`, `IsTightOn.union_with_bonus`, and
`IsTightOn.insert_vertex_with_edges`. Use this when the only thing
the `unfold` step does is expose the def's arithmetic content for
the closer; the explicit `refine ⟨?_, ?_⟩` is still needed when the
def has structural cases `grind` needs to dispatch separately.

---

## 5. Lifting Subtype-Sym2 equalities

**Rule of thumb:** to deduce `s(u, w) = s(a, b)` (a `Sym2 V` equality)
from `s(⟨u, _⟩, ⟨w, _⟩) = s(⟨a, _⟩, ⟨b, _⟩)` (a `Sym2 (Subtype p)`
equality, e.g. on `{w // w ≠ v}`), use `congrArg (Sym2.map Subtype.val)
heq` followed by `simpa`. Don't reach for `rw [Sym2.eq_iff] at heq;
rcases …; rw [Subtype.mk.injEq] at h1 h2; subst h1; subst h2`.

### Anti-pattern (don't do this)

```lean
intro heq
rw [Sym2.eq_iff] at heq
rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
· rw [Subtype.mk.injEq] at h1 h2
  subst h1; subst h2; exact hnab hadj
· rw [Subtype.mk.injEq] at h1 h2
  subst h1; subst h2; exact hnab hadj.symm
```

Six lines of bookkeeping per `Sym2`-disjunct, repeated for the swapped
arm.

### Pattern (do this)

```lean
intro heq
have : s(u, w) = s(a, b) := by simpa using congrArg (Sym2.map Subtype.val) heq
rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
exacts [hnab hadj, hnab hadj.symm]
```

The `congrArg` lifts the `Sym2 (Subtype p)` equality through the
underlying-value map; `simpa` unfolds `Sym2.map Subtype.val s(⟨u, _⟩,
⟨w, _⟩)` to `s(u, w)` via `Sym2.map_mk` + `Subtype.coe_mk`. Then
`Sym2.eq_iff.mp` case-splits the `V`-level equality with `⟨rfl, rfl⟩`
patterns directly.

### Why this matters

The `Subtype.mk.injEq` chain forces the proof-author to track which
endpoint of which arm got which renaming, and `subst` rewrites the
goal in two passes. The `congrArg` form keeps the proof at the level
of the underlying type for the entire case analysis — once `s(u, w) =
s(a, b)` is on the whiteboard, any `Sym2 V`-fact (here `¬G.Adj a b`)
applies directly.

This pattern recurs whenever `Sym2` wraps a sub-typed pair. The
`isoTypeIIOfThreeNeighbors` `(some, some)` arm is the canonical
example in this directory.

### Unfolding a bounded `∀` / `∈` over an explicit `Sym2.mk`

To turn `∀ z ∈ (s(u, w) : Sym2 V), P z` into `P u ∧ P w` (e.g. "`v` is a
common neighbor of an edge's endpoints", `∀ z ∈ e, G.Adj z v`), use
`simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]` — `Sym2.mem_iff`
rewrites `z ∈ s(u, w)` to `z = u ∨ z = w`, then the two `forall_eq*`
lemmas discharge the resulting `∀ z, (z = u ∨ z = w) → P z`. Dually,
`f v ∈ (s(u, w)).map f` unfolds by `simp only [Sym2.map_mk, Sym2.mem_iff]`
to `f v = f u ∨ f v = f w`. Used in `JacobsCounting.lean`'s cross-edge
common-neighbor lemmas.

### Pattern (the other direction): `Sym2 V` equality → `G.edgeSet` subtype equality

Inverse situation: given `h_eq : s(u, v) = s(a, b)` (a `Sym2 V` equality)
and a function on `G.edgeSet` that is **Sym2-symmetric by construction**
(e.g., `RigidityMap`, built via `Sym2.lift`), lift `h_eq` to a subtype
equality on `G.edgeSet` and rewrite — *don't* unfold first and then case-
split the two orientations.

```lean
-- Goal: `(G.RigidityMap p) p' ⟨s(u, v), he⟩ = 0` given `h_eq : s(u, v) = s(a, b)`
-- and `h_target : (G.RigidityMap p) p' ⟨s(a, b), _⟩ = 0` (or its unfolded form).
rw [show (⟨s(u, v), he⟩ : G.edgeSet) = ⟨s(a, b), h_eq ▸ he⟩ from Subtype.ext h_eq]
-- now apply `h_target`
```

The anti-pattern this replaces: `simp only [rigidityMap_apply]` first
(unfolding to `⟪p u - p v, p' u - p' v⟫_ℝ = 0`), then
`rcases Sym2.eq_iff.mp h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩` to handle the two
orientations, with the swapped-orientation arm closing via `← neg_sub`
+ `inner_neg_neg`. That re-derives the Sym2-symmetry that `Sym2.lift`
already gave you for free, and forces the `subst`-direction workaround
(see TACTICS-QUIRKS § 4 — `rcases ⟨rfl, rfl⟩` would `subst` over
`a`/`b`).

Diagnostic for when this applies: the goal involves `f ⟨e, he⟩` where
`f`'s definition factors through `Sym2.lift`. In this project
`RigidityMap` is the headline case (`Framework.lean`). Canonical site:
`typeII_isInfinitesimallyRigid_extend` deleted-edge branch
(`HennebergRigidity.lean`).

## 6. `fun_prop` for continuity / differentiability

`fun_prop` chains continuity (and differentiability, measurability, etc.)
facts automatically; prefer it over hand-written `Continuous.add` /
`Continuous.comp` /`continuous_pi` chains. Local `Continuous` hypotheses
in scope are picked up automatically.

### Pattern

When a project helper returns a `Continuous` fact that future continuity
goals need to chain through (e.g. `continuous_rigidityMap_apply` in
`Framework.lean`), tag the helper:

```
@[fun_prop]
private theorem continuous_rigidityMap_apply ... : Continuous … := …
```

Downstream goals like `Continuous (fun p => fun i => G.RigidityMap p (preimg i))`
then close in one line:

```
have h_cont : Continuous … := by fun_prop
```

instead of the multi-line `continuous_pi (fun i => continuous_pi (fun e => …))`
nest. The Phase 5 milestone-2 `IsInfinitesimallyRigid.eventually` and
`exists_nonCollinear_rigid_placement_dim_two` use this; pre-cleanup the
continuity blocks ran 6–10 lines each, post-cleanup they're one-liners.

### When the goal mentions a project-internal `def`

`fun_prop` does *not* unfold non-reducible `def`s. If the goal mentions
`G.RigidityMap p x e` (which is a `def`), surface the underlying inner
product with a `simp only [rigidityMap_apply …]` first, then `fun_prop`.
This is what the tagged helper itself does internally.

### `Function.update` continuity

`Continuous.update` (mathlib, `Topology/Constructions.lean`) directly
closes the "pi-typed function with one coordinate replaced" pattern that
shows up in `exists_nonCollinear_rigid_placement_dim_two`'s
`p_t := fun t => Function.update p₀ c (p₀ c + t • w)`. `fun_prop` finds
it automatically.

---

## 7. Lean LSP MCP

`.mcp.json` at the repo root registers
[`lean-lsp-mcp`](https://github.com/oOo0oOo/lean-lsp-mcp). Full tool
catalog at the upstream
[`docs/tools.md`](https://github.com/oOo0oOo/lean-lsp-mcp/blob/master/docs/tools.md);
this section is the *project-specific* tactical guidance.

### TL;DR

- Run `lake build` once before the first LSP-touching call (warms up
  `lake serve`); skip if you've recently built.
- Look up a lemma by *concept*: `lean_loogle` (type pattern) or
  `lean_leanfinder` (semantic).
- Look up a lemma by *project-internal name*: `lean_local_search`.
- Look up a lemma by *current goal*: `lean_state_search` or
  `lean_hammer_premise`.
- Inspect a proof state: `lean_goal` (line for before/after, line+col
  for at-position).
- Quick "does X exist / what's its signature": `lean_hover_info` at the
  identifier's start column.
- Sanity-check the file: `lean_diagnostic_messages` instead of
  `lake build`-on-loop.

### Cold start

First `lean_goal` / `lean_diagnostic_messages` call after starting a
session triggers `lake serve`; expect a ~30-second wait or a one-time
LSP timeout. Subsequent calls in the same session are fast (≪ 1 s).
Mitigations:

- Run `lake build` *before* the first MCP call — this is the README's
  standing recommendation and avoids the cold start entirely.
- If a tool times out once, retry — the timed-out call still kicks
  `lake serve` into action.

### Search decision tree

Before reaching for any tool, decide what you're searching by:

| Question | Tool |
|---|---|
| Does `Foo.bar_baz` exist in this project? | `lean_local_search` |
| What's the project name for "X"? | `lean_local_search` (prefix match) |
| Mathlib lemma with type pattern `_ * (_ + _) = _ * _ + _ * _`? | `lean_loogle` |
| Mathlib lemma about "submodule generated by linearly independent set"? | `lean_leanfinder` |
| What closes the current goal? | `lean_state_search` |
| Which premises should I feed to `simp`/`aesop`? | `lean_hammer_premise` |

After a hit: `lean_hover_info` at the identifier's start column to
confirm the signature before invoking it in a proof.

### Avoid `lean_leansearch`

`leansearch.net` has been down for an extended period (HTTP 521 from
its Cloudflare front-end as of late 2025 / early 2026). Skip it
entirely; `lean_loogle` and `lean_leanfinder` cover the same use cases
with different query styles, and `lean_local_search` handles
project-internal lookups.

### `lean_multi_attempt` for tactic A/B testing

When you've narrowed a failing step to "one of these tactics should
close it", `lean_multi_attempt` runs several candidates against the
exact source position in one round-trip and reports which succeeded.
Faster than editing-and-rebuilding for each guess, especially when
each rebuild takes 30+ seconds. Example payload:
`["simp", "ring", "omega", "exact?", "tauto"]`.

**False-positive risk when the candidate spans a multi-line tactic
block.** `lean_multi_attempt`'s reported `"goals": []` / no-diagnostics
"success" is **not** proof the whole declaration compiles — it checks
only the local goal at that position, in whatever context the LSP has
cached. In one Phase-36 sweep, three `simp [...]`-for-`rw [...]`
replacements reported clean and then failed a real `lake build`
(unsolved goals / a type mismatch against a later `exact` that needed
the rewrite's exact produced shape). Treat a `lean_multi_attempt`
success on a multi-line collapse as a reason to *try* the edit, never
as the gate — always confirm with a real `lake build`. The systematic
"which collapses are safe" account is the catalog below.

### `rw`/`unfold` chain → `simp only` / `grind only` collapse — discriminator + fragility shapes

Cataloged across the Phase-36 non-fragile sweep (slices 1–4) and the
Phase-37 `Molecular/` fragility-zone sweep (AUTOMATE-Z, Z1–Z6,
`notes/Phase37.md`). This is the reference for any future collapse work.

**Site-level, not file-level (the AUTOMATE-Z verdict).** The `Molecular/`
defeq-fragile zone opened "Default NO-GO" on the theory that the opaque
`ScrewSpace` carrier (Phase 22l) blocks `simp`; that prior was overturned
(103 collapses / 17 reverts across Z1–Z6). The defeq wall is confined to
chains that touch a **raw carrier-coercion site** — a raw `supportExtensor`
/ `ScrewSpace.val`/`.mk` unfold, or a BIDIR `dualMap`/`toDual` bridge pair —
*not* the carrier-cluster files, and *not* even carrier-*adjacent* chains
routed through **packaged** API (e.g. `complementIso_toDual`,
`case_I_h65_ofNormals_supportExtensor`, `panelRow_eq_hingeRow_annihRow_of_ends`),
which collapse: `simp only` matches the packaged lemma before it must whnf
through the carrier. Filter on the **site**, not the filename.

**Discriminator — *closing* vs *goal-shaping* (the primary signal, not
file identity).** A chain that is the *entire* tactic body (closed
implicitly by `rw`'s trailing `rfl` attempt, or immediately followed
only by a closer like `omega`) collapses to `simp only [...]` /
`grind only [Def]` almost every time; a chain that *shapes* the goal
for a subsequent `refine`/`exact`/positional `rw … at h` almost never
does, because `simp`'s normal form is not the specific term shape the
later step consumes. Skim the following line before testing a
candidate — if it feeds a term-mode consumer, it is very unlikely worth
an edit attempt. (Evidence: the `unfold IsTightOn …; omega` closing
shape and 15 of 18 closing Jacobs-cluster chains collapsed; every
goal-shaping candidate failed.)

*`have`-block-closing is closing, not goal-shaping (refinement).* The
"follow ∈ {`have`, `rcases`, …} ⇒ goal-shaping, skip" rule over-excludes: a
`rw` that is the **last tactic of a `have … := by` block** is a *closing*
chain even though its following source line is the next (sibling) `have`.
Distinguish "`rw` feeds a `have` that shapes the current goal" (skip) from
"`rw` closes a `have`-block whose successor is an independent sibling `have`"
(test — it collapses). (Z3, CaseI L1309.)

**Pre-build predictor — trailing-`rfl` / `@[refl]`-residual.** A closing
chain whose original ends in a trailing `rfl` — explicit, *or* `rw`'s
implicit final `rfl` attempt — almost always reverts: the `rfl` discharges a
definitional residual that `simp only` strands (a sharpened,
predict-before-building instance of fragility shape 1). **Generalized beyond
`Eq` (Z6):** the residual relation can be any `@[refl]` relation — a `≤` goal
whose two sides `simp only` reduces to the *identical* term still fails
("`S ≤ S` unsolved", no `le_refl` in the list) where `rw`'s implicit trailing
`@[refl]` step closes it. Filter these out before spending a build. (Z1
Duality/ScrewVelocity; Z2 Basic 1966, Meet 1418/1421; Z6 Basic L1557.)

**Duplicate-mention nuance — trap vs de-dup opportunity.** A `rw` list
mentioning one lemma twice is *not* automatically unsafe:
- *De-dup opportunity.* If the duplicate exists only because `rw`
  rewrites one occurrence per mention (e.g. a `G`-side and an `H`-side
  occurrence, `rw [foo, foo]`) and `foo` is an ordinary non-conditional
  equation with no re-firing risk, `simp only [foo]` — *one* mention —
  closes it in a single pass (`simp`'s non-positional matching hits both
  occurrences at once). `RigidityMatroid.rigidityRow_congr` is the model.
- *Looping trap.* If the list uses both directions of a pair
  (`foo, ← foo`) or a lemma that can re-match its own output, `simp` /
  `simp only` iterates to a fixpoint and throws "possibly looping simp
  theorem" or max-recursion; `rw`'s positional single-application has no
  `simp` equivalent, so leave it as `rw`.

**Fragility shapes — revert immediately on any, do not fight.**
Even a closing-shaped, non-looping candidate can fail these ways. All
are the general defeq-fragility risk (coordinate-phase playbook); none is
confined to `Molecular/`, and the remediation is always *revert*, never
raise a cap:
1. **Structure-projection auto-reduction.** If a hypothesis `h`'s LHS
   mentions a structure projection (`F.placement`/`F.rigidityRow`, `F`
   an anonymous constructor), `simp only [h, …]` can fail where
   `rw [h, …]` succeeds: `simp` iota-reduces the projection-of-
   constructor redex *before* trying the lemma list, so `h`'s pattern
   never matches (reported "unused", goal left in the reduced shape).
   `rw` does no such reduction. (2 sites, `BodyBar/GenericLift`.)
2. **Heartbeat timeout — even outside `Molecular/`.** Chains through
   `LinearMap.finrank_range_dualMap_eq_finrank_range` /
   `span_range_rigidityRow` hit `(deterministic) timeout at whnf` at the
   *default* 200000 heartbeats under `simp only` while closing instantly
   as `rw`. (2 sites, `BodyBar/TayTheorem`.)
3. **Max-recursion depth (a distinct third shape).** A
   `Finset.filter_filter` double-application collapses cleanly as `rw`
   but throws "maximum recursion depth has been reached" under
   `simp only` (even with the duplicate dropped) — not a timeout, not a
   functional mismatch; its knob (`set_option maxRecDepth`) is one the
   standing rule says not to touch. (1 site, `PebbleGame/Basic`.)
4. **Conditional-rewrite no-progress.** A chain `rw [condLemma, …]` where
   `condLemma` (e.g. `Pi.single_eq_of_ne`) has its `≠` / side hypothesis
   left implicit — positional `rw` creates the side goal, discharged by
   subsequent `·` bullets — throws **"simp made no progress"** under
   `simp only`: it can't fire the conditional without the hypothesis, and
   the bullets are then stranded. (Z2 Concrete 1992/2132.)
5. **Positional-sequential no-progress.** A chain where each positional `rw`
   *creates the shape the next lemma matches* (e.g. a def-unfold feeding a
   side-condition lemma feeding a `finrank` lemma) reverts: `simp` fires its
   args all-at-once and never builds the intermediate goal shapes, so it
   reports every non-terminal arg unused and leaves unsolved goals. `rw`'s
   left-to-right single-application is essential. Distinct from shape 4
   (that fails to fire *one* conditional; this fails the *ordering* of a
   whole chain). (Z4 PanelLayer L1720.)
6. **Leading-args-fire / trailing-arg-stranded (a milder cousin of 5).**
   The leading arithmetic/card rewrites *do* fire, but a trailing structural
   rewrite is stranded (reported unused). Three seen sub-mechanisms: the
   closing arg rewrites a `let`-bound var (`rw` hits it positionally,
   `simp only` does not); the closing arg is a span-equality lemma under a
   `finrank K ↥(…)` coercion that simp won't fire after the leading reshape;
   or `simp only` normalizes a decidable guard `e = e` to `True` (`eq_self`),
   leaving `if True then …` that a supplied `if_pos rfl` can no longer match.
   (Z5 Candidate L95 / L2032 / L1209.)

### When the MCP is unavailable

The MCP server is a *convenience*, not a dependency. If `uvx` can't
reach PyPI, or the LSP refuses to start, or you're working from an
environment without network, the standard `Read` + `lake build`
workflow remains the source of truth: read the relevant `.lean` file,
edit, rebuild, inspect the compiler output. Don't block on MCP issues.

---

## 8. `linear_combination` with rational coefficients

`linear_combination` closes ring-level equations by accepting a linear
combination of hypotheses whose sum equals `lhs − rhs` of the goal.
Its default post-normalizer is `ring`, which **does not** simplify
divisions by a free-variable polynomial like `(s − 1)`. When the
natural scaling factor for one of the hypotheses is `c / (s − 1)`
(for some in-scope `c`), the `ring` check rejects the proof even
though the equation is correct as a rational identity. The fix is to
override the normalizer:

```lean
linear_combination (norm := (field_simp; ring))
  (c_a / (s - 1)) * h_combo + (B / (s - 1)) * h_cb_rel
```

`field_simp` clears the `(s − 1)` denominator first (using in-scope
non-zero hypotheses); `ring` finishes the polynomial identity check.
Pre-declare `have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1` if
`field_simp` can't find the witness automatically.

**Worked example.** In Phase 7's row-LI side of
`typeII_edgeSetRowIndependent_extend`
(`MatroidIdentification.lean`), the disjoint-spans step needs to
prove `c_a · row_A + c_b · row_B = (s · c_a) · T(rowG'(eAB))` given
the constraint `(s − 1) · c_b = −(s · c_a)`. The natural combination
is `(c_a/(s−1)) · h_combo + (B/(s−1)) · h_cb_rel`, where `h_combo`
is the `(s−1)·row_A − s·row_B = s(s−1)·D` row identity from
`typeII_collinear_inner_combo`. The `c_a / (s − 1)` coefficient is
forced because the linear combination of `h_combo` must produce
`c_a · row_A`, which requires `(s − 1) · coeff = c_a`. The default
`ring`-only check fails; the `(field_simp; ring)` override closes
the goal in one line. Without this override, the alternative is a
~30-line manual unfold of `c_b` followed by the linear combination
on the cleared-denominator form — the savings vs. the manual route
were the C3 cleanup's main lever (Phase 7 cleanup round).

**When to reach for it.** Whenever you'd write
`linear_combination ... / x * h` and the post-normalizer fails: try
`(norm := (field_simp; ring))` before pre-deriving the cleared form
manually. The cost is one `field_simp` invocation; the win is
keeping the proof at the level of the algebraic identity rather
than its denominator-cleared variant.

## 9. Bake let-bound predicate shapes into helper signatures

When a function's body has `let P : V → Bool := fun w => …` and you
want to factor a cross-`.induct`-case helper that consults `P`'s
shape, the naïve extraction (a top-level helper taking `P` as a
parameter) doesn't work: the helper's body can't `simp only [P, …]`
unfold because `P` is a free variable from its point of view. The
standard workaround — pass `P`'s shape as a `hP_def : ∀ w, P w = …`
equation argument, optionally with a `:= by rfl` default — adds
plumbing or relies on autoParam to elide it. **The shorter route**:
bake `P`'s specific lambda directly into the helper's parameter
type. At each `.induct` callsite the case-binder `P` (let-bound by
`.induct` to that exact lambda) defeq-reduces, so Lean unifies the
helper's bound `fun w => …` with the callsite's `P` without any
explicit equation argument.

### Pattern

```lean
-- Helper: bake `P`'s lambda into the parameter's type.
lemma TryReachPebbleResult.reachable_newOrient_of_addEdgePred
    {D : PartialOrientation V} {k ℓ : ℕ} {u v start : V}
    (r : TryReachPebbleResult D
           (fun w => decide (0 < D.peb k w) && decide (w ≠ u) && decide (w ≠ v))
           start)
    (hD : Reachable k ℓ D) (h_outle : ∀ x, D.out x ≤ k) :
    Reachable k ℓ r.newOrient := …
```

```lean
-- Callsite (inside a `.induct` `case` whose body let-binds `P`
-- to exactly that lambda): no `hP_def`, no `simp [P]` plumbing.
case case3 D hnotin hnotin_rev h_outle hthr P r hr_eq ih =>
  …
  exact ih (r.reachable_newOrient_of_addEdgePred hD h_outle) h
```

### Worked example

Phase 9-cleanup C2 hit this with `tryAddEdgeWith`. Three `.induct`
consumers (`tryAddEdgeWith_reachable`, `_isSome`,
`_eq_none_imp_exists_witness`) each duplicated an 8-line case3/case4
preamble that decoded `r.hP`, derived `D.out r.target < k`, and
applied `r.reachable_newOrient` — six copies, ~48 LoC of
duplication. The pre-refactor audit's "out of scope" reading
proposed hoisting `P` to a top-level `private def`, which would have
required changing `tryAddEdgeWith`'s body shape and the `.induct`
case-binder signature; the bake-into-signature route landed the same
collapse without touching either.

### When it doesn't apply

- If callsites need to pass *different* lambdas (a generic reusable
  helper across multiple predicate shapes), keep `P` abstract and
  take `hP_def` as a hypothesis.
- If you can't get to a place where `r : TryReachPebbleResult D P …`
  is in scope with `P` let-bound (no `.induct`-style binding), there
  is no defeq channel for the unification.

## 10. Collapsing indicator sums — `← Finset.mul_sum` before `Finset.sum_ite_eq'`

`Finset.sum_ite_eq'` (and `Finset.sum_ite_eq`) collapses `∑ x, if x = a
then f x else 0` to `f a`, but **only fires when the `if` is the whole
summand** — `simp [Finset.sum_ite_eq']` silently no-ops on
`∑ x, c * (if x = a then 1 else 0) * g x` because a constant factor `c`
(or a trailing `g x`) sits outside the indicator. The fix is to first
factor the constant out with `← Finset.mul_sum`, then normalize each
summand to `if x = a then (1 * g x) else 0` via `ite_mul` / `one_mul` /
`zero_mul` (and `mul_ite` / `mul_one` / `mul_zero` for a leading
factor), at which point `Finset.sum_ite_eq'` collapses it.

Concretely (Phase 15 `rigidityRow_eq`, expanding a signed-incidence row
`∑ x, b·((ite_v − ite_u))·m x` to `b·(m v − m u)`):

```lean
simp only [mul_assoc, ← Finset.mul_sum, mul_sub, sub_mul, ite_mul, one_mul,
  zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
```

The diagnostic that you've hit this: a `simp only [Finset.sum_ite_eq',
…]` whose `Finset.sum_ite_eq'` argument the linter then flags as
*unused* — the indicator never reached the collapsible shape. Reach for
`← Finset.mul_sum` (constant factor) or restructure the summand before
re-adding it.

## 11. Strong induction on a derived measure (`induction hN : m G using Nat.strong_induction_on`)

To induct on a *derived* `ℕ` measure of an object (`V(G).ncard`,
`E(G).ncard`, …) rather than a structural argument, the idiom is

```lean
intro G
induction hN : V(G).ncard using Nat.strong_induction_on generalizing G with
| _ N IH =>
  intro hG hV2   -- the hypotheses you didn't pre-`intro`
  …
```

Two things to know, both of which bit in Phase 20's
`Graph.minimal_kdof_reduction` (KT Theorem 4.9, the `|V|`-induction):

- **`generalizing G` is mandatory** — otherwise the IH is fixed to the
  *current* `G` and is useless. The motive then quantifies over every
  object of the measure's value, and the IH reads
  `IH : ∀ m < N, ∀ G, V(G).ncard = m → <hyps> → <goal>`.
- **The IH carries the measure-equation `V(G').ncard = m` as an explicit
  argument**, threaded *first*, before the object's own hypotheses. So a
  recursive call on a smaller `G'` is
  `IH _ hlt G' rfl hG' hG'2` (the `rfl` discharges `V(G').ncard =
  V(G').ncard`), and the strict-decrease proof `hlt : V(G').ncard < N`
  uses `hN ▸ (the measure-drop lemma)` to rewrite `N` back to
  `V(G).ncard`. **Do not `subst hN`** — `hN : V(G).ncard = N` binds the
  abstract `N` the goal and `IH` are stated against; substituting it
  re-expresses the goal in `V(G).ncard` and desyncs from `IH`'s `< N`.
  Keep `hN` and `rw [hN]` / `hN ▸` locally where you need the concrete
  count.

**Extending to a lexicographic two-component measure.** When one case of
the dispatch only decreases a *second* measure at a fixed value of the
first (Phase 39's `Graph.pencil_reduction`: the loop arm holds `|V(G)|`
fixed and strictly drops `|E(G)|`, every other arm strictly drops
`|V(G)|`), the single-measure `induction hN : m G using
Nat.strong_induction_on generalizing G` idiom above doesn't nest cleanly:
a second `induction hM : … generalizing G` re-generalizes `G` together
with the first induction's `hN : V(G).ncard = N` (since `hN` mentions
`G`), which works but produces IH names/shapes that are easy to
mis-apply (a stray placeholder argument is the typical resulting error,
*not* a clean failure). The more robust shape restates the goal as a
`suffices` over **both** measures as free ℕ variables up front, then
runs the two strong inductions as plain top-level tactics (no
`generalizing`/`hN :` needed, since the object is freshly `intro`'d
*inside* each induction, not already fixed from an outer step):

```lean
suffices key : ∀ N : ℕ, ∀ M : ℕ, ∀ G : Graph α β, V(G).ncard = N → E(G).ncard = M →
    <hyps> → <goal> by
  intro G hyps; exact key _ _ G rfl rfl hyps
intro N
induction N using Nat.strong_induction_on with
| _ N IHV =>
intro M
induction M using Nat.strong_induction_on with
| _ M IHE =>
intro G hVG hEG hyps
-- IHV : ∀ m < N, ∀ M G, V(G).ncard = m → E(G).ncard = M → <hyps> → <goal>
-- IHE : ∀ m < M, ∀ G, V(G).ncard = N → E(G).ncard = m → <hyps> → <goal>
```

Package the two into one lex-order IH once, right after the `intro`s
(`rw [hVG, hEG]` first, so the goal reads in terms of `V(G).ncard`/
`E(G).ncard` rather than the bound `N`/`M`, then case on the disjunction):

```lean
have IHlt : ∀ G', … → V(G').ncard < V(G).ncard ∨
    (V(G').ncard = V(G).ncard ∧ E(G').ncard < E(G).ncard) → <goal> := by
  rw [hVG, hEG]
  rintro G' hyps' (hlt | ⟨heq, hlt⟩)
  · exact IHV _ hlt _ G' rfl rfl hyps'
  · exact IHE _ hlt G' heq rfl hyps'
```

## 12. Iterating `+1` around a cyclic `Fin m` (`Fin.ofNat`-based ℕ-induction)

To turn a *consecutive* equality `∀ i : Fin m, f i = f (i + 1)` (the
`+1` being cyclic `Fin m` addition) into a *global* one
`∀ i, f i = f 0` — the "constant around a cycle" step — three obvious
moves fail and one works:

- `(j : Fin m)` for `j : ℕ` does **not** coerce: the parser reads it as
  a type ascription, so you get *"Type mismatch: j has type ℕ but is
  expected to have type Fin m"* (and `(↑j : Fin m)` / `Nat.cast` trip
  *"failed to synthesize NatCast (Fin m)"* — the `NatCast` instance
  wants the literal `n+1` shape, not `Fin m` under `[NeZero m]`).
- `Fin.induction` is for `Fin (n+1)` with the **non-wrapping**
  `Fin.succ : Fin n → Fin (n+1)`, a different operation from cyclic
  `+1`.

The idiom (used in `theorem_55_cycle`, `Molecular/AlgebraicInduction/Pinning.lean`; first written
for the `Fin m`-body `isTrivialMotion_of_isInfinitesimalMotion_cycle`, deleted by RECONCILE round 3
task 3):

```lean
have hofNat : ∀ p : ℕ, Fin.ofNat m p + 1 = Fin.ofNat m (p + 1) := fun p => by
  apply Fin.ext; simp [Fin.add_def, Nat.add_mod]
have hnat : ∀ j : ℕ, f (Fin.ofNat m j) = f 0 := by
  intro j
  induction j with
  | zero => rw [Fin.ofNat_zero]
  | succ p ih => rw [← hofNat, ← hstep, ih]
have := hnat i.val
rwa [Fin.ofNat_val_eq_self] at this   -- Fin.ofNat m ↑i = i
```

`Fin.ofNat m : ℕ → Fin m` is the canonical (`[NeZero m]`) cyclic map;
`Fin.ofNat_zero`, `Fin.ofNat_val_eq_self`, and the one-line `hofNat`
successor fact (`Fin.ext` + `simp [Fin.add_def, Nat.add_mod]`, since
both sides are `(p+1) % m`) are all you need. The cyclic index type
`Fin m` *is* the cycle — no `Graph`-walk/connectivity primitive is
required to chain the per-step equalities.

### Carving a sub-arc out as a shorter cycle (two moduli, `Fin.castLE`)

The reverse move — given cyclic data on `Fin m` and a chord from index `i₀`
to index `j`, present the arc `i₀, i₀+1, …, j` closed by that chord as cyclic
data on `Fin (a+1)` — is the shape of `girthGE_of_noRigid_of_three_le_degree`
(`Molecular/Induction/Girth.lean`, deleted whole by `40-simplify` task 10i, `1e7d78a9`). Three
moves keep it short.

1. **Normalize the far endpoint first**:
   `obtain ⟨c, rfl⟩ : ∃ c : Fin m, j = i₀ + c := ⟨j - i₀, by abel⟩`.
   Afterwards every index fact is a statement about the single opaque `c`
   (`c ≠ 0`, `c ≠ ⟨1, _⟩`, `c + ⟨1, _⟩ ≠ 0`), each discharged from the
   corresponding fact about `j` by `add_left_cancel`; the arc length is
   `c.val + 1`, and `c.val ∉ {0, 1, m-1}` is what `omega` turns into
   `3 ≤ c.val + 1 ≤ m - 1`.
2. **Bridge the moduli with `Fin.castLE hpm : Fin (c.val+1) → Fin m`**
   (`hpm : c.val + 1 ≤ m`) — not `Nat.cast`, not `Fin.ofNat`. `Fin.val_castLE`
   is simp-normal, so injectivity of the re-indexed `vtx`/`edge` collapses to
   `Fin.val_injective (by simpa using congrArg Fin.val …)`, and `omega` still
   sees each `Fin`'s bound.
3. **Only the two boundary identities need work**, both
   `Fin.val_injective` + `Fin.val_add`:
   - interior (`k.val < c.val`):
     `castLE hpm k + ⟨1,_⟩ = castLE hpm (k + ⟨1,_⟩)` — neither `%` wraps, so
     `Nat.mod_eq_of_lt` on both sides;
   - last index (`k.val = c.val`): `castLE hpm (k + ⟨1,_⟩) = 0` —
     `Nat.mod_self`; there the closing link is the chord, not a cycle edge.

   `change (k.val + 1) % (c.val + 1) = 0` is what surfaces a `Fin.mk`
   literal's `.val` for the following `rw`/`omega` (`(⟨1, _⟩ : Fin p).val` is
   `1` by `rfl`, but neither tactic looks through the projection on its own).
   Use `change`, not `show`: `show` that *changes* the goal trips
   `linter.style.show`.

   **The linter's other trigger (2026-09-16, Phase 39): a `show` that changes
   nothing.** Restating the goal verbatim — the "document what we are proving
   here" habit before a `simp only` — trips the same warning, with the message
   *"The `show` tactic should only be used to indicate intermediate goal states
   for readability."* There is no `change` fix; delete the line (a comment
   carries the same documentation and does not gate). Both directions are
   warnings, so they are invisible to `lake lint` and only show up in the build
   scan.

   **Sibling style linter: `haveI` on a `Prop`-valued class.** `haveI := hSimple.toLoopless`
   for `Graph.Loopless` (a `Prop` class) warns *"The goal is a proposition, so
   `have` is preferred over `haveI`"* — `haveI`'s inlining is pointless under
   proof irrelevance. Plain `have := …` still registers the instance, which is
   what the project's own `have : G.Simple := hSimple` idiom has always done.
   Reserve `haveI`/`letI` for data-carrying classes (`Inhabited`, `Fintype`,
   `DecidableEq`).

## 13. State a ℕ count `a − b + c` as `a + c − b` (subtraction last)

When the conclusion of a lemma is a natural-number count of the form
`a − b + c` (a free residual after adding `c` and removing `b`), write
it with the **subtraction last**: `a + c − b`. The two are equal in ℝ /
ℤ but **not** in ℕ, where `−` truncates at `0`: at the boundary `b = a`
(so `a − b = 0`), `(a − b) + c = c` but the intended value is
`a + c − b = c`… only when `c ≥ b − a`. The failure shows up as the
*statement* being off-by-one at an extreme case — and then `omega` can't
prove it, because it's genuinely false in ℕ as written.

Concrete instance (`finrank_pinnedMotionsOn_of_isInfinitesimallyRigidOn_vertexSet_inter_eq_singleton`,
`Molecular/AlgebraicInduction/Pinning.lean`, since deleted): the free-isolated-body count
`|Vᶜ| − |t| + 1` is correct in ℝ, but at the extreme `t = {r} ∪ Vᶜ` the ℕ
form `(|Vᶜ| − |t|) + 1` reads `1` while the true value `|(V ∪ t)ᶜ|` is `0`
(since `|t| = |Vᶜ| + 1 > |Vᶜ|`). Restating as `|Vᶜ| + 1 − |t|` (the `+1`
*inside*, before the `−|t|`) is non-negative throughout (`|t| ≤ |Vᶜ| + 1`)
and `omega` closes it from the partition facts. Rule of thumb: do the
additions first so the single truncating `−` lands on a provably-large
enough quantity.

## 14. "Polynomial with coefficients in a subring `R₀ ⊆ S`" — carry as `(map (algebraMap R₀ S)).range` membership, not `coeffs ⊆ range`

To prove a `MvPolynomial σ S` built from `+`/`−`/`*`/`C r`/`X`/`det` has all
its coefficients in a subring `R₀ ⊆ S` (e.g. *rational coefficients*, `R₀ = ℚ`,
`S = ℝ`), do **not** propagate the `coeffs ⊆ Set.range (algebraMap R₀ S)` form
up the construction directly — that set is not closed under the ring
operations in any usable API. Instead carry **membership in the subring**
`(MvPolynomial.map (algebraMap R₀ S)).range : Subring (MvPolynomial σ S)`: it is
a genuine `Subring`, so `Subring.add_mem` / `sub_mem` / `mul_mem` / `sum_mem` /
`zero_mem` chain through every constructor, `C r ∈ range` reduces to `r ∈ range`
(via `map_C`), `X a` is a fixed point (`map_X`), and the determinant is closed
(`Matrix.det_mem_range_of_entries`, mirrored, since deleted: `choose` a preimage
matrix and apply `RingHom.map_det`). Convert to the `coeffs ⊆ range` form *only
at the boundary* — when feeding a consumer that wants it — via
`MvPolynomial.mem_range_map_iff_coeffs_subset`.

Former concrete instance (`normalsJoinPoly`/`panelSupportPoly`/`annihRowPoly`
`_mem_range_map`, `Molecular/AlgebraicInduction/PanelLayer.lean`, Phase 22d — deleted Phase 30
RELAX slice (e), `notes/Phase30.md`, once its sole consumer, the genericity-device rank
polynomial's coefficient-rationality bridge to KT's footnote-6 seed transfer, was itself retired):
the pattern propagated `… ∈ (MvPolynomial.map (algebraMap ℚ ℝ)).range` up the
`normalsJoinPoly → panelSupportPoly → annihRowPoly` chain, bottoming on the `complementIso` matrix
entry's rationality and `X`'s integer coefficients, with the `det`-and-convert step
in `Matrix.det_mem_range_of_entries` (FRICTION *[mirrored]*), which a cleanup round deleted once
nothing used it (RECONCILE round 3).

## 15. LI family of `finrank`-many vectors spans `⊤`

To prove `Submodule.span R (Set.range v) = ⊤` from a `LinearIndependent R v`
whose index `ι` has `Fintype.card ι = Module.finrank R V`, route through
`basisOfLinearIndependentOfCardEqFinrank h hcard : Basis ι R V` (the LI family,
having exactly `finrank`-many members, *is* a basis) and `Basis.span_eq`. Two
gotchas: the basis needs `[Nonempty ι]` (supply it inline, e.g.
`⟨⟨(0,1), by decide⟩⟩` for a subtype index), and `Basis.span_eq` produces
`span (range ⇑(basisOf…)) = ⊤`, whose coercion is only *defeq* to `v` — finish by
rewriting `coe_basisOfLinearIndependentOfCardEqFinrank` to turn `⇑(basisOf…)` back
into `v` before the goal matches.

When the LI family is **subtype-valued** (`v : ι → ↥S` for a submodule `S`) but
the LI you have is on the coercion (`fun i => (v i : M)`, e.g. an extensor
landing in the ambient `ExteriorAlgebra` while you want it in a graded piece),
lift the independence across the inclusion with
`(LinearMap.linearIndependent_iff S.subtype (Submodule.ker_subtype _)).1` — the
`subtype ∘ v`-vs-`v` composite is defeq, so no `simp` glue is needed.

Concrete instance (`span_omitTwoExtensor_eq_top`,
`Molecular/RigidityMatrix.lean`, Phase 22e — KT eq. (6.45) / Claim 6.12 N1): the
6 omit-two `2`-extensors of 4 affinely-independent points, LI by Lemma 2.1 in the
ambient exterior algebra, lift into `ScrewSpace 2 = ⋀²ℝ⁴` (finrank `6 =
binom(4,2)`) and span it.

## 16. `(∑ i, f i).comp g` — go pointwise, there is no distributing simp lemma

A `LinearMap` identity with a `∘ₗ` (or `.comp`) sitting *outside* a
`Finset.sum` in the **left** argument — `(∑ i, c i • f i).comp g = ∑ i, c i • (f i).comp g`
— does **not** fall to `simp [LinearMap.smul_comp, …]`: there is no
`LinearMap.sum_comp`, and `map_sum` won't fire because `· ∘ₗ g` isn't recognized as
the hom being mapped over the `∑`. Don't hunt for the distribution lemma.

**Pattern.** Drop to pointwise evaluation: `LinearMap.ext fun x => ?_`, pull the
hypothesis to `x` with `have hx := LinearMap.congr_fun h x`, then `simpa only
[LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
<per-term restriction at x>, LinearMap.zero_apply] using hx`. The `sum_apply` pushes
the `∑` inside, and each summand's `.comp single` collapses by a named restriction
lemma evaluated at `x` (supply it as a `have e : ∀ j, … = … := fun j =>
LinearMap.congr_fun (restriction_lemma …) x` if `simp` can't synthesize the
endpoint side conditions). Concrete instance (`candidateRow_ac_eq_neg`,
`Molecular/RigidityMatrix.lean`, Phase 22e — KT eq. (6.44)): the eq.-(6.43) column
combination's `ab`/`ac`-sums collapse to their block-functional sums via
`hingeRow_comp_single_tail` evaluated pointwise.

## 17. `nlinarith` over huge atoms — feed `linarith` the one product, don't blind-square

When a goal is *linear except for one product of two atoms* — e.g. `D * (n − 1)` for a
symbolic `D` (`screwDim 2`) and cardinality `n` — reach for `linarith` with that product
supplied explicitly, **not** `nlinarith`. `nlinarith` forms *all* pairwise products of the
hypotheses and then linearizes; when the atoms are large structured terms (here
`Module.finrank ℝ (Submodule.span ℝ (…ofNormals…).rigidityRows)`) its
`linearFormsAndMaxVar` preprocessing pays a quadratic atom-comparison cost over those huge
terms — multiple seconds, and the dominant driver of an elevated `maxHeartbeats` cap.

**Pattern.** Derive the single needed product identity as a `have`, then `linarith [it]`:

```lean
have hkey : D * ((n : ℤ) - 1) = D * ((n₁ : ℤ) - 1) + D * ((n₂ : ℤ) - 1) + D := by
  rw [show ((n : ℤ)) = n₁ + n₂ from hsum.symm]; ring
linarith [hkey]   -- linarith reads the rest from context
```

`linarith` then treats each `D * (·)` as its own atom linked by the one linear equation, and
the proof is linear. Concrete instance: the four `|C|=0/1` cut-decomposition lower-bound arms
in `case_cut_edge_realization` / `case_cut_edge_realization_gp` (`Theorem55.lean`, Phase 22l
follow-up) — swapping `nlinarith` for this dropped `_gp` from 13.8 s→3.7 s and removed the
project's last `maxHeartbeats` override. **Profile first** (`trace.profiler` /
`lean_profile_proof`): if `linarith.detail: linearFormsAndMaxVar` dominates an `nlinarith`,
this is the fix. (A `(deterministic) timeout at whnf/isDefEq` at some unrelated cheap line is
a red herring — it's just where the heartbeat budget ran dry; profile to find the real cost.)

## 18. Distinct `k`-subsets of an LI family give LI exterior-power elements

To prove that two grade-`k` extensors built from *overlapping* `Fin k`-tuples (e.g. the
first `k` and last `k` of `k+1` independent panel vectors) are linearly independent, do **not**
hand-roll a left-multiplication / isolation argument. That works at `k = 2` (for independent
`a, b, c`, left-join `s • (a ∨ b) + t • (a ∨ c) = 0` with `c`, then with `b`: each join kills
one cross term) but does not generalize — the general fact is one mathlib lemma.

**Pattern.** Each `k`-extensor is `ExteriorAlgebra.ιMulti_family ℝ k v s` for a `k`-subset
`s : Set.powersetCard (Fin (k+1)) k` (via `ofFinEmbEquiv` of an `OrderEmbedding` —
`Fin.castSuccOrderEmb` is `{0,…,k-1}`, `Fin.succOrderEmb` is `{1,…,k}`).
`exteriorPower.ιMulti_family_linearIndependent_field` gives LI of the *whole* `powersetCard`-
indexed family from `LinearIndependent ℝ v`; `.comp _ hidx_inj` restricts it to the
two-element `Fin 2 → powersetCard` selection (`![s₁, s₂]`, injective iff `s₁ ≠ s₂`).

```lean
have hfam := exteriorPower.ιMulti_family_linearIndependent_field (K := ℝ) (n := k) (v := v) hvli
have hpair := hfam.comp ![s₁, s₂] hidx_inj      -- LI of the two chosen subsets
```

Three glue facts close it: `s₁ ≠ s₂` reduces to embedding inequality via
`Set.powersetCard.ofFinEmbEquiv.apply_eq_iff_eq` (then evaluate both at index `0`);
`(ιMulti_family ℝ k v (ofFinEmbEquiv f)).val = extensor (v ∘ f)` via
`ιMulti_family_apply_coe` + `ExteriorAlgebra.ιMulti_family` (an abbrev) +
`ofFinEmbEquiv.symm_apply_apply` + `rfl`; and the `⋀^k`→`ScrewSpace k` carrier transport is
the `LinearMap.linearIndependent_iff` idiom (§7-adjacent: the injective
`(⋀^k …).subtype ∘ₗ (ScrewSpace.equivExteriorPower k)`, `ker = ⊥`). Concrete instance:
`exists_linearIndependent_extensor_pair_perp_grade` (`PanelLayer.lean`, Phase 23a Leaf 1b),
the general-grade replacement for the `k = 2` isolation argument.

## 19. Re-orienting a proportionality `c • x = y` into `c⁻¹ • y = x`

A line-proportionality engine like `exists_smul_eq_of_mem_range_map_subtype_grade` returns
`∃ c, c • x = y` with the *nonzero* member as `x`. When the downstream consumer wants the
*other* orientation `∃ c', c' • y = x` (e.g. CHAIN-4's discriminator rewrites the panel-meet
into a multiple of the point-join, but the engine made the point-join the nonzero generator),
the scalar is invertible (both members nonzero ⟹ `c ≠ 0`), and the clean close is the
**equation-level** rewrite:

```lean
obtain ⟨c, hc⟩ := …                          -- hc : c • x = y
have hcne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hyne hc.symm
refine ⟨c⁻¹, ?_⟩
rw [inv_smul_eq_iff₀ hcne]; exact hc.symm     -- goal c⁻¹ • y = x ↦ y = c • x
```

**Do not** reach for `rw [← hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]`. On `⋀`-subtype
elements (`⟨extensor _, _⟩ : ⋀[ℝ]^k …`) the nested-`•` `rw` chain silently fails to find the
`?a • ?b • ?c` pattern — even a literal `show c⁻¹ • c • ⟨extensor …⟩ = …` of the displayed
term reports "did not find an occurrence", and `module` mis-atomizes `c • x` and reduces the
goal to `c⁻¹ = 0`. `inv_smul_eq_iff₀` sidesteps the nested-smul matching by rewriting the
whole equation instead. Concrete instance:
`extensor_join_proportional_complementIso_meet` (`MeetHyperplanes.lean`, Phase 23b CHAIN-3 (h-4)).

**Companion: pushing a *functional* through `c • x`.** The dual problem — closing
`r (c • x) = 0` from `r x = 0` (or `c • r x`) — has the same `rw` failure: `rw [map_smul]`
reports "did not find `?f (?c • ?x)`" when `x`'s type is reached through an `abbrev`'d
carrier (`ScrewSpace k = ⋀[ℝ]^k …`), because the smul instance on `x` and the one
`r.map_smul` carries (through `r`'s domain `ScrewSpace k`) are defeq-but-distinct instances.
Even a *concrete* `have hsmul := r.map_smul c x; rw [hsmul]` fails on the identical-printing
pattern. Close with the **term** `exact (r.map_smul c _).trans (by rw [hC, smul_zero])` — term-mode
`exact` unifies the smul instances up to defeq. Concrete instance:
`exists_complementIso_ne_zero_of_homogeneousIncidence_gen` (`Claim612.lean`, Phase 23b CHAIN-4d).

## 20. Proving a fact about an explicit small graph via iterated `⊔`-with-star `0`-extensions

When a fact needs an explicit named graph on `k` distinct vertices (e.g. "`K₅` minus an edge is
independent"), don't build the graph as one big `fromEdgeSet` literal and case-bash its
`incidenceSet` / `neighborSet` against the whole edge list. Build it instead as the
left-associated chain `⊥ ⊔ star₁ ⊔ star₂ ⊔ … ⊔ starₙ`, where
`starᵢ := fromEdgeSet ((fun u => s(vᵢ, u)) '' (↑Tᵢ : Set V))` attaches one fresh vertex `vᵢ` on its
star to a `Finset` `Tᵢ` of already-placed vertices. Two small reusable lemmas carry the whole
construction:

- a **step lemma**: given the target property for `H'.edgeSet` and `H'.incidenceSet v = ∅` (`v`
  isolated in `H'`), attaching `v`'s star (`v ∉ T`, `|T| ≤ 3`) keeps the property — here,
  `zero_extension_indep_iff_of_degree_le_three`'s `.mpr` direction. `H.incidenceSet v = star.edgeSet`
  and `H'.edgeSet`/`star.edgeSet` disjoint (every edge of `H'` misses `v`, every edge of `star`
  contains `v`) give `(H' ⊔ star).deleteIncidenceSet v = H'` for free.
- an **isolation-propagation lemma**: `H'.incidenceSet x = ∅`, `x ≠ v`, `x ∉ T` ⟹
  `(H' ⊔ star).incidenceSet x = ∅`. Without it, each later step's isolation hypothesis would need
  a fresh case-bash against the whole accumulated edge set instead of one line referencing the
  previous step.

**Sym2-orientation trap.** State the target edge-set literal in the *same* orientation the
construction naturally produces (`s(u₂, u₁)` for the star attaching `u₂` to `u₁`, not the more
"readable" `s(u₁, u₂)`) — `Sym2.mk`'s two orderings are only *propositionally* equal
(`Sym2.eq_swap`, a real `Quot.sound`, not `rfl`), so matching orientation up front turns the final
identification into a plain `Set.image`/`Finset.coe` unfold followed by `ext` + `tauto`, instead of
a swap-heavy case bash.

Concrete instance: `SimpleGraph.indep_k5_sub_edge` (`JacobsZeroExtension.lean`, Phase 32 S4), with
reusable steps `indep_zero_extension_star` / `incidenceSet_sup_star_eq_empty`.
See FRICTION [idiom] *Pushing a functional through a `c • x` on an `abbrev`'d carrier…*.

## 21. `simp_all` in a big-hypothesis proof is a heartbeat multiplier — close the goal only

Inside a proof whose context carries large carrier-typed hypotheses (e.g. `⋀[K]^k`-valued
`Ω`/`Φ`/`hkills`/`hmem` over a generic field `K`), a `simp_all` used to discharge a *trivial* side
goal re-simplifies **every** hypothesis, so its cost scales with the whole context, not the goal.
This was the sole driver of the project's last two `maxHeartbeats 400000` overrides (`Meet.lean`,
Phase 33 `ℝ→K` sweep): profiling showed `complementIso_smul_eq_extensor_join` spent ~80 % in one
`(by intro j; fin_cases j <;> simp_all)`, *not* the "diffuse, no single `whnf` site" the in-source
comment claimed (docstrings are not evidence — profile).

**Fix — simplify only the goal.** Replace `simp_all` with a `simp only` naming the exact rewrites,
then close with the hypotheses:

```lean
-- goal: ∀ j : Fin 2, (b.toDual (![pi, pj] j)) c = 0   (b := Pi.basisFun …, from a lemma app)
by simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
   exact ⟨hi_u, hj_u⟩
```

Three interacting gotchas the swap must clear:
- **`fin_cases j` leaves `⟨0, ⋯⟩`/`⟨1, ⋯⟩`** (`Fin.mk`, not the `OfNat` literal), which
  `Matrix.cons_val_zero`/`_one` do **not** match. Rewrite the `∀ j : Fin 2` with
  `Fin.forall_fin_two` instead — it yields `P 0 ∧ P 1` at the literals those lemmas fire on.
- **A `set`-bound basis** (`b := Pi.basisFun …`) is not syntactically `Pi.basisFun …`, so a goal
  produced by a lemma application (which names `Pi.basisFun` on the nose) is **not** rewritten by a
  `b.toDual …` hypothesis under `simp only`. Close with `exact` — it matches up to the cheap
  `b`-let defeq.
- Confirm the override is gone with a **real reverted build**, never wall-clock (Phase-22j lesson);
  the whole-theorem `whnf` timeout line is a red herring (§ 17).

When the hot step is instead a **context-free** `have` (a fact using none of the proof's locals),
**extract it to a top-level lemma** so its elaboration cost lives on its own budget — this took
`complementIso_extensor_mem_range_map_subtype` to default (extracting the reusable
`exteriorPower_map_two_extensor`). Together the two fixes dropped the project to **zero
`maxHeartbeats` overrides**. See FRICTION [resolved] *`simp_all` in a proof with big carrier-typed
hypotheses is a heartbeat multiplier*.

## 22. Transport a span-membership along a `LinearEquiv` — linear combination, not `Submodule.map_span`

`g q ∈ Submodule.span K (Set.range (fun i => g (p i)))` from `q ∈ Submodule.span K (Set.range p)`,
with `g : V ≃ₗ[K] W`, looks like a `Submodule.map_span` + `Submodule.mem_map_of_mem` job, but
`Submodule.map`/`map_span` force the **`LinearMap`** coercion `⇑↑g`, while `Set.range_comp` and a
`fun i => g (p i)` witness produce the **`FunLike`** coercion `⇑g` — defeq but *syntactically*
different, so the final `exact`/`rw` fails on `⇑↑g ∘ p` vs `⇑g ∘ p`. Skip the coercion whack-a-mole
and expand the membership instead:

```lean
obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hq
rw [map_sum]
refine Submodule.sum_mem _ fun i _ => ?_
rw [map_smul]
exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
```

`map_sum`/`map_smul` push `g` through the finite combination and `⟨i, rfl⟩` lands each `g (p i)` in
the range by `rfl` (defeq, no coercion form to match). Sibling gotcha for the *extensor* side of the
same transport: `extensor (⇑g ∘ p) = extensor (fun i => g (p i))` does **not** close by `rw`'s
terminal (reducible) `rfl` — append `Function.comp_def` to the `rw` chain to normalize `⇑g ∘ p` to
the `fun`-form. Both from `hasPencilPanelRealization_mapExtensor_screwEquivOfLinearEquiv`
(`Molecule/Pencil/Arms.lean`, Phase 39 W3-L4).

**The set-image variant** (same cause, cheaper fix). When the span's generating set *is* already an
image — `span K (f '' s)` — `Submodule.span_image` / `Submodule.map_span` still only fire when the
image's function is syntactically the bundled coe `⇑g` of a `LinearMap`. A generating set written
with an **unbundled** project function (a lambda `fun r => hingeRow u v r`, an `f ∘ p`, a
`LinearEquiv` fun-coe) does not match, `rw`'s keyed matching will not look through the defeq, and the
error is the unhelpful *"did not find pattern"*. Rewrite the function to the bundled form first:

```lean
rw [Set.image_congr' (fun r => hingeRow_eq_dualMap u v r),   -- lambda ↦ ⇑(screwDiff u v).dualMap
  Submodule.span_image, Submodule.span_eq]                   -- span (⇑g '' ↑p) = p.map g
```

`Set.image_congr' : (∀ x, f x = g x) → f '' s = g '' s` is the whole bridge (one `rw` argument,
supplied by the `rfl`-lemma that names the bundled form), and `Submodule.span_eq` collapses
`span K ↑p` back to `p` when the image was taken over a submodule's coercion. This beats writing an
`ext` + `Set.mem_image` set-equality by hand, which is what the pre-`jointRows` occurrences in
`Molecular/RigidityMatrix/Bricks.lean` do. From `span_jointRows_eq_map_dualAnnihilator`
(`Bricks.lean`, Phase 39 item-6 Layer B).

## 23. Build a GL automorphism mapping one independent pair to another — compose two frame maps

To produce `g : (Fin (k+2) → K) ≃ₗ[K] (Fin (k+2) → K)` sending prescribed independent vectors
`x₀ ↦ y₀`, `x₁ ↦ y₁` (a positioning/repositioning argument — making the two ends of a cut edge
mutually incident in Phase 39, Case-I glue in W4), don't hand-roll `Module.Basis.span` + `Basis.equiv` +
`Submodule.exists_linearEquiv_restrict_eq` (subtype/index bookkeeping). Use the landed
`exists_linearEquiv_basisFun_pair` (`MeetHyperplanes.lean`) twice — it maps the *standard* basis
`e₀, e₁ ↦ n 0, n 1` — and compose:

```lean
obtain ⟨g₁, hg₁0, hg₁1⟩ := exists_linearEquiv_basisFun_pair (k := 2) ![x₀, x₁] hLIx  -- e_i ↦ x_i
obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_linearEquiv_basisFun_pair (k := 2) ![y₀, y₁] hLIy  -- e_i ↦ y_i
set g := g₁.symm.trans g₂     -- g x_i = g₂ (g₁.symm x_i) = g₂ e_i = y_i
-- extract: g x₀ = y₀ via `g₁.symm x₀ = basisFun 0` (rw [← hg₁0, g₁.symm_apply_apply]) then hg₂0
```

Gotchas: (a) `exists_linearEquiv_basisFun_pair` returns `g (basisFun i) = ![x₀,x₁] i`; clean the RHS
with `simp only [Matrix.cons_val_zero, Matrix.cons_val_one]`. (b) `linearIndependent_fin2` fixes the
*order*: `LinearIndependent K ![u, v] ↔ v ≠ 0 ∧ u ∉ span{v}` (first vector ∉ span of second) — when
your independence fact is the other way round, swap with `LinearIndependent.pair_symm_iff`. (c) the
contragredient of `g` (the `h` with `g x ⬝ᵥ h y = x ⬝ᵥ y`, packaged as an `≃ₗ`) is
`Matrix.toLinearEquiv' ((toMatrix' g)⁻¹ᵀ)`; get its `Invertible` instance via
`Matrix.invertibleOfIsUnitDet` + the field fact `isUnit_iff_ne_zero` (no `IsUnit.ring_inverse`
lemma). All from `exists_reposition_planes` (`Pencil/EveryDimension/TwoPencil.lean`) and
`exists_contragredient_linearEquiv` (`Pencil/EveryDimension/ReductionCases.lean`); first met in Phase 39 W3-L4, in a
`K⁴` form of the first that Phase 45d deleted with its node's second statement.

## 24. Need a conjunction hypothesis both destructured *and* passed whole to a sibling lemma — use `.1`/`.2.1`/… projections, not `obtain`

`obtain ⟨h1, h2, …⟩ := hWF` (or `rcases`) **clears `hWF` from context** once it destructures it —
fine when nothing downstream needs the packaged hypothesis again, but a real trap when a later step
in the *same* proof calls a sibling lemma expecting the whole thing (e.g. assembling
`HasPencilPanelRealization` from a `PencilChartWF` witness while *also* calling
`hasCoplanarPanelRealization_pencilChartFramework hWF` for its coplanar half): the second use fails
*"unknown identifier `hWF`"*. Fix: don't destructure — pull each conjunct via nested projections
instead (`have hHubSel := hWF.1`, `have hHubLI := hWF.2.2.1`, …), leaving `hWF` itself untouched for
reuse. Projection notation sees through an arbitrary `Prop`-valued `def` unfolding to nested `And`
(no need to `unfold` first) — the same transparency `obtain`/`rcases` rely on, just non-destructive.
(Phase 39 W5-L2 remainder, `hasPencilPanelRealization_pencilChartFramework` /
`isNondegPencilRealization_pencilChartFramework_of_pencilChartWF`, both since deleted.)

The same trap bites `rintro`/`obtain` on a **membership hypothesis you also want to keep whole**
(e.g. `e ∈ G.crossingEdges f` unfolds to `e ∈ E(G) ∧ ∃ x y, …`, and a later step needs `e ∈
G.crossingEdges f` itself, not just its pieces): `rintro e ⟨heG, x, y, hlink, hxy⟩` or `obtain
⟨…⟩ := he` both clear `he`. Wrapping the scrutinee in `id` breaks the syntactic match that makes
`rcases`/`obtain` clear a bare local hypothesis, so `obtain ⟨heG, x, y, hlink, hxy⟩ := id he`
destructures while leaving `he` untouched for reuse (`Graph.deficiency_induce_le_of_ear_of_merge`
and `Graph.splitOff_deficiency_le_of_eq_left`, `Induction/SplitOffDeficiency.lean` /
`Lifted/ChainRank.lean`, Phase 40h B2).

## 25. "Injective near `q₀`, with a polynomial inverse" — left-multiply by a left inverse at `q₀`, not a nonzero minor

The textbook route to "a matrix of polynomials `A(q)`, injective at `q₀`, stays injective on a
Zariski-open set, with a polynomial (Cramer) inverse there" picks a nonzero maximal minor at `q₀`.
In Lean that needs "rank = size of the largest nonzero minor", which mathlib lacks, plus row/column
subtype bookkeeping. Instead take a **constant** left inverse `H` of `A(q₀)`
(`LinearMap.exists_leftInverse_of_injective` on `A(q₀).mulVecLin`, then `LinearMap.toMatrix'`;
`H * A(q₀) = 1` by `← toMatrix'_toLin'`, `← toMatrix'_comp`, `toLin'_apply'`, `toMatrix'_id`).
Then `S(q) := H.map C * A` is square and polynomial with `S(q₀) = 1`, so `det S` is a polynomial
nonzero at `q₀`; off its zero set `S(q)`, hence `A(q)`, is injective
(`Matrix.mulVec_injective_iff_isUnit`), and `adj S(q)` gives Cramer solutions
(`Matrix.adjugate_mul`). Push `MvPolynomial.eval q` through with `RingHom.map_det`,
`RingHom.map_adjugate`, `RingHom.map_mulVec`, `Matrix.map_mul`. For a kernel (not an injective map)
first stack a projection onto `ker A(q₀)` under `A(q₀)` (`Matrix.fromRows`) to make it injective.
Worked example: `Matrix.exists_mvPolynomial_section_mulVec_eq_zero`
(`CombinatorialRigidity/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean`, Phase 40b C1b; FRICTION
*`Matrix.exists_mvPolynomial_section_mulVec_eq_zero`*).

## 26. This mathlib bump deprecated several familiar names: `push_neg` → `push Not`, `if_pos`/`if_neg`/`dif_pos` → `ite_eq_left`/`ite_eq_right`/`dite_eq_left`, `LinearEquiv.ofLinear` → `LinearEquiv.ofLinearMap`

Mathlib's negation-pushing tactic is now implemented as a thin wrapper: `Mathlib.Tactic.Push`
defines a generic `push <head> [at loc]` combinator (the same machinery backs `push_cast`), and
`push_neg` survives only as a deprecated macro for `push Not`. `push_neg at h` still elaborates,
but the build then carries a `deprecated` warning — not warning-clean, per the build-gate rule in
`CombinatorialRigidity/CLAUDE.md`. Write `push Not at h` directly (and `push Not` in `conv` mode,
where `push_neg` is deprecated the same way). (FRICTION *`push_neg` is deprecated…*, Phase 40b
CARRIER C5′.)

The same bump deprecated the `if`/`dif`-opening lemmas: `if_pos`/`if_neg` (on `ite`) give way to
`ite_eq_left`/`ite_eq_right`, and `dif_pos` (on `dite`) to `dite_eq_left` — same statements (`c →
ite c a b = a`, `¬c → ite c a b = b`), each just a rename (`rw [if_pos h] at hl` → `rw [ite_eq_left
h] at hl`; a `simp only [sel, dif_pos hv]` unfolding a `let`-bound `dite` → `simp only [sel, hv,
↓reduceDIte]` or `simp only [sel, dite_eq_left hv]`). `LinearEquiv.ofLinear` is deprecated for
`LinearEquiv.ofLinearMap` too (same arguments, since 2026-06-23). The rename recurred three times
independently — Phase 40b CARRIER C1b and C4, then `40-factor`'s open spike — before it was worth
this entry; grep a freshly-bumped file for the old names rather than waiting to hit each call site
in turn. (FRICTION *`if_pos` / `if_neg` / `dif_pos` are deprecated in this mathlib…*, merged from
two entries.)

## 27. `change <verbose unfolded type>` before a `rw` chain — `simp only [localName]` unfolds a `set`/`let`-bound local directly

A `change P` whose only job is to unfold a `set`-bound structure literal (`set F := { graph := G,
supportExtensor := supp }`) or a bare `let` (`set FH := { … }`, no `with h`) one step, so a
following `rw [hsupp_e, …]` can see `supp e` instead of the opaque `F.supportExtensor e`, almost
always has a one-line replacement: **`simp only [F]`** — passing the local variable's own name,
not an equation — unfolds it (structure-eta and the projection-of-literal iota-reduce for free),
whether or not `set … with hF` named an equation. This is a *different* mechanism from `simp
only [hF]` rewriting occurrences of the term `hF`'s LHS names (§*rw/unfold chain* above, bullet 6,
covers `rw` hitting a `let`-bound var that `simp only` won't rewrite *elsewhere in a chain*); here
the local's own name is the unfold target, and it is not itself a smell to keep reaching for.
Three recurring `change`/`show` shapes turned out to have an even better fix — a named bridge
lemma, so no `simp only` guesswork is needed at all:
- `V(G.induce S).ncard = …` unfolded by hand → `rw [Graph.vertexSet_induce, …]`
  (`V(G.induce S) = S`, already in the tree via `Graph.vertexSet_induce`).
- `show (∃ a b, G.IsLink e a b) from ⟨u, v, hl⟩` fed to a `simp`/`rw` list as an inline fact → 
  `Graph.exists_isLink_of_mem_edgeSet hl.edge_mem` (`hl : G.IsLink e u v`), letting the exact
  existential statement be inferred instead of written out.
- `change LinearIndependent K (fun w : ↥s => f ↑w)` to unfold a `LinearIndepOn K f s` goal (or the
  reverse, to state one) → `rw [← linearIndependent_set_coe_iff]` /
  `rw [linearIndependent_set_coe_iff]`.
**Verify by real edit, not by the MCP's displayed goal**: `lean_goal`/`lean_multi_attempt` pretty-
print an already zeta/iota-reduced goal even when the underlying term still carries the un-reduced
redex a `change` is needed to clear, so a candidate `dsimp only`/`simp only []` can misreport "made
no progress" against a `change` that is genuinely load-bearing, and vice versa. Edit the file and
read `lean_diagnostic_messages` for the ground truth. (Phase 40-cleanup B6a, the Pencil `change`/
`show` sweep, `Molecule/Pencil/{Base,Statement,X0,Pair,Pair2,Reseed,Steer,Chart}.lean`.)

A `change`/`show` unfolding a plain (non-`set`-bound) `def` — `G.rigidContract H r`,
`pencilNormalOfPicture q z sel v` — has the same one-line fix without a `set`-local in sight:
**`rw [Def, …]`/`simp only [Def, …]` with the bare declaration name** unfolds it via its
auto-generated equation lemma, exactly like `simp only [F]` above for a `set`-bound local; chain
the usual follow-up lemma (`Graph.map_isLink`, `dotProduct_cross₃`, …) in the same call. The same
mechanism runs in reverse to **fold** a raw expression back into a named `def`: after
`exists_eq_ciSup_of_finite` produces `hf : G.partitionDef n f = ⨆ f : {f // f u = f v},
G.partitionDef n f.1`, `rw [← Graph.deficiencyMerged] at hf` recognizes the `iSup` as
`deficiencyMerged`'s own body and folds it, no `change`/`show` needed. (Phase 40-cleanup B6b,
`Lifted/{ContractionCurve,LiftedPicture,SmallerGraphs}.lean`,
`Induction/SparseDeficiency.lean`.)

**A genuine keep: a bundled morphism's `{ toFun := …, map_add' := ⋯, … }` structure literal,
applied, then the argument gets `rw`'n.** Unlike the bundled-vs-unbundled gap `CLEANUP.md` §B
names (`RingHom.mapMatrix_apply`, `LinearMap.coe_mk`, `DFunLike.coe_fn_eq`, …), this shape resists
*every* substitute: `simp only []`/`dsimp only` report "made no progress" (the anonymous-
constructor elaboration of a structure with a parent `extends` doesn't match `LinearMap.coe_mk`'s
literal `LinearMap.mk` pattern), and even when a `simp only [hφ, LinearMap.comp_apply, …]` chain
*does* unfold the outer application, a later `rw` at a value threaded through a dependent field
(e.g. a `ScrewSpace.mk (extensor …) (extensor_mem_exteriorPower _)` second-argument proof whose
*type* mentions the value) fails with "motive is not type correct" — `kabstract` can't see the
value inside an opaque auto-generated field proof to abstract it uniformly. `change`/`show` sidesteps
both failure modes by asking the kernel for defeq directly, without either the
coercion-syntax mismatch or the dependent-motive walk. Keep the `change`, reason **coe-defeq**;
don't spend a second round trying another simp set. (Phase 40-cleanup B6b, `Lifted/LiftingPlanes.lean`,
and two sites in a since-deleted file — all three ScrewSpace/`LinearMap`-carrier terms.)

**`simp only [F]` can over-reduce a piecewise `let`/`set` whose branches compare the bound
argument to itself — use `dsimp only [F]` instead.** When the unfolded body is a nested
`if w = c₁ then … else if w = c₂ then … else …` and the call site instantiates `w := c₁` (so one
branch's condition becomes a literal `c₁ = c₁`), `simp only [F]` doesn't stop at unfolding `F`: its
built-in reflexivity simp-proc also closes that condition to `True` (invisibly, since no lemma name
for it appears in the `simp only` list), which a following `rw [ite_eq_right …, ite_eq_left rfl]`
chain can no longer match (`ite_eq_left rfl` expects `if ?a = ?a then … else …`, not `if True then
… else …`) — a real elaboration failure, confirmed via `lean_diagnostic_messages`, not a `lean_goal`
display artifact. `dsimp only [F]` unfolds `F` the same way without invoking any simp-proc, leaving
the literal `if w = c₁ then …` pattern intact for the `rw` chain that follows. (Phase 40-cleanup
B6c, `Lifted/ChainRank.lean`'s `earExtend_mem_liftingSpace`, the piecewise `let z := fun w => if w ∈ V₁ then …
else if w = x ⟨0, …⟩ then … else if w = x ⟨k - 1, …⟩ then … else if w ∈ Set.range x then … else 0`.)

## 28. A set equality consumed only by a monotone conclusion — prove the one inclusion

When a set equality `s = t` is proved only to carry a fact that is antitone in the set
(`LinearIndepOn K f t → LinearIndepOn K f s`, `Set.Finite`, an `ncard` upper bound), prove `s ⊆ t`
and close with `.mono`. The reverse inclusion is dead weight, and it often needs a case analysis of
its own. `Pair2.lean`'s two pendant producers each proved `G.closedHubNbhd v = (G.induce
V₁).closedHubNbhd v` by `ext; constructor` and rewrote, about 25 lines a site; `(hnd₁.2.2.1 v
hv).mono ?_` with the forward inclusion alone takes about 12, and the `deg u_c = 3` producer drops
an `H`-degree computation only the reverse direction used. The shape is the one in FRICTION *A
small witness's per-vertex facts, hand-rolled where one global fact restricts* (computing a closed
neighbourhood exactly, only to restrict an independence to it). (Phase 40-simplify 10l.)

## 29. A nonzero polynomial from a nonzero value — `ne_zero_of_map`

To get `P ≠ 0` from `hP : MvPolynomial.eval q P ≠ 0` (any `ZeroHomClass` map in place of `eval q`),
write `ne_zero_of_map hP`. The project's older form, `fun h => hP (by rw [h, map_zero])`, works as a
`have` with a stated type, but not as an argument whose type is not yet known: in
`MvPolynomial.exists_eval_ne_zero (mul_ne_zero (fun h => …) (fun h => …))` the `rw` runs before
`mul_ne_zero`'s factors are fixed, and fails with *"Invalid rewrite argument: The pattern to be
substituted is a metavariable"*. `ne_zero_of_map` needs no stated type, so the common non-root of a
product takes one line:
`MvPolynomial.exists_eval_ne_zero (mul_ne_zero (ne_zero_of_map h₁) (ne_zero_of_map (h₂ f hf)))`
(`hasNonparallelFullRankRealization_of_generic`, `GenericityDevice.lean`; Phase 41b, item 4b).
About thirty sites keep the lambda form inside a typed `have`, which is fine.

## 30. Match the list recursor to which end the fold's base case sits on

A `List.foldr` whose invariant is anchored at the *tail* inducts with `cons` + `generalizing`: the
IH recurses over the shifted chain `F (· + 1)`. A `List.foldl` (accumulating, ascending) whose
invariant is anchored at *index 0* is the opposite. Induct with `List.reverseRec` (cases `nil` /
`append_singleton rest b ih`), peeling the **last** element, and do **not** generalize the chain
family: index 0 stays pinned, and only the suffix grows. In the `append_singleton` step,
`rw [List.foldl_append]` splits off the last step; the inner fold over `rest` lands by `ih`, its
steps re-indexed off `rest ++ [b]` with `List.getElem_append_left`; and the peeled last element
resolves with bare `simp` (`(rest ++ [b])[rest.length] = b`).

From `BodyHingeFramework.wstep_foldl_mem_span_rigidityRows` (`CaseIII/Relabel/`, Phase 23b), whose
`foldr` sibling, since deleted, ran the other way. The rule was an index-only §20 with no body
section until HOMES task 3 gave it this one. See FRICTION [idiom] *A `List.foldl` whose induction
base case lives at index `0`…*.
