# blueprint/AUTHORING.md — prose & editorial conventions (read on demand)

The prose-writing and editorial half of the blueprint authoring conventions,
split out of `blueprint/CLAUDE.md` so that always-loaded manual stays focused
on every-touch forward-mode mechanics (the red/green node encoding, static
checks, builds, file layout). **Read this when writing or revising a blueprint
chapter** — adding nodes, prose proofs, citations, or deciding what merits an
entry. It is *not* auto-loaded (it is a plain reference like `RENDERING.md` /
`SETUP-AND-PITFALLS.md`); `blueprint/CLAUDE.md` *Authoring conventions* points
here.

For the node-annotation mechanics (`\lean{}` / `\leanok` / `\uses{}` order,
the sorry-blocked red-node convention) and the carleson-style baseline this all
follows, see `blueprint/CLAUDE.md` *Authoring conventions*.

## Authoring conventions (prose & editorial)

### Label prefixes

Use semantic prefixes consistently:
- `def:` for definitions
- `lem:` for lemmas
- `thm:` for theorems
- `cor:` for corollaries
- `prop:` for propositions
- `sec:` for sections
- `rthm:`, `rlem:`, `rprop:` for restated statements, which are not nodes (below)

This makes `\Cref{}` output read naturally
("Definition 1.2", "Lemma 3.4") thanks to `cleveref`.

**Restated statements** (settled at Phase 45a slice 3, `../notes/Phase45-design.md` §7 Q1). A
displayed statement whose node lives in another chapter, such as a result recalled in a
preliminaries section or restated in plainer words, uses `restatedtheorem`, `restatedlemma` or
`restatedproposition` (`preamble/common.tex`). The dependency graph collects only the five node
environments (plastexdepgraph's default `thms`), so a restated statement is not a node: it carries
no `\lean`, `\leanok` or `\uses`, and the sentence after it names its node with a `\cref`. Its
`\label`, if any, takes the prefix `rthm:`, `rlem:` or `rprop:`. A statement is restated, not
moved, unless the PI moves its node.

### Cross-references

Use `\cref{...}` / `\Cref{...}` (cleveref), never bare `\ref`. Both
`print.tex` and `web.tex` load cleveref with `capitalize`, so
`\Cref{lem:foo}` produces "Lemma 1.2" with the right capitalization.

### Citations

The blueprint loads a BibTeX bibliography from `src/bibliography.bib`
in both entry points (`print.tex`, `web.tex`) with the `amsalpha`
style. Cite published work with `\cite{key}`, combining multiple
citations with comma separation: `\cite{tayWhiteley1985,jordan2016}`.

Key convention: `firstAuthorYear` for single-author works
(`laman1970`), camelCased authors for multi-author works
(`tayWhiteley1985`, `graverServatiusServatius1993`). Match what's
already in `bibliography.bib`.

Top-level `CLAUDE.md → Referencing prior work` has the accuracy bar.
For the blueprint specifically:

- **Before adding a new bib entry**, verify title, authors,
  journal/series, volume, year, and page range against a primary
  source — DOI landing page, publisher metadata, or NASA ADS for
  older journals. Don't copy from second-hand citations without
  cross-checking.
- **Match attribution to who proved it.** Credit an argument to
  whoever first gave it, not to the paper that made it explicit, and
  when the modern presentation matters, name it as well: *"Laman's own
  proof uses the moves implicitly, as Tay and Whiteley 1985 observe
  (p.~39). Their §3 makes the argument explicit, and we follow the
  presentation of Jord\'an 2016 (§2.2)"* (`chapter/intro.tex` is the
  canonical example).
- **Verify any §N pointers** — §N must exist in the cited work and
  contain what you claim. Drop the section pointer rather than
  guess.

`leanblueprint pdf` (CI) and `inv bp` (local) drive `latexmk`, which
runs `bibtex` and produces `print/print.bbl`. `inv bp` also copies
that file to `src/web.bbl` so the subsequent `inv web` plastex run
renders the bibliography page and resolves in-prose `\cite{}`s. Both
formats use the same `amsalpha` style, so labels like `[TW85]`,
`[Jor16]` are stable across formats.

### What to include vs. skip

**Be selective.** The blueprint is a reader's doc for a human
audience, not a 1:1 mirror of the Lean. A typical Lean file has
many small declarations that don't merit a blueprint entry. The
default presumption is *exclude*; only include declarations that
clear one of the bars below.

- **Include**:
  - Definitions of project-level concepts (`IsSparse`, `IsLaman`,
    `IsTight`, `IsTightOn`, etc.).
  - Theorems that a reader would name out loud
    (e.g. "Laman's theorem", "tight-subset union closure").
  - Lemmas with non-trivial mathematical content used at a phase
    boundary or feeding a main theorem.
- **Skip**:
  - Pure tautologies that follow immediately from a definition
    (e.g. `edgesIn_subset_edgeSet` is just `A ∩ B ⊆ A`).
  - Constructors / accessors whose only job is to absorb
    `Sym2`-membership or And-projection boilerplate
    (e.g. `mk_mem_edgesIn`, `IsLaman.isSparse`,
    `IsLaman.edgeSet_ncard`). The fact they prove is already legible
    from the type signature.
  - Mirror lemmas under `CombinatorialRigidity/Mathlib/` — these are
    upstream-eligible facts about `Sym2`, `Set.ncard`, etc., not
    project results. They belong upstream, not in the blueprint.
  - Small bridge / glue lemmas whose names or statements are likely
    to change as the API stabilizes. These are also the highest-
    churn artefacts, and blueprinting them means re-editing the
    blueprint on every Lean refactor.
- **Group**: closely related corner cases under one `\begin{lemma}`
  with multiple comma-separated names in `\lean{...}` (see
  `lem:edgesIn-corners` in `sparsity.tex`).
- **Phase-N-prep lemmas that live in Phase-M files** still belong
  in the chapter for **file M**, not phase N. The blueprint reader
  cares about the formal landscape (which file holds what), not
  about which agent-session added a given lemma.

Heuristic that captures most of the above: *if the lemma's name or
statement is likely to change as the API stabilizes, that's a sign
it's churn-prone internal infrastructure — skip it.* See
`blueprint/DESIGN.md` for the rationale.

**A computation in an expository chapter** (a source proof that reads "a minor equals ±1"): argue
it by hand when that fits a paragraph and every step can be checked from the text (name the
vectors, the map, the determinant), checked against the formal proof first; otherwise cite the
node and say it is a computation (Phase 45a, `rlem:pencil-theorem-polygons`).

#### Narrative-bridge corollaries (the `@[deprecated]` shim pattern)

A hybrid between *Include* and *Skip*: a corollary worth naming as a
consequence for the project's central object (e.g. a Laman-specialised
form of a sparse-level theorem) but whose Lean version is a one-line
composition with **no downstream caller**. Prose-only invites silent
drift; a normal lemma proliferates API that competes with the general
form. The pattern: keep it a full `\begin{corollary}` with `\lean{}` +
`\leanok`, and formalize the Lean shim under `@[deprecated <general-form>
+typeChanged (since := "narrative-bridge")]` (a shim specializes its general form, so its
type always differs, and from Lean v4.36 a deprecation whose target has another type warns
unless `+typeChanged` is given) with the intent in its doc-comment — the
build still checks the prose (a rename breaks the shim body), the warning
discourages callsites, the dep-graph greens. (Why the non-date `since`
sentinel: `CombinatorialRigidity/CLAUDE.md` *Engineering conventions*.)
Canonical example: `cor:isLaman-exists-rowIndependent` ↔
`SimpleGraph.IsLaman.exists_rowIndependent_placement`
(`MatroidIdentification.lean`).

**Only when the Lean has zero expected callers.** Most specialized
lemmas (`IsLaman.iso`, `IsGenericallyRigid.card_mul_le_two`, …) are real
API with callers — formalize them eagerly, no `@[deprecated]`. If you
want `@[deprecated]` on a lemma that *has* callers, either refactor them
onto the general form or drop the marker (it's genuine API).

### Proof verbosity

Match the carleson style: one to three sentences of English gesturing
at the argument; a reader wanting the full proof clicks to the Lean.
(Models in `sparsity.tex`: the one-sentence proof of `lem:edgesIn-mono`
up to the two-paragraph proof of `thm:isTightOn-union-inter`.)

**First make Lean as painless as the math; only then add prose asides.**
When a step is harder to formalize than to state, fix the *Lean* first
(better strategy, an upstreamable helper, sharper automation); only if
that fails add a brief aside naming the residual gap. "The Lean is just
verbose" is a smell — friction we accept in the blueprint the next phase
pays for.

**Be honest about formalization cost, both ways.**
- *Omit* (Lean noise invisible to the math): `omega`/`grind`/`simp`
  closes, typeclass elaboration, mathlib glue.
- *Note* (a one-line math step that grew real Lean infrastructure): a
  hand-rolled `Equiv` for a "canonical" move, a named helper standing in
  for a one-step correspondence, a case-split the math wouldn't take —
  one clause, so the prose is a faithful map, not a polished fiction.
- *Don't over-note* (the basis-free anti-pattern): prose narrating *how
  the formalization models* an object ("basis-free, deferring
  coordinatization", "abstract graded piece rather than a basis") is
  changelog, not math. One clause max, and only when the modelling choice
  is load-bearing for a later node; else cut it (it belongs in the Lean
  doc-comment). Phase 18's §2.2–2.4 accreted four such asides — don't
  reintroduce them.

**Cut comparisons with the project's own informal argument** (the PI, 2026-10-03,
at round 3 of the post-Phase-40 cleanup round). A proof never compares itself
with the project's own prior informal argument — a workbook, a design note, an
earlier draft — which the reader has not read and should not need to. A reason
the proof is shaped as it is stays, stated on its own, not as a comparison. So
does an argument that gives more insight but was not formalized: "In cases
where the informal argument might give more insight but we decided not to
formalize it due to technical reasons, it could be worth mentioning as well"
(the PI) — as a short remark or formalization note, naming that reason. A
stronger fact the proof does not need is cut unless a reader would expect it;
then one sentence says the proof needs only the weaker form.

**The carve-out: crux nodes earn full, detailed exposition.**
Terse-by-default is the rule above; the exception is the project's
deliverable of a *fully detailed, self-contained exposition* of
Katoh–Tanigawa's hardest arguments — spelling out the steps the paper
reasonably compresses, so each crux is followable without the authors'
context (a complement to KT's research exposition, not a verdict on it). A
genuinely hard node earns a full, followable prose proof — and which nodes
have earned it (and whether the prose has landed) is tracked in the
cross-phase ledger `../notes/BlueprintExposition.md`.
**Capture-now / write-later:** during a phase, add a one-line ledger entry
whenever a node reroutes/decomposes and surfaces a stable mathematical
insight (the case structure KT states compactly, why a strengthening is forced);
**write** the expanded exposition at phase-close (the broadened blueprint
re-read — top-level `CLAUDE.md` *When this commit closes a phase*), once the
argument is `sorry`-free. The carve-out is for *mathematical* difficulty
about **KT's math**, not our formalization setup — a reroute caused by a
project-side mistake does not earn an entry (the ledger's own header has
the sharpened inclusion criterion + the `(a)/(b)/(c)` flavors).

### Audience & vocabulary

The molecular-conjecture chapters (Phases 17–26) target a specific
reader: **a mathematician working in rigidity theory who knows
Katoh–Tanigawa 2011 but has not carefully studied its proof.** The
audience test for any word or phrase in prose is: *would a rigidity
theorist who has read KT know this term?* If the answer is no — because
it names a Lean identifier, a phase number, a sub-phase code, or a
dependency-graph status rather than a mathematical object — it does not
belong in reader-facing prose. (Adopted at the post-Phase-23 cleanup
round after a survey found process vocabulary throughout the molecular
chapters, including inside headline theorem statements; see
`../notes/Phase23-cleanup.md`.)

**The pencil chapters have a wider reader** (the PI, 2026-11-15, at Phase 45's
open; `../notes/Phase45-design.md` §1, D4): a rigidity theorist who knows
body-hinge and panel-hinge frameworks, Tay and Whiteley's theorem and the
statement of the molecular conjecture, but has **not** studied Katoh and
Tanigawa's proof or this blueprint's earlier chapters. So in the chapter
Phase 45 writes, and in `pencil.tex`, `main-component.tex` and `pencil-d.tex`
as it rebuilds them, the audience test is: *would a rigidity theorist who has
not read KT's proof know this term?* What the text needs from earlier chapters
(the deficiency, the rank count, hinges as lines) is stated in a preliminaries
section and cited, not assumed. A comparison with KT's cases is a remark for
the reader who knows them, never the explanation itself. Dimension three
carries the story (D2). The text is tested by cold reads (the design doc's
§4), not by the writer's re-read.

**Six principles** govern the prose — when writing new text and when
revising existing text alike; each carries one mechanical test. Above
them all (the PI, 2026-10-07, at PROSE round 1's Stop 1): "more than
following rules strictly though, the overriding goal is to make sure the
result is understandable."

**A. Vocabulary & register.** Match the flat, even prose of a published
paper, with Katoh–Tanigawa 2011 as the exemplar (read a few pages under
`.refs/` before revising a chapter). No significance-pointing ("the
heart of", "crucially", "remarkably"), rationed em-dash asides, and no
mechanism metaphors ("feeds", "drives", "fires", "threads", "carries") —
use plain mathematical verbs. Hypothesis names never appear in prose;
declaration names only parenthetically at step boundaries, as addresses.
*Test:* a working mathematician could have written the paragraph, every
sentence still mathematics with its parentheticals deleted.
*Voice and sentences* (the PI, 2026-10-03, at round 3 of the post-Phase-40
cleanup). "Flat" means no hype, not impersonal. Write as KT do: "we" and
"let us" are fine ("we shall construct", "let us first sketch the proof").
An abstract subject standing in for the author ("the proof reaches", "the
step assumes", "call this") is a tell. One idea per sentence: split a
sentence with more than one subordinate clause or more than one
parenthetical `\cref`, and give every "this" or "it" a referent in the
sentence before. Do not answer a question the reader has not asked: a
negative remark ("X is not needed", "the hypothesis enters only here")
stays only where a reader would expect X.
*Objects do not act* (the PI, 2026-12-02, at Phase 45d's first stop, of
"A loop asks nothing of a motion … it joins no two parts of a partition":
"phrasing which makes inanimate mathematical objects or ideas seem like
they're taking actions"). A mathematical object, a condition, a statement
or a step is not the subject of a verb of human action. It does not ask,
want, need, get, take (in the sense of receive), keep, wait, tell, choose,
supply or leave. Say what is true of it: the constraint holds for every
$S$; both ends of a loop are in one part; the hinge of $e$ is a line
through $p$; $K$ must be infinite. Or give the action to "we": "we give
$e$ the hinge", "in step (3) we realize the two sides". The verbs that
mathematicians use of these subjects stay: a map takes, sends and
preserves; an edge joins its ends; lines meet; a condition holds, implies
or requires; a lemma or a theorem gives, shows, states or says; an
operation or a step of an induction removes, contracts or applies; a
section proves, states or treats. *Test:* would Katoh and Tanigawa, or a
textbook, use this verb of this subject? The commonest case is "asks" for
a requirement, 171 times in the chapters at the PI's comment against 17
for "requires": write "requires", "must", "the condition is that", or
state the condition. Two passages are the pattern
(`chapter/pencil-reduction.tex`, and "The reduction" in
`chapter/pencil-theorem.tex`); the other chapters are not yet swept
(`../notes/FRICTION.md`, the open `[blueprint]` entry on objects that act).
*Algorithmic-chapter carve-out* (the DFS / pebble-game / executable
chapters — Phase 28 calibration): a step that terminates, visits, marks,
returns, accepts, or searches is plain computational English and **stays**
— only mechanism *metaphors* dressing up a mathematical relation are
rewritten. A Lean tactic (`native_decide`/`decide`) is named as a
parenthetical address, never a prose subject that "fires". A
domain-standard move name (the pebble-game / chip-firing "fire") stays
only when it names the algorithm's actual orientation step; the pebble
game's steps are "insert an arc"/"reverse a path", so every "fires" there
was decorative and rewritten.

**B. Statements.** A statement is the mathematical claim at KT's
strength, modeled on KT's shape — *"Let [setup]. (Suppose […].) Then
[claim]."* — one to four sentences, extendable only by a notation gloss
("where $D = \binom{d+1}{2}$") or a further-mathematical "i.e."/"in
particular" restatement; a definition introduces its object and ends.
Everything else moves out: term expansions, vacuity/essentiality
discussion, methodological asides, role/positioning clauses, and
comparisons to a remark or connective prose; construction and proof
material to the proof; Lean identifiers to the Formalization note; a
definition's consequences, existence constructions, and model
comparisons to surrounding prose. Attribution stays — a title bracket or
one plain sentence, never a role clause. *Tests:* (i) *deletion* — cut
every sentence that is not hypothesis, claim, or gloss; if the
obligation is unchanged it belonged outside; (ii) *standalone* — read as
if no other node existed (the failure tell: a trailing "This is …").
*Constructions* (approved by the PI, 2026-10-07, at PROSE round 1's
Stop 1). A Lean encoding of a construction in a statement (a vertex type
such as `Option V`, a constructor applied to its arguments, a
dot-notation predicate) is restated as the construction in words, 'let
G′ be obtained from G by …', and the encoding is explained once, in the
formalization note at the definition.
*Sizes and objects in symbols* (the PI, 2026-11-20, at Phase 45d's first
stop, of the induction of `chapter/pencil-reduction.tex`: "Maybe it would
help to use variables / symbols for the number of bodies and number of
edges? (Both here and throughout perhaps)"; widened 2026-12-18: "Let's make
sure we're not overusing English words when some variables would be more
understandable"). An induction stated as a theorem with numbered cases,
base cases first, gives its sizes in symbols ($1 \le |V(H)| < |V(G)|$, not
"fewer bodies"), and so does every sentence matched against its items. A
number that a proof splits into cases has its symbol before the split. An
object that a passage names more than once (a realization, a map, a space
of motions) gets a symbol where it is introduced, an earlier chapter's
notation where there is one; a symbol used for two things is renamed, not
dropped. Titles and openers may keep words. A construction or an idea
that the text repeats in words may get a term, defined where it is first
used (the PI, 2026-12-19: "the builders may introduce terminology like
'regular picture' when appropriate, e.g. when the same construction or
idea is repeated in words a lot").

**C. Proofs.** A proof is a mathematical narrative in KT's vocabulary,
with `\cref`s as parenthetical anchors, never grammatical subjects; an
existing narrative block (a case dichotomy, a chain dispatch, a
construction account) becomes the backbone, not a parallel essay beside
a dep-graph-traversal proof. Break a proof over ~8 source lines into
paragraphs by argument movement. A specialization proves itself in one
sentence ("Specialize \cref{…} to $n = 3$"); two Lean proofs that
duplicate each other are a statement-surface item to collapse in Lean,
never a license to duplicate prose. *Test:* every step with a sentence
`\cref`s a node or names its Lean declaration inline, so the prose
indexes every load-bearing declaration (helpers stay unpinned). The test
is for proofs, where the index is what links the prose to the Lean. An
overview or a preamble cites only what the reader needs to find, not
every sentence's source.
*Where a proof ends* (the PI, 2026-12-08, at Phase 45d's short stop, of
the paragraphs "At $d = 3$" that closed each proof of
`chapter/pencil-reduction.tex`: "Let's move the closings out."). A proof
ends where its argument ends. A paragraph that reads the construction in
another setting, at $d = 3$ say, is not the proof's last paragraph.
Inside the proof it collects what is not proof (a note on where the lemma
is used, a sentence said elsewhere, a statement about another dimension),
it can hide a step that the argument needs, and the web build folds it
away with the proof. Where a chapter has such comments at several proofs,
they go together in a subsection on that setting (the PI, 2026-12-19, of
the same chapter, where one followed each of eight proofs: "the d=3
comments spread throughout the chapter might work better as their own
subsection, as we did in the realizations chapter"). A single one follows
its proof as text of its own, before the node's formalization note if it
has one.

**D. Formalization notes & pins.** Lean-encoding detail goes in a
*Formalization note* — the `fmlnote` environment (`\begin{fmlnote} …
\end{fmlnote}`, shares the theorem counter so it renders "Formalization note
N.M" and is `\cref`-able; defined in `preamble/common.tex`, `\crefname` in
`web.tex`/`print.tex`) — placed outside every other environment (after
the proof, or after a definition), never in the statement block — at
most one per node, only where the Lean diverges, in mathematical
English, not Lean syntax (no `\mathtt{}` formulas, no audit codes,
understandable to a reader who cannot read Lean); a bare "Formalized as
X" note is deleted, as the pin already links, and so is a note that only
lists its pins in order (on trial, 2026-12-18, in
`chapter/pencil-realizations.tex`, which the PI passed 2026-12-19: the map
of pins to roles is a source comment beside the `\lean{...}` line). Pin
what the reader should
open, not the full API: one decl per node ideally, two or three with a
role-labeled one-clause-per-decl map at most; four or more means the
node bundles results — split them or leave helpers unpinned. A recurring
encoding artifact is explained once, in one labeled remark listing its
carrying nodes and `\cref`'d elsewhere — the canonical case being the
fresh-edge-label supply (an ambient label-type artifact with no analogue
in KT, satisfied by any large-enough label type; `\cref` its
satisfiability lemma and witness). *Test:* delete the note; if the pin
links already gave it all, it stays deleted.
*A note is prose, not a slot* (the PI, 2026-11-24, of the note after
`lem:pencil-d-base-case`: "really hard to understand"). A note has the
sentences its content needs, and principle A's one idea per sentence
holds inside it. Where the Lean takes another route, say first what the
proof above does at that step, then what the formalization does, one
departure at a time, each reason and its `\cref` in a sentence of its
own. A plan or a round that orders a batch of notes fixes their content
(which departures, which nodes to cite), never a count of sentences or a
sentence frame. (CLEANUP-42 round 2 allowed "one sentence per kept part",
in the frame "The formalization proves ⟨the step⟩ by ⟨the Lean's
route⟩, not ⟨the chapter's⟩". That note had two departures, so it became
one sentence of 71 words and three `\cref`s that named the proof's own
route in its last clause.) A note moved with its node is re-read against
this, not carried. *Test:* read the note alone; its first sentence says
what differs, and every later one says one thing.
*The simpler argument wins* (the PI, 2026-12-02, at Phase 45d's first
stop, of a proof that verified the three hypotheses of a rank lemma where
the overview argued by motions in eight lines): "If the informal text has
a simpler argument than the Lean then we should replace the Lean argument
with the informal one unless there's a good reason." So a note that says
"the proof above does X, the formalization does Y" is first a finding: if
X is the simpler one, it is reported to the PI and scheduled as a Lean
change, and the note goes when the Lean follows. A note of that kind
stays only with its reason (the Lean's route is shorter there, or serves
other callers).
*A note's reason* (the PI, 2026-12-08, at Phase 45d's short stop, of the
note after `lem:pencil-d-base-case`: "let's keep the Lean and give the
note its reason"; the note after `lem:pencil-d-nonsimple-case` is the
second case). A note on a departure says three things, in
this order: what the proof above does, what the formalization does, and
why. The reason is a fact that a reader can check. Either the
formalization calls a lemma that another proof also uses, and the note
cites that proof's node. Or the formalization's definitions do not have
what the proof's argument uses, and the note says which definition and
how (there, screw assignments are maps on one fixed set of bodies, where
the proof restricts a motion to fewer bodies). The text tells the
simpler argument in both cases. A departure for which no reason can be
written is a finding, as above.

**E. Fidelity & anchoring.** Never re-group the source's case structure
or labels: each case KT states separately gets its own node, `\cref`,
and `\uses` edges, and titles are a KT anchor plus a short mathematical
description with no internal codes. Cite the induction principle the
proof actually runs on (not a $k = 0$-only reduction where the all-$k$
skeleton drives it), and give every KT-numbered result or equation the
"KT" prefix ("KT Theorem 4.9", "KT eq. (6.1)") in titles, statements,
and proofs. *Test (both directions of every reference):* reading
forward, a definition or statement shows every conjunct and
constituent datum that later prose names, adjusts, or discusses;
reading backward, every term of art, named object, or hypothesis a
sentence leans on resolves to a definition, gloss, or `\cref` already
visible to the reader — a term used before (or without) its
introduction fails even if a correct definition exists elsewhere in
the corpus. (Failure tells: an unanchored "This is …"; an italicized
term whose first occurrence is not its introduction.)
*Node order* (the PI, 2026-10-03). A node may move within its chapter to cure
a forward reference the backward test catches — the fix is reordering, not
re-grouping: case structure, titles, and `\uses` edges carry over unchanged.
*Terminology* (the PI, 2026-10-03). Be skeptical of nonstandard terms.
Prefer the source's term or the textbook's. Keep a project coinage only
when no standard term exists, and then define it where the reader cannot
miss it: a definition node, or the chapter's notation paragraph, not a
parenthetical or a lead-in. A Lean-side device with no mathematical
content (an endpoint selector, say) stays out of statements.
*Titles and the dimension* (the PI, 2026-12-08, at Phase 45d's short
stop). A title says "in every dimension" only where a separate statement
at $d = 3$ stands beside it, to tell the two apart
(`thm:pencil-d-realization-theorem` beside the overview's theorem; no
lemma of `chapter/pencil-reduction.tex` has the suffix). Otherwise the
statement gives the range. Every statement says "Let $d \ge 3$" itself,
also in a chapter whose notation paragraph fixes $d$, as a statement is
read alone in the dependency graph.

**F. Chapter flow.** A chapter opens with a half-page mathematical
roadmap — what is proved, in what order, what the reader needs — with no
phase numbers, dep-graph/forward-mode status, or standalone *Status.*
paragraph. Each subsection opens with a short orienting paragraph and
load-bearing definitions get a lead-in sentence, so the chapter reads as
an article with embedded statements, not a list of environments; the
dep-graph color convention is explained once in `chapter/intro.tex` and
never re-explained in a preamble. *Test:* the preamble names what is
proved and in what order without a single phase number or dep-graph
term. *Once* (the PI, 2026-10-03). The orienting paragraph sketches the
argument once, at overview depth. A lead-in before a node says only what
the opening did not, such as why the node is stated in this generality;
it never restates the node. No overview before a theorem repeats its
proof's paragraphs. *Where it is used* (the PI, 2026-11-20, at Phase 45d's
first stop: "we should ensure that a reader can tell where each section is
going and how it fits into the whole"). The chapter's opening gives the
order of its subsections. A subsection's title and first paragraph say its
place in the chapter's argument: which case or step it proves, or which
later statement uses it. A lemma that one later node uses sits in that
node's subsection, after a lead-in that names the use, not in a subsection
of tools ahead of it. *Test:* open the chapter at any subsection; its first
paragraph says what the subsection is for and where its result is used.
*The opening, and where the rest goes* (the PI, 2026-12-08, at the read of
the second versions of `chapter/pencil-reduction.tex` and
`chapter/pencil-realizations.tex`, whose openings had grown to 101 and 205
source lines: "the text just seems to be a long list of conventions,
notations, and other side notes and details, which is distracting from text
which should be explaining the overall logic and organization of the
chapter", and "at some point we started writing more *about* the
exposition than actual exposition"; on trial, "Yes, let's try that.";
`../notes/pencil-read/item30-the-pi-read.md`). Three rules, taken from how
Katoh and Tanigawa 2011, Jackson and Jordán 2010 and Jordán 2016 open
their sections.
(1) *The opening is the roadmap and nothing else*: what the chapter proves,
in what order, and what uses it. A section opener of KT's is three to
twelve lines (KT §4: "Our goal of this section is to show Lemma 4.8, which
states that … We use this result in the proof of the Molecular Conjecture
for applying the induction.").
(2) *Notation has one home, and a term is defined where it is first used.*
The conventions that most statements of a chapter use (the field, $d$ and
$D$, what a multigraph is) are one short paragraph after the opening; KT's
is one sentence. The pencil chapters cite the preliminaries of
`chapter/pencil-theorem.tex` and do not repeat them. Every other term or
symbol, of this chapter or of an earlier one, is defined or recalled, with
its `\cref`, in the paragraph that first uses it (KT §5: "Recall the
notation given in Sect. 2.4"; KT §4 defines a proper rigid subgraph in the
sentence that uses it). A comparison of two definitions follows the
definitions it compares. So principle E's backward test is met at the place
of use, not in the opening, and a gloss no longer goes in "Throughout" (the
short stop of 2026-12-08 had allowed it there).
(3) *The text does not describe itself.* A convention of exposition is
followed, not announced: no sentence on how the statements are worded ("a
statement … opens by saying so"), and no "reading" of an object. Where two
chapters differ in a convention (the overview argues with points, the later
chapters with normals), the mathematical relation between the two is stated
once, where it is used. *Tests:* the opening fits in half a page, and each
of its sentences says what is proved, where, or what uses it. (A test by
deletion stood here; *The main line* replaces it.)
*The main line* (the PI, 2026-12-18, of `chapter/pencil-realizations.tex`
after the three rules above: "I suspect the text might be sticking too
closely to the structure of the Lean; we should give ourselves more freedom
to rearrange and change the amount of detail we give to different arguments
/ points"; tried on that chapter, "let's try the rules that you
suggest"; the PI passed the chapter rebuilt by them and kept the rules,
2026-12-19, "Yes, let's proceed.";
`../notes/pencil-read/item30-the-pi-read.md`). The tests above are of one
sentence or statement and keep any true fact, so a text revised by them only
grows. Four rules rank it, and replace a rule above where they differ.
(1) *The main line first*: for each subsection, write the three to six
things a reader must take from it, in the order that explains them. A fact
off it goes to one remark at the end, to a formalization note, or out. What
the subsection recalls from earlier chapters is one paragraph at its head.
(2) *The text's objects are a paper's*: a hinge is a subspace $A_e$ with an
extensor $C_e$, and a condition on it is an inclusion. The Lean's encoding
(a condition on an extensor as a product of vectors, a second predicate for
one object, a hypothesis that excludes zero) is said once, in a
formalization note, and a node that exists only for it is folded into that
note. One object written two ways has two notations, not two names.
(3) *One level of roadmap*: the opening names the subsections and what uses
the chapter, not each lemma, and a subsection opens in at most three
sentences.
(4) *A rewrite accounts for nodes, pins and statements, not sentences*, and
may cut text.
*Tests:* after one read of a subsection a reader can state its main line;
the chapter's main definition is on its first page.

**Revising an existing chapter (the R-task sweep order).** Statements
first (B): run the deletion and standalone tests on every environment
and move what fails. Then the anchor sweep (E, reading backward): for
every term of art, named construction, or symbol that a proof, note,
or connective sentence uses, confirm the reader has already met its
introduction — check that each `\emph{}`-introduced term's first
occurrence is its definition, and `\cref` terms imported from other
chapters at first use. Then proofs (C), then notes and pins (D), then
the vocabulary and register greps (A), and the preamble and connective
prose last (F), once the content around them is stable. The forward
fidelity checks of E — case structure, KT prefixes, citing the
induction principle actually used — ride with the statement and proof
passes.

*Process footer — all existing gates hold:* restated statements match
the pinned Lean's strength (honesty + definition-faithfulness gates,
`blueprint/CLAUDE.md`); `\uses` edges are preserved unless a node
split/merge reshapes them; `verify.sh` + `lint.sh` stay green per
commit.

These six principles (A–F) replace the seventeen numbered *Target style*
rules that preceded them (calibration v1–v4, in git history); a "rule N"
reference in an older note or commit resolves there.

**Terminology dictionary** (settled at the post-Phase-23 cleanup round;
extend it rather than inventing a parallel list):

| project term | replacement in reader-facing prose |
|---|---|
| brick | rank-addition lemma / rank bound (KT §6.1 language) |
| motive | induction statement / realization predicate (define once if kept at all) |
| producer | realization lemma / existence lemma |
| stratum, strata (a stage of the project's plan) | drop (or "stage"); the mathematical sense, a stratum of a variety, is fine and `lint.sh` no longer matches the word (the PI, 2026-11-18) |
| carry / adjudicated carry | rewritten away (a deferred hypothesis, named mathematically) |
| the `hub` bound | the motion-space lower bound + `\cref` to its lemma |
| arm / fire / route / spine / wire | plain mathematical prose |
| threads / feeds / carries (as a verb) | mechanism metaphor (principle A); the ban applies inside Formalization notes as well as prose |
| asks / gets / keeps / waits / needs / takes (receives), of an object, a condition, a statement or a step | what is true of it ("holds for every $S$", "the hinge of $e$ is", "$K$ must be infinite"), "requires", "preserves", or "we" as the subject (principle A, *Objects do not act*). `lint.sh` does not match these: a map takes, and "need not" is plain English |
| honest form / honesty (of a statement) | epistemic process vocabulary — name the math ("the rank form", "the form KT actually uses"); the *honesty gate* keeps its name in the manuals, never in chapter prose |
| genuine (hinge, realization) | nondegenerate — nondegeneracy is definitional in KT's body-hinge framework, and "genuine" appears nowhere in KT |
| re-aim, and other Lean-verb coinages (`reaim`, `splice`, …) | describe the operation mathematically; the Lean helper name parenthetically at most (principle A) |
| parallel | edges: only the multigraph sense (two edges on one vertex pair). KT's panel term is "nonparallel" (KT §5.1) — gloss at first use. Extensors: "linearly independent", never "parallel" |
| green / red / leaf-most / live to-do list | only in `intro.tex`'s one dep-graph note |
| cross-incidences (of an edge, of two bodies) | two bodies are "mutually incident": the point of each lies in the panel of the other (the PI's term, 2026-11-24; defined in the notation paragraph of `pencil-theorem.tex`, `sec:pencil-theorem-prelim`). The noun "mutual incidence" where a noun is needed. A single incidence, of one body's point with another body's panel, is named as that incidence. Two labels and a figure's file name keep the old word until Phase 45d's label round, so `lint.sh` does not match it yet |
| Lean hypothesis names (e.g. `h622`, `hsplit`, `hsplitGP`, `hcontract`, `hcSimple`, `hgen`, `hcut`, `hD`, `h65`, `M4`) | never in prose (principle A) |

Lean file/section names (e.g. `Bricks.lean`) are invisible to blueprint
readers and are unaffected by this table.

## The retrospective appendix (Phase 29 exception)

*(Moved from `blueprint/CLAUDE.md` on 2026-10-05; it matters only when editing
`chapter/retrospective.tex`.)*

`chapter/retrospective.tex` ("Notes on the formalization") is a **deliberate,
conscious exception** to two standing conventions at once: the top-level
`CLAUDE.md` rule that process/route-history is deleted from live documents
(left to git + `notes/FRICTION.md` `[process]` entries + `DESIGN.md`), and
`AUTHORING.md` principle A's ban on Lean identifiers as prose subjects. Its
subject *is* the formalization's own wrong turns
(`../notes/FormalizationRetrospective.md` carries the taxonomy-ordered outline
and the raw-material inventory; work log `../notes/Phase29.md`), so both
exceptions are load-bearing rather than accidental drift, and are confined to
this one file.

**Structural placement.** One appendix chapter, wired in via `\appendix`
(a plain `article`/`amsart` command — plastex's `Packages/article.py`
implements it correctly, resetting the section counter and switching
`\thesection` to `A`, `B`, …; no fallback was needed) in `chapter/main.tex`
after the last math chapter, so it never sits in the proof's reading path.
One `\subsection` per failure-mode class (the outline's (ii)–(vi)), episodes
within a class as `\subsubsection`s. The further-results appendix
(`chapter/further-results.tex`, results proved and formalized that no proof in
the chapters uses, in the chapters' register) precedes it, after `\appendix`.

**Register carve-out.** Otherwise the appendix follows the same flat,
published-paper register as the rest of the blueprint (`AUTHORING.md`
principle A: no significance-pointing, no verdict language, no mechanism
metaphors) — the difference is scope, not tone: Lean declarations, types,
and short code excerpts are first-class objects here, appearing directly in
prose and in displayed code blocks, rather than only as parenthetical
addresses. Two mechanics this requires:

- **Displayed Lean excerpts use `\begin{alltt}...\end{alltt}`** (LaTeX's
  standard `alltt` package, loaded in `preamble/common.tex` for both
  builds; plastex has its own Python implementation + an HTML5 template,
  no fallback needed). **Gotcha:** `alltt` gives `$`, `#`, `%`, `_`, etc.
  *catcode 12* (literal, like real verbatim) — only `\`, `{`, `}` keep
  their normal meaning — so a Lean snippet's Unicode (`ℕ`, `∃`, `∧`, `→`,
  …) cannot be typed as raw Unicode (this project's existing convention
  anyway: no chapter uses raw Unicode math symbols, always LaTeX macros)
  nor switched to math with bare `$...$`. Use `\(...\)` for each symbol
  instead (a control sequence, so it survives `alltt`'s catcode change);
  `$...$` remains the convention everywhere *outside* an `alltt` block.
  Keep source lines short enough not to overflow the print build's text
  width — `alltt` does not wrap; break at a Lean connective with an
  indented continuation if a line runs long, the same as ordinary
  code-formatting judgment.
- **A Lean identifier with a Unicode subscript (`C₁`, `h₂`, …) needs
  `\(\sb{1}\)`, not `\(_1\)`.** `\(...\)` rescues *control-sequence*
  symbols (`\to`, `\wedge`, `\neq`, …) because a control sequence's name
  is read under letter catcodes, which `alltt` does not touch — but `_`
  itself is one of the characters `alltt` recatcodes to 12 (literal), and
  catcodes are fixed at tokenization time, before `\(`/`\)` ever run,
  so `_` stays a plain "other" character even inside `\(...\)`. Writing
  `C\(_1\)` therefore typesets a literal underscore-and-digit, not a
  subscript (caught by rendering the print PDF at 300dpi and inspecting
  the page — `pdftotext` alone won't show the difference, since it
  extracts the character stream, not the glyph position). The primitive
  subscript/superscript control sequences `\sb{...}`/`\sp{...}` (plain
  TeX names for `_`/`^`) are, like `\to`, read by name and so survive
  the catcode change: `C\(\sb{1}\)` renders a true subscript.
- **`div.alltt` needed an explicit CSS rule** (`extra_styles.css`): the
  theme styles `pre`/`pre.verbatim` for whitespace and monospace, but has
  no rule for plastex's `<div class="alltt">`, so without one a browser
  collapses the code block's newlines and indentation like ordinary text.
- **A long `\texttt{...}` Lean identifier in running prose (not an `alltt`
  block) can overflow the print build's right margin** (Phase 29 W3-1,
  caught by the 300dpi print-PDF inspection, not by `pdftotext` or the web
  build — a browser wraps plain text more forgivingly than xelatex's
  paragraph breaker): a `\texttt{}` group with no interword glue (an
  identifier's `\_`-escaped underscores don't count) has no legal TeX
  line-break point, so one long identifier — or several packed onto one
  line, as this appendix's register invites — can produce an unbroken run
  wider than the text width. Fix: insert `\allowbreak{}` after selected
  `\_`s inside the identifier
  (`exists\_\allowbreak{}shared\_\allowbreak{}redundancy...`), a
  zero-penalty break point with no visible hyphen (unlike `\-`). Apply
  only to an identifier that actually overflows at build time, not as a
  blanket rule on every long `\texttt{}`.
- **Commit links** via
  `\href{https://github.com/bryangingechen/CombinatorialRigidity/commit/<sha>}{\texttt{<short-sha>}}`,
  full-length SHA in the URL (GitHub also accepts an abbreviated prefix,
  but the full form never risks an ambiguous/rotting short prefix), short
  8-character form in the visible link text. Post-lift commits only (the
  2026-05-13 move to a standalone repository rewrote earlier history).

**Vocabulary gate exemption.** `lint.sh`'s checks 5a (banned words:
brick/motive/producer(s)/green-modulo) and 5b (phase
self-description) both exempt `chapter/retrospective.tex` outright, the
same style as `intro.tex`'s existing 5b-only exemption — see the checks'
own header comments in `lint.sh` for the mechanics. This is not a loophole:
the whole point of the register carve-out above is that this vocabulary is
the appendix's mathematical content, not process leakage into the rest of
the blueprint's reader-facing prose (which the gate still polices
normally).
