# Blueprint exposition ledger — hard nodes deserving a fully detailed account

**Purpose.** One of the project's deliverables is a *fully detailed,
self-contained exposition* of Katoh–Tanigawa's most intricate arguments —
spelling out the steps a research paper reasonably compresses (and the details
formalization forces explicit), so each crux is followable end-to-end by a
reader without the authors' context. This **complements** KT's necessarily
terse research exposition; it is not a verdict on KT's clarity. (Where
formalizing did surface a genuine gap or slip, the relevant entry records that
factually — routine in formalization work, not a knock on the paper.) The
blueprint stays terse-by-default (carleson style, 1–3 sentence proofs —
`blueprint/AUTHORING.md` *Proof verbosity*), but **crux nodes earn full, followable
exposition**. This file is the cross-phase *ledger* of which nodes have earned
that treatment and whether the exposition has landed.

It is a **capture-now / write-later** mechanism (agreed with the project owner,
2026-06-04):

- **Capture (cheap, while fresh).** When a node initially scoped as one commit
  turns out to be much harder and gets rerouted / reworked / decomposed, add a
  one-line entry here naming the *stable* mathematical insight the reroute
  surfaced — the case structure KT states compactly, why a strengthening is
  forced, where the real difficulty sits. "Thought-one-commit → rerouted" is the
  primary trigger and is recoverable from git history for retroactive entries.
- **Write (at phase-close, once the argument is `sorry`-free).** The expanded
  blueprint prose lands in the phase-close end-to-end blueprint pass, *not*
  during the churny recon — the clean argument (and any simplification toward
  KT's own style) is only known once the result is final. That pass is
  broadened from "collapse formalization asides" to *also* "add the detailed
  exposition for that phase's ledgered nodes."

**Out of scope** (these stay terse / excluded, per the existing rules):
Lean-*modelling* narration ("basis-free", "Layer 4b reshaped …") and
mathlib-standard background. The carve-out is for *mathematical difficulty*,
not Lean verbosity.

**Inclusion criterion (sharpened 2026-06-04).** The difficulty must be
**source-side** — genuinely in *KT's mathematics* — not **project-side** (our
formalization setup). (These two terms, *source-side* / *project-side*, are used
throughout the ledger for the in-scope vs. excluded distinction.) **Exclude**
entries whose trigger was a project-side mistake/misunderstanding about something
KT was
actually clear on — e.g. an early draft that proved the wrong (weaker) theorem
because a constraint wasn't yet encoded. The "thought-one-commit → rerouted"
signal is *suggestive, not sufficient*: a reroute caused by our own setup error
does not earn an entry. (Calibration: the Phase-21 panel-coplanarity re-scope is
excluded — KT is clear the conjecture is the *hinge-coplanar* case; our first
draft just hadn't encoded coplanarity.)

**Codification status (updated 2026-06-06, after 22d).** The **capture/tracking
side is now codified**: this ledger is referenced from the standing process docs
— `notes/CLAUDE.md` (the directory file list), top-level `CLAUDE.md` *When this
commit closes a phase* (the blueprint re-read step now also writes ledgered
nodes), `blueprint/AUTHORING.md` *Proof verbosity* (the crux-node carve-out), and
`notes/MolecularConjecture.md`. The format, the sharpened inclusion criterion
(KT-math, not project-side setup), and the `(a)/(b)/(c)` flavors are stable.
**The write stage has now begun:** the first expositions landed at 22b-close (the
`lem:claim-6-4` three-brick assembly), 22d-close (the `lem:case-III-claim-6-11`
Gap-2→3→1 chain), and 22h-close (the triangle floor). The write-late timing held
up — each was written once the argument was `sorry`-free, so the clean account was
stable. **At 22k-close** the carry family discharged (`h622` in L7, `hsplit`/`h65`
in L8/L9), so the Case-III assembly family's accounts are now final: their detailed
expositions live in the `case-ii.tex` / `case-iii.tex` node+proof prose (written
incrementally 22c–22h and stable since each became `sorry`-free), and the
`prop:rigidity-matrix-prop11` / `thm:theorem-55-6-d3` two-halves account landed in
`panel-layer.tex` (22k L10d) — those markers are flipped to `done` below. **The
molecular-conjecture program closed 2026-07-07** (Phase 26 / Cor 5.7); Phases 24–26
each closed with a recorded no-entries judgment (nothing met the KT-math criterion).

**Accounting reconciled (D2a, 2026-07-07).** This header's "two remain pending"
line had gone stale: the ledger had grown to 13 `[pending]` / 16 `[done]`
markers (29 entries total) without a matching re-check. The reconciliation
pass found the **post-Phase-23 blueprint readability rewrite** (R1–R9,
`ee705e06`..`caa99f96`, 2026-07-02–05 — a separate cleanup round that rewrote
most of the algebraic-induction chapters for prose quality) had, as a side
effect, already written the full followable exposition for **nine** of the
thirteen pending entries, with nobody flipping the corresponding marker here:
Lemma 2.1 (`extensor.tex`, R9), the whole KT-Lemma-4.1/forest-surgery family
together with `lem:removal-deficiency` and `lem:reduction-step`
(`molecular-induction.tex`, written in Phase 20 itself and polished by R5),
`def:meet-complement-iso` (`meet.tex`, R8), and three of the Case-I entries —
the N6 trifurcation composer, the motive's simplicity-conditioning, and the
eq.-(6.3) block-triangular rank-addition mechanism (`case-i.tex`/
`panel-layer.tex`, R1/R6) — plus Claim 6.4's three-brick assembly, whose own
entry already said "done" in its closing sentence without the top marker
agreeing. Each is flipped to `done` below with its landing pointer. **Result:
4 pending / 25 done** (of 29). The four still-pending entries are genuinely
unwritten — no discussion beyond the bare (correct) formalized statement: the
contraction-simplicity mechanism (why vertex-relabelling alone breaks
`Simple`), the two-distinct-body-sets splice framing, the
matroid-union-vs-contraction non-commutativity crux, and KT's
single-hypothesis two-conditions bundling (Claim 6.4's genericity vs. general
position). They write at their own next touch, same as before.

**Phase-27 close (2026-07-08).** The four then-pending Case-I entries were
written at the post-program crux-node exposition phase — contraction
simplicity, the two-body-set splice, the matroid-union-vs-contraction
non-commutativity crux, and Claim 6.4's genericity-vs-general-position
bundling — each landing a fuller account in `case-i.tex` (their markers below
flipped to `done`). One new worked-case entry was added and written: the d=3
Case-III three-candidate dispatch (`lem:case-III-candidate-dispatch-d3`), an
accessible on-ramp to the general Lemma 6.13. **Result: 0 genuinely-pending /
30 done** (of 30) — the exposition ledger is fully written.

**Phase-28 close (2026-07-09).** The scheduled retroactive-coverage scan
(Group A non-molecular phases 1–16 + Group B molecular candidates 22i / 23a)
ran and closed: every candidate screened **OUT** against the source-side
inclusion criterion, no new entries — the ledger stays at **30 done**. Detail
in *Retroactive coverage* below. (The concurrent non-molecular A–F readability
sweep is not a ledger item — prose conformance, not crux-exposition coverage.)

**Phase-29 close (2026-07-09).** No-entries judgment: the phase's one new
blueprint chapter, the retrospective appendix
(`blueprint/src/chapter/retrospective.tex`), is **project-side by
construction** — it is the wrong-turns narrative this ledger's header names
as its explicit project-side mirror (`notes/FormalizationRetrospective.md`),
not KT mathematics — so it adds nothing under the source-side inclusion
criterion. The ledger stays at **30 done**.

**Phase-39 chapter pass (2026-09-25, the pre-close commit).** The
`pencil.tex` section below is written: six entries done in place (the
minimality-free reduction, the two-pencil extension biconditional, the
cut-edge repositioning, the conditioned pair's shape, the parallel-class
case, the degree-two-chain normal form) and two `[pending]` under the
green-*modulo* rule — the main-component headline, whose two hypotheses are
Phase 40's target, and the held-kernel theorem. **Result: 2 pending / 36
done** (of 38). At the close proper (L0c-ii, same day) both pending entries
were handed to Phase 40 (`notes/Phase40-design.md` §7), which writes or closes
them.

**Phase-40 close (2026-09-29).** Both entries handed over are settled: the
main-component headline's account is written, as the introduction of
`main-component.tex`, and the kernel theorem's entry closes as superseded (the
kernels retired by the PI at the close). Phase 40 added thirteen entries over its
sixteen sub-phases, all written at their sub-phase closes; the last, the good
ear's shorter count, is 40p's. **Result: 0 pending / 50 done / 1 closed as
superseded** (of 51).

**Post-Phase-40 cleanup, round 3 (`40-exposition`, closed 2026-10-04).** The round rewrote the
prose of `pencil.tex` and `main-component.tex`, and `intro.tex`'s reader path into them. No node's
statement, pins or `\uses` edges changed and no node rerouted, so no entry is added. Under the
round's default (a) (`blueprint/AUTHORING.md` *Proof verbosity*) the blueprint no longer compares a
step with the workbook's informal argument; the reason a proof is shaped as it is stays, stated on
its own. So where a **(b)** entry below records how a step departs from the informal proof, the
entry, not the blueprint, is now the record. The close checked every pointer of the `pencil.tex`
and `main-component.tex` sections against the new text. Tasks 5, 6, 18 and 19 had updated theirs.
The close updated the rest that had gone stale: the Phase-39 main-component entry (the
introduction is now a roadmap, and the account has three homes), the remarks cut after
the lemma on the heights along a path of bridges, `thm:pencil-lifted-open-ear`, the two SHORT theorems and
`thm:pencil-x0-splitoff`, the coverage's cut comparisons, and the 40p note on the introduction.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**Post-Phase-40 cleanup, round 4 (`40-simplify`, closed 2026-10-04).** The landings the PI
sanctioned at Stop 2 retired and restated nodes of `pencil.tex` and `main-component.tex`
(`notes/Phase40-simplify.md` task 10). No entry is added. The one reroute, CONTRACT-R as CONTRACT-A's corollary, is the 40k
entry's stable insight, which the chapter now gives once. The landings updated the entries whose
nodes they retired or moved: the kernel theorem (10h), the girth chain (10i), the simplicity node
in the `thm:pencil-reduction` entry (10j), and the 40f and 40k entries (10p). The close checked
every entry naming a node the round retired or restated, and added the three clauses still
missing: `thm:pencil-reduction` (`c2`), `lem:pencil-insertion` (`c9`) and
`lem:pencil-splitoff-curve` (`c1`). **Result: unchanged, 0 pending / 50 done / 1 closed as
superseded** (of 51). Two done entries now name retired nodes, and git history keeps their text.

**PROSE round 1 (`prose-laman`, closed 2026-10-08).** The round rewrote the prose of the twelve
chapters `sparsity.tex` → `executable.tex` (phases 1–11; `notes/Prose-laman-cleanup.md`). No
node's statement, pins or `\uses` edges changed and no node rerouted, so no entry is added. None of
the twelve chapters has an entry: Phase 28 screened phases 1–16 out (*Retroactive coverage*,
Group A). The close checked that screen against the new text: the six nodes whose full proofs it
rests on keep them, and its labels, the section *Splittings and tight sets* and the reverse
decomposition's lead-in to Jordán's lemma numbers are all there. Tasks 5.2 and 5.9 had corrected
its lines on Jordán's Lemma 2.1.3 and on the case split. The close moved its credit for the
planar characterization from Lovász–Yemini to Laman, as the chapters now give it (Jordán 2016,
Theorem 2.2.1, p. 45; `notes/Prose-findings.md` `F-025`), and dropped its unsupported "classical
Henneberg/Lovász–Yemini" for the degree-three argument, Jordán's Lemma 2.1.4(b) (p. 44).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**PROSE round 2 (`prose-molecular`, closed 2026-10-12).** The round rewrote the prose of the eight
chapters `matroid-union.tex` → `meet.tex` (phases 12–21a; `notes/Prose-molecular-cleanup.md`). No
node's pins or `\uses` edges changed and no node rerouted, so no entry is added. Statement strength
changed only at `F-084`: `lem:contraction-minimality` and `lem:reduction-step` state KT Lemma 3.5
for the matroid contraction their pin proves, with the graph form in prose (the PI kept this,
2026-10-12). The close checked every pointer into these chapters against the new text. The crux nodes
named under *Ledger* (`lem:extensor-independence`; the balanced-packing descent, `rem:kt-lemma-41`,
`rem:kt-lemma-44`, `lem:removal-deficiency`, `lem:reduction-step`, `lem:chain-cycle-dichotomy` and
`lem:chain-data-extract`; `def:meet-complement-iso` and
`lem:case-III-claim612-line-in-panel-union`) all exist under their labels and keep full proofs. Five
entries quoted text the round replaced, and the close aligned them: the KT 4.1 entry's third point
(the partition comparison needs neither forests nor `def = corank`), the KT 4.4 entry (the remark
now also shows KT's forest argument correct, for `D ≥ 2`), the `lem:reduction-step` quotation, the
KT 4.6 entry's dimension (KT's `d`, where it wrote `n`) and the `def:meet-complement-iso`
quotation. The Group-B 22i verdict still holds (`lem:rank-parallel-full`'s proof and the paragraph
after it carry KT Lemma 5.3's argument); `deficiency.tex`'s scan still names the full
`thm:def-eq-corank`; the Phase-40c entry's two nodes, `lem:deficiency-antitone` and
`lem:relative-deficiency-rank-bound`, are in place; and the Phase-33 note's "exposited in place in
`meet.tex`" is true since task 2.18 (the contragredient law, in the prose after `def:meet`).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**PROSE round 3 (`prose-algebraic`, closed 2026-10-13).** The round rewrote the prose of the
chapter `algebraic-induction.tex` and its five sections, `panel-layer.tex` → `case-iii.tex` (phases
21–27; `notes/Prose-algebraic-cleanup.md`). No node's pins or `\uses` edges changed and no node
rerouted, so no entry is added. Statements changed only in register and anchoring, and where
`notes/dispatch-log.md` records a hygiene-rule reading the coordinator accepted (2026-10-12 and
2026-10-13: tasks 2.7, 2.10 and 2.12–2.14); a statement that claims more or less than its pins
keeps its claim, with a note and an `S` finding. Every label that the `algebraic-induction.tex` section names exists, except the
seed-rank chain that its Phase-30 note records as deleted, and the crux nodes keep full proofs.
Tasks 2.2, 2.3 and 2.8–2.15 updated the entries for the text they rewrote. The close checked every
pointer into these files against the new text and aligned five entries:
`prop:rigidity-matrix-prop11` (KT Proposition 2.3, not 1.1, and the bound on the motions at
nondegenerate hinges), the quoted
statements of the N6-composer and conditioned-motive entries, the Claim 6.4 entry (the proof's
four steps) and the general-`d` entry's R2 note (its paragraph is now in the opening of *The case
of general `d`*). The KT eq. (6.3) entry's pointer to `lem:case-I`'s proof, the Claim 6.11 entry's
remark, the triangle-floor entry, the Phase-40a note and the Phase-33 note's *Field generality*
paragraph hold as written. The slices corrected these crux proofs and texts, against KT or against
their own statements (each slice's commit message has the evidence):
- 2.3: the note after `thm:theorem-55-6` called its restriction to simple graphs intrinsic, which is
  false for a statement that allows degenerate hinges (the double edge has a welded realization at
  its target rank).
- 2.8: `lem:case-I-realization`'s proof read rigidity off the row count, which is false for
  `k > 0`; it now bounds the rank above by `lem:relative-deficiency-rank-bound`.
- 2.10: `lem:case-II-realization-placement`'s proof moved `D(|V(G)| − 2)` independent rows of
  `G_v^{ab}` to `G` through `G − v`, rows that its own remark said do not exist; it now gives the
  count at a rigid `G_v^{ab}`, the rows at `ab` being differences of rows at `vb` and `va` (KT eqs.
  (6.14)–(6.16)).
- 2.11: `lem:case-III-nested-rank-lower`'s proof used that `G` is simple and the induction
  hypothesis without saying so (the statement fails without simplicity, `F-154`); it now says so,
  and the remark after it gives KT's footnote-6 argument (pp. 684–685).
- 2.12: `lem:case-III-candidate-row`'s proof did not prove its statement, as it never put the rows
  of `ab` in the row space of `R(G, p₁)`; it now does, by KT's row operation that clears the block
  `*` of eq. (6.29) (p. 686).
- 2.13: the lead of the case `d = 3` said that KT Lemmas 4.6 and 4.8 play no part there; KT use both
  (p. 680), and only Lemma 4.6's short-cycle case drops out once `|V| ≥ 4` (KT Lemma 6.7, p. 682).
- 2.14: `lem:case-III-claim612-p3-placement` had KT's column operation the wrong way round (KT add
  the columns of `a` to those of `c`, p. 687); the proof of `lem:case-III-candidate-dispatch-d3`
  lacked KT Lemma 5.2's rotation before the rank polynomial (p. 691); `lem:case-III-claim612`'s
  statement glossed the claim with a false "equivalently".
- 2.15: `lem:case-III-chain-discriminator`'s proof took `d + 1` chain panels and the joins of their
  normals (KT have `d` panels, and the joins of `d − 1` of the `d + 1` points built from the normals,
  p. 698); `lem:case-III-chain-dispatch`'s proof lacked KT Lemma 5.2's rotation (p. 694);
  `lem:case-III`'s proof claimed an induction it does not make; *The triangle floor* said that KT
  never treat the triangle as a case, which KT Lemma 6.7(i) does (p. 677).

**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**PROSE round 4 (`prose-applications`, closed 2026-10-13).** The round rewrote the prose of the
five chapters `bar-joint-3d.tex` → `generic-lift.tex` (phases 24–26, 32 and 34), then the parts of
`intro.tex` outside `40-exposition`'s reader path (`notes/Prose-applications-cleanup.md`). No
node's pins or `\uses` edges changed and no node rerouted, so no entry is added;
`thm:panel-hinge-iff-molecular` moved after `lem:theorem-56-general-position` (task 2.3), curing a
forward `\uses`. Statements changed only in register and anchoring, under the hygiene rule's
readings, each filed `S`; `notes/dispatch-log.md` records the coordinator accepting tasks 2.2 and
2.3's (2026-10-13). The close checked every pointer into these files against the new text. The
three done entries under `molecule-modelling.tex` name nodes that exist under their labels and
keep full proofs. The close aligned two of them, the dictionary's (its credit to Whiteley's 2004
manuscript as JJ 2008 §2.1 and KT pp. 650, 671 cite it, checked in `.refs/`, and the place of its
counterexample) and the general-position lemma's (its bound, and KT's "nonparallel", pp. 670–671).
The rank-level chain entry holds against the opening's second and third paragraphs (JJ 2008
Theorems 4.1 and 4.3). The judged no-entry chapters hold: `bar-joint-3d.tex`
(`lem:exists-generic-placement`'s interpolation), `molecule-application.tex`, `jacobs.tex`
(`fmlnote:isLaman3-guard`; the lead of `sec:jacobs-zero-extension`, with the K₁,₄ witness and
JJ's quotation; `cor:zero-extension-clique-rank`'s K₅ argument) and `generic-lift.tex`, whose
entry now points at the prose after `def:two-extensor` for the shortcut that fails. `intro.tex`
has no entry. Task 2.3 corrected these crux texts, against the sources or against their own
statements (its commit message has the evidence):
- `thm:molecular-iff-square-bar-joint`'s "In particular" realizability sentence was false for
  coincident centres, which `def:hinge-concurrent` admits (`notes/Prose-findings.md` `F-174`); it
  now asks nondegenerate hinges, and the proof proves it (`F-183`).
- The opening credited the equivalence to Whiteley 1999, which has the molecular structure
  (Definition 4) and only an informal remark that molecular structures are equivalent to
  bond-bending networks (p. 27); it now credits Whiteley's 2004 manuscript, as JJ and KT cite it.

**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**PROSE round 5 (`prose-graph`, closed 2026-10-15), the program's last.** The round repaired the
dependency graph of every chapter, `pencil.tex` and `main-component.tex` included
(`notes/Prose-graph-cleanup.md`): it gave 35 claims and definitions nodes of their own, unpinned
helpers, added every missing `\uses` edge, removed the unbacked ones that no text or pin uses, and
moved nodes between chapters so that each follows the nodes it uses. The Lean is unchanged, so no
proof rerouted, and a split moves each clause with the pin that proves it, at its strength; no entry
is added. The commits that moved or split a node named here updated its entry (`20d62426`,
`1d35d435`, `d851de0f`, `0f9c275c`, `76c3c4d4`, `9a7e56b1`): the Claim 6.6 entry now points at
`lem:claim-6-6`, and the KT Proposition 2.3 entry at the proof of `thm:theorem-55-6-genuine`, from
which `thm:theorem-55-6` now follows. The close checked every pointer to a moved or split node. The
three entries naming a node that changed chapter give its new one: `lem:rigidContract-isMinimalKDof`
in `molecular-induction.tex` (its **Written** line records where Phase 27 wrote it),
`lem:relative-deficiency-rank-bound` in `deficiency.tex` and
`thm:isSparse-exists-typeI-or-typeII-reverse` in `sparsity.tex`. Of the ten named nodes whose pins
changed, the two whose entry titles give a Lean name still pin it, and no entry names one of the 58
declarations the round unpinned. The passage before `lem:rows-polynomial-in-normals` still gives
KT's two-step proof of Claim 6.4, now that the claim's three lemmas follow it in `case-i.tex`. The
nine labels the ledger names that the blueprint lacks were absent at the round's open too.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**RECONCILE round 2 (`reconcile-statements`, closed 2026-10-15).** The round made the blueprint's
false statements true, repinned and merged nodes, and framed the nodes of Katoh and Tanigawa's route
that the formal proof leaves (`notes/Reconcile-statements-cleanup.md`); the Lean is unchanged, so no
proof rerouted and no entry is added. Tasks 6, 7 and 14 updated the entries of the nodes they
restated, repinned or merged (`c2cfcd08`, `9e98aaba`, `58307442`): the Claim 6.12 chain now names
the forward half of `lem:splitoff-kdof-criterion` for the node task 14 merged there. The close
checked every entry naming a node the round restated, merged or added. The two merged-away labels
(`lem:case-III-claim-6-11-base`, `lem:case-III-claim612-points-affineIndep-witness`) appear in no
entry (the Claim 6.12 chain's names the merged node by its role); the six labels the round added (`def:pencil-chain` and the five framing remarks)
are in none, and the crux nodes the remarks sit beside are unedited. The entries of
`lem:case-III-chain-discriminator`, `lem:claim-6-4`, `lem:genericity-device`,
`lem:case-III-nested-rank-lower`, `lem:cycle-realization`, `lem:case-I-dispatch` and
`rem:kt-lemma-44` describe the mechanism, not the hypotheses the round changed, and no clause of
theirs contradicts the statement as it stands. No entry names one of the eight declarations the
round unpinned, and the seven labels the ledger names that the blueprint lacks are the open's.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**Phase-42 close (2026-11-05).** The chapter `pencil-d.tex` (99 dep-graph nodes over twelve
sub-phases, 42b–42m) added no entry: its sources are the project's own, each node carries its
argument in full, and no node decomposed or rerouted for difficulty. The verdicts, sub-phase by
sub-phase, are the `pencil-d.tex` sections below, the last 42m's with the judgment for the phase.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**CLEANUP-42 (closed 2026-11-05).** Round 1 audited `pencil-d.tex`'s proofs against their Lean
and round 2 aligned each departing one with its Lean or kept both routes with a note
(`notes/Phase42-cleanup.md`, `notes/Phase42-align.md`); round 4 (`notes/Phase42-fold.md`) proved
five `d = 3` nodes' Lean as the `d = 3` case of the every-dimension Lean: `thm:pencil-additive-set`
and the loop, cut-edge, base and nonsimple cases of `pencil.tex`, each now with a formalization
note saying so (`d7e18795`). No entry is added: a proof restated to its Lean's route is not a
reroute for difficulty, a fold is project-side (the `d = 3` Lean proved once), and each folded node
keeps its `d = 3` argument. Round 4's task 2 (`e803c78d`) gave the 42h, 42i, 42k, 42l and 42m
entries a closing sentence on what round 2 did to their route differences. The entries of
`lem:pencil-cut-case`, `lem:pencil-nonsimple-case` and `thm:pencil-additive-set` describe the
chapter's arguments, which stand; the first names `…_core`, which `273e824b` deleted, as a dated
record. **Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

**Phase-43b close (2026-11-08).** LIFT3 deleted the explicit `d = 3` route of the pencil
realization theorem and reads the theorem off the theorem in every dimension, adding no argument,
so no entry is added; the five entries whose nodes left are retirement notes. The verdict is the
Phase-43b section below. **Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of
51).

**Phase-43c close (2026-11-08).** NORMAL restated the reduction on five structural cases, and SPRIME
replaced Theorem S by Theorem S′, which counts fewer chains as usable, and deleted the two steps and
the `d = 3` core bound it no longer needs; no argument was rerouted for difficulty, so no entry is
added. The entries those nodes touch were annotated as the slices landed. The verdict is the
Phase-43c section below. **Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of
51).

## Format

One entry per node, grouped by destination blueprint chapter:

> `label / Lean name` — [status] **(flavor)** trigger; **stable insight to expose** — pointer

where `status ∈ {pending, done (<commit>)}` and **flavor** is one of:

- **(a) compressed step** — a step KT states compactly (or, where formalizing
  found one, a genuine gap or slip) that the formalization expands in full /
  makes explicit. The core of the deliverable, and the prototypical *source-side*
  difficulty the ledger exists to surface.
- **(b) KT-simplification** — the formalization found a shorter / more direct
  route than KT's; an alternative presentation, not a filled gap.
- **(c) hard-but-not-rerouted** — load-bearing and genuinely hard, but landed as
  first scoped. Lower priority; included because the goal is making the hard
  parts followable, not only the rerouted ones.

## Ledger

### `extensor.tex` — Phase 17 (Grassmann–Cayley / Lemma 2.1)

- **Lemma 2.1 (`omitTwoExtensor_linearIndependent`)** — [done (`extensor.tex`,
  R9 readability rewrite `caa99f96`)] **(c)** landed as scoped (no reroute);
  flagged for difficulty. **Stable insight:** the independence of the
  `D = (d+1 choose 2)` many `(d−1)`-extensors of `d+1` affinely independent
  points — join-on-the-left kills the off-diagonal terms, the `pairAppend`
  bijection handles the diagonal. The deepest single linear-algebra fact in
  the program; Case III (Phases 22b+/23) bottoms out on it. **Written**
  (R9, 2026-07-05, found by the D2a reconciliation 2026-07-07): the
  `lem:extensor-independence` proof spells out the join-on-the-left/
  alternation argument and the reindexing bijection in full. Pointer:
  `notes/Phase17.md`.

### `rigidity-matrix.tex` — Phase 18 (R(G,p), rank Lemmas 5.1–5.3)

- **`prop:rigidity-matrix-prop11` (KT Prop 2.3)** — [done (`panel-layer.tex`,
  22k-close)] **(a)** scoped to 18 → deferred to 19 → relocated forward to 21+.
  **Stable insight:** Prop 2.3 is *two genuinely separate halves* KT presents
  as one — the **matroidal** `def = corank M(G̃)` (combinatorial, JJ09 min–max)
  and the **analytic** `rank R(G,p) = D(|V|−1) − def(G̃)` (generic, needs the
  genericity device). Closing the matroidal half does not touch the analytic
  half. The analytic half is *itself* pinned by two inequalities of opposite
  character: a **genericity-free** lower bound on the motion space (`hub`, the
  Phase-19 partition machinery — *every* realization with nondegenerate hinges
  has at least `D + def` motions) and a **generic** upper bound (`hgen`,
  supplied by Theorem 5.5 + re-add monotonicity — a generic point attains at
  most that many). The
  `def > 0` feed (`thm:theorem-55-6-d3`, 22k) is the one that needed the
  spanning-strip lift; the `def = 0` feed landed in 22h. The full two-by-two
  account is in the opening of `prop:rank-formula-of-motion-bound`'s subsection
  (`sec:molecular-algebraic-induction-prop11`) and the
  proof of `thm:theorem-55-6-genuine` (`panel-layer.tex`; `thm:theorem-55-6-d3` is
  the case $d = 3$ of `thm:theorem-55-6`, which follows from the latter; PROSE round
  3, task 2.3, and round 5, task 3.6). Since Phase 41b's item 11 the node states
  the analytic half in conditional form, the generic bound its hypothesis, and its
  proof is that hypothesis with the genericity-free bound. Since Phase 41c's item 3
  (`5ab192e3`) that conditional node is `prop:rank-formula-of-motion-bound`, and
  the label `prop:rigidity-matrix-prop11` is KT's three-way equivalence at every
  generic hinge-point assignment of a multigraph (`generic-lift.tex`), the
  analytic half from `thm:bodyhinge-generic-rank` and the matroidal half from
  `thm:def-eq-corank`. Since Phase 41e's U11 (`80d2a46f`;
  `notes/Phase41-design.md` §1k.1) the node is stated at KT's own genericity, the
  largest ranks over the realizations (`def:dof-generic`): its analytic half is
  `cor:dof-generic-realization`, a pinch between a row-independence generic
  assignment's formula and the genericity-free bound, and the row-independence form
  is its second pin. The formula is KT
  Proposition 2.3 (p. 655), as the
  blueprint names it since PROSE round 3 task 2.1; this entry said Prop 1.1,
  which is Tay and Whiteley's theorem (p. 648), until that round's close.
  Pointer: `notes/Phase18.md` / `notes/Phase19.md` *Hand-off*;
  `notes/Phase22k.md`.

### `deficiency.tex` — Phase 19 (M(G̃), deficiency, k-dof)

- *Scanned 2026-06-04, no candidate.* Every node landed as scoped, including the
  full axiom-free `thm:def-eq-corank`. The one forward-looking finding (Prop
  1.1's two halves) is filed under `rigidity-matrix.tex` above.

### `molecular-induction.tex` — Phase 20 (combinatorial induction, Thm 4.9)

- **KT Lemma 4.1 / forest-surgery track (`kt_lemma_41_overquantified`,
  `lem:forest-surgery-split` family)** — [done (`molecular-induction.tex`
  `rem:kt-lemma-41`; landed Phase 20, polished by the R5 readability rewrite
  `d589fa64`)] **(a)**, the richest entry. Planned hard core; turned out
  over-quantified, rerouted onto deficiency-counting. **Stable insight
  (KT-non-erring framing):** (1) Lemma 4.1 as-quantified is *false* — it
  quantifies over independent sets but `|I'| = |I|−D` needs bases. (2) Its
  base case silently assumes the chosen `D`-forest packing is *balanced at
  `v`* (every forest meets `v`), unjustified in KT; recovered via a
  pendant/bridge finite-descent (no `D ≥ 3` counterexample — a gap, not an
  error). (3) The induction needs only `def(G̃ᵥᵃᵇ) ≤ def(G̃)`, by
  comparing the values of partitions of `V(G)` (`lem:splitoff-deficiency`;
  neither forests nor `def = corank`), routing around the surgery entirely. **Written** (Phase 20; found by the D2a reconciliation
  2026-07-07): `rem:kt-lemma-41`'s three-layer enumeration states exactly
  this, and the balanced-packing descent (`lem:base-vfiber-count` through
  `lem:balanced-forest-packing`) spells out the gap's repair in full.
  Pointer: `notes/Phase20.md` *Findings*.
- **`lem:removal-deficiency` (KT 4.4, `removeVertex_deficiency_ge`)** — [done
  (`molecular-induction.tex` `rem:kt-lemma-44`/`lem:removal-deficiency`; landed
  Phase 20, polished by the R5 readability rewrite `d589fa64`)] **(b)**.
  **Stable insight:** a shorter deficiency-count route than KT's `h'=0`
  unsplit-forest argument (which is itself sound): the `−(D−1)·d` sign in
  `partitionDef` makes dropping the crossing-count `d` the *helpful* direction,
  and in the part-losing case `v`'s two neighbours are *forced* into distinct
  blocks, so `c=2` — the `+2(D−1)` crossing-drop pays for the `−D` part-loss
  exactly when `D ≥ 2`. **Written** (Phase 20; found by the D2a reconciliation
  2026-07-07): `rem:kt-lemma-44` shows KT's forest argument correct (it needs
  `D ≥ 2`), then spells out the comparison of partition values and the forced
  crossing of `e_a` and `e_b` (`c = 2`, a change of `D − 2 ≥ 0`) in full. Pointer: `notes/Phase20.md` *Findings*.
- **`lem:reduction-step` (KT 4.7–4.8, `splitOff_isMinimalKDof`)** — [done
  (`molecular-induction.tex` `lem:reduction-step`; landed Phase 20, polished by
  the R5 readability rewrite `d589fa64`)] **(b)** *(borderline toward
  bookkeeping)*. **Stable insight:** KT's iterated fundamental-circuit swap is
  bypassed by one rank count — KT 4.10 makes `E(G̃_v)` a base of `M(G̃_v)`, so
  with KT 4.7 (`def > 0`) a single cardinality split of any fiber-avoiding base
  contradicts `isBase_ncard_add_deficiency_eq`; no matroid minor, no swap
  induction. **Written** (Phase 20; found by the D2a reconciliation
  2026-07-07): the lemma's proof spells out the rank-count argument
  ("We replace this exchange by the count above", after KT's one-at-a-time
  exchange by eq. (4.10)) in full.
  Pointer: `notes/Phase20.md`; FRICTION *[matroid] Transporting circuits …*.
- **`lem:chain-cycle-dichotomy` (KT Lemma 4.6, `chainData_or_cycleData_of_noRigid`)** —
  [done (23g-close, the node's proof prose)] **(a)** (Phase 23g E2 / design §(4.107),
  retroactive capture at close). **Stable insight**, two source-side facts the formalization
  forced explicit: (i) KT's dichotomy is *tight* — the chain branch yields a chain of length
  **exactly** `d` (never shorter), and the cycle branch is **unavoidable** at general `d`
  (minimal `0`-dof cycles on `4 ≤ m ≤ d` vertices admit no length-`d` chain), so Lemma 5.4 is
  load-bearing; the `d = 3` formalization dodged the cycle family only because `m ≤ 3` collides
  with the ambient `|V| ≥ 4`. (ii) KT's compact counting (4.6)–(4.9) unpacks as a charging
  argument over capped interior-degree-2 walks: walk determinism (two walks sharing their first
  vertex + edge are prefix-comparable) makes the per-incidence charge well-defined, the lollipop
  case is excluded by "a cycle on `≤ D` vertices is `0`-dof" (the boundary-index injection of
  partition classes into crossing edges), and the linking identity `i(d−2)+2 ≤ (D−1)(i−2)`
  (KT's display above (4.9)) is the *entire* chain-length↔dimension relation — no hidden floor.
  **Written** (23g-close): the `lem:chain-cycle-dichotomy` / `lem:chain-data-extract` proof
  prose (`molecular-induction.tex`). Pointer: `notes/Phase23-design.md` §(4.107)/(4.107.G);
  `notes/Phase23g.md`.

### `meet.tex` — Phase 21a (meet / projective duality)

- **`def:meet-complement-iso` / `complementIso`** — [done (`meet.tex`, R8
  readability rewrite `2f4d9fc9`)] **(b)**. **Stable insight:** the regressive
  product (meet) needs only the *nondegeneracy* of the wedge pairing
  `⋀ʲV × ⋀^(N−j)V → ⋀ᴺV ≅ ℝ`, not the oriented `j ↔ N−j` sign — the pairing
  matrix is a signed-permutation matrix and `complementIso` reads off only
  "diagonal ≠ 0"; the orientation/sign bookkeeping KT carries is deferrable to
  a consumer that actually reads an oriented meet. **Written** (R8, 2026-07-05;
  found by the D2a reconciliation 2026-07-07): the `def:meet-complement-iso`
  proof spells out the signed-permutation-matrix argument, ending "The argument
  needs only `ε_S ≠ 0`" (`ε_S = ±1`, the sign of the permutation taking `S` then
  `S^c` to increasing order; the sign bookkeeping is not carried). Pointer: `notes/Phase21a.md` *Decisions* +
  *Blockers*.

### `algebraic-induction.tex` — Phases 21 / 21b / 22a (Thm 5.5, Cases I/II/III, genericity device)

- **`lem:case-I-realization` (N6 composer)** — [done (`case-i.tex`
  `lem:case-I-dispatch`/`lem:case-I-realization`; R6 readability rewrite
  `87e81442`)] **(a)** thought 1 commit → reconned into N6-G1/G2/G3
  (2026-06-04). **Stable insight:** KT §6.2 Case I is a *trifurcation* (Lemmas
  6.2 non-simple, 6.3 `G/E′`-simple, 6.5 degree-2 vertex removal), not a
  uniform contraction recursion; and the realization motive must be
  *strengthened to general position* on the inductive legs (the composer's
  per-leg adapter consumes `HasGenericFullRankRealization`, while the
  induction threads only the bare motive). **Written** (R6, 2026-07-05; found
  by the D2a reconciliation 2026-07-07): `lem:case-I-dispatch`'s proof narrates
  the three-way case split verbatim, and `lem:case-I-realization`'s statement
  requires generic realizations of both inductive legs explicitly (since PROSE
  round 3 task 2.8, "suppose that `H` and `G/E(H)` have generic full-rank
  realizations"). Pointer:
  `notes/Phase22-realization-design.md` §1.5–1.6; `notes/Phase22a.md`.
- **conditioned motive `Pc := (G.Simple → GP) ∧ bare` (`theorem_55_generic`;
  folds into `lem:case-I-realization` prose)** — [done (`panel-layer.tex`
  `thm:theorem-55`'s statement and the paragraph before it, since PROSE round 3
  task 2.2; R1 readability rewrite `a85e849c`)] **(a)** G2a (`f35be5d`).
  **Stable insight:** the generic motive
  must be *conditioned on simplicity* — KT's "nonparallel, if `G` is simple"
  (printed p. 670); unconditional general position is *false* at the
  parallel-`K₂` base. **Written** (R1, 2026-07-03; found by the D2a
  reconciliation 2026-07-07): `thm:theorem-55`'s statement carries the
  conjunct for simple `G` (since PROSE round 3 task 2.2, "If `G` is simple,
  then `G` also has a generic full-rank realization"), and the following
  `fmlnote` states the parallel-`K₂` base admits no generic realization
  explicitly; since PROSE round 3 task 2.2 the paragraph before the theorem
  does, with the rank $D - 1$ that general position forces there. Since
  Phase 41b's item 4c the statement's conjunct is KT's own, "a nonparallel
  full-rank realization", which the conditioned generic motive of the
  induction gives at its end (`lem:nonparallel-of-generic`); the motive and
  the base's obstruction are unchanged. Pointer:
  `notes/Phase22-realization-design.md` §1.6.
- **contraction simplicity `rigidContract_simple` / `map_simple` (folds into
  `lem:case-I-realization` prose)** — [done (`case-i.tex`, Phase-27 C1 exposition)]
  **(a)** G2b (`b9000ef`). **Stable
  insight:** vertex-relabelling (`map`) is the *one* graph op that breaks
  `Simple` — it can manufacture both loops (collapse an edge's endpoints) and
  parallel edges (collapse two edges onto one pair), so unlike `↾`/`＼`/`-`/induce
  it has no unconditional `Simple` instance. This is *why* Case I trifurcates:
  `G/E′` simple is a genuine *case hypothesis* (Lemma 6.3), its failure routed to
  Lemma 6.5's vertex-*removal* (which does preserve simplicity). **Written**
  (Phase 27, this commit): a two-paragraph connective passage before
  `lem:case-I-realization` in `case-i.tex` sets out, source-side, that
  contraction is the one Case-I operation that identifies vertices (hence can
  create a loop from a surviving edge with both ends in `V(H)`, or a parallel
  pair from two surviving edges collapsing onto one end-pair), unlike the
  subgraph operations that preserve simplicity automatically — so `G/E(H)`
  simple is a genuine hypothesis — and maps the resulting three-way split onto
  KT Lemmas 6.2 (`G` non-simple), 6.3 (simple contraction), and 6.5 (Claim 6.6
  degree-2 vertex removal, itself simplicity-preserving). Pointer:
  `notes/Phase22-realization-design.md` §1.6; `notes/Phase22a.md`; KT
  pp. 673--676.
- **`lem:case-I-dispatch` / Claim 6.6 (the Lemma-6.5 arm) — the maximal rigid
  subgraph must be edge-saturated (Phase 22k L8a)** — [done (`case-i.tex`
  `lem:case-I-dispatch` + this ledger insight; flipped 22k-close; since PROSE round 3
  task 2.8 the proof of Claim 6.6 takes `G′` induced, and since round 5 task 3.7 it is
  `lem:claim-6-6`'s)] **(a)** the
  L8a-step-2 build surfaced it (2026-06-15). **Stable insight (a benign gap in
  KT-as-written):** KT's Lemma 6.5 / Claim 6.6 takes a *vertex-inclusionwise
  maximal* proper rigid subgraph `G'` and reads the degree-2 vertex `v` off the
  non-simplicity of the contraction `G/E(G')`. But contraction-non-simplicity has
  *two* modes (`rigidContract_not_simple`): a **parallel pair** — two surviving
  edges collapsing together, ⟹ the wanted `v ∉ V(G')` with two edges into
  `V(G')` — and a **loop** — a single `G`-edge with both ends in `V(G')` that
  survived `＼E(G')`, i.e. `G'` is *not* edge-saturated (an internal non-edge of
  `G'`). KT asserts the parallel conclusion directly, *silently assuming* `G'` is
  edge-saturated; the loop mode is reachable precisely because a rigid subgraph
  (`IsRigidSubgraph := H ≤ G ∧ H.IsKDof 0`) need not be induced. The faithful fix
  makes the saturation explicit: take `G'` *induced* — `G.induce V(G₀)` for the
  cardinality-maximal `G₀` — which kills the loop mode (`induce` carries exactly
  the internal edges, `IsLink.mem_induce_iff`), at the cost of one extra fact,
  *deficiency is antitone under edge addition at a fixed vertex set*
  (`deficiency_le_deficiency_of_le_vertexSet_eq`), to keep the induced subgraph
  rigid. Pointer: `notes/Phase22-realization-design.md` §1.70(c′);
  `notes/Phase22k.md`.
- **`lem:case-III` / `theorem_55.hsplit` (Case-naming + one-row shortfall)** —
  [done (`DESIGN.md` *Phase Case-naming…* + `case-iii.tex`; flipped 22k-close)]
  **(a)**. **Stable insight (the decisive distinction):** KT's cases key
  on the dof `k`, *not* the graph operation — **Case II (Lemma 6.8) is `k>0`**
  (`+(D−1)` rows suffice for the lower target `D(|V|−1)−k`), while the **`k=0`
  split is Case III**: eq. (6.12) reaches only `D(|V|−1)−1`, *one rigidity row
  short*, the missing row being the redundant-edge / `M(G̃)`-base argument of
  Lemma 6.10/6.13. Labelling by surface analogy ("degree-2 split ⇒ Case II") hid
  the single hardest sub-proof in KT. Pointer: `DESIGN.md` *Phase Case-naming
  must match KT's k-bookkeeping*; `notes/Phase21b.md` *Finding B*.
- **`lem:case-III-claim-6-11` / the redundant `ab`-row — where the real difficulty
  sits (Gap-2→3→1, Phase 22d)** — [done (`case-iii.tex`, 22d-close)] **(a)**. **Stable
  insight:** KT's discharge of the redundant `ab`-row factors as (Gap 2) a matroid-base
  fact (`ãb ⊄` some base of `M(G̃_v^{ab})`), (Gap 3) eq. (6.22) computing the rank of the
  *specific* restricted realization `R(G_v, q|_{E_v})`, and (Gap 1) a pigeonhole turning
  the matroid redundancy into a linear one. The research-shaped **kernel is Gap 3's eq.
  (6.22), which bottoms on KT footnote 6**: *one nonparallel realization attaining the
  rank ⟹ all generic ones do, and the already-chosen seed `q` restricted to `E_v` inherits
  algebraic independence, so it is itself generic and attains the rank.* This is a
  **rank-of-a-given-seed** statement — a different object from the *existence* of a
  full-rank realization (the form the project's IH motive `HasFullRankRealization`
  supplies), and the Phase-21b genericity device runs the opposite direction (one-point
  independence ⟹ existence of a good point) — which is why it forced the project's first
  algebraic-independence use (footnote 6: "*this* seed", not "*∃* a seed"; tracker
  `notes/AlgebraicIndependence.md`). So Gaps 3+1 share one kernel — "the rigidity matrix at
  the inductively-fixed seed attains the rank `M(G̃)` predicts" — the genuinely-new
  analytic content. **Whole chain green + axiom-clean at 22d-close:**
  the forward half of `lem:splitoff-kdof-criterion` (Gap 2; its own node until RECONCILE
  round 2 task 14 merged it there), `lem:case-III-gap3-minimalKDof` (Gap 3
  combinatorial), the seed-rank kernel (`lem:case-III-seed-rank-bridge` `def=0` rigidity
  transfer + `-seed-rank-upper` `def>0` upper bound + `-rank-attainment` exact rank), and
  the pigeonhole + row-set identity feeding `lem:case-III-claim-6-11` (Gap 1, the
  eq.-(6.18)/(6.22)⟹(6.23) discharge). **Written** (22d-close, this commit): the
  `case-iii.tex` proofs spell the Gap-2→3→1 argument out in full, including the
  footnote-6 rational-`Q`/alg-indep-non-root step and the row-set identity that instantiates
  the abstract pigeonhole at `G_v^{ab}` / `G_v`. **[Updated at Phase-30 close (RELAX,
  2026-07-10): the formalization retired the footnote-6 seed-rank kernel — the
  `lem:case-III-seed-rank-bridge`/`-seed-rank-upper`/`-rank-attainment` chain named above is
  deleted, each composition now taking a device-chosen seed off a finite polynomial product's
  zero locus. `case-iii.tex` states the eq.-(6.22) bound in rank-polynomial form
  (`lem:case-III-nested-rank-lower`); since PROSE round 3 (task 2.11) the remark after it
  states KT's footnote-6 argument (pp. 684–685) and the formal choice of normals beside it; the
  Gap-2→3→1 exposition otherwise stands, and the KT-side insight above is
  unchanged — footnote 6 is KT's actual argument.]** What stays *open* (deferred successor) is
  not Claim 6.11 but the **candidate-completion** that converts its redundant `ab`-row into
  the missing `+1` full-rank row (eq. (6.24)→(6.29)) + the Claim-6.12 disjunction. Pointer:
  `notes/Phase22d.md`; ROADMAP §22d; KT pp. 684–685, eq. (6.22) + footnote 6.
- **`lem:case-III-candidate-row` / `lem:case-III-columnop` — the eq. (6.27) transport's off-`v`
  vanishing is the eqs. (6.14)–(6.16) *column operation*, not the seam + eq. (6.43)** — [done
  (`case-iii.tex`, prose final since 22e; flipped 22k-close; since PROSE round 3 task 2.12 the
  candidate-row statement is KT's rank bound at KT's eq.-(6.12) `(G, p₁)` with its subspace `L`,
  and its proof puts the rows of `R(G_v^{ab} ∖ (ab)i*, q)` in the row space before the count,
  `F-158`; since RECONCILE round 2 task 7 it pins `case_III_rank_certification`, of which it is
  the case `(G, p₁)`, its framework that of `def:case-III-candidate`)]
  **(c)** (Phase 22e capture — a reroute correcting a mis-identified mechanism). **Stable insight:**
  KT eqs. (6.27)→(6.28) claim the transported row `w`'s `V∖{v}` part vanishes; a Phase-22e recon
  found *which* fact makes it vanish was mis-read. The transported row collapses (using the eq.-(6.24)
  decomposition `g = 0`) to `w = hingeRow v a ρ_g` with `ρ_g = Σⱼ λ_{(ab)j} r_j ≠ 0`, supported on
  *both* columns `v` and `a`: in the natural frame `w S = ρ_g(S v − S a) = −ρ_g(S a) ≠ 0` at
  `S v = 0`, so it does **not** vanish off `v` on its own. The vanishing is KT's eqs. (6.14)–(6.15)
  column operation `col_a += col_v`, modelled as the `≃ₗ` automorphism `Φ S = update S v (S v + S a)`
  (`columnOp`): `w(Φ S) = ρ_g((S v + S a) − S a) = ρ_g(S v)`, pure `v`-column. eq. (6.43) (the
  `a`-block of the eq.-(6.24) vanishing combination is `0`) is a *Claim-6.12* (`M3`-case) fact, not
  this one — the project briefly wired it as the candidate-row input before the recon corrected it.
  **Construction-core simplification (22e, `lem:case-III-candidate-row-construction`):** the
  combination needs no per-row `λ`-expansion — the redundant row's *common* element `wGv`
  (its `G_v`-row part `= r i* − wOther`) is a single `ab`-block element, hence `hingeRow a b ρ`
  for one `ρ ∈ r(p(e₀))` (by `span_panelRow_edge_eq`); the whole transport collapses at that one `ρ`
  to `w = hingeRow v a ρ`, with `hingeRow v b ρ` the genuine transported `(vb)i*` rigidity row.
  Pointer: `notes/Phase22e.md` *Decisions*; KT pp. 683–686 (eqs. 6.14–6.16); `lem:case-III-columnop`
  + `lem:case-III-candidate-row` proof + `lem:case-III-candidate-row-construction`.
- **`lem:case-II-realization` / eq. (6.12) degenerate placement** — [done
  (`case-ii.tex` / `case-iii.tex`, prose final since 22h; markers flipped 22k-close; since PROSE
  round 3 task 2.9 the proof of `lem:case-II-realization` gives KT's construction, then
  eq. (6.12) with `L = q(ab)`, which the panel model forces, and the row form of KT's column
  operation; since Phase 41e's U12 (`90dc64a4`) that count is `lem:case-II-realization-placement`'s,
  made in its proof from a realization of `G_v^{ab}` of any rank (`N + D − 1`, one row short at a
  rigid one) and pinned as stated, and the proof of `lem:case-II-realization` applies it with
  `t = 1`)] **(a)**. **Stable insight:** KT's construction (Lemma 6.8, eq. 6.12) is
  *row-side with a degenerate placement* — `p1(vb) = q(ab)` places `v`'s new
  hinge *at the* `e₀=ab` *hinge of the inductive realization*, so column ops make
  `R(G,p1)` block-triangular with the `vb`-row reproducing the `e₀`-row; a slight
  rotation (Lemma 5.2 semicontinuity) lifts to nonparallel. The motion-side route
  KT gestures at ("a motion constant on `V(G)∖{v}`") is unsound — a `G`-motion
  need not be (`G−v` isn't rigid). **Stratum-1 Lean refinement (Phase 22c):** the
  reproduction is the *shear in one panel-normal slot* — placing `v`'s normal at
  `n_a + t·n_b` makes the `vb`-extensor `=` the `ab`-extensor *for any `t`* (the
  `n_b∧n_b=0` term, `panelSupportExtensor_add_smul_right`), while `t≠0` keeps the
  `va`-extensor `= (-t)·` the `ab`-extensor `≠0` (`_left`) — so the `t=0` placement
  `v=a` is the trap (zeros the `va`-line, a degenerate candidate), and KT's genuine
  eq. (6.12) candidate needs `t≠0`. The `+(D−1)` lower bound is then the pin-a-body
  `Sum.elim` of the new edge's `D−1` rows and the IH-transported old block.
  Pointer: `notes/Phase21b.md` *Finding A*; `notes/Phase22c.md` (stratum 1).
- **`lem:case-I-realization` realization mechanism — KT eq. (6.3) block-triangular
  rank-ADDITION** — [done (`case-i.tex` `lem:case-I`; R6 readability rewrite
  `87e81442`)] **(c)** *(landed via a block-triangular reframe; the
  reroute that preceded it was project-side, see note)*. **Stable insight:** Case I's
  realization is KT eq. (6.3)'s block-triangular **rank-addition**: the rigid-block
  rows (edges `E(H)`) occupy *only* the `V(H)` columns (the matrix's top-right `0`),
  so at *one* placement the rigid-block rank `D(|V(H)|−1)` and the surviving-edge
  (`E(G)∖E(H)`) rank `D(|s_c|−1)` **add** to `D(|V(G)|−1)`, and the genericity device
  reads rigidity off that independent-row *count*. The two row-blocks are made jointly
  independent by the **exterior-column projection** onto `V(G)∖V(H)` (where the
  rigid-block rows vanish — the row-side of the top-right `0`); crucially there is
  **no** need for a common placement on which *both* legs are simultaneously rigid.
  *Project-side reroute note (excluded from the source-side core per the inclusion
  criterion):* an earlier draft formalized this as a motion-space **common-seed splice
  glue** (one `q₀` rigid on both legs) — a re-expression of KT's clear block-triangular
  structure that the project's motion-space rigidity model made the *natural*
  composition; it type-checked but kept demanding undischargeable bridge hypotheses
  (`hcrig`→`hpinc`→`htransportGP`→`∀`-GP), and was abandoned for the row-addition above.
  That divergence is a *process* lesson — project-side, not a source-side
  difficulty → `DESIGN.md` *Match the source's argument structure, not just its
  conclusion*. **Written** (R6, 2026-07-05; found by the D2a reconciliation
  2026-07-07): `lem:case-I`'s proof states the block-triangular rank-addition
  and the exterior-column-projection argument in full, working from a single
  seed with no simultaneous-rigidity requirement on both legs. Pointer:
  `notes/Phase22-realization-design.md` §1.13–§1.16; `notes/Phase22a.md`.
- **`lem:case-I-realization` N6-G3 / Claim 6.4 — the splice's contraction leg is
  `G ＼ E(H)`, not the relabelled contraction; the collapse is placement-side** —
  [done (`case-i.tex` `lem:claim-6-4`; landed 22b-close `8b375212`, polished by
  the R6 readability rewrite `87e81442`; marker corrected by the D2a
  reconciliation 2026-07-07 to match this entry's own "Written" line below)]
  **(a)** thought "pure leg-data geometry" → reconned into G3a/G3b/G3c
  (2026-06-05). **Stable insight:** KT's Case-I block matrix (eq. 6.3) splices the
  rigid block `R(G′,p1)` against `R(G,p; E∖E′, V∖V′)` — the *parent restricted to
  the surviving edges* `E(G)∖E(H)`, i.e. `G.deleteEdges E(H)` (a genuine subgraph),
  **not** the abstract relabelled contraction `G/E′`. The vertex-collapse `V′↦v∗`
  is entirely a *placement* operation (eq. 6.7's `p_{E∖E′}`, with `v∗` realized as
  a `d`-dimensional body rather than a panel), and **Claim 6.4** (eq. 6.9) is the
  rank-transport that the surviving-edge realization of `G ＼ E(H)` attains the
  contraction's rank — riding on the algebraic-independence (general position) of
  the joint `p1`/`p2` coefficients. The "contract the graph then splice it back"
  reading conflates a graph operation with a placement one; the formalization is
  forced to keep the splice leg `≤ G` and carry the collapse on the seed.
  **Sharpened at G3a (`a…`, 2026-06-05):** the math-first pass confirmed Claim 6.4
  is *irreducible* — the natural Lean lever (the motion space sees only linking-edge
  support extensors) does **not** discharge it, because `collapseTo r V(H)` redirects
  each surviving edge's *endpoints*, so its support extensor
  `panelSupportExtensor (q u) (q v)` uses *different normals* in `G/E′` vs.
  `G ＼ E(H)` and the spans differ — recovering the rank at the un-collapsed endpoints
  is exactly the algebraic-independence content. So the rank-transport across the
  relabel is genuinely new analytic content (not a structural rename), and G3a carries
  it as the explicit hypothesis `htransport` (green-modulo). **Final form (block-triangular
  reframe, §1.13–§1.16):** the residual is now the red node `lem:claim-6-4` = the surviving
  block's *exterior-column-projected row-independence* (`(extProj V(H)).dualMap`, the
  `V∖V′`-restricted rank `D(|s_c|−1)` of eq. (6.9)), carried by `case_I_realization` in the
  `Qc`-non-root form (`∃ Qc ≠ 0, ∀ q, eval q Qc ≠ 0 → …`) — *not* the `∃`-form `htransport`,
  and *not* a `∀`-general-position statement. (The `∀`-GP-vs-generic-locus distinction — KT's
  "generic" is a Zariski-open *locus* / rank-poly non-roots, never "every GP placement" — was
  itself a recurring project-side trap; process lesson in `DESIGN.md` *Match the source's
  argument structure …*.) Pointer: `notes/Phase22-realization-design.md` §1.7, §1.13–§1.16;
  `notes/Phase22a.md` *Decisions*; `notes/Phase22b.md` (the discharge).
  **Sharpened at U3b (§1.22, 2026-06-05):** the exterior-projection rank-preservation reduces
  (mathlib dual API) to `Z ⊔ range(extProj V(H)) = ⊤`, whose one real-content fact is the
  rigid-block **pin-count** `finrank(pinnedMotionsOn V(H)) = D(|scᶜ| + 1 − |V(H)|)`. **Stable
  insight (the §1.21 correction):** a framework rigid on a *proper* vertex set `V(F) ⊊ α` does
  **not** have a zero residual after pinning a body — its null space carries `D·|V(F)ᶜ|` free
  *isolated-body* dimensions (one free screw per body outside the graph). So the clean `D(|sc|−1)`
  projected rank of Claim 6.4 survives by an **exact free-isolated-body cancellation** between the
  row-space gain and the projection's column loss, certified by the pin-count — not by a
  zero-rank-loss pin. The pin-count itself is `pinnedMotionsOn t = pinnedMotionsOn (V(F) ∪ t)`
  (rigidity propagates `S r = 0` over `V(F)`) ⇒ exact free count `D·|(V(F)∪t)ᶜ|` ⇒ incl.–excl. on
  `|V(F) ∩ t| = 1`. Pointer: §1.22; `Pinning.lean`
  `finrank_pinnedMotionsOn_of_isInfinitesimallyRigidOn_vertexSet_inter_eq_singleton`.
  **Sharpened at U3a/route-(i) (§1.23–§1.24, 2026-06-05):** the rank-transport needs the
  contraction's generic realization *rigid at the relabel selector* `endsᵐ = f ∘ ends`, but
  the IH motive `HasGenericFullRankRealization` carries a *free* endpoint selector with no
  link-recording invariant — so the rigidity does not transport to `endsᵐ` (the same gap is the
  `H`-leg's `hswap`). **Stable insight:** a panel-hinge realization's hinge constraint reads
  `supportExtensor e = panelSupportExtensor (normal (ends e))`, so the motion space *depends on
  the selector*; transporting rigidity across a relabel needs both selectors to record the same
  graph's links (then they agree up to swap and the motion spaces coincide). The honest fix is to
  **strengthen the motive** to carry "the realization's `ends` records its own graph's links",
  which then derives the relabel-leg transport *and* the `H`-leg alignment. **Written (22b-close,
  this commit):** the `lem:claim-6-4` blueprint proof now spells out the three-brick assembly
  (U3a alignment / U3b zero-rank-loss / U2-at-U1 collapse-relabel reproduction) — `done`. The first
  exposition to land, so the *Proof verbosity* write-stage codification (lines 57–63) can now be
  revisited. Since PROSE round 3 task 2.7 the proof gives the assembly in four steps, in KT's
  terms: the contraction's rank; the deletion of the columns of `r` by KT Lemma 5.1; KT's normals
  `q₀`, which give the bodies of `H` the normal of `r` (p. 675); and the polynomial `Q`. The
  passage before `lem:rows-polynomial-in-normals` gives KT's two-step proof of the claim. Since
  RECONCILE round 2 task 6 the node states the rank at one point, as its pin does, and the proof
  keeps the first three steps and the spanning forms at `q₀`; the polynomial `Q` is
  `lem:rank-polynomial-IH-relabel-proj`'s, at every deficiency.
- **`lem:case-I-realization` N6-G3-G3c / the two splice legs live on *different*
  body sets, `V′` and `V∖V′ ∪ {v∗}`** — [done (`case-i.tex`, Phase-27 C2 exposition)]
  **(a)** thought "pure green-brick
  assembly (`buildable`)" → reconned into G3c-i/ii/iii (2026-06-05). **Stable
  insight:** KT eq. (6.3)'s second block is `R(G,p; E∖E′, V∖V′)` — the parent
  restricted to surviving edges *and surviving bodies* `V∖V′`; the rank bookkeeping
  `D(|V′|−1) + D(|V∖V′ ∪ {v∗}|−1) − k = D(|V|−1)−k` is a sum over **two distinct body
  sets**, the rigid block's `V′` and the contraction's `V∖V′ ∪ {v∗}`. The contraction
  leg is rigid *only* on `V∖V′ ∪ {v∗}` (the surviving edges leave the interior `V′∖{v∗}`
  free), not on the parent's full `V`. KT's own splice respects this body-set split;
  the formalization's earlier (all-of-`V`-leg) couplings had collapsed `sc := V(Gc)`
  because every prior leg *was* rigid on its full vertex set — the contraction is the
  first leg that is not, which exposes the collapse and forces the witness-transfer
  producers (rank polynomial, coupling) to thread a per-leg body set `sH`/`sc` and
  finish on the honest base glue `isInfinitesimallyRigidOn_of_splice` (which always
  supported arbitrary body sets). *(Borderline by the sharpened inclusion criterion:
  the body-set restriction is something KT states in eq. (6.3); our coupling just
  hadn't encoded it. Kept because the `V∖V′`-body bookkeeping is load-bearing KT
  content the splice rank-count rests on, and the "splice contraction = rigid on all
  of `V`" reading is a natural mis-step the formalization forced open.)*
  **Written** (Phase 27, this commit): the expanded connective passage after
  `lem:case-I-splice-seed` in `case-i.tex` spells out, source-side, the two
  body sets `V′ = V(H)` (rigid block) and `s_c = (V∖V′) ∪ {r}` (contraction);
  why the contraction leg is rigid on `s_c` alone and not on all of `V` (the
  surviving edges `E∖E′` never touch the interior bodies `V(H)∖{r}`, which are
  therefore left free); and how the rank count balances (KT's top-right zero
  block makes the two families disjoint, and the shared body `r` — counted once
  from each side — gives `(|V′|−1)+(|s_c|−1)=|V|−1`, so
  `D(|V′|−1)+D(|s_c|−1)−k = D(|V|−1)−k`, KT's closing line of Lemma 6.3). The
  surviving block's rank is reconciled to the contraction's rank on `s_c` by the
  pin-a-body Lemma 5.1 (KT eqs. (6.5)/(6.9)). Pointer:
  `notes/Phase22-realization-design.md` §1.8; `notes/Phase22a.md` *Decisions*;
  KT pp. 673--675, eq. (6.3).
- **`lem:case-I-realization` N4 union↔contraction crux
  (`rigidContract_isMinimalKDof`)** — [done (`case-i.tex`, Phase-27 C3 exposition; the node
  follows `lem:contraction-minimality` in `molecular-induction.tex` since PROSE round 5)]
  **(a), model-induced**. **Stable
  insight:** `Matroid.Union` does *not* commute with contraction, so
  `M((G/E(H))̃) = M(G̃)/E(H̃)` is not a rename — it holds only because the `D`-fold
  union *rank-saturates* on a rigid subgraph's fibers, reached via the *count*
  condition, not a matching re-decomposition (an arbitrary decomposition of
  `I ∪ J` is not factor-aligned). *(The most infrastructure-flavored of the (a)s
  — the difficulty is partly induced by the project's `D`-fold-union model of
  `M(G̃)`.)* **Written** (Phase 27, this commit): the expanded proof of
  `lem:rigidContract-isMinimalKDof` in `case-i.tex` spells out, source-side, that
  the contraction identity `M((G/E(H))̃) = M(G̃)/E(H̃)` is not a bookkeeping rename
  — contraction does not distribute over the `D`-fold cycle-matroid union
  (union-of-contractions ≠ contraction-of-union) — and holds here only because the
  contracted-out fibers `E(H̃)` *rank-saturate* the union: rigidity (`def(H̃)=0`)
  forces `rank M(H̃) = D(|V(H)|−1) = D·r_cyc(E(H̃))`, so the fibers pack into `D`
  edge-disjoint spanning trees on `V(H)` — precisely KT's own Lemma-3.5 claim (3.1),
  which the graph collapse of `V(H)` needs and a non-rigid `H` fails. The
  coincidence is reached through the `(D,D)`-count condition (submodularity +
  monotonicity of the cycle rank), not a factor-aligned re-decomposition. Source
  verified: KT Lemma 3.5 + eq. (3.1), p. 658. Pointer: `notes/Phase22a.md`
  *Decisions* (N4c COUNT route).
- **`lem:case-I-realization` / Claim 6.4 — rank-genericity vs. general position
  (one condition in KT, two in Lean)** — [done (`case-i.tex`, Phase-27 C4 exposition)]
  **(a)** general position had to
  be split out of KT's single "generic" hypothesis during the N6b/N6c + G2c
  coupling build. **Stable insight:** KT's §5.1 "generic" (KT 2011, p. 668)
  bundles *two* conditions under one "vertex coordinates algebraically independent
  over ℚ" hypothesis — configuration **non-degeneracy** (KT's *nonparallel*:
  every panel pair meets in a `(d−2)`-flat) and **rank-maximality** — and Claim
  6.4 (p. 675, inside Lemma 6.3's splice) reads *both* off that single assumption,
  with no separate general-position check and no intersection of loci. KT never
  writes "general position" (0 occurrences), and footnote 4 (p. 668) shows the
  algebraic-independence definition is a *deliberate* fusion ("to make our proof
  simpler"). The formalization is forced to separate them: the genericity device
  certifies only the rank/corank (maximal-minor) polynomial, while general
  position is the *separate* `(G2)` factor `exists_generalPosition_polynomial`
  (off-diagonal product of leading `2×2` minors), and the coupling
  `hasFullRankRealization_of_couple_ofNormals` takes a shared non-root of the
  *product* (per-leg rank polynomial × GP factor). **Written** (Phase 27, this
  commit): a three-paragraph connective passage after `lem:case-I-realization` in
  `case-i.tex` states, source-side, the two conditions KT fuses under §5.1's one
  "algebraically independent over ℚ" hypothesis — configuration non-degeneracy
  (KT's *nonparallel*, `def:panel-general-position`) and rank-maximality — and
  that Claim 6.4 (p. 675) reads both off it with no separate check, footnote 4
  (p. 668) flagging the fusion as a deliberate simplification; then how the
  formalization separates them into the rank/corank polynomial (the genericity
  device, `lem:genericity-device`) and the *separate* general-position polynomial
  (the product over distinct body pairs of the leading `2×2` minor, nonzero at a
  Vandermonde/moment-curve seed, `lem:moment-curve-general-position`), coupled by
  a shared non-root of the product of the two per-leg rank polynomials with the
  GP factor. Since PROSE round 3 task 2.8 the passage is two paragraphs after
  that lemma's note, and the polynomials and their product are in its proof; the
  passage names Lemma 6.3's proof (pp. 674--675), where the one choice gives both.
  Source verified: KT §5.1 + footnote 4, p. 668; Claim 6.4, p. 675.
  Pointer: `notes/Phase22-realization-design.md` §0, §1.1; `notes/Phase22a.md`
  *Decisions* — (G2) / N6b–N6c.
- **`lem:case-III-claim612-p3-placement` — the third candidate via the graph iso
  `Gᵥᵃᵇ ≅ Gₐᵛᶜ` (KT eqs. (6.31)–(6.41))** — [done (`case-iii.tex`, prose final since 22h;
  marker flipped 22k-close; since PROSE round 3 task 2.14 the proof says that KT add the columns of
  `a` to those of `c` (p. 687), as the pin's column operation does, not `col_a += col_c` as below,
  and builds `(G, p₃)` from `(Gₐᵛᶜ, q_ρ)` as `(G, p₁)` from `(Gᵥᵃᵇ, q)`; since RECONCILE round 2
  task 7 it pins `case_III_rank_certification` at the roles `(a, c, v)`, as
  `case_III_arm_realization_M3` applies it)] **(a)** (Phase 22e
  capture). **Stable
  insight:** Claim 6.12's third candidate `p₃` exists *because `a` is also a degree-2 vertex* — KT
  splits off at `a` along `vc`, and `Gₐᵛᶜ` is isomorphic to `Gᵥᵃᵇ` (via `ρ(v)=a`, `ρ(u)=u`), so the
  whole eq.-(6.29) candidate-completion machine reruns at the swapped roles. KT compresses this into a
  half-page of matrix manipulations (eqs. (6.35)→(6.41): a column op `col_a += col_c`, the
  substitutions `p₃(va)=q(ac)`, `p₃(vb)=q(ab)` of eq. (6.34), and a row reduction mirroring `R(G,p₁)`)
  whose end state is the block-triangular eq. (6.41) with the `M₃` top-left block. The formalization
  must make the graph-iso transport explicit (the `ofNormals` graph-swap defeq trap, the project's
  recurring `IsInfinitesimallyRigidOn`-`convert` timeout). KT's densest single step in §6.4.1.
  *Sharpened at 22g (§1.48–§1.49):* the `M₃` candidate is realized at the **same** inductive seed
  transported by the relabel `ρ = (a v)` — eq. (6.44) forces it (a second IH application would
  produce a different `r`) — and KT's Lemma 6.10 receives hypothesis (6.1) and invokes Lemma 4.6
  *itself* to choose the adjacent degree-2 pair, so the formalized induction must hand the `k=0`
  branch the full conditioned IH rather than pre-split data. Pointer:
  KT pp. 687–689, eqs. (6.31)–(6.41); `notes/Phase22e.md` *Lemma checklist* N7;
  `notes/Phase22-realization-design.md` §1.48–§1.49.
- **`lem:case-III-claim612-eq644` — eq. (6.44) routes `M₃` onto the same `r`** — [done (`case-iii.tex`,
  prose final since 22h; marker flipped 22k-close)] **(a)**
  (Phase 22e capture). **Stable insight:** the three candidates `M₁/M₂/M₃` only collapse to a *single*
  contradiction because they all test the **same** vector `r`. `M₁/M₂` share `r := Σⱼ λ_{(ab)j} rⱼ(q(ab))`
  by construction; `M₃`'s row is `Σⱼ λ_{(ac)j} rⱼ(q(ac))`, a priori different. Eq. (6.44) identifies it as
  `−r`, and the mechanism is precisely *that `a` is degree-2*: in `Gᵥᵃᵇ` only `ab` and `ac` are incident
  to `a`, so the `a`-column block of the eq.-(6.24) redundant-row vanishing (eq. (6.43), green
  `lem:case-III-acolumn-zero`) has only two surviving sums, giving `Σⱼ λ_{(ab)j} rⱼ(q(ab)) + Σⱼ λ_{(ac)j}
  rⱼ(q(ac)) = 0`, i.e. `M₃`'s row `= −r`. The degree-2-at-`a` hypothesis is doing real work here, not just
  enabling `p₃`. Pointer: KT p. 691, eqs. (6.43)–(6.44); `notes/Phase22e.md` *Lemma checklist* N8.
- **`lem:case-III-claim612-line-in-panel-union` — the point-join↔panel-meet duality bridge** —
  [done] **(c)** (Phase 22e capture, N3 design pass; landed Phase 22f, blueprint prose final).
  **Stable insight:** the span-(6.45) finish
  silently uses Grassmann–Cayley *projective duality*, the genuinely-new content the original single
  N3 had buried. A projective line `L` in `⋀²ℝ⁴` has *two* extensor presentations of the same
  1-dimensional subspace: as a **point-join** `pᵢ∨pⱼ` of two points on it (the span side, what
  Lemma 2.1 feeds via `omitTwoExtensor`) and as a **panel-meet** `C(L) = panelSupportExtensor n_u (·)
  = complementIso(n_u ∧ ·)` of two hyperplanes through it (the annihilated side, what the row-space
  criterion N4 tests). When `L ⊂ Π(u)` these agree up to a nonzero scalar, so `r⊥C(L) ⟹
  r(pᵢ∨pⱼ)=0` — the bridge that lets the contrapositive's annihilation (panel-meets) reach Lemma
  2.1's spanning family (point-joins). *Phase-22f design-pass (route settled):* the "agree up to
  scalar" step is exactly that both presentations live in the **1-dimensional** exterior square `⋀²W`
  of `W = {n_u, n'}^⊥`. The clean realization avoids any Hodge-star API: both extensors lie in the
  1-dim `Ω = ` the `b.toDual`-orthogonal complement (in `⋀²ℝ⁴`) of the 5-dim shared-direction span
  `Φ̃ = n_u ∧ ℝ⁴ + n' ∧ ℝ⁴`. The meet `complementIso(n_u ∧ n') ∈ Ω` is the green step (i); the join
  `w₀ ∧ w₁` (`w_i ∈ W`) is in `Ω` because the coordinate pairing `b.toDual(w₀ ∧ w₁)(n_u ∧ t)` expands
  (reconciliation `b.toDual = pairingDual ∘ map toDual`) as the **Gram determinant**
  `det [[w₀·n_u, w₀·t],[w₁·n_u, w₁·t]]`, vanishing by the column of zeros `w_i · n_u = 0`. The
  exposition crux: `⋀²ℝ⁴` carries **two distinct bilinear forms** — the coordinate inner product
  `b.toDual` (Kronecker / Gram-determinant) and the volume/wedge pairing `vol(· ∧ ·)` — coinciding
  *only* through `complementIso`; the bridge runs on the coordinate one. Irreducible new infra: the
  reconciliation lemma (no Hodge/decomposable-dual API). Pointer: KT p. 691, eq. (6.45); `meet.tex`
  `def:meet`/`def:meet-complement-iso`; `notes/Phase22f.md` *Current state* + *Membership route —
  settled verdict*.
- **`lem:case-III-claim612` / the span-(6.45) + Lemma-2.1 finish — Claim 6.12 is a genuine
  existential over *free* lines, not a three-fixed disjunction** — [done (22g, the existential
  restate)] **(a)** (Phase 22e capture as (c); upgraded at the Phase-22g reroute). **Stable
  insight:** KT state Claim 6.12 as "at least one of `M₁, M₂, M₃` has full rank", which reads as a
  disjunction over three fixed candidate supports — but three fixed supports cannot carry the
  contradiction: three `2`-extensors span at most 3 of the 6 dimensions of `⋀²ℝ⁴`, so
  `r ⊥ C₁, C₂, C₃` alone never forces `r = 0`. The load-bearing quantifier is KT's "*for some
  choice of lines* `L ⊂ Π(a)`, `L' ⊂ Π(b)`, `L'' ⊂ Π(c)`" — the lines are **free**, and the honest
  form is the premise-free existential *for some pair `(i,j)` of the four witness points,
  `r̂(p̄ᵢ ∨ p̄ⱼ) ≠ 0`*, proved by the clean contrapositive: `r` annihilating all six joins
  annihilates the span (6.45) — Lemma 2.1 makes the six joins of four linearly-independent
  homogeneous vectors a basis of `⋀²ℝ⁴ ≅ ℝ⁶` — so `r = 0`, contradicting `r ≠ 0`. The deepest
  linear-algebra fact of the program (Lemma 2.1) discharges the hardest case's final step; the
  realization producer consumes the existential by building its candidate placement so its hinge
  line IS the witness join's line. **Written** (22g: the `lem:case-III-claim612` statement + proof
  prose carry the existential form and the why-not-three-fixed dimension count). Pointer: KT
  p. 691, eq. (6.45); `notes/Phase22-realization-design.md` §1.38–§1.39; `notes/Phase22g.md`.
- **`lem:case-III` `|V|=3` base — the `k=0` split recursion bottoms on a *direct* triangle
  realization** — [done (`case-iii.tex` *The triangle floor*, 22h-close; since PROSE round 3 task
  2.15 the opening of its subsubsection *The case of general `d`*, which says that KT Lemma 6.7(i)
  (p. 677) treats the triangle as a case of its own)] **(a)** (Phase 22g
  capture, §1.46–§1.48). **Stable insight:** the `d=3` Case-III induction
  genuinely reaches the triangle (`|V|=3`), and there the split-off graph `G_v^{ab}` is the
  *non-simple* double-edge `K₂` (the surviving `ab`-edge plus the fresh `e₀`) — so the inductive
  motive's general-position conjunct ("nonparallel, *if simple*") is unavailable by any route, and
  with it the candidate placement's transversality input (`hgab`, the independence of the two
  split-leg normals). KT cover this floor compactly (a triangle is `0`-dof; its realization is the
  3-panel cycle of Lemma 6.7(i) / the Lemma 5.4 family); the formalization must realize the
  triangle *directly* — third-edge/vertex-pin counting, then a cyclic-seed realization — rather
  than recurse. **Written** (22h-close): the *triangle floor* prose block in `case-iii.tex`
  (preceding `lem:triangle-third-edge`) spells out why the floor exists. Since Phase 31 (R1-3)
  the live path packages the triangle as the `m = 3` instance of `lem:cycle-realization` (KT
  state Lemma 5.4 at `3 ≤ |V| ≤ D`); the standalone three-normal assembly
  (`lem:triangle-realization` + T1–T4) is retained off-path as the accessible worked instance.
  Pointer: `notes/Phase22-realization-design.md` §1.46–§1.48 (T1–T4 signatures);
  `notes/Phase22g.md`; `notes/Phase31.md`.
- **`lem:case-III` general `d` (Lemma 6.13) — the `d`-chain dispatch + the `⋀^{d−1}(ℝ^{d+1})`
  duality finish (eq. 6.67)** — [done (`case-iii.tex` *The general-`d` chain dispatch* narrative +
  the restated `lem:case-III`, Phase-23 close; since PROSE round 3 task 2.15 the subsubsection *The
  case of general `d`*: its opening, and the proofs of `lem:case-III-chain-discriminator` and
  `lem:case-III-chain-dispatch`, KT eq. (6.66) as the relation of eq. (6.52) read at `vᵢvᵢ₊₁`; the
  span is of the `D` joins of `d − 1` of `d + 1` points built from the `d` panel normals (KT p.
  698), not of "the `d+1` chain-panel normals" as in (ii) below)] **(c)**
  (Phase 23b/CHAIN-open capture 2026-06-17,
  sharpened across 23b–23f; owner-flagged 2026-06-18 "this exposition must be absolutely clear" —
  the Lean economizes, the prose must not). **Stable insight** (source-verified against KT §6.4.2
  eqs. (6.46)–(6.67)): KT's "exactly the same as `d=3`" (p. 692) compresses two genuinely-hard
  moves. (i) The `d` candidate frameworks are **re-views of ONE base** `(G₁,q₁)` — the single
  `v₁`-split (6.46) — tied by the index-shift isos `ρᵢ` (6.54–6.56, "exactly the same framework"),
  not `d` separate splits; and the **single redundancy `r` (Claim 6.11, applied once at the base)
  is carried `±`-ly across the `d` panels (6.60–6.66) by whole-matrix bookkeeping with `r` abstract
  and the member MOVING** (KT's (6.62) puts the redundant row on a *different* row of `R(G,pᵢ)` for
  each `i` — no fixed-functional transport exists; the natural-looking fixed-member-transport shape
  is a trap, the *member-mapping wall*). The per-step carry IS the degree-2 column-vanishing read
  of (6.44)/(6.52) iterated along the chain, and the spliced candidate panel is no harder than any
  other — the panel block is read off the seed alone, graph-independent
  (`baseRedundancy_perp_interior_reproduced_panel`). Each candidate's (6.64)–(6.65) count is
  certified inline as ONE jointly-independent row family (the `D−1` panel rows + the `±r` row +
  the trimmed base block), not via a separate block-rank lemma. (ii) The finish (6.67) is
  **Lemma 2.1 at general grade** (`span_omitTwoExtensor_eq_top`): the `D` joins of the `d+1 = k+2`
  chain-panel normals span the screw space, forcing the discriminator's matched candidate — at the
  homogeneous-vector layer, so no new algebraic-independence obligation arises (OD-4 resolved,
  `notes/AlgebraicIndependence.md` row §Phase-23(b)). **Written** (Phase-23 close): the
  three-step narrative block preceding `lem:case-III` in `case-iii.tex` (one base / the ±r carry
  with the member moving / the (6.67) discriminator), with `lem:case-III` restated at general
  grade. Pointers: KT pp. 692–698, eqs. (6.46)–(6.67); `notes/Phase23-design.md` §(o‴)(I.8.22),
  §(4.107)–(4.109); the project-side fixed-functional detour → `DESIGN.md` *Match the source's
  argument structure …*.
  **R2 readability-rewrite note — delivered (R2 slice 3, 2026-07-05):** the seeded ask (narrate
  KT's own §6.4.1 (`d=3`, `D=6`) → §6.4.2 (general `D`) two-stage structure explicitly, flagging
  which steps lift verbatim vs. which are genuinely new at general `d`) landed in the
  `case-iii.tex` connective paragraph opening *The general-`d` chain dispatch*: Claim 6.11 and
  Lemma 2.1's span argument are named as the verbatim-lifted pieces, the `±`-carry transport across
  the chain's `d` panels as the genuinely new bridge between them. (Since PROSE round 3 task 2.15
  that paragraph is part of the opening of the subsubsection *The case of general `d`*, which
  gives Claim 6.11 and the span of KT eq. (6.67) "as for `d = 3`", and between them the
  isomorphisms that rename the one realization and KT eq. (6.66).) The narrative also promoted (S3,
  `notes/Phase23-cleanup.md`) into two blueprint nodes — `lem:case-III-chain-discriminator`
  (`chainData_fire_discriminator`) and `lem:case-III-chain-dispatch` (`chainData_dispatch`) — with
  `lem:case-III`'s own proof shortened to cite the dispatch node rather than re-narrate the
  mechanism inline.
- **`lem:case-III-candidate-dispatch-d3` / `case_III_candidate_dispatch` — the `d = 3` Case-III
  worked concrete case (Lemma 6.10) as an accessible entry point to the general Lemma 6.13** —
  [done (`case-iii.tex`, Phase-27 A2-x worked-case exposition; since PROSE round 3 task 2.13 the
  lead says that KT use Lemmas 4.6 and 4.8 at `d = 3` (p. 680), and that only the short-cycle case,
  with Lemma 5.4, does not arise once `|V| ≥ 4` (KT Lemma 6.7, p. 682))] **(b)**, a *worked-case*
  deliverable (a sibling to the reroute-triggered entries, not one of them): KT's own
  concrete-first pedagogy (§6.4.1 before §6.4.2), presented as the accessible instance of the
  general argument. **Stable insight:** the `d = 3` case is *genuinely* simpler than the general
  Lemma 6.13, not a mechanical specialization — it drops the chain discriminator (three *fixed*
  candidates via a case split over three panels, not a discriminator ranging over a length-`d`
  chain's interior), the iterated chain transport (the third candidate needs one vertex relabel
  `v ↔ a`, not a column op per interior vertex), the chain-vs-short-cycle dichotomy + cycle family
  (KT Lemmas 4.6/4.8, 5.4 — present in the general proof, vacuous at `d = 3`), and the moving-vertex
  block certificate (a direct three-panel rank count); and its span finish runs on the six joins of
  four points in `⋀²ℝ⁴` (6-dim, visualizable) rather than the `(k+2 choose 2)` joins of
  `⋀^k(ℝ^{k+2})`. **Written** (Phase 27, this commit): the `sec:…-claim612` section lead reframed as
  the `d = 3` worked case (the simplicity gains in prose), a new capstone node
  `lem:case-III-candidate-dispatch-d3` pinning `case_III_candidate_dispatch` (honestly green, a
  dep-graph leaf with no Lean callers — correct for a worked example; its eq.-(6.22) bound
  discharged by `\uses{lem:case-III-nested-rank-lower}`, hence not a laundered hypothesis), and a
  navigational `\cref` from `lem:case-III`'s proof to it — *not* a `\uses` edge, since the general
  proof does not depend on the `d = 3` dispatch. Source verified: KT §6.4.1 / Lemma 6.10 (p. 680),
  §6.4.2 / Lemma 6.13 (p. 692). Pointer: `notes/CaseIII-d3-exposition.md`; `notes/Phase27.md`.

### `bar-joint-3d.tex` — Phase 24 (generic bar-joint rigidity matroid)

**No entries — judged at phase close (2026-07-06).** The phase was
deliberately reuse-heavy (Phase-4/8/14 machinery repackaged
dimension-generally), and no node met the KT-math inclusion criterion:
the one non-plumbing argument, `lem:exists-generic-placement`, is a
rerun of the Phase-8 dimension-2 linear-interpolation induction with
the witness placements now definitional (easier, not harder, than its
model), and the rank/matroid nodes are `Matroid.ofFun` +
representation-bridge composition. Nothing here spells out a step KT
compresses — KT Cor 5.7's `r(·)` is consumed, not proved, in this
chapter. Recorded so the no-entry state reads as a judgment, not an
omission.

### `molecule-modelling.tex` — Phase 25 (projective duality + the molecule modelling equivalence)

Judged at phase close (2026-07-06). The chapter's expositions were written
node-by-node during the phase and were final when each node went green; the
phase-close re-read confirmed them, so the entries below are captured and
flipped `done` in the same pass.

- **`thm:molecular-iff-square-bar-joint` / `molecular_finrank_motions_eq_square_ker`
  (the square-graph dictionary)** — [done (the node's statement + proof prose)]
  **(a)**. **Stable insight:** the primary source for the molecule ↔
  hinge-concurrent-body-hinge equivalence, Whiteley's manuscript *The equivalence of
  molecular rigidity models as geometric and generic graphs* (2004; KT's [35], JJ
  2008's [21]), is **unpublished** — JJ 2008 §2.1 sketch it informally and KT
  (pp. 650, 671) cite it — so the chapter's proof is the project's own
  reconstruction (screw-velocity fields, per-body determination on
  closed-neighbourhood cliques), verified internally; since PROSE round 4 task 2.3
  the chapter credits the equivalence to the manuscript as JJ and KT cite it.
  Formalizing it forced the placement hypothesis sharp: injectivity +
  non-collinearity is **not** enough — four coplanar points admit the out-of-plane
  flex of a flat complete quadrilateral, which is a bar-joint motion but no screw
  restriction — so the dictionary needs general position **up to order four** (the
  end of `lem:screw-determination`'s proof gives the counterexample). Neither JJ nor
  KT states the exact general-position grade. Since PROSE round 4 task 2.3 the
  statement's realizability sentence asks nondegenerate hinges, and the proof
  proves it (`notes/Prose-findings.md` `F-174`, `F-183`); Phase 41e's U10 pinned
  it, `molecular_rigid_iff_square_rigid`, by the prose's route. Pointer:
  `notes/Phase25-design.md` §2.3/F5; `notes/Phase25.md`.
- **rank-level chain over realizability-iff chain (the chapter preamble +
  `thm:panel-hinge-iff-molecular`)** — [done (the chapter's opening paragraphs)]
  **(b)**. **Stable insight:** KT/Whiteley state the modelling links as
  realizability equivalences, but the iff-level chain cannot reach Cor 5.7
  (`r(G²) = 3|V| − 6 − def(G̃)`) on its own — JJ 2008's derivation (their Thm 4.3
  from Conjecture 2.1) consumes their §3–4 machinery (independent 2-thin covers,
  brick partitions, ear induction), quoted from two further papers. Stating both
  links at the **motion-space-dimension / rank level** instead lets Cor 5.7 fall
  out arithmetically from Theorem 5.6, replacing that whole development. Pointer:
  `notes/Phase25-design.md` §2.1–2.2; JJ 2008 Thms 4.1/4.3.
- **`lem:theorem-56-general-position` / `exists_rankHypothesis_isGeneralPosition4`
  (the "nonparallel" strengthening)** — [done (the node's proof prose)] **(a)**.
  **Stable insight:** KT compress the entire strengthening of Theorem 5.6's output
  to the general-position form the dictionary consumes into the single word
  "nonparallel" (p. 671). Unpacked, it is a genuine avoidance-polynomial argument:
  the realized rank is re-witnessed as one nonzero rational minor polynomial in
  the normal coordinates, multiplied by the order-four general-position avoidance
  product (last-coordinate variables × leading square minors of the normal
  matrix, each nonzero at moment-curve normals by Vandermonde), evaluated at a
  common non-root of the product (originally at an algebraically-independent-over-ℚ
  seed; Phase 30 rerouted to the one-shot `exists_eval_ne_zero` non-root choice);
  the rank is then pinched between the
  witnessed count and the deficiency bound at nondegenerate hinges
  (`lem:relative-deficiency-rank-bound`). Since PROSE round 4 task 2.3 the
  proof's last paragraph puts it this way: KT need only a nonparallel
  realization, which a projective transformation gives (pp. 670–671), and the
  square-graph dictionary needs the order-four grade. Since Phase 41b's item
  5 a third factor, the leading minors of the panels' directions, makes the
  panels nonparallel too, so the argument provides both. Pointer:
  `notes/Phase25-design.md` §2.4; KT p. 671.

### `molecule-application.tex` — Phase 26 (Corollary 5.7, the rank formula)

**No entries — judged at phase close (2026-07-07).** The phase is pure
arithmetic assembly on top of the green Phase-23/24/25 machinery: no node
was rerouted or decomposed, and none spells out a step KT compresses.
Corollary 5.7 itself is a one-line `le_antisymm` of its two legs; each leg
composes the Phase-25 dictionary with a Phase-24 rank bound and closes with
`omega`. The two genuine modelling insights the formula rests on — the
rank-level (not realizability-level) chain that lets Cor 5.7 fall out
arithmetically, and the order-four general-position grade the dictionary
needs — are already ledgered under `molecule-modelling.tex` (Phase 25,
both `done`). The one project-side subtlety here (the padded shadowing
carrier `SimpleGraph.shadowGraph` supplying enough edge labels for
Theorem 5.6) is formalization setup, not KT-math, so it is excluded per
the inclusion criterion. Recorded so the no-entry state reads as a
judgment, not an omission.

### `jacobs.tex` — Phase 32 (Jacobs' conjecture + the degree-one rank formula)

**No new entries — judged at phase close (2026-07-16).** The phase's source is
Jackson–Jordán 2008, not KT, but the criterion transfers: nothing here needed
a reroute that surfaced a compressed *source-side* step still lacking a
followable account. The two chapter-open reroutes were project-side encoding
pins (the `(3,6)`-sparsity guard admitting `|X| = 2`, fixed as the standalone
predicate — recorded reader-facing in `fmlnote:isLaman3-guard`; the
chapter-open unconditional `min(3,d)` rank form, a transcription
over-generalization refuted by `K₁,₄` and repaired to JJ's own clique
condition). The one genuine source-side compression — JJ's proof of Lemma 4.2
citing "Lemma 3.3" for a *rank* step at unbounded degree, where their stated
3.3 is independence-only at `s ≤ 3` — is already fully exposited in the
chapter itself: `sec:jacobs-zero-extension`'s preamble states exactly what
the two corollaries need (including the `K₁,₄` non-removability witness and
JJ's own "complete (and hence rigid) subgraphs" invocation), and
`cor:zero-extension-clique-rank`'s proof spells out the `K₅`-closure argument
in full. Recorded so the no-entry state reads as a judgment, not an omission.

### Phase 33 (field generality, ℝ→K structural edit — no new chapter)

**No new entries — judged at phase close (2026-07-17).** The phase restates
existing (all-green) nodes over an arbitrary infinite field; no KT-side
compressed step surfaced. Its two genuinely-new proof routes are both
*project-side* reroutes of the formalization's own earlier crutches, not
expansions of anything KT compress: the metric-free contragredient-equivariance
route replacing the project's Gram–Schmidt/O(n) proof of the meet-duality crux
(exposited in place in `meet.tex`, Slice 0), and the maximal-minor genericity
engine replacing the project's ordered-field Gram-determinant route (doc-comments
in `Mathlib/LinearAlgebra/Matrix/Rank.lean`, Slice 1). The chain-level
field-generality *claim* (appears new; Whiteley 1988 for the layer-down
precedent) lives in `algebraic-induction.tex`'s *Field generality* preamble
paragraph, which is chapter prose, not a dep-graph node. Recorded so the
no-entry state reads as a judgment, not an omission.

### `generic-lift.tex` — Phase 34 (the generic lift)

**No new entries — judged at phase close (2026-07-18).** The phase's source
is Jackson–Jordán 2010, not KT; the criterion transfers, and its two genuine
source-side compressions are both already exposited *in place* in the
chapter rather than deferred here: (i) JJ's Lemma-5.1 staged elimination on
the coordinate-segment extensor entries is replaced by the
change-of-extensor-coordinates route their own §5 Remark attributes to
Whiteley, and `lem:coordinate-extensor-basis` + `lem:endpoint-witness` spell
the whole argument out (the entry table is in the first's proof; why the
R0-era "standard-basis image" shortcut fails — no segment yields a pure moment
basis vector — is, since PROSE round 4 task 2.10, the prose after
`def:two-extensor`); (ii) JJ's Thm 6.4 coordinate-simplex witness and their
Lemma-7.1 perturbation are bypassed by transplanting the KT Theorem-5.6
panel witness, and the `sec:generic-lift-bodyhinge` preamble +
`lem:hinge-point-witness` state exactly what replaces them (the simultaneous
move off the hyperplane at infinity, `lem:simultaneous-affine-position`,
parallels their Lemma-7.1 coordinate choice and is credited as such). The
remaining reroutes were project-side encoding pins (transfer-form genericity
for their max-rank definition; the literal spanning-tree-family shape of the
packing corollary). Recorded so the no-entry state reads as a judgment, not
an omission.

### `pencil.tex` — Phase 39 (the hinge-pencil conjecture)

The phase's source is not KT: the conjecture is new (no literature result,
`ROADMAP.md` §39), and the chapter builds its reduction on KT Theorem 4.9's
template. The criterion transfers as in the Phase 32/34 sections — a
*source-side* step is one in the mathematical argument itself (KT's where
the chapter reuses KT, the chapter's own where it departs), a *project-side*
one is a Lean-encoding reroute. Written at the L0c chapter pass (2026-09-25).
The phase closes on a reduction (PI, 2026-09-25): `pencil_conjecture_of_X0`
carries the two main-component statements, which Phase 40 discharges, so two
entries stay `[pending]` under the green-*modulo* rule with Phase 40 as the
discharge point.

- **`thm:pencil-reduction` / `Graph.pencil_reduction`, with
  `lem:pencil-min-degree-rigid`** — [done (`pencil.tex`, the
  `sec:pencil-reduction` preamble + the two nodes); restated in round 4 of the post-Phase-40
  cleanup (`c2`, 2026-10-04) to its pin's strength: cases (iii)–(v) get the property only at
  graphs with fewer vertices; restated in 43c on five structural cases, the simple
  two-edge-connected one given no hypothesis, and `lem:pencil-min-degree-rigid` moved to the
  further-results appendix (`sec:further-results`), off the route] **(b)** KT's induction
  runs over minimal graphs and reaches the others by adding
  deficiency-neutral edges in panel meets (KT Theorem 5.6, p. 670), which
  need no rank. A pencil edge added back needs its two cross-incidences, and
  imposing them can sink the smaller graph below its target: at `K₄` the
  diagonals' cross-incidences put all four points in every panel, so a
  4-cycle's hinges span ≤ 3 dimensions and its rank is ≤ 17 < 18. So the
  reduction is restated on every spanning multigraph (corrected at
  `40-exposition` task 5). **Stable insight:** once the induction runs over
  all graphs, minimality's remaining job in KT's case analysis is to supply a
  degree-two vertex when there is no proper rigid subgraph (KT Lemmas 4.5–4.6);
  a handshake count against the `(D,D)`-sparsity bound shows minimum degree
  ≥ 3 already forces a proper rigid subgraph once `D ≥ 4`, and simplicity in
  case (v) is free (a parallel pair spans a proper rigid subgraph, KT
  p. 673). Pointer: `notes/Phase39-design.md` § *W3–W5 route recon*.
- **`lem:two-pencil-extension-iff` / `exists_extensor_two_pencils_iff`** —
  [done (the `sec:pencil-hinge-of-edge` preamble + proofs); merged into
  `lem:pencil-hinge-in-two-pencils` 2026-12-03 (Phase 45d, item 5), as its part (2) at
  `d = 3`; since 2026-12-17 (item 34) the clause at `d = 3` of
  `lem:pencil-every-hinge-in-two-pencils`] **(a)** the coplanar
  strip-and-re-add move (KT p. 670) always has a hinge in the meet of two
  panels; the pencil analogue asks for one through two prescribed points, and
  it exists iff each concurrency point lies in the other body's panel.
  **Stable insight:** the two cross-incidences are the exact obstruction, by
  Plücker injectivity of a nonzero decomposable 2-extensor; they are what the
  cut-edge case must arrange by repositioning (`lem:pencil-cut-nondegeneracy`)
  and what forces every hub's normal into a common complement at `K₄` — the
  reason simplicity alone cannot condition the generic conjunct. Pointer:
  `notes/Phase39-design.md` (the W2 leaf; opening recon R3).
- **`lem:pencil-cut-case`, with `lem:pencil-cut-nondegeneracy`** — [done (node proofs); the case
  retired 2026-11-08 with its pins (Phase 43b slice 3): it is `lem:pencil-reduction-cut`, in every
  dimension, whose move is `lem:pencil-move-one-side`, `lem:pencil-cut-nondegeneracy` (kept)
  with the normals and the points exchanged; git keeps the entry's text. Merged into
  `lem:pencil-move-one-side` 2026-11-18 (Phase 45d, item 1), as its statement at `d = 3`]
- **`def:pencil-nondegenerate` + `def:pencil-claims` +
  `def:pencil-distinct-realization`** — [done (the `sec:pencil-nondegenerate`
  prose around the three definitions; moved out of formalization notes at
  `40-exposition` task 6); `def:pencil-claims` left the blueprint 2026-12-03 (Phase 45d,
  item 5), and the other two are in `pencil-realizations.tex`] **(a)** the induction statement was
  reshaped twice: the generic conjunct conditioned on simplicity *and*
  nondegeneracy-feasibility (`K₄` refutes simplicity alone; a parallel class
  refutes feasibility alone), then an adjacent-distinct conjunct added under
  simplicity (the R2 recon's (α)). **Stable insight:** why distinctness
  cannot be a conjunct of the pencil realization itself — at a parallel class
  the deficiency-rank target is attained only with coincident points, and the
  pencil self-duality would break at the coplanar-panel base — so it is
  imposed only where parallel classes are excluded. Pointer:
  `notes/Phase39-design.md` § *W5 design pass*, § *R2 recon* (b);
  `notes/pencil/adjudications.md` (α).
- **`lem:pencil-nonsimple-case`, with `lem:extensor-pair-through-given-point`** — [done (node
  proof, L0b); both retired 2026-11-08 with their pins (Phase 43b slice 3): the case is
  `lem:pencil-reduction-parallel-edges`, in every dimension, whose proof carries the prescribed point (two
  independent hinges through the contracted body's normal inside its subspace,
  `lem:pencil-hinge-in-two-pencils`) and KT's block-triangular count; git keeps the entry's text]
- **`sec:pencil-girth-chain` (`lem:pencil-degree-two-chain`,
  `lem:pencil-chain-side-distance`)** — [done (subsection preamble + nodes); retired 2026-10-04]
  **(a)** the normal form of the kernel hypotheses' consumed shape was first
  stated as a chain between two hubs; the design pass found a trichotomy (the
  chain can close at a single hub — a cycle through a cut vertex) and that
  the chain's ends are non-adjacent only for `m ≤ D − 2`, the general clause
  being the distance bound `D − m`. Pointer: `notes/Phase39.md` items 1–2;
  `notes/Phase39-design.md` § *Lean-track design pass* (V3, V4). The subsection and its eight
  nodes retired with the kernel route (`notes/Phase40-simplify.md`, `1a`), 2026-10-04; git
  history keeps the exposited text.
- **`thm:pencil-conditional-realization-main-component`, with
  `def:pencil-main-component-statements`** — [done (Phase 40's close, and round 3 of the
  post-Phase-40 cleanup); retired 2026-11-08 with its pins (Phase 43b slice 2): the theorem is the
  case `d = 3` of `cor:pencil-claims` (`thm:pencil-realization-theorem`); the
  account of the main component it carried stays in `sec:pencil-main-component-route`'s opening and
  `sec:main-component`'s introduction; git keeps the entry's text. The definition node followed
  2026-11-08 (Phase 43d slice 2, at the PI's word), with `lem:pencil-x0-distinct-statement` and
  their pins: off every route since 43b, each statement a special case of a conjunct of the
  theorem]
- **`thm:pencil-conditional-realization-pair` (kernels (K), (K-bare))** — [closed — superseded
  (Phase 40's close, 2026-09-29); the node, by then the conditioned pair's reduction, deleted
  2026-11-08 (Phase 43b slice 2); git keeps the entry's text]

### Phase 40a (the Katoh–Tanigawa spine at `n = 2`, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-09-25).** The sub-phase restates existing
(all-green) nodes at the floor `D ≥ 3` and adds one node, `thm:theorem-55-6-rows`. No KT-side
compressed step surfaced: KT fix `d ≥ 2` throughout (p. 651), so the lowered floor recovers their
own range rather than expanding anything they compress. The two new arguments are project-side.
The triangle-base repair, a single degree-2 vertex in place of the `d = 3`-only adjacent pair
(false at `D = 3`, `K_{2,3}`), undoes a crutch of the formalization's own `D ≥ 6` pinning. The
non-spanning row-rank form serves Phase 40's consumer, not a step of KT's proof. The done
triangle-floor entry above (`lem:case-III` `|V|=3` base) stays done: `case-iii.tex`'s *The triangle
floor* now reads `d ≤ 3` for the vacuous cycle disjunct, and `lem:case-III`'s proof names the single
degree-2 vertex (since PROSE round 3 task 2.15 the first is in the opening of *The case of general
`d`*). The ledger stays at **2 pending / 36 done** (of 38).

### `main-component.tex` — Phase 40b (CARRIER: planar pictures, the lifting space, `X₀`)

**No new entries — judged at the sub-phase close (2026-09-26).** The chapter's source is the
project's own informal proof (`notes/pencil/workbook/K-main.md` §(K-main), Steps MC1–MC3), not KT;
the criterion transfers as in the `pencil.tex` section. Every node of `sec:main-component-carrier`
is green with a terse proof. The one restatement, `thm:pencil-lifted-main-component` (the
vector-bundle / irreducible-closure form cut to its formalized content, the geometry kept in
`rem:pencil-lifted-main-component`), is project-side: the formalization never forms `X₀` and replaces
its irreducibility by a fibre-intersection lemma and products of picture polynomials. The node
whose argument spans later sub-phases, `thm:pencil-x0-generic-attains` (red, in the stub
subsection `sec:pencil-parametrization`), gets no exposition now: its account is the Phase-39
entry `thm:pencil-conditional-realization-main-component` above, `[pending]` with Phase 40's close
as discharge point. The ledger stays at **2 pending / 36 done** (of 38).

### `main-component.tex` — Phase 40c (FLAT: the flat rank)

**No new entries — judged at the sub-phase close (2026-09-26).** The source is again the project's
own informal proof (`notes/pencil/workbook/K-main.md`, Steps MC4–MC5), and the criterion transfers
as in the `pencil.tex` section. Every node of `sec:main-component-flat`, with
`lem:deficiency-antitone` and `lem:relative-deficiency-rank-bound` (both `deficiency.tex`), is
green and landed as first scoped, in one build commit from the design
recon's spike: nothing rerouted or decomposed. The substantive step, identifying the planar screws
of a flat configuration with affine functions (`lem:pencil-flat-split`) and the lifting planes with
the lifting space (`lem:pencil-lifting-planes-dim`), is spelled out in full in Step MC4 and in those
nodes' proofs, with its classical instances cited (Crapo–Whiteley 1982 Example 4.4; Whiteley 1996
§8.3); nothing compressed needed expanding. The field-general coordinates on the screw space and the
bookkeeping of bodies off `V(G)` (`fmlnote:pencil-lifting-planes`) are project-side. The account of
the whole induction stays with the Phase-39 entry `thm:pencil-conditional-realization-main-component`
above, `[pending]` until Phase 40's close. The ledger stays at **2 pending / 36 done** (of 38).

### `main-component.tex` — Phase 40d (BRIDGE: Jackson–Jordán's equality)

**No new entries — judged at the sub-phase close (2026-09-26).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC11.md`, (MC-172)), which derives the equality
`dim L(q) = 3 + def₂` from Katoh–Tanigawa's rank formula at `d = 2` in place of Jackson–Jordán's
pin-collinear theorem; the criterion transfers as in the `pencil.tex` section. Every node of
`sec:pencil-lifting-space-dim` is green and landed as first scoped, in one build commit from the design
recon's spike: nothing rerouted or decomposed. The argument is short and complete in the nodes'
proofs: move a realization at the deficiency rank into the chart `(x_v, y_v, 1)` by rescaling the
normals, read its rank there by the flat rank's plane framework, and close with the partition bound.
The edge relabelling (`def:pencil-embed-edges`, `lem:pencil-jj-embed-edges`,
`fmlnote:pencil-jj-embed-edges`) serves only the formal label type and is project-side. The
end-to-end re-read added one clause to
`thm:pencil-lifting-space-dim`'s proof (three members in a closed neighbourhood give the chart lemma's two
bodies). The account of the whole induction stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close. The
ledger stays at **2 pending / 36 done** (of 38).

### `main-component.tex` — Phase 40e (CUTBRIDGE: cut vertices and bridges)

**One new entry — judged at the sub-phase close (2026-09-26).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC14.md`, (MC-52) and (MC-53)); the criterion
transfers as in the `pencil.tex` section. The entry below is written in place. The rest landed as
scoped or is project-side. The cut-vertex deficiency and rank laws follow the informal (i) and (ii)
directly. BRIDGE counts ranks and deficiencies by one cut at the last bridge and a telescope along
the path, not by the single-bridge step applied `k + 1` times, because the intermediate graphs have
no admissible picture; the node's proof says so in one sentence. The "only if" halves are a tracked
item of the design doc, not nodes. The account of the whole induction stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close. The
ledger is now **2 pending / 37 done** (of 39).

- **`lem:pencil-heights-extend` / `Graph.exists_liftingRestrict_eq`** — [done (at the 40e close, as two
  nodes, at a cut vertex and at a path of bridges; one lemma for both since 2026-12-22, Phase 45d,
  whose hypothesis is that one body of `V₁` has all the neighbours outside `V₁`)]
  **(b)** the informal proof of (MC-53)(iii) derives
  the ontoness of both restrictions from the dimension count
  `dim L_G = dim L_{G₁} + dim L_{G₂} + k − 2`, case by case in `k = 0, 1, ≥ 2` and at admissible
  pictures (the case `k = 0` uses `q_a ≠ q_b`); (MC-52)(iii) likewise uses three non-collinear points
  at the cut vertex. **Stable insight:** the steps need each restriction onto separately, not the
  fibre-product description, and that holds at every picture by one extension. `a` is the only body
  of `G₁` with an edge leaving it, so extending `z¹` by any affine function agreeing with it on
  `N_{G₁}[a]` is affine on every closed neighbourhood of `G`, for every `k` and with no
  admissibility; at a cut vertex the same extension runs through `v`. Pointer: `notes/Phase40e.md`
  (build 2's first half).

### `main-component.tex` — Phase 40f (CONTRACT-R: contraction at a `def₂`-rigid core)

**One new entry — judged at the sub-phase close (2026-09-26).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC12.md` and `K-main-MC14.md`, (MC-34)–(MC-39) and
(MC-59)), after Katoh–Tanigawa's Lemma 6.3; the criterion transfers as in the `pencil.tex` section.
The entry below is written in place. The rest landed as scoped, in one build commit from the design
recon's spike: the rescaled lifting system and its two ends follow (MC-37) and (MC-59)(c1)–(c3),
and the collapsed-placement rank is Phase 22i's composition, with the projected rank polynomial now
keeping its value at the witness. The placement of the general pieces is project-side. The account
of the whole induction stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close. The
ledger is now **2 pending / 38 done** (of 40).

- **`lem:pencil-contract-core-plane` / `Graph.exists_core_plane`, with
  `lem:pencil-contract-core-rank` and `thm:pencil-x0-contract-rigid`** — [done (the three nodes'
  proofs, at the 40f close); retired 2026-10-04] **(b)** the informal step (MC-39) takes `X₀(H)` attaining as a
  hypothesis and gets the core's rigidity at `X₀(G)`'s generic point from it, through (MC-38)'s
  core-free condition (restriction onto `L_H`, then dominance of `B_G → B_H`); (MC-37)'s step 3 adds
  a translation-invariance and slice-irreducibility argument for the collapsed picture. **Stable
  insight:** at a core of planar deficiency zero neither is needed. The rows of the rescaled system
  at a core body keep the weight `(x_w, y_w, 1)` along the whole curve, so with `L_H(q) = Aff(q)`
  every solution is flat on the core, and at `t ≠ 0` its core heights are affine in `q(t)`; the
  core's rank is then its flat rank `6(|W| − 1)`, from Jackson–Jordán at `H` alone. One ambient
  picture, generic for `G/H` and `H` and main for `G`, collapses at `r`'s own picture point, so no
  translation argument arises either. Pointer: `notes/Phase40f.md`; `notes/Phase40-design.md` §3
  STEPS (the settled slice item). The flat-core argument left the chapter in round 4 of the
  post-Phase-40 cleanup (`notes/Phase40-simplify.md`, `7d` (ii)), 2026-10-04: the two core nodes
  retired, and the theorem became `cor:pencil-lifted-contract-rigid`, the 40k entry's corollary; git
  history keeps the exposited text.

### `main-component.tex` — Phase 40g (CHAIN: the ear steps and the cycle)

**One new entry — judged at the sub-phase close (2026-09-27).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC10.md`, `K-main-MC13.md` and `K-main-MC20.md`,
(MC-16)–(MC-21), (MC-134) and (MC-177)); the criterion transfers as in the `pencil.tex` section. The
entry below is written in place. The rest landed as scoped, in two build commits from the design
recon's spike: the 2-cut rank identity for any two graphs sharing out the edges has the landed
induced identity's proof (which is now its corollary), the path's rank and relative screws are
(MC-177)(i)(ii), and the closed ear is the cut-vertex step plus the cycle. The explicit-path format
and asking (H) at `G` only are project-side. The account of the whole induction stays with the
Phase-39 entry `thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase
40's close. The ledger is now **2 pending / 39 done** (of 41).

- **`thm:pencil-lifted-open-ear` / `Graph.X0Attains.of_openEar`, with `lem:pencil-chain-heights`** —
  [done (the theorem's proof and the remark after it, at the 40g close; round 3 of the
  post-Phase-40 cleanup cut the remark, a comparison with the informal step, and the subsection
  opening now states the one-configuration idea)] **(b)** the informal step
  (MC-20) takes the span `Λ = K⁶` of an open ear with `k ≥ 5` from (MC-19)(b), which holds "for any
  flag pair with `p_a ≠ p_b`": the ends sit wherever `X₀(G′)`'s generic point puts them, and
  (MC-19)(b)'s proof exhibits one placement per projective orbit of flag pairs, over the
  irreducible placement space. **Stable insight:** no uniformity over the ends is needed. The
  independence of six fixed ear joins is one polynomial condition in the picture and the heights, so
  one point where it holds suffices, and that point may be degenerate: a picture putting `a` and `b`
  at one point (not admissible), carrying the closed hexagon of (MC-134)(a). What the point must
  satisfy is that its heights are heights of `G` at the general picture, and the free interior
  heights of an ear give that ((MC-18)(a)): the height `1` at `x₂`, `x₃` and `0` elsewhere vanishes on
  `V₁ ∪ {x₁, x_k}`, so it lies in `L_G(q)` at every admissible `q` (this needs `k ≥ 4`). The picture
  is then chosen off that polynomial's zero set, and the heights where `G[V₁]` attains and the joins
  stay independent meet in `L_G(q)` by the fibre-intersection lemma. Pointer: `notes/Phase40g.md`;
  `notes/Phase40-design.md` §3 STEPS (*CHAIN done*).

### `main-component.tex` — Phase 40h (SHORT: the open ears with two, three and four interior bodies)

**One new entry — judged at the sub-phase close (2026-09-27).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC13.md` and `K-main-MC14.md`, (MC-54) and
(MC-179)–(MC-182)); the criterion transfers as in the `pencil.tex` section. The entry below is
written in place. The rest landed as scoped or is project-side. The line geometry is (MC-179), its
insertion half by a shorter proof: a vector off a subspace stays off it along a line at one of any
two nonzero parameters. The two-body step is CHAIN's one-picture route with three joins of the
closed hexagon. The fixed-base-data order is (MC-180)'s Steps 1–2, and the two deficiency bounds are
direct per-partition extensions. Where the four-body step departs from (MC-180)'s Steps 3–4 (the
collision witness, two rounds of genericity) was the remark after `thm:pencil-lifted-open-ear-four`, a
formalization detail, not an entry; round 3 of the post-Phase-40 cleanup cut it, and the
theorem's proof gives its reasons. The account of the whole induction stays with the Phase-39
entry `thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close.
The ledger is now **2 pending / 40 done** (of 42).

- **`thm:pencil-lifted-open-ear-four` / `Graph.X0Attains.of_openEar_four` and
  `thm:pencil-lifted-open-ear-three` / `Graph.X0Attains.of_openEar_three`, with
  `lem:pencil-insertion`** — [done (the subsection preamble, the two theorems' proofs and the remark
  after the three-body theorem, at the 40h close; round 3 of the post-Phase-40 cleanup cut the
  remark, a comparison with the informal route, and the count against `G″` now leads the
  opening; since round 4 (`c9`, 2026-10-04) `lem:pencil-insertion` states only the gain half,
  its no-loss half having had no caller)] **(b)** the informal proof first counted the
  `k = 3, 4` open-ear steps against `G′ = G[V₁]` alone, reduced by (MC-22) to two conditions at
  `X₀(G′)`'s generic point: a lower bound on `dim ρ` from the 2-ear gadget (MC-24), a further strong
  induction, and a property of `Λ_k` over the placements, proved in each of the four orbits of the
  ends' flag pair ((MC-25) with the collision lemma (MC-136) at `k = 4`; (MC-45)'s `r`-split with
  (MC-26)'s links at `k = 3`). The SHORT recon found the shorter route, now (MC-179)–(MC-181), found
  by formalization and second-read before the open. **Stable insight:** count against `G″`, `G` with
  its second interior body suppressed, whose deficiency is no larger ((MC-182)). `G″` bounds
  `dim W = dim(ρ + Λ_{k−1})` directly, and putting `x₂` back on a line through `x₁` or `x₃` gains a
  dimension unless `W` holds both stars ((MC-179)(d)). Both stars force `W = Λ²K⁴`. At `k = 4` they
  contain the six edges of the tetrahedron `x₁, x₃, x₄, p_b` ((MC-179)(a)). At `k = 3` they span the
  5-dimensional `(x₁ ∧ x₃)^⊥` ((MC-179)(b)): either a relative screw pairing nonzero with a line
  joining the ends' planes, chosen before the ear, lies outside them, or every relative screw pairs
  to zero with those lines and `dim W ≤ 3` ((MC-179)(c)). No `δ`, no bound on `dim ρ`, no orbit:
  the four orbits collapse to whether the ends' planes coincide. Pointer: `notes/Phase40h.md`;
  `notes/Phase40-design.md` §3 STEPS (*SHORT done*).

### `main-component.tex` — Phase 40i (ORBIT: the open ears with one or two interior bodies at non-adjacent ends)

**One new entry — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC13.md`, (MC-54) at `k = 1` and (MC-173)–(MC-176)),
and the criterion transfers as in the `pencil.tex` section. The entry below is written in place.
The rest landed as scoped, in three build commits from the design recon's spike. U2 is (MC-48)(ii)'s
argument read as rank–nullity on the lifting system's kernel, the incidence is (MC-174), and the
merged-deficiency split-off bound is a direct per-partition comparison. That (MC-173) is consumed
in existence form, its chart polynomial replaced by EARGEN's span transfer, is project-side. The
account of the whole induction stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close. The
ledger is now **2 pending / 41 done** (of 43).

- **`thm:pencil-chain-two` / `Graph.X0Attains.of_openEar_two_of_splitOff`, with
  `lem:pencil-insertion-two` and `lem:pencil-chain-one-base`** — [done (the subsection preamble and the
  nodes' proofs, at the 40i close; round 3 of the post-Phase-40 cleanup folded the remark after the
  two-body theorem into the preamble)] **(b)** the informal proof first proved the `k = 2`, `a ≁ b`
  open-ear step against `G′ = G[V₁]` alone, through
  (MC-22)'s reduction. It described the bad subspaces `B₂(r)` of `ρ` by a dimension count over the
  ear's placements, one orbit of the ends' flag pair at a time ((MC-46), with the orbit table
  (MC-138)), and needed `dim U ≠ 1`. The ORBIT recon (2026-09-26) found the shorter route, now
  (MC-173)–(MC-176), found by formalization and second-read. **Stable insight:** count against
  `G₁`, `G` with `x₂` suppressed, a one-body ear. Its base configuration puts `x₁`'s point `y` on
  `m = π_a ∩ π_b` with the flag pair in orbit (i): `p_b ∉ π_a` and `p_a ∉ π_b`. In the frame
  `p_a, y, u₀, p_b` (`u₀` the direction of `m`) the six joins span `Λ²K⁴`, and `W = ρ + Λ₁(y)`
  already holds `p_a ∧ y` and `y ∧ p_b`. So unless `W = Λ²K⁴`, one of `y ∧ u₀`, `u₀ ∧ p_b`,
  `p_a ∧ u₀`, `p_a ∧ p_b` lies off `W`, and moving `x₁` in `π_a` or `x₂` in `π_b` along the
  matching line gains a dimension. No orbit is computed and `B₂(r)` is never described: orbit (i)
  is the only property of the ends used, and `δ₂ ≥ 2` gives it at a general point through
  Jackson–Jordán at `G′ + ab` (U2, `dim U ≥ 2`). The base is the other half: a height of a one-body
  ear graph restricts to one of `G′` whose planes at `a` and `b` agree at the ear body's picture,
  so that picture is chosen jointly with the heights ((MC-174)), with no dominance argument. The
  same base is the whole `k = 1` step. Pointer: `notes/Phase40i.md`; `notes/Phase40-design.md` §3
  STEPS (*ORBIT done*).

### `main-component.tex` — Phase 40j (SPLITOFF: splitting off a body of degree two at non-adjacent neighbours)

**One new entry — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC11.md`, Step MC11, (MC-28)–(MC-31)), after the
splitting-off case of Jackson–Jordán's proof of the pin-collinear theorem; the criterion transfers
as in the `pencil.tex` section. The entry below is written in place. The rest landed as scoped, in
two build commits from the design recon's spike. (MC-28) is the informal motion count, (MC-29) is
two landed deficiency bounds composed, and (MC-30)(i) is the informal dimension count at one
picture, on the lifting system's kernel. That the flexes of `G′` are that kernel, not `L_{G′}`
(`G′` may have bodies of degree 1), was a carrier detail recorded in the node's proof (since round
3 of the post-Phase-40 cleanup, in the lead-in to `lem:pencil-splitoff-flexes`, retired in Phase 43c slice C). The account of
the whole induction stays with the Phase-39 entry `thm:pencil-conditional-realization-main-component`
above, `[pending]` until Phase 40's close. The ledger is now **2 pending / 42 done** (of 44).

- **`thm:pencil-x0-splitoff` / `Graph.X0Attains.of_splitOff`, with `lem:pencil-splitoff-curve` and
  `lem:pencil-curve-limit`** — [done (the subsection at the 40j close); retired 2026-11-08 with
  the split-off step (Phase 43c slice C): the coverage reaches no graph through it (Theorem S′ at
  a core replaces it), so the node, its four lemmas, `lem:pencil-splitoff-ear-extension`,
  `lem:pencil-weighted-lifting-system-local` and their Lean went; git keeps the entry's text
  (**Stable insight:** no geometry of `X₀(G)` is needed, take the curve of normals to end at the
  general picture itself); `notes/Phase40j.md` stays the record]

### `main-component.tex` — Phase 40k (CONTRACT-A: contraction at an additive core)

**One new entry — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC15.md` and `K-main-MC12.md`, (MC-69), (MC-71) and
(MC-34)–(MC-39)), after Katoh–Tanigawa's Lemma 6.3; the criterion transfers as in the `pencil.tex`
section. The entry below is written in place. The rest landed as scoped, in three build commits
from the design recon's spike: the curve, the rescaled lifting system and both of its ends are
CONTRACT-R's, (MC-69)(a)'s dimension formula enters as an inequality, and the `Contract.lean`
split and the placement of the general pieces are project-side. The account of the whole
induction stays with the Phase-39 entry `thm:pencil-conditional-realization-main-component` above,
`[pending]` until Phase 40's close. The ledger is now **2 pending / 43 done** (of 45).

- **`thm:pencil-lifted-contract-additive` / `Graph.X0Attains.of_additiveContract`, with
  `lem:pencil-contract-kernel-bound` and `lem:pencil-contract-magnified-rank`** — [done (the
  subsection preamble and the theorem's proof, at the 40k close; round 3 of the post-Phase-40
  cleanup folded the remark after the theorem into the preamble)] **(b)** the
  informal step (MC-71) gets the core's rank at `X₀(G)`'s generic point as CONTRACT-R's informal
  step does: at a generic picture (MC-68)(d) makes the heights of `G` restrict onto `L_H`
  ((MC-38)(i), core-freeness), (MC-38) deduces from it, by the dominance of restriction to the
  core, that the core is rigid at `X₀(G)`'s generic point, (MC-69)(b) supplies the no-jump
  condition (MC-37)(ii), and (MC-39) assembles. **Stable insight:** neither the restriction at a
  generic picture nor the dominance is needed. At the one picture `q`, the kernel
  of `M(0)` is bounded below by `3 + def₂(G)` (it is no smaller than the kernels near it, and those
  contain `L_G(q(t))`) and above by `dim ρ(ker M(0)) + dim L_{G/H}(q) − 3` through the core heights
  `ρ`; with Jackson–Jordán at `H` and `G/H`, additivity makes the bounds meet, so
  `ρ(ker M(0)) = L_H(q)` ((MC-69)(b)'s by-product `S ⊆ T`) and the kernel does not jump. Attainment
  at `H` then pulls back to a nonempty open condition on `ker M(0)`, which meets the degenerate-rank
  condition, and along the polynomial section through a common point both hold off finitely many
  `t`. The rows of `M(t)` between core bodies do not depend on `t`, so the core heights stay in
  `L_H(q)`, and the configuration of `H` over `q(t)` is a collineation of `K⁴` applied to the one
  over the fixed `q`; the core's rank is read there, where `X₀(H)` attains. At `def₂(H) = 0` the
  core is additive and `X₀(H)` attains by the case of equal deficiencies, so CONTRACT-R is this
  theorem's corollary (`cor:pencil-lifted-contract-rigid`); since round 4 of the post-Phase-40 cleanup
  (2026-10-04) the chapter gives this argument once, in one contraction section, and no longer the
  flat-core variant of the 40f entry above. Pointer: `notes/Phase40k.md`;
  `notes/Phase40-design.md` §3 STEPS (*CONTRACT-A done*).

### `main-component.tex` — Phase 40l (REDUCE: the one-step interface, the induction and the deficiency layer)

**Three new entries — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC16.md`, Step MC16, (MC-75)–(MC-89)); the criterion
transfers as in the `pencil.tex` section. The three entries are the design recon's proof-level
departures D1–D3, each written in place in its node's proof (the core bound's expanded at this
close). They share one stable insight: none of the partition estimates needs the partition of a
graph into its maximal rigid sets and its rigid-free quotient ((MC-77)), through which the informal
proofs pass. The rest landed as scoped, in three build commits from the design recon's two spikes:
the one-step predicate and the carried induction are project-side packaging, and the value
calculus (the singleton bound, adding one body, (MC-76), merging along a rigid set, the additive
core) is the informal proof's own counting. The account of the whole induction stays with the
Phase-39 entry `thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase
40's close. The ledger is now **2 pending / 46 done** (of 48).

- **`lem:deficiency-maximal-rigid-bound` /
  `Graph.partitionDef_induce_id_le_of_maximal_of_three_le_bodyBarDim`, with
  `Graph.deficiency_induce_eq_zero_of_le`** — [done (the node's proof, expanded at the 40l
  close on the `d = 3` node `lem:deficiency-core-bound`; repointed 2026-11-08, Phase 43c slice B,
  which deleted that node and its two pins as the case `d = 3` of this one and moved the argument
  into this node's proof, read with `def_d`)] **(b)** the informal (MC-87)(ii) bounds the
  singleton values above a maximal rigid set through the partition of `G` into its maximal rigid
  sets, whose quotient has no rigid set of two or more members ((MC-77)), or through (MC-119)'s finest optimal partition, with the maximal rigid
  sets of `G − x` treated apart. **Stable insight:** a minimal counterexample needs neither
  partition and treats both cases alike. Part (1): if `W ⊆ Y` is rigid, `s(Y) ≤ s(W)`, and
  `s(W) ≤ s(Q)` whenever `W ⊆ Q ⊊ Y`, then `G[Y]` is rigid — coarsen any partition so that `W`
  lies in one part (the value does not drop), and the singleton bound at that part caps the planar
  value at zero, hence the spatial one. Part (2): a smallest `X ⊇ W` with `s(X) < s(W)` either
  avoids `X₀`, and is rigid by (1), or is `Y` plus the body of `X₀`, which then sends two edges
  into `Y ≠ W`, so `s(Y) = s(W)` and `Y` is rigid by (1); both contradict maximality. Pointer:
  `notes/Phase40l.md`; `notes/Phase40-design.md` §3 COVERAGE (D1).
- **`lem:deficiency-tight-rigid` / `Graph.deficiency_three_induce_eq_zero_of_tight`** — [done (the
  node's proof, at 40l's B3)] **(b)** the informal (MC-79)(iii) places a tight set inside a maximal
  rigid set through the same partition, by Lemma T ((MC-78)). **Stable insight:** a direct count.
  On a partition of a tight set `X` (`|X| ≥ 3`, `s(X) ≤ 1`, every subset of two or more bodies of
  singleton value at least one) the spatial value is `v₃ = 2v₂ − d`. A partition with a part `Z`,
  `2 ≤ |Z| < |X|`, has `v₂ ≤ s(X) − s(Z) ≤ 0`; the singletons have `e(X) ≥ 3`, so `v₃ < 0`; only
  `{X}` reaches zero. The 4-cycle of a two-body chain with adjacent ends is rigid this way.
  Pointer: `notes/Phase40l.md`; `notes/Phase40-design.md` §3 COVERAGE (D3).
- **`lem:deficiency-one-body-chain` / `Graph.deficiencyMerged_three_add_five_le`** — [done (40l's
  B3); retired 2026-11-08 with the node's part (2) and its pin (Phase 43c slice B): Theorem S′
  (`thm:pencil-additive-set`) needs no bound at a one-body chain at `D = 6`, and the node keeps the
  planar bound, its former part (1); git keeps the entry's text]

### `main-component.tex` — Phase 40m (CHAINS + THEOREM-S: chains, cuts, Theorem S and the covering theorem)

**One new entry — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC16.md`, Step MC16, (MC-75)–(MC-89), with
(MC-21)(b) and (MC-139) for θ-graphs); the criterion transfers as in the `pencil.tex` section. The
entry below is the design recon's fourth proof-level departure, D4, written in place in the node
proofs and the remark. The rest landed as scoped, in five build commits from the design recon's
spikes: the maximal ear, which serves chain extraction, the cycle and the chain of bridges, is the
informal proof's maximal path of bodies of degree two, and the one-gate connectivity lemma and the
standing hypotheses at the smaller graphs are project-side graph bookkeeping; the chain dispatch,
the count of bodies of degree two and the planar-rigid contraction follow (MC-79)(v), (MC-76) and
(MC-75)(iii). The account of the whole induction stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close, at
MOTIVES. The ledger is now **2 pending / 47 done** (of 49).

- **`thm:pencil-additive-set` / `Graph.IsX0Graph.exists_additiveCore`, with
  `thm:pencil-lifted-rank-three` and `rem:pencil-theta-graphs`** — [done (the two nodes' proofs and the
  remark, at 40m's B5 and close; round 3 of the post-Phase-40 cleanup cut the comparisons with the
  informal case analysis, and the remark now ends with how the coverage reaches a θ-graph)]
  **(b)** the informal case analysis ((MC-89), step 5) sends
  θ-graphs to their own step, THETA ((MC-21)(b), covered along the longest path by (MC-139)), and
  states Theorem S ((MC-80)) on the class 𝒮, which excludes them, with the extra conclusion
  `1 ≤ def₂(G[W]) < def₂(G)`. **Stable insight:** with the core produced by maximality, the core
  bound (D1) and additivity ((MC-87)), no step of Theorem S's proof uses that `G` is not a
  θ-graph, and the contraction step needs neither inequality; so θ-graphs fall under the covering
  theorem's other cases and need no step of their own (`rem:pencil-theta-graphs` keeps (MC-139)'s
  covering as a second one). Pointer: `notes/Phase40m.md`; `notes/Phase40-design.md` §3 COVERAGE
  (D4). Phase 43c's slice B (2026-11-08) restated the theorem as S′, with fewer usable chains, and
  its proof on the Lean's route, every core from `lem:pencil-maximal-rigid-additive` at `d = 3` or
  `lem:pencil-additive-positive-deficiency`; the insight stands, and the remark now says that a
  sparse θ-graph may reach the coverage at a core.

### `main-component.tex` — Phase 40n (MOTIVES-DIST+BASE: the distinct statement, and the generic realization without a planar-rigid set)

**One new entry — judged at the sub-phase close (2026-09-28).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main.md`, (MC-12)–(MC-14), and `K-main-MC19.md`, route B,
(MC-183)–(MC-189)); the criterion transfers as in the `pencil.tex` section. The entry below is
written in place in the three node proofs. The rest landed as scoped: the distinct statement is
two lines over the covering theorem, feasibility's hub bounds and the three-body case are landed
Phase-39 facts restated, and the two-ear graph is a type change (the new body and edges in larger
types). The two-hubs obstruction and route B, which move the generic statement inside the pencil
reduction's induction, belong to the Phase-39 entry `thm:pencil-conditional-realization-main-component`
above, `[pending]` until Phase 40's close. The ledger is now **2 pending / 48 done** (of 50).

- **`thm:pencil-x0-base-generic`** — [done (40n); retired 2026-11-08 with its pin (Phase 43b slice 1):
  the case is the lift's, `lem:pencil-lift-no-planar-rigid`, whose steps `lem:pencil-panels-distinct`
  and `lem:pencil-lifted-picture-nondegenerate` keep their exposited proofs; git keeps the entry's text]

### `main-component.tex` — Phase 40o (MOTIVES-EARS: the steering and the two ear steps)

**No new entries — judged at the sub-phase close (2026-09-29).** The source is the project's own
informal proof (`notes/pencil/workbook/K-main-MC19.md`, route B, (MC-185)–(MC-188) and
(MC-190)–(MC-192), second-read after the builds); the criterion transfers as in the `pencil.tex`
section. The three new green nodes, `lem:pencil-nondegenerate-restrict`, `lem:pencil-generic-one-ear` and
`lem:pencil-generic-pendant-triangle`, carry their arguments in full in their proofs. What they
change against the informal route is scope, not a compressed step: the steering holds at any
subgraph and reads its conditions off a second realization, the one-ear step needs no non-adjacent
ends (feasibility excludes the triangle), and the pendant triangle needs no deficiency hypothesis
(the deficiencies add at the cut vertex). The steering's three-closed-neighbours count is the Lean
chart's coordinates ((MC-193)), Lean-modelling the header's carve-out excludes. The account of
route B as a whole stays with the Phase-39 entry
`thm:pencil-conditional-realization-main-component` above, `[pending]` until Phase 40's close. The
ledger stays at **2 pending / 48 done** (of 50).

### `main-component.tex` — Phase 40p (MOTIVES-REDUCE+CLOSE: the good ear, the assembly and both headlines) and the Phase 40 close

**One new entry — judged at the sub-phase close, which is Phase 40's (2026-09-29).** The source is
the project's own informal proof (`notes/pencil/workbook/K-main-MC19.md`, (MC-129)); the criterion
transfers as in the `pencil.tex` section. The entry below is a proof-level departure, written in
place in the node's proof (the 40l/40m precedent: compiler-checked, recorded in the blueprint, not
second-read; the PI did not overturn it at the close). The rest landed as scoped: the generic step,
the conditioned pair at every nonempty graph and both headlines assemble landed pieces, and the
add-one-body identity is a count. With the phase closed the two entries handed over from Phase 39
are settled (the `pencil.tex` section above), and the chapter end-to-end re-read found the
section introduction a list of subsections; it became the account of the whole argument (since
round 3 of the post-Phase-40 cleanup, a roadmap with a notation list: the Phase-39 entry above
says where the account now is). The
ledger is now **0 pending / 50 done / 1 closed as superseded** (of 51).

- **`lem:pencil-rigid-good-ear` / `Graph.IsX0Graph.exists_minimalRigid_ear_or_pendantTriangle`,
  with `Graph.exists_eq_triple_of_minimal` and `Graph.closedEar_two_of_triangle`** — [done (the
  node's proof, at 40p's B1); restated 2026-11-08 (Phase 43b slice 1) to stop at the tight set, N3's
  rigidity now `lem:pencil-triangle-or-degree-two`'s (iv)] **(b)** the informal (MC-129) settles the all-hub case by `G[W₀]`
  being a cycle, walks the maximal chain of bodies of degree two through the chosen body, and gets
  the rigidity of `W₀ ∖ {y}` from its connectivity and its bridges. **Stable insight:** at a
  minimal planar-rigid set `W₀` the singleton values do all the work. Two adjacent bodies of `W₀`
  with at most one neighbour each in the rest force `W₀` to be a triangle (N1, the count at one
  edge, which also excludes the all-hub case by the hub-neighbourhood bound); a non-hub neighbour
  of the chosen body gives the pendant triangle by the same count (N2, no chain walk); and at two
  hub neighbours `W₀ ∖ {y}` is tight, hence rigid by the tight-set lemma (N3, no bridge case),
  minimality entering only through the singleton values of proper subsets (N4). Pointer:
  `notes/Phase40p.md`; `notes/Phase40-design.md` §3 MOTIVES.

### Phase 41a (CARRIER: the link condition as a field of the panel-hinge framework, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-10-24).** The sub-phase moved a condition
into the formal carrier: the endpoint selector of every panel-hinge framework now gives each edge
its two ends, which Katoh and Tanigawa's frameworks meet by definition (a hinge joins the bodies of
its edge). No proof rerouted through KT's mathematics, and the restated nodes
(`def:panel-hinge-framework`, `def:framework-with-graph`, the notes after
`prop:rigidity-matrix-prop11`, `thm:theorem-55-6-genuine` and `cor:theorem-55-d3-spanning`, three
of `case-iii.tex`'s notes) state the formal objects, not a source-side difficulty. The close checked
the entries naming those nodes: the `prop:rigidity-matrix-prop11` entry describes the two halves of
KT Proposition 2.3, not the selector, and the `lem:claim-6-4` entry's "free endpoint selector" is
dated to 22b's motive (2026-06-05), which 22b strengthened; neither contradicts the restated nodes.
Theorem 5.6's restated conclusion is RESTATE's.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 41b (RESTATE: the main results restated on the linked carrier, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-10-25).** The sub-phase restated statements
whose formal forms fell short of Katoh and Tanigawa's, a project-side gap: Theorems 5.5 and 5.6 now
conclude KT's nonparallel panels, and the generic theorems and the molecular conjecture ask what
KT's frameworks meet by definition. The one new argument, `lem:nonparallel-of-generic`, is the
genericity device's form of KT Lemma 5.2's rotation (p. 669), which the eq. (6.12) entry already
names, and its proof is in the node. No crux proof rerouted. The close checked the
entries naming a restated node: the conditioned-motive entry quoted `thm:theorem-55`'s former
generic conjunct and the `lem:theorem-56-general-position` entry named two of its three
polynomials; both now say what the nodes state. The `prop:rigidity-matrix-prop11` entry already
records item 11's conditional form.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 41c (MULTIGRAPH: the generic body-hinge theorem for multigraphs, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-10-28).** The sub-phase widened the generic
body-hinge theorem from simple graphs to every multigraph, loops allowed. Its source is Jackson and
Jordán's Theorem 6.1, not KT, and the criterion transfers as in Phase 34's section. The one new
argument, that a nonzero extensor in a panel is an extensor of panel vectors
(`lem:extensor-in-panel-decomposable`), is the definition's; the witness's new start, the
multigraph Theorem 5.6, is stated in the opening of `sec:generic-lift-bodyhinge` and in
`lem:hinge-point-witness`; why a loop is not asked for a nondegenerate hinge is in
`lem:deficiency-rank-bound`'s proof; and KT Proposition 2.3's three-way equivalence is a two-line
corollary in its node. No crux proof rerouted. The close checked the entries naming a restated
node: the `prop:rigidity-matrix-prop11` entry pointed at that label's subsection for the two-halves
account, which since item 3 is `prop:rank-formula-of-motion-bound`'s, and now says so; Phase 34's
"transplanting the KT Theorem-5.6 panel witness" holds for the multigraph form; the
`lem:relative-deficiency-rank-bound` mentions name the node, not its hypothesis.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 41d (RELABEL: the bound on the edge labels dropped from the main results, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-10-29).** The sub-phase removed a
project-side hypothesis: the bound on the edge labels comes from the formal fixed label set, which
Katoh and Tanigawa's argument does not have (`rem:fresh-edge-supply`). The new nodes
(`lem:embed-edges-simple-deficiency`, `lem:embed-edges-minimal`, `lem:embed-edges-framework`) and
`def:pencil-embed-edges`, moved to `panel-layer.tex`, serve only that label set; the one new
argument, minimality through deficiencies, is KT eq. (2.4) as `lem:minimal-kdof-spanning-subgraph`
uses it, and its proof is in its node. No crux proof rerouted: the induction is untouched. The close
checked the entries naming a node 41d restated or moved: the Phase 26 entry's padded carrier
"supplying enough edge labels for Theorem 5.6" and the Phase 40d entry's relabelling nodes under
`main-component.tex` are dated to their phases; since 41d the padding is unneeded
(`lem:molecule-graph-carrier`'s note) and `def:pencil-embed-edges` sits beside
`rem:fresh-edge-supply`. Neither judgment changes, as both nodes are project-side.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 41e (UNSTATED: the claims no declaration stated, structural edit — no new chapter)

**No new entries — judged at the close (2026-10-29), which closes Phase 41.** The sub-phase gave a
declaration and a pin to claims the blueprint already stated and proved in prose: the pebble game's
blocking witness, the matroid union's rank formula, the circuit's tree partition, KT Theorem 4.9's
sequence, Case I's rank identity, the forest's independent rows, the Plücker expansion, the rigid
molecular realizations and the rigid squares, and the degree of freedom and genericity of a
body-hinge framework (`notes/Phase41e.md`). Each is either standard or written in its node, and
the one reroute, Case II's count (U12, after a spike), replaced a pin whose hypothesis no graph of
Cases II and III meets, a project-side defect. Two new arguments are short and in their nodes: KT
Proposition 2.3 at KT's own genericity, a pinch (`cor:dof-generic-realization`), and the loop
convention of `def:dof-generic`, a definition's reading. The close checked the entries naming a
node 41e restated: the `prop:rigidity-matrix-prop11` and eq. (6.12) entries now say what the nodes
state, and the close's re-read cut the copy of Case II's count from `lem:case-II-realization`'s
proof, which now applies the placement node's; the Phase 25 dictionary entry already
records U10's pin; the Phase 26 entry's padded carrier is dated, the padding dropped since 41e's
PAD. The `lem:case-I` entry holds: its new first pin is the proof's arithmetic paragraph.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42c (PD-STABLE: the pencil from a lower dimension)

**No new entries — judged at the sub-phase close (2026-10-30).** The source is the project's own
(`notes/Strata.md` Results 15–17); the criterion transfers as in the `pencil.tex` section. Each of
the section's nine nodes carries its argument in full in its proof. Three departures from the plan,
none a compressed step of a source: the deficiency lemma needs a connected graph, and its proof's
own chain gives the sharper range `def_2(G) + 3 ≤ D′` (`lem:deficiency-stable`; both the open's
corrections of Result 16 as first written); the rank of an embedded framework counts the motions
constant on `V(G)` instead of splitting off a complement of the image (`lem:screw-embedding-rank`),
a shorter argument written in its proof; and the realization form holds at a fixed deficiency
parameter (`lem:pencil-embed-realization`), a statement shape whose arithmetic is one line of the
proof. The close's end-to-end re-read of `sec:pencil-lifted-linear-maps` cut one clause of formalization
narration (Tier 0's proof cited the deficiency lemma's "main form"; it now names `d′ = 3`), and
restated the chapter's and the section's openings, which claimed "the theorem" in every dimension,
to the attaining of the general configuration that the section proves. 42b's close judged the
chapter's first two sections, with no entry.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42d (PD-ALL: an informal proof in every dimension)

**No new entries — judged at the sub-phase close (2026-10-30).** The source is the project's own
(the SHORT-CORE, CERT and NONDEG workbooks, cited in TeX comments); the criterion transfers as in
the `pencil.tex` section. The 66 nodes from `sec:pencil-induction-statement` to `sec:pencil-claim-c-theorem` are
red, and each already carries its full argument in its proof, with a closing paragraph naming
where the `d = 3` proof used its dimension (the write-up's convention, `notes/Phase42d.md`
*Write-up*). Nothing is compressed against a source, and the arguments are not final until they
are formalized (design doc §3), which may reroute nodes; an entry is captured then if one does.
The close's end-to-end re-read found no step that fails and made three wording repairs (a
paragraph break after `def:pencil-d-nondegenerate`, a reason clause in `lem:pencil-lift-degree-two`,
a clearer count in `lem:pencil-reduction-parallel-edges`'s remark).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42e (PD-CARRIER: the setting and the flat rank in every dimension)

**No new entries — judged at the sub-phase close (2026-10-30).** The source is the project's own
(42d's write-up, slice W1); the criterion transfers as in the `pencil.tex` section. The four nodes
of `sec:pencil-induction-statement` and `sec:pencil-flat` are green and landed as written, in one build
commit from the recon's spikes: nothing rerouted or decomposed. The one step where the dimension
bites, that the one plane normal of `d = 3` gives way to the projection keeping the picture
coordinates, is spelled out in `lem:pencil-lifted-closed-nbhd`'s proof, with its closing paragraph
naming the change. The close's end-to-end re-read of both sections against the landed statements
found no wording false and changed none (the Lean also holds at `d = 2`; the nodes keep the
chapter's `d ≥ 3`).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42f (PD-STEPS: cut vertices, bridges and contraction in every dimension)

**No new entries — judged at the sub-phase close (2026-10-30).** The source is the project's own
(42d's write-up); the criterion transfers as in the `pencil.tex` section. The six nodes of
`sec:pencil-cut` and `sec:pencil-contraction` are green and landed as written, in two build
commits from the recon's spikes: nothing rerouted or decomposed during the sub-phase. The one
split, the planar kernel bounds at an additive core drawn out of the `d = 3` contraction as
`lem:pencil-contract-additive-kernel`, was made in the write-up, and each proof already closes with
a paragraph naming where the dimension enters (heights restricted and extended one at a time; `D`
for `6` in the counts; the two open conditions meeting in `ker M(0)^{d−2}`). The close's
end-to-end re-read against the landed statements changed no statement and repaired three wordings:
the rank of `G/H` at `b′` follows from `z′` attaining, not from its nonzero hinges
(`thm:pencil-contract-additive`); and the coverage section's sentence on chains with one or two
interior bodies now says *in dimension `d`*, since the `d = 3` steps there still enter through the
embedding (and so does its sibling in `sec:pencil-d-chains`).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42g (PD-STEPS: cycles and long open ears in every dimension)

**No new entries — judged at the sub-phase close (2026-10-31).** The source is the project's own
(42d's write-up of the CERT workbook, cited in TeX comments); the criterion transfers as in the
`pencil.tex` section. The seven nodes of `sec:pencil-cycle-long-chains` are green, in two build commits from
the recon's spikes, and no node decomposed. Two proofs were rerouted, but not for difficulty: at
the PI's word the star (`lem:pencil-polygon-star`) and the insertion
(`lem:pencil-polygon-insert`) now follow their Lean, which read more naturally (linearity of the
join in its first point and a 2 × 2 minor; a line off a subspace meets it once at most), and each
is written out in full. The route differences left between the chapter and the Lean (the affine
normalization, the base triangle, the cycle's placement) are a matter of presentation, tracked for
the cleanup after Phase 42 (`notes/Cleanup42.md`), not a compressed step. The close's end-to-end
re-read against the landed statements found no wording false and changed none (the Lean also
holds at `d = 2`; the nodes keep the chapter's `d ≥ 3`).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42h (PD-STEPS: open ears with four or more interior bodies in every dimension)

**No new entries — judged at the sub-phase close (2026-10-31).** The source is the project's own
(42d's write-up of the SHORT-CORE workbook, cited in TeX comments); the criterion transfers as in
the `pencil.tex` section. The eight `-short-four` nodes of `sec:pencil-chain-four` are green, in five
build commits from the recon's pins, and no node decomposed. Two nodes changed at the PI's word,
not for difficulty: two-stars' parts (2) and (3) are stated on the linear forms on `⋀²`, the
`⋀^{d−1}` reading kept through the section's pairing, and stars-four's proof follows its Lean's
shorter route on forms; each is written out in full. The route differences left (the kernel
curve's rank along a curve for Cramer's rule, the ear data's coefficient for a multihomogeneous
component, a section of the quotient for two-stars (1)'s basis, the theorem's factored order) are
a matter of presentation, tracked for the cleanup after Phase 42 (`notes/Cleanup42.md`), not a
compressed step. The close's end-to-end re-read against the landed statements changed no
statement and repaired one sentence of the section's overview, which said that `W` is everything
at general points of the ear where stars-four gives "whenever it contains both stars" (the Lean
also holds at `d = 2`; the nodes keep the chapter's `d ≥ 3`). CLEANUP-42 round 2 (2026-11-05) aligned the kernel curve's route to its Lean's (R-9, `c3f237fe`) and kept the other three differences (R-10 to R-12).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42i (PD-STEPS: open ears with three interior bodies in dimensions four to six)

**No new entries — judged at the sub-phase close (2026-10-31).** The source is the project's own
(42d's write-up of the SHORT-CORE workbook, cited in TeX comments); the criterion transfers as in
the `pencil.tex` section. The four `-short-three` nodes of `sec:pencil-chain-four` are green, in five
build commits from the recon's pins, and no node decomposed. The recon's finding, that 42h's
factoring took the three-body condition at every base datum where the chapter proves it only at
its first stage's, is project-side: the chapter's proof already argues at those base data, and the
Lean's generalized factoring follows it. One node changed at the PI's word, not for difficulty:
stars-three's statement and proof follow its Lean's route on forms, as stars-four's do, which
drops a step finding four independent points and its hypotheses; it is written out in full. The
route differences left (the theorem's common member of the ends' neighbourhoods for its component
and path step, planes-meet's fixed inverse for the functionals `λ`, glued-ends without the merged
deficiency) are a matter of presentation, tracked for the cleanup after Phase 42
(`notes/Cleanup42.md`), not a compressed step. The close's end-to-end re-read against the landed
statements found no wording false and changed none. CLEANUP-42 round 2 (2026-11-05) aligned the theorem's step to its Lean's (R-14, `8bffb361`) and kept the other two differences (R-15, R-16).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42j (PD-COVERAGE: the coverage in every dimension)

**No new entries — judged at the sub-phase close (2026-10-31).** The source is the project's own
(42d's write-up of the SHORT-CORE workbook's S53, cited in TeX comments); the criterion transfers
as in the `pencil.tex` section. The four nodes of `sec:pencil-d-chains` and
`sec:pencil-cases-higher` are green, in three build commits from the recon's spikes, and no node
decomposed or rerouted. The recon's findings are project-side: Phase 40's reductions now return
their data, which the coverage's proof already takes from their proofs, and the ear steps take a
chain's fields. The one route difference left, the chain count's Lean counting the chains'
interior bodies against the handshake bound where the chapter counts segments, is a matter of
presentation, tracked for the cleanup after Phase 42 (`notes/Cleanup42.md` R-17), not a compressed
step; the chapter's segment count is written out in full. The close's end-to-end re-read against
the landed statements found no wording false and changed none (the chain count's Lean drops
`d ≥ 3` and `ℓ ≥ 1`, which its other hypotheses force, and chain-or-core's drops `ℓ ≥ 1`; the
nodes keep the chapter's hypotheses).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42k (PD-REDUCTION: the reduction on all multigraphs in every dimension)

**No new entries — judged at the sub-phase close (2026-11-04).** The source is the project's own
(42d's write-up of Phase 39's reduction in every dimension; the parallel-edge case after KT Lemma
6.2, p. 673, whose block-triangular count has its entry above); the criterion transfers as in the
`pencil.tex` section. The eight nodes of `sec:pencil-d-reduction` are green, in three build
commits from the recon's spikes, and no node decomposed or rerouted. The recon's findings are
project-side: the `d = 3` Lean transcribes to every grade with subspaces for points, and the two
new arguments, the two-pencil lemma's `C_B` and the base case's adjacent-distinct form, are the
chapter's own and written out in full. The two route differences left, the base and nonsimple
cases' Lean counting rows (one edge's independent rows, the splice) where the chapter counts
motions, are a matter of presentation, tracked for the cleanup after Phase 42
(`notes/Cleanup42.md` R-18, R-19), not a compressed step; the chapter's count of motions is
written out in full. The close's end-to-end re-read against the landed statements found no
wording false and changed none (the Lean holds at every `m` for the cases and at every grade for
the linear algebra and the loop, without the nodes' unused nonzero or dimension hypotheses; the
nodes keep the chapter's `d ≥ 3`). CLEANUP-42 round 2 (2026-11-05) kept the base case's count (R-18) and aligned the nonsimple case's to its Lean's (R-19, `3bf9d220`).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42l (PD-HEAD's first half: nondegenerate realizations and their lifts in every dimension)

**No new entries — judged at the sub-phase close (2026-11-04).** The source is the project's own
(42d's write-up from the NONDEG workbook, S7, S9, S14, S18, S19 and S25; the `d = 3`
parametrization after `lem:pencil-nondegenerate-restrict`, judged with Phase 40o above, no entry); the
criterion transfers as in the `pencil.tex` section. The ten nodes of `sec:pencil-d-nondegenerate` and `sec:pencil-lifts` are green, in four
build commits from the recon's spikes, and no node decomposed or rerouted. The recon's findings are
project-side: the `d = 3` chart reused through the polarity, the lift's spaces as forms on the
subspaces. The three route differences left, feasibility's map by forms vanishing on the subspaces
(no quadric), one lift through the polynomial section, and transfer's open set by the rank
polynomial at each `λ` (`notes/Cleanup42.md` R-20, R-21, R-23), are a matter of presentation,
tracked for the cleanup after Phase 42, not a compressed step; the chapter writes its own routes out
in full. The close restated the parametrization to its Lean's six auxiliary vectors at the PI's
word (R-22, aligned), with a formalization note that five suffice; its end-to-end re-read found no
other wording false (the Lean holds without the one-lift and restriction lemmas' unused simplicity
and feasibility hypotheses; the nodes keep them). CLEANUP-42 round 2 (2026-11-05) aligned feasibility's and the one-lift route's to their Lean's (R-20, R-21, `cba4806c`), kept transfer's (R-23), and dropped the simplicity from the nodes' hypotheses (R-49); the feasibility hypotheses stay.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### `pencil-d.tex` — Phase 42m (PD-HEAD's second half: the generic conjunct and the headline), and Phase 42

**No new entries — judged at the close of 42m and Phase 42 (2026-11-05).** The source is the
project's own (42d's write-up from the NONDEG workbook, its steps cited in TeX comments; the
`d = 3` case split after `thm:pencil-generic-step`, judged with Phase 40p above, and the good ear
after `lem:pencil-rigid-good-ear`, whose entry is Phase 40p's); the criterion transfers as in the
`pencil.tex` section. The eleven nodes of `sec:pencil-claim-c-theorem` are green, in seven build
commits from the recon's spikes (the sixth split in two by node, `-ear-extend` then `-ear-free`),
and no node decomposed or rerouted. The recon's findings are project-side: the good ear's `d = 3`
Lean returned the body alone, where the chapter already reads the other parts off its proof, and
the ear's condition is one predicate at the same selectors on both sides. The route differences
left (the cases' polynomials by one minor per closed hub-neighbourhood, one form per body in (T2),
the cut edge's glue by one frame map and one minor, the least lift space through the lifting
system without the chapter's map `g`, `E_L` by one witness per condition with the normals chosen
greedily, every lift of the rest of the rigid set trivial by an embedding without the count of its
maps; `notes/Cleanup42.md` R-24 to R-34) are a matter of presentation, tracked for the cleanup
after Phase 42, not a compressed step; the chapter writes its own routes out in full. No pin is
weaker than its node: five drop unused hypotheses (the pendant's other neighbour, the ear's
non-adjacency, the cut edge's side sizes, `-ear-extend`'s simplicity, `-lift-small` (2)'s
simplicity), and the two-body pin adds the ambient `[Nonempty α]`. The close's end-to-end re-read
of `sec:pencil-claim-c-theorem`, and of the frame of the rest, found no step that fails and no
formalization aside. It made the chapter's opening state the theorem as proved (it said that such
a theorem "would strengthen" KT Theorem 5.6, and that the restated objects are those a proof
"would use"), named the headline `cor:pencil-claims` at the end of the chapter's
overview and of the section's, and rewrapped three source lines.
**Phase 42 as a whole** (42a–42m, the chapter's 99 dep-graph nodes): no node earned an entry. Its
sources are the project's own (`notes/Strata.md`, the SHORT-CORE, CERT and NONDEG workbooks,
Phases 39–40's chapters), and its one KT step, the parallel-edge case's block-triangular count, has
its entry above; every node whose argument is new in dimension `d` (the short ears' stars, CERT's
polygons, the lifts, the rest of the rigid set lifting trivially) carries it in full in its proof,
with a closing paragraph naming where the `d = 3` proof used its dimension. The eleven earlier
sub-phase closes (42b–42l) and this one re-read the chapter section by section and found no step
that fails. CLEANUP-42 round 2 (2026-11-05) aligned the chapter to the Lean's routes for the cases' polynomials, (T2), the cut edge's glue, `g` and `E_L`, and for the rest of the rigid set (R-24, R-26, R-30, R-32 to R-34; `6c082081`, `36ab7f53`, `900338bd`) and its statements to the pins' for the pendant's neighbour, the ear's adjacency, the cut edge's sides, `-ear-extend`'s and `-lift-small` (2)'s simplicity (R-25, R-29, R-30, R-33, R-28), keeping the argument parts of R-27 to R-29 and R-31.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 43b (LIFT3: the `d = 3` theorem from the theorem in every dimension, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-11-08).** The source is the project's own:
the PENCIL-NATURAL recon's N1c (`notes/PencilNatural.md` §3) on Phase 42's chapter. The sub-phase
added no argument. It read the generic conjunct at `d = 3` off the lift, and the whole theorem off
`cor:pencil-claims`, whose nodes keep the expositions judged in the `pencil-d.tex`
sections above, and deleted the route they replace (15 nodes); no node decomposed or rerouted for
difficulty. Five entries' nodes left, and each entry is now a one-line retirement note, naming
its successor in every dimension where it has one: the Phase-39 entries `lem:pencil-cut-case`,
`lem:pencil-nonsimple-case` (with `lem:extensor-pair-through-given-point`),
`thm:pencil-conditional-realization-main-component` and the closed
`thm:pencil-conditional-realization-pair`, and Phase 40n's `thm:pencil-x0-base-generic`; the 40p
entry of `lem:pencil-rigid-good-ear` names the node's restated statement. The old route's
account is one remark after `thm:pencil-nondegenerate-rank`'s proof (D1). The close's end-to-end re-read of
`pencil.tex`, `main-component.tex`, `pencil-d.tex` and `intro.tex`'s reader path read each
"At `d = 3`" sentence the sub-phase wrote against the node it cites. The other such sentences cite
nodes whose statements the sub-phase left unchanged, but for two (`lem:pencil-nondegenerate-restrict`,
`lem:pencil-rigid-good-ear`), which it read against every citation.
It made two sentences exact: the closing of `lem:pencil-triangle-or-degree-two`'s proof said that the statement
of `lem:pencil-rigid-good-ear` gives (ii), whose non-adjacency of `a` and `b` comes from the
hypothesis on triangles; and `pencil.tex`'s account of the cut-edge move now also names its form in
every dimension, `lem:pencil-move-one-side`, which the cut-edge case uses. The account of the
proof as a whole is EXPO's (`notes/Phase43-design.md` §2).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51); six done entries now
name retired nodes (two since 2026-10-04, four since this sub-phase), and the closed one a deleted
node.

### Phase 43c (NORMAL and SPRIME: the reduction on structural cases, then Theorem S′, structural edit — no new chapter)

**No new entries — judged at the sub-phase close (2026-11-08).** The source is the project's own:
the PENCIL-NATURAL recon's N2 and N3 (`notes/PencilNatural.md` §3), N3 confirmed by 43a's fresh
read. The sub-phase added no argument that a paper compresses. `thm:pencil-reduction` lost its two
cases that needed a proper rigid subgraph or a vertex of degree two, as its one caller already
settled both by one argument; `lem:pencil-min-degree-rigid` moved, whole, to the further-results
appendix. Theorem S′ (`thm:pencil-additive-set`) counts fewer chains as usable, and its proof finds
every core with lemmas that the chapters already prove in every dimension
(`lem:pencil-maximal-rigid-additive`, `lem:pencil-chain-additive`,
`lem:pencil-additive-positive-deficiency`); the 40m entry's insight stands, and the entry says so. The
two steps S′ no longer needs, and the `d = 3` core bound, went with their nodes (13 nodes and
`sec:main-component-splitoff`); no node decomposed or rerouted for difficulty. The entries the
sub-phase touched were annotated as its slices landed: the Phase-39 entry of `thm:pencil-reduction`
(restated), the 40j entry of `thm:pencil-x0-splitoff` and the 40l entry of
`lem:deficiency-one-body-chain`'s part (2) (retirement notes), the 40l entry of
`lem:deficiency-maximal-rigid-bound` (repointed: the argument written at the deleted `d = 3` node now lives
in its proof) and the 40m entry of `thm:pencil-additive-set` (restated as S′). The close's re-read
of the prose the sub-phase wrote (`pencil.tex`'s reduction, the appendix, `main-component.tex`'s
coverage, `pencil-d.tex`'s deficiency and chains sections, `intro.tex`) found nothing to change; one
sentence of `rem:pencil-theta-graphs` was reworded at the coordinator's word. The account of the proof
as a whole is EXPO's (`notes/Phase43-design.md` §2).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51); seven done entries now
name retired nodes (two since 2026-10-04, four since 43b, one since this sub-phase), one more a
retired part and pin, and the closed one a deleted node.

### Phase 43d (EXPO: a road map of the pencil proof, structural edit — no new chapter), and Phase 43

**No new entries — judged at the close of 43d and Phase 43 (2026-11-08).** The source is the
project's own: the PENCIL-NATURAL recon's road map and intuitions (`notes/PencilNatural.md` §5), as
re-derived against the chapters at the open, in the form of KT's own road map (KT §1.1,
pp. 649–650). The sub-phase wrote two pieces of exposition, neither a node that rerouted or
decomposed: the road map `sec:pencil-roadmap`, which is this account of the proof as a whole
(the 43b and 43c sections above left it to EXPO), and the unpinned remark `rem:pencil-planar-rigid-one-panel`,
whose argument (five landed lemmas and one step by hand, `lem:pencil-polynomial-section`'s, the
doubled triangle counted out) is written in full in its body. Its slice 2 deleted three nodes at
the PI's word and annotated the one entry naming them, the Phase-39 entry of
`thm:pencil-conditional-realization-main-component`; the fold of `thm:pencil-x0-generic-attains`
into `thm:pencil-lifted-rank-three` named no entry (the 40b section above mentions it as it stood then).
The close's end-to-end re-read of the prose slices 1–5 wrote (the road map; `pencil.tex`'s
introduction, reduction lead and main-component route; `main-component.tex`'s introduction, its
*Nondegeneracy* lead and the remark; `pencil-d.tex`'s introduction, reduction section and coverage
lead) checked each road-map claim against the node it cites (the open ears' conditions against
`def:pencil-step-applies`, the coverage's order against its proof, the remark's pair against
`def:pencil-nondegenerate`'s hubs, its doubled-triangle count) and each cut in
`sec:pencil-d-reduction` against the argument left (the parallel-edge contraction still proves its
core rigid in place), and found nothing to change and no formalization aside.
**Phase 43 as a whole** (43a–43d): no node earned an entry. It added no argument that a paper
compresses: LIFT3 and SPRIME read the `d = 3` theorem and its coverage off lemmas the chapters
already prove in every dimension, NORMAL restated a statement, and EXPO wrote exposition; 32 nodes
went and none came. The entries whose nodes went were annotated as they went (43b, 43c and 43d's
slice 2).
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51); seven done entries
name retired nodes, as at 43c (the Phase-39 entry retired at 43b now names its definition node
retired too), one more a retired part and pin, and the closed one a deleted node.

### Phase 44 (PENCIL-SCENES: the pencil proof against its sources, structural edit — no new chapter)

**No new entries — judged at the close (2026-11-13).** The phase is exposition from end to end:
it set the three pencil chapters against their classical sources (the recon record is
`notes/PencilScenes.md`, the attribution ledgers `notes/pencil-scenes/ledger-main.md` and
`ledger-d.md`), and the pages cited were re-read in the slice that cites them. One node changed
its statement, `lem:pencil-flat-split`, now in every dimension and in `pencil-d.tex`: slice 1's
spike said it would hold and it landed as scoped, in two commits at the PI's word, with its proof
written in full and its image half at `d = 3` credited to Whiteley 1984 §5.1. Nothing rerouted or
decomposed. The three additions to `main-component.tex` are unpinned and written in full in their
bodies: the second derivation of the dimension of the lifting space over the reals
(`rem:pencil-whiteley-count`, by Whiteley 1989's count, the identity not found stated and Berg and
Jordán's face merge credited), the Maxwell–Cremona remark (`rem:pencil-maxwell-cremona`) and the
example `ex:pencil-theta`. The entries above that name "Jackson and Jordán's equality" name
`thm:pencil-lifting-space-dim`, whose label stays; the chapters now call it the dimension of the
lifting space. The close's re-read covered `pencil.tex` whole and, in `main-component.tex` and
`pencil-d.tex`, every passage the phase wrote or changed, in context, with the introductions;
it checked the road map's citations against those at the nodes, split the road map's paragraph
on what is classical in four with no word changed, and renamed the flat split's section, whose
letter was the chapter's map of affine heights. It found no formalization aside.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 45 (PENCIL-READ: the pencil proof made readable; seven chapters in place of three)

**No new entries — judged at the close (2026-12-22).** The phase is exposition from end to end. It wrote the overview,
`pencil-theorem.tex`, which is now the account of the proof as a whole, in place of the road map of 43d, and rebuilt the
three pencil chapters as six (`notes/Phase45-design.md`; `notes/Phase45d.md`). No node turned out harder than it was
scoped. Where an argument changed, it became shorter or was told once for every dimension: the step at three interior
bodies, for `3 ≤ d ≤ 6` (`thm:pencil-chain-three`); the additive set, without a split into cases
(`thm:pencil-additive-set`); the planar framework at a general picture (`lem:pencil-planar-framework-general`); parallel
edges, by motions (`lem:pencil-reduction-parallel-edges`). Each is written out in full in its proof. The end-to-end read
of each chapter was made by two fresh readers at its completion (`notes/pencil-read/`, the files `*-reads.md`,
`realizations.md` and `reduction.md`), and found no false theorem.

**The labels of this file.** Phase 45 renamed most pencil labels, and the entries above name the nodes that are left by
their labels of today. They speak of `pencil.tex`, `main-component.tex` and `pencil-d.tex` as they stood, and also name
labels that are gone. Retired by Phase 45, with where the content is now:

| Label | Now |
|---|---|
| `thm:pencil-lifted-open-ear`, `thm:pencil-lifted-open-ear-four`, `thm:pencil-lifted-open-ear-three` | cases of `thm:pencil-chain-long`, `thm:pencil-chain-four`, `thm:pencil-chain-three` |
| `thm:pencil-lifted-contract-additive`, `cor:pencil-lifted-contract-rigid` | cases of `thm:pencil-contract-additive`, `cor:pencil-contract-planar-rigid` |
| `lem:pencil-cut-nondegeneracy` | a case of `lem:pencil-move-one-side` |
| `lem:two-pencil-extension-iff` | part (2) of `lem:pencil-hinge-in-two-pencils`, since split off as `lem:pencil-every-hinge-in-two-pencils` |
| `lem:pencil-rigid-good-ear` | part of `lem:pencil-triangle-or-degree-two` |
| `def:pencil-step-applies` | the list of cases that opens `pencil-induction.tex`, and the proof of `thm:pencil-lifted-rank-three` |
| `def:pencil-claims`, `thm:pencil-lifted-main-component`, `rem:pencil-lifted-main-component`, `lem:pencil-jj-embed-edges` | dropped |
| `fmlnote:pencil-lifting-planes`, `fmlnote:pencil-jj-embed-edges` | `fmlnote:pencil-lifting-space` |
| `sec:pencil-roadmap` | the overview, `sec:pencil-theorem` |
| `sec:main-component`, `sec:main-component-carrier`, `sec:main-component-flat`, `sec:pencil-d-chains`, `sec:pencil-d-reduction`, `sec:pencil-d-nondegenerate` | subsections of the old chapters |

Retired before Phase 45, by round 4 of the post-Phase-40 cleanup, by Phase 43 (43b, 43c and 43d) or earlier (the
entries, those sections and the git history have each): `lem:case-III-claim-6-11-base`, `lem:case-III-claim612-points-affineIndep-witness`,
`lem:case-III-seed-rank-bridge`, `lem:deficiency-core-bound`, `lem:extensor-pair-through-given-point`,
`lem:pencil-chain-side-distance`, `lem:pencil-contract-core-plane`, `lem:pencil-contract-core-rank`,
`lem:pencil-curve-limit`, `lem:pencil-cut-case`, `lem:pencil-degree-two-chain`, `lem:pencil-generic-one-ear`,
`lem:pencil-generic-pendant-triangle`, `lem:pencil-nonsimple-case`, `lem:pencil-splitoff-curve`,
`lem:pencil-splitoff-ear-extension`, `lem:pencil-splitoff-flexes`, `lem:pencil-weighted-lifting-system-local`,
`lem:pencil-x0-distinct-statement`, `def:pencil-main-component-statements`, `sec:main-component-splitoff`,
`sec:pencil-girth-chain`, `sec:pencil-main-component-route`, `thm:pencil-conditional-realization-main-component`,
`thm:pencil-conditional-realization-pair`, `thm:pencil-generic-step`, `thm:pencil-x0-base-generic`,
`thm:pencil-x0-contract-rigid`, `thm:pencil-x0-generic-attains`, `thm:pencil-x0-splitoff`.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 46 (PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization, structural edit — no new chapter)

**No new entries — judged at the close (2026-12-23).** The source is the project's own proof on paper (`notes/PencilNondeg.md` §2),
and no node turned out harder than it was scoped. Each new argument is written out in full in its proof: the choice of
indices for standard basis vectors (`thm:pencil-nondegenerate-characterization`, reused by `lem:pencil-path-independent` and
`lem:pencil-distinct-panels`), the count in every dimension (`lem:pencil-d-nondegenerate-necessary`), the subdivided complete
graph (`lem:pencil-finite-field`), the deficiency rank with distinct points and panels (`thm:pencil-distinct-points-panels`), and
the merging of partitions along sets of deficiency zero (`lem:deficiency-added-edges`), behind `thm:pencil-parallel-edges`. Where
an argument changed it became shorter: `lem:pencil-nondegenerate-dimensions`, without a projection to `K⁴`, and
`lem:pencil-nondegenerate-restrict`, without a hypothesis on the neighbours lost. The close's read of `pencil-nondegenerate.tex` from
start to finish found no false statement and no formalization aside; it changed the openings of two subsections.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

### Phase 47 (PENCIL-STEPS: the steps of the pencil induction at `d = 3` from the general ones, structural edit — no new chapter)

**No new entries — judged at the close (2026-12-23).** The phase has no new mathematics: it replaced Lean proofs by shorter ones, most
often by the text's own argument. Where the text changed, a statement lost a hypothesis or a conclusion that no proof used
(`thm:pencil-chain-one`, `thm:pencil-chain-two`, `lem:pencil-insertion-two`, the star lemmas), and its proof became shorter or stayed. The
close's read of `pencil-induction.tex` from start to finish found no false statement; it added one sentence to the proof of
`lem:pencil-chain-one-base` and corrected one sentence of the overview.
**Result: unchanged, 0 pending / 50 done / 1 closed as superseded** (of 51).

## Retroactive coverage

- **Molecular program (Phases 17–22a): scanned 2026-06-04** — candidates folded
  into the chapter sections above. *Excluded as project-side issues, not
  source-side:* the Phase-21 panel-coplanarity re-scope (early draft proved the
  body-hinge theorem — KT is clear the conjecture is the hinge-coplanar case);
  the Phase-20 N4b binder-paraphrase correction (formalization-rescue, recorded
  in FRICTION/DESIGN only); and the 22a "device-output-is-not-GP" note (project
  device-API confusion from our recon mis-plan — project-side, not source-side —
  preserved in `DESIGN.md`, and *superseded* by the Claim-6.4 entry above, which
  captures the genuine KT bundling that sits underneath it); and the 22a **common-seed-splice →
  block-triangular reroute** (2026-06-05) — the reroute itself was a project-side
  divergence (the motion-space rigidity model re-expressed KT's clear eq.-(6.3)
  block-triangular rank-addition as a common-seed glue), a *process* lesson in
  `DESIGN.md` *Match the source's argument structure …*; the genuine KT crux it sits
  on (the block-triangular rank-addition) is folded into the corrected
  `lem:case-I-realization` realization-mechanism entry above, and the now-wrong
  common-seed framing in the prior N5 entry was corrected in the same pass.
- **Scheduled retroactive scan (set 2026-06-21; run as Phase 28 / RETROSCAN).** A
  dedicated retroactive-coverage round, run cleanup-style (candidate list producible
  on demand from `notes/PhaseN.md` + `git log`), covering two gaps.
  - **Group B — molecular phases 22b–23a, the two un-ledgered candidates: both
    judged OUT (Phase 28, 2026-07-08).** Captured incrementally at phase-close;
    the 2026-06-21 forward-scan turned up two candidates, each adjudicated here
    against the source-side inclusion criterion and verified against the *landed*
    source (KT text + landed Lean), not the provisional read. Neither meets the
    criterion. Recorded so each no-entry state reads as a judgment, not an
    omission. (22j/22l were already confirmed correctly absent — build-time
    refactors, project-side.)
    - **22i — the all-`k` genuine-hinge motive: OUT (project-side).** Candidate:
      the strengthening of the realization motive from the derived-hinge-as-meet
      `PanelHingeFramework` form (`HasFullRankRealization`) to the free-hinge
      `BodyHingeFramework` form (`HasPanelRealization` + per-link `ExtensorInPanel`
      containment). The provisional "source-side, (a)/(c)" read does not survive
      the source check, on three counts. (i) The **trigger is a project-side
      statement-selection weakness**, not a KT-math difficulty: the bare motive was
      born *vacuous* at Phase 21 (an all-zero-extensor "welded" framework satisfies
      it for every connected graph), and 22i made the project's own statement
      faithful to KT's definition of a panel-hinge realization. This is canonically
      recorded, *as project-side*, at `DESIGN.md` *Statement faithfulness to the
      source* ("a statement-selection weakness, not an empty proof") — the home the
      ledger header directs project-side items to. (ii) The **carrier split itself**
      (derived-meet → free-hinge, KT's actual model) is Lean-modelling narration —
      excluded by the header's out-of-scope carve-out, and the exact vocabulary
      (`motive`/`carrier`) is banned from chapter prose by the blueprint vocabulary
      gate. (iii) The **one genuine source-side kernel underneath — KT Lemma 5.3's
      coincident-panel full rank** (a realization with `Π(u)=Π(v)` but two *distinct*
      hinges `p(e)≠p(f)` still attaining rank `D`) — is **already exposited in full**
      at `lem:rank-parallel-full` (`rigidity-matrix.tex`, "Two hinges of parallel
      edges give the full block; KT Lemma 5.3"), whose proof and the paragraph after it spell
      out the extensor-determined-up-to-scalar argument. KT proves Lemma 5.3 in full (p. 670)
      — it is among KT's *least* intricate arguments (a two-vertex base), below the
      "most intricate / reasonably compressed" bar — and Lemma 6.2's coincident-panel
      splice reuses it (its eq. (6.3)–(6.5) rank addition is already covered by the
      Case-I block-triangular / two-body-set entries above). Nothing un-exposited
      remains source-side. Source verified: KT pp. 669–670 (Lemmas 5.2/5.3),
      pp. 673–674 (Lemma 6.2). Pointer: `notes/Phase22i.md`;
      `notes/Phase22-realization-design.md` §1.56(a); `DESIGN.md` *Statement
      faithfulness to the source*.
    - **23a/CARRIER — `linearIndependent_normals_of_algebraicIndependent_triple`:
      OUT (routine linear algebra).** "The one genuinely-new piece" of the OD-7
      (KT Lemma 6.5) general-`k` cut-arm lift (`case_I_realization_h65_gen`).
      Verified against the landed declaration
      (`CombinatorialRigidity/Molecular/AlgebraicInduction/CaseIII/Realization.lean`):
      it is the **standard "generic ⟹ linearly independent" fact** — three (or `k+1`)
      rows of an algebraically-independent-over-`ℚ` family are `ℝ`-LI — by the
      det-polynomial argument (`det(mvPolynomialX)` is a nonzero polynomial by
      `Matrix.det_mvPolynomialX_ne_zero`, hence nonzero at an algebraically-independent
      point by `AlgebraicIndependent.aeval_ne_zero`, giving
      `Matrix.linearIndependent_rows_of_det_ne_zero`), all mathlib-standard
      commutative-algebra API. Its own docstring states it: "No `d = 3` content: the
      same Vandermonde/projection argument runs at every grade." KT never states it —
      it is the unpacking of "generic" / "algebraically independent," which KT (like
      every rigidity paper) takes as background, so there is **no compressed KT step to
      expand**. The "genuinely-new" label is *project-side Lean-decl novelty*: the
      Lemma-6.5 arm has exactly three vertices `v, a, b` (not `k+1`), so the `_general`
      companion's `(k+1)`-row shape did not fit and the fixed-three-row statement
      needed its own (identical-argument) proof — novelty to the Lean library, not a
      source-side KT-math difficulty. Excluded per the header's routine-mathlib-standard
      / linear-algebra carve-out ("mathematical difficulty, not Lean verbosity").
      (Decl since deleted — Phase 30's relaxation; the surviving LI bricks are the pure
      det-polynomial `exists_tripleLI_polynomial` / `exists_tupleLI_polynomial`, the same
      det argument without the alg-indep evaluation point. The screening verdict is
      unaffected.) Pointer: `notes/Phase23a.md` Leaf 2b.
  - **Group A — non-molecular phases 1–16 (never scanned): all screened OUT,
    no new entries (Phase 28, 2026-07-08).** These predate the ledger; the scan
    re-read each phase's `notes/PhaseN.md` + blueprint chapter for a source-side
    compressed step not already exposited. None qualifies — the header's 30-done
    count is unchanged. The structural reason: Phases 1–5 ran in **backfill mode**
    (blueprint written end-to-end after the Lean, full green prose proofs from the
    start) and Phases 6–16 in forward mode *with the phase-close prose pass*, so
    unlike the molecular program's churny reroutes (which motivated capture-now/
    write-later), the Laman/matroid/body-bar chapters were self-exposited by
    construction — every node landed green with a followable prose proof (verified:
    `laman`/`frameworks`/`trivial-motions`/`rigidity-matrix`/`count-matroid`/
    `matroid-union`/`pebble-game`/`dfs`/`executable`/`body-bar`/`body-hinge`.tex
    carry only `\leanok` proofs, no red/`\notready`/TODO nodes). Recorded so the
    no-entry state reads as a deliberate judgment, not an omission.
    - **Phase 5 Laman-theorem blocker argument (the flagged likely-IN candidate)
      — OUT, source-side kernel already exposited.** Candidate: the degree-3
      blocker argument (KT is *not* the source here — this is Jordán 2016
      Lemma 2.1.4(b), *every degree-3 vertex of a
      `(2,3)`-sparse graph is suitable*: if not, three maximal critical sets
      `X_uw, X_uz, X_wz` each holding exactly two neighbours have singleton
      pairwise intersections, so their union is critical and forces `d(v, ·) ≥ 3`,
      violating sparsity). This *is* a genuine source-side argument that Jordán
      states compactly (≈8 lines, p.44), and the formalization expanded it a lot —
      the degree-3 contradiction-unification refactor, the whole
      `notes/Phase5.md` *Appendix* post-mortem. But two source checks overturn the
      likely-IN flag, on the Group-B 22i pattern (verify against landed source; is
      the kernel already exposited?). (i) The **source-side kernel is already
      exposited in full**, node-by-node with accurate Jordán citations: critical-
      set (= project *tight subset*) union/intersection closure = Jordán Lemma
      2.1.2 = `thm:isTightOn-union-inter` (`sparsity.tex`, full proof); three-pair
      critical-set union = Jordán Lemma 2.1.3, argued (the case it needs) in the
      three-blocker case of `thm:isSparse-exists-typeI-or-typeII-reverse`'s proof,
      Lean and prose alike, with no node of its own
      (`thm:isTightOn-union-with-bonus`, full proof, is the two-set count its
      two-blocker case uses; this entry's earlier "union-with-bonus composed twice"
      was wrong: PROSE round 1 task 5.2, `notes/Prose-findings.md` `F-016`); the
      blocker half of the splitting observation ("splitting not suitable ⟹ ∃
      critical `X ⊇ {u,w}` with `v ∉ X`") = `lem:isSparse-typeII-reverse-blocker`
      (`sparsity.tex` §"Splittings and tight sets", full proof); the overshoot
      observation + the assembly =
      `thm:isSparse-exists-typeI-or-typeII-reverse` (`sparsity.tex`), whose
      proof gives Jordán 2.1.4(b) in full, split as the Lean is by the number of
      non-adjacent neighbour pairs, with its subsection's lead-in mapping the steps
      to Jordán's lemma numbers (PROSE round 1 task 5.9); and the non-adjacent-pair
      existence = `lem:isSparse-exists-nonadj-among-three-neighbors` (full proof).
      The argument is followable end-to-end across these green nodes. (ii) The
      **residual beyond Jordán's argument is project-side Lean bookkeeping** — the
      contradiction-template organization (which the prose proof follows as its
      case split since task 5.9; `IsSparse.contradiction_{one,two,three}_pair`,
      `False_of_pairwise_blocker_or_edge`), the LoC budget, the "1-deficient
      intermediate" primitive-shape mismatch (`notes/Phase5.md` *Appendix*) — the
      header's Lean-modelling / "mathematical difficulty, not Lean verbosity"
      carve-out excludes it. No mathematical gap or slip in Jordán was surfaced
      (flavor (a) gap/slip does not apply; the formalization's route even *avoids*
      Jordán's explicit maximality machinery via direct tight-subset chaining, a
      project-side reorganization, not an expansion of a compressed step). Source
      verified: Jordán 2016 §2.1 Lemmas 2.1.2/2.1.3/2.1.4 (pp.43–44), §2.2 Theorem
      2.2.1 (p.45). Pointer: `notes/Phase5.md` *Milestone 1* + *Appendix*.
    - **The rest of 1–16 (light screen) — OUT, reuse-heavy / matroid-standard /
      algorithmic, all already exposited.** Phases 1–4 (sparsity API, Laman graphs,
      frameworks/rigidity matrix, trivial motions): definitional API + Asimow–Roth /
      Maxwell-type counting, self-exposited backfill. Phase 6 (Laman `⇒`): the easy
      half of Laman's characterization of planar independence (Maxwell counting;
      Jordán 1.3.1, his necessity proof for Theorem 2.2.1) at
      `lem:isSparse-of-rowIndependent-two`. Phase 7 (the hard half +
      `(k,ℓ)`-count matroid): the Henneberg row-LI-lift induction (Jordán 2.2.1
      sufficiency, p. 45) fully exposited in `rigidity-matroid.tex`; the count matroid is
      an `IndepMatroid.ofFinite` axiom-check. Phase 8 (linear-matroid framing):
      `Matroid.ofFun` plumbing + uniform-genericity perturbation. Phases 9–11
      (pebble game, Lee–Streinu 2008): algorithm / invariants / correctness /
      executable / witness — algorithmic, mathlib-standard; Phase 11 is a
      structural-edit Lean reshape. Phases 12–14 (matroid union, Tutte–Nash-Williams
      tree-packing, Whiteley k-frame): Phase 12 is **vendored** from
      apnelson1/Matroid, 13/14 are matroid-partition specialisations
      (Edmonds/Nash-Williams/Whiteley 1988), matroid-standard (cross-checked to
      Oxley/Schrijver per top-level `CLAUDE.md`). Phases 15–16 (body-bar/body-hinge
      Tay): Phase 16 "adds no new linear algebra" (edge-multiply reduction to
      Phase 15); reuse-heavy. None spells out a source-compressed step that isn't
      already exposited followably in its (green) chapter.
