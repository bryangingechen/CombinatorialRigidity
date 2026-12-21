# Dispatch log — exceptions only

Coordinator-owned record for `/coordinate-phase` sessions. **Routine
clean dispatches are NOT logged** — git history is the record. Log a
row only for an **exception**:

- an **escalation** (BLOCKED return or failed verification →
  re-dispatched one rung up) — log both halves' cost;
- a deliberate **probe** below the mapped rung, and its outcome;
- a **BLOCKED / killed / salvaged** dispatch (what stranded, what was
  recovered, resume-vs-relaunch);
- a **gate-invisible defect caught in verification** (shape
  deviation, additive-repin miss, deletion-hygiene miss, faithfulness
  defect, unsatisfiable deferred hypothesis) — the catch *and* which
  check caught it;
- a **playbook deviation** (rung substitution beyond the session
  config, an off-map rung choice) and its outcome.

Provenance: this replaces the per-dispatch model-tier experiment log
(concluded 2026-07-09 across CombinatorialRigidity + enharmonic, ~890
rows; the frozen log is `notes/model-experiment-archive.md`, findings
promoted into the coordinator command's *Dispatch playbook*). The
experiment's own history showed per-dispatch logging re-bloats — rows
recapping math the commit message already carries — so the schema below
keeps only what git cannot show.

## Row discipline

- **Notes ≤ ~600 chars** — the exception's cause and lesson, never a
  recap of the mathematics (the commit message is the recap). If a
  sentence restates what the *commit* did rather than how the
  *dispatch* went wrong, cut it. This is the same ~600-char cap the
  concluded experiment enforced, and `notes/check-log-rows.py` gates it
  on this log (the rows changed vs HEAD by default; `--all` audits the
  whole table). Gate on its exit code with an `if`-guard, never a pipe
  or `;`-chain.
- **Append by matching the previous row's tail only** — an edit span
  that includes the following section header silently deletes that
  header (this clobbered a log's Findings heading three times in one
  ancestor session).
- An A/B or rung row names the model id each arm resolved to, read from the
  subagent transcript, not the variant's alias (the 40b CARRIER "opus" arm
  ran on Opus 4.8 — `notes/harness/incidents.md` 2026-09-26).
- Write the row only after the verification pass completes in full;
  correct a committed row by a follow-up edit, not a
  history-rewriting amend.

## Log

| Date | Task (short + sha) | Rung | Exception | Notes |
|---|---|---|---|---|

**Phases 29–34 rows, 2026-07-09 → 07-18: 17 pruned at the 41a grooming
(2026-10-24); the full rows are in git history at `3a627b3d`.** Those phases
closed without a grooming, and three of the rows were past the 600-char cap
(`check-log-rows.py --all`). Profile (a row can match several classes): 6
F6-family gate-mechanics rows (a builder parked on its own backgrounded or
Monitor-watched build, twice with three whole-project builds running, once
with an F5 rung drift on the resume); 4 kills (three org spend limits, one
stream idle timeout), each recovered by a same-agent resume (rescue §3, F4); 2
pre-build recons that refuted a statement or a route claim before any Lean
consumed it; 2 gate-invisible defects caught in verification (a restate
confined to the slice's named chapter, a false inference in sketch prose); a
recon's anchor undercount (F1), one scope-to-fit across three slices, and a
nested spawn the hook denied. Each lesson is in a manual: F1, F4–F6, the
playbook's per-section pre-build recon, `CombinatorialRigidity/CLAUDE.md`'s
restate grep over all of `blueprint/src/`, `block-nested-agent.sh`.

**Phase 39 (PENCIL) rows, 2026-07-24 → 09-17: 150 pruned at the phase close
(2026-09-25); the full rows are in git history at `e316891f`.** Profile, by
the exception column's own wording (a row can match several classes): 26 gate-
invisible defects caught in coordinator verification (aggregator orphans ×2,
an unsatisfiable carried hypothesis, a citation overclaim; twelve rows naming
a stale status surface — F17); 60 rows naming a coordinator-authored defect or
premise (F14, F19, F22, F38); 16 refuted predictions, pins or landed clauses
(F9, F10 and the research-arc F26–F38); 11 kills or resumes (spend limits, the
64k output cap, an API timeout — every one recovered by a same-agent resume,
rescue §3); 9 F6-family gate-mechanics instances (auto-background, Monitor
park, shell `timeout`/`| tail`, concurrent builds); 6 rung / trailer /
substitution drifts (F5); 6 playbook deviations (three user-adjudicated
parallel fan-outs, two rung substitutions — one user-adjudicated, one forced
by availability — and one declined resume). Every recurring class has a
Finding below; the one-off shapes (a subjectless commit message, a `git stash
-u` under live sibling drafts, a keepalive cron left armed) live only in the
pruned rows.

**Phase 40 (PENCIL-X0) and cleanup rounds 1–5 rows, 2026-09-25 → 10-04: 48
pruned at `40-docs` task 15 (2026-10-05); the full rows are in git history at
`e5b8eaee`.** Profile, by the exception column's own wording (a row can match
several classes, and the counts are approximate): 26 gate-invisible defects
caught in verification, nine of them in prose written around verified Lean
(F44), five stale claims about the tree's state (F45), two missing proof-level
`\leanok`s (F48), two names surviving a deletion or a moved pin (the
playbook's `hygiene` block) and eight one-offs (a restate check that read only
a statement, a dropped scope-pin deliverable, a spike's `#print axioms` lines,
a `lake env lean` count, `TACTICS-QUIRKS` §55); 12 coordinator-authored spec
or plan defects, each caught by the dispatch or a pre-dispatch read (F19); 16
playbook deviations: three user-requested opus ∥ fable A/Bs (the evidence for
Fable leaving the map, 2026-09-26), seven arcs on F43's fresh-builder
alternative (F46), three "follow precedent" settlements (F47), two sub-phase
splits or folds put to the PI, and one Opus-for-prose rung change; 4
escalations; 4 kills or auto-backgrounds, all recovered (rescue §3, F6); 3
tool defects or gaps (the MCP's `lean_local_search`, `phasenote.py`'s
`NEXT_RE`, F48's two missing gates). Every recurring class has a Finding below
or a rule already in a manual.

**`40-docs`, PROSE rounds 1–5, RECONCILE rounds 1–3 and Phase 41a rows,
2026-10-05 → 10-24: 20 pruned at the 41a grooming (2026-10-24); the
full rows are in git history at `3a627b3d`.** The multi-commit trial's two arc
rows followed when the PI dropped the trial (F53). Profile, by the exception
column's own wording (a row can match several classes, and the counts are
approximate): 7 hygiene-rule readings the coordinator accepted (F51); 9
gate-invisible defects caught in verification, by a later dispatch or at a
close: two compressions that paraphrased the PI's words (F50), two close
summaries that contradicted the round's own record and item 5b's docstrings
(F44), a deleted name surviving in brace and suffix forms (F52), a notation
clash, an anchor check that read only the grep hit line, and a `\uses` edge
kept after it lost its Lean backing; 3 coordinator artifacts, refuted by the
dispatch they primed or by the coordinator's own read (F19; the third was F50
again: a compression prompt that did not carry the rule); 1 kill resumed
(rescue §3); 1 gate-mechanics row under memory pressure (F49); 1 stale trailer
pin (`phase-builder-sonnet.md`, fixed at `022dd016`).

**Phase 41b–41e rows, 2026-10-24 → 10-29: 16 pruned at 41e's close
(2026-10-29); the full rows are in git history at `24d631b5`.** Profile, by
the exception column's own wording (a row can match several classes): 6
gate-invisible defects in 5 rows, caught in verification. Five were caught by
reading new prose against the definitions, the chapter or the source (F44):
process text in two Lean docstrings, a degenerate-case count with its
direction reversed (`F-332`), a qualifier deleted from a sentence naming two
results, a blocking witness misnamed and a criterion credited to its special
case. The sixth, a new node's missing `\uses` edges with pins left behind by
a move-up, was caught by `blueprint-deps.py --label`, not `verify.sh`. The
other rows: 3 coordinator artifacts refuted by the dispatch they primed (F19):
a prediction read off call sites without opening the callers' binders, a
consumer list from `grep -w` that counted docstring mentions as uses, and a
claim that an edit backs an edge, made without the parent's report; 2 pins
refuted, one by the pre-dispatch derivation guard (a dropped `hSimple`, false
at the double edge) and one at build (a route through corollaries downstream
of the target node, a `\uses` cycle); 2 partial gate attestations (F54); 1
faithfulness defect the PI's question caught (a node checked against KT, not
only its pin); 1 import edge no build checks (a lemma whose imports put three
files upstream of the chain; later prompts asked each builder to name any new
upstream import); 1 coordinator gate-chaining defect (F55); and 1
resume-and-land (F43) that ended at the F46 threshold, clean.

**Phase 42b (PD-STATE) rows, 2026-10-30: 3 pruned at 42b's close
(2026-10-30); the full rows are in git history at `65f4f9e9`.** Over 13 build
commits, none BLOCKED, escalated or killed. The three: 1 pin the open had
planned, refuted before dispatch by the coordinator's slot-trace against the
consumer's definition body (`HasCoplanarPanelRealization` asks a nonzero hinge
at every label, so the point-configuration lemma's part (1) could not sit on
`ofNormals`; the prompt named the trap and the build landed
`toPatchedBodyHinge` clean); 1 gate-invisible prose defect caught on the
full-diff read, a note calling a case "a one-line corollary" that its
builder's own return said was not (F44); 1 gate build wrapped in a shell
`timeout`, disclosed, harmless (F6 family).

**Phase 42c (PD-STABLE) rows, 2026-10-30: 2 pruned at 42c's close
(2026-10-30); the full rows are in git history at `e455db5a`.** None BLOCKED,
escalated or killed. The two: 1 gate-invisible defect the coordinator's own
prompt seeded, a docstring told to cite "as the chapter does" a result the
chapter does not cite, which the builder filled with a real but unrelated
Katoh–Tanigawa title (caught on the full-diff docstring read, F44; the
lesson is F19's), with 1 gate build in a shell `timeout`, disclosed, harmless
(F6 family); and 1 builder that committed twice with a stale message from a
shared temp file and reported a concurrent session as the cause, squashed by
the coordinator before the push (rescue §1; F56), the same diff read catching
an off-by-one in a range.

**Phase 42f–42m and CLEANUP-42 round 1 rows, 2026-10-30 → 11-05: 24
pruned at the CLEANUP-42 grooming (2026-11-05); the full rows are in git
history at `b27e447a`.** Over 76 dispatches (42f 5, 42g 6, 42h 8, 42i 8,
42j 6, 42k 6, 42l 7, 42m 14, round 1 16), none BLOCKED, escalated or
killed. 42a, 42d, 42e and CLEANUP-42 rounds 2 and 4 wrote no rows; round
4's close corrected two slips in earlier tasks' work-log lines
(`b26ba0f5`), unlogged. Profile, by the rows' own wording (a row can match
several classes): 6 question or option texts put to the PI that carried an
unchecked claim (F57): a hand-off claim checked by type only, a line count
taken as the `wc -l` of two whole files, a list copied from the design doc
that missed a case, two overclaims of what a proof uses, and an option
sentence false as read; five were caught by a later dispatch (an open's
consistency read, a recon, a build), one at the cost of a build (42i,
refuted in Lean), and one (42f) only by the close's re-read, after the open
had transcribed it into the chapter; 4 gate-invisible defects caught on a
read (F44): a dropped copyright header (a comment-stripped diff of the
landed file against its spike), a docstring's "a linear map" over any
function, an overstated 42d overview sentence, a dropped section header; 3
coordinator hypotheses marked as such and checked by the dispatch (F14,
F41): one held, two of five API claims were false, and an absence claim
from a regex `grep` with `\b` was false; 3 readings of the line between a
route departure, a carrier encoding and a statement departure (F58); 2
claims about the landed tree taken from a spike: axioms quoted from the
spike's run (F45), and a spike `lake lean`-clean against its own imports
whose name clashed in a file outside them, caught only by the
whole-project build; 2 gate-mechanics rows (F6 family): a `lake env lean`
check (`TACTICS-QUIRKS.md` §55) and a stdin-reading `cat` that the harness
backgrounded; 1 hand-off whose line ranges left out a declaration, caught
before dispatch; and round 1's three: a task number written into a surface
its slices could not edit, made a pointer (F17), a forward-weighting slide
over a long uniform-slice round, and a criterion read two ways across recon
slices until the prompt pinned it (F51). The build estimates missed both
ways (4–7 for 3, 4–8 for 3, 4–7 for 8). Tool: two rows (42g, 42h) record
that `phasenote.py --surfaces` resolves no ROADMAP row for a sub-lettered
log, as at 42f (F59).

**HOMES (the cleanup round after CLEANUP-42) rows, 2026-11-05: 4, written
at the close.** None BLOCKED or killed, no escalation, no `NEEDS_PI`. There
were fifteen builder dispatches for tasks 5–19, one corrective resume (task
8) and one resume to stop a stray build (task 14). Tasks 10, 11, 17 and the
close ran at Opus where the checklist said Sonnet: the fragility-zone floor
for 10 and 11, an extracted general lemma under a heartbeat budget for 17.
(1) Three builders hand-wrote the work log's FRICTION tally wrong (39 for
38; 34 for 36, where task 7 retagged two entries' Status lines but not the
headings the tally counts; 25 for 24). The coordinator's `grep -c '^###
\[<tag>\]'` recount caught each one, and the next prompt's hygiene block
fixed it. A count a status surface carries is recounted by its defining
grep, never derived from deltas; from task 14 the prompt named the grep.
(2) Task 8's sweep (`bb4c09d6`) filed `Grade/LiftCases.lean`'s five
two-step bridges, which go through the field-form siblings
`linearIndepOn_pair_iff` and `LinearIndependent.pair_iff'`, as scalar-form
uses. The coordinator read every kept site and caught it, and a resume of
the same agent fixed all five (`a654dd56`). The return also skipped G3 and
G5, so the coordinator ran `#print axioms` on all 21 main results. (3) In
task 14 (`0e2da1be`), an early `lake build` called without the Bash
`timeout` parameter auto-backgrounded and ran under the builder's
foreground gates (F6). The return came back as "waiting on its own
background work"; a resume stopped the build (TaskStop), and the
coordinator re-ran the whole-tree build clean. (4) The re-proofs of tasks
9, 11, 13 and 16, in a round that writes no TeX, left the blueprint's
`\uses` graph behind the Lean: four missing edges, one of which would close
a cycle, and one newly unbacked `def:join` edge. No gate compares Lean
reach with `\uses`. The coordinator caught it by diffing `python3
scripts/blueprint-deps.py` against the round's pre-open cache
(`.lake/blueprint-deps/`, keyed by content; a cached run can be replayed by
overriding `run_lean`). At the close the PI chose to defer all five. A
round that replaces pinned proofs runs that diff at each such task, even
when it writes no TeX.

**ARREARS (the cleanup round after HOMES) rows, 2026-11-06, tasks 4–13
(one coordinator session; the close adds the rest): 3.** Ten dispatches,
none BLOCKED, no escalation, no `NEEDS_PI`. (1) Task 6's moved-name sweep
(`7dc78901`) kept `Induction/SparseDeficiency.lean`'s docstring placing
`deficiencyMerged_le_deficiency` and `partitionDef_map` in
`Molecular/Deficiency.lean`; both had moved to `Deficiency/Cut.lean`. The
coordinator caught it by resolving each declaration named beside a
remaining file mention to its current file (a file-name grep alone passes
it). Task 7's prompt fixed it in a hygiene block. Task 8's sweep
(`0f6d16a8`) carried the same shape: a repointed `Motive.lean` docstring
still placed `finrank_toDualPerp_single_eq` (in `Pencil/Statement.lean`)
beside the moved pair lemma; task 9 fixed it. (2) Coordinator-artifact
defects (F19): task 9's scope-pin said each new file's line goes "beside
PanelLayer's" in the root, which lists only a selection of modules and has
no such line; the builder caught it and recorded it. Task 12's prompt
marked as a hypothesis the open's claim that `RecordsLinks.map` needs only
mathlib's `Graph`; it was false (the tree's `Graph.map` is the `Matroid`
package's, and mathlib's `Graph/Maps.lean` cannot be imported beside it),
so the lemma went to `Operations.lean` and a FRICTION idiom records it.
(3) Task 4's builder ran a stray `git stash` and popped it at once; the
content was unchanged and it re-ran every gate. The coordinator confirmed
from `git stash list` that only the older stash remained.

**ARREARS rows, 2026-11-06, the candidates and tasks 17–19 (a second
coordinator session): 3.** Three dispatches and one resume (opus, sonnet, an opus recon
resumed to land), none BLOCKED, no escalation. (1) The open's count of
total-form link binders was 24 (`notes/Phase42-arrears.md`, carried into
*Candidates for the PI*); a recount at the open's sha and at HEAD found 5.
The coordinator caught it while re-checking the candidates before putting
them to the PI (F57), and the PI was asked with 5. (2) The candidate's
premise, that weakening the total form only generalizes, rode from the
open to the PI's "take it" unchecked against the proofs. The PI chose a
recon first; it refuted 4 of the 5 with kernel-checked counterexamples (a
label off `E(G)` gives rows outside the row space), and the PI then chose
a further hypothesis `hs` and a repin. A candidate that weakens a
hypothesis is a recon question before it is a PI question. (3) Task 18
(sonnet) found the coordinator's route hypothesis false (the implicit
records are not inferred once `hagree` goes) and made them explicit; it
left its checklist line uncut, which task 19 fixed. Task 19's landing,
resumed from the recon (F43, 345k tokens), amended a ROADMAP summary
phrase beyond its brief; accurate, kept.

**PENCIL-NATURAL (Phase 43) rows, 2026-11-08 (43b, 43c and 43d): 5 pruned at the phase close
(2026-11-08); the full rows are in git history at `0f7dad8a`.** Every dispatch ran at Opus (the
PI's word), none BLOCKED, escalated or killed; 43a wrote no row. The lessons, all promoted: (1) a
docs commit (43b's open, a recon design pass) joined two gates with `&&` inside its `if`; both
were green run singly, and later prompts say one gate per `if`, nested (F55). (2) A prose defect no
gate reads (F44): 43b slice 1 dropped `lem:pencil-d-lift-ear`'s deficiency clause from a remark;
the coordinator's prose read caught it, and the coordinator's own fix, reasoned from the prose
(`m = d − 3` heights), was false too, as `EarLiftCondition` quantifies over the whole lift space of
`G − x`; slice 4's builder read the definition body and removed both. A coordinator fix to a
mathematical sentence is a coordinator artifact: read the definition body (F19, *Docstrings are not
evidence*). (3) A re-pin's two route claims (43c item 4, `bd63d237`), corrected from the bodies by
slice B's builder: a pin's route claim is a hypothesis until the body is read (F19). (4) A PI option
text (43d, after slice 2) with three unchecked details (a slice number, a `pencil-d.tex` citation
that did not exist, "no Lean"), caught by slice 3's builder and recorded beside the PI's entry
(F57).

**PENCIL-READ (Phase 45a) rows, 2026-11-15.** (1) S1's deletion (`a430cde9`, Sonnet): comparing a
committed spike before and after, the builder ran `git stash drop` on a stash that was the user's,
then restored it from a dangling commit, guessing between two candidates; the coordinator diffed
the two and they were identical. A builder that needs a before/after comparison uses a worktree or
`git show <sha>:path`, never the stash. (2) Slice 2 (`7957f59f`, Mythos): the hand-off asked for
the three chapters read whole, about 13,000 source lines, and one dispatch read about a third; the
builder said so and marked the outline's entries *unchecked*, and a read-only Opus recon then
checked them (two wrong, three imprecise). A "read N whole, then design" slice of that size is two
dispatches from the start: a reader that banks notes, then the writer. (3) Slices 3–6
(`22fd3011` to `e92a3022`, eight Opus writing dispatches, all gates green): the coordinator's read
of each section against its source nodes found six defects no gate reads (F44). Three were a cited
node that did not state the sentence (over the reals, or another form); three were a source
hypothesis dropped in restating (admissible pictures need every body of degree at least two; the
theta example is over the rationals; contraction is of a subgraph, not a set). One more was a
hypothesis used silently. The cold read of sections 1–4 found a universal made from an example,
which the coordinator's read had passed. From slice 5 on the prompt carried one line, "carry each
source statement's hypotheses over; do not turn an example into a universal", and the two later
reads found one defect. For prose restating formalized nodes, the check that pays is statement
against node, hypothesis by hypothesis; the by-hand arguments all held.

**PENCIL-READ (Phase 45a) rows, 2026-11-16.** (4) Slice 7's first commit (`5c72e409`, Opus): the
new section said the reduction plays the role of the induction of KT Theorem 4.9, carried from the
road map. The coordinator's check was that each citation's locator already stood elsewhere in the
blueprint, which passes an inherited error; a closing cold reader asked which induction was meant,
and the builder of `51233a9f` read the PDF: Theorem 4.9 is the sequence of graphs, the case
induction is the proof of Theorem 5.5. "Already in the blueprint" confirms a locator, not the
sentence around it. (5) The two closing cold reads, one Opus and one Mythos, independently named
the same one step as not reconstructible (the chain with two interior bodies, `close.md` M1): the
sketch had dropped the source's argument, and the source and its Lean statement had no gap.

**GROUNDWORK (Phase 45b) row, 2026-11-18.** (1) Slices 1a–1c (`e25084f0`, `376ef4f6`,
`262027eb`, Sonnet renames, all gates green and each a pure substitution by the coordinator's
whitespace-free comparison): the coordinator's scope-pin said the live reference docs follow the
rename, and the substitution duly rewrote eleven mentions of since-deleted declarations in
`notes/FRICTION.md`, `TACTICS-QUIRKS.md`, `TACTICS-GOLF.md`, `DESIGN.md` and `ROADMAP.md` under
names they never had, which `git log -S` cannot find. The 1c builder flagged it; the coordinator
checked every renamed mention in the docs against the declaration heads (ten names with no
declaration, all deleted, all from 1c's stems) and restored them. A rename's scope-pin for prose is
"mentions of declarations that exist at HEAD", and the check is each renamed name against the
declaration heads, not the absence of the old stem (F19, F45).

**MERGE (Phase 45c) row, 2026-11-18.** (1) The open (`04d19d9d`, Mythos) listed two docstring
mentions for item 1's deleted theorem where the tree had eight live references; the coordinator's
tree-wide grep before the dispatch caught it and the builder got the list. An open's "mentions"
list is a sample: every deletion and derivation prompt since carries the grep as a `hygiene` block
(F45). (2) Item 1 (`526815d1`, Sonnet): the deletion orphaned `pathVertex_shift` and left its
docstring naming a use it no longer had; the full-diff read caught it, and `c9a72930` deleted it.
Later prompts ask for the converse check (what the deletion leaves with no caller and no pin).
(3) Item 6 (`18a23469`, Sonnet, all gates green): rule B2's cut of a section lead-in took the
displayed count `(⋆)` with it, which another section, another chapter and a Lean header cite by
symbol; no gate sees a cited display. The full-diff read and a grep for the symbol caught it; the
coordinator restored the display. A cut paragraph is grepped for what it defines, not only for
its labels.
(4) Item 5 (`ce53382a`, Sonnet) ran a module build and the blueprint checks where the note asks
a full build and `lake lint` on every item; the coordinator's re-run was green, and later prompts
list the gates by name. The same builder corrected the open's wording for the `d = 3` sentence
(the witness gives `κ ≤ 3`; the open had written a bound in the wrong direction) and said so in
its return. The phase: seventeen items, fifteen dispatches (two Mythos, one Opus, twelve Sonnet),
no BLOCKED return, no escalation, two coordinator follow-ups (`c9a72930`, `5a48efa2`), and item
16 done by the coordinator.

**RESTRUCTURE (Phase 45d) row, 2026-11-24.** Item 14 (a) (`19df4f14`, Sonnet, dispatched by hand
with no `/coordinate-phase` loop, on a compiled coordinator spike): the new node used "closed
neighbourhood" with no `\uses` edge to the definition, and sat before it in the chapter.
`scripts/blueprint-deps.py`, a per-slice gate of the note that the builder neither ran nor named,
shows the edge (missing edges 28 to 29); the coordinator's re-run caught it, and the follow-up
commit moved the node and added the edge. The placement was the item's, and the prompt repeated
it unchecked (F19). The prompt asked that each gate run be named and did not list the gates, as
at MERGE's (4): the next prompt listed them, and item 14 (b) (`be77689a`, Sonnet) ran them all
green. Its remark shortened a route line into a witness that is none (`K_4`, where single
bodies give `-3` and do not attain `def_2 = 0`) and dropped the item's tie to molecular
frameworks; the full read of the prose caught both, and the coordinator's follow-up restored them.

**RESTRUCTURE (Phase 45d) row, 2026-12-03.** (1) S18 (`d839635b`, Sonnet) built its four modules
and skipped the full build and `lake lint`, "since no statement changed", and said so; the
coordinator's re-run was green. The session's first prompt had not listed the gates by name
(MERGE's (4) again); the later ones did, and each ran them all.
(2) Item 18 (`68df1962`, Sonnet, every gate green): the template set a labelled item's label in an
inline box before the item's block paragraph, so the label takes a line of its own. No gate reads
layout, and no browser renders on the agents' machine (headless Chromium crashes, Quick Look is
blocked); the coordinator's read of the generated HTML against the theme's CSS caught it. The
corrective (`cd31697e`) was a continuation of the same Sonnet agent with the three rules pinned,
not one rung up: no rung can render here. The layout is still unseen, and the note's *Blockers*
asks the PI's eye. The same return quoted the wrong list as evidence (a definition's (i) to (iii)
for the theorem's (a) to (c)); the coordinator's rebuild read the right one. A quote offered as
evidence is checked against the source lines it names.
(3) Item 19 (`c7278607`, Sonnet): the item's condition was "no commit if it does not shorten
them", the calls. The coordinator's prompt added "(count the file's lines before and after)", and
the builder closed the item as not adopted on that count (the calls 13 lines to 11, the file
longer by eight) and reported both figures. The proxy was the coordinator's, unchecked against
the item (F19); the verdict is left as landed and put to the PI in the note's *Blockers*.
(4) Item 5 (Mythos, no commit): killed by the 5-hour usage limit about an hour in, before it
wrote a file; the tree was clean at `5fddd03e`. When that limit reset the weekly limit stood at
99% with over four hours to its own reset, so the coordinator did not resume at once (the
playbook's wait case: a far reset and a limit that would cut the dispatch) and set a one-shot
wake-up for after the weekly reset, to resume the same agent (rescue §3).
The resume landed `db7746ce` in one pass, with every gate green (610k tokens over both halves).
(5) Item 5 is the map's first Mythos build. What no gate saw, each caught by a read-only Opus
audit of the 17 statements against their pins, which the coordinator commissioned beside item
11's reads because 15 statements were rewritten: a pin lost in a merge and missing from the
commit's own account (`exists_extensor_two_pencils`, with callers), a formalization note ending
in a false sentence, and one statement stronger than its pin ("infinitesimally rigid" for rigid
on `V(G)`). Sixteen of seventeen statements were faithful. The second reader, given the PI's six
rounds, found 20 breaks of their rules; the Mythos fix pass (`3f496ad4`) fixed or recorded each.
A merge slice's prompt now asks that the pinned names be compared before and after.
(6) The coordinator's briefs gave both cold readers one scratch folder, and one deleted a script
of the same name as the other's; no report was affected. A reader gets a folder of its own.

**RESTRUCTURE (Phase 45d) row, 2026-12-08.** (1) Item 27 (`7cc21948`, Sonnet, every gate green):
the restated node's lead-in said the case `j = 2` "is the one used in this subsection", where no
node of `meet.tex` uses the lemma, and its proof ended "The Lean pins the case `j = 2` as well"
(principle D: the pin already links). The full-diff read and a grep of the label's `\uses`
caught both. The return said ROADMAP's §45 was left unedited, with "none yet written" standing
in it. The coordinator's follow-up, the next commit, fixed the three. A sentence a builder adds
to account for a second pin is a claim about the tree, and is checked as one.
(2) Item 28 (`7b020e83`, Mythos, every gate green; the full read found nothing to correct): a
`git stash` and `git stash pop` "slipped into" one of the builder's commands, and the return
said so. The user's stash of 2026-11-15 is intact (`git stash list`, one entry, as before), and
the builder re-ran `verify.sh` after the timestamps changed. The stash is the user's (the 45a
row, (1)); a prompt for a chapter rewrite now says so in one line. The same builder corrected a
reader's sentence that the PI had accepted with the rest of P8 (false of two bodies joined by
one edge) and reported it; its note at step (4) is eight sentences against the "one or two" of
7.2's recommendation, which the coordinator recorded for the PI's read.
(3) Item 26 (`535f9f0c`, Mythos, every gate green): the coordinator's prompt named the new
node's pin without its namespace, from a grep of the bare `theorem` line, and did not say that
the name was already pinned on another node, whose docstring holds it there (`lint.sh` check
9); the builder found both and left three debts under item 22. A pin named in a prompt is
given in full and grepped in `blueprint/src` first (F19). The PI's entry has 20 uses of a term
where the tree had 29 (F57); the entry stands, and the merge file has both. The coordinator
stopped at the PI's word before the full read: the note's *Hand-off* says what was checked.
(4) Item 23 (`ce744df0`, Sonnet, gates green on re-run) ran beside the read-only Opus audit of
item 26's chapter: a deviation from one dispatch at a time, advised in the hand-off and approved
by the PI. The audit was barred from `lake` and the lean-lsp tools and read `Statement.lean`
through `git show`; nothing interfered. The prompt gave the declaration as lines 498 to 507 (it
ends at 508; F19), and the builder's note said "498 to 508, up 11 lines" where the diff removes
twelve, and left one cited line unmoved. The full-diff read caught both; the coordinator's next
commit fixed them.
(5) The audit (`notes/pencil-read/realizations-lean-audit-2.md`): the harness refused the reader
a report file, so the report came in the return message and the coordinator banked it; a
read-only reader's prompt asks for the report in the message. Every pinned statement is
faithful. What no gate saw is three sentences of prose, one of them ("No step of the inductions
uses it") in the chapter since item 5, past the first audit, and quoted with approval by the
second cold reader. The coordinator
checked the three in the source and compiled the two witnesses before acting on them.
(6) Item 31 (`8b6d1541`, Opus, on a Sonnet-mapped text slice: the day's Sonnet text slice had
needed a corrective, and the PI reads this chapter next; every sentence read, nothing to
correct) reworded the work log's "next concrete step" as "Next, two things at once", and
`notes/phasenote.py 45d --next` then found no next-task sentence. The coordinator did not run it
at that return; it ran it at item 22's (`92d66d32`, Opus, gates green on re-run) and restored the
sentence in the next commit. `--next` is run at every return, with the gates.
(7) The PI's read (item 30) found what no gate and no reader had reported: the two openings had
grown from 47 and 85 source lines to 101 and 205, each stop's rule having been met by sentences
added to the opening, some of them about the text. One, the PI's example, was lengthened this
session by item 31 at the audit's fix 8, which the coordinator passed with the rest. A proposed
sentence is read for what it adds to the reader's load as well as for its truth; the rule is
now AUTHORING principle F, *The opening, and where the rest goes*, on trial (item 32).
(8) Item 22's builder edited a docstring in a file the scope-pin did not name
(`Pencil/Statement.lean`), as the moved pin required, and said so; accepted. Item 25's builder
(`63a592c8`, Opus, gates green on re-run) measured the PI's test four ways with a script it left
in `scratch/`; the coordinator banked it (`notes/pencil-read/item25-measure.py`). A trial's
prompt says that the measuring script is committed.
(9) Item 32 (b) (`e8fd62be`, Mythos, gates green on re-run; the full read found nothing to
correct): the coordinator's scope-pin said that the overview's preliminaries define `d_G(P)`.
They use it, and its definition is in the overview's first subsection. The pin asked that its
claims be checked; the builder did, and wrote the correction where the next builders read (F19).
(10) Item 24 (`0300b2b8`, Opus, gates green on re-run): the prompt allowed a changed hypothesis
if the derivation needed one. The builder changed it by its own call (the normal of `u`
nonzero, as the node has it), though a route that kept the statement compiled (the
coordinator's hypothesis, tried: 15 lines against 10), and said so in the return, the commit
and the note; accepted, and told to the PI at the return. A trial's prompt says who decides a
change of statement that the derivation does not force.
(11) Item 29 (`0ee234f4`, Mythos; build, both linters and the blueprint gates green on re-run):
the outcome turns on the work log's reading of the PI's test (a project lemma goes to its
definition's file, uncounted): 31 lines against 53 without the lemma on `crossingEdges`, 60
with it. The builder landed by the reading, as the prompt said, and put the question in
*Blockers*; the coordinator stopped for the PI. What a test counts is asked of the PI before
the trial runs (F57). Two of the builder's calls ran past 180 s and were backgrounded despite
the `timeout` parameter (F6); it waited for each. It ran `git stash` to run a script on the
parent's tree: the user's stash is intact (one entry, as before), and the prompt lacked the
line that (2) promised.

**RESTRUCTURE (Phase 45d) row, 2026-12-18.** (1) Item 32 (d) (`1d172f4d`, Mythos, every gate
green on re-run, `envdiff.py` two environments as claimed; 475k tokens, 128 calls, 33 min): the
scope-pin's two marked hypotheses were each checked. One held (the reduction chapter's recall
needs no edit); the other the builder declined (the subsection openers stay, as principle F
asks), each a recorded builder's call. The full read corrected nothing. Two things it saw are
put to the PI: "the first form" at source line 738 has no gloss, and the extensor `C_e` "can be zero"
(older text).

**RESTRUCTURE (Phase 45d) row, 2026-12-19.** A deviation, clean: one `phase-builder-mythos` was
resumed with its context for four returns (item 6's outline, drafted outside the tree and
reviewed before it landed, `0ecaa051`; group 1 in two commits, `6c2719bd`, `2c8cd0d3`), from a
main session, while the coordinator wrote item 36 in the tree. Every gate was green on re-run,
and the review before landing changed five of its calls. About a third of a 5-hour window for
the outline, and as much for group 1. It declined a third group on its own estimate of its
context.

**RESTRUCTURE (Phase 45d) row, 2026-12-20.** Item 6's group 4 (`7909932e`, `255585e7`; one
`phase-builder-mythos`, resumed once for the second commit; every gate green on re-run; 494k
tokens, 77 calls and 28 min, then 212k more, 48 calls and 24 min). A point no gate sees, caught
at the first commit by reading each statement against its pin's signature: a restated lemma
said that two spaces are equal where its pin states that they have one dimension, with the
difference in a source comment alone. The builder had listed it as a call. The corrective, a
formalization note, rode the second commit, which needed no other. A prompt for a restating
slice says that a statement stronger than its pin takes a note the reader sees.

**RESTRUCTURE (Phase 45d) row, 2026-12-21.** Item 6's group 6 (`d8d331fb`; one
`phase-builder-mythos`; 530k tokens, 110 calls, 31 min) returned BLOCKED on the environment, the
commit whole but uncommitted: the blueprint venv's Python 3.13 was uninstalled, so `verify.sh`
exited 126. It ran the gate's steps by hand and did not repair the venv. The PI chose a rebuild;
the coordinator rebuilt it on 3.14 at the old versions (`4c51e2b1`), re-ran every gate green, and
committed the builder's tree with its drafted message, the gates paragraph amended.

## Findings

(Distill recurring lessons here — one entry per lesson, rows cite it.
At phase close, promote stable entries into the coordinator command's
*Dispatch playbook* / CLAUDE.md and prune.)

**Phase-39 close grooming (2026-09-25).** The phase's 150 rows are pruned to
git history (profile under *Log*). Findings whose rule now lives in a manual
are stubbed below with the pointer, the F2–F4 shape: F5–F15, F17–F21, F26–F28,
F30, F39, F41, F42 — seven of them (F8, F9, F12, F14, F19, F41, F42) promoted
into the `/coordinate-phase` *Dispatch playbook* at this close. Kept in full:
F1 (a conditional promotion), F40 (an open tooling item, `check-roadmap-
cells.py`), and the research-arc findings F16, F22–F25, F29, F31–F38, whose
promotion target is `HARNESS.md`, which changes only in `/harness-review`
(due).

**Phase-40 grooming (2026-10-05, `40-docs` task 15).** The phase's and its
cleanup rounds' 48 rows are pruned to git history (profile under *Log*). New
findings: F44–F48. Promoted now: F44 and F45 into the playbook (*Verification
tiers*, the docs-only P calibration, the `hygiene` block), F45 also into
`CLEANUP.md` §D, F46 into step 3 *Resume and land*, and F1 into
`notes/CLAUDE.md`. Kept open: F47 (it would change when the PI is asked) and
F48 (two missing gates), both in `notes/Phase40-docs.md`'s close report to the
PI, and F40.

**41a grooming (2026-10-24, after the 41a close).** 37 rows are pruned to git
history (profiles under *Log*): the 17 of Phases 29–34, which closed
ungroomed, and RECONCILE's and 41a's 20. The trial's two arc rows followed
when the PI dropped it (F53). New findings: F50–F52. Promoted now: F50 into
`notes/CLAUDE.md` *Phase notes* and the playbook's shaping paragraph, F51
into the shaping paragraph, F52 into the `hygiene` block and
`CombinatorialRigidity/CLAUDE.md`'s deletion gate, and F44's close-summary
recurrence into *Verification tiers*.

**42b grooming (2026-10-30, at the 42b close).** Its 3 rows are pruned to git
history (profile under *Log*). No new finding: two rows are F44 and the F6
family again, both promoted. The third's lesson, that a phase open's planned
pins are hypotheses until a consumer's definition body is read, is already the
playbook's pre-dispatch derivation guard (derive the leaf's statement against
the definition body; a chapter open's own statements count as transcriptions)
and root `CLAUDE.md` *Docstrings are not evidence*; the guard fired as written,
before any Lean consumed the pin, so nothing is promoted.

**42c grooming (2026-10-30, at the 42c close).** Its 2 rows are pruned to git
history (profile under *Log*). New finding: F56, kept open, since its fix is
the builder core's commit bullet, a harness change (`HARNESS.md`): it is a
candidate for the next `/harness-review` (`notes/harness/incidents.md`,
2026-10-30). The other row is F19 and F44 again, both promoted, and the F6
family.

**CLEANUP-42 grooming (2026-11-05, after CLEANUP-42's close).** The 24
rows of 42f–42m and CLEANUP-42 round 1, which closed ungroomed, are pruned
to git history (profile under *Log*). New findings: F57–F59. Promoted now:
F57 into *Verification tiers* (the coordinator's own artifacts include the
questions and option texts it puts to the PI), with F59's gap named at the
`--surfaces` pointer there. Kept: F58, not promoted (the proof-route ledger
it reads closed with CLEANUP-42), and F59, open (a tool item). The other
rows are F14, F17, F41, F44, F45, F51 and the F6 family again, all
promoted. F56 stays open.

**Phase-43 close grooming (2026-11-08, at Phase 43's close).** Its 5 rows (43b 3, 43c 1, 43d 1)
are pruned to git history (profile under *Log*). No new finding: the rows are F19, F44, F55 and
F57 again, all promoted. The one lesson in another register, that a coordinator's fix to a
mathematical sentence reads the definition body, is F19's tier for the coordinator's own artifacts
with root `CLAUDE.md` *Docstrings are not evidence*; nothing is promoted.

- **F1 — re-derive inventories at build time.** Promoted to
  `notes/CLAUDE.md` *One canonical home* (count again in the compressing
  commit) at `40-docs` task 15, 2026-10-05: the third `*-design.md`
  compression (`40-docs` tasks 8–9) re-derived its anchor inventory per commit
  as mandated, found the open's figures close and repointed nothing. Pruned
  (the Phase-29 undercount is in git history).
- **F2 — pinned exemplar = the prose S=1.** Promoted to the playbook
  (*Raising S* + the shaping-block list) 2026-07-09; pruned at the
  Phase-34 close (details in git history).
- **F3 — verification-mandate cost signature.** Promoted to the
  playbook (the cost-outlier bullet's benign-shape carve-out)
  2026-07-09; pruned at the Phase-34 close (details in git history).
- **F4 — continuation dispatch (same-arc resume).** Promoted to the
  playbook (step-3 *Continuation dispatch* note) 2026-07-10; pruned at
  the Phase-34 close (details in git history).
- **F5 — SendMessage-resume runs at the session model, not the dispatched
  rung.** Promoted: the command's *Pick the rung* (typed variants; resumes
  rung-stable) and steps 2/5, `notes/coordinate-phase-rescue.md` §3,
  `HARNESS.md` *Reproducibility*. Pruned at the Phase-39 close (the
  controlled-probe matrix is in git history at `e316891f`).
- **F6 — harness auto-backgrounding strands gate runs.** Promoted: both agent
  cores (foreground gates with the Bash `timeout` parameter; no
  `run_in_background`/Monitor; no shell `timeout` or pipe), rescue §2, the
  command's step-3 reminder line, `HARNESS.md` *Reproducibility*. Pruned at
  the Phase-39 close (instances in git history).
- **F7 — the internals tactic-golf phase runs clean at low rungs (Phase 36
  AUTOMATE).** Promoted: the tactic lessons to `TACTICS-GOLF.md` §7; the
  AUTOMATE-Z template ran as Phase 37. Pruned at the Phase-39 close.
- **F8 — a chart/WF-style predicate's conjuncts are unverified until something
  INSTANTIATES them (Phase 39 W5).** Promoted to the command's step-4
  satisfiability bullet (a new conditioning / well-formedness predicate is
  unverified until something instantiates it at the common graph shapes) at
  the Phase-39 close; pruned (details in git history).
- **F9 — a design pass's per-arm obligation verdicts ("free", "vacuous",
  "mirrors landed X") are unverified until a builder confronts them; prompt
  the confrontation explicitly (Phase 39 W5).** Promoted to the playbook
  (*Rate the task*: an arm re-derivation against a conditioned motive is P ≥
  2; the derivation guard's re-derive-and-return-the-refutation line) at the
  Phase-39 close; pruned.
- **F10 — diff a design PIN against the phase's OWN recorded Blockers at
  pin/dispatch time (Phase 39 W5-L6 habitat arc).** Promoted to the command's
  step-2 derivation guard (its third face: a design PIN vs the phase's
  recorded *Blockers*). Pruned at the Phase-39 close.
- **F11 — in an informal-research arc, the corrective mechanism is the NEXT
  pass, not coordinator scrutiny (Phase 39 kernel-(K) arc).** Promoted to
  `RESEARCH-ARC.md` §4 (*A driver per headline sentence*). Pruned at the
  Phase-39 close (the incident record is in git history).
- **F12 — when a return flags a stale claim in a named cell, grep the whole
  file: the same claim usually also sits in the body prose that the cell
  summarizes (Phase 39 fan-out landing).** Promoted to `RESEARCH-ARC.md` §6
  and, at the Phase-39 close, to the playbook's `hygiene` shaping block (every
  file kind, Lean docstrings included; a summary's correction is presumptively
  a body paragraph's too). Pruned.
- **F13 — a guard is not verified by existing; a sampler defect that *implies*
  the measured quantity is invisible to every downstream check (Phase 39,
  2026-08-06).** Promoted to `HARNESS.md` *Evidence* (blind axes; a guard
  needs its own adversarial test). Pruned at the Phase-39 close.
- **F14 — coordinator premises are as unverified as a subagent's, and the
  cheap check is measurement (Phase 39, 2026-08-06).** Promoted to the
  playbook's shaping-block paragraph (mark a coordinator hypothesis as a
  hypothesis; a truncated search is *at least N*, not an enumeration) at the
  Phase-39 close; pruned.
- **F15 — the 600 s foreground ceiling has no carve-out in the foreground-
  gates mandate, and a subagent's background job dies with its turn (Phase 39,
  2026-08-06).** Promoted to `HARNESS.md` *Reproducibility* and
  `notes/scripts/README.md` (start the over-ceiling invocation first; collect
  it before the turn ends). Pruned at the Phase-39 close.
- **F16 — a present check is not a guard: test whether it CAN fire (Phase
  39, 2026-08-06).** Auditing the `meet_line` call sites, a neighbouring
  `rank([hat(M0), hat(M0+Md), hat(pt b)]) == 2` assert was read as the guard
  covering an unguarded call — but at `Md = 0`, precisely the input in
  question, its second entry equals its first, so it passes **vacuously** and
  can never fire there. This is F13 one level down: F13 is a guard that fires
  on the wrong condition; this is a check that cannot fire at all on the
  input it appears to cover, and it was mistaken for a guard **inside the
  commit repairing the first instance**. The mechanical version of the check:
  substitute the degenerate value into the assert by hand and ask whether
  anything is still constrained. Corollary, and the reason this one was
  caught: a coordinator's site list is a starting point the builder
  re-derives, not a checklist it executes.
- **F17 — a document's own header is a status surface, and it is exactly what
  a section-scoped edit does not re-read (Phase 39, 2026-08-13…15).** Promoted
  to `CLAUDE.md` *Before each commit* (the note's `**Status:**` header is a
  surface), `notes/phasenote.py --surfaces`, `notes/check-phase-note.py` and
  `HARNESS.md`. Pruned at the Phase-39 close.

- **F18 — a parallel fan-out surfaces findings no single agent can see (Phase
  39, 2026-08-19).** Promoted to `RESEARCH-ARC.md` *Candidates* (budget a
  cross-return pass; choose directions in different sections). Pruned at the
  Phase-39 close.

- **F19 — coordinator-authored artifacts need the same verification tier as
  subagent returns (Phase 39, 2026-08-19).** Promoted to `RESEARCH-ARC.md`
  and, at the Phase-39 close, to the playbook's *Verification tiers* (the
  coordinator's own artifacts get the same tier; a coordinator commit runs the
  F17 sweep). Pruned.

- **F20 — label reservations prevent collisions, not duplication; two checks
  are missing (Phase 39, 2026-08-19).** Promoted to `RESEARCH-ARC.md`
  *Candidates* (the two missing duplication checks: against landed Lean,
  across concurrent siblings). Pruned at the Phase-39 close.

- **F21 — a mechanical cap catches overflow, not purposeless compliance (Phase
  39, 2026-08-19).** Promoted to `RESEARCH-ARC.md` §7 and `notes/check-gapmap-
  cells.py`'s docstring (a cap bounds growth, not purpose; recompute with a
  target; verify labels by a scripted set-diff). Pruned at the Phase-39 close.

- **F22 — a fan-out multiplies the coordinator's spec errors, and
  inherited clauses are the main vector (Phase 39, 2026-08-19).** Four of
  the eighth fan-out's five directions corrected a defective clause in
  their own spec — five clauses in all, and not one of them a
  mathematical mistake by the direction: every one was the coordinator
  asserting more than the source supported. **Three were inherited** —
  transcribed verbatim from a *landed* hand-off (AGLU's "is it
  fully-good?", BALB's "min-cost flow, hence polynomial", ZNEQ's
  "equivalently the Schubert non-jump") and therefore already
  twice-read, which is precisely why they survived a re-read. **Two were
  written at prep.** The lesson is not "read the hand-off harder": a
  landed hand-off clause carries the authority of a landed result and
  gets copied with it. The lesson is that **a hand-off's
  forward-looking clauses are conjectures, not results** — so a spec
  should quote them *as* the previous direction's recommendation rather
  than restate them as fact, letting the reader attack the clause
  instead of inheriting it. Pair this with the seventh fan-out's row
  (three coordinator premises refuted): across two waves **eight**
  coordinator premises have been refuted by the directions they primed,
  and **none** by a gate.

- **F23 — an unescaped pipe silently downgrades the gap-map cap gate,
  so a passing run proves nothing (Phase 39, 2026-08-19).**
  `check-gapmap-cells.py` falls back to capping columns 3+4 *combined*
  when a row's pipe count does not resolve to four columns — a
  deliberate, documented choice (it will not guess a split point). What
  is not documented is the consequence, which bit **twice in two
  landings**: writing `|W|`-style cardinality notation unescaped inside
  the row makes the gate pass on the *combined* cap while the status
  cell alone sits 31, then 121, words over its own. Escaping restored
  `split` parsing and exposed both overruns. **Check the parse mode, not
  just the exit code** — if a row parses as `combined`, its per-cell
  caps are not being enforced at all. Cheap standing fix for a
  successor: have the script *warn* when a row it was asked to check
  parses as `combined`.

- **F24 — a dispatch's criticism of coordinator work needs the same
  verification as its mathematics (Phase 39, 2026-08-19).** OSCHU
  returned a confident, specific, numbered claim that a sibling landing
  had skipped a mandated recompute. Checked against the commit it was
  wrong: the recompute had over-delivered (34 % off the pre-existing
  content), and the figure OSCHU quoted was the cell's *end* state after
  the sibling's own content went in. Two lessons, pointing opposite
  ways. **For the coordinator:** apply the reasoning-scrutiny tier to a
  dispatch's *process* claims too, not only its theorems — taking this
  one at face value would have produced a corrective commit repairing
  nothing. **Against the coordinator:** the misreading was *invited*,
  because one obligation was written two ways in one spec — "recompute …
  before adding its own content" for one section, a bare word-count for
  the other. State a repeated obligation **identically** at every site,
  or the weaker wording becomes the one a careful reader enforces.

- **F25 — the verification-bar sentence is itself a headline claim, and it
  is the one F11 is most likely to miss.** GHWIT (2026-08-26) shipped a
  correct, four-times-checked refutation whose *description of its own
  checking* was wrong: "four independent exact models" plus a pinned
  `max|R|` figure, against a driver implementing three — its own docstring
  saying so. Every gate passed, the mathematics was sound, and the three
  shipped models already met the project's (GR-83)/(GR-113) bar, so nothing
  failed except the sentence claiming more. The mechanism is specific and
  repeatable: a model written as a **scratchpad probe**, run, believed, then
  written up from memory of the *session* rather than a re-read of the
  *deliverable* — which is also how the draft's own "probes promoted"
  paragraph came to assert five promotions where three had happened. The
  agent's diagnosis is the rule: **write that sentence by re-reading the
  driver, never by recalling the session.** Coordinator-side the catch is
  cheap and mechanical — grep the driver for the claimed model count and for
  any figure the prose pins, before accepting a refutation. F11 says every
  headline claim needs a driver testing that sentence; this is the reminder
  that *"we checked it N ways"* is one of them, and on a refutation it is
  the load-bearing one.

- **F26 — a residual can be *correct* and still be the wrong target; check
  what the consumer actually consumes before spending a direction on it.**
  Promoted to `HARNESS.md` *Evidence* (open the consumer before dispatching at
  a residual). Pruned at the Phase-39 close.

- **F27 — one draw is a lower bound, not a measurement, whenever the statistic
  is semicontinuous.** Promoted to `HARNESS.md` *Evidence* (one draw of a
  semicontinuous statistic is a bound; an exhibited certificate is a proof).
  Pruned at the Phase-39 close.

- **F28 — a listed fence is not an acted-on fence.** Promoted to `HARNESS.md`
  *Evidence* (name the listed axis the direction is to OPEN). Pruned at the
  Phase-39 close.
- **F29 — *"where I expect to be wrong"* names the REGION reliably
  and the INSTANCE never.** Across this round's three specs the field
  pointed at the right region 3 of 3 — GOWNHALF's *"the partition,
  not the attribution"* **was** the answer; BWHOLEH's *"a fence, not
  a theorem"* was the right class; GTRIFREE's *"the quantifier is a
  statement about two drivers"* was the right suspect. It named the
  right instance **0 of 3**: BWHOLEH's two named literals both turned
  out inert (un-fencing `xy` changes nothing, all twelve pairs kill),
  and GTRIFREE's predicted *third move family* was never needed. So
  the field's value is **locating where to look**, and its named
  candidates should be written as *"start here, expect to discard"*
  rather than as the expected answer — the same discipline §7 already
  imposes on the MECHANISM field, now earned by a second field.

- **F30 — a PREFIX is not a SAMPLE, and the generator's emission ORDER is a
  population fence.** Promoted to `HARNESS.md` *Evidence* (a prefix is not a
  sample; sweep exhaustively or aim where the mechanism predicts, and say
  which). Pruned at the Phase-39 close.
- **F31 — a TELL must sample a quantity whose SEMICONTINUITY runs the
  way the verdict needs.** The tell check had three parts — not
  already satisfied, satisfiable at all, could the verdict differ
  inside the region. This round shows a fourth, and it decided two of
  three specs. BGOODEMPTY: the tell sampled `dim(ρ̄₁+ρ̄₂)`, which is
  **lower** semicontinuous, while the verdict needed an **upper**
  bound — so it *could not have settled the question* however it came
  out, and the direction said so. GCOLTRANS: the tell was posed at
  whole-shape existence, where a hit would have **refuted (GR-15)**
  rather than answering the question asked; it fired only once
  re-pointed at the shared datum. Both passed all three existing
  checks. **Add the fourth: name the quantity the tell measures and
  the direction the verdict needs it to move; if a draw can only
  bound it the wrong way, the tell is a pointer and must be labelled
  one.** Note this is the same family as the two unsatisfiable tells
  of 2026-09-10, now recurring with a diagnosable cause rather than
  as a pair of one-offs.
- **F32 — for a predicate built as a DIFFERENCE of two semicontinuous
  quantities, NEITHER verdict is cap-free**, and a landed `100 %` can
  be capped in the direction that would destroy it. F31 says a tell
  must sample a quantity whose semicontinuity runs the way the verdict
  needs. GSECOND (2026-09-12) shows the sharper form on the corpus's
  own transport predicate: the weak lift is `cg ⊆ pg`, an inclusion
  between two sets that are **both lower bounds** (deeper draws only
  add GOOD colourings to each side), so raising the draw count can
  **break a holding triple** as well as repair a failing one. The
  coordinator's spec asserted the one-way reading — *"the failure side
  is capped and the success side is not"* — which is true of a single
  colouring's GOOD verdict and **false of the predicate built from
  it**, and (GR-232)(ii)'s headline `15 304/15 304 = 100 %` is a
  HOLDING figure. Three controls found 0 movement at a 200-shape
  prefix, so it does not bite here; the reading was still wrong.
  Operationally: before quoting a cap direction, write the predicate
  out and ask which way EACH of its arguments moves — a cap inherited
  from a component is not a cap on the composite.
- **F33 — a driver's own DOCSTRING is an unguarded status surface, and
  the only gate on it is re-running the mode at its documented
  default.** `ledger.py --lint` does not run drivers;
  `check-driver-refs.py` checks that a cited mode EXISTS, never what
  it claims; nothing re-runs a docstring. GSECOND (2026-09-12) ran
  `gcoltrans.py --lift --shapes 400` — the default its own caps block
  and its own `--lift` mode description both describe as showing **0**
  lift failures — and got **125**; the coordinator reproduced it
  independently before the sentence was touched. The companion clause
  was separately wrong in the same two places (for a PREFIX cap the
  capped and full runs ARE bit-identical on the first N shapes, the
  stream being in the same state throughout). This is the same
  gate-invisible class as BGOODEMPTY's drifted defaults (2026-09-12,
  cross-return pass), one level up: there the PROSE was right and the
  driver had drifted, here the DRIVER is right and its own prose is
  wrong. Operationally: when a spec names a driver's documented
  default as a fence, re-run it at that default before quoting it —
  which is what the F26 consumer check produced here as a side effect.
- **F34 — a tell can be ALREADY SATISFIED IN THE LANDED CORPUS without
  anyone having read it that way**, and the standing *"is it already
  satisfied?"* check does not catch that. BPROPCL (2026-09-12) was
  dispatched with a tell — *one chart point where `U ⊄ ρ̄_i`* — and the
  spec recorded *"not reported anywhere: the corpus has measured
  `c_i(U)` but has not reported the containment as a chart-level
  condition"*. It was reported, twice: (BE-258)(iii)'s `dist = 6`
  column (16 rows at `c(Π_x) ≤ 1`) and (BE-273)(i)'s same 16 rows at
  `c(⟨M⟩) = 0` **are** the tell, and neither clause read them as
  containment. The check as written asks whether the corpus contains
  the **claim**; it must ask whether the corpus contains the
  **answer**, which is a different grep and usually a different
  vocabulary. Operationally: before calling a tell unsatisfied,
  ask what a landed measurement of the tell's quantity would LOOK
  like under a different name, and grep for that.
- **F35 — the anti-duplication fence can PRODUCE a convergence rather
  than merely prevent a collision**, when a fenced direction treats
  the sibling's landed work as an external input to TEST. The
  2026-09-12 round told BSIXTEEN not to attempt BPROPCL's properness
  lemma and BPROPCL not to close a block. BSIXTEEN landed mid-run
  proposing a repair — state the lemma relative to `⟨P₀⟩` — and
  BPROPCL, whose own headline through six steps was *"the two
  residues are NOT one question"*, **tested the proposal instead of
  arguing against it**: asserted at 1 281/1 281, which refutes the
  sibling sentence in its own frame and confirms it in the new one.
  Two directions fenced off each other's lemma converged on one from
  opposite ends of the same axis. **The mechanism is the concurrency
  rule** — diff against `HEAD`, never against the dispatch baseline —
  so that rule earns its keep as a discovery device and not only as a
  hazard control. F20 says reservations prevent naming collisions and
  not duplicated derivation; this is the other half: a PROSE fence
  plus a live `HEAD` can turn the overlap into a joint result.

- **F36 — a landed workbook can be INVISIBLE to the ledger, and every
  gate stays green.** `ledger.py`'s opener regex requires the `> `
  blockquote marker; a direction that writes its clause blocks as plain
  paragraphs produces a file with **zero** indexed claims, and because
  `--lint` reads the same index, the landing gate certifies nothing.
  BSIXTEEN (111) shipped 29 such openers and the defect survived a
  landing, a cross-return pass and a strategy pass before `--brief`
  returned empty on the lane §8 ranked first. **The check is one call** —
  `ledger.py --list | grep <FILE>` at landing, against the file's own
  opener count — and it belongs in the landing sweep, not in a cleanup
  round. Corollary: a direction's draft must be linted **while the
  coordinator can still see it**, since a green `--lint` on an unindexed
  file is vacuous.
- **F37 — a spec that QUOTES a tally manufactures agreement between
  independent returns.** `RESEARCH-ARC.md` §2 says never have a direction
  re-derive a shared monotone counter; the sharper form is that **citing
  the counter is the same hazard as asking for one**. Three concurrent
  directions, each handed *"record: 0 of 6"* and asked to score its own
  mechanism against it, each refuted its mechanism and each wrote
  *"0 of 7"* — three copies of a wrong value that **agree with each
  other**, which is precisely the signal a coordinator is otherwise
  entitled to trust, and which no per-return check can see because each
  draft is internally consistent. Two things were wrong: §7's figure is a
  **fixed unselected sample** whose value depends on not being
  incremented, and three refutations move the arc tally by three. **Fix:**
  cite a tally as a fixed, dated value with *"do not increment — the
  coordinator updates this at the cross-return pass"*, or omit the number
  and ask only for the direction's own verdict. Recorded after the
  coordinator propagated the same error into two coordinator-authored
  surfaces.

- **F38 — the errors cluster in ONE spec, not across the round.** Two
  consecutive rounds now show the same shape: the coordinator's mistakes are not
  spread evenly but concentrated in whichever entry was written last or fastest
  (round five: bar *(p)*'s premise; round six: **four** in rank 3 alone, three of
  them refutable with no computation). The operative lesson is not *"check
  harder"* but *"the last spec written is the one to re-read"* — and in both
  rounds the refuting evidence was **in an artifact the coordinator had already
  run or already cited**: `bgplaw.py`'s own in-band print, `bsixteen.py`'s
  dispatch table, `bsixteen.py:637`'s second `forced` call site. **A generated
  list, a single grep, or a definition read without its use sites is evidence
  about syntax, never about dispatch.**
- **F39 — a committed driver whose landed figure cannot be re-run from the
  command line is not reproducible** Promoted to `HARNESS.md`
  *Reproducibility* (every cap a landed figure varies is a CLI argument).
  Pruned at the Phase-39 close.

- **F40 — a status surface with no script behind it drifts on a per-landing
  cadence, and prose rules do not hold it.** Two instances in one session:
  `notes/Phase39.md` blew its 580-line cap (618, with a 17-line *Decisions
  made* entry) on one landing, and the ROADMAP Phase-39 Status cell grew
  623 -> 1325 chars over three. Both surfaces had a written rule forbidding
  exactly the growth, and both had been repaired by hand before — the note at
  `35e9ce6e`, the cell at doc-round slice 7. The note's cap now holds because
  `check-phase-note.py` exists; the cell's does not, because nothing reads it.
  The asymmetry IS the finding, and it is the same one
  `check-gapmap-cells.py`'s own source records ("two prose-only repairs were
  abandoned in favour of this mechanical cap"). **Actionable:** the four
  maintained "next concrete task" surfaces (the note's `**Status:**` header,
  *Current state*, *Hand-off*, the ROADMAP row) are one artifact class with one
  gate covering one member; a `check-roadmap-cells.py` on the Status table's
  per-cell char count is the cheap missing half. Until it exists, the
  coordinator re-thins the cell at verification — a landing agent updating "its"
  row will not, because appending one clause always looks proportionate from
  inside a single slice.

- **F41 — a coordinator spike raises S, and its every wrong turn is a defect
  the dispatch would otherwise have absorbed; but its ABSENCES are not
  verified.** Promoted to the playbook *Raising S* (spike discipline:
  positives to the `route` block, absences only as "check before hand-
  rolling"; search by bare declaration name) at the Phase-39 close; pruned.

- **F42 — a spike whose conclusion is about a CONSUMER must reproduce the
  consumer's file kind, or it measures the wrong thing twice.** Promoted to
  the playbook *Raising S* (a spike about a consumer reproduces the consumer's
  file kind; run both cases) at the Phase-39 close; pruned.

- **F43 — a complete sorry-free recon spike IS the build; slice it only if it is not.**
  Promoted to the playbook (step 3 *Resume and land*) at the 2026-09-26 harness
  review, alongside Fable leaving the rung map (*Pick the rung*); the evidence is
  the Phase 40c rows above and `notes/harness/incidents.md` 2026-09-26.

- **F44 — on a transcription slice the prose is the part no gate checks
  (Phase 40, nine rows).** The compiler checks the Lean copied from a spike.
  Nothing checks the docstrings, module docs, commissioned rewordings,
  second-reader repair texts or connective blueprint prose written around it,
  and that is where Phase 40's defects were: a docstring with hypothesis and
  conclusion swapped, a lemma credited to the wrong parent or to
  Katoh–Tanigawa, a rewording that dropped "nonempty" and "proper", a repair
  calling pictures "admissible" that its spike never proves, a copied comment
  naming another site's callee, a KT lemma glossed with a case it lacks, a
  definition's degree conditions misstated. Each was caught only by reading the
  new prose against the statement it describes. Prose a recon or a second
  reader wrote and the coordinator passed on is a coordinator artifact (F19).
  In a prose round whose connective text makes cross-section claims, rate P by
  those claims: two Sonnet slices of `40-exposition` needed Opus correctives,
  then 22 Opus slices ran clean. Promoted to the playbook (*Verification
  tiers*; the docs-only P calibration). **Recurred in RECONCILE and 41a
  (three rows):** two closes' summaries contradicted the round's own record
  (every statement's strength "as it was", against `F-084`'s two recorded
  narrowings; a credit `reconcile-texts` task 6 had superseded), and item
  5b's docstrings had mid-sentence line breaks and a false "no declaration
  uses it". Promoted at the 41a grooming: *Verification tiers* reads a
  close's summary sentences against the round's recorded exceptions and
  superseding verdicts.
- **F45 — a claim about the tree's state is checked per name at HEAD, never
  inherited (five rows, three in one round).** A FRICTION entry or note written
  before a later round, an open's task text, a sibling commit's deletion list,
  and a one-line grep for a multi-line `\lean{…}` each handed a builder a claim
  ("deleted by X", "unpinned", "stays", "all N in commit Y") that was false at
  HEAD. Ten of 18 names "unpinned for deletion" were live helpers
  (`40-simplify` 10a); two pinned sites read as unpinned (`40-cleanup` task 2);
  `40-docs` tasks 2, 7 and 14 each copied or compressed a multi-commit outcome
  wrongly, under a `hygiene` block that asked for greps, applied per sha cited
  rather than per declaration counted. The check is `git log -S'<name>'` per
  declaration and `git show --stat --diff-filter=D <sha>` per cited deletion; a
  multi-commit outcome cites each commit, and a deletion prompt names the keep
  list beside the delete list. Promoted to the playbook (*Verification tiers*,
  the `hygiene` block) and `CLEANUP.md` §D.
- **F46 — F43's alternative is validated: a fresh builder handed the spike
  (Phase 40, seven arcs).** After F43, the remaining recons' contexts stood at
  460–750k when their spikes came back sorry-free, so the opens and builds went
  to fresh agents handed the spike file, with the verdict and the PI's
  decisions in a scratch file from 40g on: 40e build 1, 40f, 40g, 40i, 40j, 40k
  and 40m. Zero Lean rework across them, at 240–440k per build, against 627k
  and 225 tool calls for 40c's one resumed build. Promoted to step 3 *Resume
  and land*: past about 400k of recon context, hand off.
- **F47 — under a user's "follow precedent" answer the coordinator settled
  recon-flagged calls, and none was reversed (40i–40k).** Fifteen calls (a
  hypothesis form, "no new mathematics", a placement against a PI convention,
  twelve re-homings), each checked against its source before it was settled,
  and each recorded as the coordinator's, not the PI's, with its reversal cost.
  None was reversed through Phase 40's close. Not promoted: it changes when the
  PI is asked, which is the PI's to decide (`notes/Phase40-docs.md`, the
  close's report).
- **F48 — two recurring checks have no gate.** (a) A green node whose statement
  carries `\leanok` and whose proof environment does not (40i B2, 40l B3):
  `blueprint/lint.sh` checks a statement's `\leanok` against its `\lean{…}`,
  never against the proof's, and the tree carries no `sorry`, so every such
  node is a defect a lint guard would catch. (b) `notes/check-phase-note.py`'s
  `NOTE_RE` matches `PhaseN.md` and `PhaseN<letter>.md` only, so each cleanup
  round's log is checked by hand (flagged at `40-exposition`'s open; every
  `40-docs` task did it). F40's lesson again: a written rule does not hold a
  surface no script reads. **Closed 2026-10-05** at the PI's request: (a) is
  `blueprint/lint.sh` check 8, whose first run found two more missed proof
  markers, Phase 34's `thm:bodyhinge-generic-rank` and
  `cor:bodyhinge-generic-rigid`, fixed in the same commit; (b) is
  `check-phase-note.py` *Which files* (a suffixed note titled "work log").
- **F49 — the harness stops what it backgrounds, and a session may not see
  processes (RECONCILE 3/3 task 38.2, 2026-10-22).** A Bash call past its
  `timeout` is backgrounded and stopped ten minutes later (`killed`). The
  stop kills the whole process tree (a heartbeat child of a stopped task
  died with it) and Lake keeps the modules the run finished, so a re-run
  resumes; the notice reaches an agent only between tool calls. A session
  that cannot list processes reads an empty `ps | grep` as "no build", and
  cannot see a shell-`&` build at all. The memory pressure that day came
  from other processes, but two whole-project builds ran into it before the
  PI rebooted. Promoted: `CombinatorialRigidity/CLAUDE.md` (an empty
  process listing is not evidence; a memory-pressure denial is a stop), the
  phase-builder core (waiting out a backgrounded gate), the command's steps
  5 and 7, and the autopilot prompt's stop table.
- **F50 — a compression erases the PI's words unless the prompt says they
  are not compressible (three rows: `prose-laman` 5.7, `reconcile-lean` 35.1
  and 38.4).** Told to bring a work log under its line cap, three builders
  shortened a verbatim PI answer: to a pointer, as a "duplicate"; to a
  paraphrase beside the builder's own entry; to one line under the entry's
  bold. `check-phase-note.py` cannot see it; each time the coordinator's read
  of the PI section caught it and a fixup restored it. The third came after
  the second's row was written: the lesson lived only here, so the next
  compression prompt did not carry it. Promoted: `notes/CLAUDE.md` *Phase
  notes* (a PI entry is never edited, shortened or paraphrased) and the
  playbook's shaping paragraph (a compression prompt says so).
- **F51 — under a rule that bars a class of edit, builders made neighbouring
  edits, and the coordinator accepted every one (seven rows: PROSE rounds 2–4
  and `reconcile-lean` task 14).** RECONCILE's hygiene rule (`notes/Reconcile.md`
  §2, still binding in Phase 41) records a statement change as `S` and does
  not act on it. Builders anchored a pin's own hypothesis in its node, dropped
  a false gloss, moved a sentence that is not the claim out of a statement,
  narrowed a node to its pin's form, and strengthened a callee's conclusion so
  that it could be called. Each was checked against the source and
  accepted. The rows' own lessons agree: a slice's precedent outweighed the
  prompt's restated rule (2.15 followed 2.11), and
  the readings a prompt named in advance came back flagged and checkable
  (2.3, 2.12). Promoted to the shaping paragraph: a prompt that bars a class
  of edit names the neighbouring edits it allows, and each exception the
  coordinator accepts is written where the next builder reads.
- **F52 — a deleted-name sweep also greps each name's distinctive stem
  (`reconcile-lean` task 4).** Task 4 deleted
  `linearIndependent_sum_{augment,p2,p3}_candidateRow`, and six docstring
  mentions survived in brace and suffix forms (`…_{p2,p3}_…`,
  `_p3_candidateRow`): the builder's deletion gate and the coordinator's
  re-check both ran `grep -w` per exact name, and the next dispatch found
  them. One row, but both checks shared the gap, and so did
  `CombinatorialRigidity/CLAUDE.md`'s deletion gate. Promoted: the `hygiene`
  block and that gate.
- **F53 — the multi-commit trial is dropped (Phase 41a, two arcs; PI,
  2026-10-24).** Two arcs ran, items 2–3 and 6–7. Per landed commit
  (`session-usage.py` at the commits' times), the two continuation commits,
  items 3 and 7, wrote less cache than a fresh single-commit build but read
  2.4–4.4× as much (10.7M and 17.4M against items 1 and 3a's 3.96M and
  4.45M), since every turn re-reads ~300k of context. At cache reads a tenth
  of the base input price and writes 1.25×, a continuation commit cost about
  1.2M and 1.85M input-token equivalents against 0.6M and 0.8M. Wall time
  per commit was not lower (arc 2: 15.9 and 9.3 min, against 9.5 and 10.3).
  The coordinator-side saving the trial was for (fewer launches and
  re-orientations) was never measured. The PI dropped the trial on this
  evidence. Removed: the playbook's *Multi-commit arcs* section (now a
  one-paragraph pointer here) and steps 2, 4 and 5's arc sentences, the
  builder core's bullet, the four builder definitions' line, and the
  autopilot's "arcs: on". Kept: `session-usage.py`'s `--since`/`--until`
  bounds and cache columns. The two arc rows are in git history at
  `78c3f1e4`.
- **F54 — a gate attestation covers only the gates it names (two rows: 41b
  item 4c, 41e item R).** One return attested the module build, `checkdecls`
  and `lint.sh` but not `lake lint` or `check-phase-note.py`, and the note
  failed forward-weighting. The other named `verify.sh` green while `lint.sh`
  was red (check 9's docstring-label ratchet, 0 → 3). The two scripts are
  disjoint: `verify.sh` builds the blueprint and runs `checkdecls`, and
  `lint.sh` runs the static reference checks. The coordinator's re-run caught
  both. From U4 on, the prompts named each gate, and no return missed one.
  Promoted: the builder core attests each gate by name, and the playbook's
  below-top-rung tier re-runs `blueprint/lint.sh` on a commit that touches the
  blueprint or a docstring's blueprint label.
- **F55 — a gated commit is guarded by `if`, never by `&&`/`||` (41e, a
  coordinator commit).** `check-phase-note.py && … || echo …; git commit`
  committed after the gate failed (forward-weighting 88 ≥ 88): the `||`
  swallowed the exit status and the `;` ran the commit anyway. It was caught
  on reading the output, and the unpushed commit was amended before any
  dispatch. This log's header already said so for `check-log-rows.py`, and
  41e's later prompts carried the rule. Promoted: step 4's docs gates and the
  builder core's commit bullet.
- **F56 — a commit message file needs a per-dispatch path (42c, the
  restatement dispatch).** A builder committed with `git commit -F` on the
  shared `$TMPDIR/msg.txt`, which still held an earlier 42b builder's message,
  did it twice (amending the second), and reported that a concurrent session
  had committed its edits. The reflog and the stale file showed otherwise; the
  coordinator squashed the two commits before the push (`dd55bd38`). No gate
  reads a message against its diff. Open: the candidate rule, a heredoc or a
  fresh file under `scratch/<phase>/` and never a shared temp path, belongs in
  the builder core, which changes only at `/harness-review`; until then the
  coordinator's `hygiene` line carries it. The incident line is in
  `notes/harness/incidents.md`, filed with SHORT-CORE's close on its branch
  (a master append had conflicted with that branch's at 42c's close).
  **Promoted 2026-11-05**, after the CLEANUP-42 grooming: the builder
  core's commit bullet carries the rule, and the recon core's design-pass
  paragraph and root `CLAUDE.md`'s commit-message rule a clause each. The
  premise was false: the builder core is not a `HARNESS.md` file, since
  `/harness-review`'s *Inputs* says `/coordinate-phase` and its agents
  change by their own promotions, and F54–F55 entered the core at the
  Phase-41 grooming (`49afc113`). The incident line stays as filed
  (`incidents.md` is append-only); its candidate is now the core's rule.
- **F57 — a question or option text put to the PI is a coordinator
  artifact (six rows, 42f–42k).** Six texts carried a claim the coordinator
  had not checked: a factoring "checked" by type only (false at three
  bodies), "about 430 lines" for 98 and "about 1,160" for the `wc -l` of
  two whole files, a list of reduction data missing its fourth case, and
  two overclaims of what a proof uses. The PI answered each as asked. Five
  were caught by a later dispatch, four of them noted beside the verbatim
  PI entry (42i's cost a build); the sixth, an option sentence false as
  read, was transcribed into the chapter and caught only by 42f's
  end-to-end re-read. F19's promotion named specs, shaping blocks,
  predictions and prep commits, not the questions. Promoted: *Verification
  tiers* names them, and an unchecked claim in one is marked as a
  hypothesis (F14), as in a shaping block.
- **F58 — a route departure, a carrier encoding and a statement departure
  are three things (three rows: 42g, 42l, 42m).** Phase 42's standing rule
  (`notes/Phase42-design.md` §3) logged each departure of the Lean from the
  chapter's proof in CLEANUP-42's route ledger. A build logged a carrier
  encoding (heights restricted to `V(G)`) as a departure, and the rule then
  said an encoding is none (42g). A difference in a node's *statement*
  (R-22: five auxiliary vectors against the Lean's six) was filed as a
  route row and went green; the user had the node restated, since a
  statement departure needs the user's word before `\leanok` (42l). An
  ambient `[Nonempty α]` at a degenerate type was classed an encoding, told
  to the user and not blocked (42m). Not promoted: the ledger was Phase
  42's instrument and closed with CLEANUP-42 (`notes/Cleanup42.md`). A
  later phase that keeps a route ledger copies the three readings into its
  standing rule.
- **F59 — `phasenote.py --surfaces` resolves the wrong ROADMAP row for a
  sub-lettered or a cleanup-round log (two rows, 42g and 42h; round 4's
  close).** It takes `Phase(\d+[a-z]?)` from the filename and matches rows
  that start `| <that>.`: `Phase42m.md` finds no `| 42m.` row (0 rows, as
  at 42f, 42g and 42h's opens and closes), and `Phase42-fold.md` finds
  Phase 42's row, not the round's own `⋮ Cleanup round (CLEANUP-42, round
  4: …)` row, which round 4's close edited by hand (`b26ba0f5`). F40's
  lesson: the F17 sweep reads this list, so a row it omits is a surface the
  sweep skips. Open: a sub-lettered log falls back to its parent's row, and
  a suffixed log matches the `⋮` row whose cell names its path. Until then
  the coordinator names the row. **Fixed 2026-11-05**, after the
  CLEANUP-42 grooming: `phasenote.py`'s `roadmap_rows()` does both, and
  any log not named `PhaseN.md`/`PhaseNa.md` takes the rows naming its
  path. Run over every work log in `notes/`, each resolves one row: the
  sub-lettered logs of Phases 23 and 40–42 their parent's, `42m`
  included; `Phase42-fold.md` and the `Prose-*`/`Reconcile-*` logs (no
  row before) their own `⋮` row. Only design docs resolve none, and the
  output says so. The playbook's `--surfaces` pointer drops the gap.
