Coordinate Phase $ARGUMENTS. Dispatch subagents one at a time; each one
does the next concrete commit per the existing workflow, then sanity-
check and dispatch the next. Stop when the phase closes or something
looks off.

**If the phase is RESEARCH-shaped — no Lean landing, no blueprint
dep-graph — it does not run under this command.** Research runs as
attack tracks (`HARNESS.md`, `/attack <name>`); `/coordinate-research`,
which this paragraph used to point at, was retired 2026-09-15 to
`notes/harness/archive/`. This body is formalization-shaped: 84% of its
paragraph blocks reference Lean or blueprint machinery (measured
2026-09-09, `notes/Harness-structure.md` D4) that a research track
cannot use. A research track needing a Lean commit comes here for it.

**Rare / explicit-trigger detail lives in
`notes/coordinate-phase-rescue.md`, symptom-indexed** (mechanical
fixups, neither-return / async-mailbox dispatch mechanics,
killed-dispatch resume, plan-label deviations, BLOCKED resolution,
non-build dispatch shapes, elaboration-wall wedge). Consult it when a
trigger below points there (`→ rescue §N`); this body carries the
every-iteration core.

Setup: follow CLAUDE.md reading order, but read **only ROADMAP.md's
*Status* table plus the active phase's own §N section** — NOT the full
file: the §1–N *Mathematical roadmap* prose of **closed** phases is
archival detail the coordinator never needs pre-dispatch, and it is the
bulk of the file (the active phase's working detail is in
notes/Phase$ARGUMENTS.md + the blueprint dep-graph). The **active**
phase's §N is the exception — short, it states the phase's question and
standing framing, and notes/Phase$ARGUMENTS.md may point at it — so read
it, and fix it in passing if it contradicts the Status row (unread, §39
drifted a week and ~20 directions stale, 2026-08-26). Then read
notes/Phase$ARGUMENTS.md. Confirm `git status` is clean and the
leftmost active phase file builds green (per *Starting a Lean-touching
session* in CombinatorialRigidity/CLAUDE.md). Run the loop in the
foreground of this session only — never backgrounded or forked: two
instances sharing one working tree have ended with one committing the
other's half-validated uncommitted work.

Before the first dispatch, ask the user once whether this run modifies
these instructions — in practice users customize at session start,
typically lifting the 10-run cap and pre-authorizing the mechanical
fixups (rescue §1). Fold the **rung-availability confirmation** into
this same check-in: ask which model rungs (haiku / sonnet / opus /
mythos) are
dispatchable this session (default: all reachable) and fix
each unavailable rung's substitute up front per the playbook — do NOT
spend dispatches probing rungs. **This check BLOCKS the loop:** wait
for an actual user response before the first dispatch — a timed-out
question is not an answer; re-ask (or idle) rather than proceeding on
assumed defaults (a 60s timeout once had the coordinator carry over a
prior session's config, which the user's late answer then partially
reversed — CombinatorialRigidity 2026-07-02). Under autopilot the
check-in is answered in advance; see *Autopilot mode*.

## Autopilot mode

This applies when `AUTOPILOT=1` is set, or when the system prompt has an
*Autopilot mode* section. The loop then runs unattended under the
autopilot driver (the separate `autoformalize-driver` repo; its contract
is `docs/interface.md` there). The system prompt carries two sets of
rules, and both survive compaction: the driver's generic rules, and this
project's `.claude/autopilot/system-prompt.md`. Where they differ from
this file, they win.

- **`$ARGUMENTS` is a queue item** of `.claude/autopilot/queue.toml`,
  and the item's `note` is its work log. If that file doesn't exist yet,
  the item hasn't opened, and the loop's first commit opens it.
- **The check-in is answered** in the project rules. Never ask it.
- **Each step-7 stop ends the session.** So does a phase-boundary
  decision surfaced at step 6. Write the stop up where the project rules
  say, and bring the tree to a clean hand-off. Then write the status
  object to `$AUTOPILOT_STATUS_FILE`, and give the same JSON as the final
  answer. The project rules map each stop to its status, and name the
  in-workflow resolutions that replace some stops.
- **Skip the keepalive cron** (step 3). Cron never fires under
  `claude -p` (the driver's smoke test (b)). A dispatch that runs past an
  hour therefore costs one cold cache re-write when it returns.
- **Usage.** The driver's pacing gate runs before every `Agent` and
  `SendMessage` in the main session. It denies with `AUTOPILOT-PAUSE`
  when:
  - the 5-hour window is at 85% or more and resets over an hour away, or
    is at 99%;
  - an account-wide weekly limit is at 95% or more and resets over 6
    hours away, or is at 99% then;
  - an account-wide weekly limit is at 100%.

  Within 6 hours of a weekly reset, a dispatch can therefore be killed
  by the limit mid-run; the driver resumes with `AUTOPILOT-RECOVER:`.

  So serial dispatches need no check. A fan-out still runs *Session-budget
  check*. A per-model weekly limit (`weekly_scoped` in
  `session-usage.py limits`) doesn't gate. Before dispatching a rung that
  has one, check it, and substitute per the playbook when it's near 100%.
- **Kill recovery works across processes.** A prompt that starts
  `AUTOPILOT-RECOVER:` means the process ended mid-run and the driver has
  resumed this same session. Rescue §3's resume-first applies unchanged: a
  `claude -p --resume` session can `SendMessage` the old agent id, and the
  agent resumes with its context (smoke test (d)).
- **Leave to the driver what it checks itself.** It blocks every push.
  After each session it checks that HEAD moved, the tree is clean, the
  branch is unchanged, and no remote-tracking ref moved. Don't push, and
  don't add checks for these. Step 4's per-dispatch checks still run.

## Cloud dispatch

When the PI asks for dispatches in the cloud (first on 2026-12-22, for Phase
45d), or the phase note says that the phase runs there, read **`CLOUD.md`**
before the first dispatch. It replaces the `Agent` call, the keepalive and
the wait of step 3, and the builds of steps 4 and 5, which then don't run on
this machine; the rating, the rung, the verification tiers and the stops hold.
Never dispatch with the `Agent` tool's `isolation: "remote"`: it runs the
agent on this machine and doesn't say so.

## Dispatch playbook

Standing guideline, distilled 2026-07 from the concluded two-repo
model-tier dispatch experiment (~890 rated dispatches across
this one and a sibling; the frozen log lives in
`notes/model-experiment-archive.md`, the conclusion pointer in
`notes/model-experiment.md`). The headline: cheap-rung failures
concentrate in the **discipline / attestation layer, essentially never
in the mathematics**; the real risk locus is **recons that settle new
mirror math**, not builds; and the coordinator's cheapest quality lever
is **spec precision, not model tier**.

### Rate the task: S/P/B, scored from the written hand-off

- **S — spec precision.** 1 = exact target signatures / file edits
  already written down; 2 = shape known, proof route or template
  named; 3 = requires design decisions ("decide X", novel API shape).
- **P — proof novelty.** 1 = mechanical (doc edits, restates,
  bridges, `rfl`-adjacent); 2 = real proof assembly along a known
  route with named grounding; 3 = novel proof route, search, or no
  informal proof written.
- **B — blast radius.** 1 = one file, additive; 2 = few files,
  bounded caller repair through known bridges; 3 = cross-cutting
  cascade, open-ended repair.

Rate from the *written* hand-off, not from optimism; a hand-off too
thin to rate is itself S=3 (or a hand-off-contract violation to fix
first). Three calibrations that repeatedly bit:

- *Docs-only is not automatically P=1*: prose describing an **unbuilt
  argument** (red-node proofs, deferred-route accounts) takes its P
  from the math content, P ≥ 2. So does connective prose that makes
  **cross-section mathematical claims** about built results: rate P by
  those claims (`40-exposition`: two Sonnet slices needed Opus
  correctives, then 22 Opus slices ran clean; dispatch-log F44).
- *A "needs the X-variant of landed lemma Y" flag is P ≥ 2, usually
  P = 3* — it names a genuinely-new sibling, unless a grep confirms
  the variant already exists.
- *"Pure instantiation / bookkeeping — wire landed brick B into
  consumer C's slot" is P = 1 only when B's **conclusion** sits at
  the same object / framework level as C's actual slot binding* (not
  merely the same Lean type, and not merely that B exists) — read
  both before rating; a wrong-level brick hides a P=3 leaf.
- *An arm re-derivation against a conditioned motive is P ≥ 2* even
  when the design doc calls the arm "small" / "free" / "mirrors landed
  X" — reserve P = 1 for arms whose vacuity guard is already landed and
  named, and tell the builder to re-derive the spiked plan against the
  CURRENT definition bodies and return a refutation instead of building
  on it (three Phase-39 W5 leaves each failed a design-pass arm verdict
  at first contact; dispatch-log F9).

### Pick the rung

| Profile | Rung |
|---|---|
| max(S,P,B) ≤ 2 (incl. all-1s) | sonnet |
| P=3 with S=1 and B≤2 (exact pinned signatures + named route) | sonnet |
| P=3 (with S≥2) or B=3 | opus |
| **Fragility-zone producer build** (see the repo-local list below) | opus minimum, regardless of profile |
| S=3; phase-open / phase-close / design-settle; any recon settling **new mirror definitions with no upstream precedent** | top rung (mythos) |

- **Fragility zone (repo-local input to the floor above).**
  `Molecular/AlgebraicInduction/` (esp. `CaseIII/` + `Theorem55.lean`),
  `Molecular/RigidityMatrix/`, and any ScrewSpace-carrier-touching edit
  — the §38 / heavy-`whnf` defeq-fragile zone where sonnet has wedged.
  **Producer builds** touching these → **opus minimum**; mechanical
  refactors / doc edits there stay mapped (a sonnet refactor in the
  same zone ran clean). The combinatorial side (`Molecular/Induction/`,
  incl. `ForestSurgery/`) is NOT in the zone.
- **Haiku is not a mapped rung.** Its failure boundary is harness
  mechanics + gate honesty, not proof capability (fabricated gates, a
  hallucinated `lake build --update` OOM incident), and the
  verification tax it forces cancels its savings. Use it only as a
  deliberate probe on a tightly-pinned single-edit task, with every
  gate re-run by the coordinator.
- **Read-only recon / research dispatches fall outside the axes**
  (they measure question stakes, not commit risk): default opus;
  the top rung (mythos) when the verdict re-routes a phase, adjudicates a
  carried-hypothesis / motive change, or settles new mirror math. This bullet
  stays because THIS command still dispatches recons inside a Lean
  phase; a phase with **no Lean at all** runs as an attack track
  (`HARNESS.md`), where the rung is fixed in the agent definition and
  S/P/B has no referent.
- **Post-recon downgrade.** Once a top-rung recon has settled exact
  signatures, the transcription leaves rate as written (usually
  sonnet) — the faithfulness risk lives in the recon, not the
  transcription. A recon that returned the **whole build** as a
  complete compiler-checked spike is not sliced at all: step 3's
  *Resume and land*.
- **Mythos is the top rung (PI, 2026-11-12).** It takes the table's last
  row and the high-stakes recons; Opus keeps the P=3 / B=3 and
  fragility-zone rows, and Sonnet is unchanged. The map has **no dispatch
  data on Mythos yet**: the placement confines it to where the experiment
  put the risk (recons that settle new mirror math), and its rows in the
  dispatch log are the evidence that will move it. Mechanics, probed
  2026-11-12 from a Mythos session: a definition pins it only by full
  model ID (`model: claude-mythos-5-2`; the bare alias `mythos` is sent
  to the API verbatim and 404s), the Agent tool's `model` parameter has
  no Mythos value, an unpinned base type (or `model: inherit`) runs at
  the session model, and `model: opus` still pins Opus under a Mythos
  session. So Mythos is reached through `phase-builder-mythos` /
  `recon-mythos`, and their pin is bumped by hand when the version
  changes. **Where Mythos is not dispatchable** (the check-in's answer),
  Opus is the top rung, as it was before. Autopilot's project rules name
  all three rungs, and its driver runs the coordinator on Mythos.
- **Fable is off the map (harness review 2026-09-26).** Opus 5.5 was the
  top rung at that review. The `-fable` variants stay defined for one use: a parallel
  second reader on a design recon, at the user's request. Three
  opus ∥ fable A/Bs (dispatch-log, Phases 40a–40c) gave a tie, a
  convergence (against Opus 4.8) and a clear Opus lead at lower cost.
  Every output-cap cut since 2026-09-17, in main sessions and coordinator
  dispatches, was on Fable, and its per-dispatch cost was no lower.
- **When torn between two scores, score lower** — the per-commit
  verification gate bounds the damage — but honor the fragility-zone
  floor.
- **Unavailable rung → nearest available rung at or above the mapped
  one**; never substitute a weaker rung for a stronger mapped target
  (the one exception is the top rung itself: with Mythos unavailable,
  Opus stands in, above). Fix substitutions once, at the session-start
  check-in.
- **Rungs dispatch as typed variants** (`phase-builder-{sonnet,opus,
  mythos,fable}`, `recon-{opus,mythos,fable}`), thin shells over
  `.claude/agents-core/` whose `model` frontmatter makes resumes
  rung-stable (dispatch-log F5). The definition registry snapshots
  per session (new/edited definitions register between turns, with
  delay) — the variants are committed, so they exist at any fresh
  session's start; if one is missing from the available-agents list,
  fall back to the base type + `model` param and treat its resumes
  per F5.

### Raising S is the coordinator's cost lever

To move a task down-rung, sharpen the *committed* hand-off — paste
the exact target signatures, file pointers, and route into the phase
note / design doc — so S genuinely drops to 1. A ~30-minute
coordinator **slot-trace** (read the consumer's actual slot bindings
+ each brick's landed conclusion, write the exact wiring into the
hand-off) has repeatedly turned a would-be-BLOCKED P2 build into a
clean S=1 sonnet dispatch. Prefer this over per-dispatch prompt
padding: a hand-off edit raises S for every future rung and is
visible in git. For a **prose deliverable** (retrospective /
exposition phases) the analogue is a **pinned exemplar**: one
user-approved sample section transcribed verbatim into the planning
doc pins register, template, and evidence bar at once — six Phase-29
episode-writing slices then ran clean at sonnet against it.

A **coordinator spike** (`lake lean scratch/<phase>/X.lean` against the
built tree, never `lake env lean` — TACTICS-QUIRKS §55) raises S the same way — it turns a P=3 leaf with no informal proof into a
transcription — and its discipline is fixed (dispatch-log F41/F42, three
Phase-39 instances): its *positive* results are coordinator-verified and
go in the `route` block; its *absences* go there only as *"I did not
find X — check before hand-rolling it"*, because the recurring miss is a
guessed namespace-qualified name searched for alone — search by **bare
declaration name across the whole dependency tree** (`grep -rn "theorem
<name>" .lake/packages/`, or the Lean MCP's declaration search); and a
spike whose verdict is about a *consumer* ("downstream can / cannot
unfold X") must be built the way that consumer's file is built (`module`
vs non-`module` importer) — run **both** cases and name the kind in the
finding. Hand the builder the verified proof *and* ask it to look for a
shorter route.

The coordinator MAY append short, named shaping blocks to the invocation
prompt when they carry **coordinator-verified information only**:
`route` (a verified proof route / named lemmas — P2 at sonnet and all
escalation retries), `scope-pin` (exact file list + target signatures),
`shape-anchor` (the primary-source page/wording to anchor a recon
against, plus a required compiler witness in the deliverable), `hygiene`
(tree-wide deleted-name checklist for deletion/retirement slices, with
the keep list beside the delete list, F45, and each name's distinctive
stem grepped beside the name, since brace and suffix forms escape `grep
-w`, F52), `adjudication` (a user decision from this session passed
VERBATIM — it overrides stale phase-note text where they conflict, and
the dispatch transcribes it into the phase docs in the same commit;
Phase 29's S1-revision and D1-deviation records are the model). Two
calibrations from Phase 39 (dispatch-log F14, F12): **mark a coordinator
hypothesis as a hypothesis** inside the block — the verified register is
for what was opened in source or re-run, and a truncated search (`|
head`, `-m N`) established *"at least N"*, never an enumeration; and the
`hygiene` sweep is **tree-wide over every file kind** — Lean docstrings
and `notes/` prose included, not only the `.tex`/`.md` where the name
was defined (a deleted blueprint label survived in a live Lean docstring
through a lint-green chapter pass, 2026-09-25) — and a correction to a
summary row / cell is presumptively a correction to the body prose it
summarizes. Two from RECONCILE (F50, F51): a prompt that asks for a
compression says that a PI entry is never edited, shortened or
paraphrased; and a prompt that bars a class of edit (a hygiene rule)
names the neighbouring edits it allows, and each exception the
coordinator accepts is written where the next builder reads, since a
slice's precedent outweighs a prompt's restated rule. Two from Phase 45:
every prompt lists the gates of its commit by name (F61); and one for a
slice that merges or restates blueprint nodes asks for the pinned names
compared before and after, and for each statement read against its pin's
signature, with a note for the reader where the text says more (F62).
Shaping never
changes the LANDED/BLOCKED contract and never delegates the
coordinator's own verification to the subagent.

**One commit per dispatch.** A trial of multi-commit arcs (one builder
landing 2–4 items) ran in Phase 41a and was dropped on 2026-10-24: each
continuation commit cost about 1.5–3× a fresh single-commit build in
cache reads, at the same wall time (dispatch-log F53).

### Verification tiers (what the coordinator re-runs itself)

The step-4/5 checks below always run. On top of them, by rung:

- **top rung (mythos and opus dispatches):** reasoning scrutiny per
  step 4 — the failure mode at these rungs is upstream plan/pin error,
  which gates can't catch. Opus keeps this tier though Mythos now sits
  above it: its record was built here. Mythos has no record, so until the
  dispatch log carries one, a Mythos **commit** also gets the tier below.
- **below top rung (sonnet builds; "below top rung" means Sonnet
  throughout this file and the rescue file):** read the **full diff** (not
  `--stat`) before the next dispatch; re-run `lake lint`, and
  `blueprint/lint.sh` when the commit touches the blueprint or a
  docstring's blueprint label (`verify.sh` green says nothing of it,
  dispatch-log F54); sorry-grep the touched `.lean` files. Read every new docstring and prose
  sentence against the statement it describes: on a transcription
  slice that prose is the one part no gate checks (dispatch-log F44).
  Check each claim the diff makes about the tree's state ("deleted by
  X", "unpinned", "stays", "all N in commit Y") per name at HEAD, with
  `git log -S'<name>'` and `git show --stat --diff-filter=D <sha>`
  (F45). Run `python3 notes/phasenote.py N --next` on the landed note: a
  reworded hand-off can leave it no next task to print. Read a close's
  summary sentences against the round's recorded
  exceptions and any verdict a later task superseded (F44).
- **probe (haiku):** re-run every gate the return names; treat all
  attestations as unverified.
- **the coordinator's own artifacts** — specs, shaping blocks,
  predictions, prep commits, and the questions and option texts put to
  the PI — get the same tier as a subagent return (dispatch-log F19:
  four of four needed correction in one Phase-39 wave, three caught by
  the dispatches they primed; F57: six PI questions in 42f–42k carried
  an unchecked count, case list or route claim, and one reached the
  chapter). An unchecked claim in a question is marked as a hypothesis,
  as in a shaping block (F14). A coordinator commit runs the same
  status-surface sweep it enforces on landings (F17; `python3
  notes/phasenote.py N --surfaces` lists them, the ROADMAP row of a
  sub-lettered or cleanup-round log included, F59).

When re-running a gate **yourself**, obey the same mechanics the agent
cores mandate: pass the Bash tool's **`timeout` PARAMETER** and never
wrap the command in a shell-level `timeout` or pipe it into
`tail`/`head`. A shell `timeout` does **not** prevent the harness
auto-backgrounding a long call (only the tool parameter does), and a
pipe masks the exit status. The cores say this; this file did not, and
a coordinator re-run duly got auto-backgrounded at the 120 s default
on 2026-08-05. A backgrounded re-run is recoverable — wait for the
completion notification, never re-read an unchanged output file — but
it costs a turn.
- **Escalation:** BLOCKED return or failed verification →
  re-dispatch the same task one rung up with the failed route named
  in the prompt; keep any landed commit, close the gap in the
  follow-up.

### Session-budget check (multi-dispatch)

Before dispatching agents in **parallel** (a fan-out), and between
landings, check live subscription headroom: `python3
.claude/scripts/session-usage.py limits` (pass `--config-dir` when the
local Claude config dir is non-default) prints the 5-hour-window and
weekly utilization with reset times — the same data as Claude Code's
`/usage` screen, via the OAuth usage endpoint. Above ~80% on either
limit, stagger dispatches (one at a time, re-check between returns)
instead of fanning out. **A near reset is a reason to PROCEED, not to
pause: with under ~1 h to the 5-hour reset, dispatch anyway** — the
window refills well inside the session's 1-hour prompt-cache TTL, so
waiting buys no headroom the dispatch would not get on its own, and it
costs a turn plus the risk of returning to a cold cache prefix. Wait
only when the reset is *far* off **and** a limit is high enough that
the dispatch would likely be throttled mid-flight. (User call,
2026-09-02: *"if we hit the limit, the reset is so close that we don't
have to worry about the cache expiring"* — this reverses the previous
*"near a 5-hour reset, prefer waiting it out"* clause, which had the
sign backwards and cost a pause.) The
`tokens` subcommand sums per-model token usage from the local
transcripts (subagent transcripts included, deduped by message id) —
use it to calibrate a planned fan-out against what a comparable past
round actually consumed. Serial single-dispatch loops don't need the
check; the completion notification cadence self-paces them. Under
autopilot, the driver's pacing gate also covers them (*Autopilot mode*).

### Exception log

`notes/dispatch-log.md` records **exceptions only** — escalations,
probes, BLOCKED/killed/salvaged dispatches, gate-invisible defects
caught in verification, playbook deviations and their outcomes.
Routine clean dispatches are NOT logged (git history is the record;
per-dispatch logging cost more than it returned in the experiment —
its Notes column re-bloated three times despite prose rules). The
log's own header carries the row discipline (~600-char Notes cap;
tail-only append matching) — `notes/check-log-rows.py` can be adapted
to gate it (see the log header). Distill recurring lessons into the
log's *Findings* section and promote stable ones into this playbook /
CLAUDE.md at phase close.

## Loop

1. Note HEAD and re-read notes/Phase$ARGUMENTS.md "Hand-off / next
   phase" — that's what the next commit should accomplish. **If the
   phase log carries a "next concrete commit" pointer in *both*
   *Current state* and *Hand-off / next phase*, treat *Current state*
   as authoritative** — that is the one per-slice subagents reliably
   update; the Hand-off copy drifts stale (it lagged by up to two
   slices in one sub-phase of the sibling repo). When they disagree, reconcile
   (and collapse the duplicate to a thin pointer so it can't drift
   again). If the next step is **research-shaped** — any of:
   - the hand-off flags recon-before-build;
   - 2+ consecutive leaf commits have fed a hard core not yet built;
   - 3+ consecutive commits are thin wrappers aliasing existing facts;
   - the next step is a **retirement/cleanup slice that 3+ prior
     slices deferred obligations into** (the sibling repo: 8 additive
     self-redirects piled a legacy surface into one slice; the recon
     decomposed it into 12 ordered sub-slices and surfaced pin debt
     that builds would have tripped over one at a time);
   - the hand-off says a step "needs the [X]-variant of [landed
     lemma Y]" and you cannot confirm that variant exists in tree
     (grep it — a missing variant is a hidden P≈3 prerequisite, not a
     "mechanical restate"); **conversely**, a claim that a fact is
     "only landed at the special case, needs generalizing" can be
     STALE — read the decl's ACTUAL signature before scoping a
     generalization build (a load-bearing "X is only at the special
     case" claim is a recon trigger until the signature confirms it);
   - the hand-off says "re-express / re-prove existing decl X
     *through* landed lemma Y" and you have not confirmed Y's
     **conclusion shape** can produce X's (read X's landed conclusion
     first — a bound-shaped brick cannot yield an ∃-witness decl; a
     route between mismatched conclusion shapes is a design error to
     settle by recon, not a build);
   - the hand-off calls an assembly **"pure instantiation"** and you
     have not confirmed brick-conclusion vs consumer-slot **levels**
     (see the P-rating calibration above);
   - a **build agent's own hand-off flags the next piece as
     genuinely-new** ("the real new lemma", "the genuine open design
     call") — that flag IS the recon trigger: recon the **route**
     before building the chain's prerequisites, which may serve a
     route the recon then dissolves (two leaves once lifted
     dead-route machinery a recon retired a dispatch later);
   - a decomposition rates an **index-family match** between two
     differently-sized index sets as "latitude" / "`Fin` arithmetic"
     — that is a **structural contract requirement**: confirm the
     cardinalities coincide *by a stated contract fact* before
     accepting the rating (a contract recording two known-linked
     quantities without the linking hypothesis is a latent gap that
     surfaces at the first consumer);
   - **recurring walls:** the same obstruction defeats 2+
     *structurally-different* fix attempts → suspect the wall is
     intrinsic to a shared DOWNSTREAM object (a frozen contract, a
     slot-override, a motive), not the varied upstream choice; recon
     THAT object before authorizing a third re-targeting (the tell:
     each fix changes the *upstream* construction yet hits the *same*
     named obstruction)

   — then the next commit is a **recon / design-pass**, not a build:
   dispatch the `recon` agent (read-only verdict or a docs/blueprint
   design-pass commit that decomposes the core into buildable leaves
   with exact signatures). **Match the recon shape to the question:**
   a *prose* design-pass is right for a faithfulness / decomposition
   question, and WRONG for a **route-composition** question ("do
   these specific Lean objects compose to produce goal X?") in the
   defeq-fragile zone — there, dispatch a **compiler-checked spike**
   (rescue §6) that builds the candidate composition, `sorry`s the
   gaps, and reports the exact kernel-checked residual goals (a crux
   once prose-mis-pinned 3–4×, including by a diverse-lens prose
   pair, dissolved in ONE spike). Recon is this workflow's
   highest-leverage move; trigger it **early**, before the next leaf
   (one phase burned ~4 leaf commits on an undischargeable core; the
   2-leaf trigger is the floor). **A research-shaped phase with no Lean
   at all does not run as a fan-out under this command**; it runs as an
   attack track (`HARNESS.md`), and the research-loop machinery this
   paragraph used to distil (label reservations, serial landing, the
   gap-map status object) is retired. **PENCIL's *State of (K)* gap map
   is still read with `python3 notes/gapmap.py` (`--list` / `--row` /
   `--label '(GR-15)'`), never `sed`/`grep`: one row is one
   22 000-character line.**
2. **Rate S/P/B and pick the rung per the Dispatch playbook** (above);
   the rung is carried by the **agent type**, not the `model`
   parameter — dispatch the matching rung-pinned variant
   (`phase-builder-{sonnet,opus,mythos,fable}` /
   `recon-{opus,mythos,fable}`), whose
   `model` frontmatter survives a SendMessage resume (dispatch-log
   F5). Do NOT pass the Agent tool's `model` parameter for these; the
   unpinned base types (`phase-builder`, `recon`) + `model` param
   remain only for off-map dispatches (e.g. a haiku probe), and those
   resume at the SESSION model (with no `model` param they also *start*
   there: Mythos under a Mythos session, which the param cannot name). Honor any standing rung override from
   the session-start check-in.
   **Pre-dispatch derivation guard:** when the next leaf builds on a
   prior phase's mirror definition with no upstream precedent, spend
   the few minutes deriving the leaf's statement against the
   definition **body** — docstrings are not evidence — and witness
   any surprise with `lake lean` before dispatching (this caught
   a faithfulness gap *before* any Lean was built on it, where three
   prior defects were each caught only after a landed commit). The
   guard extends to **transcribed proofs**: when a carrier / encoding
   decision is pinned, re-validate the transcribed proofs of the
   downstream nodes against the carrier (a recon is the cheap way) —
   a faithful *statement* can carry a proof that is false against the
   project's carrier. **A chapter-open's own inline statement
   corrections count as transcriptions for this guard**: a red node's
   statement is checked by no gate, so a plausible "correction" made
   while authoring the chapter can ride red through many clean slices
   (an unconditional `min(3,d)` rank form, "corrected" at a Phase-32
   chapter open past what the source actually uses, was refuted by the
   section's pre-build recon — dispatch-log 2026-07-11). Before the
   first build against any section of transcribed math, a pre-build
   recon of that section is the check that fires in time. **The guard's
   third face is a design PIN vs the phase's own recorded Blockers**: a
   leaf's pinned hypothesis / signature (from a design pass) can
   silently contradict a refutation the phase already recorded — before
   dispatching a build on a pinned leaf, diff its hypotheses against the
   phase note's *Blockers* + the design doc's recorded counterexamples,
   not just against definition bodies. A Phase-39 `hcard`-only L6b pin
   rode "UNCHANGED" through two recons while the note's own *Blockers*
   already recorded the triangle-hub mechanism refuting any
   `≤3`-closedHubNbhd feasibility criterion; it was refuted at first
   build contact by a bank-authorized spike (dispatch-log F10). No gate
   reads a pinned hypothesis against recorded prose. The rating
   step is the natural moment: you are already reading the hand-off's
   route.
3. Dispatch the Agent tool with the rung-pinned `subagent_type` from
   step 2 (`phase-builder-<rung>` for a routine build,
   `recon-<rung>` for a step-1 recon / design-pass),
   **un-named** (do not pass `name` — an un-named dispatch delivers
   its LANDED/BLOCKED summary + cost figures, synchronously or in its
   completion notification; a *named* dispatch routes to the async
   mailbox and surfaces only an idle notification. Reserve names for
   an addressable resume, rescue §2). The agent definitions are thin
   shells over `.claude/agents-core/{phase-builder,recon}.md` (edit
   discipline THERE, once — the variants must stay in sync only on
   the shell), and they pin the trailer model name; the invocation
   prompt carries only:
   - the task pointer: "Continue Phase $ARGUMENTS — do the next
     concrete commit per notes/Phase$ARGUMENTS.md 'Hand-off / next
     phase', then stop" (for a recon: the question, your verified
     findings motivating it, and the deliverable);
   - (base-type/param dispatches only) the dispatched model's display
     name for the trailer ("you are a <Model> agent, so the trailer
     is `Co-Authored-By: Claude <Model> <noreply@anthropic.com>`") —
     the rung-pinned variants carry this in their definition;
   - a **phase-open / phase-close** step gets a short prologue
     stating what is sanctioned (e.g. a user-adjudicated close shape
     — "closing now is sanctioned; do not re-litigate it") and what
     is out of scope ("the successor phase is NOT opened by this
     commit") — without it the agent must re-derive both, and either
     re-asking or over-reaching is bad;
   - optional playbook shaping blocks (coordinator-verified info
     only);
   - on a **build dispatch**, one F6 reminder line: "run ALL gate
     builds in the FOREGROUND with an explicit `timeout` — never
     `run_in_background`, never a Monitor wait, one `lake build` at a
     time." (Both agent cores already carry the mandate, but the
     in-prompt line is the validated cheap backstop — the park shape
     recurred 7× across three phases through two distinct paths, and
     prompted dispatches ran gates foreground; dispatch-log F6.)

   Don't pad the routine prompt or pre-load files beyond that — the
   agent definition + CLAUDE.md auto-loads carry the discipline, and
   duplication invites drift.

   **Cache keepalive.** In the SAME turn as the dispatch, arm
   `CronCreate({cron: "17,47 * * * *", prompt: "KEEPALIVE — if a
   dispatched agent has RETURNED and is not yet verified, start
   verifying it (loop step 4). Otherwise this is cache warm-up only: do
   NOT read files, run commands, or dispatch — reply with exactly:
   keepalive"})`; `CronDelete` its id at step 4. The conditional clause
   makes the cron a **loop restart** and not only a ping — it fires
   while the REPL is idle, which is the state a step-6 yield leaves it
   in (`notes/Harness-structure.md` D7.3, measured on the research
   loop; the machinery here is identical). A
   dispatch running past ~1h expires the session's 1-hour prompt
   cache and the next turn re-writes the whole prefix at 2× base
   input, where a ping is a 0.1× cache read that refreshes the timer.
   Cron fires only while the REPL is idle; skip the keepalive in
   overage (the TTL drops to 5 min there and no cadence catches it),
   and under autopilot (*Autopilot mode*: cron never fires under
   `claude -p`).

   **Continuation dispatch (same-arc slices).** When the next task
   directly continues the arc the previous dispatch just delivered —
   a recon commissioned to record its own accepted verdict, the next
   slice mirroring a template the same agent built, or a killed
   dispatch resuming over its own uncommitted work — the coordinator
   MAY resume that agent (SendMessage to the agentId in its return)
   instead of launching fresh: the intact context skips
   re-orientation and reuses just-verified route knowledge.
   Constraints: run the full step-4/5 verification tier on each
   returned commit *before* the next continuation message (a resume
   is a new dispatch for verification purposes); the agent's rung
   must be at-or-above the playbook mapping for the continued task
   (never continue a lower-rung agent onto a higher-mapped task) —
   a rung-pinned variant resumes at its frontmatter rung, while a
   base-type/param dispatch resumes at the SESSION model (dispatch-log
   F5: check session ≥ mapped rung before resuming those, else
   relaunch); cut
   over to a fresh dispatch when the arc changes or the agent
   degrades (compaction bailout, prose drift, off-spec deviations).
   Validated 2026-07-10 (Phase 30 RELAX: 7 continuations across one
   recon arc + one builder arc, zero defects, incl. a killed-dispatch
   resume — dispatch-log F4).

   **Resume and land (dispatch-log F43).** When a recon returns the
   whole build as a complete compiler-checked spike (no `sorry`,
   witnesses re-run by the coordinator), do not slice it into builder
   dispatches. First review it: statement faithfulness against the
   blueprint / source, a satisfying instance for every new predicate,
   and deletion hygiene. Then resume the recon to land the open and
   the build, one commit per coherent unit, each verified as usual. A
   partial spike is sliced as before. Slicing buys bounded damage from
   a failed proof, and a compiled spike has already bought that.
   Resuming also skips the coordinator's re-transcription into builder
   prompts, the loop's largest defect source (dispatch-log profile).
   The cost is the recon's context, re-read on every turn: Phase 40c's
   build half paid $37, mostly cache reads over 400–624k tokens. So
   when that context is already large (past ~400k) and what remains is
   transcription, hand the spike file to a fresh builder instead, with
   the recon's verdict and the PI's decisions in a scratch file: seven
   Phase-40 arcs ran this way with zero Lean rework, at 240–440k per
   build (dispatch-log F46).
4. Verify the return (`CronDelete` the keepalive job first).
   - **Mechanics:** `git log --oneline -3`, `git show --stat HEAD`,
     `git branch --show-current`. HEAD advanced past the noted sha;
     still on `master`; author `bryangingechen@gmail.com`; diff
     matches what the hand-off pointed at. A docs/blueprint-only
     commit (recon, design pass, decomposition, re-scope) is normal in
     a research-shaped phase — judge against the hand-off, not against
     "must touch Lean". (Wrong branch / author / trailer → rescue §1:
     a fixup, not a stop.)
   - **Docs gates (default mode, no flags; nothing else runs them):**
     commit touched a phase note → `python3
     notes/check-phase-note.py`; touched the gap map → `python3
     notes/check-gapmap-cells.py`. Exit 1 names the offending surface.
     A coordinator commit gated on any of them runs `if <gate>; then
     git commit …; fi`, never an `&&`/`||`/`;` chain (F55).
   - **"Gates green" is an attestation, not evidence.** The step-5
     gate always runs; apply the playbook's verification tier for the
     dispatched rung (full-diff read + `lake lint` + sorry-grep below
     top rung; everything re-run for a probe — a haiku once
     fabricated all three gates green).
   - **Sorry-grep the touched `.lean` files after every below-top-
     rung dispatch** regardless of what the return says — a LANDED
     return can omit a `sorry` the commit message discloses. Read the
     commit message body, not just the summary line. The converse
     also happens — **judge completeness from the diff, not the
     prose**: a post-compaction commit message can mis-describe
     *finished* work as partial, and the false belief propagates into
     the notes/blueprint; when message and diff disagree, trust the
     diff and repair the prose. A landed sorry is a failed
     verification → escalate per the playbook.
   - **Shape check:** when the hand-off pins the deliverable to a
     design verdict (a design-doc § pointer or named verdict), diff
     the landed statement against that section — motive strength,
     transport direction, consumed-vs-carried hypotheses.
     Mechanically clean commits have landed design-excluded shapes;
     only the section re-read caught them. A shape deviation = a
     corrective dispatch one rung up naming the verdict, never a
     discharge-on-top. Diff against the **pre-commit** design text
     (`git show <noted-sha>:notes/…`) — the builder edits the notes
     too, and a partially-delivered item can be rewritten to match
     what landed, silently dropping pinned sub-clauses. Same for
     **prose routes**: a red-node / deferred-route commit gets its
     route diffed against the canonical design § exactly like a Lean
     statement.
   - **Additive-successor check:** a slice that lands a unified
     successor for a node's existing declarations fails no gate when
     it skips the blueprint repin — confirm the superseded node's
     `\lean{...}` list gained the new name (or the repin debt is
     recorded), else the node silently pins only names scheduled for
     deletion (a recon caught one five slices later).
   - **Supersession-deletion check (the shape check's blind spot):**
     when the pinned verdict mandates **deleting or superseding** a
     decl, the shape check is incomplete until you confirm the decl
     is actually **gone — grep it**, and run the tree-wide
     deleted-name dual check (no *live* cross-reference survives in a
     surviving decl's docstring or a live mirror lemma; see the
     structural-edit gate in `CombinatorialRigidity/CLAUDE.md`
     *Forward-mode slices*). A build that adds the
     replacement but leaves the superseded decl orphaned passes gates
     *and* the statement-shape check; the deviation is an *absence*.
     Subagents under-apply this reliably — the coordinator's dual
     check is the load-bearing backstop. Fix with a follow-up cleanup
     (delete + re-pin + reword stale prose), not a discharge-on-top.
   - **Recon verdicts get reasoning scrutiny, not just mechanics** —
     a mechanically clean recon can be wrong, and building on it
     re-incurs the churn it was meant to end. Scrutinize hardest a
     recon that **dissolves or re-routes** a gap: confirm every
     *other* carried obligation still closes under the new route (a
     re-route can orphan a hypothesis the old route silently
     supplied). A **new gap** is usually cheaply verifiable — check
     it against the primary source (`.refs/`, REFS.md) and/or a
     one-line Lean witness *before* re-planning. **A verdict resting
     on "the residual follows from / generalizes landed lemma X" is
     the COORDINATOR's to verify on acceptance:** open X's *actual*
     statement and confirm the residual's object matches before
     building on it (an accepted "generalizes X" claim was once false
     because X was landed for a narrower construction — caught only
     by the next build, after a dead leaf). **Scrutinize a pin's
     named OBJECTS, not just its cited API names** — a design pass
     can name the right vertex set but the wrong *construction*;
     open the landed `def`/`theorem` of every construction the pin
     references and confirm the pinned object **is** that
     construction. A **route claim a build agent records in its
     hand-off** ("the next step must …") is a recon verdict in
     disguise — verify it against what the design doc *actually*
     proposed before dispatching a build on it (one such hand-off
     re-proposed a design-rejected route a fresh coordinator would
     have re-walked). When the design doc itself defers a shape
     ("pin at the X moment"), that moment IS the next dispatch — a
     design-settle pass, not a build; and if a deferred route's
     correctness depends on a *not-yet-built consumer's* obligations,
     settle the route against the consumer (read the consumer's
     hypotheses), not the leaf — a leaf plus a same-task pair once
     both validated a route *as a lemma* that the producer then
     BLOCKED on. **Same for a leaf's carried PRECONDITIONS:** before
     building a pinned leaf+consumer split, confirm the leaf's
     carried hypotheses actually hold for the consumer's objects (a
     brick once demanded a subgraph hypothesis incompatible with the
     producer's construction, forcing an inline + a dead leaf).
   - **An abstraction that defers the crux as a hypothesis is not
     progress on the crux.** When a build takes a genuinely-new fact
     as a hypothesis rather than proving it, the hard step is
     **relocated to the caller, not done** — often a legitimate
     slice, but re-flag the relocated obligation in the hand-off and
     **rate the next dispatch by the deferred math, not the
     plumbing** (the tell: a fact the design doc called
     "genuinely-new" appearing as an `h…` argument of a landed lemma
     — grep it, confirm where it is discharged). Four sharpenings
     from one downstream program, each a distinct failure surface:
     - a deferred-hypothesis leaf can land clean, correct, and
       axiom-clean yet be **unsatisfiable for the actual consumer's
       object** — signature-match + gates + decl-existence all pass;
       only a **satisfiability trace against the consumer's actual
       object** catches it. Run the trace before landing the leaf,
       not at the consumer's build.
     - a **new conditioning / well-formedness predicate** is unverified
       until something *instantiates* it: a by-construction theorem
       that only consumes it as a hypothesis says nothing about its
       satisfiability. At acceptance ask *what concrete instance
       satisfies this?* and hit the common graph shapes (degree-2
       vertices, dense bodies, `K₄`/`C₄`, the design doc's own test
       graphs) with a one-`lake lean` witness or a prose trace
       (dispatch-log F8: an unsatisfiable WF conjunct rode two
       gate-clean slices).
     - the trace must also hit a **kernel/architecture lemma's
       SHAPE**: a sound-but-too-strong-shaped kernel (e.g. a total
       partition / full-row-rank cert where the source states a
       subspace fact) costs the whole tower built on it — check the
       shape against the real object's *dimensions* at acceptance.
     - after a kernel is **reshaped to a weaker shape** (injection /
       `≤` / subset), check the feeder leaves don't re-impose the
       stronger one **through their proof APIs** (the tell: a leaf
       taking an `Equiv`/bijection where the consumer's signature
       takes a plain function/injection — instantiate the real index
       types and compare cardinalities).
     - a deferred GATE carried through a **cascade of GO spikes** is
       a red flag, not progress: each spike type-checks the gate-fed
       composition *vacuously* (the gate a free input). When a
       deferred gate survives >1 GO verdict, TRACE it to its producer
       and confirm the producer emits that exact object — the
       final source-the-gate build is otherwise the first real check
       (one cascade of five GO spikes hid a gate that turned out to
       be the exact negation of a landed perpendicularity fact).
   - **A large cost/size outlier is an early degradation signal.** A
     dispatch whose wall-time / tool-uses / diff-size runs far past
     the norm has usually *forced* a too-big task through — bloat,
     mid-proof `maxHeartbeats` resets, inlining instead of
     decomposing — rather than bailing per scope-to-fit. Scrutinize
     hardest (full warning scan, bloat/inline check) even when the
     agent attests green. For a correct-but-degraded artifact
     (compiles, axiom-clean, matches the pin): repair the warnings +
     flag a refactor — keep the correct math, don't accept the
     warnings, don't revert correct work. (Mid-dispatch, an
     hours-long wedge on one proof is the elaboration wall →
     rescue §7.) One benign shape to rule out first: a slice whose
     spec **mandates per-fact re-verification** (git-verify every
     sha/date, render-inspect the PDF) runs legitimately heavy —
     judge the outlier against the slice's verification mandate
     before suspecting degradation (six Phase-29 prose slices ran
     250–330k tokens each, all clean).
   - **Attestation-before-evidence** — notes that pre-claim a gate
     result written before the run finished — is the same offense
     class as a fabricated gate claim even when the gate later
     passes: repair the prose and record it in the exception log.
   - Re-read the updated "Hand-off / next phase". (Returns with
     neither LANDED nor BLOCKED, killed dispatches, plan-label
     deviations → rescue §§2–4.)
5. If the commit changed any `.lean` file: `touch` the changed file(s)
   (cached modules don't re-emit warnings), then `lake build
   <the changed module(s)> 2>&1 | grep -E 'warning:|error:'` — build
   the module(s) the commit *touched* (the leftmost active phase
   file, **or a new file the commit added** — a new downstream file
   is rightmost, not "leftmost"), so warnings re-emit.
   **Warning-clean, not merely green** (a sorry'd skeleton once rode
   a green-but-warning build onto master). Red or warning-bearing →
   stop and surface. Skip for docs-only commits. (Run the gate in the
   foreground, or — if backgrounded to read the diff in parallel, with
   the Bash tool's `run_in_background`, **never a shell `&`**, which no
   notification reports and no task stop reaches (a step-5 build used
   one, 2026-10-22) —
   **wait for its completion notification**; re-reading an unchanged
   background-output file is a wasted call.)
6. One sentence to the user: clean handoff, or the specific concern.
   **It is a sentence, not a yield** — before ending the turn, check
   whether another dispatch has already returned, and if one has, go
   straight to step 4 for it (D7.3).
   Surface **phase-boundary decisions** — early close, sub-phase
   split, a change to what "phase close" means — with a concrete
   commit-count estimate rather than deciding unilaterally.
7. Stop and surface on any of the following. Under autopilot, each stop
   ends the session with a status (*Autopilot mode*).
   - ROADMAP Status shows Phase $ARGUMENTS closed (the subagent ran
     the phase-close checklist). For a **sub-lettered** phase,
     "closed" is the umbrella cell showing this sub-phase done + the
     next sub-phase named — the umbrella row STAYS in-progress; see
     `PHASE-BOUNDARIES.md`'s sub-phase-close carve-out. After a
     user-approved mid-session close-and-split, confirm with the user
     before resuming the loop on the successor phase.
   - BLOCKED return; or HEAD didn't advance — **but salvage the
     return's route findings into the hand-off first** (a reverted
     attempt's verified route map survives only if the coordinator
     moves it), and check for a within-workflow resolution before
     stopping (a sizing-shaped BLOCKED is the step-1 design-pass
     trigger, not a stop — rescue §5). **When the BLOCKED is an
     obstruction verdict that would force a contract / architecture /
     foundational-def re-shape STOP, run a compiler-checked DECISIVE
     recon — "does ANY non-X alternative route exist?" — BEFORE
     surfacing the STOP.** The coordinator's own prose obstruction-
     reasoning is as unreliable as a build agent's in the
     defeq-fragile zone (one coordinator leaned in prose toward a
     re-shape STOP that a decisive recon overturned — the dead end
     was on one path only). Confirmed-blocked AFTER the decisive
     recon → then surface, with estimates.
   - A recon flags a decision for **user adjudication** (e.g. a
     carried hypothesis or motive change) — present the options with
     estimates; don't pick unilaterally.
   - Suspicious diff: unexpectedly large, unrelated files, or the
     step-5 gate red.
   - **Memory pressure:** a `BLOCKED: memory pressure` return, or a
     dispatch or step-5 build of your own denied for memory pressure.
     It is not a task block: no escalation, no next task; the
     machine needs the user (`CombinatorialRigidity/CLAUDE.md`,
     dispatch-log F49).
   - The agreed run cap (default 10) reached since the user last
     checked in.

Other dispatch shapes — the **cleanup-round** scoped no-git editor,
the **no-dispatch** coordinator-authored commit (decision records,
adjudications, postmortems), the **source-verification recon**, the
**compiler-checked spike** and its salvage-resume — are in rescue §6.
