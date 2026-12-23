# CLOUD.md: dispatching a phase's build agents to cloud sessions

Read on demand, by a coordinator whose dispatches run in the cloud. The PI asked for this on 2026-12-22,
while other work loads the Mac: "instead of running subagents on this machine (which is under heavy load
from other tasks), let's try and dispatch them in the cloud". The coordinator stays local and runs no
`lake` command; `/coordinate-phase` holds, with the changes below. The worker's side is
`.claude/agents-core/cloud-worker.md`.

## What works, and what looks as if it did

- **Scheduled tasks work**: the `RemoteTrigger` tool, one task for each dispatch.
- **`Agent` with `isolation: "remote"` does not.** The tool takes the parameter, reports a normal launch,
  and runs the agent on this machine in a git worktree (tested 2026-12-22: `uname` said Darwin). Don't use it.
- `claude --cloud` starts a session only from an interactive terminal.

## The setting

- **The environment** needs the Lean hosts that `scripts/cloud-setup.sh` names, so one with full network access
  is simplest. Ids belong to an account, and this repository is public: the id is in the untracked
  `CLAUDE.local.md`, and the `schedule` skill lists the account's.
- **The branch** is `cloud/<phase>`, such as `cloud/45d`. Workers clone from GitHub, so what is not pushed
  does not exist for them. The repository is public, and so is the branch. It deploys nothing. `master` is
  pushed only at the PI's word.
- **Where SSH fails** (a sandboxed session can neither read the key nor reach its agent), fetch and push with the
  login of `gh`, for one command and with no change to a git config (the PI, 2026-12-22):
  `git -c url."https://github.com/".insteadOf="git@github.com:" -c credential.helper= -c credential.helper='!gh auth git-credential' push origin …`
- **No connectors**: every task is created with `clear_mcp_connections: true`; otherwise the account's
  connectors are attached to a worker that has no use for them.

## The loop, where it differs from `/coordinate-phase`

1. **Before a dispatch**: the hand-off is committed locally, and `cloud/<phase>` is at that commit
   (`git push origin master:cloud/<phase>`, a fast-forward). Nothing the task needs is only in this
   conversation, in `.refs/`, or in `scratch/`.
2. **Dispatch** (step 3): `RemoteTrigger` `create`, in the shape below. The rung is the `model` field:
   `claude-opus-5-6`, `claude-sonnet-5-6` or `claude-mythos-5-2`. No keepalive cron and no `Agent` call.
3. **Wait**: `scripts/cloud-wait.sh cloud/<phase> <sha> <minutes>` with `run_in_background`. It ends when
   the branch moves. If the time runs out first, read the run: `list_runs`, then `get_run_log` (a `BLOCKED`
   return doesn't move the branch; what it found is on the branch that the return names). A running session
   cannot be stopped from here, hence the stop time.
4. **Verify** (steps 4 and 5): `git fetch origin cloud/<phase>`, then read the return in `get_run_log` and
   the diff `<sha>..origin/cloud/<phase>`, with the tier of the rung. These run on the Mac, in seconds:
   `blueprint/lint.sh`, `scripts/check-docstring-labels.py`, `notes/check-phase-note.py`, the sorry-grep.
   The build is not run on the Mac. Its independent check is CI on the branch, on GitHub's machines and free
   for a public repository: `gh workflow run push_pr.yml --ref cloud/<phase>`; it builds, lints, and compiles
   the blueprint with `checkdecls`, and deploys nothing. Count `warning:` in its log, as it does not fail on one.
5. **Land**: `git merge --ff-only origin/cloud/<phase>` on the local `master`. A commit that fails the
   verification stays on the branch and gets a corrective dispatch, as on `master`.

One dispatch at a time, as in the command: two workers on one branch pay for each other's rebase with
another full build. **Several commits in one dispatch** are allowed for small, settled tasks that follow one
another, as each new session pays for its own setup and first build: the PI agreed on 2026-12-22, for 45d's
rename, directory move and deletions. The rule of one commit (dispatch-log F53) was measured where builds start
warm. Verify each as it is pushed.

**A read-only study** (a recon) may run beside a worker. It changes no tracked file, and **its report is a file
that it pushes**: one commit with `study/report.md` and its scripts, on a branch of its own, `cloud/<phase>-<study>`,
which is never merged. Its prompt names the branch, and allows that push and no other. Its last message is the
return: the verdict in under 900 characters, and the sha.
- *Wait and read*: `scripts/cloud-wait.sh cloud/<phase>-<study> <the sha it starts from> <minutes>` ends when the
  branch appears; then `git fetch origin cloud/<phase>-<study>` and `git show FETCH_HEAD:study/report.md`.
- *Keep*: what is worth keeping goes into the notes on `master`, after the coordinator has checked it.
- *Tried* (2026-12-23): 48's first study pushed `cloud/48-study` and nothing else, and its report was complete.
- *Private* (the PI, 2026-12-23): **a study does not push to this repository**, where every branch is public. It pushes to a
  private copy with the same history, which is the only repository in its `sources`; its name is in the untracked `CLAUDE.local.md`.
  `CLOUD_URL=<its url> scripts/cloud-wait.sh …` waits for it. Nothing of a report comes into this repository before the PI has
  said so: `.githooks/pre-push` refuses a push to `origin` with a commit that only the private copy has.

**Never ask for a result in messages before the last one.** Until 2026-12-22 this file asked a study for numbered
parts with a Bash call between them. The first study sent twelve; `get_run_log` showed the last, and a bare
`[thinking]` in place of the others. The PI had to fetch the report by hand, and its scripts were only on the VM.

## The shape of a task

```json
{"name": "CombinatorialRigidity 45d: <task>",
 "run_once_at": "<UTC, two minutes ahead; run date -u first>",
 "clear_mcp_connections": true,
 "job_config": {"ccr": {
   "environment_id": "<the id, from CLAUDE.local.md>",
   "product_surface": "PRODUCT_SURFACE_CODE_REMOTE",
   "session_context": {
     "model": "claude-opus-5-6",
     "sources": [{"git_repository": {"url": "https://github.com/bryangingechen/CombinatorialRigidity"}}],
     "allowed_tools": ["Bash", "Read", "Write", "Edit", "Glob", "Grep"]},
   "events": [{"data": {"uuid": "<fresh v4 uuid>", "session_id": "", "type": "user", "parent_tool_use_id": null,
     "message": {"role": "user", "content": "<prompt>"}}}]}}}
```

The prompt, with the shaping blocks of the playbook after it:

> You are a cloud build worker on CombinatorialRigidity, on the branch `cloud/45d`. First run
> `git fetch -q origin cloud/45d && git checkout -q -B cloud/45d origin/cloud/45d`, then read
> `.claude/agents-core/cloud-worker.md` and `.claude/agents-core/phase-builder.md` and follow them.
> Continue Phase 45d: do the next concrete commit of `notes/Phase45d.md`, *Hand-off / next phase*, then
> stop. Stop time: <HH:MM> UTC today, <date>.

`Agent` is not in the tools: a worker does its own work, as `block-nested-agent.sh` has it locally.

## What a session costs

Measured 2026-12-22 on `f585ef0e`, on the VM of 4 cores, 15 GB of memory and 48 GB of free disk:

| Step | Time |
|---|---|
| elan and the toolchain; Mathlib's prebuilt files | 14 s; 79 s |
| TeX and graphviz; `blueprint/.venv` (beside the first) | 120 s; 34 s |
| the first `lake build`, 194 modules of the project compiled, no warning (beside the TeX steps) | 580 s |
| `lake lint` | 18 s |
| `inv bp`, the PDF | 139 s |

So a worker has a warm tree about 12 minutes after its start. `jq`, `perl` and `uvx` are on the VM.

The first worker, the same day (Sonnet, 33 turns, 36 minutes, three commits): `scripts/cloud-setup.sh --blueprint` took
2 minutes, and the build beside the reading 8. All the gates of a commit, `blueprint/verify.sh` with `inv web` and
`checkdecls` among them, took 9 minutes where nearly every module of the pencil proof rebuilds, and 3 for the deletions in
six files. CI on the branch takes 9 to 12 minutes, so the coordinator has it for one commit before the next is pushed.

**One `lake` at a time on the VM too.** `scripts/blueprint-deps.py` runs `lake` itself. The first worker of Phase 47 started it
beside its first `lake build`, which then failed on a missing `.olean`; the second build cost 10 minutes. So the audit waits for the build.

## Usage

Workers, this session and every other session on the account draw on the same limits, and other sessions may
dispatch too. A running worker cannot be stopped from here, so the control is at the dispatch.

- **Before each dispatch**: `python3 .claude/scripts/session-usage.py limits`, and `RemoteTrigger` `list` for
  the starts of other sessions that are scheduled or still running (`last_run.status` is `PENDING`).
- **The line** is the playbook's (*Session-budget check*): above about 80% of either limit, start nothing
  beside what runs, unless the reset is under an hour away.
- **Tell the other coordinator**, where `ListAgents` shows it: one line with `SendMessage`, the names, the start
  times in UTC and the model. Local sessions see each other only if their sandbox allows the sockets.
- **After each run**: a row here if its cost can be read, with what else ran meanwhile.

| Run | 5-hour window | Week | Beside it |
|---|---|---|---|
| the probe (Sonnet, 18 minutes, 6 turns) | 36% to 41%, not clean | 6% to 6% | this session, and up to three other workers |
| 45d's three commits (Sonnet, 36 minutes, 33 turns) | 45% to 62%, not clean | 7% to 9% | this session's checks, and an Opus worker of another project |
| 46's item 1, 590 lines of Lean and a node (Opus, 19 minutes, 47 turns) | 16% to 26%, not clean | 16% to 17% | this session's checks, and perhaps another project |
| 46's items 2 and 3, two commits (Opus, 21 minutes, 49 turns) | at most 38% at the end, start not noted | 19% at the end | this session's checks |
| 46's items 4 and 5, two commits, 900 lines of Lean fewer (Opus, 30 minutes, 91 turns) | 44% to 58%, not clean | 20% to 22% | this session's checks, and two other projects |
| 46's items 6 and 7, three commits, 700 lines of Lean and three nodes (Opus, 28 minutes) | 58% to 70%, not clean | 22% to 24% | this session's checks and a commit of its own, and another project |
| 46's item 8, one commit, two theorems and two nodes (Opus, 18 minutes, 40 turns) | 2% to 10%, not clean | 29% to 30% | this session's checks, and two other sessions |
| 46's items 9a and 9b, two commits, the last Lean changes and the close (Opus, 21 minutes, 78 turns) | 14% to 31%, not clean (24% when 9a was pushed) | 30% to 32% | this session's review, and two other sessions |
| 47's items 1 and 2, two commits, 728 lines of Lean fewer (Sonnet, 41 minutes, 53 turns) | 0% to 11%, not clean | 38% to 40% | this session's reading, and three or four workers of another project |
| 47's items 3 and 4, two commits, 178 lines of Lean fewer (Sonnet, 20 minutes, 38 turns) | 11% to 17%, not clean | 40% to 41% | this session's review, and an Opus worker of another project |
| 47's item 5, one commit, 158 lines of Lean fewer and five nodes restated (Opus, 25 minutes, 47 turns) | 18% to 25%, not clean | 41% to 42% | this session's review, and four Opus workers of another project |
| 47's item 6, two commits, 787 lines of Lean fewer (Opus, 39 minutes, 85 turns) | 28% to 37%, not clean | 42% to 43% | this session's review, and workers of another project |
| 47's item 7, one commit, 204 lines of Lean fewer (Opus, 20 minutes, 36 turns) | 37% to 41%, not clean | 43% to 44% | this session's review |
| the check at 47's close: the axioms, and a read of one chapter and of every changed passage (Opus, 16 minutes, 36 turns) | 42% to 49%, not clean | 44% to 45% | this session's work, a rename and the close among it |
| 48's first study, read-only, a report and four scripts (Opus, 21 minutes, 44 turns) | 0% to 10%, not clean | 46% to 47% | a Mythos worker and three Opus workers of another project |
| 48's second study, read-only, a report and a script (Opus, 21 minutes) | 12% to 17%, not clean | 47% to 49% | this session's review, and a Mythos worker of another project |
