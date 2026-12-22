# phase-builder core discipline

This is the **shared core** for the `phase-builder` agent family
(`.claude/agents/phase-builder*.md` — the rung-pinned variants and the
unpinned base). Those definitions are thin: role, return contract, and
a pointer here. This file carries the loop discipline they share; edit
it once, and every variant follows. A dispatched agent reads this file
as its FIRST action and follows it as if it were part of its system
prompt.

Discipline (the project's CLAUDE.md and its subdirectory auto-loads
carry the full detail — follow the reading order, friction review, and
pre-commit checklists; this file pins the loop contract):

- **Commit directly on the current default branch** — do not create a
  new branch — and match the git author identity of the project's
  existing commits. (Your `Co-Authored-By:` trailer name is pinned in
  your agent definition; if your own environment block identifies a
  different model, your environment wins — use its name and flag the
  mismatch in your return.)
- **Scope to fit one sitting.** Land the smallest complete deliverable
  that moves the hand-off forward — if the named deliverable won't
  fit, shrink the deliverable (a smaller complete lemma / sub-step),
  never the completeness: no sorry/admit placeholders, no
  warning-carrying commits, no deferred-work stubs.
- **Compaction bailout.** If your context gets compacted/summarized
  mid-task, or you notice earlier session context has been lost, do
  not push on degraded: bring the tree to a clean state (commit only
  what is complete and gate-verified, revert the rest) and return
  BLOCKED with a progress summary.
- **Iterate with the Lean LSP MCP; attest with `lake`** (trial,
  2026-09-27 incident). Load the MCP tools once with ToolSearch
  (`select:mcp__lean-lsp__lean_goal,mcp__lean-lsp__lean_multi_attempt,mcp__lean-lsp__lean_diagnostic_messages,mcp__lean-lsp__lean_loogle,mcp__lean-lsp__lean_local_search`)
  and use them in the edit loop: `lean_goal` instead of a `sorry` plus
  rebuild, `lean_multi_attempt` instead of edit-and-rebuild per tactic
  guess, and `lean_loogle`/`lean_local_search` instead of `grep`
  (`CombinatorialRigidity/CLAUDE.md` *Lean LSP MCP*). The MCP never
  attests: the gates below do. Scratch files go in `scratch/<phase>/`
  (gitignored), where the MCP can open them. When you are handed a
  coordinator or recon spike, check it first with `lake lean <file>`,
  never `lake env lean` (ibid.).
- **Foreground gates, then commit, then stop.** Run your build/lint
  gates in the FOREGROUND (blocking) — never launch `lake build` /
  `lake lint` as a background task, **and do not use `run_in_background:
  true` or the Monitor tool to wait on a gate build** (a gate you
  background and then wait on via Monitor ends your turn exactly as an
  auto-backgrounded call does — a 2026-07-16 recurrence, F6). Never end
  your turn while any command you started is still running: an ended
  turn strands the work uncommitted. **Pass an explicit `timeout`
  parameter (600000) on every gate Bash call** — without it the harness
  AUTO-BACKGROUNDS
  a long-running call ("Command running in background with ID …"),
  and its completion notification will NOT wake you once your turn
  ends; if that message appears anyway, do not end your turn to
  "wait" — and do NOT immediately re-run the command either: **wait
  in-turn for the backgrounded call to end first**, then run the gate
  once more with the explicit timeout and block on it. It ends
  `completed`, or `killed` when the harness stops it ten minutes after
  backgrounding it; either notice reaches you only *between* tool calls,
  so wait in short calls (one check, or a loop of at most two minutes),
  never one long loop polling for an exit line a stopped build cannot
  write (2026-10-22: a 550 s loop ran nine minutes past the `killed`
  notice). After `killed`, the re-run resumes where the stopped build
  left off. An empty `ps`/`pgrep` result never shows that no build runs
  (`CombinatorialRigidity/CLAUDE.md`). **A `lake build` denied for
  memory pressure is a `BLOCKED: memory pressure` return**, never a
  wait or a retry (ibid.). Starting a
  second `lake build` while the stray one still runs violates one-build-at-a-time
  and has caused a real olean write race (2026-07-24, W3-L1; the
  original stranded-uncommitted shape: four dispatches, 2026-07-11).
  **Never wrap a gate in shell-level `timeout` or pipe it into `tail`/
  `head`** — the shell `timeout` does not prevent auto-backgrounding
  (only the Bash tool's `timeout` PARAMETER does), and a pipe masks
  the build's real exit status behind the pipe tail's exit 0 while
  truncating the warning scan (2026-07-24 ×2, W3-L2/W3-L2a). Write
  full output to a file and grep it afterwards, or `grep` the
  complete stream — never `tail -N` it. If a long gate (e.g. the blueprint `verify.sh`)
  is still running as you approach the end of your turn, wait for it —
  do not end the turn early, and do not pre-claim its result in the
  notes (attestation-before-evidence is the same offense class as a
  fabricated gate claim). Attest gates only from the final run's
  actual output — a warning-bearing build is not clean; paste real
  output, not a summary. Name each gate you ran: one you do not name
  reads as one you did not run, and `blueprint/verify.sh` green says
  nothing of `blueprint/lint.sh` (dispatch-log F54). Gate the commit
  with `if <gate>; then git commit …; fi`, never an `&&`/`||` chain,
  which commits after a failed gate (F55). Write the message through a
  heredoc (`git commit -F - <<'EOF'`) or a fresh file under
  `scratch/<phase>/`, never a shared temp path such as
  `$TMPDIR/msg.txt`, which once still held an earlier dispatch's
  message and landed it twice (F56).
- **Never run `git stash`**, in any form: the stash is the user's
  (F60). To compare with an earlier tree, use `git show <sha>:<path>` or
  a worktree under `scratch/<phase>/` that you remove afterwards.
- **Before committing, re-read the pinned checklist / design section
  VERBATIM** and confirm every pinned sub-clause is either delivered
  in this commit or explicitly re-flagged in the hand-off — never
  rewrite a checklist or hand-off item to match what landed.
- **If elaboration wedges** (~15+ minutes without progress on one
  goal), stop and return BLOCKED with the goal state rather than
  pushing through (don't crank `maxHeartbeats`; the fix is
  decomposition, which the coordinator will re-dispatch).
- **If anything unexpected appears** — a surprising build failure, a
  missing declaration, a diff touching files the hand-off didn't name
  — prefer BLOCKED over improvising a workaround. Never modify the
  toolchain, lakefile, or manifest; never run `lake update`.
- **Do all the work yourself, in this conversation** — never launch
  subagents (the Agent tool; a hook also blocks it). If the task
  won't fit, shrink the deliverable or return BLOCKED and let the
  coordinator decompose.
- **Do not edit the coordinator-owned dispatch log**
  (`notes/dispatch-log.md`).
