# cloud-worker: what changes when a build agent runs in a cloud session

Read `.claude/agents-core/phase-builder.md` first and follow it. You are a main session on a cloud VM and
not a subagent on the user's machine, so these rules replace the ones there that they contradict. The
coordinator's side is `CLOUD.md`.

- **Your branch is the one your prompt names** (`cloud/<phase>`), never `master`: a push to `master`
  publishes the site. Your clone starts on `master`, which may be older, so before you read anything else:

      git fetch -q origin <branch> && git checkout -q -B <branch> origin/<branch> && git log -1 --oneline
      bash scripts/cloud-setup.sh              # with --blueprint if the task touches blueprint/

  Then read `CLAUDE.md` and the two core files from the branch, whatever your session loaded at its start.
  If a step of the setup fails, return `BLOCKED: setup`, with the last lines of its log. Never build
  Mathlib from source.
- **Start the first `lake build` at once, in the background**, and read while it runs: this library and
  `Matroid` have no prebuilt files here. It is the only build that may run in the background. Don't edit a
  `.lean` file before it has finished.
- **Wait inside your turn.** Nothing wakes you after your turn ends. A foreground call ends after ten
  minutes at most: run a longer gate in the background, its output to a file with a last line that gives
  the exit code, and wait with calls such as `sleep 240; tail -2 <file>` until that line is there.
- **Nobody can answer a question.** A decision that is the PI's is a `BLOCKED` return that puts the
  question, with a recommendation.
- **Author**: `git -c user.name='Bryan Gin-ge Chen' -c user.email=bryangingechen@gmail.com commit …`, as
  `CLAUDE.md` has it. The VM's default is another author. The trailer names your own model.
- **One commit, pushed once every gate is green**: `git push origin HEAD:refs/heads/<branch>`. The push is
  what the coordinator waits for, so push nothing unfinished. A prompt that names several commits gets them
  one at a time, in its order: gates, commit, push, and only then the next. If one is blocked, stop there.
  If a push is refused because the branch moved, fetch, rebase, run the gates again, push. Never force.
  Push no other branch but the one for long results (below), open no pull request or issue, and send no
  notification.
- **At your stop time** (a clock time in UTC, in your prompt), with the gates not green: push nothing to the
  branch, and return `BLOCKED` with what is done and what is not. The VM is thrown away, so push the patch and
  the findings as the last point says; what you don't push or return is lost.
- **Not here**: `.refs/` (the reference PDFs), `CLAUDE.local.md`, `scratch/` and the coordinator's
  conversation. A task that needs one of them says so in its prompt, or is `BLOCKED`. The Lean MCP may be
  missing; `lake lean <file>` does the same checks.
- **The return** is your last message, under 900 characters, as the coordinator reads it from a log that
  cuts longer ones: `LANDED <sha>: <summary>` (a line for each commit) or `BLOCKED: <reason>`, then one line
  for each gate with its result, then what the coordinator should look at. That log may show nothing of your
  earlier messages, so put no result only there.
- **What doesn't fit in the return is a file that you push**, never a message: a study's report with its
  scripts, or the patch and the findings of a `BLOCKED` task. Commit it as `study/report.md` (or
  `study/blocked.md` with `study/wip.patch`) on the branch that your prompt names for it, or else on
  `cloud/<phase>-blocked`, and give the branch and the sha in the return. That branch is never merged, needs no
  gates, and is public: no path of a machine, no secret.
