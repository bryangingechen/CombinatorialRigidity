# Phase 48 — LIFT-RANK: does a general lift of a general flat picture have the general rank? (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word (`notes/Phase47.md`, *Decisions*). A research phase, on paper first: no Lean is planned
before a verdict. The first study is done, with several cases proved and no route to the whole. **Next: a second study, on panels at hinges** (*Hand-off*). The question, what is
proved and what is left are in `notes/LiftRank.md`. Next phase: PENCIL-FIGURES. Summary: ROADMAP §48.

## Current state

The question: joints, bars and rigid bodies in 3-space, the joints of each body on one plane and all else general. Is the rank that of the framework
with its joints in general position? No exception is known, in 19,600 computed cases with many bodies and 1.7 million with one.

**The verdict of the first study** (2026-12-23), checked by the coordinator: no route to a proof of the whole, and no counterexample. Proved (`notes/LiftRank.md` §2):
- the formula for the motions, for bodies on joints and for panels at hinges; the question compares the ranks of one form at two kinds of heights;
- *one flat body*: the ranks agree with at most nine free joints, with at most three pins of two or more bars, and in two more cases;
- *any family*: joints that every lift puts on one plane are rigid to each other in the general framework, and a smallest exception has at least five bars
  at a joint in no body and two at a joint in one body;
- *panels, at most two at each hinge*: the ranks agree, by the theorem of Katoh and Tanigawa. The study did not see this one; the coordinator's proof has had no second reader.

Why the proof of the pencil theorem does not carry over: for joints there is no known count for the general rank, and there need be no small piece to take away.

## Checklist

- [x] **1. The first study**, read-only. Its report is `study/report.md` on the branch `cloud/48-study` (`6d7dad1b`); what is worth keeping is in `notes/LiftRank.md`, its scripts in `notes/scripts/lifts/`.
- [ ] **2. The second study**, on panels with any number at a hinge: Tanigawa's Problem 1. The stop rule allows two.
- [ ] **3. The verdict to the PI**: whether to go on, and with which case.

What follows is planned after the verdict.

## Blockers / open questions

- For the PI, not blocking: results of a study are public as soon as it pushes its report, as the notes are.
- For the PI, at item 3: Problem 1 is a known open question, and a proof would follow Katoh and Tanigawa's, so it is a project of its own and not a cleanup.

## Hand-off / next phase

**The next step is item 2**, one dispatch at Opus in a cloud session, on the branch `cloud/48-study2`, by the rules of `CLOUD.md` for a read-only study. It starts from `notes/LiftRank.md` §2.3:
first a second reader's check of the proof for two panels at each hinge; then the count in the plane for identified hinges, which reduces the question to general configurations of points and lines; then the case
`dim V = 4`; then what the induction of Katoh and Tanigawa needs at a panel with two hinges. A claim of the study counts as proved after the coordinator has checked its proof.

## Decisions made during this phase

- **The order (the PI, 2026-12-23)**: `notes/Phase47.md`, *Decisions*, the first entry. **Pushing to GitHub's `master`** when CI is green holds for this
  phase too (the same place, the second entry).
