# Phase 48 — LIFT-RANK: does a general lift of a general flat picture have the general rank? (work log)

**Status:** in progress, opened 2026-12-23 at the PI's word (`notes/Phase47.md`, *Decisions*). A research phase, on paper first: no Lean is planned
before the first study's verdict. **Next: the study** (*Hand-off*). The question, what is proved and the plan are in `notes/LiftRank.md`. Next phase:
PENCIL-FIGURES. Summary: ROADMAP §48.

## Current state

The question: joints, bars and rigid bodies in 3-space, the joints of each body on one plane and all else general. Is the rank that of the framework
with its joints in general position? No exception in 19,600 computed cases (`notes/Origami.md`, *A study before the open*), nor in 122,000 with one
flat body (`notes/LiftRank.md` §2.1).

Proved so far (`notes/LiftRank.md` §2): over a general picture `q` in the plane, one formula gives the motions at a lift and the motions of the general
framework. It has the stresses `S(q)` and the lifts `V(q)`, both spaces of the plane, and for heights `a` the form `M(a)`, `(w, z) ↦ w(a, z)`, on them. So
the question is whether `M(a)` has the same rank at a general lift as at general heights. For one flat body, a smallest example with two different ranks has at
least five bars at every free joint and exactly five at six or more, and what can go wrong at such a joint is one of two conditions (§2.1).

## Checklist

- [ ] **1. The first study**, read-only, on questions 0 to 3 of `notes/LiftRank.md` §3. Its report is a file on the branch `cloud/48-study`.
- [ ] **2. The verdict**, by the coordinator after checking the study, to the PI: a route to a proof, a proof in one case only, or neither.

What follows is planned after the verdict.

## Blockers / open questions

- For the PI, not blocking: results of a study are public as soon as it pushes its report, as the notes are.

## Hand-off / next phase

**The next step is item 1**, one dispatch at Opus in a cloud session, by the rules of `CLOUD.md` for a read-only study. The study starts from
`notes/LiftRank.md` §2 and takes the questions of §3 in order: one flat body, from §2.1; which steps of the pencil proof use that the bodies are closed
neighbourhoods; how to compare the two ranks without a count in space; the formula for hinges. A claim of the study counts as proved after the
coordinator has checked its proof, and a computation is given with its script.

## Decisions made during this phase

- **The order (the PI, 2026-12-23)**: `notes/Phase47.md`, *Decisions*, the first entry. **Pushing to GitHub's `master`** when CI is green holds for this
  phase too (the same place, the second entry).
