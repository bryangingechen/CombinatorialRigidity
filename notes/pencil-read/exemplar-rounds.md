# The exemplar's six rounds: the PI's comments on `pencil-reduction.tex` (Phase 45d, item 2)

Moved from `notes/Phase45d.md` *Decisions* on 2026-12-03, after the first stop was passed. The
entries are as the work log had them, in its order: nothing is edited, shortened or paraphrased,
and the PI's words are the PI's. They cover the six rounds of 2026-11-20 to 2026-12-02, the PI's
words on scheduling at the fifth round, and the sign-off. Each round's rule is in
`blueprint/AUTHORING.md`, principles A, D and F.

The file has two uses: it is the record of the first stop, and it is given, with
`pencil-reduction.tex`, to the second reader of each rebuilt chapter (`notes/Phase45d.md`,
item 11), who reads for what these rounds found.

- **Item 2, the PI's first comment (2026-11-20): an induction states its base cases first.** The
  PI: "usually when induction principles are stated, the base cases are put up front, right?" and
  "Maybe it would help to use variables / symbols for the number of bodies and number of edges?
  (Both here and throughout perhaps)". So `thm:pencil-reduction` has two base cases (at most two
  bodies; simple and two-edge-connected), then three steps (loop, cut, parallel edges), each a
  full sentence, with "smaller" said by `|V(G)|` and `|E(G)|`, plain `\item`s cited (1) to (5),
  and a table of case, lemma and smaller multigraphs. The overview's proof and figure follow,
  departing from design doc §5.3's order. The pattern for the later chapters' inductions.
- **Item 2, the PI's second comment (2026-11-20): a reader can tell where each section is going.**
  The PI: "The subsection "Moving one side of a cut" comes directly after the explanation of the
  induction, however it's not clear where that is used" and "we should ensure that a reader can
  tell where each section is going and how it fits into the whole." So the chapter has one
  subsection for each case, titled and ordered as `thm:pencil-reduction` numbers them, each
  opening with what its case uses and builds; the two moving lemmas sit in the cut's subsection,
  and the chapter's opening gives the order. No node's text, pin or `\uses` changed, and the
  overview needed no edit. The rule: `blueprint/AUTHORING.md` principle F, *Where it is used*.
- **Item 2, the PI's third round (2026-11-24): "mutually incident".** The PI, of the sentence at
  `pencil-theorem.tex:1297`: "I don't understand this sentence, which seems to be missing some
  words". Of a proposed definition: ""the cross-incidences of $uv$ hold" still feels obscure.
  This is a property of uv in the embedding, right? Can we come up with a better term or choose
  another verb here?" Of the adjectives offered, "cross-incident" and "mutually incident": "OK, I
  think I like "mutually incident" even better actually." So the term is an adjective of two
  bodies, and it replaces the "cross-incidences" that design doc §5.2's glossary kept.
  Applied (the next entry).
- **Item 2, the PI's answers of 2026-11-24, a second exchange: the term defined and applied.** Of
  the definition in the overview's notation paragraph, with no definition node: "Yes, I think we
  don't need a Lean node." Of the noun "mutual incidence": "OK". Of
  `exists_reposition_cross_incidences`: "Is the pin unused in the exposition as well? If so, then
  we can delete it. Otherwise we should rename it in the same commit." Of the definition and the
  sentence replacing `pencil-theorem.tex:1297`: "OK, these are much clearer." The pin is used (the
  second statement of `lem:pencil-d-cut-reposition`, restated as `rlem:pencil-theorem-move`), so
  the theorem is `exists_reposition_mutually_incident`, with no alias.
- **Item 2, the PI's fourth round (2026-11-24): a formalization note is prose.** The PI: "The
  formalization note starting with "The formalization reads the rank with one edge from two
  bounds," is really hard to understand. Can we fix that (and also try to address why something
  this poorly written ended up in the text)?" Why: CLEANUP-42 round 2 allowed its fifteen notes one
  sentence per kept part, in a fixed frame, where its model (`lem:pencil-d-steer`'s) has five; its
  gates read no prose; and item 1 carried the note as "keep". The rule is now principle D's *A note
  is prose, not a slot*; the thirteen left are item 15.
- **Item 2, the PI's answers on the note (2026-11-24, a second exchange).** Of the rewrite: "Yes,
  this rewrite looks much better. I'm not sure if we should do it now since we're nearing 200k
  tokens, perhaps we could leave instructions for a follow-up session?" Of a count in `lint.sh`:
  "I'm a little hesitant to add prose-related gates without evidence that they work (in fact, we
  should probably review the existing ones at some point). Let's avoid the gate for now." So the
  rewrite is the pattern, item 15 has its recipe, no gate is added, and the review of the
  existing ones is an open `[process]` entry of `notes/FRICTION.md`.
- **Item 2, the PI on the dictionary (2026-11-24).** "We can add the row in the terminology
  dictionary if it would be helpful for future agents." The row is in `blueprint/AUTHORING.md`:
  items 5 to 9 rebuild four chapters from text, notes and Lean history that keep the old word.
  `blueprint/lint.sh` takes the word once item 12 has renamed the labels that carry it.
- **Item 2, the PI's fifth round (2026-12-02): the lemma on moving one side.** The coordinator
  put eleven points from a read of the exemplar against the first four rounds. Of the sentence
  "It uses … only for the two incidences …, which the second statement does not claim", and of
  that second statement, whose pin nothing called: "Yes, this also is incomprehensible to me.
  Let's drop that second statement as you suggested." So the statement and its Lean are gone.
  For these two declarations this overrides the PI's "Keep them" of 2026-11-05
  (`notes/Cleanup42.md`), given while the `d = 3` chapter's own proofs were kept.
- **Item 2, the fifth round: the Lean follows the simpler argument.** Of step (4)'s proof, which
  follows the Lean where the overview argues by motions: "If the informal text has a simpler
  argument than the Lean then we should replace the Lean argument with the informal one unless
  there's a good reason. I'm not sure if we want to do it for this case here in a quick session
  before signing off on the chapter or hold it for later though. I'll leave that timing to your
  best judgment on what would be most efficient." The rule: `blueprint/AUTHORING.md` principle
  D, *The simpler argument wins*. The case: item 17.
- **Item 2, the fifth round: three things to schedule.** Of the parallel-edges lemma's
  hypothesis: "This is also worth cleaning up, but I'm also not sure when we should do it so
  I'll leave it to you to schedule." Of S18 and S19: "Yes, I view these as being similar to
  3+4." Of folding the near-empty Lean files beside the read: "Yes, we should do this at some
  point; as above, please put this in the plan at an appropriate point." So item 17 takes the
  hypothesis with the proof, before the sign-off; items 3 and 8 follow it, beside the PI's read.
- **Item 2, the fifth round: the rest.** Of the paragraph on why two-edge-connected: "OK, I
  think this will be easier to evaluate after you make the proposed edits." Of the small things:
  "Good catches; please fix them." Of the lettered lists: "Yes, we should fix the renderer."
  (item 18). Of cold reads of whole chapters: "Good idea." (item 11). Of what the coordinator
  would leave for later: "For the items to look at later, let's make sure they are indeed queued
  for an appropriate time." (items 11, 13 and 19). Of the paragraph on the change of reading:
  "I'll read 41-53 while you work."
- **Item 2, the PI's sixth round (2026-12-02): objects do not act.** The PI, reading "The
  loops": "one AI-writing quirk sticks out to me" and "The issue is phrasing which makes
  inanimate mathematical objects or ideas seem like they're taking actions, so things like "A
  loop asks nothing of a motion ... it joins no two parts of a partition""; "presumably this
  occurs in lots of other places in the blueprint". It does, in every chapter. So the rule is
  principle A's *Objects do not act*; the exemplar and the overview's "The reduction" are
  reworded to it; the rest is item 20, the slices, and `notes/FRICTION.md`'s open entry.
- **Item 2, the sign-off (the PI, 2026-12-02).** "I've finished going over pencil-reduction.tex
  and it is in much better shape than we started. I think we can now use this as the exemplar
  and proceed. How should we proceed?" So the first stop is passed, with the chapter as the
  tree has it after the sixth round and item 17. The PI did not speak to the three points left
  open at the stop, and the coordinator's answer to the question is three proposals
  (*Blockers*).
