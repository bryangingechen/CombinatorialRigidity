# Phase 45d: the PI's answers from 2026-11-24 to 2026-12-20

Entries of *Decisions made during this phase* of `notes/Phase45d.md`, moved here on 2026-12-22 as they were written,
in their order, when the work log had become longer in its finished part than in its forward part. All are carried
out. "Item" is an item of that file's checklist, and *Current state*, *Architectural choices* and *Decisions* are its
sections.

- **Item 14 added (the PI, 2026-11-24).** The PI asked, of the pencil and molecular theorems: "is
  it easy to see that there are many molecular configurations that are non-pencil (e.g. do we
  know the dimension of such configurations?)". Of the answer (a general one is not; `2n + 3 +
  def_2(G)` parameters over a general picture): "I think it could be worth stating and
  formalizing this." Of two Lean results and their nodes, with no statement on the dimension of
  a variety: "Yes, let's add it as a new 45d item. I guess we can start it in a fresh session
  rather than this one." So 45d has new mathematics, which its open did not plan.
- **Item 16 added (the PI, 2026-11-24).** Asked how loops reach step (3), the PI was shown the
  parallel step's third edge, and a loopless induction. The PI: "Yes, I think dealing with loops
  all at once rather than carrying them through the induction is better." Asked whether to state
  everything for loopless multigraphs, shown that the earlier chapters admit loops throughout:
  "Great, let's go with the project convention so far then. Let's add it as a new item, but
  we'll do the commit in a fresh session." So the main results keep loops, and item 16 has its
  recipe.
- **How the four chapters are written and read (the PI, 2026-12-03).** At the open of a
  coordinating session the coordinator put its three proposals of 2026-12-02 as one question,
  each a choice, beside "Decide at item 5". The PI chose all three: "(a) A third, short stop",
  "(b) Subsection-group commits", "(c) Cold reads per chapter". So the plan of design doc §9.3
  changes: item 21; items 6, 7 and 9 in several commits (*Architectural choices*); item 11 at
  each chapter's completion, with a second reader. That item 5's reads precede the stop, and
  that the reduction chapter is read beside it, are the coordinator's.
- **The Lean trials run while the PI reads the sample (the PI, 2026-12-08).** Asked "After the
  sample opening (item 32 (b)) lands, the work log has a stop for you to read it (32 (c)), and
  says the two Lean trials (item 24, S22; item 29, the singleton bound) do not wait on your
  read. Shall I run them while you read?", the PI chose "Run 24 then 29 (Recommended)", whose
  description was "I tell you when the sample is ready, then dispatch item 24 and item 29 one
  at a time while you read; the chapters' text waits for your word on the sample." So the next
  step for an agent is item 24, then 29, with 32 (c) open beside them.
- **The PI's answers of 2026-12-17**, at the open of a session (words and the questions as
  put: `notes/pencil-read/item30-the-pi-read.md`, *The sample, and the points left open*). The
  sentence of "The induction" on the order of the table is cut; item 29 stands as landed; fix 9
  is the audit's wording. Told principle D's answer for the four pins, and that five more nodes
  of the chapter have four to eight, the PI: "Let's fix all of them." (item 33). Then the PI
  passed the opening, approved item 33's two splits (item 34) and released item 20.
- **32 (c), the PI's read of the sample's paragraphs (2026-12-18).** The PI's words:
  `notes/pencil-read/item30-the-pi-read.md`, *The paragraphs of the sample*. Four places are
  rewritten, with the lessons for 32 (d) (`reduction.md`, *The PI's read of the paragraphs*);
  the PI read them and passed the sample ("these samples now look good").
- **Symbols (the PI, 2026-12-18)**: words in `notes/pencil-read/item30-the-pi-read.md`,
  *Symbols*. *Sizes in symbols* widened in place to objects, without a new rule (the PI: "let's
  make sure we're not bloating them too mcuh"); the sample's six places in `reduction.md`.
- **32 (e), the PI's read and the rebuild (2026-12-18).** Words: `item30-the-pi-read.md`, *The
  realizations chapter's opening and first subsection*. Decided: the outline in five subsections, in place of item 26's order (the three
  moves); `A_e`, and `def:extensor-through-flat` folded into a note; triples, no names; the rules
  of *The main line* on trial ("let's try the rules that you suggest"). The coordinator's: the
  cold reader's outline over its own, and item 35's commits.
- **35 (a) read, and the hinge (the PI, 2026-12-18).** Words: `item30-the-pi-read.md`, *The
  rebuild's first part*. (a) is passed, its eight calls standing. The realizations chapter keeps
  the hinge as the flat `A_e`; the reduction chapter says "hinge" for its extensor, once.
- **The PI's answers of 2026-12-19.** Words, with each question as put: `item30-the-pi-read.md`,
  its last four sections. 35 (b) to (e) are passed, the twenty-nine calls standing. The reduction
  chapter is read, with one point, item 36, "in parallel with item 6", and the long chapters are
  released. The rules of *The main line* are kept ("Yes, let's proceed."). The long chapters
  gather their comments at `d = 3` in a subsection ("Yes"). The lifting chapter's order is judged
  at the read ("Let's make sure the explanation is clear."). Lifted pictures are defined from
  `d = 2` ("OK"), dimension two is told once, and pointers to it are item 37. A builder may
  introduce a term. The coordinator's: no stop at item 6's opening; item 36's six calls.
- **The PI's read of 2026-12-20.** Words: `lifting.md`, *The PI's read of group 1*. Item 36's
  subsection and group 1 are read, with one point: a comment on why liftings appear in the proof,
  its intuition and what the literature suggested. It is the remark `rem:pencil-why-lifting`, at
  the end of "Lifted pictures". The coordinator's: a remark and not the opening (principle F,
  *The opening*, rule (1)); the calls of group 1 stand, no point being raised on them. Then the
  PI: "I think a remark is appropriate", and the overview is to have the comment or a pointer:
  item 38, by the coordinator's split, which the PI did not change (`lifting.md`, *After group 2*).
