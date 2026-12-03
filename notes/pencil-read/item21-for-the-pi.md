# The questions for the PI's stop at the realizations chapter (Phase 45d, item 21)

The bullets of `notes/Phase45d.md` *Blockers* that are for item 21's stop, moved here on
2026-12-03 as they were, when item 11's merge of the reduction chapter's reads put the work log
near its ~500-line tripwire. The first six are unchanged; a section named in them (*Decisions*,
*Blockers*) is the work log's. The seventh is new with that merge. The work log's *Hand-off* says
what the PI is given to read and to decide; *Blockers* there keeps the open points that are not
for this stop.

- **Item 19's verdict rests on a test the item did not state.** The item's condition was that
  the lemma shorten the calls; the coordinator's prompt had the builder count the file's lines.
  The calls did get shorter (13 lines to 11, each without its hand-built `Or.inr ⟨e, h⟩`), and
  the file longer by eight (the lemma and its docstring). Whether to adopt it after all is the
  PI's, at item 21's stop; it is one small commit, and the witness is in `c7278607`'s message.

- **The labelled lists' layout on the web has not been seen by anyone** (no browser renders on
  the agents' machine; item 18's CSS is by the rules). The PI's eye at the next stop (item 21), on
  `thm:pencil-realization-theorem`.

- **`def:pencil-distinct-realization` is not a case of `def:pencil-d-distinct-realization`**
  (item 5; the table merges the pair under Q1). The first requires independent points at every
  edge and the second independent normals. On one framework these are two conditions, and the
  two existence statements are equivalent only by the polarity
  (`lem:pencil-d-rank-agrees-three`). So they are two nodes, as the two definitions of
  nondegeneracy are. The PI's call at item 21: two nodes, or one that defines both forms of
  claim (b).

- **Round five's "one statement to a lemma" against decision 1's "both pins on one node"**
  (item 5). `def:pencil-d-rank-hypothesis` states its definition twice, in dimension `d` and
  with points at `d = 3`, and `def:extensor-through-flat` for a subspace and for a vector;
  `lem:pencil-d-two-pencil-extension` keeps its three parts, with a clause at `d = 3` in part
  (2), and has nine pins (item 11 put back the one that the merge lost). The PI's eye at item 21.

- **Two simplifications seen in item 5**, recorded and not acted on (design doc §6, S22 and
  S23): the `d = 3` biconditional on a hinge in two pencils is a second proof with no caller,
  and `exists_coplanarPanelRealization_cycle` has neither a caller nor a node. S22 is corrected
  by item 11: the half with callers is pinned again, and the node's note tells the two proofs
  apart.

- **Eight things from the reads of the realizations chapter** (item 11;
  `notes/pencil-read/realizations.md`, P1 to P8, with the readers' places). Each would change a
  node, a statement, a pinned passage or a term, so the wording is fixed and the rest is the
  PI's, at item 21:
  1. The term "pencil realization with points". The kind-name is now one phrase, set off from
     its data; whether it keeps this name is the PI's, as "mutually incident" was.
  2. Mutual incidence at adjacent bodies has no numbered statement. Part (2) of
     `lem:pencil-d-point-configuration` states `b_w ∈ Π_v` under independent normals, which
     neither its pin nor its proof needs. To choose: restate the part, or a lemma of its own.
  3. The proof of `lem:pencil-self-dual`, a finding of principle D (design doc §6, S24): it
     factors extensors, as the Lean does, where the polar form gives the lemma in two lines for
     hinges as subspaces.
  4. S22: the clause at `d = 3` of the lemma on a hinge in two pencils is proved beside the
     general part (2), and neither is derived from the other.
  5. Pinned material that no proof uses, six places: the cycles lemma; the lemma on four points
     of a closed neighbourhood, and its polynomial; the reading at `d = 2`; the remark's second
     paragraph; the remark and one passage that defend the definitions; two statements in the
     Lean's shape. Nine of the chapter's 51 pins are outside every main result's closure, the
     restored one among them: its callers are the formalized examples.
  6. Order within the chapter: `lem:pencil-d-point-configuration` is 200 lines before the
     definition whose realizations it describes, and the chapter ends on an example.
  7. Symbols: one for the closed neighbourhood and one for its bodies of degree at least
     three, in the chapter and the overview; `S` in two senses.
  8. A node for "a nonzero extensor determines its hinge" in every dimension, which the Lean
     has, unpinned.

- **Ten things from the reads of the reduction chapter** (item 11;
  `notes/pencil-read/reduction.md`, P1 to P10, with the readers' places). The PI signed the
  chapter off as the exemplar, so item 11 changed only what was false, wrong in type,
  contradicted the chapter or was stale against the realizations chapter (F1 to F9, ten places),
  and the rest is the PI's, at item 21:
  1. The paragraph on why two-edge-connected, put off at the fifth round: its example now says
     where the chain attaches; whether its turn to the induction on lifted pictures and to ear
     decompositions stays, and in which dimension its claim is made (checked at `d = 3` only).
  2. The count of step (4), by screw assignments on `V(G)`, where the overview's restriction to
     the bodies other than `w` takes two sentences.
  3. The base case's formalization note, a finding of principle D (design doc §6, S25); it is the
     pattern of a note in prose.
  4. The closings "At `d = 3`" inside each proof, and what they have drawn in.
  5. The rules of the six rounds applied further: sizes in words, base case (2) last in the
     proof's case split, objects that act (all "near").
  6. Terms of earlier chapters given by a citation alone, which the realizations merge's L3 asks
     a later chapter to gloss.
  7. Statements and proofs that carry more than their use: loops in the parallel-edges lemma, its
     `|V(G)| ≥ 3`, the looplessness told three times, "span a space of the same dimension".
  8. Repetition and the order of paragraphs: four sentences said twice, the loops' opener, the
     point of the paragraph on the reading stated fourth.
  9. Wording that needs another chapter: "is their case", sentences about the text's past.
  10. Names and places: unlabelled subsections, one thing under two names, "hinge" for its
     extensor.
