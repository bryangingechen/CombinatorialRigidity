# The questions for the PI's stop at the realizations chapter (Phase 45d, item 21)

The bullets of `notes/Phase45d.md` *Blockers* that are for item 21's stop, moved here on
2026-12-03 as they were, when item 11's merge of the reduction chapter's reads put the work log
near its ~500-line tripwire. The first six are unchanged; a section named in them (*Decisions*,
*Blockers*) is the work log's. The seventh is new with that merge. The work log's *Hand-off* says
what the PI is given to read and to decide; *Blockers* there keeps the open points that are not
for this stop.

**Where the stop stands (2026-12-08): finished, in two sessions.** The PI and the coordinator
went through the bullets one at a time. Each answer is under its bullet, as an entry that opens
`**PI, 2026-12-08:**`, with what the PI was shown, the question as put, and the PI's words in
quotation marks; what follows "So" or stands in parentheses is the coordinator's. The first
session answered bullets 1 to 6 (all eight parts of the sixth) and parts 1 to 4 of the
seventh. The second answered parts 5 to 10 of the seventh, three bullets of the work log's
*Blockers* and two questions of the coordinator's (the last section). The work the answers
make is items 22 to 30 of the work log.

- **Item 19's verdict rests on a test the item did not state.** The item's condition was that
  the lemma shorten the calls; the coordinator's prompt had the builder count the file's lines.
  The calls did get shorter (13 lines to 11, each without its hand-built `Or.inr ⟨e, h⟩`), and
  the file longer by eight (the lemma and its docstring). Whether to adopt it after all is the
  PI's, at item 21's stop; it is one small commit, and the witness is in `c7278607`'s message.

  **PI, 2026-12-08:** shown one call before and after, the two counts, and the coordinator's
  recommendation to adopt as marginal, and asked "Adopt it, or leave it out?": "Yes, let's adopt
  it." So the lemma lands, one Lean commit (a new item of the work log).

- **The labelled lists' layout on the web has not been seen by anyone** (no browser renders on
  the agents' machine; item 18's CSS is by the rules). The PI's eye at the next stop (item 21), on
  `thm:pencil-realization-theorem`.

  **PI, 2026-12-08:** pointed at the theorem in the local web build of 2026-12-03 and asked "Is
  the layout acceptable, or what should change?": "Yes, the label looks good."

- **`def:pencil-distinct-realization` is not a case of `def:pencil-d-distinct-realization`**
  (item 5; the table merges the pair under Q1). The first requires independent points at every
  edge and the second independent normals. On one framework these are two conditions, and the
  two existence statements are equivalent only by the polarity
  (`lem:pencil-d-rank-agrees-three`). So they are two nodes, as the two definitions of
  nondegeneracy are. The PI's call at item 21: two nodes, or one that defines both forms of
  claim (b).

  **PI, 2026-12-08:** shown the two definitions, that their Lean bodies differ in the one line
  (normals against points), and the coordinator's recommendation of two nodes (merge when the
  conditions agree on each framework, keep apart when they agree only by the polarity), and
  asked "Two nodes, or one?": "Let's go with two nodes." The rule in the parentheses is the
  coordinator's, not the PI's words.

- **Round five's "one statement to a lemma" against decision 1's "both pins on one node"**
  (item 5). `def:pencil-d-rank-hypothesis` states its definition twice, in dimension `d` and
  with points at `d = 3`, and `def:extensor-through-flat` for a subspace and for a vector;
  `lem:pencil-d-two-pencil-extension` keeps its three parts, with a clause at `d = 3` in part
  (2), and has nine pins (item 11 put back the one that the merge lost). The PI's eye at item 21.

  **PI, 2026-12-08:** shown the two decisions in the PI's own words, the three nodes with their
  pins, and the coordinator's recommendation (decision 1 stands; round five removed a statement
  that nothing used, and a node may add its `d = 3` case as a clause; the clause of the third
  node is decided with S22), and asked "Does decision 1 stand with the narrow reading, or do
  you want one statement per node?": "Yes, let decision 1 stand." So the three nodes stay, and
  the work log's "one statement to a lemma" is read as the coordinator's wording of that round.

- **Two simplifications seen in item 5**, recorded and not acted on (design doc §6, S22 and
  S23): the `d = 3` biconditional on a hinge in two pencils is a second proof with no caller,
  and `exists_coplanarPanelRealization_cycle` has neither a caller nor a node. S22 is corrected
  by item 11: the half with callers is pinned again, and the node's note tells the two proofs
  apart.

  **PI, 2026-12-08:** shown for S23 that the declaration is six lines, has no caller and no
  node (searched), that decision 3 keeps it and decision 5 (a) deletes it, and the
  recommendation to delete; and for S22 the three pieces of the `d = 3` clause with their
  callers, the recommendation to leave the Lean and give the note its reason (the hypotheses
  differ, the `d = 3` theorem is upstream of the general one, only the examples call it), and
  the alternative, "a trial, as item 19 was: one builder commit that lands only if the derived
  proof is shorter than the one it replaces and the examples still build": "For S23, I suppose
  there's not likely to be any independent mathematical interest? If not then let's delete it.
  For S22, I think it's worth running the trial." The coordinator's answer to the question on
  S23: none; it is `lem:cycle-pencil-realization`'s realization with its points dropped, one
  projection, and that lemma and its Lean stay. So S23 is deleted, and S22 is tried by the
  test quoted, which is the PI's by this answer (each a new item of the work log).

- **Eight things from the reads of the realizations chapter** (item 11;
  `notes/pencil-read/realizations.md`, P1 to P8, with the readers' places). Each would change a
  node, a statement, a pinned passage or a term, so the wording is fixed and the rest is the
  PI's, at item 21:
  1. The term "pencil realization with points". The kind-name is now one phrase, set off from
     its data; whether it keeps this name is the PI's, as "mutually incident" was.

     **PI, 2026-12-08:** shown the two hardest sentences and the coordinator's recommendation
     to keep the name: "This is indeed a fairly awkward turn of phrase. How confusing would it
     be if we just abused terminology a bit and referred to these as pencil realizations as
     well, only adding notes when something would be ambiguous?" The coordinator's answer:
     hardly, as at `d = 3` the two definitions describe the same frameworks
     (`lem:pencil-d-agrees-three`) and the overview already says "pencil realization" for both
     (80 uses, none "with points"; "At `d = 3` a pencil realization in dimension `d` is one as
     defined in" its section 1); a note is still needed at nondegeneracy and the condition of
     claim (b), which at `d = 3` are two conditions on one framework (the overview: "in the
     exchanged sense"), and in the formalization note, as the Lean has two predicates. Asked
     "Shall I record it as your decision: one name, 'pencil realization', with notes at
     nondegeneracy and in the formalization note?": "Yes, that sounds good." So the term goes
     from the chapter (20 uses) and the reduction chapter (one); the definition by points stays
     a node, retitled; text only (a new item of the work log).
  2. Mutual incidence at adjacent bodies has no numbered statement. Part (2) of
     `lem:pencil-d-point-configuration` states `b_w ∈ Π_v` under independent normals, which
     neither its pin nor its proof needs. To choose: restate the part, or a lemma of its own.

     **PI, 2026-12-08:** shown where the fact now stands (part (2), under a hypothesis its
     proof disowns, and prose after the lemma on a hinge in two pencils; five citations), that
     the Lean has one theorem for it with no independence hypothesis (body read), and the
     recommendation of a lemma of its own after the definition, with part (2) keeping its claim
     on the extensor, and asked "A lemma of its own, or restate part (2)?": "Let's have a
     separate lemma." (A new item of the work log, with 6.1's; the `d = 3` Lean lemma of
     item 19 is a pin for it.)
  3. The proof of `lem:pencil-self-dual`, a finding of principle D (design doc §6, S24): it
     factors extensors, as the Lean does, where the polar form gives the lemma in two lines for
     hinges as subspaces.

     **PI, 2026-12-08:** shown the two arguments; for the text, the recommendation to replace
     the proof; for the Lean, what a read of the two transport lemmas found (each has a zero
     case that its one caller, the polarity lemma, never reaches, and the nonzero cases share
     their first eight lines; not compiled) and the recommendation of "a trial under the same
     test as S22: one builder commit, landing only if the three lemmas together come out
     shorter and the build is clean"; asked "Rewrite the text's proof by the shorter argument?
     And for the Lean, run the trial or leave it?": "Yes, let's shorten the text and run the
     trial." (The text with 6.1's item; the trial a new item, by the test quoted.)
  4. S22: the clause at `d = 3` of the lemma on a hinge in two pencils is proved beside the
     general part (2), and neither is derived from the other.

     **Settled by the PI's answer on S22 above (2026-12-08):** the trial.
  5. Pinned material that no proof uses, six places: the cycles lemma; the lemma on four points
     of a closed neighbourhood, and its polynomial; the reading at `d = 2`; the remark's second
     paragraph; the remark and one passage that defend the definitions; two statements in the
     Lean's shape. Nine of the chapter's 51 pins are outside every main result's closure, the
     restored one among them: its callers are the formalized examples.

     **PI, 2026-12-08:** shown the six places as a table (`realizations.md`, P5 (a) to (f)),
     each with the reader's point and a recommendation: (a) the cycle lemma, keep (the
     formalized example the overview cites, over every field; said to be the closest call, as
     after S23 its Lean has a node and no caller); (b) the lemma on four points and its
     sentence on the polynomial, keep both (item 14); (c) the reading at `d = 2`, keep; (d) the
     remark's second paragraph, to the formalization note; (e) the remark's first paragraph and
     the passage on why neither condition of claim (b) is in the definition, keep; (f) restate
     both: `p_v ≠ 0` in `lem:pencil-d-agrees-three`, and the framework of part (1) said to be
     the panel-hinge framework, its rows clause to the formalization note beside it. With them,
     that the TeX comments naming a workbook and "the PI's choice after session 1" go in the
     same commit. The PI: "Can you go into more detail on d?" Shown that the paragraph holds a
     fact about the definition (a common point is not enough from `d = 4` on; the example in
     `K⁵`, checked by hand) and a fact about the Lean, and a changed recommendation, "keep it in
     the remark, reworded" (the condition introduced as mathematics, "asking only for a common
     point, as at `d = 3`"; the example kept; the phrase about reading a `d = 3` definition in
     dimension `d` dropped; the formalization note keeps its one sentence), and asked "Does
     that settle row d, and how do you want the other five rows?": "Yes, that settles it. Let's
     also go with your other recommendations in the last turn." The coordinator reads "the
     last turn" as the table's: rows (a), (b), (c), (e) and (f) as recommended, and the TeX
     comments removed. (Text only, with 6.1's item.)
  6. Order within the chapter: `lem:pencil-d-point-configuration` is 200 lines before the
     definition whose realizations it describes, and the chapter ends on an example.

     **PI, 2026-12-08:** shown the reader's three points and a recommendation of three moves
     (the lemma on independent adjacent normals to the third subsection, after the definition
     it describes, with the passages on dependent normals beside it; the remark to the close of
     the first subsection, with the earlier passage on a weaker definition gathered into it;
     the cycles to follow the two forms of claim (b), so that the chapter ends on nondegenerate
     realizations), with the check that no proof then uses a later subsection, and asked "Make
     the three moves, or leave the order?": "Yes, let's make the three moves". (Text only, with
     6.1's item.)
  7. Symbols: one for the closed neighbourhood and one for its bodies of degree at least
     three, in the chapter and the overview; `S` in two senses.

     **PI, 2026-12-08:** shown the counts in words (26 and 12 lines in the chapter, 45 and 43
     in the overview, 188 and 9 in the two old chapters), condition (ii) of the two definitions
     side by side, and the recommendation (`N[v]` and `N_{≥3}[v]`, defined once in the
     overview's preliminaries and used in statements, formulas and conditions; `S` kept for
     motions and the set of bodies renamed `T`; the long chapters use them from the start, the
     overview with item 10, the realizations chapter with 6.1's item), and asked "Adopt `N[v]`
     and `N_{≥3}[v]`, and rename the set to `T`?": "Yes, please proceed. S standing for motions
     might be confusing someday given that we also care about spaces of stresses in this area,
     but we can dea with that later." So both symbols and `T` are adopted; `S` for motions
     against stresses is recorded as open, not scheduled.
  8. A node for "a nonzero extensor determines its hinge" in every dimension, which the Lean
     has, unpinned.

     **PI, 2026-12-08:** shown that the node `lem:decomposable-extensor-span-unique`
     (`meet.tex`) states two vectors, that the Lean has the general theorem with the pinned one
     as its one-line corollary (both read), that `meet.tex` credits the general fact to
     Barnabei, Brini and Rota, and the recommendation to restate the node for `j` vectors with
     both names pinned, and asked "Restate the node in general, add a second node, or leave
     it?": "Yes, let's restate it in general." (A new item of the work log: `meet.tex`, and the
     caveat "its argument applies" out of the pencil chapters' eight citations.)

- **Ten things from the reads of the reduction chapter** (item 11;
  `notes/pencil-read/reduction.md`, P1 to P10, with the readers' places). The PI signed the
  chapter off as the exemplar, so item 11 changed only what was false, wrong in type,
  contradicted the chapter or was stale against the realizations chapter (F1 to F9, ten places),
  and the rest is the PI's, at item 21:
  1. The paragraph on why two-edge-connected, put off at the fifth round: its example now says
     where the chain attaches; whether its turn to the induction on lifted pictures and to ear
     decompositions stays, and in which dimension its claim is made (checked at `d = 3` only).

     **PI, 2026-12-08:** shown what the paragraph's two parts do, the three open points
     (place, dimension, terms; that the overview's section on the induction introduces the
     larger class and does not say why), and the recommendation (the first two sentences stay;
     the rest moves to the overview's section on the induction, where the larger class is
     introduced, in dimension three, where the example was checked and "bridge" and "chain of
     bridges" are defined; "ear decomposition" stays there, once, as the standard term; with
     item 10), and asked "Split the paragraph this way, or something else?": "Yes, that sounds
     like a good split."
  2. The count of step (4), by screw assignments on `V(G)`, where the overview's restriction to
     the bodies other than `w` takes two sentences.

     **PI, 2026-12-08:** shown the two tellings (the overview's four sentences; the chapter's
     twenty lines, on `V(G)` with `S(w)` free), that the chapter follows the Lean of item 17
     (`finrank_span_rigidityRows_eq_add_of_identify`, 35 lines, read), where a framework has a
     screw at every element of one fixed set of bodies, and the recommendation (the text tells
     the rank by restriction and extension, as the overview; the Lean stays, the carrier being
     principle D's good reason; a formalization note of one or two sentences says so and points
     at item 6's note on the ambient sets), and asked "Retell the rank as the overview does and
     keep the Lean with a note?": "Yes, that sounds good."
  3. The base case's formalization note, a finding of principle D (design doc §6, S25); it is the
     pattern of a note in prose.

     **PI, 2026-12-08:** shown the note's two places as a table, that in the base case's Lean
     each is one call to a lemma with other callers
     (`finrank_span_rigidityRows_of_single_edge`, also used in `Grade/LiftSmall.lean`;
     `Graph.isKDof_zero_of_vertexSet_eq_pair`, also used by step (4); read, not compiled), and
     the recommendation (the Lean stays; the note states its reason, that at both places the
     formalization calls a lemma that other proofs also use, and is shorter; "at two steps"
     reworded; the pattern of a note becomes what the proof does, what the formalization does,
     and why), with a trial as the alternative, and asked "Keep the Lean with the reason in the
     note, or run a trial?": "Yes, let's keep the Lean and give the note its reason."
  4. The closings "At `d = 3`" inside each proof, and what they have drawn in.

     **PI, 2026-12-08:** shown the pattern (the opening's promise; the loops' closing as the
     example), what the closings have collected (a proof step, notes on use, a repeated
     sentence, sentences on dimension `d`), that the coordinator's reading of the sign-off as
     settling their shape was its own, and the recommendation to move each closing to a
     paragraph after its proof, with the stray pieces put where they belong and the opening's
     sentence changed (a proof ends where its argument ends; a folded proof on the web loses
     the reading at `d = 3`; the long chapters copy the pattern), and asked "Move the closings
     out after their proofs, keep them inside, or leave them?": "Let's move the closings out."
     This settles the second of the three points of the work log's *Blockers* that the sign-off
     did not speak to, in its part on the closings.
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

  **Parts 5 to 10: put to the PI on 2026-12-08 as one table, and not answered** (the PI: "We're
  at 300k+ context, so let's hand off and continue in a fresh session."). Nothing below is
  decided; the next session puts it again. The coordinator's recommendations, as put: (5) apply
  the rules of the rounds in the places they did not reach, with one exception, the first call
  below; (6) gloss the terms of earlier chapters in "Throughout", a clause each, as the
  realizations chapter does; (7) fix all three, the parallel-edges lemma stated for loopless
  multigraphs, with no note on the Lean's wider statement; (8) fix the repetitions and the
  order, as 6.1 and 7.4 rewrite most of those paragraphs; (9) fix, naming the cited lemma as KT
  Lemma 6.2 for minimal graphs and panel realizations; (10) unify the names, the subsections'
  labels with item 12's table. The three calls inside them, each asked of the PI: **a lemma, a
  subsection or a step as the subject of "gives", "proves", "applies to"** stays, as principle A
  draws the line (the PI's complaint was of mathematical objects that act), which is the last
  of the three points the sign-off did not speak to; **"hinge" for its extensor** stays as a
  stated abuse, said once in "Throughout"; **"Let `d ≥ 3`" in every statement** stays, as a
  statement is read alone in the dependency graph. The PI was told that 7.1 to 7.10 make a
  second version of the exemplar, to be on the list of prose the PI reads at the close.

  **PI, 2026-12-08, in a second session (parts 5 to 10):** shown the six parts again as a
  table, each with sentences of the chapter and the recommendation above, sharpened in three
  places: (5) symbols wherever a sentence is matched against an item of the theorem (its
  proof, its application, the statements of the four lemmas), base case (2) first in the case
  split, here and in the overview, and `m = 0`, `m = 1`, `m ≥ 2`; (6) a term used across the
  chapter glossed in "Throughout", one used once glossed at its use; (7) the parallel-edges
  lemma's `|V(G)| ≥ 3` stays (the Lean read: `hV` is used only to make the two-body subgraph
  proper, which `rigidContract_deficiency_eq` requires), the looplessness is told once, where
  the theorem applies the lemma, and "of the same rank". With them the three calls: (A) the
  line of principle A stays, and two sentences beyond it are reworded ("The last subsection
  applies the theorem to the four lemmas and adds the loops", with "we"; "to apply the
  induction to the lemmas of its four cases, which realizes every loopless multigraph", as an
  induction is applied to a property); (B) "hinge" for its extensor, a stated abuse, said once
  in "Throughout"; (C) "Let `d ≥ 3`" in every statement. Asked "go with the six
  recommendations and calls A, B and C as put, or which would you change?": "Yes, let's go
  with all of these." So parts 5 to 10 are the work log's item 28, and the line of *Objects do
  not act* is as principle A has it: the second of the three points the sign-off did not speak
  to is settled.

## Put at the same stop, from the work log's *Blockers*

Three bullets of `notes/Phase45d.md` *Blockers* that were not for item 21 when this file was
made, put to the PI in the second session of 2026-12-08, with two questions of the
coordinator's. Each bullet is as *Blockers* had it.

- **`lem:screw-embedding-rank` has no clean home of the two the table names** (item 4). Its proof
  and its pin use `lem:case-II-placement-old-rows-extract` (`genericity-and-count.tex`, in the
  algebraic induction), which comes after `body-hinge.tex` and `rigidity-matrix.tex`. It stays in
  `sec:pencil-d-stable`. The choices: after that lemma; with its four users in the lifting chapter
  (item 6); or `rigidity-matrix.tex`, with that step (the screw assignments constant on a connected
  `V(G)`) counted directly, in the text and the Lean.

  **PI, 2026-12-08, in a second session:** shown the statement, decision 4's "Yes, let's move
  these all", the obstacle, and the three choices as a table with their costs ((a) after the
  lemma it cites, no cost, a lemma on changing dimension inside KT's Case II; (b) with its
  users, no cost, the row's fate from move to keep; (c) `rigidity-matrix.tex`, a direct proof
  of the count and about 110 lines of Lean moved out of `Pencil/Grade/Embedding.lean`, not
  tried and not priced), and the recommendation of (b) (the two lemmas that cite it are beside
  it, and two of the nondegenerate chapter reach it through their Lean; decision 4's record
  has the fallback "stays in the pencil chapters if neither is clean" for
  `lem:deficiency-merge-rigid`, the coordinator's wording; principle F), and asked "(b), or
  would you rather (a) or (c)?": "Yes, let's go with (b)." So the lemma stays with the
  embedding, in item 6's chapter, with the fate keep.

- **A finding of principle D** (*The simpler argument wins*), from re-reading
  `fmlnote:singleton-bound-split` as it moved: the proof sums singleton values over the parts, and
  the Lean splits off one part and inducts on the rest. Whether the text's argument is the simpler
  one, and so a Lean change, is the PI's call. The note now gives one idea a sentence.

  **PI, 2026-12-08, in a second session:** shown the lemma, the text's proof (eight lines, the
  identity `def(P) = s(V(G)) − Σ s(Y)` over the parts), the Lean's (two theorems of 30 and 23
  lines, `Induction/SparseDeficiency.lean`, read and not compiled: one part split off by
  `partitionDef_split_of_sides`, which has 15 other call sites in three files, and an induction
  on the number of bodies), the coordinator's reason for the difference (a partition is a
  labelling `f : α → α`, so there is no family of parts to sum over, and the identity would be
  a further lemma proved by the same induction), three choices (keep both, with the reason in
  the note; "a trial under your test for S22 and S24: one builder commit that states the
  identity as a sum and derives both theorems from it, landing only if the result is shorter
  and the build is clean", with "I expect it not to land"; retell the text by the Lean's
  induction), the recommendation of the first, and that the two theorems share their first
  nine lines, which the coordinator would leave; asked "keep both with the reason in the note
  (1), or run the trial (2)?": "Let's go with the trial, but I suspect that the reason it may
  end up long is because there are missing API lemmas here causing the more natural informal
  argument to be difficult to formalize. If that is indeed the case, then we should put any
  reusable lemmas in the mirror and then see if the result is shorter then." So the trial is a
  new item of the work log, by a test that is the PI's: the reusable lemmas the natural
  argument lacks are landed first, and the comparison is made with them in place. The
  coordinator's reading, not the PI's words: a reusable lemma about mathlib's objects goes to
  the mirror (`CombinatorialRigidity/Mathlib/`), one about the project's (the value of a
  labelling) to the file of its definition, and neither is counted against the proof.

- **Of the three points the sign-off did not speak to** (put on 2026-12-02), the two parts that
  were left after 7.1, 7.4 and parts 5 to 10: the exemplar's length, and "in every dimension"
  in the theorem's title; until the PI speaks, the slices follow the exemplar on both, which is
  the coordinator's reading.

  **PI, 2026-12-08, in a second session:** shown, of the length: the chapter's 577 lines as
  first written and 707 after the six rounds, against about 230 for the same reduction in the
  overview; that neither rebuilt chapter is shorter than what it replaced (item 1: 834 lines
  added, 765 removed; item 5: 1,398 and 1,341); that about 10,200 lines of the old chapters
  are left, so the three long chapters come out about that long; and the recommendation (the
  length is right, no length target for the builders, the second versions trim a little, the
  induction chapter may split). Of the title: that about forty titles of the old `pencil-d.tex`
  end ", in every dimension", to tell a node from its `d = 3` twin; that the exemplar dropped
  the suffix from every lemma and kept it on the theorem alone, where it tells the theorem
  from the overview's at `d = 3`; that the realizations chapter does the same; and the
  recommendation of that as the rule (a title says "in every dimension" only where a separate
  statement at `d = 3` exists to tell it from; the statement gives the range `d ≥ 3`). Asked
  "are both right as they stand, or would you change either?": "Yes, these look right." So
  all three points are settled, and the rule for titles joins the pattern.

- **Two questions of the coordinator's** (the work log's *Hand-off*, 2026-12-08): whether the
  PI has read `pencil-realizations.tex` whole, which the stop was for and its first session did
  not ask; and whether the three long chapters wait for the PI's read of the two second
  versions (items 26 and 28) or only for the versions.

  **PI, 2026-12-08, in a second session:** asked "Have you read `pencil-realizations.tex`
  whole?", with the recommendation, if not, to skip the current version and read the second
  (item 26 rewrites much of it); and "Do the three long chapters wait for your read of the two
  second versions, or only for the versions to land?", with the recommendation to wait (the
  builders copy the reduction chapter, and the stop has changed the pattern; the exemplar took
  six rounds; the text lands first, and the Lean items run while the PI reads; the read is the
  realizations chapter whole and the reduction chapter's changed places): "1. I have not read
  it whole yet. 2. Sure, let's have them wait for the read." So the long chapters wait for the
  PI's read of the second versions (a new item of the work log). That the PI reads the second
  version of the realizations chapter and not the current one is the coordinator's
  recommendation, to which the PI did not speak.
