# The PI's read of the two second versions (Phase 45d, item 30)

What the PI said of `pencil-reduction.tex` and `pencil-realizations.tex` in their second
versions, in the PI's words, with what the PI was shown and the question as put. An entry opens
`**PI, <date>:**`; what follows "So" or stands in parentheses is the coordinator's. The read is
not finished: the first entry is of the two openings.

## The openings (2026-12-08)

**PI, 2026-12-08:** after items 31 and 22, with both chapters ready to read:

> OK, here's my reaction to the two chapters:
>
> Looking over the introductions of the two chapters, I'm finding them difficult to follow
> because the text just seems to be a long list of conventions, notations, and other side notes
> and details, which is distracting from text which should be explaining the overall logic and
> organization of the chapter. I'm not sure what the solution is -- could we check some of our
> reference papers to see if there's another prose style rule we need to add here?
>
> There are also some sentences which include too much meta-commentary on the writing, like:
>
> "A statement about a pencil realization given by its normals and points is at $d = 3$, and
> opens by saying so. Every other statement holds for all $d \ge 3$, and a clause of it at
> $d = 3$ says so where the clause begins."
>
> Mentions of "reading"s here are also difficult to understand. I think at some point we started
> writing more *about* the exposition than actual exposition.
>
> From the questions asked and answered in the last few sessions, I'm sure that the organization
> and technical content has improved, but somehow this is being drowned out by lots of space
> that distract from the actual story.

**What the coordinator found and showed** (the same day):

- *The reference papers.* Read: the section openers of Katoh and Tanigawa 2011 (§§1.1, 2, 3, 4,
  5, 6), of Jackson and Jordán 2010 (§§2, 3, 5, 7) and of Jordán 2016 (§1.5, §2), from the PDFs
  in `.refs/`. A section's opener is three to twelve lines, on what the section proves and what
  uses it (KT §4: "Our goal of this section is to show Lemma 4.8, which states that … We use
  this result in the proof of the Molecular Conjecture for applying the induction."). Notation
  has one home: KT's Preliminaries, §2, in five titled subsections, with one sentence of global
  conventions ("Throughout the paper, d denotes a fixed integer with d ≥ 2, and let D = …");
  Jordán's "1.5 Notation". Anything else is defined or recalled where it is first used (KT §5:
  "Recall the notation given in Sect. 2.4: …"; KT §4 defines a proper rigid subgraph in the
  sentence that uses it; Jackson and Jordán's §7 opens with the one definition it uses). No
  opener that was read describes its own exposition.
- *How the two openings grew*, in source lines before the first subsection
  (`git show <sha>:<file> | grep -n '\\subsection' | head -1`):

  | | first written | at the sign-off | after the two reads (item 11) | second version | now |
  |---|---|---|---|---|---|
  | `pencil-reduction.tex` | 47 (`b5d55b8e`) | 69 (`f1cc1871`) | 73 (`46babd2b`) | 101 (`7b020e83`) | 101 |
  | `pencil-realizations.tex` | 85 (`db7746ce`) | (not read by the PI) | 186 (`3f496ad4`) | 201 (`535f9f0c`) | 205 (`8b6d1541`) |

- *The cause, the coordinator's reading.* Principle F asks for a half-page roadmap and does not
  say where the rest goes. Each later rule (every term resolved before its use; a term of an
  earlier chapter glossed in "Throughout"; the two definitions compared at `d = 3`) was met by
  sentences added to the opening, and rules on how statements are worded were written into the
  text as sentences about the text. The sentence the PI quotes came with item 26, and item 31
  lengthened it at the audit's fix 8, which the coordinator passed.
- *The proposal*: a rule in three parts (the opening is the roadmap and nothing else; notation
  has one home, and a term is defined where it is first used; the text does not describe
  itself), and what it would do to the two openings; with one cost, that a reader who enters at
  a later subsection follows a pointer to a term defined in an earlier one.

Asked "Shall I draft the rule and rewrite the reduction chapter's opening as the sample for you
to read, before the realizations opening and the three long chapters follow it?":

**PI, 2026-12-08:** "Yes, let's try that."

So the rule is in `blueprint/AUTHORING.md` principle F, *The opening, and where the rest goes*,
on trial; the reduction chapter's opening is rewritten as the sample (work log item 32); the PI
reads the sample; the realizations chapter's opening and the three long chapters follow what
the PI then says.

## The sample, and the points left open (2026-12-17)

**PI, 2026-12-17:** at the open of a session: "I've reviewed the sample paragraphs that were
suggested at the end of the last session. What else do we need to settle before continuing with
the phase?"

The coordinator put five points, in brief: (1) the verdict on the sample, with the builder's four
calls (`reduction.md`, *The opening by principle F*), and whether to cut the sentence left
outside the opening, "The four subsections that follow prove the lemmas in the order of the
table"; (2) item 29: keep the singleton bound's proof (31 lines against 53 with the lemma on
`crossingEdges`, 29 lines in `Molecular/Deficiency.lean`, not counted; 60 against 53 with it;
each new lemma has one caller), or revert it; (3) fix 9 of the audit: the gloss as it stands, or
the audit's wording; (4) the four pins of `lem:pencil-d-mutual-incidence`, which principle D
reads as a node that bundles results: keep one node, or trim it; (5) item 20: run it while the PI
reads, or wait.

**PI, 2026-12-17:**

> 1. We can cut that sentence: it was outside the set of lines that I was asked to review which
> was 1-43.
> 2. Yes, let's keep it.
> 3. The audt's suggestion reads better. Let's go with that.
> 4. What's the suggestion according to the rule? Drop the half-step?
> 5. OK, which sections should I read now?

So the sentence is cut, item 29 stands as landed, and fix 9 is the audit's wording (one text
commit). The PI read lines 1 to 43 of `pencil-reduction.tex`, the opening, and raised nothing
in them; the paragraphs that took the opening's sentences, where the builder's calls (2) to (4)
are, lie outside those lines and are read next, so 32 (c) is open for them. The "OK" of point 5
is read as releasing item 20 to run while the PI reads. Both readings are the coordinator's,
put to the PI with the answer to points 4 and 5.

The coordinator answered: principle D's answer for the four pins is to leave the helper, the
half-step, unpinned, which rewords its docstring (a Lean commit with a full build); five more
nodes of the realizations chapter have four to eight pins. For the read: the paragraphs that took
the opening's sentences, by line range, then the rest of the reduction chapter, then the
realizations chapter after 32 (d). The two readings were put again.

**PI, 2026-12-17:**

> 4. Let's fix all of them.
> 5. What lines of pencil-reduction.tex?

So the six nodes are work log item 33. The rest of the reduction chapter is lines 44 to the end,
about 290 of whose lines changed since the sign-off, in every subsection; the coordinator gave the
ranges by subsection. The two readings are still open.

Item 33 landed (four nodes to three pins), and the coordinator put its two splits
(`realizations.md`, *The pins*), recommending the overview's preliminaries for the new definition
of the closed neighbourhoods, and the two readings again.

**PI, 2026-12-17:**

> The suggested splits look reasonable.
>
> The opening is a pass.
> Let's also run item 20 while I read as well.

So the splits are work log item 34, and item 20 runs after it, both while the PI reads; 32 (c)
is open for the paragraphs that took the opening's sentences. The coordinator withdrew its
recommendation of the preliminaries, which the PI did not address: the overview pins only its
main theorem and one lemma, so the new definition is a node of the realizations chapter, before
its first use, and item 10 cites it from the preliminaries.

## The paragraphs of the sample (32 (c), 2026-12-18)

**PI, 2026-12-18:**

> I've read the rest of the sample of pencil-reduction.tex. Most of the new text is fine.
> - in lines 151-169, the "forms" suddenly appear without any (local) explanation or citation.
>   e.g. "claim (b) is in its first form".
> - in lines 180-193, "on two bodies, across a cut, at parallel edges and at a loop,": this
>   listing seems a bit strange, can we just say what a hinge is for each edge without these
>   qualifications? "Such a hinge corresponds to a two-dimensional subspace $B$" but the next
>   sentence says that it's the polar of that subspace. This read a little awkwardly. The last
>   sentence also feels a bit scattered; maybe it could be split into separate sentences? Maybe
>   we should just give a definition of a hinge first and then briefly mention how we abuse
>   notation if that's the intention here.
> - In lines 331-33 "bodies from the start" is unclear to me.
> - In lines 420-423, are we just trying to say "At d=3 the statement is that of
>   pencil-theorem-move?"

So 32 (c) is read: the paragraphs pass but for four places, rewritten in one text commit
(`reduction.md`, *The PI's read of the paragraphs*), which the PI has not yet read. The answer to
the last point is yes: the lemma at `d = 3` is the overview's, with the normals and the subspaces
in place of its points and planes, and the sentence after it, that step (3) applies it to the
polars, says what the paragraph after the table and the one after the cut lemma already say.

The four places were rewritten (`4346f7f2`), and the PI read them.

**PI, 2026-12-18:**

> In 2, we only use the terminology "hinge" in relation to an edge, right? Maybe it's worth
> specifying that there if it's not too awkward.
>
> Otherwise these samples now look good.

So 32 (c) is passed. Every use of "hinge" in the chapter is the hinge of an edge, but for one
sentence of base case (1)'s proof, "Their hinges" of the subspaces `B_1` and `B_2`. The
definition now reads "the hinge of an edge `uv` is a subspace …", a subspace "can be the hinge of
`uv`" exactly when its polar is such a `B`, and the proof's sentence says "The extensors".

## Symbols (2026-12-18)

**PI, 2026-12-18:**

> I've made some minor edits. One thing I'm noticing, we seem to be sparing in introducing
> symbols for various maps, etc. for instance when talking about realizations. Is this caused
> by some rule? Let's make sure we're not overusing English words when some variables would be
> more understandable.

The PI's edits: the clause "where nothing is assumed of multigraphs with fewer bodies" cut from
"The induction", and `\emph{hinge}` at the definition. The coordinator answered that no rule asks
for words, but four lean that way: *Sizes in symbols*, which recorded the PI's "(Both here and
throughout perhaps)" of 2026-11-20 for sizes only and let other prose keep words; principle F's
recall of every earlier symbol at its first use, and its deletion test, which cuts a clause that
only names an object; the pencil chapters' reader, for whom the earlier chapters' `(G, p)`,
`R(G, p)` and `Z(G, p)` were not carried over; and symbols dropped, not renamed, where the cold
reads found them used twice. Proposed: a pencil realization written `(C, b, Π)`, its rank
`rank R(G, C)` and motions `Z(G, C)`, the moved realization `(Λ_h C, gb, gΠ)`, the restriction
`S|_{V(G)∖{w}}`; not `ρ`, which the overview uses for `ρ_{ab}(H)`; "at the deficiency rank" kept
in words; the rule widened to objects.

**PI, 2026-12-18:**

> I think this is much better. I think we already have lots of rules for writing so let's make
> sure we're not bloating them too mcuh.

So *Sizes in symbols* is widened in place, one line longer, and principle F's deletion test
keeps a clause that introduces a symbol (`blueprint/AUTHORING.md`); the sample takes the notation
(`reduction.md`, *Symbols*).

## The realizations chapter's opening and first subsection (32 (e), 2026-12-18)

**PI, 2026-12-18:** after 32 (d), of `pencil-realizations.tex` at `d1bf00d6`:

> I'm reading over pencil-realizations.tex after the 32(d) and I have some feedback after reading
> up to line ~220 or so.
>
> The second paragraph is quite hard to follow. I guess it's just trying to give a list of the
> subsections with a brief description, but I think it would be incredibly difficult for anyone to
> actually process any of the descriptions here since they come one after the other. I guess
> there's already a sign of trouble in the first paragraph where the list of things that's done in
> this chapter seem kind of random. Perhaps the story we should tell is that in this chapter
> we're just laying the groundwork with definitions and lemmas around them. So then the
> subsections would then be focused on key definitions and basic lemmas around them or key lemmas
> that are used later on.
>
> The organization in the first subsection ("The definition of a pencil realization") could also
> be made more coherent. Right now all the sentences about d=3 feel like interruptions in the
> flow. This might be because of some discussions we had earlier where we decided to discuss the
> d=3 specializations at the end of each general concept. Here I think what's happening is that
> the d=3 stuff is really a side note to the general d definitions and concepts, but we're stating
> it as if it's of equal importance in the first paragraph of the subsection when I think we
> could maybe just treat it as the aside / side material that it is. I wonder if we should isolate
> the d=3 considerations in a separate subsection?
>
> About the definition of extensors "passing through" subspaces and vectors: should we define or
> use notation for this? I think this chapter is also difficult to parse because we're still not
> using enough notation. Same thing for an extensor that "lies in the panel". What do the
>
> These sentences "This is why the definition of a
> hinge-coplanar panel realization requires a nonzero extensor at every
> edge. The definitions below require it through that definition." are a bit strange to me and
> symptomatic of something wrong in the voice or emphasis here as well; this discussion would be
> much shorter or even just reduced to a hint about the zero extensor being degenerate somewhere.
>
> A side note, in the text for lem:pencil-d-agrees-three, we set d=3 at the beginning, but then
> still talk about "a pencil realization in dimension $d$". The text here is quite confusing
> because the names of the definitions contain qualifiers like "with normals and subspaces" and
> "with normals and points". Maybe we could profitably use notation here and talk about
> \Pi-realizations and p-realizations (or if an agent has a better suggestion here I'd also be
> open to that).
>
> I suspect the text might be sticking too closely to the structure of the Lean; we should give
> ourselves more freedom to rearrange and change the amount of detail we give to different
> arguments / points.
>
> I'd also like to hear your feedback (or that of a dedicated reader subagent) on what could be
> improved here; we have a bunch of writing rules but I think we're still not at the point where
> we want to be.

(The third paragraph ends at "What do the", as the PI sent it.)

**What the coordinator found and showed** (the same day; the chapter was not changed):

- *Counts*, by `grep` and `awk` on the chapter at `d1bf00d6`: 1,404 lines, about 400 of statements,
  260 of proofs, 120 of formalization notes and 630 of text between them; the main definition is
  at line 141; "passes through" 28 times, "lies in the panel" 23, "with normals …" 38,
  "definition" 64; `lem:decomposable-extensor-span-unique` cited 11 times; six notes that only
  list their pins in order; `Z(G, C)` and `R(G, C)` used nowhere after the paragraph that
  introduces them.
- *The causes, the coordinator's reading.* (1) The hinge has no symbol, so each condition on it
  is a sentence about its extensor, in the form of the Lean's predicates ("there are vectors such
  that"), and the zero extensor, "hinge" for its extensor and the citations of the span lemma
  follow from that. `def:hinge-constraint` and Katoh and Tanigawa take the hinge as a subspace
  and then its extensor. (2) The chapter is organized by two families of Lean predicates, in
  dimension `d` by subspaces and at `d = 3` by points, compared four times. There is one
  definition, and at `d = 3` two different things: `Π_v = p_v^⊥`, a way of writing, and the
  polarity, a lemma. (3) No rule ranks the text: each is a test of a sentence or a statement, and
  keeps a true fact. 32 (d) accounted for every sentence of the old opening, so the first
  subsection took them (57 lines longer). (4) The text's subjects are its own parts ("the
  definition", "the next lemma", "this subsection"); principle F's rule (3) was applied to
  sentences on wording only.
- *A cold reader* (`realizations-reader-c.md`), given neither the PI's words nor the
  coordinator's, nor the rules: the same causes, and a fifth, that three statements on the hinge
  of one edge are in subsections 1, 3 and 5; about 75 of lines 54 to 417 are main line at their
  size; Katoh and Tanigawa, and Jackson and Jordán, define each class of frameworks once, in one
  to four sentences, with no displayed definition. Its outline is the one below, which the
  coordinator takes over its own (mutual incidence with the hinge of an edge; what no proof uses
  in a subsection of its own).
- *The answers to the PI's points.* The chapter as groundwork: yes, with one level of roadmap.
  `d = 3`: three sentences after the definition, and one subsection on dimension three. Notation:
  `A_e` for the hinge of `e` and `C_e` for its extensor, the two conditions as
  `Π_v^⊥ ⊆ A_e ⊆ b_v^⊥`, with no term for either; the Lean's form, and the zero extensor, in one
  formalization note. Names: none; the triples `(C, b, Π)` and, at `d = 3`, `(C, n, p)` for
  `(C, n, p^⊥)`, with `(*C, p, n)` for the polar.
- *The outline proposed.* (1) The definition: the setting in ten lines, the definition, the panel
  and the flat, the polar form, three sentences at `d = 3`. (2) The hinge of an edge: the two
  lemmas on a hinge in two pencils, with mutual incidence and the lemma on independent normals
  after them. (3) The deficiency rank, distinct panels and nondegeneracy, in dimension `d`.
  (4) Dimension three: the points, the polarity, the two forms of claim (b), nondegeneracy by
  points and its two necessary conditions. (5) Examples and remarks that no proof uses: the
  cycles, the determinant, stronger and weaker conditions, Whiteley's sheetworks.
- *A sample*, not built: `realizations-sample-32e.tex`, the opening and the first subsection in
  158 lines, where the chapter has 417 (it has mutual incidence in the first subsection, as the
  coordinator's outline had it). The restated definition was read against the bodies of
  `HasPencilPlaneRealization`, `ExtensorThroughSubspace`, `ExtensorInPanel` and
  `HasCoplanarPanelRealization`: at an edge of `G` the conditions are equivalent, as a nonzero
  extensor determines the span of its vectors.
- *On the rules*, proposed in place of some, not beside them: a subsection's main line is written
  first, in three to six items, and a fact off it goes to one remark, a note or out; the text's
  objects are a paper's, and the Lean's encoding is in notes; a builder accounts for nodes, pins
  and statements, not for sentences; one level of roadmap; no note that only lists pins.

**Open with the PI**: the outline, which changes the order of item 26 (the three moves); `A_e`,
with `def:extensor-through-flat` folded into a note, so that one node goes; the triples in place
of names. From the reader, for when the PI reads that far: a noun for `Π_v` ("the plane of `v`"),
as `Π` is the panel's letter in Katoh and Tanigawa and in `panel-layer.tex`; two names for the two
nondegeneracies, which at `d = 3` are different conditions on one realization; the letters `n`,
`b` and `p`, each with one role.

**PI, 2026-12-18:** to the coordinator's answer and the three questions:

> 1-3 sound good, and let's try the rules that you suggest. I skimmed the sample and it is indeed
> much more readable. We're now at 291k context, so how should we proceed?

So the three are settled: the outline in five subsections; `A_e`, with
`def:extensor-through-flat` folded into a formalization note; the triples in place of names. The
rules are on trial: `blueprint/AUTHORING.md` principle F, *The main line* (four rules, in place of
the test by deletion), and one clause of principle D (no note that only lists its pins). The
rebuild is work log item 35, one subsection to a commit, the first read by the PI before the
others; it starts in a fresh session.

## The rebuild's first part, and the two definitions of a hinge (35 (a), 2026-12-18)

**PI, 2026-12-18:** of `pencil-realizations.tex` at `414b0928`:

> I read the new lines 1-287 in pencil-realization.tex and they seem OK. One question: we define a
> hinge in this chapter, but we also did so in pencil-reduction.tex. Are they the same definition?

So 35 (a) is read and passed, the two nodes that open "Dimension three" with it. The PI raised none
of the eight builder's calls (`realizations.md`, *The rebuild, (a)*), so they stand as built, the
subspace `Π_v` without a noun among them.

**The answer to the question.** The two passages define one object: a `(d-2)`-flat, a subspace of
`K^{d+1}` of dimension `d - 1`, with the extensor of a basis, determined up to a nonzero scalar. The
reduction chapter's condition `Π_u^⊥ + Π_v^⊥ ⊆ A ⊆ b_u^⊥ ∩ b_v^⊥` is the definition's two inclusions
at both ends. Since 35 (a) they disagreed in one usage. The reduction chapter said "We also say
hinge for the extensor of a hinge, as in `sec:pencil-realization`", and the rebuilt opening no longer
says so: in lines 1 to 287 a hinge is the flat `A_e`. The text not yet rebuilt calls `C_e` a hinge
at three places (the polarity lemma and its note), and the reduction chapter did at one place before
it stated the convention. The rule of item 21's stop, "hinge" for its extensor as a stated abuse,
said once, was met in the reduction chapter and attributed to the other. A third definition was
shown with these: `def:hinge-constraint`, which both passages cite, has a hinge as a
`(d-2)`-dimensional affine subspace of `K^d`; the flat `A_e` is its projective form and also allows
a flat at infinity, and neither pencil chapter says so. Not changed.

**The recommendation**, of two put to the PI: the realizations chapter keeps the hinge as the flat,
and the reduction chapter states the convention, once, where it first uses it. The other was one
sentence restored in the realizations chapter.

**PI, 2026-12-18:**

> OK, let's go with your recommendation, then continue.

So the reduction chapter is changed at two places (`reduction.md`, *The hinge, said once*), the
three places of the realizations chapter go with their subsection, in (d), and 35 (b) to (e) follow.

## The rebuild's other four subsections (35 (b) to (e), 2026-12-19)

**PI, 2026-12-19:** of `pencil-realizations.tex` at `975e9939`, where the changes of 35 (b) to (e)
are the chapter from "The hinge of an edge" to its end, lines 146 to 1,121:

> I've read through the changes in pencil-realizations.tex and they look good. Let's proceed.

So 35 (b) to (e) are read and passed, and with 35 (a) the PI has read the rebuilt chapter whole. It
is the first version of the realizations chapter that the PI has read to its end, which was the
first half of item 30.

The PI raised none of the twenty-nine builder's calls (`realizations.md`, *The rebuild, (b)* to
*(e)*), so they stand as built. Those that the builders had marked for this read:

- the clauses at `d = 3` of the two lemmas of "The hinge of an edge" are one lemma of "Dimension
  three", `lem:pencil-mutually-incident` ((b), call 1);
- "nondegenerate in dimension `d`" is kept, with no second name for the nondegeneracy by points
  ((c), call 4), and the pin by points stays at `def:pencil-d-rank-hypothesis` ((c), call 2);
- the table of the four comparisons is cut for a closing paragraph ((d), call 1);
- the two remarks stay at the ends of "The definition" and of "The deficiency rank, distinct
  panels and nondegeneracy" ((e), call 1).

Of the three points that the cold reader left for this read (above, *Open with the PI*), the
chapter as passed has no noun for `Π_v`, one name for each nondegeneracy as before, and the letters
`b` and `Π` in dimension `d`, `n` and `p` at `d = 3`.

**On the rules.** The chapter is what `blueprint/AUTHORING.md` principle F, *The main line*, and
the clause of principle D on notes that only list their pins were tried on. The PI's words are on
the chapter and name no rule. The coordinator's reading, not the PI's words: a builder of the three
long chapters takes the rebuilt chapter as a pattern beside the exemplar, and the two passages of
`blueprint/AUTHORING.md` now say that the chapter written by them is passed.

**What is left of item 30**: the reduction chapter from "The induction", lines 44 to the end, in its
second version (`reduction.md`, *The second version* and the four sections after it, has every place
changed since the sign-off). Items 6, 7 and 9 wait on it by the PI's word of 2026-12-08.

## The rest of the reduction chapter, and the long chapters released (2026-12-19)

After the pass above the coordinator put the next step to the PI as a question, as follows.

> Your pass of the rebuilt realizations chapter is recorded (commit 842af203, item 35 closed). The
> plan's next step is still yours: by your word of 2026-12-08 the three long chapters (items 6, 7,
> 9) wait until you have read the reduction chapter, pencil-reduction.tex lines 44 to the end, in
> its second version. About half of its 744 lines changed since your sign-off of 2026-12-02, in
> every subsection, so that read is of the whole chapter. How shall we proceed?

The count is of `git diff -U0 f1cc1871 HEAD -- blueprint/src/chapter/pencil-reduction.tex`, from
the commit of the sixth round: 373 of the 744 lines are changed or new, in 71 places. Four choices
were offered: to open item 6 beside the read, the PI reading its opening before the rest is written
(recommended); to read the reduction chapter first; to have a fresh reader check the exemplar
against *The main line* first; and item 6 without a stop.

**PI, 2026-12-19:** in place of the four:

> I've read the reduction chapter. I believe the biggest issue there (which we could fix anytime)
> is that the d=3 comments spread throughout the chapter might work better as their own
> subsection, as we did in the realizations chapter. Let's do that in parallel with item 6 and
> continue.

So item 30 is done: the PI has read both second versions, the realizations chapter as item 35
rebuilt it and the reduction chapter as it stands at `842af203`. The three long chapters are
released. The one point is work log item 36, which runs beside item 6.

**The comments at `d = 3` of the reduction chapter**, ten places: the paragraph of "The induction"
on the two forms of claim (b) and the polarity (22 lines); one sentence of the opener of step (3);
and a paragraph "At `d = 3`" after each of eight proofs (the two base cases, the three lemmas of
step (3), parallel edges, the loops, the theorem). The eight are where item 28 put them, by the
PI's answer of 2026-12-08 ("Let's move the closings out."), which `blueprint/AUTHORING.md` has as
principle C, *Where a proof ends*.

**The coordinator's readings, not the PI's words.** (1) The long chapters also gather their
comments at `d = 3` in a subsection, as two chapters now do by the PI's word (32 (e), and here);
how that applies in each is its builder's call, marked for the PI. (2) Item 6 has no stop at its
opening commit: the plan of 2026-12-03 has none, and the PI chose none of the four offered. The PI
is told when the opening lands.

## After the read: the rules, the lifting chapter's order, a term, dimension two (2026-12-19)

Put while item 6's first group was being built. Each of the PI's answers is to a point of the
coordinator's, given before it.

**A term.** The lifting chapter's builder had no name for a picture at which `dim L(q)` is least
over the admissible pictures, and proposed "regular picture"; the coordinator's decision C6
(`lifting.md`) kept the overview's words and put the name to the PI.

**PI, 2026-12-19:**

> Yes, the builders may introduce terminology like "regular picture" when appropriate, e.g. when
> the same construction or idea is repeated in words a lot. Any other questions waiting on me?

So a builder may define a term for a construction or an idea that the text repeats in words, the
lifting chapter's group 2 for this one. `blueprint/AUTHORING.md` has it in principle B, beside
*Sizes and objects in symbols*.

**Four points**, put as what would be cheaper to hear now than after six groups: (1) the coordinator
took the pass of the rebuilt realizations chapter as keeping the rules of *The main line* for the
long chapters, while `blueprint/AUTHORING.md` said "on trial": is the trial over? (2) The long
chapters gather their comments at `d = 3` in a subsection, as the PI asked of the reduction chapter:
right? (3) In the lifting chapter the statement about the general lifted picture, with "one lifted
picture suffices", is the second subsection, where the overview has it last, so that the
subsections on the embedding, the flat picture and the dimension of the lifting space each end with
what they give the induction. (4) A lifted picture is defined from `d = 2`, where it has no height
and is the planar framework of the picture, so that the flat rank is the embedding at `d' = 2`;
pencil realizations stay at `d ≥ 3`.

**PI, 2026-12-19:**

> 1. Yes, let's proceed.
> 2. Yes
> 3. This is a bit hard to judge without reading the end result. Let's make sure the explanation is clear.
> 4. OK. I think we decided to move discussions of d = 2 out of the main chapters previously but this might be a place where a reference to those discussions would be appropriate here (by the way can you point me to those discussions and what they say about pencil realizations?)

So (1) the rules of *The main line* are kept, and `blueprint/AUTHORING.md` says so; (2) the comments
at `d = 3` of each long chapter are a subsection; (3) the order stands, to be judged at the PI's
read, and the chapter must explain it (`lifting.md`, C1: the subsection on the general lifted
picture says that each of the next three ends with a case of its statement, and the last group
re-reads the opening's paragraph on the order); (4) lifted pictures are defined from `d = 2`.

**Where dimension two is told, as shown to the PI.** No decision of the record is in the words "move
`d = 2` out". At the short stop of 2026-12-08 the PI chose "Let `d ≥ 3`" in every statement and
kept the reading at `d = 2` (`item21-for-the-pi.md`). The rebuild of "The definition" (35 (a),
2026-12-18) cut its three sentences as off the main line, in the part the PI read and passed: "The
same definition can be made at `d = 2`. There `Π_v` is all of `K^3` and `Π_v^⊥` is zero, so the
pencil realizations in dimension two are the hinge-coplanar panel realizations. Dimension two is in
the range of the embedding of a lower dimension." The case is told today in four places: the
opening of `pencil-d.tex` ("At `d = 2` the `(d-3)`-flat is empty, and a pencil realization is a
hinge-coplanar realization: the body-and-pin frameworks with collinear pins of Jackson and
Jordán"), the only place with the credit, in a file that item 9 deletes;
`lem:pencil-d-embed-realization`, stated for `2 ≤ d' ≤ d`, which does not say what a pencil
realization is at `d' = 2`; the Lean statement `exists_hasPencilPlaneRealization_one_iff`
(`Pencil/Grade/Realization.lean`), pinned by no node since 35 (a); and the overview's section 4, on
the planar framework. For pencil realizations it is one fact: in the plane the second condition is
empty, and a pencil realization is a hinge-coplanar one. The coordinator's plan: the lifting
chapter's group 3 tells it once at the embedding lemma, with the credit and, if the node has room,
the pin, and the definition of a lifted picture points there (`lifting.md`, C11).

**PI, 2026-12-19:**

> OK, we should add pointers there in a few other places where a reader might be naturally curious
> about d=2. (Can be done in a later step, perhaps)

So the pointers are work log item 37, after group 3.
