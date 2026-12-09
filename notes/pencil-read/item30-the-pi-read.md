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
