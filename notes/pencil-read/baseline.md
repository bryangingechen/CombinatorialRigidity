# The baseline cold reads, merged (Phase 45a, slice 1; 2026-11-15)

Two cold reads of `pencil.tex`, `main-component.tex` and `pencil-d.tex` as they stood at the
phase's open: `baseline-reader-a.md` and `baseline-reader-b.md`, on the brief of
`notes/Phase45-design.md` §4. Each reader was a fresh agent given the reader of D4 and the three
chapters only. **They read the chapter source with the `\lean`, `\leanok` and `\uses` lines
stripped** (`reader_copy.py`), not the rendered pages, so their line numbers are the copies', and
references to other chapters were unresolvable for them, as for a reader with these chapters alone.
This file is the coordinator's merge. The reports are evidence about the text, not instructions.

## How far each got

| | A | B |
|---|---|---|
| `pencil.tex` | all | all |
| `main-component.tex` | checked to 2402 and 3301–3984; the rest skimmed | all read; checked to about 2400 |
| `pencil-d.tex` | in order to 2190, then the coverage, the reduction and Part C's openings | in order to 840, then only what `d = 3` needs; stopped at 5160 |
| began skimming | road map, line 159; for good at the ears with three or four interior bodies | road map, line 179; for good at the ear data |

Both stated the theorem correctly and gave a correct outline of Parts A and B at `d = 3`. Neither
could give Part C or the ears in dimension `d ≥ 4` beyond their summaries. Neither found a
mathematical error. Both said a rigidity theorist would not get through the text as it stands.

## Against the diagnosis at the open (design doc §2)

All six findings held, each reported by both readers without having seen them: the theorem not
stated plainly at the start (1), the road map before every definition (2), the order of the work
(3), no figure (4), the formalization's language in statements and proofs (5), side material in the
main line (6). On (2) both said the same thing: the road map, and its six observations most of all,
was unreadable where it stands and "the best summary in the text" once `main-component.tex` had
been read.

## What the readers found that the diagnosis did not

- **F1. The `d = 3` theorem has no closed proof in any contiguous part.** The flat split, the three
  lemmas behind `thm:pencil-x0-theorem-s`, all of Part A and all of Part C are in `pencil-d.tex`;
  the theorem's own proof is two forward references to that chapter's last page. (A 7, 10, 14; B 11,
  §8.)
- **F2. The prerequisites are never stated.** The deficiency and `G̃`, `D`, a hinge-coplanar
  realization, the extensor of a hinge, splitting off, the merged deficiency, the relative screws
  and every rank-addition lemma are defined in other chapters and not recalled. Both readers
  filled in the deficiency from memory of Katoh and Tanigawa. (A §1, §5.4; B §1, §4, §5.1–2.)
- **F3. Point and normal change places.** `pencil.tex` has normals `n_v` and points `q_v`;
  `main-component.tex` defines the rank by the framework "whose panel normal at each body is
  `p_v`"; `pencil-d.tex` has `b_v`, "the normal", also called the point, and `Π_v`. Both readers
  called this the largest single source of friction. (A 9, 16; B 6, §8.4.)
- **F4. Symbols do double duty**: `q` (a point of `K⁴`, then a picture), `k` (the grade, then the
  number of interior bodies), `ρ`, `W`, `D`, `σ`, `P`, `h`, `s`, `L`; and "generic" and "core" are
  used against their usual senses. (A §4; B §4.)
- **F5. The statement a panel-hinge reader would quote is never made.** Both readers proposed it
  themselves, from the polar paragraph opening `pencil-d.tex`: a simple graph has a panel-hinge
  framework with adjacent panels distinct, each hinge the intersection of its two panels, at the
  deficiency rank, in which the hinges on each panel are concurrent. *Checked at the definitions, 2026-11-15*: `def:pencil-d-distinct-motive` asks independent
  normals at adjacent bodies, and at `d = 3` the polarity carries it to the form with distinct
  points (`lem:pencil-d-rank-agrees-three`). Slice 2 words it for the new chapter.
- **F6. No motivation.** Why hinges both coplanar and concurrent, what the theorem says about
  molecules, and what the third claim is for. (A Q1, Q5; B Q2, Q6.)
- **F7. The input from dimension two is asserted, not located.** Part B rests on Katoh and
  Tanigawa's Theorem 5.6 at `d = 2` over every infinite field; neither reader could tell where that
  is proved or whether it is circular. (A §5.2, Q2; B §5.3, Q3.)
- **F8. Unused or superseded results in the path**: the polarity and the cycles, the closed ear,
  `rem:pencil-jj-count`, the 135-line remark `rem:pencil-x0-flatness`,
  `thm:pencil-d-deficiency-two-le-three`. (A §8.5; B §8.5.) (The theorem was deleted
  in 45a: design doc §6 S1.)
- **F9. The `K₄` paragraph stops short.** It shows that no realization of the 4-cycle at its
  deficiency rank extends to `K₄` and never says how `K₄` is realized (by the flat configuration,
  whose 4-cycle has rank 17, as reader A worked out). Its count "rank 14 plus the span of the four
  hinges" has no support where it stands. (A 5, Q6.)

## Two defects, both fixed in slice 1

- **The self-duality is used.** `pencil.tex` said twice that the theorem's proof does not use
  `lem:pencil-self-dual`, but `lem:pencil-d-rank-agrees-three`, which that proof cites, does (B §5.9;
  confirmed in the source). Both sentences now say where it is used.
- **`lem:pencil-insertion-two`, last paragraph**: "for the same curve with the two planes
  exchanged" was not reconstructible (A 13, B §5.6). The exchanged construction is now written
  out; the argument is unchanged.

## What worked, to keep

In both reports: the paragraph on lifting a picture (`sec:pencil-main-component-route`; "it should
be on page one", A); the `K₄` and two-edge examples; the scene-analysis framing with its exact
sources; the theta example `ex:pencil-theta` ("by far the most useful passage", A); the gap
`def₂ − def₃` that the heights recover; the scheme of picture, height and count that every step
follows (`sec:main-component-cut`); the prose plan of the contraction step; the table of cases of
the coverage ("the single most efficient object", A); the `K₂,₃` discussion; the comparison with
Katoh and Tanigawa's cases; and, in `pencil-d.tex`, the polar paragraph, "the dimension enters in
three places", and the remark after `thm:pencil-d-generic` that proves the third claim at `d = 3`
in a dozen lines.

## The readers' questions for the authors

The new chapter should answer these in its text; slice 2's outline says where. A Q1–Q12 and B
Q1–Q10 in the reports. The ones that bear on the mathematics, not the exposition, are in the
design doc's §6 and §7.
