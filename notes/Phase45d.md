# Phase 45d — RESTRUCTURE: the three pencil chapters rebuilt as five (work log)

**Status:** in progress, opened 2026-11-18 with the PI; the fourth and last sub-phase of Phase 45
(PENCIL-READ). Items 1 to 5, 8, 14 to 29 and 31 to 34 of 35 closed (the PI reopened 19 as
item 22). **The reduction chapter, `pencil-reduction.tex`, is the exemplar** (signed off
2026-12-02, *Decisions*): the pattern for the other four chapters is that file with
`blueprint/AUTHORING.md` principles A to F. The realizations chapter landed 2026-12-03 (item 5);
item 21's stop rewrote both (items 22 to 29). In the PI's read (item 30) the exemplar's opening
is rewritten by a rule on trial (item 32); the PI passed it and the paragraphs that took its
sentences, and approved symbols for realizations, which six places now use (2026-12-17, 18). The
realizations chapter's opening is rewritten the same way (32 (d), 2026-12-18); the PI read it to
line 220, did not pass it (32 (e)), and approved a rebuild of the chapter on another outline, with
rules on trial (item 35). **Next: item 35 (a), its opening and first subsection, in a fresh
session; the PI reads it before (b) to (e). Also open: the rest of the reduction chapter.** Plan and the PI's words: `notes/Phase45-design.md` §1, §9.

## Current state

**Both written chapters have their second versions (2026-12-08)**: items 26 and 28, place by place
in `notes/pencil-read/realizations.md` and `reduction.md`, *The second version*. With them: S23
deleted; the audit of item 26's statements, every pinned statement faithful and its twelve
wordings fixed (`notes/pencil-read/realizations-lean-audit-2.md`); and the three Lean trials,
which passed the PI's tests (items 22 to 25, 29 and 31). **The PI has read the two openings (item 30, begun
2026-12-08)**: a list of conventions and of sentences about the text, where the chapter's logic
should be. A rule is on trial for it, from how the reference papers open their sections (item 32;
`blueprint/AUTHORING.md` principle F). **The sample, the opening of `pencil-reduction.tex`, is
passed**: the PI read its lines 1 to 43 on 2026-12-17, and on 2026-12-18 the paragraphs that took
its sentences (32 (c)), after four places were rewritten (`reduction.md`, *The opening by
principle F* and *The PI's read of the paragraphs*).
**Items 33 and 34 landed (2026-12-17)**: no node of the realizations chapter has more than three
pins; the two-pencil lemma is two nodes, and `N[v]` and `N_{≥3}[v]` have their own definition,
`def:pencil-closed-nbhd`. **Item 20 landed (2026-12-17)**: no sentence of the overview has an
object that asks, needs or keeps (`notes/pencil-read/item20-objects.md`). **32 (d) landed
(2026-12-18)**: the opening of `pencil-realizations.tex` is its purpose, the order of its
subsections and four sentences of conventions, 395 words where there were 1,688; every other
term is defined where the chapter first uses it, the table of the four comparisons ends the
chapter, and the definition carries `(C, b, Π)`, with `R(G, C)` and `Z(G, C)` after it
(`realizations.md`, *The opening by principle F*, with eight builder's calls). **32 (e) is held
(2026-12-18): the PI read lines 1 to 220, did not pass them, and approved a rebuild** (item 35). Every answer of the stop (item 21) is in the
PI's words in `notes/pencil-read/item21-for-the-pi.md`. The chapters' text, the three long
chapters among it, waits for the rest of the read.

**What the stop has changed in the pattern**, for every chapter's builder, beside the exemplar
(which shows those that apply to it, since item 28; the realizations chapter shows the one
name and the symbols, since item 26): at `d = 3` a pencil
realization has one name, with its points as data (the term "pencil realization with points"
goes); a paragraph on the construction at `d = 3` follows its proof, and is not the proof's
last paragraph; `N[v]` and `N_{≥3}[v]` for the closed neighbourhood and its bodies of degree
at least three, `T` for a set of bodies, `S` for motions; a formalization note says what the
proof does, what the formalization does, and why; the text's simpler argument is told even
where the Lean cannot follow it, with a note that gives the reason (7.2); sizes in symbols
wherever a sentence is matched against an item of a theorem, and a symbol for an object named
twice, such as a realization `(C, b, Π)` with `R(G, C)` and `Z(G, C)` (2026-12-18); a term of an earlier chapter
glossed at its first use, and no longer in "Throughout" (item 32); a fact told once, and a subsection's opener that
does not give the proof; "hinge" for its extensor as a stated abuse, said once; "Let `d ≥ 3`"
in every statement; a title says "in every dimension" only where a separate statement at
`d = 3` stands beside it; the line of *Objects do not act* as principle A has it; no target
for a chapter's length; and, on trial since 2026-12-18 (item 35 shows them first): the main line
first, the text's objects a paper's (`A_e`, inclusions, triples), one level of roadmap.

**The exemplar** has the six rounds of the sign-off in it, each with its rule (*Decisions*,
item 2; `blueprint/AUTHORING.md` principles A, B, D and F). **One fact that item 28 cut
from it rests on a command**: the example of its paragraph on why two-edge-connected (two
5-cycles joined by an edge and by a chain with five interior bodies, whose ends are not the
edge's: item 11 added that clause from the graph the command names) is in the class where the
first five rows of the `d = 3` table fail, by `printf 'Nhc?HC@@K??@?@??__G\n' |
PYTHONHASHSEED=0 python3 notes/scripts/natural/shortrows.py --g6 --show 2`. The chain row then
removes the chain, and the bridge is by inspection. Item 10 moves the example, as written, to
the overview (its entry has where the cut sentences are).

**Prose the PI has not read**, for the stop at the close (the exemplar is read):

- of `pencil-theorem.tex`: the sixth round's rewording of "The reduction" ("Why every
  multigraph" and its next paragraph, the case "The loops"); "Mutually incident bodies" and its
  lemma, the reduction's proof with its case "The loops", the figure's caption, the
  dimension-`d` paragraph, "Where the cases of the reduction are proved", "What is new" (read
  by the coordinator on 2026-12-02, who would pass them);
- elsewhere, not read by the coordinator on 2026-12-02 either: about thirty recast sentences of
  `pencil.tex` and `pencil-d.tex`; the thirteen notes of item 15; item 14's three nodes and its
  remark. Item 11's cold reads take these with their chapters, and item 13 puts the list to the
  PI.

- of `pencil-realizations.tex`: lines 1 to 220 read on 2026-12-18 and not passed, the rest read by
  the PI in no version. At the stop of 32 (e): its opening (lines 1 to 52) and the paragraphs that took its sentences
  (`notes/pencil-read/realizations.md`, *The opening by principle F*, with their lines). Then its
  second version (item 26; the same file, *The second version*) and item 31's fixed sentences
  (`realizations-lean-audit-2.md`, *The fixes as written*), read at item 30. Of `pencil-theorem.tex`
  with it: the theorem's Lean note, "Where the details are" with three rows of its table, the
  sentences before the dictionary (item 5); the degree, before the definition of nondegeneracy, the
  proof of `lem:pencil-lifted-lose-nothing` (`∧` for `∨`), the sentence on the bound `4 - |S|` (item
  11); four citations of the new lemma on mutual incidence, one in that proof and one in that table
  (item 26). Of the old chapters: the openings of `pencil.tex` and of `sec:pencil-d-nondegenerate`;
  two citations of the new lemma in `pencil-d.tex` (item 26).
- of `pencil-reduction.tex`, read and signed off: the ten places that item 11's merge of its
  reads changed (`notes/pencil-read/reduction.md`, F1 to F9); its second version (item 28;
  the same file, *The second version*, lists the places), which the PI reads at item 30; and
  the sample of item 32 (b): the opening, read by the PI on 2026-12-17, and the five paragraphs
  that took its sentences and two reworded sentences, read on 2026-12-18 (32 (c)), with the
  four places rewritten that day (the same file, *The PI's read of the paragraphs*); not read:
  the six places that took the symbols (the same file, *Symbols*). With
  it: one sentence of `pencil-theorem.tex`, the order of the three cases on at least three
  bodies in the reduction's proof; and the four rules of `blueprint/AUTHORING.md` as worded.
- of `pencil-theorem.tex`, item 20's 105 rewritten places: `notes/pencil-read/item20-objects.md`.

RESTRUCTURE replaces `pencil.tex`, `main-component.tex` and `pencil-d.tex` by five chapters in
the order of the sections of `pencil-theorem.tex`, each result told once. The inputs are slice
9's node table (`notes/pencil-read/rebuild/slice9-node-table.md`, its fates read with the PI's
answers of design doc §9.1), the list MERGE left (`notes/Phase45c.md` *Hand-off*, (a) to (g)),
and the ten decisions of §9.1. The work is blueprint text, with these exceptions, each agreed by
the PI: pins that move with their nodes; the near-empty Lean files folded (item 8); S18 and S19;
the theorem renamed with "mutually incident"; items 14 and 16; the fifth round's deletion; and
item 17. No main result's statement changes.

**Not pushed.** The PI holds the push of master until RESTRUCTURE closes: a push publishes the
blueprint, and until the close the old chapters stand beside the rebuilt ones.

## Architectural choices made up front

- **Five new files, the old three shrinking to nothing.** Each slice creates one chapter file,
  moves its environments out of the old files, and leaves the old files building. The last chapter
  slice deletes what is left of them. Working file names, the coordinator's, revisable in decision
  7's table: `pencil-realizations.tex`, `pencil-lifting.tex`, `pencil-reduction.tex`,
  `pencil-induction.tex`, `pencil-nondegenerate.tex`, entered in `main.tex` after
  `pencil-theorem.tex` in that order.
- **The three long chapters land in several commits each** (the PI, 2026-12-03; *Decisions*).
  Items 6, 7 and 9 each open with one commit, by one hand, that creates the file with the
  chapter's opening and each subsection's first paragraph (principle F); then one commit to each
  group of subsections moves that group's environments out of the old files and writes the rest
  of its text. Item 5 is one commit. The gates are green at every commit, and each commit's
  message accounts for the rows of its group. Sizes of the old text, as the proposal of
  2026-12-02 counted them (not re-counted): about 800 lines for item 5, and about 2,400, 5,000
  and 2,500 for items 6, 7 and 9; the exemplar is 700 lines.
- **No label is renamed before the close** (decision 7). A merged node keeps the every-dimension
  label; the `d = 3` label it absorbs is re-aimed at every `\cref` and `\uses` in the same commit.
- **A merge starts by reading both proofs** (design doc §9.3). Slice 9 compared most twins by
  statement. A pair that is not a case stays two nodes and goes on the list for the PI's next
  stop, under *Blockers*.
- **Every row of the table is accounted for in its slice.** The slice's commit message gives the
  rows it took by fate (keep, restate, move, merge, drop) and any row whose fate it changed, with
  the reason. A dropped node's Lean stays, unpinned (decision 3).
- **Each chapter opens with two or three sentences** naming the section of the new chapter it
  supports and what it adds, and uses that chapter's symbols (decision 8, items 1 and 10). A
  paragraph on the order of its subsections follows, and each subsection opens with its place in
  the argument (`blueprint/AUTHORING.md` principle F, *Where it is used*; *Decisions*).
- **The new chapter's citations follow each merge in the same commit**, so the gates stay green;
  its new prose (section 6's paragraph, section 8's sentence, section 9's additions) is item 10.
- **RESTRUCTURE has no red node.** Its two new nodes (decision 6) and the radical bound (decision
  5 (c)) are pinned on Lean that exists, so the red-node gate of a phase open has nothing to read;
  the reading it would force is the reading of both proofs before each merge. The nodes of item
  14 land green, each in the commit that proves it.
- **Gates per slice**: `blueprint/verify.sh`, `blueprint/lint.sh`, `scripts/blueprint-deps.py`
  (the moves of decision 4 re-checked with it), `notes/check-phase-note.py`; a slice that touches
  Lean adds a full `lake build` and `lake lint`.

## Lemma checklist

One commit each unless the item says otherwise. Sections are named by their labels; the table's
"One development" paragraph is the outline of each chapter.

- [x] **1. The reduction** (`pencil-reduction.tex`; the new chapter's section 5). Landed:
  `lem:pencil-cut-nondegeneracy` merged into `lem:pencil-d-cut-reposition` as its case at
  `d = 3`; `lem:pencil-contraction-deficiency` moved to `molecular-induction.tex`.
- [x] **2. The first stop with the PI.** The reduction chapter read as the exemplar, 2026-11-20
  to 2026-12-02, in six rounds (*Decisions*): the induction restated, base cases first; one
  subsection to a case; "mutually incident"; the base case's formalization note as prose; the
  fifth, with item 17; the sixth, objects that act. **Signed off by the PI 2026-12-02.**
- [x] **3. S18 and S19** (design doc §6), approved by the PI 2026-12-02. Landed, one Lean commit
  each: S18 the lemma `Graph.SimpleConnectedTwoLeDegree.of_twoEdgeConnected` at its four sites;
  S19 the two contraction corollaries, restated with their nodes, take `G.Simple`.
- [x] **4. The moves of decision 4 that no chapter slice makes** (landed 2026-12-03): to
  `deficiency.tex`, `sec:main-component-sparse` and `sec:molecular-deficiency-chains`; of the other
  rows of the eighteen, item 1 moved one, item 5 has one, item 10 two, and item 6 keeps one.
- [x] **5. Pencil realizations** (`pencil-realizations.tex`, label `sec:pencil-realization`;
  sections 1 to 3; landed 2026-12-03, one commit; its second version is item 26's, eighteen
  nodes). The merges, the three dropped nodes and the pair not merged are in `db7746ce`'s
  message and `notes/pencil-read/realizations.md`. Left for item 9:
  `lem:pencil-d-nondegenerate-maps` and `-feasible`, which use the embedding.
- [x] **21. The stop at the realizations chapter**, a short one (the PI, 2026-12-03,
  *Decisions*), held 2026-12-08 in two sessions. Every bullet of
  `notes/pencil-read/item21-for-the-pi.md` is answered there, in the PI's words, with three
  points of this log's *Blockers* and two questions of the coordinator's. The work it made is
  items 22 to 30. The PI has not read `pencil-realizations.tex` whole: that read is item 30.
- [x] **22. The incidence lemma, adopted** (the PI, 2026-12-08, bullet 1; landed 2026-12-08, one
  Lean commit). `dotProduct_point_eq_zero_of_isLink` (`Pencil/Motive.lean`) at the eleven
  calls; with `dotProduct_point_eq_zero_of_mem_closedNbhd` it pins the clause at `d = 3` of
  `lem:pencil-d-mutual-incidence`. Item 26's three debts are paid with it (*Decisions*).
- [x] **23. S23: `exists_coplanarPanelRealization_cycle` deleted** (bullet 5; six lines, no
  caller, no node). One Lean commit, with the deletion gate's grep; landed 2026-12-08.
- [x] **24. S22, a trial** (bullet 5): `exists_extensor_two_pencils` from `…_iff_grade`. Passed the
  PI's test; landed 2026-12-08 (`0300b2b8`); the two `d = 3` theorems take the normal of `u` nonzero.
- [x] **25. S24, a trial** (6.3). Passed the PI's test; landed 2026-12-08 (`63a592c8`): the two
  transport lemmas of `lem:pencil-self-dual` take `C ≠ 0`.
- [x] **26. The realizations chapter, its second version** (text; 6.1, 6.2, 6.3, 6.5, 6.6 and 6.7;
  landed 2026-12-08, place by place in `notes/pencil-read/realizations.md`, *The second version*).
  Item 35 rebuilds it.
- [x] **27. `lem:decomposable-extensor-span-unique` restated for `j` vectors** (6.8;
  `meet.tex`), both Lean names pinned, and "its argument applies" out of the pencil chapters'
  eight citations. Text and a pin; one commit.
- [x] **28. The reduction chapter, its second version** (text; 7.1 to 7.10; landed 2026-12-08,
  place by place in `notes/pencil-read/reduction.md`, *The second version*), with four rules of
  `blueprint/AUTHORING.md`. Its opening has been item 32 (b)'s since.
- [x] **29. The singleton bound, a trial** (the PI, 2026-12-08; `lem:deficiency-singleton-bound`;
  S26): both theorems from `def(P) = s(V(G)) − Σ s(Y)`. Landed 2026-12-08; kept by the PI on
  2026-12-17; `fmlnote:singleton-bound-split` deleted.
- [ ] **30. The PI's read of the two second versions**, a stop (the PI, 2026-12-08: "Sure,
  let's have them wait for the read."). After items 26 and 28: `pencil-realizations.tex`
  whole, which the PI has read in no version, and what item 28 changes in
  `pencil-reduction.tex`. Items 6, 7 and 9 wait on it; the Lean items (22 to 25 and 29) do
  not, and run while the PI reads. The audit's fix 9 (item 31), the PI's, landed 2026-12-17 in
  the audit's wording. **Begun 2026-12-08**:
  the PI's words on the two openings are `notes/pencil-read/item30-the-pi-read.md`, and item 32
  is what they made; the rest of the read is open.
- [x] **32. The openings** (the PI, 2026-12-08, at the read: "Yes, let's try that."). (a) The rule:
  `blueprint/AUTHORING.md` principle F, *The opening, and where the rest goes*. (b) The sample, the
  opening of `pencil-reduction.tex`, landed 2026-12-08. (c) The PI passed its opening 2026-12-17
  and its paragraphs 2026-12-18, after four places were rewritten (`item30-the-pi-read.md`;
  `reduction.md`, *The opening by principle F*). (d) The opening of `pencil-realizations.tex`,
  landed 2026-12-18 (`realizations.md`, *The opening by principle F*). (e) The PI's read of (d),
  2026-12-18, to line 220: not passed; a rebuild approved, item 35.
- [x] **31. The audit of the realizations chapter's second version, and its wording fixes**
  (`notes/pencil-read/realizations-lean-audit-2.md`): the pinned statements are faithful; nine
  fixes landed 2026-12-08, fixes 4 and 5 with item 22, fix 9 (the PI's choice) 2026-12-17.
- [x] **33. The nodes of `pencil-realizations.tex` with four or more pins** (the PI,
  2026-12-17: "Let's fix all of them."; principle D). Landed 2026-12-17 (docstrings only): four
  nodes to three pins, two split by item 34 (`realizations.md`, *The pins*).
- [x] **34. The two splits of item 33** (the PI, 2026-12-17: "The suggested splits look
  reasonable."). **Landed 2026-12-17, one Lean commit** (docstrings only): the new
  `lem:pencil-d-two-pencil-hinges` takes part (2) of `lem:pencil-d-two-pencil-extension`, and the
  new `def:pencil-closed-nbhd` (`N[v]`, `N_{≥3}[v]`, ten `\uses`) stands before
  `lem:pencil-d-mutual-incidence`. The calls: `realizations.md`, *The splits (item 34)*.
- [ ] **35. The realizations chapter rebuilt on the outline of 32 (e)** (the PI, 2026-12-18: "1-3
  sound good, and let's try the rules that you suggest."), by `blueprint/AUTHORING.md` principle F,
  *The main line*; one subsection to a commit, gates green at each, and each commit says where its
  nodes went. Subsections: (1) the definition; (2) the hinge of an edge
  (`lem:pencil-d-two-pencil-extension` and `-hinges`, then `lem:pencil-d-mutual-incidence` with
  `def:pencil-closed-nbhd`, and `lem:pencil-d-point-configuration`); (3) the deficiency rank,
  distinct panels and nondegeneracy, in dimension `d`; (4) dimension three (the points, the
  polarity, the two forms of claim (b), nondegeneracy by points, the two necessary conditions);
  (5) what no proof uses (the cycles, the determinant, `rem:pencil-d-strongest`, the sheetworks).
  **(a) The opening and subsection (1), on `notes/pencil-read/realizations-sample-32e.tex`**: a
  Lean commit, docstrings only, as `def:extensor-through-flat` is folded into the definition's
  note (its 16 mentions in the chapter re-aimed, its three pins re-homed or unpinned, its nine
  mentions in the docstrings of `Pencil/Statement.lean` and `Grade/Realization.lean` reworded:
  `lint.sh` check 9); `def:pencil-panel-realization` and `lem:pencil-d-agrees-three` open
  subsection (4), and mutual incidence stays in (1) until (b). **Then a stop: the PI reads (a).**
  (b) to (e): subsections (2) to (5); the table of the four comparisons cut or kept as the PI says.
- [ ] **6. Lifting pictures** (`pencil-lifting.tex`; section 4 and section 8's embedding), in
  several commits (*Architectural choices*). With
  it the four pairs of MERGE's list (a), and the mark on `lem:pencil-d-lift-realization` if that
  node lands here and not in item 9. Also item 14's three nodes of `sec:main-component-jj`
  (`lem:pencil-lifting-space-dim-le`, `cor:pencil-deficiency-count`,
  `rem:pencil-parameter-count`), with the fate keep.
  *From item 5*: `pencil.tex` is one subsection, the sketch of lifting
  (`sec:pencil-main-component-route`); the note after `lem:pencil-d-point-configuration`, on
  labels that are not edges (row 7 of `sec:pencil-d-realization`), merges into the note on the
  ambient sets when this item writes it.
  *From item 21*: `lem:screw-embedding-rank` stays with the embedding, beside the two lemmas
  that cite it, with the fate keep (the table: move; the PI, 2026-12-08).
  *From item 28, a debt*: the note after `lem:pencil-d-nonsimple-case` (why the Lean lets
  `S(w)` be free) is to point at the note on the ambient sets (the PI, 7.2). No such note
  exists yet, so it cites `sec:molecular-rigidity-matrix-blocks`; this item adds the pointer.
- [ ] **7. The induction on lifted pictures** (`pencil-induction.tex`; section 6), in several
  commits (*Architectural choices*), or two chapters, the steps and then the case analysis, if
  it runs long. With it: the
  four derived chain-step nodes merged (list (b)); the radical bound as its own lemma (list (c));
  the two new nodes of decision 6; the sentences of list (d) that live in these sections; why
  `d + κ ≤ 6`, in three sentences, at the stars-three node (decision 8, item 7).
  *From item 15, seen and not changed*: the note of `lem:pencil-d-two-stars` gives only the
  inclusion of the kernel in the sum of the stars (the Lean proves the other from
  `ȳ ∧ ū = 0`); the third condition in the proof of `thm:pencil-d-open-ear-four` asks that
  `y_1`, `y_3` be independent, which the Lean's condition does not, and no later step of that
  proof uses it.
- [x] **8. The near-empty Lean files folded** (`e06f2946`): three declarations moved unchanged
  into `Grade/Chain.lean`, `MainComponent/Ear.lean` and `Grade/Arms.lean`, their files deleted.
- [ ] **9. Nondegenerate realizations** (`pencil-nondegenerate.tex`; section 7 and section 8's
  lifts), in several commits (*Architectural choices*). The old three files are empty after its
  last commit and are deleted there, with their `main.tex` lines.
  *From item 15, seen and not changed*: the last paragraph of the proof of
  `lem:pencil-d-good-ear` says that the statement of `lem:pencil-rigid-good-ear` gives
  `|X| ≥ 3` and `s(X) ≤ 1`, and part (iii) of the same proof derives both another way. The
  table merges `lem:pencil-rigid-good-ear` into this node (row 126), and the node's note cites
  that lemma twice, so the merge rewrites the note.
  *From item 5*: `lem:pencil-d-nondegenerate-maps` and `-feasible` (rows 92 and 93, fate keep)
  are left in `sec:pencil-d-nondegenerate`, as they use the embedding of item 6's chapter; their
  statements still say "nondegeneracy-feasible".
- [ ] **10. The new chapter's own edits**: section 6's paragraph on three or four interior bodies
  by the radical argument; section 8's sentences on the range and on `d = 7`; section 9's
  additions (that the pairing proof existed, its idea, a link to the last commit that formalized
  it; the paragraph of open questions, decision 9; the Maxwell–Cremona and Whiteley's-count
  remarks the table moves there); its guide to the details re-aimed at five chapters. Decision 9's
  five entries of `notes/IdeaBacklog.md`, checked present or added. From item 14: one sentence
  on how large the pencil realizations are among the molecular frameworks, and in the
  paragraph of open questions, what the other families of pencil realizations are.
  *From item 21*: `N[v]`, `N_{≥3}[v]` and `T` defined in the preliminaries and used in
  statements and conditions (6.7; the two have their node, `def:pencil-closed-nbhd`, in the
  realizations chapter since item 34, and the preliminaries cite it); in the section on the induction
  is introduced, why the class is larger than the two-edge-connected graphs, with the example
  at `d = 3` and "ear decomposition" once (7.1, from the reduction chapter). **Moved, not
  rewritten**: the sentences that item 28 cut are lines 279 to 293 of
  `blueprint/src/chapter/pencil-reduction.tex` at `3f9421c5` (from "The induction on lifted
  pictures"; `git show 3f9421c5:blueprint/src/chapter/pencil-reduction.tex`), and the example
  in them is a checked fact (*Current state* has its command).
- [ ] **11. Two reads of each rebuilt chapter, of the whole chapter, at its completion** (the
  PI, 2026-12-02 and 2026-12-03, *Decisions*; they were cold reads of new prose only, at the
  end), so that a read's findings reach the next chapter's builder; banked in
  `notes/pencil-read/`, with their fixes. The first reader is the cold reader of design doc §4.
  The second is given the exemplar and the PI's six rounds
  (`notes/pencil-read/exemplar-rounds.md`), and reads for what those rounds
  found, which the five cold reads of `pencil-theorem.tex` did not report. The reduction
  chapter's reads run beside item 5's (the coordinator's scheduling). A carried note or proof
  is read with the rest: the thirteen notes of item 15, item 14's three nodes and its remark,
  and the exemplar's prose of the fifth round and of item 17 among them.
  *Done for the realizations chapter (2026-12-03)*: the two reads and a Lean audit of its
  statements against their pins, banked with their merge, `notes/pencil-read/realizations.md`,
  in which each finding is fixed or recorded; the fixes are in the chapter and, where it tells
  the same thing, the overview. *Done for the reduction chapter (2026-12-03)*: the two reads,
  banked with their merge, `notes/pencil-read/reduction.md`; as the chapter is signed off, ten
  places are fixed and the rest is recorded for item 21. *Open*: the reads of the three long
  chapters, each at its completion.
- [ ] **12. The table of labels and names** (decision 7), put to the PI and applied by a
  committed script: the labels 45b's rule left reading badly, the `-d-` infix where the twin is
  gone, the `sec:main-component-*` labels, the file and directory names. With them the two labels
  and the figure file that keep "cross-incidences" (`rlem:pencil-theorem-cross-incidences`,
  `fig:pencil-cross-incidences`, `figures/pencil-cross-incidences`), and then the word's entry in
  `blueprint/lint.sh`'s vocabulary check. *From item 28*: labels for the seven subsections of
  `pencil-reduction.tex`, which has none and names them by position (7.10; `reduction.md`, P10).
- [x] **14. How large the pencil realizations are among the molecular frameworks** (added by the
  PI, landed 2026-11-24; *Decisions*; `MainComponent/Parameters.lean`): (a)
  `lem:pencil-closed-nbhd-det`, here; (b) its other three nodes are item 6's, its question 10's.
- [x] **15. The thirteen one-sentence formalization notes of `pencil-d.tex`, rewritten as prose**
  (landed 2026-11-24, three commits; the pattern `git show 97668559`, the rule principle D's *A
  note is prose, not a slot*). Each note was read against its pin's body, and none was false.
  What the read saw and did not change is with items 7 and 9.
- [x] **16. The reduction over loopless multigraphs, the loops handled once** (added by the PI,
  landed 2026-11-24, one commit; *Decisions*): `Graph.pencil_reduction`, and
  `Graph.graded_pencil_realization_theorem` for the loops. No main result's statement changed.
- [x] **17. The parallel-edges step: the contraction alone, and the rank by motions** (landed
  2026-12-02; S21 of design doc §6). `hasGradedPencilRealization_of_parallel` (it was
  `…_of_not_simple`, and closed logs keep the old name); its rank is an equality.
- [x] **18. Lettered lists on the web** (landed 2026-12-03): `Lists.jinja2s` prints a labelled
  item's label; no `lint.sh` check. The PI passed the layout on 2026-12-08 (item 21).
- [x] **19. A lemma for the incidence at a link**: tried and not adopted on 2026-12-03 (the
  witness and its counts: `c7278607`'s message). **Adopted by the PI on 2026-12-08: item 22.**
- [x] **20. Objects that act, in the rest of `pencil-theorem.tex`** (the PI's sixth round,
  2026-12-02; released 2026-12-17). **Landed 2026-12-17, one text commit**, each sentence
  re-derived by principle A, *Objects do not act*, at 105 places, eight changed in content, one
  false as worded (the homothety of the contraction). The counts, every place before and after,
  and the calls: `notes/pencil-read/item20-objects.md`. Items 6, 7 and 9 apply the rule to their
  prose, and item 11's reads check it; the chapters outside Phase 45 are the FRICTION entry's.
- [ ] **13. The close of 45d and of Phase 45**, the last stop. Condition: the three old files
  gone; every row of the table placed by its fate or reported; lists (a) to (f) of MERGE's
  hand-off discharged; the gates green on a full build; the 21 main results of
  `formalization.yaml` printing the axioms of Phase 44's close; `intro.tex`, `README.md` and
  `home_page/index.md` re-summarized; the queue row's `done` set, the row the PI's to flip.
  At the stop the PI is given the list of prose not yet read (*Current state*).

## Blockers / open questions

No blocker. Item 21's stop answered every point that stood here: the bullets, with the PI's
answers of 2026-12-08, are in `notes/pencil-read/item21-for-the-pi.md`. Open, and not
scheduled:

- **`S` for motions** (the PI, 2026-12-08, at 6.7): "S standing for motions might be confusing
  someday given that we also care about spaces of stresses in this area, but we can dea with
  that later." Not scheduled; item 13 puts it at the close.

## Hand-off / next phase

**Item 35 is open, and none of it is written (2026-12-18)**: the PI read lines 1 to 220 of
`pencil-realizations.tex`, did not pass 32 (d)'s text, and approved a rebuild of the chapter: five
subsections, `A_e` for the hinge of `e` with its two conditions as `Π_v^⊥ ⊆ A_e ⊆ b_v^⊥`, the
triples `(C, b, Π)` and `(C, n, p)` in place of names, and four rules on trial
(`blueprint/AUTHORING.md` principle F, *The main line*). **The next concrete commit is 35 (a)**, by
one builder in a fresh session: the opening and the first subsection, on the coordinator's sample.
Then a stop, the PI's read of it, before (b) to (e). **The builder of item 35 reads first**: the
last section of `notes/pencil-read/item30-the-pi-read.md` (the PI's words, the causes, the
outline); the sample, `realizations-sample-32e.tex`; the cold reader's report,
`realizations-reader-c.md`, parts 2, 4, 5 and 7 (each paragraph classified; a noun for `Π_v`; the
letters `n`, `b` and `p` with one role each); and *The main line*. It accounts for nodes and pins,
not for sentences. Also open with the PI: the rest of the reduction chapter, lines 44 to the end,
and item 20's 105 places (`notes/pencil-read/item20-objects.md`). Then the rest of the read (item
30), then item 6, in several commits.
The audit of item 26's chapter: `notes/pencil-read/realizations-lean-audit-2.md`.

**A chapter's builder reads first** `pencil-reduction.tex` whole, `blueprint/AUTHORING.md`
principles A to F, what item 21's stop has changed in the pattern (*Current state*), and what the
reads of the realizations chapter found most (`notes/pencil-read/realizations.md`, L3: eight rules,
among them a kind-name in one phrase, a table where definitions run in parallel, which follows them
since 32 (d), and the pinned names compared before and after a merge; principle F's rule (2)
replaces its two rules on the notation paragraph). For an opening: the two files' *The opening by
principle F*, and the lessons of `reduction.md`, *The PI's read of the paragraphs*. What the PI
answered of the reduction chapter's reads is in the exemplar (`notes/pencil-read/reduction.md`, *The
second version*, has the places). Where the chapter tells what `pencil-theorem.tex` tells, the
builder changes both in one commit. **What items 5 and 11 leave the later builders**: item 6's note
on the ambient sets also takes three ambient points of the audit (`realizations.md`, L1).
`pencil.tex` is one subsection, the sketch of lifting (`sec:pencil-main-component-route`), for item
6. The note after `lem:pencil-d-point-configuration`, on labels that are not edges, merges into the
note on the ambient sets when item 6 writes it. `sec:pencil-d-nondegenerate` keeps
`lem:pencil-d-nondegenerate-maps` and `-feasible` under a short lead-in, for item 9; their
statements, and the rest of the old chapters, still say "nondegeneracy-feasible", "generic" and
"hub", which the dictionary of the overview's section 9 carries until item 10.

After Phase 45: PENCIL-FIGURES and PENCIL-NONDEG, then ORIGAMI (design doc §9.4; the queue).

## Decisions made during this phase

- **The open (2026-11-18, with the PI; words in design doc §1).** The push is held; the queue row
  stays attended; S18 and S19 go to the first stop as §6 has them; the two one-declaration Lean
  files are folded in this sub-phase.
- **Item 1, the reduction chapter.** `sec:pencil-reduction` absorbs `sec:pencil-d-reduction`;
  `lem:pencil-cut-nondegeneracy` is a case of `lem:pencil-d-cut-reposition`, both proofs read;
  `lem:pencil-contraction-deficiency` sits after `lem:rigidContract-isMinimalKDof`.
- **Item 2, the six rounds and the sign-off (2026-11-20 to 2026-12-02): moved, as written, to
  `notes/pencil-read/exemplar-rounds.md`**, with the PI's words on scheduling (S18, S19, items
  8, 11, 13, 17, 18 and 19) and on the dictionary; a citation of *Decisions* for one of them is
  to that file. The rules they made: an induction states its base cases first, with symbols for
  its sizes (principle B); one subsection to a case, each opening with where its result is used
  (principle F); "mutually incident"; a note is prose, and no prose gate without evidence
  (principle D); one statement to a lemma, and the Lean follows the text's simpler argument
  (principle D); objects do not act (principle A).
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
- **Item 16, the builder's calls (2026-11-24).** The loop lemma takes any set `L` of loops; one
  lemma gives the rigidity of two bodies joined by two or more edges.
- **How the four chapters are written and read (the PI, 2026-12-03).** At the open of a
  coordinating session the coordinator put its three proposals of 2026-12-02 as one question,
  each a choice, beside "Decide at item 5". The PI chose all three: "(a) A third, short stop",
  "(b) Subsection-group commits", "(c) Cold reads per chapter". So the plan of design doc §9.3
  changes: item 21; items 6, 7 and 9 in several commits (*Architectural choices*); item 11 at
  each chapter's completion, with a second reader. That item 5's reads precede the stop, and
  that the reduction chapter is read beside it, are the coordinator's.
- **Item 5, the builder's calls (2026-12-03).** Nondegeneracy in both forms in the realizations
  chapter, numbered as the overview's section 8; `fmlnote:pencil-claims` at the deficiency rank.
- **Item 11, the two merges (2026-12-03).** The calls: `notes/pencil-read/realizations.md` (the
  overview's four `∨` are `∧`) and `reduction.md` (ten places of the signed-off exemplar).
- **Item 21, the stop at the realizations chapter (the PI, 2026-12-08, two sessions).** The
  PI's words are in `notes/pencil-read/item21-for-the-pi.md`, under each bullet, with the
  question as put. Decided: the incidence lemma adopted; two forms of claim (b), two nodes;
  decision 1 stands; S23 deleted; S22, S24 and the singleton bound tried, each by a test the
  PI set; one name for a pencil realization at `d = 3`; a lemma for mutual incidence; closings
  after their proofs; `N[v]`, `N_{≥3}[v]`, `T`; the span lemma for `j` vectors; the readers'
  parts 5 to 10 as recommended; `lem:screw-embedding-rank` with its users; the length and the
  titles as the exemplar has them; the long chapters wait for the PI's read (item 30).
- **Item 28, the builder's calls (2026-12-08)**: marked in `notes/pencil-read/reduction.md`, *The
  second version*, one a correction; AUTHORING's four rules sit in principles B to E.
- **Items 26 and 22, the builder's calls (2026-12-08)**: item 26's are marked in
  `notes/pencil-read/realizations.md`, *The second version*. Item 22 moved the half-step to
  `lem:pencil-d-mutual-incidence` (item 33 unpinned it); its `\uses`: `92d66d32`'s message.
- **Item 30, the openings (the PI, 2026-12-08).** The PI's words, what the coordinator found in
  the reference papers and the growth of the two openings are in
  `notes/pencil-read/item30-the-pi-read.md`. Decided, on trial: the rule of item 32 (a), and
  the reduction chapter's opening as its sample.
- **The Lean trials run while the PI reads the sample (the PI, 2026-12-08).** Asked "After the
  sample opening (item 32 (b)) lands, the work log has a stop for you to read it (32 (c)), and
  says the two Lean trials (item 24, S22; item 29, the singleton bound) do not wait on your
  read. Shall I run them while you read?", the PI chose "Run 24 then 29 (Recommended)", whose
  description was "I tell you when the sample is ready, then dispatch item 24 and item 29 one
  at a time while you read; the chapters' text waits for your word on the sample." So the next
  step for an agent is item 24, then 29, with 32 (c) open beside them.
- **Item 29, the builder's calls (2026-12-08).** The sum is over the labels `f` takes on `V(G)`
  (over every label it is false); the identity is not pinned, as the node does not state it;
  the measure is `notes/pencil-read/item29-measure.py`.
- **Item 32 (b), the builder's calls (2026-12-08)**: marked in `notes/pencil-read/reduction.md`,
  *The opening by principle F*, with what a pointer to `sec:pencil-theorem-prelim` does not
  cover, for the builders that copy the sample.
- **The PI's answers of 2026-12-17**, at the open of a session (words and the questions as
  put: `notes/pencil-read/item30-the-pi-read.md`, *The sample, and the points left open*). The
  sentence of "The induction" on the order of the table is cut; item 29 stands as landed; fix 9
  is the audit's wording. Told principle D's answer for the four pins, and that five more nodes
  of the chapter have four to eight, the PI: "Let's fix all of them." (item 33). Then the PI
  passed the opening, approved item 33's two splits (item 34) and released item 20.
- **Item 34, the builder's calls (2026-12-17)**: marked in `notes/pencil-read/realizations.md`,
  *The splits*, with the new definition's one divergence, an infinite degree.
  `lem:pencil-d-chain-count` takes `\uses{def:D-deficiency}`, an edge that the old one hid.
- **32 (c), the PI's read of the sample's paragraphs (2026-12-18).** The PI's words:
  `notes/pencil-read/item30-the-pi-read.md`, *The paragraphs of the sample*. Four places are
  rewritten, with the lessons for 32 (d) (`reduction.md`, *The PI's read of the paragraphs*);
  the PI read them and passed the sample ("these samples now look good").
- **Symbols (the PI, 2026-12-18)**: words in `notes/pencil-read/item30-the-pi-read.md`,
  *Symbols*. *Sizes in symbols* widened in place to objects, without a new rule (the PI: "let's
  make sure we're not bloating them too mcuh"); the sample's six places in `reduction.md`.
- **32 (d), the builder's calls (2026-12-18)**: eight, in `notes/pencil-read/realizations.md`,
  *The opening by principle F*. The PI's read of 2026-12-18 did not pass the text (*Hand-off*).
- **32 (e), the PI's read and the rebuild (2026-12-18).** Words: `item30-the-pi-read.md`, the last
  section. Decided: the outline in five subsections, in place of item 26's order (the three
  moves); `A_e`, and `def:extensor-through-flat` folded into a note; triples, no names; the rules
  of *The main line* on trial ("let's try the rules that you suggest"). The coordinator's: the
  cold reader's outline over its own, and item 35's commits.
