# blueprint/SETUP-AND-PITFALLS.md — one-time setup and build pitfalls

This file is the **reference companion** to `blueprint/CLAUDE.md`. It
holds two kinds of material extracted from the operating manual to
keep the manual scannable:

- *One-time setup* — what to install once per machine to run the
  blueprint build locally. After the initial setup these instructions
  are not needed again.
- *Pitfalls* — symptom-indexed rescue reference for build-time
  problems (plastex warnings, citation breaks, `inv bp` /
  `inv web` quirks). Used only when something breaks.

Not on the per-session reading order. Skim the section that matches
your symptom; agents are not expected to load this file
unconditionally.

## One-time setup

System dependencies (macOS, Apple Silicon assumed):

```sh
brew install graphviz                    # for pygraphviz
brew install --cask basictex             # for xelatex (~80 MB)
export PATH="/Library/TeX/texbin:$PATH"  # add TeX to PATH this shell
sudo tlmgr update --self
sudo tlmgr install latexmk preview xkeyval \
  enumitem tikz-cd thmtools cleveref     # required by print.tex (inv bp)
```

Python venv (kept under `blueprint/.venv`, gitignored). Use a Python
`>= 3.11`: the Command Line Tools `python3` is 3.9, which current
`leanblueprint`/`plastex` releases no longer support (the venv was
rebuilt on Homebrew's 3.13 on 2026-09-15, and on 3.14 on 2026-12-21):

```sh
cd blueprint
python3.14 -m venv .venv
source .venv/bin/activate

# pygraphviz needs the brew-installed graphviz headers; pip won't
# find them on Apple Silicon without explicit flags:
CPPFLAGS="-I$(brew --prefix graphviz)/include" \
LDFLAGS="-L$(brew --prefix graphviz)/lib" \
  pip install pygraphviz

pip install -r requirements.txt          # plastex, leanblueprint, invoke
```

## Pitfalls

- **plastex emits warnings, not errors, on unknown commands.**
  `\github`, `\dochome`, etc. produce warnings when run outside a
  build that loads the blueprint plastex plugin. These are harmless
  in normal `inv web` runs but can mask real warnings — skim the
  console output, not just the exit code.
- **`inv web` exits 0 even when every citation is broken.** If
  `src/web.bbl` is missing (e.g. you ran `inv web` standalone), the
  output contains `WARNING: Could not find any file named: web.bbl`
  and one `WARNING: Bibliography item "..." has no entry` per
  `\cite{}` — but exit code is 0 and every `\cite{}` silently renders
  as a broken-reference fallback. `grep -i 'bibliography item' web
  output` to catch this; the fix is to run `inv bp` first.
- **`_` in `\texttt{...}`.** LaTeX still treats `_` as a subscript
  inside `\texttt{...}`. Escape as `\_` (e.g.
  `\texttt{mk\_mem\_edgesIn}`) or use `\verb|...|`.
- **`\allowbreak{}` may not save a long `\texttt{}` path.** When the
  line a break would end has few spaces to stretch, xelatex can still
  set the path overfull. A 47-character file path in `executable.tex`
  stayed overfull with breaks after its slashes, first after a run-in
  subsection head and then mid-paragraph (PROSE round 1, task 5.16); a
  shorter address fixed it. A 40-character declaration name stayed
  4pt over without its `Graph.` prefix, and fitted at the end of the
  next, longer sentence (PROSE round 5, task 3.14). Count the chapter's
  `Overfull` lines in `print/print.log` after such an edit.
- **A long environment title does not wrap in the PDF.** The print
  build set "Lemma 18.8 (Independence of the $(d-1)$-extensors; KT
  Lemma 2.1)." on one line, 15pt past the margin, rather than break
  inside the `[...]` note (PROSE round 2, task 2.4); a shorter title
  fixed it. The log reports it as an `Overfull \hbox` "in paragraph at
  lines" of the statement's first lines. Check the chapter's
  `Overfull` lines after retitling a node.
- **A `]` in an environment title ends the title.** `\begin{lemma}[The
  rank of $G[W]$]` stops `inv bp` with "Extra }, or forgotten $" at that
  line, and `lint.sh` does not see it. Say it in words, or put braces
  around the title: `[{…}]` (Phase 45d).
- **A new node renumbers the environments after it.** A theorem added to
  `executable.tex` made Remark 14.9 into Remark 14.10, and the remark's
  first line, one digit wider, went 4pt past the margin (PROSE round 5,
  task 3.1); "As" for "Since" in its first sentence fixed it. After
  adding or removing a node, count the whole chapter's `Overfull` lines,
  not only the new node's.
- **A `\cite` note, or a formula with nothing to break at, is one box.**
  `[KT11, pp. 658–659]` and `$M(\tilde G)/E(\tilde H)$` each pushed a
  line 10–19pt past the margin when they fell at its end (PROSE round 2,
  task 2.11). Moving the citation earlier in its sentence
  (`Katoh and Tanigawa~\cite[...]{...} prove ...`), or the formula to the
  start of one, fixed both. A closing `(\cref{...})` is one box too
  (`(Lemma~21.33)`, 10–19pt over twice in task 2.12): put it after the
  subject, `These bounds (\cref{...}) are ...`.
- **Wrapping table cells are justified in the PDF.** A `p{…}` column
  stretches the spaces of every wrapped line, and the `array` package
  (`>{\raggedright\arraybackslash}`) is not loaded. Start each cell with
  `\raggedright` and end each row with `\tabularnewline`, not `\\`;
  plasTeX renders such a cell as a left-aligned `div`
  (`sec:main-component-coverage`'s table, 2026-10-03).
- **A hand-labelled `\item[…]` in an `enumerate` or `itemize` keeps its
  label on the web, through a template override (Phase 45d item 18).**
  Stock plasTeX renders every item of both as a plain `<li>` and never
  reads the item's optional argument, so `(i)`, `(ii)` showed as 1, 2
  (the PDF always kept the label). `blueprint/src/templates/Lists.jinja2s`
  redefines `enumerate` and `itemize`, named in `plastex.cfg` by
  `extra-templates=templates` (a later template of the same name
  replaces the stock one; CI reads the same file): an item with a label
  becomes `<li class="labelled"><span class="item-label">…</span>`, and
  `extra_styles.css` drops the list number and puts the label where it
  stood. An unlabelled item renders as before. So a list may skip
  numbers or be lettered by hand, and the prose may cite `(a)`. The label is
  taken out of the flow and set just left of the text column, as a
  native marker is, so the paragraph is the item's first line and a
  wide label grows leftwards. What still fails: nothing checks that the
  prose cites the label the list prints. The layout was derived from
  the CSS rules and not seen in a browser, by either agent. Older workarounds (`meet.tex`'s part~(1), `intro.tex`'s
  per-phase items, `pencil.tex`'s road map) stay as they are.
- **`\lean{Name1, Name2}` with multiple names** is fine for the
  HTML build (each links separately) but produces only one link
  target in the PDF. Reserve multi-name `\lean{}` for closely-
  related corner cases the reader genuinely thinks of as a unit.
- **A formalization note between a statement and its proof takes the
  proof.** plasTeX attaches `\begin{proof}` to the environment just
  before it, so the statement node loses its proof and the dep graph
  draws it unfilled, though both blocks carry `\leanok`. Put notes after
  the proof (`AUTHORING.md` principle D). Found at `40-exposition` task 6
  on `thm:pencil-conditional-realization-pair`, the only case; moving its
  notes changes the graph, so that round left them (`notes/Cleanup40.md`).
  Moved by `40-simplify` task 10h (`528381ef`, verdict `m5`): the node
  drew filled until Phase 43b deleted it.
- **A `\uses` of a remark draws its users as not fully proved.** The dep
  graph draws only theorem-like nodes, so `\uses{rem:…}` draws no edge,
  and `lint.sh` passes it, as the label exists. But leanblueprint counts
  the remark, which has no `\leanok`, among the node's ancestors, so the
  node and everything that depends on it draw in the lighter green
  (`#9CEC8B`) instead of `#1CAC78`. Cite a remark with `\cref` in the
  proof. Three such `\uses` in `molecular-induction.tex` drew 83 nodes so,
  `thm:theorem-55` among them, until PROSE round 5 task 4.3.
- **A literal `\lean{}` in prose poisons `lean_decls` and fails
  `checkdecls`.** plastex executes the `\lean` macro wherever it
  appears, including inside descriptive prose — e.g. a
  forward-mode chapter preamble saying "each node gains a `\lean{}`
  pointer". The empty argument is parsed as a one-element decl list
  `['']`, and leanblueprint writes it as a blank line into
  `lean_decls`; `checkdecls` then resolves `"".toName =
  Name.anonymous`, prints ` is missing.` (note the leading space —
  empty name), and exits 1. It stays *silent* while the chapter has
  no real `\lean{}` entries (the lone blank is a trailing line
  `IO.FS.lines` drops), then surfaces the moment the first real
  entry lands after it. Fix: never write a bare `\lean{}` in prose —
  use `\texttt{\textbackslash lean}` to typeset the macro name.
- **Math in section / subsection titles breaks `inv bp` (xelatex).**
  hyperref errors with *"Improper alphabetic constant"* and
  Emergency-stops the run when a section title contains raw
  `$math$` (e.g. `\ell`, `\Leftarrow`). Wrap with
  `\texorpdfstring{$math$}{ASCII fallback}` — the existing
  convention. Sample: `\section{The \texorpdfstring{$(k, \ell)$}{(k,
  l)}-count matroid}`. Symptom: a failed `inv bp` cascades to
  unresolved cross-refs and missing bibliography entries on the
  *next* `inv web` (because `print.bbl` never got generated and
  copied to `src/web.bbl`); fix the section title and re-run `inv
  bp` then `inv web`.
- **Unicode letters in math mode break `inv bp` (xelatex).** A raw
  Unicode glyph in a math expression — e.g. pasting a Lean identifier
  like `ιMulti` into `$\mathrm{ι Multi}$` — Emergency-stops the run with
  *"Missing character: There is no ι (U+03B9) in font
  [lmroman10-regular]"*. The `lmroman` math font has no Greek-letter
  glyphs at those codepoints. `inv web` (plastex) tolerates the same
  glyph, so this only surfaces on the PDF pass. Fix: don't typeset Lean
  identifiers in prose at all (the `\lean{}` pin already links them);
  if you genuinely need the symbol, use its TeX command (`\iota`, not
  `ι`). Same failure mode and cascade as the math-in-titles entry above
  (a failed `inv bp` leaves the next `inv web` with no `print.bbl`).
- **No `.md` interference.** plastex parses only what `web.tex`
  `\input{}`s. xelatex parses only what `print.tex` `\input{}`s.
  Adding `.md` files anywhere under `blueprint/` is safe.
- **`bad interpreter` from every venv script, and `verify.sh` exits 126.**
  The venv's `python3` is a link into the Homebrew Python it was made
  on, so uninstalling that version breaks the venv. Rebuild it on an
  installed Python (*One-time setup*), first moving the old one to a
  gitignored `.venv-*` name. `requirements.txt` takes `plasTeX` and
  `leanblueprint` from the heads of their repositories, so to keep the
  output the same, install the old venv's versions: the commit of each
  is in its `*.dist-info/direct_url.json`, and the other versions are
  in the `*.dist-info` names (2026-12-21: 3.13 → 3.14 this way, with
  `verify.sh` green after).
- **Python version.** The venv runs on Python 3.14 (rebuilt 2026-12-21;
  on 3.13 from 2026-09-15, before that on the Command Line Tools 3.9, which current
  `leanblueprint` releases no longer support). On Python `>= 3.11`
  `invoke` must be `>= 2.2`: `invoke` 1.x fails at import
  (`ModuleNotFoundError: No module named 'lexicon'`, from its vendored
  `six`/`lexicon` shims), so `requirements.txt` pins `invoke>=2.2`.
  `inv --list` is the smoke test.
- **`Library not loaded: …/libcgraph.N.dylib` from `import pygraphviz`**,
  surfacing in `inv web` as `ERROR: Loading package "blueprint" raised
  exception ImportError`, after which plastex carries on WITHOUT the
  package (`\lean`/`\uses` become "unrecognized command" warnings and
  `lean_decls` is not regenerated). Cause: Homebrew bumped graphviz's
  dylib major (16.0.0, 2026-09-13, ships `libcgraph.10`) and the venv's
  compiled `pygraphviz` still references the old one. Fix: rebuild it
  against the current headers (the `CPPFLAGS`/`LDFLAGS` line above with
  `pip install --force-reinstall --no-binary :all: pygraphviz`) or
  recreate the venv. `verify.sh` fails hard on that log line and on a
  `lean_decls` older than any source `.tex`; it reported green through
  the skipped package from 2026-07-30 to 2026-09-15.
- **`RecursionError` from `plastexdepgraph.ancestors` during `inv web`.**
  Symptom: `inv web` errors mid-run with
  `RecursionError: maximum recursion depth exceeded` in
  `plastexdepgraph/Packages/depgraph.py` line 112's `ancestors()` call.
  Cause: `ancestors()` recurses through every predecessor without
  memoization, so DAG diamonds (multiple paths to a shared ancestor)
  trigger combinatorial blowup that hits Python's default 1000-deep
  limit, **even with no true cycle**. Fix: identify the recently-added
  `\uses{...}` edge(s) that created a new diamond and remove the
  redundant edge. Phase 11 Layer 4b's first attempt at adding
  `def:pebbleGameResult` and `lem:workhorseWitness-certifies` to
  `def:runPebbleGame`'s `\uses{}` tripped this even though
  `def:pebbleGameResult` itself had no path back to `def:runPebbleGame`.
  The clean fix was to keep `\uses{...}` minimal (one path per
  ancestor) and let cross-cutting dependencies surface through
  downstream theorems' `\uses{}` instead.
