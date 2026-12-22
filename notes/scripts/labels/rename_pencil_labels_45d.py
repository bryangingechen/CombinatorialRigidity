#!/usr/bin/env python3
"""Phase 45d item 12: the proposed label names of the seven pencil chapters.

Run from the repo root:
  python3 notes/scripts/labels/rename_pencil_labels_45d.py           report only: collisions and counts
  python3 notes/scripts/labels/rename_pencil_labels_45d.py --table   the tables of notes/pencil-read/item12-labels.md
  python3 notes/scripts/labels/rename_pencil_labels_45d.py --write   rewrite the files (after the PI's approval)

RENAMES is explicit, old to new.  SECTIONS gives labels to the subsections that have none, by file
and title.  The matching, the files followed and the refusals are those of the 45b script
(`rename_pencil_labels.py`), whose functions are imported; Phase 45's own notes and the history keep the
old labels.  In a Lean file a comment line that becomes longer than 100 characters is wrapped.  The
script refuses if an old label is not defined, if a new one is taken, or if a title of
SECTIONS is not found or has a label.  It does not rename files: the figure and the Lean files of the
table are moved by hand in the same commit.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rename_pencil_labels import FOLLOW, LABEL_CHAR, existing_labels, git, roadmap_phase45_lines  # noqa: E402

CH = "blueprint/src/chapter/"

# (chapter, [(old, new)]), the order of the text.  Labels not here are kept.
RENAMES = {
    "pencil-theorem.tex": """
rlem:pencil-theorem-ear rlem:pencil-theorem-path
rlem:pencil-theorem-contract rlem:pencil-theorem-block-bound
rlem:pencil-theorem-cross-incidences rlem:pencil-theorem-mutually-incident
fig:pencil-cross-incidences fig:pencil-mutually-incident
rlem:pencil-theorem-lifting rlem:pencil-theorem-lifted-picture
rprop:pencil-theorem-lifting rprop:pencil-theorem-general-lifted-picture
rlem:pencil-theorem-good-ear rlem:pencil-theorem-triangle-or-degree-two
rem:pencil-jj-count rem:pencil-whiteley-count
""",
    "pencil-realizations.tex": """
sec:pencil-d-realization sec:pencil-realization-definition
rem:pencil-d-strongest rem:pencil-why-flat
sec:pencil-extension sec:pencil-hinge-of-edge
lem:pencil-d-two-pencil-extension lem:pencil-hinge-in-two-pencils
lem:pencil-d-two-pencil-hinges lem:pencil-every-hinge-in-two-pencils
lem:pencil-d-mutual-incidence lem:pencil-adjacent-incidence
lem:pencil-d-point-configuration lem:pencil-independent-normals
def:pencil-d-rank-hypothesis def:pencil-deficiency-rank
sec:pencil-duality sec:pencil-realization-three
def:pencil-panel-realization def:pencil-realization
lem:pencil-d-agrees-three lem:pencil-realization-agrees-three
lem:pencil-d-rank-agrees-three lem:pencil-claims-three
lem:pencil-feasible-hub-conditions lem:pencil-nondegenerate-necessary
lem:pencil-d-nondegenerate-three lem:pencil-nondegenerate-three
sec:pencil-cycle sec:pencil-realization-examples
lem:cycle-pencil-realization lem:pencil-triangle-and-four-cycle
""",
    "pencil-reduction.tex": """
lem:pencil-d-base-case lem:pencil-reduction-two-bodies
lem:pencil-d-distinct-statement lem:pencil-reduction-simple
lem:pencil-d-projective-transport lem:pencil-realization-linear-map
lem:pencil-d-cut-reposition lem:pencil-move-one-side
lem:pencil-d-cut-case lem:pencil-reduction-cut
lem:pencil-d-nonsimple-case lem:pencil-reduction-parallel-edges
lem:pencil-d-loop-case lem:pencil-reduction-loops
""",
    "pencil-lifting.tex": """
sec:pencil-d-carrier sec:pencil-lifted-pictures
def:pencil-d-configuration def:pencil-lifted-picture
lem:pencil-d-condition-linear lem:pencil-lifted-closed-nbhd
lem:pencil-d-config-realization lem:pencil-lifted-picture-realization
def:pencil-d-lifted-rank def:pencil-lifted-rank
lem:pencil-d-lifted-rank-distinct lem:pencil-lifted-rank-distinct
def:pencil-min-lifting-picture def:pencil-regular-picture
lem:pencil-lifted-main-picture-open lem:pencil-general-picture-regular
lem:pencil-d-lifted-one-witness lem:pencil-one-lifted-picture
sec:pencil-d-stable sec:pencil-lifted-linear-maps
lem:pencil-d-rank-collineation lem:pencil-rank-collineation
lem:pencil-d-rank-scale-shift lem:pencil-rank-scale-shift
def:pencil-d-embedding def:pencil-embedding
lem:pencil-d-embedding-join lem:pencil-embedding-join
lem:pencil-d-embed-config-rank lem:pencil-zero-heights-rank
lem:pencil-d-lifted-rank-of-le lem:pencil-lifted-rank-of-le
lem:pencil-d-embed-realization lem:pencil-embed-realization
sec:pencil-d-flat sec:pencil-flat
thm:pencil-d-flat-rank thm:pencil-flat-rank
cor:pencil-d-flat-lifted-rank cor:pencil-flat-lifted-rank
sec:main-component-jj sec:pencil-lifting-space-dim
lem:pencil-jj-chart lem:pencil-planar-framework-general
thm:pencil-jj-equality thm:pencil-lifting-space-dim
cor:pencil-d-jj-flat cor:pencil-equal-deficiencies
rem:pencil-d-flat-class rem:pencil-equal-deficiencies-all
lem:pencil-config-point-join-rank lem:pencil-lifted-points-lines
lem:pencil-config-distinct-realization lem:pencil-lifted-points-realization
""",
    "pencil-induction.tex": """
sec:pencil-d-induction sec:pencil-induction-statement
def:pencil-lifted-hypotheses def:pencil-induction-graphs
lem:pencil-d-lifting-restrict lem:pencil-heights-restrict
lem:pencil-lifted-fibre-intersection lem:pencil-two-polynomials
sec:pencil-d-cut sec:pencil-cut
lem:pencil-cut-fibre lem:pencil-heights-extend
thm:pencil-d-cut thm:pencil-cut-vertex
thm:pencil-d-bridge thm:pencil-path-of-bridges
sec:pencil-d-contract sec:pencil-contraction
lem:pencil-contract-standing-rigid lem:pencil-rigid-set-induction-graph
lem:pencil-contract-standing lem:pencil-contract-induction-graph
lem:pencil-d-contract-magnified-rank lem:pencil-contract-magnified-rank
thm:pencil-d-contract-additive thm:pencil-contract-additive
cor:pencil-d-contract-rigid cor:pencil-contract-planar-rigid
def:open-ear def:pencil-chain
lem:pencil-ear-fibre lem:pencil-chain-heights
sec:pencil-d-long sec:pencil-cycle-long-chains
lem:pencil-d-polygon-star lem:pencil-polygon-star
lem:pencil-d-polygon-insert lem:pencil-polygon-insert
lem:pencil-d-polygon-normal lem:pencil-polygon-normal
lem:pencil-d-polygons lem:pencil-polygons
lem:pencil-d-polygon-collapse lem:pencil-polygon-collapse
lem:pencil-d-join-independence-open lem:pencil-join-independence-open
thm:pencil-d-cycle thm:pencil-cycle
thm:pencil-d-open-ear-long thm:pencil-chain-long
sec:pencil-d-short sec:pencil-chain-four
lem:pencil-d-two-stars lem:pencil-two-stars
lem:pencil-d-insertion lem:pencil-insertion
lem:pencil-d-kernel-curve lem:pencil-form-moving-family
lem:pencil-d-stars-four lem:pencil-stars-four
def:pencil-d-ear-data def:pencil-chain-placements
lem:pencil-d-ear-data lem:pencil-chain-placements
lem:pencil-d-chain-suppressed lem:pencil-chain-suppressed
thm:pencil-d-open-ear-four thm:pencil-chain-four
lem:pencil-d-form-radical lem:pencil-form-radical
lem:pencil-d-stars-three lem:pencil-stars-three
lem:pencil-d-planes-meet lem:pencil-planes-meet
lem:pencil-d-glued-ends lem:pencil-relative-screws-bound
thm:pencil-d-open-ear-three thm:pencil-chain-three
sec:main-component-orbit sec:pencil-chain-one-two
lem:pencil-flag-genericity lem:pencil-end-points-planes
lem:pencil-one-ear-incidence lem:pencil-chain-one-incidence
lem:pencil-one-ear-base lem:pencil-chain-one-base
thm:pencil-lifted-open-ear-one thm:pencil-chain-one
thm:pencil-lifted-open-ear-two-orbit thm:pencil-chain-two
lem:pencil-join-flat lem:pencil-join-coordinates
lem:pencil-chain-span-certificates lem:pencil-four-polygons
""",
    "pencil-cases.tex": """
lem:pencil-lifted-cycle-reduces lem:pencil-all-degree-two
lem:pencil-lifted-cut-reduces lem:pencil-cut-two-sides
lem:pencil-lifted-planar-rigid-reduces lem:pencil-maximal-planar-rigid
def:pencil-lifted-chain def:pencil-maximal-chain
lem:pencil-lifted-chain-exists lem:pencil-maximal-chain-exists
lem:pencil-lifted-chain-standing lem:pencil-maximal-chain-smaller-graphs
sec:pencil-d-deficiency sec:pencil-additive-sets
lem:pencil-d-maximal-rigid-core lem:pencil-maximal-rigid-additive
lem:pencil-d-chain-core lem:pencil-chain-additive
lem:pencil-lifted-sparse-count lem:pencil-degree-two-count
lem:pencil-d-core-positive-deficiency lem:pencil-additive-positive-deficiency
sec:main-component-coverage sec:pencil-cases-three
lem:pencil-lifted-chain-reduces lem:pencil-chain-one-no-planar-rigid
thm:pencil-lifted-theorem-s thm:pencil-additive-set
thm:pencil-lifted-coverage thm:pencil-lifted-rank-three
sec:pencil-d-coverage sec:pencil-cases-higher
lem:pencil-d-chain-count lem:pencil-chain-edge-count
thm:pencil-d-chain-or-core thm:pencil-chain-or-additive-set
thm:pencil-d-coverage thm:pencil-lifted-rank
rem:pencil-lifted-theta rem:pencil-theta-graphs
""",
    "pencil-nondegenerate.tex": """
sec:main-component-statements sec:pencil-parametrization
def:pencil-d-steer def:pencil-parametrization
lem:pencil-d-steer lem:pencil-parametrization
def:pencil-d-general-nondegenerate def:pencil-general-nondegenerate
sec:pencil-d-lift sec:pencil-lifts
def:pencil-d-lift def:pencil-lift
def:pencil-d-lifted-realization def:pencil-lifted-realization
lem:pencil-d-lift-realization lem:pencil-lift-realization
lem:pencil-d-lift-maps lem:pencil-lift-maps
def:pencil-d-nondeg-lift-rank def:pencil-nondegenerate-lifted-rank
lem:pencil-d-lift-one-witness lem:pencil-lift-one-realization
lem:pencil-d-lift-small lem:pencil-lift-small
sec:pencil-d-no-rigid sec:pencil-no-planar-rigid
lem:pencil-lifted-planes-separate lem:pencil-panels-distinct
lem:pencil-lifted-conjunct-three lem:pencil-lifted-picture-nondegenerate
lem:pencil-d-lift-no-rigid lem:pencil-lift-no-planar-rigid
sec:pencil-d-smaller-graphs sec:pencil-smaller-graphs
lem:pencil-d-lift-two-sides lem:pencil-lift-two-sides
lem:pencil-d-lift-transfer lem:pencil-lift-smaller-graph
lem:pencil-d-lift-cut-edge lem:pencil-lift-cut-edge
lem:pencil-generic-steer lem:pencil-nondegenerate-restrict
lem:pencil-d-lift-pendant lem:pencil-lift-degree-one
lem:pencil-d-lift-pendant-triangle lem:pencil-lift-pendant-triangle
sec:pencil-d-ear sec:pencil-degree-two-body
lem:pencil-d-good-ear lem:pencil-triangle-or-degree-two
lem:pencil-d-lift-ear lem:pencil-lift-degree-two
lem:pencil-d-ear-extend lem:pencil-rest-points
lem:pencil-d-ear-free lem:pencil-rest-lifts-trivial
sec:pencil-d-generic sec:pencil-claim-c-theorem
lem:pencil-d-nondegenerate-feasible lem:pencil-nondegenerate-dimensions
thm:pencil-d-generic thm:pencil-nondegenerate-rank
cor:pencil-d-claims cor:pencil-claims
sec:pencil-nondeg-remarks sec:pencil-claim-c-remarks
lem:pencil-lifted-two-hubs-obstruction lem:pencil-three-common-neighbours
rem:pencil-lifted-flatness rem:pencil-planar-rigid-one-panel
rem:pencil-d-lift-cycle rem:pencil-lift-extends
rem:pencil-d-lift-scenes rem:pencil-lift-scenes
lem:pencil-d-lift-transport lem:pencil-lift-transport
""",
    "deficiency.tex": """
sec:main-component-sparse sec:deficiency-sparse
lem:deficiency-core-bound-d lem:deficiency-maximal-rigid-bound
""",
    "molecular-induction.tex": """
lem:deficiency-additive-core lem:deficiency-additive-set
""",
    "rigidity-matrix.tex": """
lem:block-rank-ear lem:block-rank-chain
""",
}
RENAMES = {f: [tuple(l.split()) for l in t.strip().split("\n")] for f, t in RENAMES.items()}

# Subsections without a label: (chapter, title, new label).
SECTIONS = [
    ("pencil-reduction.tex", "The induction", "sec:pencil-reduction-induction"),
    ("pencil-reduction.tex", "Base case (1): at most two bodies", "sec:pencil-reduction-two-bodies"),
    ("pencil-reduction.tex", "Base case (2): a simple two-edge-connected graph", "sec:pencil-reduction-simple"),
    ("pencil-reduction.tex", "Step (3): a cut", "sec:pencil-reduction-cut"),
    ("pencil-reduction.tex", "Step (4): parallel edges", "sec:pencil-reduction-parallel-edges"),
    ("pencil-reduction.tex", "The loops", "sec:pencil-reduction-loops"),
    ("pencil-reduction.tex", "The theorem", "sec:pencil-reduction-theorem"),
    ("pencil-reduction.tex", "Dimension three", "sec:pencil-reduction-three"),
    ("pencil-lifting.tex", "The general lifted picture", "sec:pencil-general-lifted-picture"),
    ("pencil-lifting.tex", "Dimension three", "sec:pencil-lifting-three"),
    ("pencil-lifting.tex", "Examples and remarks", "sec:pencil-lifting-examples"),
    ("pencil-induction.tex", "Chains", "sec:pencil-chains"),
    ("pencil-induction.tex", "Chains with three interior bodies", "sec:pencil-chain-three"),
    ("pencil-induction.tex", "Dimension three", "sec:pencil-induction-three"),
    ("pencil-cases.tex", "Maximal chains", "sec:pencil-maximal-chains"),
    ("pencil-cases.tex", "Examples", "sec:pencil-cases-examples"),
    ("pencil-nondegenerate.tex", "The cases of the induction", "sec:pencil-claim-c-cases"),
    ("pencil-nondegenerate.tex", "The lifts of the rest of the planar-rigid set", "sec:pencil-rest-lifts"),
]
MARK = re.compile(r"^% no label until item 12.*$")


def wrap(lines, changed):
    """Wrap the changed comment lines longer than 100 characters, carrying the rest to the next line."""
    out, i, n, lines = [], 0, 0, list(lines)
    while i < len(lines):
        l = lines[i]
        if i in changed and len(l) > 100:
            ind = re.match(r"\s*(-- +)?", l)[0]
            text = l[len(ind):]
            hang = ind + ("  " if re.match(r"([*-]|\d+\.) ", text) else "")
            cut = [m.start() for m in re.finditer(" ", l) if len(hang) < m.start() <= 100]
            even = [c for c in cut if l[:c].count("`") % 2 == 0 and c > 60]
            c = (even or cut)[-1]
            head, rest = l[:c].rstrip(), l[c + 1:].lstrip()
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            nind = re.match(r"\s*(-- +)?", nxt)[0]
            joins = (nxt.strip() and not re.match(r"([*-]|\d+\.) |#|-/|```|\|", nxt[len(nind):])
                     and nind == hang and not rest.endswith("-/"))
            out.append(head)
            if joins:
                lines[i + 1] = nind + rest + " " + nxt[len(nind):]
            else:
                lines.insert(i + 1, hang + rest)
                changed = {c if c <= i else c + 1 for c in changed}
            changed.add(i + 1)
            n += 1
        else:
            out.append(l)
        i += 1
    return out, n


def title_of(lines, i):
    """The title of the environment, section or caption that the label on line i is in."""
    for j in range(i, max(-1, i - 12), -1):
        l = lines[j]
        m = re.search(r"\\(?:sub)?section\{(.*)\}", l)
        if m:
            return m[1]
        if "\\caption{" in l:
            return "figure"
        m = re.search(r"\\begin\{(\w+)\}(\[(.*))?", l)
        if m:
            t, k = m[3] or "", j
            while m[3] and "]" not in t:
                k += 1
                t += " " + lines[k].strip()
            return re.split(r"; *\\Cref|; cf|\]\s*$", t)[0] or m[1]
    return ""


def titles():
    out = {}
    for f in RENAMES:
        lines = open(CH + f, encoding="utf-8").read().split("\n")
        for i, l in enumerate(lines):
            m = re.search(r"\\label\{([^}]*)\}", l)
            if m:
                out[m[1]] = title_of(lines, i)
    return out


def sections(write):
    """Check, and with write insert, the labels of SECTIONS."""
    for f in sorted({s[0] for s in SECTIONS}):
        lines = open(CH + f, encoding="utf-8").read().split("\n")
        for g, title, lab in SECTIONS:
            if g != f:
                continue
            at = [i for i, l in enumerate(lines) if l == "\\subsection{" + title + "}"]
            assert len(at) == 1, f"{f}: {title!r} found {len(at)} times"
            i = at[0] + 1
            assert "\\label" not in lines[i], f"{f}: {title!r} has a label"
            lines[i:i + (1 if MARK.match(lines[i]) else 0)] = ["\\label{" + lab + "}"]
        if write:
            open(CH + f, "w", encoding="utf-8").write("\n".join(lines))


def main():
    pairs = [p for f in RENAMES for p in RENAMES[f]]
    table, exist = dict(pairs), existing_labels()
    new = [n for _, n in pairs] + [s[2] for s in SECTIONS]
    assert len(table) == len(pairs), "an old label is twice in the list"
    assert len(set(new)) == len(new), f"new label twice: {[n for n in set(new) if new.count(n) > 1]}"
    assert not [o for o in table if o not in exist], [o for o in table if o not in exist]
    clash = [n for n in new if n in exist and n not in table]
    assert not clash, f"new label is taken: {clash}"
    # a new label that is also an old one would depend on the order of the replacements for a reader
    assert not [n for n in new if n in table], [n for n in new if n in table]
    wrong = [p for p in pairs if p[0].split(":")[0] != p[1].split(":")[0]]
    assert not wrong, f"kind changed: {wrong}"
    sections(False)
    pat = re.compile("(?<!" + LABEL_CHAR + ")(" + "|".join(
        re.escape(o) for o in sorted(table, key=len, reverse=True)) + ")(?!" + LABEL_CHAR + ")")
    if "--table" in sys.argv:
        t = titles()
        for f in RENAMES:
            drop = [(o, n) for o, n in RENAMES[f] if n == o.replace("pencil-d-", "pencil-", 1)]
            rest = [p for p in RENAMES[f] if p not in drop]
            print(f"\n### `{f}`\n")
            if rest:
                print("| Now | Proposed | What it names |\n|---|---|---|")
                for o, n in rest:
                    print(f"| `{o}` | `{n}` | {t[o]} |")
            if drop:
                print(f"\n`-d-` dropped, nothing else ({len(drop)}): "
                      + ", ".join(f"`{n}`" for _, n in drop) + ".")
        print("\n### Subsections that have no label\n\n| Chapter | Subsection | Label |\n|---|---|---|")
        for f, title, lab in SECTIONS:
            print(f"| `{f}` | {title} | `{lab}` |")
        return
    write, total, files, wrapped = "--write" in sys.argv, 0, 0, 0
    if write:
        sections(True)
    for path in git("ls-files").split("\n"):
        if not path or not FOLLOW.search(path):
            continue
        try:
            text = open(path, encoding="utf-8").read()
        except (OSError, UnicodeDecodeError):
            continue
        skip = roadmap_phase45_lines(text) if path == "ROADMAP.md" else set()
        lines, n, changed = text.split("\n"), 0, set()
        for i, l in enumerate(lines):
            if i not in skip:
                lines[i], k = pat.subn(lambda m: table[m.group(1)], l)
                n += k
                changed |= {i} if k else set()
        if path.endswith(".lean"):
            lines, k = wrap(lines, changed)
            wrapped += k
        total, files = total + n, files + (n > 0)
        if n and write:
            open(path, "w", encoding="utf-8").write("\n".join(lines))
    drop = sum(n == o.replace("pencil-d-", "pencil-", 1) for o, n in pairs)
    print(f"{len(pairs)} labels renamed ({drop} only lose `-d-`), {len(SECTIONS)} subsections labelled; no collision")
    print(f"{total} replacements in {files} files ({'written' if write else 'report only'}); "
          f"line breaks moved in Lean comments: {wrapped}")
    print("labels of the seven chapters that keep `-d-`:",
          ", ".join(sorted(l for l in exist if ":pencil-d-" in l and l not in table)))


if __name__ == "__main__":
    main()
