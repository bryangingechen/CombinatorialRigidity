#!/usr/bin/env python3
"""Slice 10 (45b's close): can the lemmas the node table moves go where it says?

For each lemma that the node table's Q4 moves out of the three pencil chapters, list the labels
its statement and proof name (`\\uses`, `\\cref`) that are defined in a chapter AFTER
`deficiency.tex` in `chapter/main.tex`'s order, the moved lemmas themselves excepted. An empty list
means the deficiency chapter can take the lemma with no forward reference.

A scan of the TeX source, not `scripts/blueprint-deps.py`: it reads from the lemma's `\\label` to
the end of the proof that follows it, and sees nothing the Lean pins reach. RESTRUCTURE re-checks
each move with `blueprint-deps.py` when it makes it.

Run from the repository root:  python3 notes/pencil-read/rebuild/slice10_move_deps.py
"""
import glob
import os
import re

CHAPTERS = "blueprint/src/chapter"
MOVED = """lem:pencil-contraction-deficiency lem:deficiency-singleton-bound lem:deficiency-add-body
lem:deficiency-sparse lem:deficiency-merge-rigid lem:deficiency-tight-rigid
lem:deficiency-additive-core lem:deficiency-one-body-chain lem:deficiency-two-body-chain
lem:deficiency-planar-nonpos lem:deficiency-rigid-higher lem:deficiency-core-bound-d
lem:deficiency-tight-part lem:screw-embedding-rank""".split()


def main():
    order = []
    for line in open(os.path.join(CHAPTERS, "main.tex")):
        m = re.search(r"\\input\{chapter/([^}]+)\}", line)
        if m:
            name = m.group(1)
            order.append(name if name.endswith(".tex") else name + ".tex")
    where, text = {}, {}
    for path in sorted(glob.glob(os.path.join(CHAPTERS, "*.tex"))):
        name = os.path.basename(path)
        text[name] = open(path).read()
        for m in re.finditer(r"\\label\{([^}]+)\}", text[name]):
            where[m.group(1)] = name
    after = order.index("deficiency.tex")
    for label in MOVED:
        chapter = where[label]
        t = text[chapter]
        start = t.index("\\label{%s}" % label)
        next_label = t.find("\\label{", start + 10)
        proof = t.find("\\begin{proof}", start)
        if proof != -1 and (next_label == -1 or proof < next_label):
            end = t.find("\\end{proof}", proof)
        else:
            end = next_label
        names = set()
        for m in re.finditer(r"\\(?:uses|cref|Cref)\{([^}]+)\}", t[start:end]):
            names.update(u.strip() for u in m.group(1).split(","))
        late = sorted(
            (u, where[u]) for u in names
            if u in where and where[u] in order
            and order.index(where[u]) > after and u not in MOVED
        )
        print("%s (%s): %s" % (label, chapter, late if late else "none"))


if __name__ == "__main__":
    main()
