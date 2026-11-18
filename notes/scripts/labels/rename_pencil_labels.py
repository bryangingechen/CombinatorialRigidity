#!/usr/bin/env python3
"""Phase 45b slice 2: rename blueprint labels by `notes/Phase45-design.md` section 8.2.

Run from the repo root: `python3 notes/scripts/labels/rename_pencil_labels.py [--check]`.
`--check` only reports; without it the files are rewritten in place.

The old-to-new list below is explicit (no regex rules). Whole labels only: a match
must not touch a label character on either side, so no label is rewritten as a
prefix or suffix of a longer one. The script refuses to run if a new label
collides with an existing label or with another new label, or if an old label
is not defined by a `\\label` in `blueprint/src`.

Followed (live surfaces): `blueprint/src`, `*.lean`, `formalization.yaml`, `DESIGN.md`,
`TACTICS-*.md`, `README.md`, `home_page/`, `ROADMAP.md` outside its Phase 45 section,
`notes/FRICTION.md`, `notes/BlueprintExposition.md`, every `CLAUDE.md`. History keeps
the old labels (closed phase notes, `notes/attacks/`, `notes/pencil*/`, the dispatch
log, the Phase 45 design and 45a notes, `notes/scripts/`).
"""
import re
import subprocess
import sys

RENAMES = [
    ("cor:pencil-d-conditioned-pair", "cor:pencil-d-claims"),
    ("cor:pencil-d-flat-attains", "cor:pencil-d-flat-lifted-rank"),
    ("cor:pencil-flat-attains", "cor:pencil-flat-lifted-rank"),
    ("cor:pencil-flat-x0", "cor:pencil-flat-lifted"),
    ("cor:pencil-x0-contract-rigid", "cor:pencil-lifted-contract-rigid"),
    ("def:pencil-conditioned-pair", "def:pencil-claims"),
    ("def:pencil-d-distinct-motive",
     "def:pencil-d-distinct-realization"),
    ("def:pencil-d-lift-attains", "def:pencil-d-nondeg-lift-rank"),
    ("def:pencil-d-x0-attains", "def:pencil-d-lifted-rank"),
    ("def:pencil-distinct-motive", "def:pencil-distinct-realization"),
    ("def:pencil-generic-motive", "def:pencil-nondeg-realization"),
    ("def:pencil-main-picture", "def:pencil-min-lifting-picture"),
    ("def:pencil-x0-attains", "def:pencil-lifted-rank"),
    ("def:pencil-x0-chain", "def:pencil-lifted-chain"),
    ("def:pencil-x0-reduces", "def:pencil-step-applies"),
    ("def:pencil-x0-standing", "def:pencil-lifted-hypotheses"),
    ("def:pencil-x0-usable-chain", "def:pencil-lifted-usable-chain"),
    ("fmlnote:pencil-conditioned-pair", "fmlnote:pencil-claims"),
    ("fmlnote:pencil-x0-main-picture-open",
     "fmlnote:pencil-lifted-main-picture-open"),
    ("lem:pencil-d-x0-attains-distinct",
     "lem:pencil-d-lifted-rank-distinct"),
    ("lem:pencil-d-x0-attains-of-le", "lem:pencil-d-lifted-rank-of-le"),
    ("lem:pencil-d-x0-attains-three", "lem:pencil-d-lifted-rank-three"),
    ("lem:pencil-d-x0-one-witness", "lem:pencil-d-lifted-one-witness"),
    ("lem:pencil-x0-chain-exists", "lem:pencil-lifted-chain-exists"),
    ("lem:pencil-x0-chain-reduces", "lem:pencil-lifted-chain-reduces"),
    ("lem:pencil-x0-chain-standing", "lem:pencil-lifted-chain-standing"),
    ("lem:pencil-x0-conjunct-three", "lem:pencil-lifted-conjunct-three"),
    ("lem:pencil-x0-cut-reduces", "lem:pencil-lifted-cut-reduces"),
    ("lem:pencil-x0-cycle-reduces", "lem:pencil-lifted-cycle-reduces"),
    ("lem:pencil-x0-fibre-intersection",
     "lem:pencil-lifted-fibre-intersection"),
    ("lem:pencil-x0-main-picture-open",
     "lem:pencil-lifted-main-picture-open"),
    ("lem:pencil-x0-one-witness", "lem:pencil-lifted-one-witness"),
    ("lem:pencil-x0-planar-rigid-reduces",
     "lem:pencil-lifted-planar-rigid-reduces"),
    ("lem:pencil-x0-planes-separate",
     "lem:pencil-lifted-planes-separate"),
    ("lem:pencil-x0-sparse-count", "lem:pencil-lifted-sparse-count"),
    ("lem:pencil-x0-two-hubs-obstruction",
     "lem:pencil-lifted-two-hubs-obstruction"),
    ("rem:pencil-x0-ear-class", "rem:pencil-lifted-ear-class"),
    ("rem:pencil-x0-flatness", "rem:pencil-lifted-flatness"),
    ("rem:pencil-x0-main-component", "rem:pencil-lifted-main-component"),
    ("rem:pencil-x0-theta", "rem:pencil-lifted-theta"),
    ("thm:pencil-x0-bridge", "thm:pencil-lifted-bridge"),
    ("thm:pencil-x0-closed-ear", "thm:pencil-lifted-closed-ear"),
    ("thm:pencil-x0-contract-additive",
     "thm:pencil-lifted-contract-additive"),
    ("thm:pencil-x0-coverage", "thm:pencil-lifted-coverage"),
    ("thm:pencil-x0-cut", "thm:pencil-lifted-cut"),
    ("thm:pencil-x0-cycle", "thm:pencil-lifted-cycle"),
    ("thm:pencil-x0-main-component", "thm:pencil-lifted-main-component"),
    ("thm:pencil-x0-open-ear", "thm:pencil-lifted-open-ear"),
    ("thm:pencil-x0-open-ear-four", "thm:pencil-lifted-open-ear-four"),
    ("thm:pencil-x0-open-ear-one", "thm:pencil-lifted-open-ear-one"),
    ("thm:pencil-x0-open-ear-three", "thm:pencil-lifted-open-ear-three"),
    ("thm:pencil-x0-open-ear-two-orbit",
     "thm:pencil-lifted-open-ear-two-orbit"),
    ("thm:pencil-x0-reduction-attains", "thm:pencil-step-induction"),
    ("thm:pencil-x0-theorem-s", "thm:pencil-lifted-theorem-s"),
]

LABEL_CHAR = r"[A-Za-z0-9:_\-]"
FOLLOW = re.compile(
    r"^(blueprint/src/|home_page/|formalization\.yaml$|DESIGN\.md$|TACTICS-[^/]*\.md$|"
    r"README\.md$|ROADMAP\.md$|notes/FRICTION\.md$|notes/BlueprintExposition\.md$)"
    r"|^(?!notes/)[^ ]*\.lean$|(^|/)CLAUDE\.md$")


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True).stdout


def existing_labels():
    out = git("grep", "-hoE", r"\\label\{[^}]*\}", "--", "blueprint/src")
    return {m[len("\\label{"):-1] for m in out.split()}


def roadmap_phase45_lines(text):
    """Line indices of ROADMAP.md's Phase 45 section (left alone)."""
    lines = text.split("\n")
    start = next((i for i, l in enumerate(lines) if l.startswith("### Phase 45 ")), None)
    if start is None:
        return set()
    end = len(lines)
    for i in range(start + 1, len(lines)):
        if re.match(r"#{1,3} ", lines[i]):
            end = i
            break
    return set(range(start, end))


def main():
    check = "--check" in sys.argv
    old = [o for o, _ in RENAMES]
    new = [n for _, n in RENAMES]
    exist = existing_labels()
    assert len(set(old)) == len(old) and len(set(new)) == len(new), "duplicate in list"
    missing = [o for o in old if o not in exist]
    clash = [n for n in new if n in exist]
    assert not missing, f"old label not defined: {missing}"
    assert not clash, f"new label collides with an existing label: {clash}"
    assert not any("x0" in n for n in new), "x0 left in a new label"
    table = dict(RENAMES)
    pat = re.compile(
        "(?<!" + LABEL_CHAR + ")(" + "|".join(re.escape(o) for o in sorted(old, key=len, reverse=True))
        + ")(?!" + LABEL_CHAR + ")")
    total = 0
    for path in git("ls-files").split("\n"):
        if not path or not FOLLOW.search(path):
            continue
        try:
            text = open(path, encoding="utf-8").read()
        except (OSError, UnicodeDecodeError):
            continue
        skip = roadmap_phase45_lines(text) if path == "ROADMAP.md" else set()
        lines = text.split("\n")
        n = 0
        for i, l in enumerate(lines):
            if i in skip:
                continue
            l2, k = pat.subn(lambda m: table[m.group(1)], l)
            if k:
                lines[i] = l2
                n += k
        if n:
            print(f"{path}: {n}")
            total += n
            if not check:
                open(path, "w", encoding="utf-8").write("\n".join(lines))
    print(f"{total} replacements ({'check only' if check else 'written'})")


if __name__ == "__main__":
    main()
