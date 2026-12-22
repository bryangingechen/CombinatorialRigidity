#!/usr/bin/env python3
"""Declarations, their users and the import graph of the pencil Lean files (Phase 45b, slice 8).

A read-only helper for `notes/pencil-read/rebuild/slice8-s2-duplications.md`. It reads the `.lean`
sources at the working tree (no build) and has six commands:

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py decls <file.lean>
        every top-level declaration of the file (theorem, lemma, def, abbrev, structure,
        instance), its line span (to the line before the next declaration or section marker)
        and the files that use it outside the file. A use is a match of the declaration's last
        name component as a whole word (a dot before it allowed, for dot notation) in the code of
        another file, with comments and docstrings stripped. A last component shared with another
        declaration (`HasLiftedRank.of_cycle`, `HasLiftedRankGrade.of_cycle`) overcounts; a use
        is never missed, so `none` means no other file uses it.

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py users <name> [<name> ...]
        for each name, the files whose code (comments stripped) mentions it, with counts.

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py imports <module> <module>
        whether the first module imports the second, transitively, and one import chain.

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py labels <name> [<name> ...]
        for each Lean name, the blueprint label whose `\\lean{...}` pins it (the last `\\label`
        before the pin in its chapter).

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py dead <dir> <decl> [<decl> ...]
        what a deletion takes with it: the given declarations (full names as written at their
        heads, e.g. `_root_.Graph.HasLiftedRank.of_cycle`, or `file.lean:name`), then every
        declaration of the `.lean` files under <dir> whose every use (as for `decls`, over the
        whole project) lies inside a declaration already in the set, repeated to a fixed point.
        Each is printed with its file, line span and whether a blueprint `\\lean{...}` pins it.
        Uses are counted as for `decls`, except that `Foo.name` with `Foo` a capitalized
        namespace that is none of the declaration's own (`HasLiftedRankGrade.of_cycle` against
        `HasLiftedRank.of_cycle`) names another declaration and is not counted. Any other
        collision only overcounts, so the set is never too large. Declarations no
        file uses before the deletion (main results, blueprint leaves) are left out. With
        `--keep-pinned`, a pinned declaration counts as used (the blueprint keeps it), so only
        unpinned declarations follow the roots.
        With `--keep <name>` (repeatable; added at the open of Phase 45c), the named
        declaration counts as used whatever pins it, so it and what it uses stay.

    python3 notes/pencil-read/rebuild/slice8_lean_graph.py unused <dir>
        (added at Phase 45d's item 13) the declarations under <dir> with neither a caller nor a
        blueprint pin, and those whose every use lies inside such a declaration, to a fixed
        point; `@` marks one with an attribute (a `simp` lemma has uses that no scan of names
        sees). Uses are counted as for `dead`.

Modules are dotted names (`CombinatorialRigidity.Molecular.Molecule.Pencil.Grade.Chain`) or paths
to `.lean` files. Written 2026-11-18 for slice 8; run from anywhere.
Corrected 2026-12-22: `dead` counted a dotted name by its last component only, so that `foo.mp` was
not a use of `foo` and its set could be too large. `merge-dead-lists.txt` was made before; what 45c
deleted from it was checked by the build.
"""

import re
import sys
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PROJECT = "CombinatorialRigidity"
IMPORT = re.compile(rf"^(?:public )?import ({PROJECT}[\w.]*)", re.M)
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|class)\s+([^\s(:{\[]+)", re.M)
MARK = re.compile(r"^(/-! |end |section|namespace )", re.M)


def to_path(mod):
    if mod.endswith(".lean"):
        p = Path(mod)
        return p if p.is_absolute() else (ROOT / p)
    return ROOT / (mod.replace(".", "/") + ".lean")


def to_mod(path):
    return ".".join(path.resolve().relative_to(ROOT).with_suffix("").parts)


def strip_comments(text):
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def sources():
    return sorted((ROOT / PROJECT).rglob("*.lean"))


_CODE = {}


def code(path):
    if path not in _CODE:
        _CODE[path] = strip_comments(path.read_text())
    return _CODE[path]


def word(name):
    return re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])")


def users(name, exclude=None):
    pat = word(name)
    hits = {}
    for p in sources():
        if exclude is not None and p.resolve() == exclude.resolve():
            continue
        c = len(pat.findall(code(p)))
        if c:
            hits[str(p.relative_to(ROOT))] = c
    return hits


def decls(path):
    text = path.read_text()
    lines = text.split("\n")
    stripped = code(path)
    found = [(stripped[:m.start()].count("\n") + 1, m.group(1), m.group(2))
             for m in DECL.finditer(stripped)]
    marks = sorted(stripped[:m.start()].count("\n") + 1 for m in MARK.finditer(stripped))
    def doc_start(head):
        # the first line of the docstring and attributes directly above a declaration head
        j = head - 1
        while j >= 1 and lines[j - 1].lstrip().startswith(("@[", "open ", "set_option")):
            j -= 1
        if j >= 1 and lines[j - 1].rstrip().endswith("-/"):
            k = j
            while k >= 1 and not lines[k - 1].lstrip().startswith("/--"):
                k -= 1
            if k >= 1:
                return k
        return j + 1

    starts = [doc_start(line) for line, _, _ in found]
    rows = []
    for i, (line, kind, name) in enumerate(found):
        nxt = starts[i + 1] if i + 1 < len(found) else len(lines) + 1
        stop = min([m for m in marks if m > line] + [nxt])
        end = stop - 1
        while end > line and lines[end - 1].strip() == "":
            end -= 1
        rows.append((starts[i], end, kind, name))
    return rows


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    cmd = sys.argv[1]
    if cmd == "decls":
        path = to_path(sys.argv[2])
        for start, end, kind, name in decls(path):
            short = name.split(".")[-1]
            u = users(short, exclude=path)
            where = ", ".join(f"{Path(k).name.removesuffix('.lean')}"
                              f"[{'/'.join(Path(k).parts[-2:-1])}]({v})" for k, v in u.items())
            print(f"{start:5d}-{end:<5d} {end - start + 1:4d}  {kind:8s} {name}  <- {where or 'none'}")
    elif cmd == "users":
        for name in sys.argv[2:]:
            u = users(name)
            print(f"== {name}: {sum(u.values())} uses in {len(u)} files")
            for k, v in sorted(u.items()):
                print(f"   {v:3d}  {k}")
    elif cmd == "imports":
        src, dst = to_mod(to_path(sys.argv[2])), to_mod(to_path(sys.argv[3]))
        prev, seen, queue = {}, {src}, deque([src])
        while queue:
            m = queue.popleft()
            if m == dst:
                chain = [m]
                while chain[-1] != src:
                    chain.append(prev[chain[-1]])
                print("yes: " + " -> ".join(c.removeprefix(PROJECT + ".") for c in reversed(chain)))
                return
            p = to_path(m)
            if not p.exists():
                continue
            for d in IMPORT.findall(p.read_text()):
                if d not in seen:
                    seen.add(d)
                    prev[d] = m
                    queue.append(d)
        print(f"no: {src.removeprefix(PROJECT + '.')} does not import "
              f"{dst.removeprefix(PROJECT + '.')} ({len(seen)} project modules in its closure)")
    elif cmd == "labels":
        for name in sys.argv[2:]:
            bare = name.removeprefix("_root_.")
            hits = []
            for tex in sorted((ROOT / "blueprint" / "src" / "chapter").glob("*.tex")):
                text = tex.read_text()
                for m in re.finditer(r"\\lean\{([^}]*)\}", text):
                    if any(n.strip() == bare or n.strip().endswith("." + bare)
                           for n in m.group(1).split(",")):
                        lab = re.findall(r"\\label\{([^}]*)\}", text[:m.start()])
                        hits.append(f"{lab[-1] if lab else '?'} ({tex.name})")
            print(f"{name}: {', '.join(hits) or 'no pin'}")
    elif cmd == "unused":
        scope = Path(sys.argv[2])
        dead(scope if scope.is_absolute() else ROOT / scope, [], keep_pinned=True, unused=True)
    elif cmd == "dead":
        args = sys.argv[2:]
        keep = "--keep-pinned" in args
        args = [a for a in args if a != "--keep-pinned"]
        kept = {args[i + 1] for i, a in enumerate(args) if a == "--keep"}
        args = [a for i, a in enumerate(args)
                if a != "--keep" and not (i and args[i - 1] == "--keep")]
        dead(Path(args[0]) if Path(args[0]).is_absolute() else ROOT / args[0], args[1:], keep,
             kept)
    else:
        sys.exit(__doc__)


def has_attribute(path, start, end):
    lines = path.read_text().split("\n")[start - 1:end]
    return any(line.lstrip().startswith("@[") for line in lines)


def pins():
    names = set()
    for tex in (ROOT / "blueprint" / "src").rglob("*.tex"):
        for m in re.finditer(r"\\lean\{([^}]*)\}", tex.read_text()):
            names.update(n.strip() for n in m.group(1).split(","))
    return names


def dead(scope, roots, keep_pinned=False, kept=frozenset(), unused=False):
    index = []  # (path, start, end, name)
    for p in sorted(scope.rglob("*.lean")):
        for start, end, _, name in decls(p):
            index.append((p, start, end, name))
    pinned = pins()

    def is_pinned(name):
        bare = name.removeprefix("_root_.")
        return any(pn == bare or pn.endswith("." + bare) for pn in pinned)

    for kname in kept:
        if not any(d[3].removeprefix("_root_.") == kname for d in index):
            sys.exit(f"--keep {kname!r} matches no declaration")
    chosen = set()
    for r in roots:
        f, _, n = r.rpartition(":")
        hits = [d for d in index if d[3] == n and (not f or d[0].name == Path(f).name)]
        if len(hits) != 1:
            sys.exit(f"root {r!r} matches {len(hits)} declarations")
        chosen.add(hits[0])
    # every dotted identifier in the project's code, by each of its components (`foo.mp` is a use
    # of `foo`), with its qualifier (the component before it), file and line
    occurrences = {}
    token = re.compile(r"[\w'.]+")
    for p in sources():
        for lineno, text in enumerate(code(p).split("\n"), 1):
            for t in token.findall(text):
                parts = [c for c in t.split(".") if c]
                for i, part in enumerate(parts):
                    q = parts[i - 1] if i else ""
                    occurrences.setdefault(part, []).append((p, lineno, q))
    namespaces = {}
    for p in {d[0] for d in index}:
        namespaces[p] = {c for m in re.finditer(r"^namespace ([\w.]+)", code(p), re.M)
                         for c in m.group(1).split(".")}

    def other_namespace(q, d):
        # `Foo.bar` with `Foo` a namespace of another declaration (capitalized, not a one-letter
        # variable such as `G`, `G'`) is not a use of `d`; a lower-case qualifier is a variable
        base = q.rstrip("'").rstrip("₀₁₂₃₄₅₆₇₈₉")
        return (len(base) >= 2 and base[:1].isupper()
                and q not in d[3].split(".") and q not in namespaces[d[0]])

    def uses_outside(d, gone):
        spans = [(g[0], g[1], g[2]) for g in gone | {d}]
        return sum(1 for p, ln, q in occurrences.get(d[3].split(".")[-1], [])
                   if not other_namespace(q, d)
                   and not any(p == gp and s <= ln <= e for gp, s, e in spans))

    def closure(start):
        out = set(start)
        changed = True
        while changed:
            changed = False
            for d in index:
                if keep_pinned and is_pinned(d[3]):
                    continue
                if d[3].removeprefix("_root_.") in kept:
                    continue
                if d not in out and uses_outside(d, out) == 0:
                    out.add(d)
                    changed = True
        return out

    # declarations with no user already (main results, pinned leaves) are not the deletion's
    already = closure(set())
    chosen = already if unused else (closure(chosen) - already) | chosen
    total = 0
    for p, s, e, n in sorted(chosen, key=lambda d: (str(d[0]), d[1])):
        total += e - s + 1
        print(f"{str(p.relative_to(scope))}:{s}-{e} ({e - s + 1})  {n}"
              f"{'  [pinned]' if is_pinned(n) else ''}"
              f"{'  @' if unused and has_attribute(p, s, e) else ''}")
    print(f"total {len(chosen)} declarations, {total} lines")


if __name__ == "__main__":
    main()
