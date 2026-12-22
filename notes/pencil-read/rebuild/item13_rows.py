#!/usr/bin/env python3
"""Every row of slice 9's node table against the rebuilt chapters (Phase 45d, item 13).

    python3 notes/pencil-read/rebuild/item13_rows.py [--rev REV]

Read-only. For each of the 262 rows of `slice9-judgments.md` it compares the fate of the table, with
the PI's answers of 45b's close (Q1 and Q2 yes: `Q1?a:b` is a), with whether the row's label is in the
blueprint at REV. The default REV is the last commit before the labels are renamed (item 12), so the
output does not change. A row departs from the table if its fate is keep, restate or move and its label
is gone, or if its fate is merge or drop and its label is there. The formalization notes and the remark
that had no label are rows named by their line of `pencil-d.tex`; the script reports them as gone. Each
departure must be named in `notes/pencil-read/item13-rows.md`, which gives the reason. Last, what became of
the Lean names that the rows cited: cited still, not cited, or no longer in the Lean.
"""
import argparse
import collections
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
ACCOUNT = HERE.parent / "item13-rows.md"
DECL = r"(?:theorem|lemma|def|abbrev|structure|instance|class|inductive)\s+(?:[^\s(:{\[]*\.)?"


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True,
                          check=True).stdout


def fate(cell):
    cell = cell.strip("`")
    m = re.match(r"Q(?:1|2|12)\?(\w+):(\w+)", cell)
    return m[1] if m else cell.split()[0].strip("`")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--rev", default="0c00eb35")
    rev = ap.parse_args().rev
    rows = [[c.strip() for c in line.strip().strip("|").split(" | ")]
            for line in (HERE / "slice9-judgments.md").read_text(encoding="utf-8").split("\n")
            if line.startswith("| `")]
    labels, cited = {}, set()
    for path in git("ls-tree", "-r", "--name-only", rev, "blueprint/src/chapter").split():
        if not path.endswith(".tex"):
            continue
        text = re.sub(r"(?<!\\)%.*", "", git("show", f"{rev}:{path}"))
        for m in re.finditer(r"\\label\{([^}]*)\}", text):
            labels[m[1]] = Path(path).name
        for m in re.finditer(r"\\lean\{([^}]*)\}", text):
            cited.update(n.strip() for n in m[1].split(","))
    account = ACCOUNT.read_text(encoding="utf-8") if ACCOUNT.exists() else ""
    counts, departures = collections.Counter(), []
    for r in rows:
        label, f = r[0].strip("`"), fate(r[3])
        there = label in labels
        counts[f, there] += 1
        if there != (f in ("keep", "restate", "move")):
            departures.append((f, label, labels.get(label)))
    print(f"{len(rows)} rows at {rev}")
    for f in ("keep", "restate", "move", "merge", "drop"):
        print(f"  {f:8s} {counts[f, True]:4d} with their label  {counts[f, False]:4d} without")
    print(f"{len(departures)} departures")
    missing = 0
    for f, label, where in departures:
        named = f"`{label}`" in account
        missing += not named
        print(f"  {f:8s} {label}: {'in ' + where if where else 'gone'}"
              f"{'' if named else '   NOT IN item13-rows.md'}")
    raw = (HERE / "slice9-node-table-raw.md").read_text(encoding="utf-8")
    names = []
    for line in raw.split("\n"):
        if re.match(r"\| \d+ \| \d+ \|", line):
            names += re.findall(r"`([^`]+)`", line.strip().strip("|").split(" | ")[6])
    names = list(dict.fromkeys(names))
    grep = git("grep", "-h", "-E", r"^(@\[[^]]*\] *)?((private|protected|noncomputable) +)*"
               r"(theorem|lemma|def|abbrev|structure|instance|class|inductive) ", rev, "--",
               "CombinatorialRigidity/*.lean")
    declared = {m[1].split(".")[-1] for m in re.finditer(DECL + r"([^\s(:{\[]+)", grep)}
    still = [n for n in names if n in cited]
    gone = [n for n in names if n not in cited and n.split(".")[-1] not in declared]
    print(f"{len(names)} Lean names: {len(still)} cited still, "
          f"{len(names) - len(still) - len(gone)} in the Lean and not cited, {len(gone)} not in the Lean")
    raise SystemExit(1 if missing else 0)


if __name__ == "__main__":
    main()
