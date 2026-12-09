"""Measure declarations of a Lean file, for the trial of work log item 29 (Phase 45d).

    python3 notes/pencil-read/item29-measure.py <file | rev:file> <name> [<name> ...]

For each `theorem` or `lemma` named: *whole* is its docstring's first line through its proof's last
line, *code* the `theorem`/`lemma` line through the proof's last line, and *proof* the lines after
the one that ends in `:= by` (or `:=`). Each is given in lines and in non-whitespace characters. A
declaration ends at the first blank line; its docstring is the `/-- … -/` block that ends on the
line before it (an `open … in` line between them is counted with the docstring). `rev:file` reads
the file at a git revision (`HEAD:CombinatorialRigidity/…`). `item25-measure.py` is the same
measure for `theorem` alone, without the proof column.
"""
import re
import subprocess
import sys


def read(spec):
    if ':' in spec and not spec.startswith('/'):
        return subprocess.run(['git', 'show', spec], check=True, capture_output=True,
                              text=True).stdout.split('\n')
    return open(spec, encoding='utf-8').read().split('\n')


def decl(lines, name):
    pat = re.compile(r'(theorem|lemma) ' + re.escape(name) + r'(\s|$)')
    i = next(k for k, l in enumerate(lines) if pat.match(l))
    j = i
    while j < len(lines) and lines[j].strip():
        j += 1
    d = i
    while d > 0 and lines[d - 1].strip() and not re.match(r'(theorem|lemma) ', lines[d - 1]):
        d -= 1
    p = next(k for k in range(i, j) if lines[k].rstrip().endswith((':= by', ':=')))
    return lines[d:j], lines[i:j], lines[p + 1:j]


def stats(ls):
    return len(ls), sum(len(''.join(l.split())) for l in ls)


def main():
    lines = read(sys.argv[1])
    tot = [[0, 0], [0, 0], [0, 0]]
    for n in sys.argv[2:]:
        parts = [stats(x) for x in decl(lines, n)]
        print(f'{n}: whole {parts[0][0]} lines {parts[0][1]} chars; '
              f'code {parts[1][0]} lines {parts[1][1]} chars; '
              f'proof {parts[2][0]} lines {parts[2][1]} chars')
        for t, x in zip(tot, parts):
            t[0] += x[0]
            t[1] += x[1]
    print(f'TOTAL: whole {tot[0][0]} lines {tot[0][1]} chars; '
          f'code {tot[1][0]} lines {tot[1][1]} chars; '
          f'proof {tot[2][0]} lines {tot[2][1]} chars')


if __name__ == '__main__':
    main()
