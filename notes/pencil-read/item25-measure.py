"""Measure declarations of a Lean file: whole (docstring through proof) and code only
(the `theorem` line through the proof's last line). A declaration ends at the first blank line."""
import sys
def decl(lines, name):
    i = next(k for k, l in enumerate(lines) if l.startswith('theorem ' + name) and
             (len(l) == len('theorem ' + name) or l[len('theorem ' + name)] in ' \n'))
    j = i
    while j < len(lines) and lines[j].strip(): j += 1
    d = i
    while d > 0 and lines[d - 1].strip() and not lines[d - 1].startswith('theorem'): d -= 1
    return lines[d:j], lines[i:j]
def stats(ls):
    return len(ls), sum(len(''.join(l.split())) for l in ls)
path, names = sys.argv[1], sys.argv[2:]
lines = open(path, encoding='utf-8').read().split('\n')
tw = [0, 0]; tc = [0, 0]
for n in names:
    whole, code = decl(lines, n)
    w, c = stats(whole), stats(code)
    print(f'{n}: whole {w[0]} lines {w[1]} chars; code {c[0]} lines {c[1]} chars')
    tw = [tw[0] + w[0], tw[1] + w[1]]; tc = [tc[0] + c[0], tc[1] + c[1]]
print(f'TOTAL: whole {tw[0]} lines {tw[1]} chars; code {tc[0]} lines {tc[1]} chars')
