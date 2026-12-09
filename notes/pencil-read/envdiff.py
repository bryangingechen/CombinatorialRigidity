r"""Which environments of a chapter changed between two versions of its file.

Usage: python3 notes/pencil-read/envdiff.py OLD.tex NEW.tex, on two versions written out by
`git show <sha>:blueprint/src/chapter/<file>.tex`. For each labelled environment it prints NEW,
or CHANGED with the words that differ; `\lean`, `\uses`, `\label` and `\leanok` are ignored.
Written by the reader of `realizations-lean-audit-2.md` (Phase 45d, item 31).
"""
import re, sys, difflib
def envs(path):
    t = open(path).read()
    out = {}
    for m in re.finditer(r'\\begin\{(definition|lemma|remark|fmlnote|theorem|corollary)\}(\[[^\]]*\])?(.*?)\\end\{\1\}', t, re.S):
        body = m.group(3)
        lab = re.search(r'\\label\{([^}]*)\}', body)
        key = lab.group(1) if lab else (m.group(1)+':'+body.strip()[:40])
        # strip annotation lines
        b = re.sub(r'\\(lean|uses|label)\{[^}]*\}', '', body, flags=re.S)
        b = b.replace('\\leanok','')
        b = ' '.join(b.split())
        out[key] = ((m.group(2) or '') + ' ' + b)
    return out
o = envs(sys.argv[1]); n = envs(sys.argv[2])
for k in n:
    if k not in o:
        print('NEW:', k); continue
    if o[k] != n[k]:
        print('CHANGED:', k)
        ow = o[k].split(); nw = n[k].split()
        sm = difflib.SequenceMatcher(None, ow, nw)
        for tag,i1,i2,j1,j2 in sm.get_opcodes():
            if tag != 'equal':
                print('   ', tag, '|-', ' '.join(ow[i1:i2]), '|+', ' '.join(nw[j1:j2]))
for k in o:
    if k not in n: print('GONE:', k)
