#!/usr/bin/env python3
"""Claim (b) for multigraphs: a check of the statement on graphs in notes/Phase46.md, item 8.

For a multigraph G without loops and its underlying simple graph G_s, def_d(G) = def_d(G_s) if and only if the two ends
of every multiple edge are in a set X of bodies with def_d(G_s[X]) = 0. Every simple graph on 2 to 5 labelled bodies with
every choice of edges to double (at most three on five bodies), at d = 3 and 4; the deficiency by its definition, the
maximum over partitions of D(|P| - 1) - (D - 1) d(P), D = d(d + 1)/2. Exact integers, stdlib only, no random choices.

  python3 notes/scripts/natural/parallel_rigid.py
"""
from itertools import combinations


def partitions(xs):
    if not xs:
        yield []
        return
    for p in partitions(xs[1:]):
        yield [[xs[0]]] + p
        for i in range(len(p)):
            yield p[:i] + [[xs[0]] + p[i]] + p[i + 1:]


TABLE = {n: [(len(p), {v: i for i, b in enumerate(p) for v in b}) for p in partitions(list(range(n)))]
         for n in range(1, 6)}


def deficiency(n, mult, D):
    return max(D * (k - 1) - (D - 1) * sum(m for (a, b), m in mult.items() if c[a] != c[b]) for k, c in TABLE[n])


for d in (3, 4):
    D, tested, equal, bad = d * (d + 1) // 2, 0, 0, 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            ds, rigid = deficiency(n, dict.fromkeys(edges, 1), D), set()
            for r in range(2, n + 1):
                for X in combinations(range(n), r):
                    ix = {v: i for i, v in enumerate(X)}
                    if deficiency(r, {(ix[a], ix[b]): 1 for a, b in edges if a in ix and b in ix}, D) == 0:
                        rigid |= set(combinations(X, 2))
            for k in range(1, len(edges) + 1 if n < 5 else 4):
                for double in combinations(edges, k):
                    same = deficiency(n, {e: 1 + (e in double) for e in edges}, D) == ds
                    tested, equal, bad = tested + 1, equal + same, bad + (same != all(e in rigid for e in double))
    print(f"d = {d}: {tested} multigraphs, equal deficiency at {equal}, disagreements {bad}")
