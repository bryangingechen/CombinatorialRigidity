#!/usr/bin/env python3
"""Which small graphs have a nondegenerate pencil realization (d = 3).

For each simple graph G read from stdin (graph6, e.g. from nauty geng) that is
two-edge-connected and satisfies the two necessary conditions of
lem:pencil-feasible-hub-conditions,

    |N_{>=3}[v]| <= 3 at every body v, and
    no triangle contains two bodies of degree at least three,

this looks for a nondegenerate realization over Q, with the parametrization of
def:pencil-d-steer at random integer parameters:

    n_v = a random vector                     at a body of degree >= 3,
    p_v = y1 x y2 x y3, y = the n_w with w in N_{>=3}[v], completed by random vectors,
    n_v = y1 x y2 x y3, y = the p_w with w in N[v], completed by random vectors,
                                              at a body of degree <= 2.

It then checks, from the definition (def:pencil-nondegenerate) and not from the
parametrization, that every p_v and n_v is nonzero, that p_w . n_v = 0 for
w in N[v], and

    (i)   p_u, p_v independent for every edge uv;
    (ii)  the n_w with w in N_{>=3}[v] independent, at every body v;
    (iii) the p_w with w in N[v] independent, at every body v of degree <= 2.

Integer arithmetic throughout, so a success is a realization over Q, and a
proof that G has one.  A graph where TRIES draws all fail is printed, and is
evidence only: the parameters with a nondegenerate realization are the complement of
the zero set of a polynomial, so a random draw finds one if there is any, but
for bad luck.  No rank is computed.

--validate checks the conditions on graphs with a known answer: K_{2,3}, the
4-cycle and the theta graph have a nondegenerate realization; K_4, and K_4
with an edge removed, do not satisfy the necessary conditions, and there the
check fails at every draw at which the parametrization is defined.

--converse reads graphs in the same way and draws at those that do NOT satisfy
the conditions, where the lemma says that no draw can succeed: a check that
`nondegenerate` can fail.

Usage (repo root; the edge bound 2n holds for every graph with the conditions,
see `edge_bound`):
  python3 notes/scripts/natural/nondeg.py --validate
  for n in 4 5 6 7 8 9 10; do geng -c -d2 -q $n $n:$((2*n)); done \\
      | python3 notes/scripts/natural/nondeg.py
  for n in 4 5 6 7; do geng -c -d2 -q $n; done \\
      | python3 notes/scripts/natural/nondeg.py --converse
"""
import random
import sys
from itertools import combinations

TRIES = 20
SEED = 20261222


def parse_g6(s):
    b = [ord(c) - 63 for c in s.strip()]
    n, bits = b[0], [(x >> i) & 1 for x in b[1:] for i in range(5, -1, -1)]
    nb, k = [set() for _ in range(n)], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                nb[i].add(j)
                nb[j].add(i)
            k += 1
    return n, nb


def from_edges(n, edges):
    nb = [set() for _ in range(n)]
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)
    return n, nb


def hubs(nb, v):
    """N_{>=3}[v], sorted."""
    return sorted(w for w in nb[v] | {v} if len(nb[w]) >= 3)


def necessary(n, nb):
    if any(len(hubs(nb, v)) > 3 for v in range(n)):
        return False
    big = [v for v in range(n) if len(nb[v]) >= 3]
    return not any(v in nb[u] and nb[u] & nb[v] for u, v in combinations(big, 2))


def edge_bound(n, nb):
    """Under the first condition a body of degree >= 3 has at most two neighbours of
    degree >= 3, so with h such bodies there are at most h + 2(n - h) <= 2n edges."""
    return sum(map(len, nb)) // 2 <= 2 * n


def connected(n, nb, cut=None):
    seen, st = {0}, [0]
    while st:
        u = st.pop()
        for w in nb[u]:
            if w not in seen and cut not in ((u, w), (w, u)):
                seen.add(w)
                st.append(w)
    return len(seen) == n


def two_edge_connected(n, nb):
    return connected(n, nb) and all(
        connected(n, nb, (u, v)) for u in range(n) for v in nb[u] if u < v)


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def cross(y):
    """The vector orthogonal to three vectors of K^4, zero iff they are dependent."""
    return [(-1) ** i * det3([[r[j] for j in range(4) if j != i] for r in y])
            for i in range(4)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def independent(vs):
    """Fraction-free elimination over Z."""
    rows, r = [list(v) for v in vs], 0
    for c in range(4):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            a, b = rows[r][c], rows[i][c]
            rows[i] = [a * x - b * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r == len(vs)


def draw(n, nb, rng):
    def rv():
        return [rng.randint(-50, 50) for _ in range(4)]

    def meet(ys):
        return cross((ys + [rv(), rv(), rv()])[:3])
    nv = [rv() if len(nb[v]) >= 3 else None for v in range(n)]
    p = [meet([nv[w] for w in hubs(nb, v)]) for v in range(n)]
    for v in range(n):
        if nv[v] is None:
            nv[v] = meet([p[w] for w in sorted(nb[v] | {v})])
    return p, nv


def nondegenerate(n, nb, p, nv):
    if not all(map(any, p)) or not all(map(any, nv)):
        return False
    if any(dot(p[w], nv[v]) for v in range(n) for w in nb[v] | {v}):
        return False
    return (all(independent([p[u], p[v]]) for u in range(n) for v in nb[u] if u < v)
            and all(independent([nv[w] for w in hubs(nb, v)]) for v in range(n))
            and all(independent([p[w] for w in nb[v] | {v}])
                    for v in range(n) if len(nb[v]) <= 2))


def has_realization(n, nb, rng):
    return any(nondegenerate(n, nb, *draw(n, nb, rng)) for _ in range(TRIES))


def validate():
    rng = random.Random(SEED)
    good = {
        'K_{2,3}': (5, [(i, j) for i in (0, 1) for j in (2, 3, 4)]),
        'C_4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        'theta(1,3,3)': (6, [(0, 1), (0, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 1)]),
    }
    bad = {'K_4': (4, list(combinations(range(4), 2))),
           'K_4 - e': (4, [e for e in combinations(range(4), 2) if e != (0, 1)])}
    for name, (n, e) in good.items():
        g = from_edges(n, e)
        assert two_edge_connected(*g) and necessary(*g) and has_realization(*g, rng), name
        print(f'{name}: necessary conditions hold, realization found')
    n, nb = from_edges(*bad['K_4 - e'])
    assert not necessary(n, nb) and not has_realization(n, nb, rng)
    print('K_4 - e: necessary conditions fail, no realization found')
    assert not necessary(*from_edges(*bad['K_4']))
    print('K_4: necessary conditions fail (four panels at a body: no parametrization)')
    path = from_edges(3, [(0, 1), (1, 2)])
    assert connected(*path) and not two_edge_connected(*path)
    print('a path is connected and not two-edge-connected')


def converse():
    rng, tab = random.Random(SEED), {}
    for line in sys.stdin:
        n, nb = parse_g6(line)
        if not necessary(n, nb):
            row = tab.setdefault(n, [0, 0])
            row[0] += 1
            row[1] += has_realization(n, nb, rng)
    print('bodies | graphs without the conditions | realization found')
    for n in sorted(tab):
        print(f'{n:6} | {tab[n][0]:29} | {tab[n][1]}')


def main():
    if '--validate' in sys.argv:
        return validate()
    if '--converse' in sys.argv:
        return converse()
    rng, tab, fail = random.Random(SEED), {}, []
    for line in sys.stdin:
        if not line.strip():
            continue
        n, nb = parse_g6(line)
        row = tab.setdefault(n, [0, 0, 0])
        row[0] += 1
        if not necessary(n, nb):
            continue
        assert edge_bound(n, nb)
        if not two_edge_connected(n, nb):
            continue
        row[1] += 1
        if has_realization(n, nb, rng):
            row[2] += 1
        else:
            fail.append(line.strip())
    print('bodies | graphs read | two-edge-connected, with the conditions | realization found')
    for n in sorted(tab):
        print(f'{n:6} | {tab[n][0]:11} | {tab[n][1]:39} | {tab[n][2]}')
    tot = [sum(r[i] for r in tab.values()) for i in range(3)]
    print(f' total | {tot[0]:11} | {tot[1]:39} | {tot[2]}')
    print('no realization found:', ' '.join(fail) if fail else 'none')


if __name__ == '__main__':
    main()
