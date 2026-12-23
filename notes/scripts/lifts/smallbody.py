#!/usr/bin/env python3
"""One flat body, all graphs with n = 8 or 9 free joints that a smallest example could be (`notes/LiftRank.md` §2.1).

By §2.1, in a smallest example every free joint has at least 5 bars and at most 2 pins, there are 3n bars, and at least
four pins have two or more bars each. If k bars go to pins, the numbers 6 - (bars at v) sum to k >= 8 and are at most one.
  n = 8: k = 8, every joint has five bars, four pins have two bars each.
  n = 9: k = 9, every joint has five bars; or k = 8, eight joints have five bars and one has six. The pins have degrees
         2,2,2,2 (k = 8), or 2,2,2,3 or 2,2,2,2,1 (k = 9).
The plane of the pins is put at infinity: a bar from v to the pin j says n_j . (velocity of v) = 0. For every graph F of the
free joints up to isomorphism, one random placement modulo P gives a basis of the motions of F, and every way to join the pins
is a k x k determinant. A nonzero one proves that the bars are independent at the plane, over GF(P) and in characteristic 0.
A zero one is tried at two more placements, and then the rank with general pins is computed.

  python3 notes/scripts/lifts/smallbody.py 8
  python3 notes/scripts/lifts/smallbody.py 9 --part i/N      (splits the graphs)
"""
import argparse
import random
import sys
from itertools import combinations

P = 2**31 - 1


def canon(adj):
    """A canonical form of a graph (list of neighbour bit masks): least adjacency code over a refined search tree."""
    n = len(adj)
    best = [None]

    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted(col[u] for u in range(n) if adj[v] >> u & 1))) for v in range(n)]
            order = {s: i for i, s in enumerate(sorted(set(sig)))}
            new = [order[s] for s in sig]
            if len(order) == len(set(col)):
                return new
            col = new

    def go(col):
        col = refine(col)
        cells = {}
        for v in range(n):
            cells.setdefault(col[v], []).append(v)
        c = next((c for c in sorted(cells) if len(cells[c]) > 1), None)
        if c is None:
            pos = sorted(range(n), key=col.__getitem__)
            inv = [0] * n
            for i, v in enumerate(pos):
                inv[v] = i
            code = tuple(sum(1 << inv[u] for u in range(n) if adj[v] >> u & 1) for v in pos)
            if best[0] is None or code < best[0]:
                best[0] = code
            return
        cell = cells[c]
        # twins (same neighbours outside the pair) are exchanged by an automorphism, so one of them is enough
        reps = []
        for v in cell:
            if not any((adj[v] & ~(1 << u)) == (adj[u] & ~(1 << v)) for u in reps):
                reps.append(v)
        for v in reps:
            go([2 * x + (1 if u != v and x == c else 0) for u, x in enumerate(col)])
    go([0] * n)
    return best[0]


def graphs(n, lo, hi, edges=None):
    """All graphs on n vertices with degrees in [lo, hi] up to isomorphism, by adding one vertex at a time."""
    level = {(0,)}
    for m in range(2, n + 1):
        new = set()
        slack = n - m
        for g in level:
            for s in range(1 << (m - 1)):
                adj = [g[v] | (s >> v & 1) << (m - 1) for v in range(m - 1)] + [s]
                d = [a.bit_count() for a in adj]
                if max(d) > hi or min(d) < lo - slack:
                    continue
                if m == n:
                    # the last vertex has the largest degree, as every graph arises from deleting such a vertex
                    if d[-1] < max(d) or (edges and sum(d) // 2 not in edges):
                        continue
                new.add(canon(adj))
        level = new
        print(f'  {m} vertices: {len(level)} graphs', file=sys.stderr)
    return sorted(level)


def kernel(A, cols):
    A = [r[:] for r in A]
    piv = []
    r = 0
    for j in range(cols):
        k = next((i for i in range(r, len(A)) if A[i][j]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        inv = pow(A[r][j], P - 2, P)
        top = A[r] = [a * inv % P for a in A[r]]
        for i in range(len(A)):
            if i != r and (t := A[i][j]):
                A[i] = [(a - t * b) % P for a, b in zip(A[i], top)]
        piv.append(j)
        r += 1
    out = []
    for f in range(cols):
        if f not in piv:
            x = [0] * cols
            x[f] = 1
            for i, j in enumerate(piv):
                x[j] = -A[i][f] % P
            out.append(x)
    return out


def rank(A):
    A = [r[:] for r in A]
    r = 0
    for j in range(len(A[0])):
        k = next((i for i in range(r, len(A)) if A[i][j]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        inv = pow(A[r][j], P - 2, P)
        top = A[r]
        for i in range(r + 1, len(A)):
            if t := A[i][j]:
                t = t * inv % P
                A[i] = [(a - t * b) % P for a, b in zip(A[i], top)]
        r += 1
    return r


def placement(F, n, rng):
    x = [[rng.randrange(P) for _ in range(3)] for _ in range(n)]
    A = []
    for u, v in F:
        row = [0] * (3 * n)
        for c in range(3):
            row[3 * u + c] = (x[u][c] - x[v][c]) % P
            row[3 * v + c] = (x[v][c] - x[u][c]) % P
        A.append(row)
    return x, kernel(A, 3 * n)


def attachments(slots, sizes):
    """Ways to give the pin bars at the joints `slots` to pins of the given sizes, no joint twice at a pin."""
    out = set()

    def go(i, room, parts):
        if i == len(slots):
            out.add(tuple(sorted(tuple(p) for p in parts)))
            return
        for j in range(len(sizes)):
            if room[j] and (not parts[j] or parts[j][-1] != slots[i]):
                room[j] -= 1
                parts[j].append(slots[i])
                go(i + 1, room, parts)
                parts[j].pop()
                room[j] += 1
    go(0, list(sizes), [[] for _ in sizes])
    return sorted(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int, choices=[8, 9])
    ap.add_argument('--part', default='0/1')
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    n, rng = a.n, random.Random(a.seed)
    i, N = map(int, a.part.split('/'))
    # bars between free joints: 3n - k; at a joint v they number (5 or 6) - (0, 1 or 2 pins)
    Gs = graphs(n, 3, 5 if n == 8 else 6, {3 * n - k for k in range(8, n + 1)})
    Gs = Gs[i::N]
    used = cases = zero = dep = bad = 0
    for g in Gs:
        F = [(u, v) for u in range(n) for v in range(u) if g[v] >> u & 1]
        k = 3 * n - len(F)
        six = [None] if k == n else range(n)
        X = None
        for s in six:
            need = [(6 if v == s else 5) - g[v].bit_count() for v in range(n)]
            if min(need) < 0 or max(need) > 2:
                continue
            if sum(need) != k:
                continue
            used += 1
            X = X or [placement(F, n, rng) for _ in range(3)]
            slots = [v for v in range(n) for _ in range(need[v])]
            for sizes in ([(2, 2, 2, 2)] if k == 8 else [(3, 2, 2, 2), (2, 2, 2, 2, 1)]):
                nor = [[rng.randrange(P) for _ in range(3)] for _ in sizes]
                for parts in attachments(slots, sizes):
                    # equal sizes are interchangeable, so sorted parts of the same length need no more
                    parts = sorted(parts, key=len, reverse=True)
                    cases += 1
                    for x, M in X:
                        if len(M) == k and rank([[sum(c * m[3 * v + t] for t, c in enumerate(nj)) % P for m in M]
                                                 for nj, p in zip(nor, parts) for v in p]) == k:
                            break
                    else:
                        zero += 1
                        full = 0
                        for x, M in X:          # pins in general position
                            y = [[rng.randrange(P) for _ in range(3)] for _ in parts]
                            full |= len(M) == k and rank([[sum((x[v][t] - q[t]) * m[3 * v + t] for t in range(3)) % P
                                                           for m in M] for q, p in zip(y, parts) for v in p]) == k
                        dep += not full
                        if full:
                            bad += 1
                            print('DIFFER', F, parts)
    print(f'n = {n}, part {a.part}: {len(Gs)} graphs, {used} with pin degrees that fit, {cases} frameworks; '
          f'{cases - zero} independent at the plane, {dep} dependent also with general pins, {bad} where the two differ')


if __name__ == '__main__':
    main()
