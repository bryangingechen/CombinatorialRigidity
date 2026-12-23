#!/usr/bin/env python3
"""One flat body (`notes/LiftRank.md` §3, question 0): the rank of a framework pinned at points of one plane, against
the rank with the pins in general position.

The body is the ground, its joints are the pins, and every other joint is free. A random graph has `n` free joints, `m >= 4`
pins, zero to two pins at each free joint (three pins fix it), and about `3n` bars. The rank is computed modulo
the prime 2^31 - 1 at random positions, so a rank that is too small at random positions has probability about 10^-8.
A case where the ranks differ is printed with its graph.

    python3 notes/scripts/lifts/onebody.py --cases 20000 --seed 1

With `--five`, only graphs in which every free joint has at least five bars, with 3n bars in all, so that a smallest
example with different ranks is among them (`notes/LiftRank.md` §3, question 0): k >= 6 bars go to pins, at least two to
each pin and at most two at each joint, and the number of bars at the free joints is 6n - k.

    python3 notes/scripts/lifts/onebody.py --five --cases 4000 --seed 1 --free 8 18 --pins 4 7
"""
import argparse
import random

P = 2**31 - 1


def rank(A):
    """The rank modulo P of the rows A, which are changed."""
    r = 0
    for j in range(len(A[0]) if A else 0):
        k = next((i for i in range(r, len(A)) if A[i][j]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        inv = pow(A[r][j], P - 2, P)
        top = A[r] = [a * inv % P for a in A[r]]
        for i in range(r + 1, len(A)):
            if t := A[i][j]:
                A[i] = [(a - t * b) % P for a, b in zip(A[i], top)]
        r += 1
    return r


def matrix(n, bars, pins, x, y):
    A = []
    for u, v in bars:
        row = [0] * (3 * n)
        for c in range(3):
            row[3 * u + c] = (x[u][c] - x[v][c]) % P
            row[3 * v + c] = (x[v][c] - x[u][c]) % P
        A.append(row)
    for u, p in pins:
        row = [0] * (3 * n)
        for c in range(3):
            row[3 * u + c] = (x[u][c] - y[p][c]) % P
        A.append(row)
    return A


def graph(rng, n, m):
    """Bars between free joints, and bars to pins, with every free joint in at least three bars where that is possible."""
    pins = [(v, p) for v in range(n) for p in rng.sample(range(m), rng.choice([0, 1, 1, 2, 2]))]
    pairs = [(u, v) for u in range(n) for v in range(u)]
    rng.shuffle(pairs)
    want = max(0, min(len(pairs), 3 * n - len(pins) + rng.choice([-1, 0, 0, 0, 1])))
    deg = [sum(1 for u, _ in pins if u == v) for v in range(n)]
    bars = []
    for u, v in sorted(pairs, key=lambda e: min(deg[e[0]], deg[e[1]])):
        if len(bars) < want and (deg[u] < 3 or deg[v] < 3):
            bars.append((u, v)); deg[u] += 1; deg[v] += 1
    rest = [e for e in pairs if e not in set(bars)]
    return bars + rest[:want - len(bars)], pins


def graph_five(rng, n, m):
    """A simple graph with 3n bars, at least five at every free joint, or None if the random choice fails."""
    k = rng.randint(max(6, 2 * m), n)
    slots = [p for p in range(m) for _ in range(2)] + [rng.randrange(m) for _ in range(k - 2 * m)]
    joints = rng.sample([v for v in range(n) for _ in range(2)], k)
    pins = list(zip(joints, slots))
    if len(set(pins)) < k:
        return None
    # the bars at v number 6 less one at k places, or 5 at more joints and more than 6 at some
    deg = [6] * n
    for v in rng.sample(range(n), k):
        deg[v] -= 1
    for _ in range(rng.choice([0, 0, 1, 2])):
        u, v = rng.randrange(n), rng.randrange(n)
        if deg[u] == 6 and u != v:
            deg[u] -= 1; deg[v] += 1
    left = deg[:]
    for v, _ in pins:
        left[v] -= 1
    if min(deg) < 5 or min(left) < 0 or sum(left) % 2:
        return None
    bars = set()
    while any(left):
        # the joint with the most bars left takes partners at random, weighted towards those with many left
        v = max(range(n), key=lambda u: (left[u], rng.random()))
        new = [u for u in range(n) if left[u] and u != v and (min(u, v), max(u, v)) not in bars]
        if len(new) < left[v]:
            return None
        for u in sorted(new, key=lambda u: -left[u] - 2.5 * rng.random())[:left[v]]:
            bars.add((min(u, v), max(u, v))); left[u] -= 1
        left[v] = 0
    return sorted(bars), pins


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cases', type=int, default=20000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--free', type=int, nargs=2, default=[4, 11])
    ap.add_argument('--pins', type=int, nargs=2, default=[4, 7])
    ap.add_argument('--five', action='store_true')
    a = ap.parse_args()
    rng = random.Random(a.seed)
    full = used = bad = 0
    for _ in range(a.cases):
        G = None
        while G is None:
            n, m = rng.randint(*a.free), rng.randint(*a.pins)
            if a.five and n < max(6, 2 * m):
                continue
            G = (graph_five if a.five else graph)(rng, n, m)
        bars, pins = G
        if a.five:
            deg = [sum(v in e for e in bars) + sum(u == v for u, _ in pins) for v in range(n)]
            assert min(deg) >= 5 and len(bars) + len(pins) == 3 * n and len(set(bars)) == len(bars)
        x, y = ([[rng.randrange(1, P) for _ in range(3)] for _ in range(k)] for k in (n, m))
        flat = [[*p[:2], 0] for p in y]
        rg, rf = rank(matrix(n, bars, pins, x, y)), rank(matrix(n, bars, pins, x, flat))
        used += len({p for _, p in pins}) >= 4
        full += rg == 3 * n
        if rg != rf:
            bad += 1
            if bad <= 5:
                print(f'DIFFER general {rg} flat {rf} of {3 * n}: n={n} bars={bars} pins={pins}')
    print(f'{a.cases} cases, {used} with at least four pins in use, {full} of full rank 3n in general position, '
          f'{bad} where the ranks differ')


if __name__ == '__main__':
    main()
