#!/usr/bin/env python3
"""A search for a counterexample with one flat body, by structure (`notes/LiftRank.md` §2.1).

A framework is built from pieces that are known for special behaviour in 3-space: complete bipartite graphs K_{a,b} (K_{4,6}, K_{5,5},
K_{4,5}, K_{3,6}, K_{4,4}), bananas (K_5 less an edge), octahedra, and K_4. The pieces share joints at random and may use the
pins as vertices. Their bars, in random order, are added while they are independent with pins in general position; then random bars
at the joints with the fewest bars, until there are 3n (a try that does not get there is dropped). So every case is independent in space with 3n bars. Then the rank at general pins of one plane is computed.
Counted too: the cases that pass the reduction of §2.1 (five bars or more at every free joint, four pins with two or more).

  python3 notes/scripts/lifts/pieces.py --cases 2000 --seed 1 --free 8 14 --pins 4 6
  python3 notes/scripts/lifts/pieces.py --control     (the rank of K_{4,6} alone, its small side in general position and coplanar)
"""
import argparse
import random

P = 2**31 - 1


class Span:
    def __init__(self):
        self.rows = []                                # (pivot, row), each row monic at its pivot

    def add(self, r):
        for j, t in self.rows:
            if c := r[j]:
                r = [(a - c * b) % P for a, b in zip(r, t)]
        j = next((j for j, a in enumerate(r) if a), None)
        if j is None:
            return False
        inv = pow(r[j], P - 2, P)
        self.rows.append((j, [a * inv % P for a in r]))
        return True


def bar(u, v, x, n):
    row = [0] * (3 * n)
    for c in range(3):
        d = (x[u][c] - x[v][c]) % P
        if u < n:
            row[3 * u + c] = d
        if v < n:
            row[3 * v + c] = -d % P
    return row


def piece(rng, n, m):
    kind = rng.choice(['46', '46', '55', '45', '36', '44', 'banana', 'octa', 'K4'])
    size = {'46': 10, '55': 10, '45': 9, '36': 9, '44': 8, 'banana': 5, 'octa': 6, 'K4': 4}[kind]
    k = rng.choice([0, 1, 2, 2, 3, 4])                 # pins in the piece
    k = min(k, m, size)
    if size - k > n:
        return []
    free, pins = rng.sample(range(n), size - k), [n + p for p in rng.sample(range(m), k)]
    if kind.isdigit():
        vs = pins + free if rng.random() < .5 else rng.sample(pins + free, size)   # the pins on the small side, or anywhere
        a = int(kind[0])
        return [(u, v) for u in vs[:a] for v in vs[a:]]
    vs = rng.sample(pins + free, size)
    drop = {'banana': {(0, 1)}, 'octa': {(0, 1), (2, 3), (4, 5)}, 'K4': set()}[kind]
    return [(vs[i], vs[j]) for i in range(size) for j in range(i + 1, size) if (i, j) not in drop]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cases', type=int, default=2000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--free', type=int, nargs=2, default=[8, 14])
    ap.add_argument('--pins', type=int, nargs=2, default=[4, 6])
    ap.add_argument('--control', action='store_true')
    a = ap.parse_args()
    rng = random.Random(a.seed)
    if a.control:
        x = [[rng.randrange(P) for _ in range(3)] for _ in range(10)]
        for name in ('in general position', 'coplanar'):
            S = Span()
            print('K_{4,6}, small side', name, '- rank', sum(S.add(bar(u, v, x, 10)) for u in range(4) for v in range(4, 10)))
            x = [[*p[:2], 0] for p in x[:4]] + x[4:]
        return
    bad = reduced = done = 0
    for _ in range(a.cases):
        n, m = rng.randint(*a.free), rng.randint(*a.pins)
        x = [[rng.randrange(P) for _ in range(3)] for _ in range(n + m)]
        flat = x[:n] + [[*p[:2], 0] for p in x[n:]]
        bars, S, seen = [], Span(), set()

        def put(u, v):
            e = (min(u, v), max(u, v))
            if e[0] >= n or e in seen:
                return
            seen.add(e)
            if S.add(bar(*e, x, n)):
                bars.append(e)
        for _ in range(rng.randint(1, 4)):
            es = piece(rng, n, m)
            rng.shuffle(es)
            for e in es:
                put(*e)
        # then random bars at the joints and pins with the fewest bars, about k of them to pins
        k = rng.randint(8, max(8, n))
        for step in range(40 * n):
            if len(bars) == 3 * n:
                break
            deg = [0] * (n + m)
            for u, v in bars:
                deg[u] += 1
                deg[v] += 1
            low = sorted(range(n), key=lambda v: deg[v] + (1 + step / 10 / n) * rng.random())
            if sum(deg[n:]) < k and rng.random() < .6:
                put(low[0], min(range(n, n + m), key=lambda p: deg[p] + rng.random()))
            else:
                put(low[0], low[rng.choice([1, 1, 2, 3])])
        if len(bars) < 3 * n:
            continue
        done += 1
        deg = [sum(v in e for e in bars) for v in range(n + m)]
        reduced += min(deg[:n]) >= 5 and sum(d >= 2 for d in deg[n:]) >= 4
        T = Span()
        r = sum(T.add(bar(*e, flat, n)) for e in bars)
        if r < 3 * n:
            bad += 1
            print('DIFFER', r, 'of', 3 * n, 'n =', n, 'pins', m, bars)
    print(f'{a.cases} tries, {done} cases independent in space with 3n bars; {reduced} pass the reduction; the ranks differ in {bad}')


if __name__ == '__main__':
    main()
