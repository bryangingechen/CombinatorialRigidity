#!/usr/bin/env python3
"""Four joints that every lift puts on one plane are rigid to each other in the general framework (study/report.md, part 3).

Random families of bodies with four or five joints, two bodies with at most two joints in common, no bars. For every four joints,
not all in one body, on which every lift of a random picture is affine, the script checks that the general framework keeps their
six distances. As a control it counts the four-sets that are not forced, and how many of those are rigid.

  python3 study/forced.py --cases 150 --seed 1
"""
import argparse, random, sys
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/notes/scripts/lifts' if '/' in __file__ else '../notes/scripts/lifts')
from genlift import P, body_rows, kernel, lift_rows  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cases', type=int, default=150)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    forced = broken = other = other_rigid = fams = flexible = 0
    for _ in range(a.cases):
        n = rng.randrange(7, 11)
        bodies = []
        for _ in range(60):
            b = sorted(rng.sample(range(n), rng.choice([4, 4, 5])))
            if all(len(set(b) & set(c)) <= 2 for c in bodies):
                bodies.append(b)
            if len(bodies) == rng.randrange(3, 8):
                break
        r = lambda: rng.randrange(P)
        xy = [(r(), r()) for _ in range(n)]
        V = [x[:n] for x in kernel(lift_rows(xy, bodies, n), n + 3 * len(bodies))]
        p = [(r(), r(), r()) for _ in range(n)]
        M = kernel(*body_rows(p, [], bodies, n))
        keeps = lambda s: all(sum((p[u][i] - p[v][i]) * (m[3 * u + i] - m[3 * v + i]) for i in range(3)) % P == 0
                              for u, v in combinations(s, 2) for m in M)
        here = 0
        for s in combinations(range(n), 4):
            if any(set(s) <= set(b) for b in bodies):
                continue
            # the affine dependence of the four picture points
            d = kernel([{i: xy[v][0] for i, v in enumerate(s)}, {i: xy[v][1] for i, v in enumerate(s)},
                        {i: 1 for i in range(4)}], 4)[0]
            if all(sum(d[i] * z[v] for i, v in enumerate(s)) % P == 0 for z in V):
                here += 1
                broken += not keeps(s)
            else:
                other += 1
                other_rigid += keeps(s)
        forced += here
        fams += here > 0
        flexible += here > 0 and len(M) > 6
    print(f'{a.cases} families, {fams} with forced four-sets ({flexible} of these flexible in space); {forced} forced four-sets, '
          f'{broken} of them not rigid in space;\n{other} four-sets not forced, {other_rigid} of them rigid in space')


if __name__ == '__main__':
    main()
