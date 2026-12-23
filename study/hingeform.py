#!/usr/bin/env python3
"""The formula for hinges (study/report.md, part 4), tested on random identified panel-hinge frameworks in 3-space.

The flat picture: a line, the zero set of an affine function l_w, for every hinge w, each on any number of panels. A lift gives
each panel b an affine function a_b, with a_b - a_b' a multiple of l_w for b, b' at w. V is the space of lifts.
  lift:    the hinge w is the line over l_w = 0 at height h_w = a_b, for any b at w;
  general: the hinge w is the line over l_w = 0 at the height of an arbitrary affine function h_w.
Left side: dimension of the motions in space, from screws S_b in K^6 with S_b - S_b' a multiple of the Pluecker vector of w.
Right side: 3 c + dim {z in V : the jumps mu_bw (l_w x h_w) have a potential}, c the number of components, where
z_b = z_w + mu_bw l_w at each panel b at w. It is computed from V and the cycles alone.
Also counted: how often the two ranks differ (never expected), and how often the flat picture has a smaller rank than the general.

  python3 study/hingeform.py --cases 300 --seed 1
"""
import argparse, random, sys
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/notes/scripts/lifts' if '/' in __file__ else '../notes/scripts/lifts')
from genlift import P, echelon, kernel, nullity, random_solution, wedge  # noqa: E402


def cross(x, y):
    return [(x[1] * y[2] - x[2] * y[1]) % P, (x[2] * y[0] - x[0] * y[2]) % P, (x[0] * y[1] - x[1] * y[0]) % P]


def case(rng):
    nb = rng.randrange(3, 10)
    inc = [[0, 1]]
    for b in range(2, nb):
        if rng.random() < .35:
            rng.choice(inc).append(b)
        else:
            inc.append([rng.randrange(b), b])
    for _ in range(rng.randint(1, max(1, nb - 1))):
        b, w = rng.randrange(nb), rng.choice(inc)
        if rng.random() < .3 and b not in w:
            w.append(b)
        else:
            inc.append(rng.sample(range(nb), 2))
    return nb, [sorted(w) for w in inc]


def jump_rows(vec, inc, nb, m):
    rows, k = [], m * nb
    for w, bs in enumerate(inc):
        for b in bs[1:]:
            rows += [{m * b + i: 1, m * bs[0] + i: -1, k: vec[w][i]} for i in range(m)]
            k += 1
    return rows, k


def line(l, h):
    """The Pluecker vector of the line over l = 0 at height h, from two of its points in K^4."""
    inv = pow(l[0], P - 2, P)
    pts = []
    for s in (0, 1):                                  # y = s, x from l[0] x + l[1] y + l[2] = 0
        x = -(l[1] * s + l[2]) * inv % P
        pts.append([x, s, (h[0] * x + h[1] * s + h[2]) % P, 1])
    return wedge(*pts)


def formula(l, h, inc, nb):
    rows, n = jump_rows(l, inc, nb, 3)
    V = kernel(rows, n)                               # (z_b ; - mu), with z_b + mu l_w = z_b0
    # potential: P_b - P_b0 = mu' (l_w x h_w), P_b in K^3. Unknown: coefficients of the basis of V, and P.
    eq, k = [], 3 * nb
    for w, bs in enumerate(inc):
        c = cross(l[w], h[w])
        for b in bs[1:]:
            for i in range(3):
                r = {len(V) + 3 * b + i: 1, len(V) + 3 * bs[0] + i: -1}
                r.update({j: v[k] * c[i] % P for j, v in enumerate(V)})
                eq.append(r)
            k += 1
    return nullity(eq, len(V) + 3 * nb)               # the pairs (z, P); P is unique up to 3 c dimensions


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cases', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    wrong = {'lift': 0, 'general': 0}
    differ = below = shared = 0
    for _ in range(a.cases):
        nb, inc = case(rng)
        shared += max(map(len, inc)) > 2
        r = lambda: [rng.randrange(1, P) for _ in range(3)]
        l = [r() for _ in inc]
        rows, n = jump_rows(l, inc, nb, 3)
        a_ = random_solution(rows, n, rng)
        H = {'lift': [a_[3 * bs[0]:3 * bs[0] + 3] for bs in inc], 'general': [r() for _ in inc], 'flat': [[0] * 3 for _ in inc]}
        dim = {t: nullity(*jump_rows([line(x, y) for x, y in zip(l, h)], inc, nb, 6)) for t, h in H.items()}
        for t in wrong:
            wrong[t] += dim[t] != formula(l, H[t], inc, nb)
        differ += dim['lift'] != dim['general']
        below += dim['flat'] > dim['general']
    print(f'{a.cases} cases, {shared} with a hinge on three or more panels, {below} where the flat picture has a smaller rank '
          f'than the general framework;\nthe formula is wrong at a lift in {wrong["lift"]}, at general heights in '
          f'{wrong["general"]}; the ranks of lift and general differ in {differ}')


if __name__ == '__main__':
    main()
