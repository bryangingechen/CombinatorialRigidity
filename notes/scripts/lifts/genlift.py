#!/usr/bin/env python3
"""Does a general lift of a general flat picture have the rank of the general framework?

Three families, each compared at random parameters over the field of P elements (exact arithmetic, stdlib only):

  ident D   identified body-hinge frameworks in dimension D = 2 or 3, a hinge on any number of bodies. The flat picture
            has general hinges in one hyperplane; a lift gives every body a panel through its lifted hinges
            (Tanigawa 2012, Problem 1; notes/IdeaBacklog.md, IDENT-PANEL).
  origami   face graphs of the sphere with blocks and holes, every block's boundary coplanar
            (Chen-Cruickshank-Kitson 2023, section 4.3; notes/Origami.md).
  planes    the same graphs, each joint on at most three blocks: a general plane for every block, and each joint general
            on the planes of its blocks. These placements can lie over special pictures, as a cube's does. Graphs
            in which three blocks have two joints in common are left out: their three planes must share a line, and
            general planes would put the two joints at one point.
  free      rigid flat bodies on any sets of joints, two bodies with at most two joints in common, and any bars:
            no planarity.

For each case three numbers: `flat`, the dimension of the motions of the flat picture; `lift`, of a general lift; `gen`,
of the framework with general hinges or joints. A case is counted only if flat > gen, as otherwise lift = gen is
automatic. The driver prints the number of cases counted, and of those with lift > gen, with the smallest.

A random point can only have more motions than a general one. So a case with lift = gen is wrong only if `gen` is too
large by accident, and a case with lift > gen only if `lift` is; each has probability about (degree)/P.

  python3 notes/scripts/lifts/genlift.py {ident2,ident3,origami,planes,free} --cases N --seed S [--control]

--control replaces the general lift by the flat picture itself, so that every counted case must be reported.

  python3 notes/scripts/lifts/genlift.py {origami,free} --formula --cases N --seed S

--formula checks the formula of notes/LiftRank.md on N cases, not only those with flat > gen. At a picture q and a lift a,

  motions(lift) = (motions of the picture in its plane) + dim {z in V : w(a, z) = 0 for every stress w in the plane},

where V is the space of lifts, the stresses are those of the bars and of all pairs of joints of a body, and w(a, z) is the
sum of w_uv (a_u - a_v)(z_u - z_v). The left side is computed from the bodies in space, the right side in the plane.

  python3 notes/scripts/lifts/genlift.py {origami,free} --formula --general --cases N --seed S

--general takes general heights a in place of a lift, so that the left side is `gen`. V stays the space of lifts.
"""
import argparse
import random
from collections import Counter
from itertools import combinations

P = 2147483629
FORMULA = GENERAL = False


def echelon(rows):
    """Reduced row echelon form of sparse rows {column: value}; returns {pivot: row}."""
    piv = {}
    for row in rows:
        r = {c: v % P for c, v in row.items() if v % P}
        for c in [c for c in r if c in piv]:
            f = r.get(c, 0)
            if f:
                for k, v in piv[c].items():
                    x = (r.get(k, 0) - f * v) % P
                    if x:
                        r[k] = x
                    else:
                        r.pop(k, None)
        if not r:
            continue
        c = min(r)
        inv = pow(r[c], P - 2, P)
        r = {k: v * inv % P for k, v in r.items()}
        for q in piv.values():
            f = q.get(c, 0)
            if f:
                for k, v in r.items():
                    x = (q.get(k, 0) - f * v) % P
                    if x:
                        q[k] = x
                    else:
                        q.pop(k, None)
        piv[c] = r
    return piv


def nullity(rows, n):
    return n - len(echelon(rows))


def random_solution(rows, n, rng):
    piv = echelon(rows)
    x = [0 if c in piv else rng.randrange(1, P) for c in range(n)]
    for c, r in piv.items():
        x[c] = -sum(v * x[k] for k, v in r.items() if k != c) % P
    return x


# --- identified body-hinge frameworks ---------------------------------------------------------------------------------

def wedge(a, b):
    n = len(a)
    return [(a[i] * b[j] - a[j] * b[i]) % P for i in range(n) for j in range(i + 1, n)]


def hinge_rows(vec, inc, nb, m):
    """S_b - S_b' is a multiple of vec[w] in K^m, for the bodies b, b' of the hinge w."""
    rows, k = [], m * nb
    for w, bs in enumerate(inc):
        for b in bs[1:]:
            for i in range(m):
                rows.append({m * b + i: 1, m * bs[0] + i: -1, k: vec[w][i]})
            k += 1
    return rows, k


def ident_case(d, rng):
    # connected: every new body is put on an old hinge, or on a new hinge with an old body; then some more incidences
    nb = rng.randrange(4, 13)
    inc = [[0, 1]]
    for b in range(2, nb):
        if rng.random() < 0.3:
            rng.choice(inc).append(b)
        else:
            inc.append([rng.randrange(b), b])
    # with e the sum of (bodies at the hinge) - 1, flat > gen needs e < 3(nb-1)/2 (d = 3), e < 2(nb-1) (d = 2)
    more = (nb - 2) // 2 if d == 3 else nb - 2
    for _ in range(rng.randint(1, more)):
        b, w = rng.randrange(nb), rng.choice(inc)
        if rng.random() < 0.3 and b not in w:
            w.append(b)
        else:
            inc.append(rng.sample(range(nb), 2))
    inc = [sorted(w) for w in inc]
    r = lambda: rng.randrange(1, P)
    dim = d * (d + 1) // 2
    lam = [[r() for _ in range(d)] for _ in inc]                      # the flat hinge is the kernel of lam[w] in K^d
    rows, n = hinge_rows(lam, inc, nb, d)
    a = random_solution(rows, n, rng)

    def line(w, lifted):
        ker = []
        for j in range(1, d):                                         # e_j - (lam_j / lam_0) e_0
            x = [0] * d
            x[j], x[0] = 1, -lam[w][j] * pow(lam[w][0], P - 2, P) % P
            b = inc[w][0]
            ker.append(x + [sum(x[i] * a[d * b + i] for i in range(d)) % P if lifted else 0])
        return ker[0] if d == 2 else wedge(*ker)

    def motions(vec):
        return nullity(*hinge_rows(vec, inc, nb, dim))
    gen = motions([[r() for _ in range(3)] if d == 2 else wedge([r() for _ in range(4)], [r() for _ in range(4)])
                   for _ in inc])
    flat = motions([line(w, False) for w in range(len(inc))])
    return flat, (motions([line(w, True) for w in range(len(inc))]) if flat > gen else gen), gen, dim, \
        ("a hinge on 3+ bodies" if max(map(len, inc)) > 2 else "all hinges on 2 bodies"), (nb, inc)


# --- joints, bars and rigid flat bodies in 3-space ---------------------------------------------------------------------

def body_rows(p, bars, bodies, n):
    rows = [{**{3 * u + i: p[u][i] - p[v][i] for i in range(3)}, **{3 * v + i: p[v][i] - p[u][i] for i in range(3)}}
            for u, v in bars]
    for k, b in enumerate(bodies):
        w = 3 * n + 6 * k                                             # velocity of a joint = omega x p + t
        for v in b:
            x, y, z = p[v]
            rows += [{3 * v: 1, w + 1: -z, w + 2: y, w + 3: -1}, {3 * v + 1: 1, w: z, w + 2: -x, w + 4: -1},
                     {3 * v + 2: 1, w: -y, w + 1: x, w + 5: -1}]
    return rows, 3 * n + 6 * len(bodies)


def lift_rows(xy, bodies, n):
    return [{v: 1, n + 3 * k: -xy[v][0], n + 3 * k + 1: -xy[v][1], n + 3 * k + 2: -1}
            for k, b in enumerate(bodies) for v in b]


def body_case(n, bars, bodies, kind, rng, planes=False):
    if any(len(set(a) & set(b)) > 2 for i, a in enumerate(bodies) for b in bodies[:i]):
        return None
    r = lambda: rng.randrange(1, P)
    xy = [(r(), r()) for _ in range(n)]
    z = random_solution(lift_rows(xy, bodies, n), n + 3 * len(bodies), rng)
    motions = lambda p: nullity(*body_rows(p, bars, bodies, n))
    if FORMULA:
        z = [r() for _ in range(n)] if GENERAL else z
        return motions([(*xy[v], z[v]) for v in range(n)]), by_formula(xy, z, bars, bodies, n), len(bodies)
    gen = motions([(r(), r(), r()) for _ in range(n)])
    flat = motions([(*q, 0) for q in xy])
    p = [(*xy[v], z[v]) for v in range(n)]
    if planes:
        eq = [{i: r() for i in range(4)} for _ in bodies]
        at = [[e for e, b in zip(eq, bodies) if v in b] for v in range(n)]
        if max(map(len, at)) > 3 or any(len(set(a) & set(b) & set(c)) > 1 for a, b, c in combinations(bodies, 3)):
            return None
        p = []
        for e in at:
            q = random_solution(e, 4, rng)
            p.append(tuple(q[i] * pow(q[3], P - 2, P) % P for i in range(3)))
    lift = motions(p) if flat > gen else gen
    return flat, lift, gen, 6, kind, (n, sorted(bars), bodies)


def kernel(rows, n):
    piv, basis = echelon(rows), []
    for f in range(n):
        if f not in piv:
            x = [0] * n
            x[f] = 1
            for c, r in piv.items():
                x[c] = -r.get(f, 0) % P
            basis.append(x)
    return basis


def by_formula(xy, a, bars, bodies, n):
    pairs = sorted({tuple(sorted(e)) for e in bars} | {tuple(sorted(e)) for b in bodies for e in combinations(b, 2)})
    eq = [{} for _ in range(2 * n)]
    for k, (u, v) in enumerate(pairs):
        for i in range(2):
            x = xy[u][i] - xy[v][i]
            eq[2 * u + i][k], eq[2 * v + i][k] = x, -x
    stresses = kernel(eq, len(pairs))
    lifts = [x[:n] for x in kernel(lift_rows(xy, bodies, n), n + 3 * len(bodies))]
    pairing = [{j: sum(w[k] * (a[u] - a[v]) * (z[u] - z[v]) for k, (u, v) in enumerate(pairs)) for j, z in enumerate(lifts)}
               for w in stresses]
    return 2 * n - (len(pairs) - len(stresses)) + nullity(pairing, len(lifts))


def triangulation(n, rng):
    faces = [(0, 1, 2), (0, 2, 1)]
    for v in range(3, n):
        a, b, c = faces.pop(rng.randrange(len(faces)))
        faces += [(a, b, v), (b, c, v), (c, a, v)]
    for _ in range(5 * n):                                            # edge flips
        at = {(f[i], f[(i + 1) % 3]): f for f in faces for i in range(3)}
        a, b = rng.choice(list(at))
        f, g = at[a, b], at[b, a]
        c, d = (next(x for x in h if x not in (a, b)) for h in (f, g))
        if c != d and (c, d) not in at and (d, c) not in at:
            faces.remove(f)
            faces.remove(g)
            faces += [(a, d, c), (d, b, c)]
    return faces


def origami_case(rng, planes=False):
    n = rng.randrange(6, 13)
    faces = triangulation(n, rng)
    for _ in range(rng.randrange(1, 2 * n)):                          # delete an edge between two faces
        at = {(f[i], f[(i + 1) % len(f)]): f for f in faces for i in range(len(f))}
        a, b = rng.choice(list(at))
        f, g = at[a, b], at[b, a]
        if f is g or len(set(f) & set(g)) != 2:
            continue
        i, j = f.index(b), g.index(a)
        faces.remove(f)
        faces.remove(g)
        faces.append(f[i:] + f[:i] + (g[j:] + g[:j])[1:-1])
    big = [f for f in faces if len(f) > 3]
    rng.shuffle(big)
    h = rng.choice([1, 1, rng.randrange(len(big) + 1)]) if big else 0
    holes, blocks = big[:h], big[h:]
    if not blocks:
        return None
    bars = {(min(f[i], f[i - 1]), max(f[i], f[i - 1])) for f in faces for i in range(len(f))}
    kind = ("1 hole" if len(holes) == 1 else f"{'no hole' if not holes else '2+ holes'}") + \
        (", 1 block" if len(blocks) == 1 else ", 2+ blocks")
    return body_case(n, bars, blocks, kind, rng, planes)


def free_case(rng):
    n = rng.randrange(6, 13)
    bodies = [tuple(sorted(rng.sample(range(n), rng.choice([4, 4, 5, 6])))) for _ in range(rng.randrange(1, 6))]
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    bars = rng.sample(pairs, rng.randrange(0, min(len(pairs), 3 * n - 6) + 1))
    return body_case(n, bars, bodies, "1 body" if len(bodies) == 1 else "2+ bodies", rng)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("family", choices=["ident2", "ident3", "origami", "planes", "free"])
    ap.add_argument("--cases", type=int, default=300, help="cases with flat > gen")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--formula", action="store_true")
    ap.add_argument("--general", action="store_true", help="with --formula: general heights in place of a lift")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    make = {"ident2": lambda: ident_case(2, rng), "ident3": lambda: ident_case(3, rng),
            "origami": lambda: origami_case(rng), "planes": lambda: origami_case(rng, True),
            "free": lambda: free_case(rng)}[a.family]
    if a.formula:
        global FORMULA, GENERAL
        FORMULA, GENERAL, wrong, left = True, a.general, 0, a.cases
        while left:
            c = make()
            if c:
                left, wrong = left - 1, wrong + (c[0] != c[1])
        return print(f"{a.family}: the formula on {a.cases} cases{', general heights' if a.general else ''}; disagreements {wrong}")
    seen, bad, tried = Counter(), [], 0
    while sum(seen.values()) < a.cases:
        c = make()
        if c is None:
            continue
        tried += 1
        flat, lift, gen, triv, kind, what = c
        if flat <= gen:
            continue
        lift = flat if a.control else lift
        seen[kind, "rigid" if gen == triv else "flexible"] += 1
        if lift > gen:
            bad.append((flat, lift, gen, kind, what))
    print(f"{a.family}: {a.cases} cases with flat > gen, of {tried} tried; lift > gen in {len(bad)}")
    for (kind, r), k in sorted(seen.items()):
        print(f"  {kind}, {r}: {k}")
    for b in sorted(bad, key=lambda b: len(str(b[4])))[:3]:
        print("  LIFT > GEN: flat %d, lift %d, gen %d; %s; %s" % b)


if __name__ == "__main__":
    main()
