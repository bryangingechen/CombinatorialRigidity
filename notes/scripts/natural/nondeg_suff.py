#!/usr/bin/env python3
"""The two conditions for a nondegenerate pencil realization are sufficient: a check of the proof.

The proof is notes/PencilNondeg.md, section 2. For each multigraph G without loops that satisfies

    (A)  |N_{>=3}[v]| <= 3 at every body v, and
    (B)  no triangle contains two bodies of degree at least three,

this can check, in exact arithmetic,

    cert   the proof's choice of a basis index for each body of degree >= 3 and for the points, at every
           edge (section 2.2) and at every body of degree <= 2 with two neighbours (2.3): the points it
           gives, by the parametrization, are independent;
    real   that random integer parameters give a nondegenerate realization over Q, checked from the
           definition (def:pencil-nondegenerate), as in nondeg.py;
    d4     that a random lift of it satisfies the definition in dimension four (def:pencil-d-nondegenerate);
    conv   that at graphs with (A) and without (B) no draw succeeds.

No rank is computed, and nothing is run over a finite field. A graph where 20 draws all fail is printed.

Usage (repo root; geng and multig are nauty's; with (A) a graph has at most 2n edges, see nondeg.py):
  for n in 1 2 3 4 5 6 7 8 9; do geng -q $n 0:$((2*n)); done \\
      | python3 notes/scripts/natural/nondeg_suff.py g6 cert real
  for i in 0 1 2 3; do geng -q 10 0:20 $i/4 | python3 notes/scripts/natural/nondeg_suff.py g6 cert real & done; wait
      (ten bodies in four parts that run at once; add up the four lines)
  for n in 2 3 4 5 6; do geng -q $n 0:$((2*n)) | multig -m3 -T -q; done \\
      | python3 notes/scripts/natural/nondeg_suff.py mg cert real
  for n in 2 3 4 5 6 7 8; do geng -q $n 0:$((2*n)); done \\
      | python3 notes/scripts/natural/nondeg_suff.py g6 real d4
  for n in 3 4 5 6 7; do geng -q $n 0:$((2*n)); done | python3 notes/scripts/natural/nondeg_suff.py g6 conv
  python3 notes/scripts/natural/nondeg_suff.py random 20000
"""
import os
import random
import sys
from fractions import Fraction as Q
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nondeg import cross, independent, dot, parse_g6

SEED = 20261222


class G:
    def __init__(s,n,mult):   # mult: dict (i,j)->m, i<j
        s.n=n; s.nb=[set() for _ in range(n)]; s.deg=[0]*n; s.mult=mult
        for (i,j),m in mult.items():
            s.nb[i].add(j); s.nb[j].add(i); s.deg[i]+=m; s.deg[j]+=m
        s.hub=[d>=3 for d in s.deg]
        s.A=[sorted(w for w in s.nb[v]|{v} if s.hub[w]) for v in range(n)]
        s.N=[sorted(s.nb[v]|{v}) for v in range(n)]
    def cond(s):
        if any(len(a)>3 for a in s.A): return False
        for (i,j) in s.mult:
            if s.hub[i] and s.hub[j] and s.nb[i]&s.nb[j]: return False
        return True
    def loose(s):  # connected?, bridge/deg1/deg0 present
        def conn(cut=None):
            seen={0}; st=[0]
            while st:
                u=st.pop()
                for w in s.nb[u]:
                    if w not in seen and (min(u,w),max(u,w))!=cut: seen.add(w); st.append(w)
            return len(seen)==s.n
        c=conn(); return c, c and all(s.mult[e]>1 or conn(e) for e in s.mult)
E4=[[int(i==j) for j in range(4)] for i in range(4)]
def idx_edge(g,u,v):
    """hub -> basis index, point index at u,v ; the proof's assignment for (i)"""
    U=sorted(set(g.A[u])|set(g.A[v])); assert len(U)<=4
    f={w:i for i,w in enumerate(U)}
    return f,[u,v]
def idx_three(g,v):
    a,b=[w for w in g.N[v] if w!=v]
    if g.hub[b] and not g.hub[a]: a,b=b,a
    f={}
    if g.hub[a] and g.hub[b]:
        f[a],f[b]=0,1
        assert b not in g.A[a] and a not in g.A[b]
        ea=[w for w in g.A[a] if w!=a]; eb=[w for w in g.A[b] if w!=b]
        for w,c in zip(ea,(2,3)): f[w]=c
        rest=[w for w in eb if w not in f]; used={f[w] for w in eb if w in f}
        for w,c in zip(rest,[c for c in (2,3) if c not in used]): f[w]=c
        want={a:1,b:0,v:2}
    elif g.hub[a]:
        f[a]=0
        for w,c in zip([w for w in g.A[a] if w!=a],(2,3)): f[w]=c
        assert len(g.A[b])<=1
        for w in g.A[b]: f.setdefault(w,0)
        used={f[w] for w in g.A[b]}
        pb=[c for c in (2,3) if c not in used][0]
        want={a:1,b:pb,v:5-pb}
    else:
        for w in g.A[a]+g.A[b]: f[w]=0
        assert len(g.A[a])<=1 and len(g.A[b])<=1 and not g.A[v]
        want={a:1,b:2,v:3}
    return f,want
def pt(A,f,want):
    I=[f[w] for w in A]; assert len(set(I))==len(I) and want not in I
    ys=[E4[i] for i in I]+[E4[c] for c in range(4) if c!=want and c not in I]
    return cross(ys)
def certificate(g):
    k=0
    for u,v in g.mult:
        f,_=idx_edge(g,u,v)
        ok=[(i,j) for i in range(4) for j in range(4) if i!=j and i not in [f[w] for w in g.A[u]] and j not in [f[w] for w in g.A[v]]]
        i,j=ok[0]; assert independent([pt(g.A[u],f,i),pt(g.A[v],f,j)]); k+=1
    for v in range(g.n):
        if not g.hub[v] and len(g.N[v])==3:
            f,want=idx_three(g,v)
            assert independent([pt(g.A[w],f,want[w]) for w in g.N[v]]); k+=1
    return k
def draw(g,rng,R=50):
    rv=lambda:[rng.randint(-R,R) for _ in range(4)]
    m=[rv() for _ in range(g.n)]
    meet=lambda ys: cross((ys+[rv(),rv(),rv()])[:3])
    p=[meet([m[w] for w in g.A[v]]) for v in range(g.n)]
    n=[m[v] if g.hub[v] else meet([p[w] for w in g.N[v]]) for v in range(g.n)]
    return p,n
def nondeg(g,p,n):
    return (all(map(any,p)) and all(map(any,n))
      and not any(dot(p[w],n[v]) for v in range(g.n) for w in g.N[v])
      and all(independent([p[u],p[v]]) for u,v in g.mult)
      and all(independent([n[w] for w in g.A[v]]) for v in range(g.n))
      and all(independent([p[w] for w in g.N[v]]) for v in range(g.n) if not g.hub[v]))
def realize(g,rng,T=20):
    for _ in range(T):
        p,n=draw(g,rng)
        if nondeg(g,p,n): return p,n
def rank(M):
    M=[[Q(x) for x in r] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        i=next((i for i in range(r,len(M)) if M[i][c]),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]; iv=1/M[r][c]; M[r]=[x*iv for x in M[r]]
        for k in range(len(M)):
            if k!=r and M[k][c]:
                t=M[k][c]; M[k]=[x-t*y for x,y in zip(M[k],M[r])]
        r+=1
    return r,M
def null(M,n):
    r,R=rank(M); piv=[next(j for j in range(n) if R[i][j]) for i in range(r)]
    out=[]
    for f in range(n):
        if f not in piv:
            x=[Q(0)]*n; x[f]=Q(1)
            for i,c in enumerate(piv): x[c]=-R[i][f]
            out.append(x)
    return out
def dim4(g,p,nv,rng):
    """a random lift; the definition of nondegenerate in dimension 4, on it. Returns (ok, nonzero nontrivial?)"""
    n=g.n; rows=[]
    for v in range(n):
        for w in g.N[v]:
            r=[0]*(5*n); r[w]=1
            for i in range(4): r[n+4*v+i]=-p[w][i]
            rows.append(r)
    B=null(rows,5*n); c=[rng.randint(-9,9) for _ in B]
    x=[sum(a*b[i] for a,b in zip(c,B)) for i in range(5*n)]
    b=[[*map(Q,p[v]),x[v]] for v in range(n)]
    Pl=[]
    for v in range(n):
        psi=x[n+4*v:n+4*v+4]
        Pl.append([y+[sum(s*t for s,t in zip(psi,y))] for y in null([nv[v]],4)])
    perp=[null(P,5) for P in Pl]
    ok=all(rank(P)[0]==3 for P in Pl)
    ok&=all(rank(Pl[v]+[b[w]])[0]==3 for v in range(n) for w in g.N[v])
    ok&=all(rank([b[u],b[v]])[0]==2 for u,v in g.mult)
    ok&=all(rank([b[w] for w in g.N[v]])[0]==len(g.N[v]) for v in range(n) if not g.hub[v])
    for v in range(n):
        for k in (2,3):
            for T in combinations(g.A[v],k):
                ok&= 5-rank(sum((perp[w] for w in T),[]))[0] <= 4-k
    return ok, rank(b)[0]==5
def read(mode):
    for line in sys.stdin:
        if mode=='g6':
            n,nb=parse_g6(line); yield G(n,{(i,j):1 for i in range(n) for j in nb[i] if i<j})
        else:
            t=list(map(int,line.split())); n,ne=t[:2]
            yield G(n,{(min(a,b),max(a,b)):m for a,b,m in zip(t[2::3],t[3::3],t[4::3])})
def table(mode,what):
    rng=random.Random(SEED); T={}
    for g in read(mode):
        r=T.setdefault(g.n,dict(read=0,cond=0,conn_bridge=0,disconn=0,twoec=0,nonsimple=0,cert=0,real=0,d4=0,d4full=0,fail=0,conv_real=0)); r['read']+=1
        if not g.cond():
            if 'conv' in what and all(len(a)<=3 for a in g.A): r['conv_real']+= realize(g,rng,5) is not None
            continue
        r['cond']+=1; c,t=g.loose() if g.n else (1,1)
        r['twoec']+=t; r['conn_bridge']+= c and not t; r['disconn']+= not c
        r['nonsimple']+= any(m>1 for m in g.mult.values())
        if 'cert' in what: certificate(g); r['cert']+=1
        if 'real' in what:
            z=realize(g,rng)
            if z: r['real']+=1
            else: r['fail']+=1; print('FAIL',g.n,g.mult)
            if z and 'd4' in what:
                ok,full=dim4(g,*z,rng); r['d4']+=ok; r['d4full']+=ok and full
    for n in sorted(T): print(n,T[n],flush=True)
def random_multigraphs(count):
    """`count` random multigraphs on 2 to 14 bodies, multiplicity at most 3, edges added while (A), (B) hold."""
    rng=random.Random(SEED); nonsimple=fail=0
    for _ in range(count):
        n=rng.randint(2,14); m={}; pairs=list(combinations(range(n),2)); rng.shuffle(pairs); k=rng.randint(0,2*n)
        for e in pairs:
            if len(m)>=k: break
            m[e]=rng.choice([1,1,1,2,3])
            if not G(n,m).cond(): del m[e]
        g=G(n,m); assert g.cond(); certificate(g); nonsimple+=any(x>1 for x in m.values())
        if realize(g,rng) is None: fail+=1; print('FAIL',g.n,g.mult)
    print(count,{'nonsimple':nonsimple,'cert':count,'real':count-fail,'fail':fail})
if __name__=='__main__':
    if sys.argv[1]=='random': random_multigraphs(int(sys.argv[2]))
    else: table(sys.argv[1],sys.argv[2:])
