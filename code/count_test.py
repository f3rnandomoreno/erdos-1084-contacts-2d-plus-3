#!/usr/bin/env python3
"""Exact test of the counting lemma (paper, Lemma 6) on real point sets: random subsets of the root lattices D_5..D_8, E_8.

Lattices are scaled so that minimal squared distance is 2, so N = (|p-q|^2-2)/2 is an integer.  A pair p, q with
|p-q|^2 = 4 has N = 1 and is a connected set with largest eigenvalue 1, so it can play the role of C in the lemma; its
centre is the midpoint.  With integer N, a component of largest eigenvalue <= 1 is a point or a single edge with N = 1.
Everything is checked in integers.  Usage: count_test.py SETS SEED
"""
import sys, random
from itertools import combinations, product
sets, seed = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed)
def lattice(d, e8):       # doubled coordinates, points of norm <= 4 (doubled: 16)
    L = []
    for par in ((0, 1) if e8 else (0,)):
        r = [x for x in range(-4, 5) if x % 2 == par]
        def go(p, n):
            if len(p) == d:
                if sum(p) % 4 == 0: L.append(tuple(p))
                return
            for x in r:
                if n+x*x <= 16: go(p+[x], n+x*x)
        go([], 0)
    return L
def d2(p, q): return sum((x-y)**2 for x, y in zip(p, q))       # 4 x (true squared distance); minimum 8, edge N=1 at 16
def comps(V, adj):
    V = set(V); out = []
    while V:
        s = [V.pop()]; c = set(s)
        while s:
            for y in adj[s.pop()] & V: V.discard(y); c.add(y); s.append(y)
        out.append(c)
    return out
tested = tight = wrong = 0
for name, d, e8 in [("D5", 5, False), ("D6", 6, False), ("D7", 7, False), ("D8", 8, False), ("E8", 8, True)]:
    L = lattice(d, e8); near = [p for p in L if sum(x*x for x in p) <= 8]; nt = 0
    for _ in range(sets):
        n = rnd.randint(d+3, 2*d+5); pool = near if rnd.random() < .5 and len(near) >= n else L
        P = rnd.sample(pool, n)
        if rnd.random() < .7:                                   # improve: a few greedy exchanges towards more contacts
            for _ in range(12):
                k = min(range(n), key=lambda i: sum(d2(P[i], q) == 8 for q in P)); q = rnd.choice(pool)
                if q not in P and sum(d2(q, x) == 8 for x in P) >= sum(d2(P[k], x) == 8 for x in P): P[k] = q
        D = [[d2(p, q) for q in P] for p in P]
        adj = [{j for j in range(n) if D[i][j] > 8} for i in range(n)]
        is_super = lambda c: len(c) > 2 or (len(c) == 2 and D[min(c)][max(c)] > 16)
        cs = comps(range(n), adj); sup = [c for c in cs if is_super(c)]
        assert len(sup) <= 1, "two super components"
        if not sup: continue
        S = sup[0]; w = n-len(S); t = sum(map(len, adj))//2
        assert all(len(c) == 1 for c in cs if c is not S), "a critical component next to a super one"
        for p, q in combinations(sorted(S), 2):
            if D[p][q] != 16: continue
            mid = [x+y for x, y in zip(P[p], P[q])]             # 4 x midpoint in true coordinates = doubled sum
            r = [sum((2*x-m)**2 for x, m in zip(z, mid)) for z in P]   # 16 x |z-c|^2; value 16 means |z-c|^2 = 1 = (1/2)*2
            assert min(r) >= 16
            Z = [k for k in range(n) if r[k] == 16]; out = [k for k in range(n) if r[k] != 16]; i = len(out)
            zc = comps(Z, [a & set(Z) for a in adj]); assert not any(is_super(c) for c in zc)
            crit = [c for c in zc if len(c) == 2]; a = len(crit)
            assert set(range(n))-S <= set(Z) and all(c <= S for c in crit) and a >= max(1, n-d-i) and i >= n-2*d+w
            assert all(adj[x] & c for x in out for c in crit)
            low = (i-1)*a+(n-i-w)+max(0, i+w-d-1); assert t >= low
            tested += 1; nt += 1; tight += t == low; wrong += t < low+a
    print(f"{name}: {nt} pairs (P, C) tested")
print(f"all assertions of the counting lemma hold in {tested} cases; equality in {tight}")
print(f"control: the stronger (false) bound with i in place of i-1 is violated in {wrong} cases")
assert tested and tight and wrong
