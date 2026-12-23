#!/usr/bin/env python3
"""Lower bound (paper, Section 3): builds the 2d+3 points and certifies every pair, without floating point.

Coordinates are symbols: v = 1/sqrt2, c, a, u and their negatives.  For each pair, |p-q|^2 - 1 is computed
  (1) exactly, as a polynomial in r = sqrt2, c, a, u with rational coefficients (r^2 = 2), and
  (2) as an interval with rational end points, rounded outwards.
A CONTACT is accepted only if the polynomial is 0 or a constant multiple of one of the three relations
    R_c = d c^2 - r c - 1/2,   R_a = u^2 + (d-1) a^2 - r a - 1/2,   R_u = (u-c)^2 + (d-1-h)(a-c)^2 + h(a+c)^2 - 1,
which define c, a and u, or, for d = 4m(m+1), of R_h = 8 m^2 c^2 - 1 (a consequence of R_c, checked exactly).
A NONCONTACT is accepted only if the lower end of its interval is > 0.  The existence of u is certified by the
signs of R_u at u = -c and u = c.

Usage: construction.py DMIN DMAX      (negative controls: construction.py --controls)
"""
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

Q = 10**60
class Reject(Exception): pass

# ---- intervals with rational end points -------------------------------------------------------------------
def out(lo, hi): return (F(lo.numerator*Q//lo.denominator, Q), F(-(-hi.numerator*Q//hi.denominator), Q))
def iadd(x, y): return (x[0]+y[0], x[1]+y[1])
def imul(x, y):
    p = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]); return out(min(p), max(p))
def iscal(k, x): return (k*x[0], k*x[1]) if k >= 0 else (k*x[1], k*x[0])
def isqr(x):
    p = (x[0]*x[0], x[1]*x[1]); return out(F(0) if x[0] <= 0 <= x[1] else min(p), max(p))
def isqrt_(x):
    if x[0] < 0: raise Reject("square root of a possibly negative number")
    f = lambda t: isqrt(t.numerator*Q*Q//t.denominator)
    return (F(f(x[0]), Q), F(f(x[1])+1, Q))
def pt(k): return (F(k), F(k))

# ---- polynomials in (r, c, a, u), r^2 = 2; key = exponents, value = Fraction ------------------------------
def padd(p, q, k=1):
    s = Counter(p)
    for m, v in q.items(): s[m] += k*v
    return {m: v for m, v in s.items() if v}
def pmul(p, q):
    s = Counter()
    for (r1, *e1), v1 in p.items():
        for (r2, *e2), v2 in q.items():
            r = r1+r2; s[(r % 2, *(x+y for x, y in zip(e1, e2)))] += v1*v2*2**(r//2)
    return {m: v for m, v in s.items() if v}
ONE = {(0,0,0,0): F(1)}
SYM = {'v': {(1,0,0,0): F(1,2)}, 'c': {(0,1,0,0): F(1)}, 'a': {(0,0,1,0): F(1)}, 'u': {(0,0,0,1): F(1)}, '0': {}}
def poly(tok): return {m: -v for m, v in SYM[tok[1]].items()} if tok[0] == '-' else SYM[tok[1]]
def sq(p): return pmul(p, p)
def proportional(p, q):
    if set(p) != set(q): return False
    m = next(iter(q)); k = p[m]/q[m]; return all(p[x] == k*q[x] for x in q)

def build(d, h=None, overlap=0, shift=F(0)):
    """Returns (#contacts, #pairs, info).  h, overlap, shift are changed only by the negative controls."""
    m = next((m for m in range(1, d) if 4*m*(m+1) == d), None)
    r2 = isqrt_(pt(2)); rd = isqrt_(pt(d+1))
    c = imul(iadd(pt(1), rd), isqrt_(pt(F(1, 2*d*d))))                      # c = (1+sqrt(d+1))/(sqrt2 d)
    C, A, U = SYM['c'], SYM['a'], SYM['u']; R = {(1,0,0,0): F(1)}
    Rc = padd(padd({(0,2,0,0): F(d)}, pmul(R, C), -1), ONE, F(-1,2))
    X = [tuple(('+v' if s > 0 else '-v') if k == l else '+0' for k in range(d)) for l in range(d) for s in (1,-1)]
    z = lambda minus: tuple('-c' if k in minus else '+c' for k in range(d))
    val = {'v': iscal(F(1,2), r2), 'c': c, '0': pt(0)}
    if m:
        if (2*m+1)**2 != d+1: raise Reject("d+1 is not a square")
        # c = (2m+2)/(sqrt2 d) = 1/(2 sqrt2 m), so 8 m^2 c^2 = 1 exactly
        if F((2*m+2)**2, 2*d*d) != F(1, 8*m*m): raise Reject("c is not 1/(2 sqrt2 m)")
        rel = [Rc, padd({(0,2,0,0): F(8*m*m)}, ONE, -1)]
        t = m*m; pts = X + [z(range(j*t, (j+1)*t)) for j in range(3)]; info = f"m={m}"
    else:
        hs = iscal(F(1,2), isqr(iadd(rd, pt(-1))))                          # h* = (sqrt(d+1)-1)^2/2
        fl = int(hs[0])
        if h is None:
            h = fl
            if not (h >= 1 and h < hs[0] and hs[1] < h+1): raise Reject("floor of h* not certified")
        if 2*h-overlap > d-1: raise Reject("not enough coordinates")
        def a_of(u):                                                         # larger root of (d-1)a^2 - sqrt2 a + u^2 - 1/2
            disc = iadd(pt(2), iscal(-4*(d-1), iadd(isqr(u), pt(F(-1,2)))))
            return iscal(F(1, 2*(d-1)), iadd(r2, isqrt_(disc)))
        def Ru(u):
            a = a_of(u); mc = iscal(-1, c)
            return iadd(iadd(iadd(isqr(iadd(u, mc)), iscal(d-1-h, isqr(iadd(a, mc)))), iscal(h, isqr(iadd(a, c)))), pt(-1))
        lo, hi = -c[0], c[0]                                                 # |u| <= lower end of c, so |u| <= c
        if not (Ru(pt(lo))[0] > 0 and Ru(pt(hi))[1] < 0): raise Reject("no certified sign change of R_u on [-c, c]")
        for _ in range(170):
            mid = (lo+hi)/2; mid = F(mid.numerator*Q//mid.denominator, Q); g = Ru(pt(mid))
            if g[0] > 0: lo = mid
            elif g[1] < 0: hi = mid
            else: break
        u = (lo+shift, hi+shift); a = a_of(u); val['u'], val['a'] = u, a
        Ra = padd(padd(padd(sq(U), sq(A), d-1), pmul(R, A), -1), ONE, F(-1,2))
        RU = padd(padd(padd(sq(padd(U, C, -1)), sq(padd(A, C, -1)), d-1-h), sq(padd(A, C)), h), ONE, -1)
        rel = [Rc, Ra, RU]
        g = Ru(u)
        if not g[0] <= 0 <= g[1]: raise Reject("R_u(u) is not 0")
        pts = X + [z(range(1, 1+h)), z(range(1+h-overlap, 1+2*h-overlap)), ('+u',) + ('+a',)*(d-1)]
        info = f"h={h} h*={float(hs[0]):.4f} c={float(c[0]):.6f} u={float(u[0]):.6f} a={float(a[0]):.6f}"
    ival = lambda tok: iscal(-1, val[tok[1]]) if tok[0] == '-' else val[tok[1]]
    cache = {}; contacts = 0; slack = None
    for p, q in combinations(pts, 2):
        typ = Counter(tuple(sorted(x)) for x in zip(p, q) if x[0] != x[1]); key = frozenset(typ.items())
        if key not in cache:
            e = padd({}, ONE, -1); iv = pt(-1)
            for (s, t), k in typ.items():
                e = padd(e, sq(padd(poly(s), poly(t), -1)), k)
                iv = iadd(iv, iscal(k, isqr(iadd(ival(s), iscal(-1, ival(t))))))
            if not e or any(proportional(e, x) for x in rel): cache[key] = ('contact', None)
            elif iv[0] > 0: cache[key] = ('apart', iv[0])
            else: raise Reject("a pair is neither a certified contact nor certified to be at distance > 1")
        kind, s = cache[key]
        if kind == 'contact': contacts += 1
        else: slack = s if slack is None else min(slack, s)
    return contacts, len(pts)*(len(pts)-1)//2, info + f" | min of |p-q|^2-1 over noncontacts {float(slack):.4f}"

def formula(d): return 2*d*d+d+(3 if any(4*m*(m+1) == d for m in range(1, d)) else 1)

if __name__ == "__main__":
    if sys.argv[1] == "--controls":
        tests = [("h replaced by h+1 (d=40)", lambda: build(40, h=15)), ("h replaced by h-1 (d=40)", lambda: build(40, h=13)),
                 ("sign sets of y, y' overlapping, Hamming distance 2 (d=40)", lambda: build(40, overlap=13)),
                 ("u shifted by 10^-9 (d=40)", lambda: build(40, shift=F(1, 10**9))),
                 ("d=4, where floor(h*)=0", lambda: build(4))]
        for name, f in tests:
            try: r = f(); print("CONTROL FAILED (accepted):", name, r); sys.exit(1)
            except Reject as e: print("rejected as expected:", name, "--", e)
        sys.exit(0)
    lo, hi = map(int, sys.argv[1:3])
    for d in range(lo, hi+1):
        n, pairs, info = build(d); assert n == formula(d), (d, n, formula(d))
        print(f"d={d} points={2*d+3} contacts={n} noncontacts={pairs-n} {info}")
    print(f"all d in [{lo},{hi}]: contacts = 2d^2+d+1, or 2d^2+d+3 if d = 4m(m+1)")
