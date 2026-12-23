#!/usr/bin/env python3
"""Upper bound (paper, Sections 6-7): the finite check for 10 <= d <= 21, in integers.

T(d,w): number of steps of  c -> c - 1 - ceil(2c/b),  b -> b - 1,  from c = 2d+w-1, b = 2d+3-w while c >= 1.
G(d,w,i) = (i-1)(d+3-i) + (2d+3-i-w) + max(0, i+w-d-1).
Needed for every 0 <= w <= 2d/3:   T <= d-2,  and  G >= 4d+3 for 3+w <= i <= T+1, except (w,i) = (0,3).
Usage: bounds.py            table for 10 <= d <= 21, then the same check for 22 <= d <= 400 (redundant: proved by hand)
       bounds.py --example  the numbers of the worked example d = 15
       bounds.py --controls negative controls
"""
import sys
def steps(d, w, j=3):
    M = (j+1)*d+j-1                                   # assumed upper bound for the number of noncontacts
    c, b = M-(2*d+j-w), 2*d+j-w; L = [(c, b)]          # c = beta-1 <= t(P)-|S|
    while c >= 1: c -= 1-(-2*c//b); b -= 1; L.append((c, b))
    return L
def T(d, w, j=3): return len(steps(d, w, j))-1
def G(d, w, i, extra=True, j=3): return (i-1)*(d+j-i)+2*d+j-i-w+(max(0, i+w-d-1) if extra else 0)
def check(d, extra=True, target=None, exempt=True, j=3):
    """list of failures, largest T-(d-2), smallest slack G-target"""
    target = (j+1)*d+j if target is None else target; bad = []; slack = None; mt = -d
    for w in range(2*d//3+1):
        t = T(d, w, j); mt = max(mt, t-(d+j-5))
        if t > d+j-5: bad.append(("process may get stuck", w, t))
        for i in range(j+w, t+2):
            if exempt and (w, i) == (0, j): continue
            s = G(d, w, i, extra, j)-target; slack = s if slack is None else min(slack, s)
            if s < 0: bad.append(("count", w, i))
    return bad, mt, slack
if __name__ == "__main__":
    a = sys.argv[1] if len(sys.argv) > 1 else ""
    if a == "--example":
        d = 15; print("d=15: 33 points, 528 pairs; claim: at least 62 = 4d+2 noncontacts; assume at most 62")
        for w in range(0, 11):
            L = steps(d, w); t = len(L)-1; v = {i: G(d, w, i) for i in range(3+w, t+2)}
            print(f"w={w:2d} c: {' '.join(str(c) for c, _ in L)} | T={t} | G(i): {' '.join(f'{i}:{x}' for i, x in v.items())}")
    elif a == "--controls":
        for name, res in [("d=9", check(9)[0]), ("d=8", check(8)[0]),
                          ("d=10 without the term max(0,i+w-d-1)", check(10, extra=False)[0]),
                          ("d=13 without the term max(0,i+w-d-1)", check(13, extra=False)[0]),
                          ("d=15 with target 4d+4 and (w,i)=(0,3) not exempted", check(15, target=64, exempt=False)[0]),
                          ("d=15 with target 4d+3 and (w,i)=(0,3) not exempted", check(15, exempt=False)[0]),
                          ("d=200, four extra points (n=2d+4)", check(200, j=4)[0])]:
            if not res: print("CONTROL FAILED (no failure found):", name); sys.exit(1)
            print("fails as expected:", name, "--", res[:3], "..." if len(res) > 3 else "")
    else:
        for d in range(10, 22):
            bad, mt, sl = check(d); assert not bad, (d, bad)
            print(f"d={d} w=0..{2*d//3} max T={mt+d-2} (allowed {d-2})  min G-(4d+3) = {sl}")
        for d in range(22, 401):
            bad, mt, sl = check(d); assert not bad, (d, bad)
            for w in range(2*d//3+1): assert 10*T(d, w) <= 8*d+2*w+5
        print("10 <= d <= 21: no failures.  22 <= d <= 400: no failures, and T <= 0.8d+0.2w+0.5 throughout.")
