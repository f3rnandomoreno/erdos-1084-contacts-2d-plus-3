from mi_aritmetica import *
print([c for c,b in rec(29,33)],[T(15,w) for w in range(11)])
for w in range(11): print(w,[G(15,w,i) for i in range(3+w,T(15,w)+2)])
from fractions import Fraction as Fr
X=[[Fr(s) if k==l else Fr(0) for k in range(15)] for l in range(15) for s in (1,-1)]
x=[Fr(-1,23)]+[Fr(8,23)]*14
y=[Fr(v,3) for v in [1]+[-1]*4+[1]*10]; y2=[Fr(v,3) for v in [1]+[1]*4+[-1]*4+[1]*6]
P=X+[x,y,y2]
ds=[sum((a-b)**2 for a,b in zip(p,q)) for i,p in enumerate(P) for q in P[:i]]
print(len(P),min(ds),sum(v==2 for v in ds),sum(v>2 for v in ds))
