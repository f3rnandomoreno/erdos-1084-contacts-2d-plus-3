# Dos configuraciones no congruentes de 6 puntos en R^3 con 12 contactos: octaedro y tres tetraedros pegados.
from fractions import Fraction as F
s=[(F(0),F(0),F(0)),(F(1),F(1),F(0)),(F(1),F(0),F(1)),(F(0),F(1),F(1))] # tetraedro, arista^2 = 2
def refl(p,a,b,c): # reflejo de p en el plano abc (equilatero): 2/3(a+b+c)-p
    return tuple(F(2,3)*(x+y+z)-w for x,y,z,w in zip(a,b,c,p))
d2=lambda p,q:sum((a-b)**2 for a,b in zip(p,q))
def rep(n,P):
    v=sorted(d2(p,q) for i,p in enumerate(P) for q in P[:i]);print(n,"min",v[0],"contactos",v.count(2),"otras",[str(x) for x in v if x!=2])
e5=refl(s[0],s[1],s[2],s[3]);e6=refl(s[1],s[2],s[3],e5)
rep("politetraedro",s+[e5,e6])
rep("octaedro",[tuple(F(t) if i==j else F(0) for j in range(3)) for i in range(3) for t in(1,-1)])
