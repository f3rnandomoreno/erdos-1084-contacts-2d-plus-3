# Exacto: 11 puntos en R^4 con 37 contactos. W={(0,0,0,+-1/2)}; S={rho*v}, rho^2=3/4, v = 9 puntos de Tammes en S^2.
# Productos v.v' exactos: ecuador (cos 120k,sin,0); capas r=2/3, z=+-sqrt5/3, giradas 60 grados. cos(60 j) racional.
from fractions import Fraction as F
cos60=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
V=[(0,j,F(1)) for j in (0,2,4)]+[(s,j,F(2,3)) for s in (1,-1) for j in (1,3,5)] # (signo z, angulo/60, r)
dot=lambda a,b:a[2]*b[2]*cos60[(a[1]-b[1])%6]+a[0]*b[0]*F(5,9)
assert all(dot(v,v)==1 for v in V)
D=[F(3,2)*(1-dot(a,b)) for i,a in enumerate(V) for b in V[:i]]  # |s-s'|^2 = 2 rho^2 (1-v.v')
D+=[F(3,4)+F(1,4)]*18+[F(1)]
print("pares",len(D),"min",min(D),"contactos",D.count(1),"no contactos",sum(x>1 for x in D),"distancias^2",sorted(set(map(str,D))),"formula 2d^2+d+1 =",2*16+5)
