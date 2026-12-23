# Construccion A de the draft con aritmetica de intervalos racionales (Fraction + isqrt, redondeo hacia fuera). Sin flotantes.
# Para cada par de los 2d+3 puntos se encierra |p-q|^2-1. Contacto = par que A afirma que vale 0 (identidad algebraica); se exige que su
# intervalo contenga 0 y que el de TODOS los demas pares sea estrictamente positivo.
from fractions import Fraction as F
from math import isqrt
import sys
Q=10**70
def rd(lo,hi): return (F((lo.numerator*Q)//lo.denominator,Q), F(-((-hi.numerator*Q)//hi.denominator),Q))
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a,s.b=(F(a),F(a if b is None else b))
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(*rd(min(p),max(p)))
    __rmul__=__mul__
    def inv(s): assert s.a>0 or s.b<0; return I(*rd(1/s.b,1/s.a))
    def sq(s): 
        p=[s.a*s.a,s.b*s.b]; return I(*rd(F(0) if s.a<=0<=s.b else min(p),max(p)))
    def sqrt(s):
        assert s.a>=0; f=lambda x,up:F(isqrt((x.numerator*Q*Q)//x.denominator)+up,Q); return I(f(s.a,0),f(s.b,1))
R2=I(2).sqrt()
def prueba(d):
    r=I(d+1).sqrt(); c=(r+1)*(R2*d).inv(); m=next((m for m in range(1,d) if 4*m*(m+1)==d),None)
    v=R2.inv(); O=I(0)
    X=[[(v if s>0 else -v) if k==l else O for k in range(d)] for l in range(d) for s in (1,-1)]
    et=[('X',l,s) for l in range(d) for s in (1,-1)]
    def z(men): return [(-c if k in men else c) for k in range(d)]
    if m:
        t=m*m; A=[set(range(j*t,(j+1)*t)) for j in range(3)]; ex=[z(S) for S in A]; sg=[[-1 if k in S else 1 for k in range(d)] for S in A]
        ee=[('z',j) for j in range(3)]; info='m=%d'%m
    else:
        hs=((r-1).sq())*F(1,2); h=int(hs.a); assert h==int(hs.b) and h>=1 and hs.a>h and 2*h<=d-1
        def a_(u): return (R2+(I(2)-4*(d-1)*(u.sq()-F(1,2))).sqrt())*F(1,2*(d-1))
        def G(u): a=a_(u); return (u-c).sq()+(d-1-h)*(a-c).sq()+h*(a+c).sq()-1
        lo,hi=-c.a,c.a                                  # G(lo)>0>G(hi), probado con intervalos
        assert G(I(lo)).a>0 and G(I(hi)).b<0
        for _ in range(170):
            mid=(lo+hi)/2; mid=F((mid.numerator*Q)//mid.denominator,Q); g=G(I(mid))
            if g.a>0: lo=mid
            elif g.b<0: hi=mid
            else: break
        u=I(lo,hi); a=a_(u); A=[set(range(1,1+h)),set(range(1+h,1+2*h))]
        ex=[z(A[0]),z(A[1]),[u]+[a]*(d-1)]; sg=[[-1 if k in S else 1 for k in range(d)] for S in A]
        ee=[('z',0),('z',1),('x',)]; info='h=%d h*=%.4f u=%.6f a(u)=%.6f'%(h,float(hs.a),float(u.a),float(a.a))
    P=X+ex; E=et+ee; con=0; mn=None
    def afirma(p,q):
        if p[0]=='X' and q[0]=='X': return p[1]!=q[1]
        if p[0]=='X' and q[0]=='z': return sg[q[1]][p[1]]==p[2]
        if p[0]=='X' and q[0]=='x': return p[1]>=1 and p[2]==1
        if p[0]=='z' and q[0]=='x': return True
        return bool(m)                                  # z con z
    for i in range(len(P)):
        for j in range(i):
            t=I(-1)
            for x,y in zip(P[i],P[j]):
                if x is y: t=t+(x-y).sq() if x.a!=x.b else t
                else: t=t+(x-y).sq()
            if afirma(E[j],E[i]): assert t.a<=0<=t.b and t.b-t.a<F(1,10**25),(d,E[j],E[i],float(t.a),float(t.b)); con+=1
            else:
                assert t.a>0,(d,E[j],E[i],float(t.a)); mn=t.a if mn is None else min(mn,t.a)
    esp=2*d*d+d+(3 if m else 1); assert con==esp
    return con,esp,info,float(mn)
if __name__=="__main__":
    for d in map(int,sys.argv[1:]): print('d=%d contactos=%d formula=%d %s | menor holgura de los demas pares %.6f'%((d,)+prueba(d)))
