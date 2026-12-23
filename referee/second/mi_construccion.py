# Construccion propia con decimal a 80 digitos; contacto si | |p-q|^2-1 |<1e-60, admisible si >= 1-1e-60, y se informa el hueco
from decimal import Decimal as D, getcontext
import math,sys
getcontext().prec=80
r2=D(2).sqrt(); EPS=D(10)**-60
def is_exc(d): 
    r=math.isqrt(d+1); return r*r==d+1 and r%2==1
def build(d):
    z0=D(0); X=[]
    for l in range(d):
        for s in (1,-1):
            v=[z0]*d; v[l]=D(s)/r2; X.append(v)
    c=(1+D(d+1).sqrt())/(r2*d)
    if is_exc(d):
        m2=((math.isqrt(d+1)-1)//2)**2
        ex=[]
        for k in range(3):
            v=[c]*d
            for t in range(k*m2,(k+1)*m2): v[t]=-c
            ex.append(v)
        return X,ex
    hs=(D(d+1).sqrt()-1)**2/2; h=int(hs)
    y=[c]*d; y2=[c]*d
    for t in range(1,1+h): y[t]=-c
    for t in range(1+h,1+2*h): y2[t]=-c
    A=D(d-1)
    def a(u): return (r2+(2-4*A*(u*u-D(1)/2)).sqrt())/(2*A)
    def F(u): return (u-c)**2+(d-1-h)*(a(u)-c)**2+h*(a(u)+c)**2-1
    lo,hi=-c,c
    assert F(lo)>0 and F(hi)<0,(d,F(lo),F(hi))
    for _ in range(300):
        m=(lo+hi)/2
        if F(m)>0: lo=m
        else: hi=m
    u=(lo+hi)/2
    return X,[[u]+[a(u)]*(d-1),y,y2]
def count(P):
    con=0;gap=None;mn=None
    for i in range(len(P)):
        for j in range(i):
            e=sum((x-y)**2 for x,y in zip(P[i],P[j]))-1
            if abs(e)<EPS: con+=1
            else:
                if e<0: return ('INADMISIBLE',float(e))
                gap=e if gap is None or e<gap else gap
    return con,float(gap)
if __name__=="__main__":
    ds=[5,6,7,8,9,10,11,12,13,14,15,16,20,24,25,30,48,80]
    for d in ds:
        X,E=build(d); P=X+E
        r=count(P); f=2*d*d+d+(3 if is_exc(d) else 1)
        print(d,len(P),r,"formula",f,"OK" if r[0]==f else "FALLA",flush=True)
    # controles: mover un punto debe dar otra cuenta
    X,E=build(10); E[0][0]+=D(10)**-30; print("control u movido",count(X+E)[0],"!=",211)
    X,E=build(10); E[1][3]=-E[1][3]; print("control signo cambiado",count(X+E))
    try: build(4); print("control d=4 no falla")
    except AssertionError as e: print("control d=4 falla como debe",e)
