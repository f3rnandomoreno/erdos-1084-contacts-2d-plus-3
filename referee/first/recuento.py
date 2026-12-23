# Comprobacion entera de C, D3, D4 y E de the draft (n = 2d+3). Escrita antes de abrir the author script.
# Uso: python3 recuento.py dmin dmax
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def T(c,b):
    """Maximo numero de pasos (beta) desde beta(B)-1 <= c, |B| <= b. Se maximiza sobre TODO sucesor permitido c' <= c-caida, b' <= b-1
    y sobre todo estado menor (no se supone monotonia). Un bloque con beta >= 2 tiene b >= 4 y e_B <= b(b-1)/2."""
    if c<=0 or b<4: return 0
    r=max(T(c-1,b),T(c,b-1))
    if c+b<=b*(b-1)//2:                       # e_B = beta+b-1 = c+b
        g=-(-2*(c+b)//b)                      # grado maximo >= techo(2e_B/b)
        r=max(r,1+T(c-(g-1),b-1))
    return r
def simple(c,b):                              # iteracion directa, sin usar e_B <= C(b,2)
    s=0
    while c>0: c-=1+-(-2*c//b); b-=1; s+=1
    return s
def wok(d,w):                                 # desigualdad exacta de C
    if w==0: return True
    D=d-w+1; W=w+1
    return D>=1 and (W<=D or (2*D+W)*(W-D)<=2*D*(W-1))
def g(d,w,i): return (i-1)*(d+3-i)+2*d+3-i-w
def caso(d,w):
    Tm=T(2*d+w-1,2*d+3-w); Ts=simple(2*d+w-1,2*d+3-w)
    atasco = Tm>=d-1                          # D4: atascarse exige s >= d-1
    malos=[i for i in range(3+w,Tm+2) if g(d,w,i)<=4*d+2 and not (w==0 and i==3)]
    return Tm,Ts,atasco,malos
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for d in range(lo,hi+1):
        ws=[w for w in range(d+1) if wok(d,w)]
        assert max(ws)<=2*d//3
        f=[]; mx=0; dif=0
        for w in range(2*d//3+1):
            Tm,Ts,at,mal=caso(d,w); mx=max(mx,Tm-(d-2)); dif=max(dif,Ts-Tm)
            assert 10*Tm<=8*d+2*w+5
            if at or mal: f.append((w,Tm,'atasco' if at else '',mal,'w excluido por C exacto' if w not in ws else ''))
        print(d,'wmax exacto',max(ws),'2d/3',2*d//3,'max T-(d-2) =',mx,'simple-T',dif,'OK' if not f else f)
