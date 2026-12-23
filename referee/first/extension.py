# Dos mejoras de la cuenta de the draft y los casos (d,w,i) que sobreviven.
#  E': los i puntos de P\Z y los w de W suman i+w puntos; en R^d hay a lo sumo d+1 puntos mutuamente a distancia 1, luego entre ellos hay
#      >= i+w-(d+1) no-contactos (en P\Z o en W; no hay entre S y W), que E no conto.
#  D4': arista => nu<=2 => s>=d ; ciclo (beta=1) => nu<=3 => s>=d-1.
import sys
def wok(d,w):
    if w==0: return True
    D=d-w+1; W=w+1
    return D>=1 and (W<=D or (2*D+W)*(W-D)<=2*D*(W-1))
def cs(d,w):                       # cota superior de beta(B_s)-1 tras s pasos (mayorante monotono en c y b)
    c,b=2*d+w-1,2*d+3-w; L=[c]
    while c>0: c-=1+-(-2*c//b); b-=1; L.append(c)
    return L
def sobreviven(d,extra=True):
    M=4*d+2; r=[]
    for w in range(d+1):
        if not wok(d,w): continue
        L=cs(d,w); T=len(L)-1
        at = any((c>=0 and s>=d-1) for s,c in enumerate(L)) or T>=d
        if at: r.append((w,'atasco',T))
        for i in range(3+w,min(T+1,d+1)+1):
            if w==0 and i==3: continue
            a=max(1,d+3-i); e=(i-1)*a+2*d+3-i-w+(max(0,i+w-d-1) if extra else 0)
            if e<=M: r.append((w,'i=%d'%i,'e>=%d'%e,'M=%d'%M))
    return r
if __name__=="__main__":
    for d in range(5,23): print(d,'sin E\':',len(sobreviven(d,False)),'| con E\':',sobreviven(d))
    print('fallos con E\' para 10<=d<=400:',[d for d in range(10,401) if sobreviven(d)])
