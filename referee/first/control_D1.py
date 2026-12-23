# Controles del ensayo: (a) las matrices son finitas y cumplen I-N >= 0 sobre 1^perp (comprobado sin BLAS matmul);
# (b) control negativo: si en D1 se parte de un bloque NO central de S', el anidamiento debe fallar a menudo;
# (c) control negativo: con N >= 0 que incumple la hipotesis (escala x3), deben aparecer dos componentes super.
import sys, io, contextlib, warnings, random, time
warnings.filterwarnings('ignore')
src=open('ensayo_D1.py').read().split("K=Counter(); t0=time.time()")[0]
sys.argv=['x','7','1']; exec(src)
K=Counter(); t0=time.time(); peor=-9
def gen(esc):
    n,E=grafo(); N=np.zeros((n,n)); sg=random.choice([.1,.5,1,2])
    for a,b in E: N[a,b]=N[b,a]=np.exp(sg*rng.normal())
    r=N.mean(axis=1); QNQ=N-r[:,None]-r[None,:]+r.mean()      # Q N Q sin matmul
    m=np.linalg.eigvalsh(QNQ)[-1]
    if m<=1e-9: N*=10; K['m<=0']+=1; return n,N,None
    N*=esc/m; r=N.mean(axis=1); QNQ=N-r[:,None]-r[None,:]+r.mean()
    return n,N,np.linalg.eigvalsh(QNQ)[-1]
while time.time()-t0<40:
    esc=3 if random.random()<.3 else 1
    n,N,m=gen(esc); assert np.isfinite(N).all() and (N>=0).all() and (N==N.T).all()
    if esc==1 and m is not None: peor=max(peor,m); K['validas']+=1
    A=[[int(y) for y in np.nonzero(N[x])[0]] for x in range(n)]; V=frozenset(range(n))
    try:
        if esc==3:
            K['(c) matrices x3']+=1
            if len(supers(N,A,V))>1 or any(len(supers(N,A,V-{v}))>1 for v in V): K['(c) con dos super']+=1
            continue
        s=supers(N,A,V)
        if not s: continue
        S=s[0]; D=sin_exito(N,A,V,S)
        if D is None: continue
        c,cnt,bl=centrales(N,A,S,D); assert len(c)==1
        for B in bl:
            if B in c: continue
            for v in B:
                V2=V-{v}; S2=supers(N,A,V2)[0]; D2=sin_exito(N,A,V2,S2)
                if D2 is None: continue
                K['(b) pares con B no central']+=1
                if any(not b2<=B-{v} for b2 in centrales(N,A,S2,D2)[0]): K['(b) anidamiento falla']+=1
    except Empate: pass
print('mayor autovalor de N sobre 1^perp en las matrices usadas:',peor)
for k,v in sorted(K.items()): print(k,v)
