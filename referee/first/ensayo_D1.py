# Ensayo de D1 (anidamiento), D2 y del lema 5 (bloque central) con matrices que cumplen las hipotesis REALES de N:
# simetrica, diagonal 0, entradas >= 0, e I-N semidefinida positiva sobre 1^perp (equivale, por Schoenberg, a |p-q|^2 = 1+N_pq
# para puntos de algun R^k). Se elige un grafo conexo con pesos al azar y se escala para que el maximo de N sobre 1^perp sea <= 1.
import numpy as np, sys, time, random
from collections import Counter
rng=np.random.default_rng(int(sys.argv[1])); random.seed(int(sys.argv[1])); LIM=float(sys.argv[2]); TOL=1e-7
class Empate(Exception): pass
def comps(A,V):
    V=set(V); out=[]
    while V:
        s=V.pop(); c={s}; st=[s]
        while st:
            x=st.pop()
            for y in A[x]:
                if y in V: V.remove(y); c.add(y); st.append(y)
        out.append(frozenset(c))
    return out
def tau(N,C):
    if len(C)==1: return 0.0
    i=sorted(C); return float(np.linalg.eigvalsh(N[np.ix_(i,i)])[-1])
def supers(N,A,V):
    r=[]
    for C in comps(A,V):
        t=tau(N,C)
        if abs(t-1)<TOL: raise Empate
        if t>1: r.append(C)
    return r
def bloques(A,S):
    # bloques de H[S] por fuerza bruta: x~y si ninguna v los separa; un bloque es una clase maximal de aristas
    S=set(S); idx={}; low={}; st=[]; out=[]; t=[0]
    def dfs(u,p):
        idx[u]=low[u]=t[0]; t[0]+=1
        for w in A[u]:
            if w not in S or w==p: continue
            if w not in idx:
                st.append((u,w)); dfs(w,u); low[u]=min(low[u],low[w])
                if low[w]>=idx[u]:
                    B=set()
                    while True:
                        e=st.pop(); B|=set(e)
                        if e==(u,w): break
                    out.append(frozenset(B))
            elif idx[w]<idx[u]: st.append((u,w)); low[u]=min(low[u],idx[w])
    dfs(next(iter(S)),None); return out
def sin_exito(N,A,V,S):
    """None si hay exito; si no, dict v -> componente super de V\\v"""
    D={}
    for v in S:
        s=supers(N,A,V-{v})
        if len(s)>1: raise AssertionError('dos super')
        if not s: return None
        D[v]=s[0]
    return D
def centrales(N,A,S,D):
    bl=bloques(A,S); cnt=Counter(x for b in bl for x in b)
    return [b for b in bl if all(b-{v}<=D[v] for v in b if cnt[v]>1)],cnt,bl
def beta(A,B): return sum(1 for x in B for y in A[x] if y in B)//2-len(B)+1
def pega(E,n,k,tipo):
    r=random.randrange(n)
    if tipo=='hoja': E.add((r,n)); return n+1
    if tipo=='camino': E.add((r,n)); E.add((n,n+1)); return n+2
    m=random.randint(2,4); vs=[r]+list(range(n,n+m))
    for a,b in zip(vs,vs[1:]+vs[:1]): E.add((min(a,b),max(a,b)))
    if tipo=='denso':
        for i in range(len(vs)):
            for j in range(i): 
                if random.random()<.7: E.add((min(vs[i],vs[j]),max(vs[i],vs[j])))
    return n+m
def grafo():
    f=random.random(); E=set()
    if f<.35:                                     # nucleo denso
        n=random.randint(3,6)
        for i in range(1,n): E.add((random.randrange(i),i))
        for i in range(n):
            for j in range(i):
                if random.random()<.75: E.add((j,i))
    elif f<.55: E.add((0,1)); n=2                  # arista central
    elif f<.75:                                    # ciclo central
        n=random.randint(3,6); E|={(i,i+1) for i in range(n-1)}|{(0,n-1)}
    else:                                          # grafo ralo cualquiera
        n=random.randint(4,8)
        for i in range(1,n): E.add((random.randrange(i),i))
        for _ in range(random.randint(0,n)):
            a,b=sorted(random.sample(range(n),2)); E.add((a,b))
    while n<13 and random.random()<.75: n=pega(E,n,0,random.choice(['hoja','hoja','camino','ciclo','denso']))
    return n,E
K=Counter(); t0=time.time()
while time.time()-t0<LIM:
    n,E=grafo(); N=np.zeros((n,n)); sg=random.choice([.1,.5,1,2])
    for a,b in E: N[a,b]=N[b,a]=np.exp(sg*rng.normal())
    if random.random()<.4:                        # refuerza una parte
        z=random.sample(range(n),random.randint(2,min(n,5)))
        for a in z:
            for b in z: N[a,b]*=random.choice([2,4,8])
        N=(N+N.T)/2
    r_=N.mean(axis=1); m=np.linalg.eigvalsh(N-r_[:,None]-r_[None,:]+r_.mean())[-1]   # autovalor maximo de QNQ, sin matmul
    assert np.isfinite(m)
    if m>1e-9: N*=random.choice([1,1,.999,.95,.8])/m
    else: N*=10
    A=[[int(y) for y in np.nonzero(N[x])[0]] for x in range(n)]
    V=frozenset(range(n)); K['matrices']+=1
    try:
        s=supers(N,A,V)
        if not s: K['sin super']+=1; continue
        S=s[0]; D=sin_exito(N,A,V,S)
        if D is None: K['exito inmediato']+=1; continue
        paso_de={V:0}
        pend=[(V,S,D)]
        while pend:
            V1,S1,D1=pend.pop(); c,cnt,bl=centrales(N,A,S1,D1); K['estados sin exito']+=1
            if len(c)!=1: print('BLOQUE CENTRAL NO UNICO/INEXISTENTE',len(c),N.tolist()); K['FALLO unicidad']+=1; continue
            B=c[0]; b=beta(A,B); K['central: '+('arista' if len(B)==2 else 'ciclo' if b==1 else 'otro')+(' (S=B)' if B==S1 else '')]+=1
            for v in B:
                V2=V1-{v}; S2=supers(N,A,V2)[0]; D2=sin_exito(N,A,V2,S2)
                if D2 is None: continue
                c2,_,_=centrales(N,A,S2,D2); K['pares (B,v) con B"']+=1
                if cnt[v]>1: K['  v de corte en S\'']+=1
                if len(S2)==2: K['  S" es una arista']+=1
                if len(c2)!=1: K['FALLO unicidad']+=1
                if paso_de[V1]>0: K['  en un paso posterior al primero']+=1
                for B2 in c2:
                    if not B2<=B-{v}: K['FALLO D1']+=1; print('FALLO D1',N.tolist(),sorted(B),v,sorted(B2))
                    if B2<B-{v}: K['  B" estrictamente menor que B\\v']+=1
                    if beta(A,B2)>max(0,b-sum(1 for y in A[v] if y in B)+1): K['FALLO D2']+=1
                    if len(B2)==2: K['  B" arista']+=1
                if random.random()<.3: paso_de[V2]=paso_de[V1]+1; pend.append((V2,S2,D2))
    except Empate: K['empates descartados']+=1
for k,v in sorted(K.items()): print(k,v)
