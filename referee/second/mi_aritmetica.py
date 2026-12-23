# Verificador propio (escrito antes de abrir code/bounds.py). Solo enteros.
import sys
def ceil(a,b): return -((-a)//b)
def rec(c,b):
    seq=[(c,b)]
    while c>=1:
        assert b>=2
        c,b=c-1-ceil(2*c,b),b-1
        seq.append((c,b))
    return seq
def T(d,w): return len(rec(2*d+w-1,2*d+3-w))-1
def G(d,w,i,mx=True): return (i-1)*(d+3-i)+(2*d+3-i-w)+(max(0,i+w-d-1) if mx else 0)
def check(d,mx=True):
    Ts=[];ms=[];bad=[]
    for w in range(0,2*d//3+1):
        t=T(d,w);Ts.append(t)
        if t>d-2: bad.append(('T',w,t))
        for i in range(3+w,t+2):
            if (w,i)==(0,3): continue
            g=G(d,w,i,mx)-(4*d+3); ms.append(g)
            if g<0: bad.append(('G',w,i,g))
    return max(Ts),(min(ms) if ms else None),bad
if __name__=="__main__":
    for d in range(3,30):
        a,b,bad=check(d); a2,b2,bad2=check(d,False)
        print(d,"maxT",a,"d-2",d-2,"minG-(4d+3)",b,"bad",bad,"| sin max: min",b2,"nbad",len(bad2))
    # lema T: cota (8d+2w+5)/10 ; b_s>=2 ; c_s>=-1
    for d in range(3,1500 if len(sys.argv)<2 else int(sys.argv[1])):
        for w in ({0,1,2,d//3,d//2,2*d//3} if d>200 else range(0,2*d//3+1)):
            s=rec(2*d+w-1,2*d+3-w)
            assert 10*(len(s)-1)<=8*d+2*w+5,(d,w)
            assert min(c for c,_ in s)>=-1
            if d-w>=8: assert len(s)-1<=d-2
    print("lema T ok")
    # condiciones a mano d>=22
    for d in range(22,401):
        assert check(d)[2]==[]
    print("d=22..400 ok")
    # pasos para 2d+j : umbral de no contactos (j+1)d + ... ; c0=(j-1)d, b0=2d
    for j in range(1,8):
        d=100000
        print(j,(len(rec((j-1)*d,2*d))-1)/d,2*(j-1)/(j+2))
