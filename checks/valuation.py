"""Exact tests for Valuation-Subspace.tex. Pure Python 3."""
from fractions import Fraction as F
from collections import Counter
import itertools as it
import random,json
from pathlib import Path
rng=random.Random(6862153)
S=Counter()

def weight(a):
    s=0; mx=None
    for j,d in enumerate(sorted(a)):
        mx=max(mx,d-j) if j else d
        s+=d-mx
    return s

def partitions(n):
    if n==0:
        yield []
        return
    for p in partitions(n-1):
        for i in range(len(p)):
            yield p[:i]+[p[i]+[n-1]]+p[i+1:]
        yield p+[[n-1]]

def weights():
    for n in range(2,8):
        parts=list(partitions(n))
        for a in it.combinations_with_replacement(range(8),n):
            if a[0]:continue
            e=weight(a)
            assert e>=min(n-1,sum(a))
            for j in range(n):
                b=list(a)
                b[j]+=1
                assert sum(b)-weight(b)>=sum(a)-e
                S['G_monotone']+=1
            cache={J:weight([a[j] for j in J]) for k in range(1,n+1) for J in it.combinations(range(n),k)}
            for p in parts:
                assert sum(cache[tuple(J)] for J in p)<=e
                S['flag_partitions']+=1

def det(M):
    M=[list(r) for r in M]
    n=len(M)
    p=F(1)
    for i in range(n):
        k=next((k for k in range(i,n) if M[k][i]),None)
        if k is None:return F(0)
        if k!=i:
            p=-p
            M[k],M[i]=M[i],M[k]
        v=M[i][i];p*=v
        for j in range(i+1,n):
            if not M[j][i]:continue
            z=F(M[j][i],v)
            for l in range(i+1,n):M[j][l]-=z*M[i][l]
    return p

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def vp(x,p):
    x=F(x)
    assert x
    a,b=abs(x.numerator),x.denominator
    e=0
    while a%p==0:e+=1;a//=p
    while b%p==0:e-=1;b//=p
    return e

def gram_tests(n):
    for _ in range(n):
        m=rng.randint(2,5)
        q=rng.randint(2,5)
        # Sum of each column is 1. Force graph edges to larger indices.
        E=[tuple(int(i==j) for j in range(m)) for i in range(m)]
        C=E[:]
        for j in range(q):
            a=[rng.choice([-2,-1,0,1,2]) for i in range(m-1)]
            C.append(tuple(a+[1-sum(a)]))
        if not all(any(u[j] and any(u[j+1:]) for u in C) for j in range(m-1)):continue
        y=[rng.randint(1,70) for _ in range(q)]
        x=[-sum(a*u[j] for a,u in zip(y,C[m:])) for j in range(m)]+y
        assert sum(x)==0
        if not all(x):continue
        B=[sum(a*u[j] for u,a in zip(C,x) if u[j] and not any(u[j+1:])) for j in range(m-1)]
        if not all(B):continue
        t=rng.randint(3,10)
        c=[t**i for i in reversed(range(m))]
        den=[dot(u,c) for u in C]
        if not all(den):continue
        H=[[sum(F(a*u[i]*u[j],z) for u,a,z in zip(C,x,den)) for j in range(m)] for i in range(m)]
        assert all(dot(row,c)==0 for row in H)
        P=det([r[:-1] for r in H[:-1]])
        if not P:
            S['failed_specialization']+=1
            continue
        S['gram_cases']+=1
        for u,w in zip(C,den):
            K=[[a+u[i]*u[j] for j,a in enumerate(r)] for i,r in enumerate(H)]
            assert det(K)==w*w*P
            S['adjugate_identities']+=1
        bases=[J for J in it.combinations(range(m+q),m) if det([C[i] for i in J])]
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41):
            if not all(w%p for w in den):continue
            d=[vp(a,p) for a in x]
            v=min(d)
            e=min(sum(d[i]-v for i in J) for J in bases)
            assert e<=vp(P,p)-(m-1)*v
            if e:S['positive_omission']+=1
            S['local_valuations']+=1

def series_tests(n):
    # Determinant of columns z, U z, V z, U^2 z, U^3 z at (u,v)=(t,1),
    # U = u d/du and V = d/dv. Group by exponent and keep cancellations.
    perm=list(it.permutations(range(5)))
    signs={p:(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5)) for p in perm}
    for _ in range(n):
        a=[0]+[rng.randint(0,7) for _ in range(4)]
        v=[rng.randint(0,10) for _ in a]
        terms=[]
        for i,d in enumerate(a):
            p=[]
            for j in range(4):
                A=d+j;B=v[i]+rng.randint(0,3)
                p.append([1,A,B,A*A,A**3])
            terms.append(p)
        # Cauchy--Binet on a power-series matrix by Laplace expansion in V.
        # Vandermonde of the four remaining orders.
        first=None
        for excess in range(7):
            total=0
            for delta in it.product(range(4),repeat=5):
                if sum(delta)!=excess:continue
                cols=[p[j] for p,j in zip(terms,delta)]
                orders=[z[1] for z in cols]
                for i,col in enumerate(cols):
                    t=(-1)**i*col[2]
                    ds=orders[:i]+orders[i+1:]
                    for j,k in it.combinations(range(4),2):t*=ds[k]-ds[j]
                    total+=t
                if excess==0:
                    val=sum(signs[p]*cols[p[0]][0]*cols[p[1]][1]*cols[p[2]][2]*cols[p[3]][3]*cols[p[4]][4] for p in perm)
                    assert total==val
            if total:
                first=excess;break
        if first is not None:
            assert first>=6-weight(a)
            S['series_determinants']+=1
            if first==6-weight(a):S['sharp_series']+=1
        else:S['higher_or_zero']+=1

if __name__=='__main__':
    weights()
    gram_tests(1800)
    series_tests(3600)
    data=json.dumps(S,indent=2,sort_keys=True)
    Path(__file__).with_suffix('.json').write_text(data+'\n')
    print(data)

