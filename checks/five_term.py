"""Independent exact tests for Five-Term.tex. Python 3, no external packages.
Test jets at a specified point, with no numerical differentiation or root
clustering. Also test the global rational pencil via polynomial gcd.
The tests do not check the external Vojta input or prove the geometric claims.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
from pathlib import Path
import json
import random

rng=random.Random(9205307)
stats=Counter()

def weight(vec):
    d=sorted(vec)
    assert d[0]==d[1]==0
    return sum(d[j]-max(d[i]-i+1 for i in range(1,j+1)) for j in range(1,5))

def orders(rows):
    # Rational elimination by columns in increasing order of degree.
    rows=[list(r) for r in rows]
    pivots=[]
    for j in range(len(rows[0])):
        k=next((i for i,r in enumerate(rows) if r[j]),None)
        if k is None: continue
        p=rows.pop(k)
        pivots.append(j)
        for i,r in enumerate(rows):
            if r[j]: rows[i]=[p[j]*x-r[j]*y for x,y in zip(r,p)]
        if not rows: break
    return pivots

def val(p):
    return next(i for i,v in enumerate(p) if v)

def wr2(p,q):
    # Order of p*q' - q*p', via convolution of the two integer polynomials.
    n=len(p)
    for k in range(1,2*n):
        if sum((k-2*i)*p[i]*q[k-i] for i in range(max(0,k+1-n),min(k+1,n))):return k-1
    raise AssertionError('proportional forms')

def check_jet(rows):
    seq=orders(rows)
    if len(seq)<4:return False
    assert len(seq)==4 and seq[0]==0
    a=seq[1];r=a-1
    W=sum(seq)-6-3*r
    # In a local frame (f, derivative with fixed part removed), primitive
    # pair determinants have the following orders, independent of frame.
    v=[max(0,val(row)-a) for row in rows]
    pair={(i,j):wr2(rows[i],rows[j])-r-v[i]-v[j] for i,j in combinations(range(5),2)}
    assert min(pair.values())>=0
    assert sum(v)<=3+W
    V=sum(v)
    stats['jets']+=1
    if V==3+W:stats['vertical_equality']+=1
    if r:stats['ramified']+=1
    roots=[tuple(range(5))]
    for j in range(1,1+max(pair.values())):
        groups=[]
        for parent in roots:
            seen=set()
            for a0 in parent:
                if a0 in seen:continue
                g=tuple(i for i in parent if i==a0 or pair[tuple(sorted((i,a0)))]>=j)
                seen.update(g)
                if len(g)>=2:groups.append(g)
        roots=groups
        for g in groups:
            assert len(g)<=3
            # At depth j, count actual orders from all five sections along path.
            i=g[0]
            vec=[v[k]+(j if k==i else min(j,pair[tuple(sorted((i,k)))])) for k in range(5)]
            assert sum(t>0 for t in vec)<=3
            if len(g)==3:
                if all(rows[k][0]==0 for k in g):
                    stats['cusp_triple_centres']+=1
                else:
                    stats['ordinary_triple_centres']+=1
                    assert V==0 and W>=2*j-3
            need=sum(vec)-2*j-r-W
            assert need<=weight(vec)
            if need>=4:
                assert need==4 and len(g)==3 and V==W+3 and j==a
                assert len(set(vec[k] for k in g))==3
                stats['four_required']+=1
                for c in (1,2,7):
                    up=[c*t for t in vec]
                    for h in (1,2,4,9,23):
                        for k in g:
                            point=up.copy()
                            point[k]+=h
                            assert weight(point)>=4
                        node=[t+h*(vec[k]-(k in g)) for k,t in enumerate(up)]
                        assert weight(node)>=4
                        stats['critical_contacts']+=4
            stats['exceptional_components']+=1
    return True

def jets(n):
    for _ in range(n):
        d=rng.randint(4,21)
        mode=rng.randrange(5)
        rows=[[0]*(d+1) for i in range(4)]
        rows[0][0]=1
        a=rng.randint(1,d-2)
        for k in range(1,4):
            start=rng.randint(a,d)
            if mode==0:start=a+k-1
            if mode==1:start=a
            if mode==2:start=rng.choice([0,a])
            for i in range(start,d+1):
                rows[k][i]=rng.randint(-3,3) if rng.random()<.66 else 0
            rows[k][start]=rng.choice([-2,-1,1,2])
        if mode==3: # high triple away from the cusp
            for k in range(1,4):rows[k][0]=rng.choice([1,-1,2])
            for i in range(1,rng.randint(2,d-1)):
                for k in range(1,4):rows[k][i]=rows[k][0]*(i==a)
        if mode==4: # cusp with near-coincident roots
            for k in range(1,4):
                rows[k]=[int(i==a or i==d-3+k) for i in range(d+1)]
        rows.append([-sum(p) for p in zip(*rows)])
        check_jet(rows)

def clean(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p

def gcd(p,q):
    p,q=clean(p),clean(q)
    while q:
        while len(p)>=len(q):
            a=F(p[-1],q[-1])
            for i in range(1,len(q)+1):p[-i]-=a*q[-i]
            p=clean(p)
        p,q=q,p
    return [F(t,p[-1]) for t in p]

def excess(p):
    return len(gcd(p,[i*t for i,t in enumerate(p)][1:]))-1

def rational_pencil(p):
    # P = infinity, Q = 0, f_1=1, f_2=t, z1,z2,z3=0,p,2p+1+t.
    # Directions have vertex coefficients 1,-2,1. Sign on p is immaterial.
    d=len(p)-1
    assert d>=2 and p[-1]
    dirs=[p]
    dirs.extend([[s*a+(i<2) for i,a in enumerate(p)] for s in (1,2)])
    eta=int(sum((-1)**i*a for i,a in enumerate(p))==0)
    # At common zero the largest order is 1+extra; the other two are 1.
    loss=sum(excess(q) for q in dirs)+eta
    assert loss<=d
    collision_Q=any(q[0]==0 for q in dirs)
    loss_Q=sum(max(0,val(q)-1) for q in dirs)
    slack0=d-2+1+(not collision_Q)-loss
    if slack0>=0:stats['pencil_direct']+=1
    elif loss>loss_Q:
        assert d-4+2+1-loss+1>=0
        stats['pencil_base_layer']+=1
    else:
        assert not eta and sum(q[0]==0 for q in dirs)==1
        stats['pencil_other_pair']+=1
    if eta:stats['fixed_divisor']+=1
    if loss==d: stats['pencil_equality']+=1
    stats['pencils']+=1

def main():
    for x,y,z in combinations_with_replacement(range(110),3):
        q=weight([0,0,x,y,z])
        assert q>=min(3,x+y+z)
        if x+y+z>=4 and y>0 and x!=z:assert q>=4
        stats['weights']+=1
    jets(32000)
    from itertools import product
    for d in range(2,7):
        for p in product(range(-2,3),repeat=d):
            rational_pencil([*p,1])
    print(json.dumps(stats,indent=2,sort_keys=True))
    Path(__file__).with_suffix('.json').write_text(json.dumps(stats,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':main()

