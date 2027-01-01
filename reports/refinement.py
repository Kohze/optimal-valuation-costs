"""Independent finite tests for the revised proofs. No analytic hypothesis is checked."""
from pathlib import Path
from math import gcd, prod
from collections import Counter
import itertools as it
import json
import random

def val(n,p):
    if n==0:
        return 10**6
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def f(a,t):
    v=w=0
    for b in a:
        v,w=v*t+b,w*t+v
    return v,w

def test_local():
    total=Counter()
    for a in it.product(range(-3,4),repeat=4):
        if not a[0] or gcd(*a)>1:
            continue
        b,c,d,e=a
        disc=c*c*d*d-4*b*d**3-4*c**3*e-27*b*b*e*e+18*b*c*d*e
        if not disc:
            continue
        total['primitive_separable_cubics']+=1
        for p in (2,3,5,7,11,13):
            for r in range(p):
                lifts=[r+p*t for t in range(p) if f(a,r+p*t)[0]%(p*p)==0]
                v,w=f(a,r)
                assert len(lifts)==(0 if v%p else 1 if w%p else p if v%(p*p)==0 else 0)
                total['residue_classes']+=1
                if lifts:
                    total['regular' if w%p else 'singular']+=1
            L=[f(a,t) for t in range(-10,11) if f(a,t)[0]]
            for subset in (L,L[:4],L[3:9],L[4:8]*3):
                numerator=sum(val(v//gcd(v,w),p) for v,w in subset)
                radical=any(v%p==0 for v,w in subset)
                excess=sum(max(val(v,p)-1,0) for v,w in subset if w%p)
                assert numerator-radical>=excess-int((disc*b)%p==0)
                total['radical_comparisons']+=1
                total['resultant_charge_needed']+=int(numerator-radical<excess)
    return dict(total)

def test_stop():
    primes=[2,3,5,7,11,13,17,19,23,29]
    count=nontrivial=0
    for mask in range(1<<len(primes)):
        hits=[p for j,p in enumerate(primes) if mask>>j&1]
        for Y in (1,2,5,6,9,10,12,16,19,23,28,29,30,31,34,39,42,55,64,100,121,221,2310):
            active=[p for p in hits if p<=Y]
            # Enumerate subsets independently of a recursive sieve.
            exact=truncated=union=0
            for j in range(len(active)+1):
                for S in it.combinations(active,j):
                    q=prod(S)
                    if q>Y:
                        continue
                    bad=any(p>max(S,default=1) and q*p>Y for p in active)
                    truncated+=(-1)**j
                    union+=int(bad)
                    if not bad:
                        exact+=(-1)**j
            assert exact==int(not active)
            assert abs(truncated-exact)<=union
            nontrivial+=int(exact!=truncated)
            count+=1
    return dict(masks_and_cutoffs=count,nonzero_truncation_errors=nontrivial)

def gf2span(rows):
    v={0}
    for r in rows:
        v.update([r^x for x in v])
    return frozenset(v)

def test_dual():
    # Small complete subspace lattices, not tests of Vojta or of height limits.
    count=Counter()
    for n in range(2,6):
        E=1<<n
        dim=lambda W:len(W).bit_length()-1
        L={frozenset([0])}
        for v in range(1,E):
            L.update([W|{x^v for x in W} for W in L])
        perp={W:frozenset(v for v in range(E) if all((w&v).bit_count()%2==0 for w in W)) for W in L}
        bases={W:[b for b in range(E) if b.bit_count()==dim(W) and all(w&b for w in W if w)] for W in L}
        for W in L:
            assert sorted((E-1)^b for b in bases[W])==bases[perp[W]]
            count['subspaces']+=1
        rng=random.Random(9217+n)
        for t in range(20):
            a=[rng.randint(-7,7) for _ in range(n)]
            shift=rng.randrange(8)
            weight=lambda b:sum(x for i,x in enumerate(a) if b&(1<<i))
            costs={W:max(map(weight,bases[W])) for W in L}
            for W in L:
                dual=max(-weight(b)-shift*b.bit_count() for b in bases[perp[W]])
                assert dual==costs[W]-sum(a)-shift*(n-dim(W))
                count['dual_cost_identities']+=1
            L0=sorted(L,key=lambda W:(len(W),sorted(W)))
            for _ in range(350):
                V,W=rng.sample(L0,2)
                U=frozenset(x^y for x in V for y in W)
                assert costs[W]+costs[V]>=costs[W&V]+costs[U]
                count['submodularity']+=1
    return dict(count)

if __name__=='__main__':
    out={'prime_orders':test_local(),'sieve_stopping':test_stop(),'dual_signs':test_dual()}
    report=Path(__file__).with_suffix('.json')
    if report.exists():
        assert out==json.loads(report.read_text())
    else:
        report.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
