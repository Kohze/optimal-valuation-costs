"""Exact profile checks for the sharpness construction.
Checks the Newton minors, the two pivot inequalities, and the witness orders.
No floating point calculations are used in the algebraic tests. """
from itertools import combinations, combinations_with_replacement
from math import comb,prod
from random import Random
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as F

rng=Random(882001)
S=Counter()
def G(d):
    m=d[0]; a=0
    for i,x in enumerate(d):
        m=max(m,x-i);a+=m
    return a
def E(d):return sum(d)-G(d)
def staircase(d):
    w=[0]
    for x in d[1:]:w.append(max(x,1+w[-1]))
    return w

def profiles():
    for n in range(2,10):
        for d in combinations_with_replacement(range(10),n):
            if d[0] or not d[-1]:continue
            w=staircase(d)
            b=[x-i for i,x in enumerate(w)]
            assert set(d)<=set(w)
            assert sum(b)==G(d)
            S["ordered_profiles"]+=1
            for k in range(1,n):
                best=G(d[-k:])
                assert best>=sum(b[-k:])
                if best==sum(b[-k:]):S["ties_without_auxiliary_factor"]+=1
                assert G(w[-k:])>sum(b[-k:])
                S["strict_tail_tests"]+=1
                for I in combinations(range(n),k):
                    assert G([d[i] for i in I])>=sum(b[i] for i in I)
                    S["sublist_tests"]+=1

def det(M):
    if not M:return 1
    M=[list(r) for r in M]
    n=len(M)
    p=1
    for i in range(n-1):
        a=M[i][i]
        assert a>0
        for j in range(i+1,n):
            v=M[j][i]
            for k in range(i+1,n):
                M[j][k]=(M[j][k]*a-v*M[i][k])//p
        p=a
    return M[-1][-1]

def minors():
    for n in range(2,12):
        for trial in range(12):
            d=[0]+sorted(rng.choices(range(1,3*n+1),k=n-1))
            w=staircase(d)
            # V[j][i] coordinate j of v_i. Integer lower triangular.
            V=[[prod(x-y for y in w[:i]) for i in range(n)] for x in w]
            A=[[V[j][i] for i in range(n)] for j in range(n)]
            # With positive perturbation, choose the p-adic basis as
            # e_j + e_{first(d_j)}/M when d_j < w_j.
            # Here we multiply by M to use integers.
            M=2
            while True:
                A=[[M*V[j][i]+(V[w.index(d[j])][i] if d[j]<w[j] else 0)
                   for i in range(n)] for j in range(n)]
                ok=True
                try:
                    for k in range(1,n):
                        for I in combinations(range(n),k):
                            if det([[r[i] for i in I] for r in A[-k:]])<=0:
                                ok=False;break
                        if not ok:break
                except AssertionError: ok=False
                if ok:break
                M=M*M
                assert M.bit_length()<500
            S["perturbed_bases"]+=1
            for k in range(1,n):
                for I in combinations(range(n),k):
                    assert det([[r[i] for i in I] for r in V[-k:]])>0
                    S["trailing_minors"]+=1
            # Verify B_r coefficients of the powers at t=1 by finite Vandermonde sums.
            for j in range(n):
                weights=[F(1,prod(w[i]-w[h] for h in range(j+1) if h!=i))
                         for i in range(j+1)]
                for r in range(j+1):
                    assert sum(a*comb(w[i],r) for i,a in enumerate(weights))*prod(range(1,j+1))==(r==j)
                    S["jet_equalities"]+=1
            for m in (3,10,57):
                t=1+2**(3*m)
                part=1+2**m
                assert t%part==0
                assert t//part==2**(2*m)-2**m+1
                for i in range(n):
                    z=M*t**w[i]+(t**d[i] if d[i]<w[i] else 0)
                    assert z%(t**d[i])==0
                    S["witness_divisibilities"]+=1

if __name__=="__main__":
    profiles()
    minors()
    data=json.dumps(S,indent=2,sort_keys=True)
    Path(__file__).with_suffix('.json').write_text(data+'\n')
    print(data)

