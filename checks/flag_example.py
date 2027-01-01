"""Exact example for the support coefficient at every polygon index.
Integer powers replace log heights. No invocation of Input V.
"""
from pathlib import Path
from math import comb,prod
from itertools import product,combinations
import json
from sympy import Matrix
assert __debug__
def test(d,m):
    t=1+(1<<m)
    # Columns in the (U,V) monomial basis.
    x=Matrix(d+1,d+1,lambda j,i:0 if j<i else comb(d-i,j-i)*t**j*2**(i*m))
    # Coefficient change from U to (U+V).
    M=Matrix(d+1,d+1,lambda j,i:0 if j<i else comb(d-i,j-i)*(-1)**(j-i))
    y=M*x
    assert M.det()==1
    T=d*(d+1)//2
    assert x.det()==t**T*2**(T*m)
    for i,j in product(range(d+1),repeat=2):
        assert x[j,i]%t**j==0
        assert y[j,i]%(2**(m*j))==0
        assert y[j,i]==(0 if i>j else comb(d-i,j-i)*t**i*2**(m*j))
        assert abs(x[j,i])*t**(d-j)<=2**d*t**d*2**(i*m)
    for i in range(1,d+1):
        # The 2-denominator version of the chord deficit at equal scales
        assert 3*i*d-2*(i*d+comb(i,2))==i*(d+1-i)
    return M
def test_flags(M):
    n=M.rows
    g=lambda A:[i for i in range(n) if A[:i+1,:].rank()>A[:i,:].rank()]
    cases=0
    for j in range(1,n):
        for I in combinations(range(n),j):
            A=Matrix.eye(n)[:,list(I)]
            for B in (A,M.inv()*A):
                u=sum(n-1-k for k in g(B))
                v=sum(n-1-k for k in g(B[::-1,:]))
                w=sum(n-1-k for k in g((M*B)[::-1,:]))
                assert min(u+v,v+w,w+u)>=j*(n-1)
                cases+=1
    return cases
if __name__=='__main__':
    counts=dict(frames=0,coefficient_pairs=0,interior_indices=0,flag_tests=0)
    for n in range(2,19):
        for m in (1,2,3,6,13,31,100):
            M=test(n-1,m)
            counts['frames']+=1
            counts['coefficient_pairs']+=n*n
            counts['interior_indices']+=n-1
        if n<=6:counts['flag_tests']+=test_flags(M)
    data=json.dumps(counts,indent=2)
    print(data)
    Path(__file__).with_suffix('.json').write_text(data+'\n')

