"""Integral certificate for the two limiting Koszul matrices. No modular sampling."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256

a = [(0,1,1),(1,0,-1)]
b = [(0,2,1)]
c = [(1,2,1)]
d = [(2,0,1)]
e = [(2,1,1)]
f = [(2,2,1)]
def matrix(basis):
    rows=list(combinations(range(5),3))
    cols=list(combinations(range(5),2))
    mat=[[0]*30 for _ in range(30)]
    for j,sub in enumerate(cols):
        for s,entries in enumerate(basis):
            if s in sub:
                continue
            new=tuple(sorted((s,*sub)))
            sign=(-1)**new.index(s)
            for u,v,x in entries:
                mat[3*rows.index(new)+u][3*j+v]=x*sign
    return mat

def certificate(basis,skipr,skipc):
    m=matrix(basis)
    r=[i for i in range(30) if i not in skipr]
    cids=[i for i in range(30) if i not in skipc]
    seq=[]
    acc=1
    while r:
        # A Laplace expansion using a row or a column with one nonzero.
        options=[]
        for i in r:
            js=[j for j in cids if m[i][j]]
            if len(js)==1:
                options.append((i,js[0]))
        for j in cids:
            ii=[i for i in r if m[i][j]]
            if len(ii)==1:
                options.append((ii[0],j))
        assert options
        i,j=options[0]
        acc*=(-1)**(r.index(i)+cids.index(j))*m[i][j]
        seq.append((i,j))
        r.remove(i)
        cids.remove(j)
    print('Laplace pivots',seq,'det',acc)
    return acc
assert certificate([a,b,c,d,e],[2,25,27,28],[6,7,10,14])==-1
assert certificate([a,b+[(2,0,-1)],c,e,f],[25,27,28,29],[0,1,7,12])==1