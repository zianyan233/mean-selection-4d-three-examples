"""Look for one shared z for many mass vertices; exact certification is separate."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import argparse
import numpy as np
from scipy.optimize import linprog

COUNTS = [tuple(c.count(i) for i in range(5))
          for c in combinations_with_replacement(range(5), 3)]
EQ = [(i,j) for i in range(5) for j in range(i,5)]
A = np.array([[c[i]*c[j] for c in COUNTS] for i,j in EQ])

def vertices(cap):
    vs = set()
    for a in range(5):
        for b in range(1,6-a):
            for z in (0,5-a-b):
                if (a+b+z!=5) or (a==0 and b==0): continue
                p=(cap,)*a + ((1-a*cap)/b,)*b +(F(0),)*z
                if max(p)<=cap and min(p)>=0 and list(p)==sorted(p,reverse=True): vs.add(p)
    return sorted(vs)

def lp(vs,C=None):
    n=len(vs)
    mat=np.zeros((15*n+1, 35*n+6))
    tar=np.zeros(15*n+1)
    for k,p in enumerate(vs):
        mat[15*k:15*k+15,35*k:35*k+35]=A
        for l,(i,j) in enumerate(EQ):
            mat[15*k+l,35*n+i]-=p[j]
            mat[15*k+l,35*n+j]-=p[i]
            if i==j: mat[15*k+l,-1]=-p[i]
    mat[-1,35*n:35*n+5]=2
    mat[-1,-1]=1
    tar[-1]=9
    obj=np.zeros(35*n+6)
    obj[-1]=1
    return linprog(obj, A_eq=mat, b_eq=tar, bounds=[(0,None)]*(35*n)+
                   [(None,None)]*5+([(C,C)] if C else [(0,None)]),
                   method="highs")

if __name__=="__main__":
    vs=vertices(F(5,18))
    print(len(vs))
    for p in vs: print(p)
    sol=lp(vs)
    print(sol.message)
    if sol.success:
        print("C,z:",[F(float(x)).limit_denominator(100000) for x in sol.x[-6:]])
