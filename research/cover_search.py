"""Discover exact moment certificates on a subdivision of the balanced sector."""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from moment_lp import COUNTS, EQ, lp

CAP = F(5,18)
C = F(46,25)
u = [tuple(F(1,j) if i<j else F(0) for i in range(5)) for j in range(1,6)]
def root(j,k):
    if j==0: return u[k-1]
    b,c=1/F(j)-CAP,CAP-1/F(k)
    return tuple((b*y+c*x)/(b+c) for x,y in zip(u[j-1],u[k-1]))

V = [[root(j,k) for k in (4,5)] for j in range(4)]
ROOTS = [tuple([V[j][0] for j in range(t+1)]+[V[j][1] for j in range(t,4)])
         for t in range(4)]

def midpoint(p,q): return tuple((x+y)/2 for x,y in zip(p,q))
def cert(vs,sol):
    from sympy import Matrix, Rational
    R = lambda x: Rational(x.numerator, x.denominator)
    zf = [F(float(x)).limit_denominator(10**7) for x in sol.x[-6:-1]]
    wf = [[F(float(x)).limit_denominator(10**7) for x in sol.x[35*k:35*k+35]]
          for k in range(len(vs))]
    def exact(z,w):
        return (sum(z)==(9-C)/2 and
                all(all(x>=0 for x in ws) and sum(ws)==1 and
                    all(sum(q*K[i]*K[j] for q,K in zip(ws,COUNTS))==
                        (C*p[i] if i==j else 0)+p[i]*z[j]+z[i]*p[j] for i,j in EQ)
                    for p,ws in zip(vs,w)))
    if exact(zf,wf): return zf,wf
    support = [(k,m) for k in range(len(vs)) for m in range(35)
               if sol.x[35*k+m]>1e-10]
    rows=[]
    for k,p in enumerate(vs):
        for i,j in EQ:
            row = [int(k==l)*COUNTS[m][i]*COUNTS[m][j] for l,m in support]+[F(0)]*5
            row[len(support)+i] -= p[j]
            row[len(support)+j] -= p[i]
            rows.append([R(F(s)) for s in row]+[R(C*p[i]) if i==j else 0])
    rows.append([0]*len(support)+[2]*5+[9-R(C)])
    mat=Matrix(rows)
    rr,pivots=mat.rref()
    if len(rows[0])-1 in pivots: return None
    xs=[F(float(sol.x[35*k+m])).limit_denominator(10**6) for k,m in support]+zf
    for k,p in enumerate(pivots):
        xs[p]=F(rr[k,-1])-sum(F(rr[k,j])*xs[j] for j in range(len(xs)) if j not in pivots)
    wf=[[F(0)]*35 for x in vs]
    for (k,m),w in zip(support,xs): wf[k][m]=w
    return (xs[-5:],wf) if exact(xs[-5:],wf) else None

num=0
def go(vs,d=0):
    global num
    sol=lp(vs,float(C))
    if sol.success:
        proof=cert(vs,sol)
        if proof:
            z,w=proof
            num+=1
            return {"z":[str(x) for x in z],
                    "w":[[[k,str(x)] for k,x in enumerate(ws) if x] for ws in w]}
    if d>=12:
        raise RuntimeError((d,vs,sol.message))
    i,j=max(combinations(range(5),2), key=lambda ij:
            sum((x-y)**2 for x,y in zip(vs[ij[0]],vs[ij[1]])))
    m=midpoint(vs[i],vs[j])
    def setat(k): return tuple(m if l==k else s for l,s in enumerate(vs))
    return {"split":[i,j],"left":go(setat(i),d+1),"right":go(setat(j),d+1)}

if __name__=="__main__":
    certs=[]
    for vs in ROOTS:
        certs.append(go(vs))
        print("root done, total leaves",num,flush=True)
    Path("verification/balanced_certificate.json").write_text(json.dumps(certs,indent=1)+"\n")
