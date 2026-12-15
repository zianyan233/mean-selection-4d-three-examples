#!/usr/bin/env python3
"""Exact replay. Uses only integers and fractions, including in Q(sqrt(13))."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path
import json

C = F(46, 25)
cap = F(5, 18)
counts = tuple(tuple(t.count(i) for i in range(5))
               for t in combinations_with_replacement(range(5), 3))
assert len(counts) == 35 and len(set(counts)) == 35
U = [tuple(F(i < k, k) for i in range(5)) for k in range(1, 6)]

def vertex(j, k):
    if j == 0:
        return U[k - 1]
    d, e = F(1, j) - cap, cap - F(1, k)
    assert d > 0 and e > 0
    return tuple((e*x + d*y)/(d+e) for x,y in zip(U[j-1], U[k-1]))

roots = [tuple([vertex(j, 4) for j in range(t+1)] +
               [vertex(j, 5) for j in range(t,4)]) for t in range(4)]
def check_tree(vs, tree):
    for p in vs:
        assert all(p[i] >= p[i+1] >= 0 for i in range(4))
        assert p[0] <= cap and sum(p) == 1
    if 'split' in tree:
        assert set(tree) == {'split','left','right'}
        i,j = tree['split']
        assert 0 <= i < j < 5
        m = tuple((a+b)/2 for a,b in zip(vs[i],vs[j]))
        vs1,vs2 = list(vs),list(vs)
        vs1[i],vs2[j] = m,m
        return check_tree(vs1,tree['left']) + check_tree(vs2,tree['right'])
    assert set(tree) == {'w','z'}
    z = tuple(map(F,tree['z']))
    assert len(z) == 5 and len(tree['w']) == 5
    assert C + 2*sum(z) == 9
    for p,row in zip(vs,tree['w']):
        w = dict((i,F(w)) for i,w in row)
        assert len(w) == len(row) and all(0 <= i < 35 and v > 0 for i,v in w.items())
        assert sum(w.values()) == 1
        for i,j in product(range(5),repeat=2):
            lhs = sum(q*counts[k][i]*counts[k][j] for k,q in w.items())
            rhs = C*p[i]*(i==j) + p[i]*z[j] + z[i]*p[j]
            assert lhs == rhs, (p,i,j,lhs,rhs)
    return 1

path = Path(__file__).with_name('balanced_certificate.json')
trees = json.loads(path.read_text())
assert len(trees) == len(roots)
assert sum(check_tree(vs,t) for vs,t in zip(roots,trees)) == 7
print('PASS: 4 roots, 7 leaf cells, 35 exact distributions, 875 moments')

class Q13:
    """Represent a + b sqrt(13), with exact sign tests."""
    def __init__(self,a=0,b=0):
        if isinstance(a,Q13):
            self.a,self.b=a.a,a.b
        else:
            self.a,self.b=F(a),F(b)
    def __add__(self,y):
        y=Q13(y)
        return Q13(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self): return Q13(-self.a,-self.b)
    def __sub__(self,y): return self+-Q13(y)
    def __rsub__(self,y): return Q13(y)+-self
    def __mul__(self,y):
        y=Q13(y)
        return Q13(self.a*y.a+13*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=Q13(y)
        d=y.a*y.a-13*y.b*y.b
        assert d
        return self*Q13(y.a/d,-y.b/d)
    def __eq__(self,y):
        y=Q13(y)
        return (self.a,self.b)==(y.a,y.b)
    def __pow__(self,n):
        r=Q13(1)
        for _ in range(n): r=r*self
        return r
    def positive(self):
        a,b=self.a,self.b
        if b<0: return a>0 and a*a>13*b*b
        if a<0: return b>0 and 13*b*b>a*a
        return a>0 or b>0

r=Q13(0,1)
a=(35-2*r)/69
s=(19-5*r)/8
star=(11-r)/4
w=3-6*a
V=(1-a)*(9-17*a)
assert (a-F(1,3)).positive() and (F(4,9)-a).positive()
assert w.positive() and V.positive()
assert (star-C).positive() and (star-F(9,5)).positive()
assert 16*s**2-76*s+9 == 0
assert (26*s+42) == 2*(17*s+54)*a
assert 9*s+8 == (17*s+54)*a**2
assert (9+2*s)/5 == star
num = [(k-3*a)**2+w*(3-k)*(k+1) for k in range(4)]
assert num[1] == num[2] == star*V
assert (num[0]-num[1]).positive() and (num[3]-num[1]).positive()
num_all = [(c[0]-3*a)**2 + w*(4*sum(x*x for x in c[1:])-(3-c[0])**2)
           for c in counts]
assert all(x==star*V or (x-star*V).positive() for x in num_all)
assert sum(x==star*V for x in num_all)==10
print('PASS: exact square factorization, strict comparisons, 35 deformed-simplex counts')

# Independent rational witness using axial scale 1 and tangential scale 3/4.
a0, w0 = F(29,72), F(9,16)
V0=(1-a0)*(a0+3*w0)
rs=[1+((c[0]-3*a0)**2+w0*(4*sum(x*x for x in c[1:])-(3-c[0])**2))/(9*V0)
    for c in counts]
assert min(rs)>F(6,5)
print('PASS: finite rational control witness, optimal loss ratio =',min(rs))

def full_moment(p,z,c,rows):
    assert all(w>=0 for _,w in rows) and sum(w for _,w in rows)==1
    for i,j in product(range(5),repeat=2):
        lhs=sum(w*k[i]*k[j] for k,w in rows)
        assert lhs==c*p[i]*(i==j)+p[i]*z[j]+z[i]*p[j]

def exact_moderate(p):
    a,*b=p
    B=1-a
    S=sum(x/(1-6*x) for x in b)
    s=(4-9*a)/((F(5,2)-5*a)*S + B/2)
    C=(9+2*s)/5
    T=(9-C)/2
    z_l=[s*x/(1-6*x) for x in b]
    zh=T-s*S
    zb=[zh,*z_l]
    def K(i,j):
        return tuple(int(l==0)+int(l==i)+int(l==j) for l in range(5))
    rows=[(K(i+1,j+1), b[i]*z_l[j]+b[j]*z_l[i])
          for i in range(4) for j in range(i+1,4)]
    rows.extend((K(0,i+1), (a-2*b[i])*z_l[i]+(zh-C)*b[i])
                for i in range(4))
    full_moment(p,zb,C,rows)
    assert (star-C).positive() or star==C

moderate=0
for b in combinations_with_replacement(range(12),4):
    a=F(72-sum(b),72)
    if not F(1,3)<a<F(4,9):
        continue
    exact_moderate([a,*[F(i,72) for i in b]])
    moderate+=1
print(f'PASS: alternate direct moment replay on {moderate} exact moderate profiles')

def anchor_expectation(p, law, xx):
    center = sum(x*q for x,q in zip(xx,p))
    x=[t-center for t in xx]
    m=[sum(w*(int(i==j)+int(i==k)) for (j,k),w in law) for i in range(5)]
    q=[(9*pi-2*mi)/5 for pi,mi in zip(p,m)]
    assert all(u>=0 for u in q) and sum(q)==1
    ans=sum(w*qi*(x[j]+x[k]+xi)**2 for (j,k),w in law for qi,xi in zip(q,x))
    assert ans == F(9,5)*sum(pi*xi**2 for pi,xi in zip(p,x))

for xx in product((-1,0,2),repeat=5):
    anchor_expectation([F(4,9), F(5,9), 0, 0, 0],[((0,0),F(1))],xx)
    anchor_expectation([F(5,18), F(1,6), F(1,4), F(1,9), F(7,36)],
                       [((0,0),F(1,4)),((0,1),F(3,4))],xx)
print('PASS: both anchor identities on 486 exact scalar controls (including cutoffs)')

def cover_at(p):
    """Independent greedy construction of convex weights, followed by replay."""
    d=[(j+1)*(p[j]-(p[j+1] if j<4 else 0)) for j in range(5)]
    b=[F(0)]+[F(1,j)-cap for j in (1,2,3)]
    e={k:cap-F(1,k) for k in (4,5)}
    supply=[cap-p[0]]+[b[j]*d[j-1] for j in (1,2,3)]
    demand=e[4]*d[3]
    flows={}
    root=0
    for j,u in enumerate(supply):
        f=min(u,demand)
        if f>0: root=j
        demand-=f
        for k,fjk in [(4,f),(5,u-f)]:
            flows[j,k]=fjk/e[k]+(fjk/b[j] if j else 0)
    assert demand==0
    inds=[(j,4) for j in range(root+1)]+[(j,5) for j in range(root,4)]
    assert all(ij in inds or q==0 for ij,q in flows.items())
    a=[flows[ij] for ij in inds]
    assert sum(a)==1 and all(u>=0 for u in a)
    tree=trees[root]
    while 'split' in tree:
        i,j=tree['split']
        k,s,which=(i,j,'left') if a[i]<=a[j] else (j,i,'right')
        a[s]-=a[k]
        a[k]*=2
        tree=tree[which]
    coeff=[F(0)]*35
    for u,law in zip(a,tree['w']):
        for j,w in law:
            coeff[j]+=u*F(w)
    full_moment(p,list(map(F,tree['z'])),C,zip_replay(coeff))

def zip_replay(w):
    return list(zip(counts,w))

sizes=0
for N in (18,36,72):
    for rev in combinations_with_replacement(range(5*N//18+1),5):
        if sum(rev)==N:
            cover_at([F(i,N) for i in reversed(rev)])
            sizes+=1
print(f'PASS: independent greedy root and split replay on {sizes} exact balanced profiles')
