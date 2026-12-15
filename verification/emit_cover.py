#!/usr/bin/env python3
"""Generate the linear cover proof against the exact vertex arrays."""
from fractions import Fraction as F
from pathlib import Path
import json

certs=json.loads(Path(__file__).with_name('balanced_certificate.json').read_text())
cap=F(5,18)
u=lambda j: tuple(F(i<j,j) for i in range(5))
def root(j,k):
    if j==0: return u(k)
    b,e=F(1,j)-cap,cap-F(1,k)
    return tuple((e*x+b*y)/(b+e) for x,y in zip(u(j),u(k)))
def inverse(col):
    n=len(col)
    m=[[col[j][i] for j in range(n)]+[F(i==j) for j in range(n)] for i in range(n)]
    for k in range(n):
        j=next(i for i in range(k,n) if m[i][k])
        m[k],m[j]=m[j],m[k]
        t=m[k][k]; m[k]=[x/t for x in m[k]]
        for i in range(n):
            if i!=k:
                t=m[i][k]; m[i]=[x-t*y for x,y in zip(m[i],m[k])]
    return [r[n:] for r in m]
def lc(row):
    return '('+' + '.join(f'({a}) * (p {i})' for i,a in enumerate(row) if a != 0)+')'
def row_lc(a,b): return lc([x-y for x,y in zip(a,b)])

print('''import MeanSelection43.Certificate

namespace MeanSelection43
open scoped BigOperators

set_option maxHeartbeats 0 in
/-- Geometric coverage: generated exact inverse matrices and linear branch tests. -/
theorem balanced_cover (p : Fin 5 → ℝ)
    (nonneg : 0 ≤ p 4) (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1)
    (h23 : p 3 ≤ p 2) (h34 : p 4 ≤ p 3) (hcap : p 0 ≤ 5/18)
    (hs : ∑ j, p j = 1) :
    ∃ l : Fin 7, ∃ a : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
        ∀ i, p i = ∑ v, a v * (masses l v i : ℝ) := by
  have hsum : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have supply0 : 0 ≤ 5/18 - p 0 := by linarith
  have supply1 : 0 ≤ (13/18) * (p 0 - p 1) := by linarith
  have supply2 : 0 ≤ (4/9) * (p 1 - p 2) := by linarith
  have supply3 : 0 ≤ (1/6) * (p 2 - p 3) := by linarith
  have demand4 : 0 ≤ (1/9) * (p 3-p 4) := by linarith
  have demand5 : 0 ≤ (7/18) * p 4 := by linarith''')
cell=0
def emit(vs,t,indent):
    global cell
    p=lambda s: print(' '*indent+s)
    xs=inverse(vs)
    if 'split' in t:
        i,j=t['split']
        tag=f'split{indent}'
        p(f'by_cases {tag} : {row_lc(xs[i],xs[j])} ≤ 0')
        m=tuple((x+y)/2 for x,y in zip(vs[i],vs[j]))
        for idx,dir in ((i,'left'),(j,'right')):
            p('·')
            new=list(vs);new[idx]=m
            emit(new,t[dir],indent+2)
        return
    # Separate small arithmetic subgoals from evaluation of the nested Fin vectors.
    for i,r in enumerate(xs):
        p(f'have hn{i} : 0 ≤ {lc(r)} := by linarith')
    p(f'refine ⟨{cell}, ![{", ".join(map(lc,xs))}], ?_, ?_, ?_⟩')
    p('· intro i')
    p('  fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4')
    p('· simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]')
    p('  linarith')
    p('· intro i')
    p('  fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring')
    cell+=1
cut=['5/18 - p 0','5/18 - p 0 + (13/18) * (p 0-p 1)',
     '5/18 - p 0 + (13/18) * (p 0-p 1) + (4/9) * (p 1-p 2)']
for t in range(4):
    z=2+2*t
    if t<3:
        print(' '*z+f'by_cases cut{t} : (1/9) * (p 3-p 4) ≤ {cut[t]}')
        print(' '*z+'·')
    vs=[root(j,4) for j in range(t+1)]+[root(j,5) for j in range(t,4)]
    emit(vs,certs[t],z+2 if t<3 else z)
    if t<3: print(' '*z+'·')
print('\n#print axioms balanced_cover\nend MeanSelection43')
