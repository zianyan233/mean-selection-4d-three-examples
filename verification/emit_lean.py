#!/usr/bin/env python3
"""Deterministically translate the exact data into Lean vectors."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import json
p=Path(__file__).resolve().parent
certs=json.loads((p/'balanced_certificate.json').read_text())
c=F(5,18)
u=lambda j: tuple(F(i<j,j) for i in range(5))
def v(j,k):
    if j==0: return u(k)
    b,e=F(1,j)-c,c-F(1,k)
    return tuple((e*x+b*y)/(b+e) for x,y in zip(u(j),u(k)))
cells=[]
def visit(vs,tree):
    if 'split' in tree:
        i,j=tree['split']
        m=tuple((x+y)/2 for x,y in zip(vs[i],vs[j]))
        l,r=list(vs),list(vs)
        l[i],r[j]=m,m
        visit(l,tree['left'])
        visit(r,tree['right'])
    else:
        cells.append((vs,[F(x) for x in tree['z']],
                      [[dict((i,F(w)) for i,w in ws).get(k,F(0)) for k in range(35)]
                       for ws in tree['w']]))
for i,tree in enumerate(certs):
    visit([v(j,4) for j in range(i+1)]+[v(j,5) for j in range(i,4)],tree)

vec=lambda r: '!['+', '.join(vec(x) if isinstance(x,(tuple,list)) else str(x) for x in r)+']'
counts=[tuple(x.count(i) for i in range(5)) for x in combinations_with_replacement(range(5),3)]
print('import Mathlib\n\n/- Generated from the exact supplementary data. -/\n')
print('namespace MeanSelection43\nopen scoped BigOperators\n')
for name,typ,values in [
    ('counts', 'Fin 35 → Fin 5 → ℕ', counts),
    ('masses', 'Fin 7 → Fin 5 → Fin 5 → ℚ',[r[0] for r in cells]),
    ('offsets','Fin 7 → Fin 5 → ℚ',[r[1] for r in cells]),
    ('laws','Fin 7 → Fin 5 → Fin 35 → ℚ',[r[2] for r in cells]),
]:
    print(f'def {name} : {typ} := {vec(values)}\n')
print('end MeanSelection43')
