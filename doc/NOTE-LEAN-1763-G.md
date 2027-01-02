# Class G from six faces

2 January 2027 · [Review](REVIEW-LEAN-AFTER-1763.md) · [Assignments](TASK-LEAN-AFTER-1763.md#dispatch) · [Base](https://github.com/trbarbour/cleap/tree/87533705b94c6d452aafa05cee828ff22c80a088)

**Experimental reduction.** [REP218](reports/REPORT-REP218.md) proves that none of the 16 proposed proper parts extends to a whole table. The missing premise is coverage. I found a shorter target. Use [REP219.four](../Cleap/Tests/REP219Join.lean), add only the faces omitting 0 and 2 and force three full permutations. There is no need to recover the face omitting 1 or prove the entire proper part equals a given union. The enumeration and symmetry steps below need Lean proofs. The old route through all seven faces remains available.

## Reduction

Put the ordered short word at 012, with long supports 01234 and 01256 and fourth support 3456. The order of that last word is unknown. Put the four entries in the order required by four and prove the transport along with the absences. No linear order of field pairs is assumed.

1. The faces without 6, 5, 4 and 3 meet the hypotheses of four. Each lacks the short word and one of the long words. This yields 48 quadruples. The numbers below index the landed [forty](../Cleap/Tests/REP219Tables.lean) array from zero.
2. The face without 0 lacks just the fourth word. Independently enumerate its possibilities. I get 30 tables for one fixed ordered word 0123 on six letters. Vary the names to put the ordered word on support 3456 and require equality on each of the four overlaps. Deduplicate identical (ordered word, table) pairs. Swapping the two unused names can enumerate a table twice.
3. For exactly 16 quadruples one pair survives and for 32 none does. The face without 2 gives exactly the same set of indices, each with one pair. For every survivor the fourth words agree and the two tables agree on their common restriction. The successful indices are (i,i,j,j) and (j,j,i,i) with i in {8,9} and j in {12,13}, or i in {10,11} and j in {14,15}.
4. The 16 unions of these six faces are distinct. All are images of the union for (8,8,12,12), with fourth word 6543, under the same 16 transformations as [REP218.turns](../Cleap/Tests/REP218Seven.lean). The representative has 1,241 tails in the union. These transformations fix the omitted middle field 1. They permute the two outside pairs and their members, optionally reversing all words and exchanging 0 with 2.

For Lean, try [REP152's table classification](reports/REPORT-REP152.md) on each single face after naming its six fields locally, or constrain a REP219 search using the four given restrictions. A useful intermediate statement gives only certain memberships of the two new faces. For each surviving quadruple, refute a deviation from any required bit. This avoids proving uniqueness of the entire extension. Even proving all single tables for one fixed order would be reusable. No other class must be assumed excluded.

## Four demands

The following argument is by hand conditional on the indicated bits. All absent words have length at most five. Therefore a six-letter demand has exactly one supplier, either itself or a full permutation whose deletion gives that demand. If it is already a tail or supplied by an earlier forced permutation, a different full permutation giving it cannot be a tail. All four demands below are absent from the known union and omit a field other than 1. Their absence from that face gives absence globally.

Insert the missing letter left to right in slots 0 through 6. An entry gives a deletion that bars the candidate. A star means that deletion is already supplied by a forced full permutation. All other listed blockers are six-letter tails in the known faces.

| Demand | Insert | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 653410 | 2 | 253410 | 253410 | force | 653210 | 653210 | 653412 | 653412 |
| 465231 | 0 | force | 406531 | 460231 | 460231 | 465201 | 465201 | 652310⋆ |
| 605231 | 4 | 460231 | force | 045231⋆ | 605431 | 605431 | 652341⋆ | 052314 |
| 643521 | 0 | 043521 | 043521 | 640521⋆ | 640521⋆ | 643501 | 643501 | 643210 |

The first three rows force **6523410**, **0465231**, **6405231**, in that order. No insertion survives the last row. The only new bits needed beyond the four old faces in this representative are as follows.

| Face omitting | Must contain | Must omit |
| --- | --- | --- |
| 0 | 653412 | 465231, 643521 |
| 2 | 406531, 605431, 643501 | 653410 |

Transport the bits, including the omissions, with the actual quadruple. Checking an arbitrary favourable naming is insufficient. A smaller implementation may use the six known face bits directly with a variation of REP218.refutes_sound. In particular, a missing face is unknown and cannot justify a negative membership test.

## Independent replay

I ran the following from a directory with the inspected version of Cleap/Tests/REP219Tables.lean and the executable `all` compiled from the [previous note's C++ block](NOTE-LEAN-1702-EIGHT.md#six-field-search). Save as probe.py and run `python3 probe.py` with assertions enabled. The program reads REP219's actual table indices, checks every local demand, compares intersections and checks the entire orbit. I also recomputed the 40 tables and 48 quadruples using the previous note. These two routes share the six-field enumerator. The new result relies on exhaustive search for the single face. No Lean verification of this reduction is claimed.

```python
from itertools import permutations, product
from collections import Counter, defaultdict
from pathlib import Path
from subprocess import run
import re, ast

def cut(t,x):
    return frozenset(w for w in t if x not in w)

def rename(t,src,dst,rev=False):
    key=str.maketrans(src,dst)
    return frozenset(w.translate(key)[::-1 if rev else 1] for w in t)

def verify(t,absent):
    assert len(t)==326+len(absent) and '' in t and t.isdisjoint(absent)
    for x in '012345':
        rhs=Counter(''.join(p) for n in range(6)
                    for p in permutations('012345'.replace(x,''),n))
        rhs.update(w.replace(x,'') for w in absent)
        assert Counter(w.replace(x,'') for w in t)==rhs

source=Path("Cleap/Tests/REP219Tables.lean").read_text()
faces=[]
words=sorted(''.join(p) for n in range(7) for p in permutations('012345',n))
for f in source.split('def forty :')[1].split('def pairs')[0].split('⟨')[1:]:
    bits=int(re.search(r'0x[0-9a-f]+',f)[0],16)
    t=frozenset(w for i,w in enumerate(words) if bits>>i&1)
    verify(t,['012',''.join(re.search(r'\[([0-5, ]+)\]',f)[1].split(', '))])
    faces.append(t)
qs=ast.literal_eval(source.split('def quads :')[1].split(':=')[1].split('/--')[0].strip())
assert len(faces)==40 and len(qs)==48
names=['012345','012346','012563','012564']
def parts(q):
    return [rename(faces[j],'012345',s) for j,s in zip(q,names)]

single=[]
for line in run(['./all'],input='0123\n',capture_output=True,text=True,check=True).stdout.splitlines():
    t=frozenset(line.split())|{''}
    verify(t,['0123'])
    single.append(t)
assert len(set(single))==len(single)==30
def extend(i):
    index=defaultdict(set)
    for p in permutations('3456'):
        for rest in permutations('012'.replace(i,'')):
            for t in single:
                h=rename(t,'012345',''.join(p+rest))
                index[tuple(cut(h,x) for x in '6543')].add((''.join(p),h))
    out={}
    for q in qs:
        opts=index[tuple(cut(t,i) for t in parts(q))]
        assert len(opts)<=1
        if opts:out[q]=next(iter(opts))
    return out

a,b=extend('0'),extend('2')
assert a.keys()==b.keys() and len(a)==16
unions=set()
for q,(w,h) in a.items():
    v,k=b[q]
    assert v==w and cut(h,'2')==cut(k,'0')
    unions.add(h.union(k,*parts(q)))
print('surviving quadruples',sorted(a))

def projections(w):
    return {w.replace(x,'') for x in w}
def contradiction(t):
    used=set()
    for d,target in [('653410','6523410'),('465231','0465231'),
                     ('605231','6405231'),('643521',None)]:
        x,=set('0123456')-set(d)
        if x=='1' or d in t or d in used:return False
        ways=[d[:k]+x+d[k:] for k in range(7)]
        if [p for p in ways if projections(p).isdisjoint(t|used)]!=([target] if target else []):
            return False
        if target:used.update(projections(target))
    return True

base,=[t for t in unions if contradiction(t)]
assert len(base)==1241
orbit=set()
for i,j,k,r in product(range(2),repeat=4):
    x,y=('34','43')[i],('56','65')[j]
    dst=('210' if r else '012')+(y+x if k else x+y)
    orbit.add(rename(base,'0123456',dst,r))
assert len(orbit)==16 and orbit==unions
print('representative',[(q,w) for q,(w,h) in a.items() if h.union(b[q][1],*parts(q))==base])
```
