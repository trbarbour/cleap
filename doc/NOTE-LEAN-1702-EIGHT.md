# Eight short-word classes after #1702

[Review](REVIEW-LEAN-AFTER-1702.md) · [Proof assignments](TASK-LEAN-AFTER-1702.md#dispatch) · [Base #1761](https://github.com/trbarbour/cleap/tree/ab819a023895d5cc5451345a831ba019b23b910b)

**Experimental result.** I find no completion in any of the eight classes below. Together with the reported REP196/204 and REP208 searches this suggests a lower bound of 6,401. The current Lean interval is **6,400–6,427**. This note supplies neither a certified elimination nor an upper construction. Check the inventory and each coverage argument independently.

## Why eight

Start from the REP197A script inventory, reconciled for short lists by [REP202](reports/REPORT-REP202.md). REP196 and [REP204](reports/REPORT-REP204.md) report negative searches on all 241 classes with two or more common fields. [REP208](reports/REPORT-REP208.md) reports negatives on all 275 classes with all lengths at least four. The overlap is 104 + 96 = 200. Their union thus covers 316 of 325. By pattern the overlap is 1,463 + 1,310, leaving 4,393 − 3,236 − 3,840 + 2,773 = 90. The nine classes have at most one common field and a word of length three. [REP203](reports/REPORT-REP203.md) shape B catches just one of these, 0146 / 2356 / 456 / 456 (six patterns). Its other exclusions already fall inside the union.

I checked this corner independently of the solver ledgers by counting sorted masks with the old order rules and star test. There were ten classes and 102 patterns before dropping REP202's one class, then nine and 90, then eight and 84. Adding the three new local order tests alone leaves all eight. The numbers below are supports. Distinct entries can have the same support and even the same order.

| ID | Four supports | Patterns | Test |
| --- | --- | ---: | --- |
| A | 1236 / 456 / 456 / 456 | 4 | omit 1 |
| B | 0123 / 456 / 456 / 456 | 4 | omit 0 |
| C | 01236 / 456 / 456 / 456 | 4 | omit 0 |
| D | 0126 / 3456 / 456 / 456 | 12 | omit 0 or 3 |
| E | 01456 / 2346 / 2356 / 456 | 12 | omit 0 |
| F | 01456 / 1236 / 23456 / 456 | 24 | omit 0, then compare two faces |
| G | 0123 / 01456 / 23456 / 456 | 12 | join all seven faces |
| H | 01236 / 01456 / 23456 / 456 | 12 | five faces suffice |

## Counts and compatibility

A face omitting x retains the tails and absent words **not containing x**. For each remaining letter y, deleting y from the selected tails must give every repetition-free word on the other letters once, plus the multiset obtained by deleting y from the retained absent words. This follows by applying the original demand equation only to demands avoiding x. Include the empty tail. Forbid every absent word as a tail. Keep multiplicities in the right side. The search imposes no linear order on field pairs, so a three-cycle remains possible.

For a six-field face enumerate 1,957 Boolean variables and 1,956 exact cardinality equations. Propagate whenever an equation needs all or none of its free variables. Otherwise branch on both values of a free word. Normalise absent words by first occurrence after trying permutations of the list entries and simultaneous reversal. I initially fixed the first word while keeping all other supports fixed. This lost cases. Vary **every** order first, then quotient by simultaneous renaming, reversal and permutation of entries. The replay below does so. The 3/4/5 case grows from 360 to 2,160 representatives.

For A–C the only obstruction needed is three words on the same triple. D admits two different local tests. E has two four-letter words sharing three fields, with the short word using the two private fields and one shared field. The six-field tests have these results.

| Case | Supports after renaming | Representatives | Tables |
| --- | --- | ---: | ---: |
| A–C | 012 / 012 / 012 | 7 | 0 |
| D omitting 0 | 0123 / 123 / 123 | 42 | 0 |
| D omitting 3 | 0123 / 345 / 345 | 24 | 0 |
| E | 0123 / 0134 / 243 | 444 | 0 |
| F | 1236 / 23456 / 456 | 2,160 | 4 |

For F normalise the short word to 012, the four-letter word to q and the five-letter word retained in the face to r. Call the omitted field 6. Write a,b for the two letters of r outside 012 and c for the unique letter of q outside r. The other long support is 012c6. All remaining support information is determined, so renaming these three words simultaneously loses no completions. Reversal must apply to the entire candidate.

| Normalised absent words | Joined pairs of faces omitting a and b | After one further face |
| --- | ---: | ---: |
| 012 / 01234 / 5243 | 2 | 0 |
| 012 / 0345 / 35120 | 0 | 0 |
| 012 / 0345 / 43120 | 0 | 0 |
| 012 / 21034 / 4305 | 2 | 0 |

The further face omits the least letter of 012 outside q. It lacks just q, **in that order**. Compare its three intersections. This last step is essential. In the earlier incomplete enumeration only the third row appeared.

For G and H put the ordered short word at 012. The two long supports containing it are 01234 and 01256. The last support is 3456 for G, or 3456 with one of 0,1,2 for H. Use [REP194](reports/REPORT-REP194.md) for each long order with the short word, allowing both names for the two fresh letters. For each side I obtain 40 tables and 72 ordered pairs agreeing on the shared restriction with the same absent order. The two sides yield 48 compatible quadruples. For H even one more face omitting a noncommon member of 012 leaves no choice for each of the three possible common letters.

For G, requiring the same order on 3456 and agreement on every intersection yields 128 choices with 16 distinct unions of proper tails. A six-letter demand already served by a proper tail must receive no further tail. Each other such demand needs exactly one, since all four absent words are shorter. A full permutation covers its seven deletions. Remove every permutation hitting an already served demand and solve exact cover on the remainder. None of the unions extends. This is a useful separate proof obligation even after proving all the face lemmas.

## Replay

The following blocks are independent of any Lean installation. Use the first from the repository root with Python 3 and the pinned scripts. For the face search put the second and third blocks together in an empty directory as replay.cpp and replay.py. Run `g++ -std=c++20 -O3 replay.cpp -o all` and `python3 replay.py` with assertions enabled. The last two blocks need only the standard libraries and GCC. Allow several minutes. All reported positives are checked by direct projection counts. The negative answers rely on the implementation. A positive six-field control and an impossible repeated triple are included. For G, a FOUND line would contradict the reported result.

### Corner inventory

```python
import sys
sys.path.insert(0, "scripts")
from rep203.count import shapes,left
from counts import allowed,canon,faced,rows
from collections import Counter
from itertools import combinations_with_replacement
def words(c):
 return [''.join(str(i) for i in range(7) if v>>i&1) for v in rows(c)]
def show(s):print(len(s),sum(size[c] for c in s))
size=Counter(canon(p) for p in combinations_with_replacement(range(16),7) if p.count(15)<=1 and sum(map(faced,p))<=5 and allowed(p) and min(r.bit_count() for r in rows(p))==3)
s={c for c in size if left.both.fits(c,{}) and not left.starry(c)}
show(s)
s.discard(canon((3,3,5,6,13,14,15)))
show(s)
for c in sorted(s): print(words(c),size[c],shapes(c),c)
s={c for c in s if not shapes(c)}
show(s)
for key,ws in [((4,5,3),'02345 04512 04521 12453 21045 21453 45013 45321'),((4,5,4),'01432 10423 02341 24013 04321 21043 12304 43012'),((5,5,5),'abedc cbade acbed badce aecdb dbcae badec baecd bcaed cabed bdeac cdaeb ceabd daebc')]:
 left.both.RULES[key]={tuple(int(x) if x.isdigit() else ord(x)-97 for x in w) for w in ws.split()}
 s={c for c in s if left.both.fits(c,{})}
 show(s)
```

### Six-field search

```cpp
// Enumerate all six-field tables for one multiset of absent words per line.
#include <bits/stdc++.h>
using namespace std;
vector<string> words;
map<string,int> indexOf;
map<pair<char,string>,int> demands;
vector<int> serves[1957], choices[1956], trail;
int need[1956], room[1956], value[1957];

void generate(string w) {
    indexOf[w] = words.size();
    words.push_back(w);
    for(char c='0';c<'6';++c)
        if(w.find(c)==string::npos) generate(w+c);
}

bool assignWord(int i,int b) {
    if(value[i]>=0) return value[i]==b;
    trail.push_back(i);
    value[i]=b;
    for(int d:serves[i]) {need[d]-=b; --room[d];}
    for(int d:serves[i]) {
        if(need[d]<0 || need[d]>room[d]) return false;
        if(!need[d] || need[d]==room[d])
            for(int j:choices[d])
                if(value[j]<0 && !assignWord(j,need[d]>0)) return false;
    }
    return true;
}

void search() {
    int best=100,k=-1;
    for(int d=0;d<1956;++d) if(room[d]) {
        int cost=room[d]+(need[d]>1 && room[d]-need[d]>1 ? 10 : 0);
        if(cost<best) {best=cost; k=d;}
        if(best==2) break;
    }
    if(k<0) {
        for(int i=0;i<1957;++i) if(value[i]==1) cout<<words[i]<<" ";
        cout<<"\n";
        return;
    }
    size_t checkpoint=trail.size();
    for(int v:choices[k]) if(value[v]<0) {
        for(int b:{1,0}) {
            if(assignWord(v,b)) search();
            while(trail.size()>checkpoint) {
                int i=trail.back();
                trail.pop_back();
                for(int d:serves[i]) {need[d]+=value[i]; ++room[d];}
                value[i]=-1;
            }
        }
        return;
    }
    abort();
}

int main() {
    generate("");
    for(int i=0;i<1957;++i) for(char c='0';c<'6';++c) {
        string u=words[i];
        erase(u,c);
        int d=demands.emplace(make_pair(c,u),int(demands.size())).first->second;
        serves[i].push_back(d);
        choices[d].push_back(i);
    }
    assert(words.size()==1957 && demands.size()==1956);
    string line;
    while(getline(cin,line)) {
        trail.clear();
        fill(begin(value),end(value),-1);
        for(int d=0;d<1956;++d) {need[d]=1; room[d]=choices[d].size();}
        stringstream in(line);
        string w;
        vector<int> absent;
        while(in>>w) {
            int i=indexOf.at(w);
            absent.push_back(i);
            for(int d:serves[i]) ++need[d];
        }
        bool ok=assignWord(0,1);
        for(int i:absent) if(ok) ok=assignWord(i,0);
        if(ok) search();
    }
}
```

### Orders, joins and completion

```python
from itertools import permutations, product
from collections import Counter
from subprocess import run
from functools import lru_cache

@lru_cache(None)
def tables(s):
    out = run(['./all'], input=s+'\n', capture_output=True, text=True, check=True)
    result = []
    for line in out.stdout.splitlines():
        t = frozenset(line.split()) | {''}
        assert len(t) == 326 + len(s.split()) and not t.intersection(s.split())
        for c in '012345':
            rhs = Counter(''.join(p) for n in range(6)
                          for p in permutations('012345'.replace(c,''),n))
            rhs.update(w.replace(c,'') for w in s.split())
            assert Counter(w.replace(c,'') for w in t) == rhs
        result.append(t)
    return result

assert tables('012 01234') and not tables('012 012 012')
def normal(ws):
    letters = list(dict.fromkeys(''.join(ws)))
    return ' '.join(''.join(str(letters.index(x)) for x in w) for w in ws)

survivors = []
for parts in [('012','012','012'), ('0123','123','123'), ('0123','345','345'),
              ('0123','0134','243'), ('1236','23456','456')]:
    seen = set()
    for rest in product(*(permutations(p) for p in parts)):
        ws = [''.join(p) for p in rest]
        seen.add(min(normal(v) for u in permutations(ws)
                     for v in (u,[w[::-1] for w in u])))
    survivors = [(s,t) for s in sorted(seen) for t in tables(s)]
    print(parts, len(seen), [s for s,t in survivors], flush=True)

W = '01234 12034 20134 21034 34012 34120 34201 34210'.split()
def opts(a,b):
    return [w.translate(str.maketrans('34',u)) for w in W for u in (a+b,b+a)]

Q=[(w,t) for w in opts('3','4') for t in tables('012 '+w)]
print('six',len(Q))
def mapto(t,p):return frozenset(w.translate(str.maketrans('345',p)) for w in t)
def cut(t,x):return frozenset(w for w in t if x not in w)
def pairs(x,y,z,t):
 return [(w,a,b) for w,h in Q for v,k in Q if v==w and cut(h,'5')==cut(k,'5') for a,b in [(mapto(h,x+y+z),mapto(k,x+y+t))]]
P=pairs('3','4','5','6')
R=pairs('5','6','3','4')
print('pairs',len(P))
L=[(w,v,a,b,c,d) for (w,a,b),(v,c,d) in product(P,R) if cut(a,'4')==cut(c,'6') and cut(a,'3')==cut(d,'6') and cut(b,'4')==cut(c,'5') and cut(b,'3')==cut(d,'5')]
print('joins',len(L))
for s,t in survivors:
    p,q,r = s.split()
    assert p=='012'
    if len(q)==5: q,r=r,q
    a,b=sorted(set(r)-set(p))
    c,=set(q)-set(r)
    def rename(h):
        return frozenset(w.translate(str.maketrans('3456',a+b+c+'6')) for w in h)
    matches=sum(cut(rename(u),'6')==cut(t,b) and cut(rename(v),'6')==cut(t,a)
                for _,u,v in R)
    print('F',s,matches)
    i=min(set(p)-set(q))
    left=0
    for _,u,v in R:
        if cut(rename(u),'6')!=cut(t,b) or cut(rename(v),'6')!=cut(t,a):continue
        for suffix in permutations(sorted(set('0123456')-set(i+q))):
            key=str.maketrans('012345',q+''.join(suffix))
            for table in tables('0123'):
                h=frozenset(x.translate(key) for x in table)
                if cut(h,'6')==cut(t,i) and cut(h,b)==cut(rename(u),i) and cut(h,a)==cut(rename(v),i):left+=1
    print('F with one single',left)
from collections import defaultdict
@lru_cache(None)
def one(length):
 base=tables('012345'[:length])
 print('single',length,len(base))
 return base
@lru_cache(None)
def choices(common,i):
 out=defaultdict(list)
 for p in permutations(common+'3456'):
  for suffix in permutations(sorted(set('012')-set(i+common))):
   key=str.maketrans('012345',''.join(p+suffix))
   for table in one(len(p)):
    t=frozenset(x.translate(key) for x in table)
    out[tuple(cut(t,x) for x in '6543')].append((''.join(p),t))
 return out
def full(T):
 fields='0123456'
 cols={(x,''.join(p)):set() for x in fields for p in permutations(fields.replace(x,'')) if ''.join(p) not in T}
 rows={}
 for a in permutations(fields):
  p=''.join(a)
  ds=[(x,p.replace(x,'')) for x in fields]
  if all(d in cols for d in ds):
   rows[p]=ds
   for d in ds:cols[d].add(p)
 if any(not r for r in cols.values()):return None
 stack=[]
 def solve():
  if not cols:return True
  d=min(cols,key=lambda x:len(cols[x]))
  for p in sorted(cols[d]):
   gone={x:cols.pop(x) for x in rows[p]}
   undo=[]
   for q in set.union(*gone.values()):
    for x in rows[q]:
     if x in cols:cols[x].remove(q);undo.append((x,q))
   stack.append(p)
   if solve():return True
   stack.pop()
   for x,q in undo:cols[x].add(q)
   cols.update(gone)
  return False
 if solve():return T|set(stack)
for common in ['','0','1','2']:
 N=0;U=set();M=0
 for w,v,*ts in L:
  opts=[choices(common,i).get(tuple(cut(z,i) for z in ts),[]) for i in '012' if i!=common]
  M+=len(opts[0])
  for selection in product(*opts):
   if common:continue
   (x,e),(y,f),(z,g)=selection
   if x==y==z and cut(e,'1')==cut(f,'0') and cut(e,'2')==cut(g,'0') and cut(f,'2')==cut(g,'1'):
    N+=1
    T=frozenset.union(e,f,g,*ts)
    U.add(T)
    sol=full(T)
    if sol: print('FOUND',w,v,x,len(sol));exit()
 print(common,'one',M,'all',N,'unique',len(U))
```
