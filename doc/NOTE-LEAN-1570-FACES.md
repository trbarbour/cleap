# Six-field faces with two absent words

31 December 2026 · [Review](REVIEW-LEAN-AFTER-1570.md) · [Proof assignments](TASK-LEAN-AFTER-1570.md#seven-fields)

**Experimental result.** Applying just the tests below to the 16,514 patterns of [REP186A](reports/REPORT-REP186A.md) leaves 6,490. The group with at most two faces covered by REP152 falls from 5,186 to 117. No proof of these exclusions in Lean is claimed. The rest of the note gives a replay including negative and positive cases. It uses no Lean solver or generated tables.

## Reduction

A field is in zero to four of the four absent words. Call the number of fields in at least three words k. Those are the k faces with at most one surplus word. Look instead at a field in **exactly two** words. Its six-field face has the other two as surplus words p and q. Restriction preserves absence. The face contains the empty tail and has no repeated tails.

For each deleted letter x and each word v over the other five letters we need exactly

    1 + [erase x p = v] + [erase x q = v]

tails that become v. This is a system of 1,956 equations in 1,957 zero-or-one variables. Set the empty tail to one and p and q to zero. At each equation subtract the selected contributions. Refuse a negative remainder or one above the number of undecided variables. At either endpoint fix every undecided variable of the equation. Otherwise branch both ways on a variable in a smallest open equation. A positive leaf sets any unused variables to zero. The replay treats a node cutoff as unresolved and refuses to count it as exclusion.

Rename the first word to 012… in its own order. In the second word, name new fields in order of appearance. For lengths a,b and intersection c there are choose(a,c) × choose(b,c) × c! cases. Keep both orders of equal lengths as covered by this enumeration. The selected groups below target short words. Among the 5,186 patterns, 5,181 have a field in exactly two words. The five exceptions have two common fields and five columns of weight at most one. The replay puts no condition on untested groups.

| Lengths | Shared fields | Cases | Feasible second words |
| --- | ---: | ---: | --- |
| 3,3 | 0 | 1 | 345 |
| 3,3 | 1 or 2 | 27 | none |
| 3,4 | 1, 2 or 3 | 72 | none |
| 3,5 | 2 | 60 | 01345, 10345, 34512, 34521 |
| 3,5 | 3 | 60 | 01234, 12034, 20134, 21034, 34012, 34120, 34201, 34210 |
| 4,4 | 2 | 72 | 4052, 1435 |
| 4,4 | 3 | 96 | none |
| 4,4 | 4 | 24 | 1032 |

The search visited 2,602,588 nodes. All 412 cases finished. A separate Python check rebuilt every deletion multiset from the 16 positive witnesses of 328 tails each. Negative results depend on the search and need kernel certificates. In particular, the disjoint 3,3 case **does** have a witness. Do not exclude all triples in pairs.

## From local tests to pattern counts

For each pattern discard it if any tested face has no allowed order. Then try one common order for each absent word, shared by all tested faces. A face that works separately may require a different order of a shared word. Unconstrained words need no enumeration.

| Stage by k | 0 | 1 | 2 | 3 | 4 | 5 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| REP186A filters | 227 | 1,350 | 3,609 | 4,911 | 3,787 | 2,630 | 16,514 |
| Local impossibility | 0 | 4 | 132 | 1,321 | 2,734 | 2,414 | 6,605 |
| Common word orders | 0 | 3 | 114 | 1,257 | 2,702 | 2,414 | 6,490 |

These are patterns up to field names with four labelled list positions. The last row still ignores whether the **tails** in different faces agree. It also omits the unproved REP186 join filter. Intersect actual survivor sets before claiming a combined reduction. A local witness never supplies a seven-field completion by itself.

## Replay

In a fresh directory save the three blocks below as `pairs.py`, `faces.cpp` and `verify.py` respectively. Run with assertions enabled. The search wrote only temporary data, which is deliberately omitted from this PR.

```sh
python3 pairs.py >input
g++ -O3 -std=c++20 faces.cpp -o faces
./faces <input >results 2>witnesses
python3 verify.py
```

### Pair representatives

```python
import itertools as it
for a,b,c in [(3,3,0),(3,3,1),(3,3,2),(3,4,1),(3,4,2),(3,4,3),(3,5,2),(3,5,3),(4,4,2),(4,4,3),(4,4,4)]:
 for shared in it.combinations(range(a),c):
  for t in it.permutations([*shared,*range(a,a+b-c)]):
   if list(x for x in t if x>=a)==list(range(a,a+b-c)):print('0123'[:a],''.join(map(str,t)))
```

### Search

```cpp
// Six fields. Input is one pair of absent words per line.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

vector<string> words;
map<string,int> indexOf;
vector<vector<int>> demands, options;
long long nodes;

void generate(string w) {
    words.push_back(w);
    for (char x='0'; x<'6'; ++x)
        if (w.find(x)==string::npos) generate(w+x);
}

struct State {
    signed char need[1956], available[1956], selected[1957];
};

bool mark(State& s, int r, int value, vector<int>& pending) {
    if (s.selected[r]) return s.selected[r]==value;
    s.selected[r]=value;
    for (int c: demands[r]) {
        int a=--s.available[c];
        int b=(s.need[c]-=(value==1));
        if (b<0 || b>a) return false;
        if (a && (a==b || !b)) pending.push_back(c);
    }
    return true;
}

bool assignRow(State& s, int r, int value) {
    vector<int> pending;
    if (!mark(s,r,value,pending)) return false;
    while (!pending.empty()) {
        int c=pending.back();
        pending.pop_back();
        if (!s.available[c]) continue;
        int v=s.need[c] ? 1 : -1;
        for (int a: options[c])
            if (!s.selected[a] && !mark(s,a,v,pending)) return false;
    }
    return true;
}

int solve(State& s) {
    if (++nodes>100000) return -1; // unresolved
    int best=-1, fewest=99;
    for (int c=0;c<1956;++c)
        if (s.need[c] && s.available[c]<fewest) {
            best=c;
            fewest=s.available[c];
            if (fewest==2) break;
        }
    if (best<0) {
        for (int i=0;i<1957;++i) if (s.selected[i]==1) cerr<<words[i]<<",";
        cerr<<'\n';
        return 1;
    }
    int r=-1;
    for (int a: options[best]) if (!s.selected[a]) { r=a; break; }
    assert(r>=0);
    for (int v: {1,-1}) {
        State next=s;
        if (assignRow(next,r,v)) {
            int answer=solve(next);
            if (answer!=0) return answer;
        }
    }
    return 0;
}

int main() {
    generate("");
    sort(words.begin(),words.end(),[](const string& a,const string& b) {
        return a.size()==b.size() ? a<b : a.size()<b.size();
    });
    demands.resize(words.size());
    map<pair<char,string>,int> id;
    for (int i=0;i<int(words.size());++i) {
        indexOf[words[i]]=i;
        for (char x='0';x<'6';++x) {
            string t=words[i];
            erase(t,x);
            auto [it,fresh]=id.emplace(make_pair(x,t),options.size());
            if (fresh) options.emplace_back();
            demands[i].push_back(it->second);
            options[it->second].push_back(i);
        }
    }
    assert(words.size()==1957 && options.size()==1956);
    string p,q;
    while (cin>>p>>q) {
        State s{};
        for (int c=0;c<1956;++c) {
            s.available[c]=options[c].size();
            s.need[c]=1;
        }
        for (auto w: {p,q}) for (int c: demands[indexOf.at(w)]) ++s.need[c];
        nodes=0;
        int answer=0;
        if (assignRow(s,0,1) && assignRow(s,indexOf.at(p),-1)
                             && assignRow(s,indexOf.at(q),-1)) answer=solve(s);
        cout<<p<<" "<<q<<" "<<answer<<" "<<nodes<<'\n';
    }
}
```

### Witness and compatibility checks

```python
import itertools as it
from collections import Counter, defaultdict
cases=defaultdict(set)
seen=Counter()
with open('witnesses') as stream:
    for line in open('results'):
        a,b,f,n=line.split()
        assert f in ['0','1']
        group=(len(set(a)&set(b)),len(a),len(b))
        seen[group]+=1
        if f=='1':
            cases[group].add(b)
            tails=next(stream).strip().split(',')[:-1]
            assert '' in tails and a not in tails and b not in tails
            assert len(tails)==len(set(tails))==328
            for x in '012345':
                fields='012345'.replace(x,'')
                want=Counter(''.join(w) for k in range(6)
                             for w in it.permutations(fields,k))
                want.update([a.replace(x,''),b.replace(x,'')])
                assert Counter(w.replace(x,'') for w in tails)==want
    assert next(stream,None) is None
assert sum(seen.values())==412 and sum(map(len,cases.values()))==16

def label(a,b):
    names=list(a)
    for x in b:
        if x not in names: names.append(x)
    return ''.join(str(names.index(x)) for x in b)

def consistent(rows,edges,order,chosen):
    if len(chosen)==len(order): return True
    i=order[len(chosen)]
    for w in it.permutations(rows[i]):
        q={**chosen,i:w}
        if all(label(q[j],q[k]) in valid for (j,k),valid in edges.items()
               if j in q and k in q) and consistent(rows,edges,order,q):
            return True
    return False

counts=[Counter() for _ in range(3)]
for p in it.combinations_with_replacement(range(16),7):
    k=sum(x.bit_count()>=3 for x in p)
    if k>5 or p.count(15)>3: continue
    rows=[tuple(i for i,m in enumerate(p) if m>>j&1) for j in range(4)]
    size=list(map(len,rows))
    if min(size)<3 or size.count(7)>2: continue
    edges={}
    for x in set(p):
        miss=sorted((i for i in range(4) if not x>>i&1),key=size.__getitem__)
        if len(miss)==1 and size[miss[0]]<4: break
        if len(miss)!=2: continue
        i,j=miss
        if size[i]==3 and rows[i]==rows[j]: break
        group=(len(set(rows[i])&set(rows[j])),size[i],size[j])
        if group in seen: edges[i,j]=cases[group]
    else:
        counts[0][k]+=1
        if not all(edges.values()): continue
        counts[1][k]+=1
        order=sorted(set(it.chain.from_iterable(edges)),key=size.__getitem__)
        if consistent(rows,edges,order,{}): counts[2][k]+=1
for c in counts: print(sum(c.values()),[c[i] for i in range(6)])
```
