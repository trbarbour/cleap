# One extra tail on seven letters

[Review](REVIEW-LEAN-AFTER-867.md) · [Tasks](TASK-LEAN-AFTER-867.md) · [Previous enumeration](https://github.com/trbarbour/cleap/blob/e7461db776dd6cfdf2cc64f9dc4eb69f01c8fcfb/doc/NOTE-SEVEN-FIELDS.md)

**Question.** Can 1,958 tails suffice when seven fields remain? The following reduction leaves one very different search. It is a hand argument with finite computations, open for independent verification. It does **not** raise the lower bound.

## The seven extra projections fit one word

Assume REP46's conditions, including the empty word. We may consider a set of injective words. Dropping an exact repeat would give a tight cover, already excluded by the combined REP61 and REP62 argument. Write Dᵢ for erasing letter i. There are 1,957 injective words over the six other letters. Thus Dᵢ of our family, counted with multiplicity, contains every one once and just one extra copy of some word uᵢ.

Erase j as well. In the once-each part a target v on the remaining five letters occurs |v|+2 times, from v and every insertion of j. This number is independent of deletion order. Subtracting these common multiplicities gives Dⱼ uᵢ = Dᵢ uⱼ. Consequently there is one injective word w with Dᵢ w = uᵢ for every i. Read membership and each pair's orientation in any projection retaining the relevant letters. The overlap equation makes these choices agree. Every triple survives in some projection, giving transitivity. This construction recovers even an empty support.

If w is present and nonempty, remove it. The remaining table has the empty tail and each deletion is bijective. That contradicts the seven-field obstruction. Two cases remain.

## Case A. The extra word is absent

Let W be its support. A missing singleton cannot give two preimages of the empty projection. A missing pair would require a singleton as well as the reversed pair for a duplicate one-letter projection. Singletons collide with the empty word under their own deletion, whose extra projection in this case has length one. Thus |W| ≥ 3.

For each i in W, **discard** all words containing i. This leaves a tight six-table. Indeed for any other deletion j its unique surplus Dⱼ w contains i and disappears. All these tables agree on intersections. Pairs orient the letters. Every triangle except possibly W itself lies in some such table. Thus the orientation is transitive unless W is exactly a cyclic triple. In that case each outside letter must precede all three or follow all three, since a split creates another cycle. Relabel the consecutive block to orient it as a→b→c→a in local names.

I reran the previous enumeration. Using the six normalized tables, compatible restrictions number 110 for ordered triples, 100 for cyclic triples, two for four letters and zero for larger supports, summed over positions. I tried all orders of w for each surviving boundary. The residual search found no completion. This makes **1,308** boundary and word combinations (210·6 + 2·24). A verified exhaustive checker would be stronger than this computation.

## Case B. The extra word is empty

It is present. Removing it leaves a table with bijective deletions **without the empty word**. Conversely such a table on seven letters gives a solution on adding the empty word, since all singletons must occur. No pairs occur. Every triple carries two opposite full words, since both orientations on every subpair must occur once after deletion. The increasing-pair normalization of REP61 does not apply.

In the previous enumeration replace the starting tables by the three choices `{a,b,c,t,reverse(t)}` for t in abc, acb, bac. I obtained 42 labeled tables on four letters and 9,348 on five. I stopped the naive extension here. Use isomorphisms or a direct constraint search before constructing larger tables. A positive example on seven would attain the lower endpoint and make further exclusion unnecessary.

## Reproduce case A

Run the first Python block of the previous enumeration, then this continuation in the same interpreter. Each fixed face uses the order induced after omitting its letter. For the cyclic triple the middle omission reverses the other two. F fixes the words missing at least one member of W. Each residual equation demands one cover plus the indicated duplicate, less any already fixed word. Selecting a variable subtracts one in every incident equation. Propagate empty and full quotas, then branch both ways. The larger supports were also checked separately by joining faces alone. Treat the program as untrusted and keep the distinction between a run and an exhaustiveness proof.

```python
import itertools as it
T = tables
s = 'abcdefg'
def sols(W,F,w):
 # columns for all words containing W except w and residual rows
 R={}
 for u in words:
  for c in s:
   if c in u or not W<=set(u+c):continue
   n=1+(u==w.replace(c,''))-(u in F)
   L=set()
   if W<=set(u) and u!=w:L.add(u)
   for j in range(len(u)+1):
    p=u[:j]+c+u[j:]
    if p!=w:L.add(p)
   R[c,u]=(n,L)
 def run(R):
  V={}
  for key,(n,L) in R.items():
   for p in L:V.setdefault(p,[]).append(key)
  def solve(stack):
   undo=[]
   while stack:
    r=stack.pop()
    n,L=R[r]
    if n<0 or n>len(L):break
    if n and n!=len(L):continue
    for p in list(L):
     b=int(n>0)
     undo.append((p,b))
     for j in V[p]:
      m,Z=R[j];Z.remove(p);R[j]=(m-b,Z);stack.append(j)
   else:
    r=min((j for j in R if R[j][1]),key=lambda j:len(R[j][1]),default=None)
    if r is None:return True
    p=min(R[r][1])
    j=len(R);V[p].append(j)
    for b in [0,1]:
     R[j]=(b,{p})
     if solve([j]):return True
    V[p].pop();del R[j]
   for p,b in reversed(undo):
    for j in V[p]:
     m,Z=R[j];Z.add(p);R[j]=(m+b,Z)
   return False
  return solve(list(R))
 return run(R)
words=[''.join(p) for k in range(8) for p in it.permutations(s,k)]

def go(F,W,cyclic):
 if len(F)==len(W):
  yield frozenset.union(*F.values());return
 i=W[len(F)]
 a=s.replace(i,'')
 if cyclic and i==W[1]:a=a.replace(W[0]+W[2],W[2]+W[0])
 for t in T:
  g=frozenset(''.join(a[ord(c)-97] for c in w) for w in t)
  if all({w for w in g if j not in w}=={w for w in F[j] if i not in w} for j in F):yield from go({**F,i:g},W,cyclic)
for k in (7,6,5,4,3):
 for U in it.combinations(s,k):
  W=''.join(U)
  for cyclic in ([False,True] if k==3 and W in s else [False]):
   fs=list(go({},W,cyclic))
   if fs:print(W,cyclic,len(fs),flush=True)
   for F in fs:
    for p in it.permutations(W):
     if sols(set(W),F,''.join(p)):raise AssertionError((W,p))
```
