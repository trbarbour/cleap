#!/usr/bin/env python3
"""Step REP189: is there a balanced tree of one piece, if one run of x2 waits?

Weights are polynomials in x and y, as dictionaries from (i, j) to the factor of x^i y^j.
  s  the ends of the piece's own tree, a  those that stop (the others ask for x1)
  t  the runs of the part of x2, k  the one of them that waits, tau  what it leaves
By sections 2 and 4 of doc/reports/REPORT-REP189.md, with m the least term of a and A = (a / m)^2, balance says
  (tau - 1) * (A - s*k) = s*t - 1.
So tau is determined. The program divides, and looks if tau is a tree and if x2 is one that has the part.
Usage: one.py M T, for own trees with at most M ends and parts with at most T runs. No hit isn't a proof.
"""
import sys
def add(p,q,c=1):
    r=dict(p)
    for k,v in q.items():
        r[k]=r.get(k,0)+c*v
        if not r[k]: del r[k]
    return r
def mul(p,q):
    r={}
    for (a,b),v in p.items():
        for (c,d),w in q.items():
            k=(a+c,b+d); r[k]=r.get(k,0)+v*w
    return {k:v for k,v in r.items() if v}
def sh(p,k): return {(a+k[0],b+k[1]):v for (a,b),v in p.items()}
ONE={(0,0):1}
def trees(n):  # leaf polys with n leaves
    lev={frozenset(ONE.items())}
    out={1:lev}
    for m in range(2,n+1):
        new=set()
        for f in lev:
            p=dict(f)
            for k in p: new.add(frozenset(add(add(p,{k:1},-1),{(k[0]+1,k[1]):1,(k[0],k[1]+1):1}).items()))
        lev=new; out[m]=lev
    return out
def valid(p): # is p the leaf polynomial of a tree
    if any(v<0 for v in p.values()): return False
    if p==ONE: return True
    d=max(a+b for a,b in p); av={(0,0):1}
    for l in range(d+1):
        nx={}
        for k,v in av.items():
            r=v-p.get(k,0)
            if r<0: return False
            if r:
                for q in ((k[0]+1,k[1]),(k[0],k[1]+1)): nx[q]=nx.get(q,0)+r
        if any(a+b==l and (a,b) not in av for a,b in p): return False
        av=nx
    return not av
def div(p,q): # exact division, lowest lex term, q lowest coeff
    p=dict(p); r={}; lq=min(q); cq=q[lq]; mx=max(a for a,b in p)if p else 0; my=max(b for a,b in p) if p else 0
    while p:
        l=min(p); k=(l[0]-lq[0],l[1]-lq[1])
        if k[0]<0 or k[1]<0 or p[l]%cq or l[0]>mx or l[1]>my+9: return None
        c=p[l]//cq; r[k]=c; p=add(p,sh({a:b*c for a,b in q.items()},k),-1)
    return r
# A control: the division gives back a factor, and refuses what is none.
P,Q={(0,2):1,(1,1):2,(0,0):1},{(1,1):1,(0,1):-1,(0,0):1}
assert div(mul(P,Q),Q)==P and div(add(mul(P,Q),ONE),Q) is None
ML,TL=map(int,sys.argv[1:3])
S=trees(max(ML,TL)); n=0; hit=0
def subs(p):
    ks=list(p)
    def go(i):
        if i==len(ks): yield {}; return
        for r in go(i+1):
            for c in range(p[ks[i]]+1):
                q=dict(r); 
                if c:q[ks[i]]=c
                yield q
    return go(0)
for ns in range(2,ML+1):
  for sf in S[ns]:
    s=dict(sf)
    for a in subs(s):
        if not a: continue
        m=(min(i for i,j in a),min(j for i,j in a))
        if a.get(m)!=1: continue
        ap=sh(a,(-m[0],-m[1])); A=mul(ap,ap); na=sum(a.values())
        if na*na<=ns: continue
        # edges trivial
        if any((i==0)!=(j==0) for i,j in ap): continue
        for nt in range(1,TL+1):
            if (ns*nt-1)%(na*na-ns): continue
            for tf in S[nt]:
                t=dict(tf); P=add(mul(s,t),ONE,-1)
                for k in t:
                    n+=1
                    H=add(A,sh(s,k),-1)
                    if not H: continue
                    q=div(P,H)
                    if q is None: continue
                    tau=add(q,ONE)
                    if not valid(tau) or tau==ONE: continue
                    kap=(2*(k[0]+m[0]),2*(k[1]+m[1]))
                    B=mul(s,add(t,sh(q,k))); K=add(B,sh(q,kap),-1)
                    pi=(k[0]+2*m[0],k[1]+2*m[1])
                    ok=valid(K) and valid(add(add(K,sh(t,pi),-1),{pi:1}))
                    print("tau",valid(tau),"K",ok,"s",s,"a",a,"t",t,"k",k,"tau",tau,flush=True); hit+=ok
print("tried",n,"hits",hit)
