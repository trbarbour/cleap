"""Matched outcomes and a separate row/class model of the chosen split."""
import csv
import importlib.util
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True


def load(name):
    spec = importlib.util.spec_from_file_location(name+'_run', Path(__file__).resolve().parents[1]/name/'run.py')
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


r = load('ca38k')
g = load('ca37g')


def examples():
    for width,depth,label in [(3,1,'explicit'),(3,3,'aliases'),(20,1,'free')]:
        bs = tuple(r.chained(width,depth,lambda base: (r.fixed(base+width-1,x),)) for x in [0,1,0,1])
        yield label,[r.new_account(r.new_family(width,bs),False)]
    yield 'spans',[r.new_account(r.new_family(1,tuple(r.new_block(1,(0,),s) for s in
                         [(r.fixed(0,0),),(r.fixed(0,1),),()])),True)]


def jobs():
    yield from examples()
    yield from r.fresh()
    yield 'held out',list(r.held_out(random.Random(3703),300))


def split(f):
    def bit(b,i):
        return next((c.bit for c in b.says if hasattr(c,'bit') and c.name==b.selected[i]),None)
    for i in range(f.positions):
        values = [bit(b,i) for b in f.blocks]
        if set(values)=={0,1}:
            sides = tuple(r.new_family(f.positions,tuple(b for b,x in zip(f.blocks,values,strict=True) if x==k))
                          for k in (0,1))
            return [1,f.positions-1-i,*(len(s.blocks) for s in sides)],sides
    return [0],()


def count(of,c):
    m = g.Model(of)
    m.high = min(m.high,1<<of.family.positions)
    if m.low<m.high:
        while m.number is None and len(m.paid)<c:
            m.solve()
        m.look()
    return [m.low,m.high,len(m.paid)]


def lines(batch,c,mode):
    return ''.join(mode+r.request(r.OPTION,a.family,c)[1:]+'\n' for a in batch)


def ask(batch,c,mode):
    p = subprocess.run([sys.argv[1]],input=lines(batch,c,mode),capture_output=True,text=True,
                       check=True,timeout=180)
    return [list(map(int,x.split())) for x in p.stdout.splitlines()]


def check(of,c,route,d,s,h,m):
    f = of.family
    predicted,sides = split(f)
    assert route==predicted,(f,predicted,route)
    assert d==count(of,c),(f,c,d,count(of,c))
    if sides:
        a,b = [r.new_account(side,False) for side in sides]
        assert of.union==a.union+b.union
        l,u,p = count(a,c)
        x,y,q = count(b,c-p)
        assert s==[l+x,min(1<<f.positions,u+y),p+q] and m==s
    else:
        assert s==d and m==h
    for l,u,p in [d,s,h,m]:
        assert l<=of.union<=u and p<=c
        if c==r.ENOUGH:
            assert l==u
    return Counter(split=route[0],**{mode+key:v for mode,(l,u,p) in zip('DSHM',[d,s,h,m],strict=True)
                                   for key,v in [('paid',p),('width',u-l)]})


def run():
    out = csv.writer(sys.stdout,lineterminator='\n')
    for j,(label,items) in enumerate(jobs()):
        for c in (10,40,r.ENOUGH):
            total = Counter()
            for i in range(0,len(items),50):
                batch = items[i:i+50]
                for of,*answers in zip(batch,*(ask(batch,c,w) for w in 'TDSHM'),strict=True):
                    total.update(check(of,c,*answers))
            if not j and c==10:
                out.writerow(['case','requests','credit',*total])
            out.writerow([label,len(items),c,*total.values()])
            sys.stdout.flush()


if __name__=='__main__':
    run()
