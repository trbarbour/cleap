"""Same CA37R regions, different direct workers. Check their replies against rows."""
import csv
import importlib.util
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('ca38h_run', Path(__file__).resolve().parents[1]/'ca38h/run.py')
assert spec and spec.loader
r = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = r
spec.loader.exec_module(r)


def path(n):
    # Consecutive edges along a simple Gray path share exactly one endpoint.
    width = n.bit_length()
    gray = [x^(x>>1) for x in range(n+1)]
    blocks = []
    for a,b in zip(gray,gray[1:]):
        same = tuple(r.fixed(i,a>>i&1) for i in range(width) if not (a^b)>>i&1)
        blocks.append(r.new_block(width,tuple(range(width)),same))
    return r.new_family(width,tuple(blocks))


def examples():
    f = r.new_family(2,(r.new_block(2,(0,1),(r.fixed(0,0),)),
                        r.new_block(2,(0,1),(r.fixed(1,1),)),r.new_block(1,(0,0),())))
    a = r.new_account(f,False)
    assert all(a.shared(pair)==1 for pair in [(0,1),(0,2),(1,2)]) and not a.shared((0,1,2))
    yield 'unknown positive',r.planes(2),0
    yield 'empty triple',f,0
    yield 'triple after pairs',f,3
    yield 'triple closed',f,4
    for count in (10,24):
        yield f'path {count}',path(count),0
    rings = next(x.family for x in r.earlier_loads() if x.name=='12 rings')
    yield '12 rings',rings,0
    yield '12 rings reversed',r.new_family(rings.positions,rings.blocks[::-1]),0
    yield '12 rings after 100',rings,100
    yield 'positive',r.planes(9),0


def reply(line,n):
    data = list(map(int,line.split()))
    client = data[:3]
    groups = []
    i = 3
    while i<len(data):
        size = data[i]
        places = tuple(reversed(data[i+1:i+1+size]))
        assert all(0<=x<n for x in places)
        i += 1+size
        l,h,k = data[i:i+3]
        i += 3
        groups.append((places,(l,h),data[i:i+k]))
        i += k
    assert i==len(data)
    return client,groups


def check(f,lines,turns):
    replies = [reply(line,len(f.blocks)) for line in lines]
    client,parts = replies[0]
    for old,groups in replies[1:]:
        assert client==old and [g[:2] for g in parts]==[g[:2] for g in groups]
    total = Counter(regions=len(parts),opened=0,pairs=0,triples=0,plain=0,paid=0,skipped=0)
    union = 0
    for (ps,bounds,raw),(_,_,plain),(_,_,blank) in zip(*(p for _,p in replies),strict=True):
        local = r.new_family(f.positions,tuple(f.blocks[i] for i in ps))
        of = r.new_account(local,False)
        union += of.union
        assert bounds[0]<=of.union<=bounds[1]
        if bounds[0]==bounds[1]:
            assert not raw and not plain and not blank
            continue
        _,got,entries = r.told_apart([0,0,0,*raw])
        known = frozenset(tuple(sorted(len(ps)-1-i for i in z)) for z in entries)
        assert not any(of.shared(z) for z in known)
        assert plain==blank
        for observed,zeros in [(got,known),(plain,frozenset())]:
            want = r.Count(of,zeros,bounds).turns(turns).told()
            assert observed[:6]==want[:6],(ps,bounds,observed,want,zeros)
        if turns==r.WHOLE:
            assert got[:2]==plain[:2]==[of.union]*2 and got[3]+got[5]==plain[3]
        total.update(opened=1,pairs=sum(len(z)==2 for z in known),triples=sum(len(z)==3 for z in known),
                     plain=plain[3],paid=got[3],skipped=got[5])
    assert union==r.new_account(f,False).union and client[0]<=union<=client[1]
    return total


def batch(items,turns):
    lines = [r.request(mode,f,turns,c) for f,c in items for mode in 'ZDB']
    p = subprocess.run([sys.argv[1]],input='\n'.join(lines)+'\n',text=True,capture_output=True,
                       check=True,timeout=120)
    out = p.stdout.splitlines()
    assert len(out)==len(lines)
    totals = Counter()
    for i,(f,_) in enumerate(items):
        totals.update(check(f,out[3*i:3*i+3],turns))
    return totals


def run():
    out = csv.writer(sys.stdout,lineterminator='\n')
    fields = 'regions opened pairs triples plain paid skipped'.split()
    out.writerow(['case','count','grant',*fields])
    jobs = [(name,[(f,c)]) for name,f,c in examples()]
    rng = random.Random(3915)
    jobs.append(('held out',[(a.family,rng.choice([0,3,10,30])) for a in r.held_out(rng,500)]))
    for name,items in jobs:
        for how,turns in [('ample',r.WHOLE),('split',((1,0),(1,2),(3,3)))]:
            t = sum((batch(items[i:i+50],turns) for i in range(0,len(items),50)),Counter())
            out.writerow([name,len(items),how,*(t[k] for k in fields)])
            sys.stdout.flush()


if __name__=='__main__':
    run()
