"""Compare final publication to a carried glance with the same poll schedule."""
import csv
import importlib.util
import random
import subprocess
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('ca38l_run', Path(__file__).resolve().parents[1] / 'ca38l/run.py')
assert spec and spec.loader
r = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = r
spec.loader.exec_module(r)

def pairs(texts):
    lines = [f'{s[0]} {mode} {s[2:]}' for s in texts for mode in [1,5]]
    result = subprocess.run([sys.argv[1]],input='\n'.join(lines)+'\n',text=True,
                            capture_output=True,check=True,timeout=300)
    out = result.stdout.splitlines()
    assert len(out)==len(lines)
    return zip(out[::2],out[1::2],strict=True)

def check(f,parts,engine,lines,counts,verify):
    a,b = (r.answer(line,len(parts)+1,True) for line in lines)
    assert a.seen[:-1]==b.seen[:-1] and a.end.own==b.end.own and r.work(a)==r.work(b)
    r.published_right(f,a,engine)
    if verify:
        r.looked_at(f,b,engine)
    l,h = a.end.low,a.end.high
    solo = len(a.regions)==1
    read = solo and l<h
    if read:
        q, = a.regions
        l,h = max(l,q.low),min(h,q.high)
    assert (l,h)==(b.end.low,b.end.high) and l<=h
    cap = 1<<f.positions
    before = min(a.end.high,cap)-a.end.low
    after = min(h,cap)-l
    assert 0<=after<=before
    counts.update(families=1,one=solo,reads=read,unchanged=read and b.end.width==a.end.width,
                  improved=b.end.width<a.end.width,old=a.end.width,new=b.end.width,
                  still_better=after<before,capped_old=before,capped_new=after,paid=len(a.paid))

def cases():
    # Same populations, draw order and multiplicities as CA38L.compared.
    shown,rng = r.images(),random.Random(3823)
    keys = list(shown)
    five = [r.family_of(3,tuple(shown[keys[i]] for i in chosen))
            for chosen,_ in list(r.families_of_five(keys))[::10]]
    kinds = [('five',five),('others',list(r.small(random.Random(33)))),
             ('two sides',list(r.two_sides(1500,rng)))]
    for label,fs in kinds:
        enough = [r.everything(f)+1 for f in fs]
        for how,credits,budgets in [('whole',enough,enough),
             ('cut',[rng.randrange(c) for c in enough],[rng.randrange(1,9) for f in fs])]:
            for engine in r.SAYS:
                yield label,how,engine,fs,credits,budgets

def row(job):
    label,how,engine,fs,credits,budgets = jobs[job]
    rows = []
    for look,step in r.LOOKS.items():
        counts = Counter()
        for i in range(0,len(fs),100):
            batch = [(f,r.every(step,c),b) for f,c,b in zip(fs[i:i+100],credits[i:i+100],budgets[i:i+100],strict=True)]
            texts = [r.request(engine,f,b,parts,0) for f,parts,b in batch]
            for (f,parts,_),lines in zip(batch,pairs(texts),strict=True):
                check(f,parts,engine,lines,counts,step==1)
        rows.append([label,how,engine,look,*counts.values()])
    return rows

if __name__=='__main__':
    jobs = list(cases())
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow('class credit engine look families one reads unchanged improved old new still_better capped_old capped_new paid'.split())
    with ProcessPoolExecutor(3,mp_context=get_context('fork')) as pool:
        for rows in pool.map(row,range(len(jobs))):
            writer.writerows(rows)
            sys.stdout.flush()
