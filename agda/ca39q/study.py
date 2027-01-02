"""CA39Q. Compare actual routes and full printed replies with CA38Q and finite tables."""
import csv
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root/'ca38q'))
import compare as old
from run import holds, nameable
sys.path.insert(0, str(root/'ca39b'))
import model as stops


def small():
    r = random.Random(39017)
    for _ in range(3000):
        b = r.randint(0,4)
        q = old.Query(b,r.randrange(17),r.choice((0,1,2,3,15,16)),
                      tuple(old.some(r,b) for _ in range(r.randrange(5))))
        yield q,r.choice(old.BUDGETS),r.randrange(2*b+q.c+3)


def extra():
    for b in (10,20,30,40):
        for name,s in stops.cases(b).items():
            yield name,(old.Query(b,b+5,4,s),1000,1000)
    for fuel in (0,1,2,5,12,24):
        yield 'early cuts',(old.Query(12,17,4,stops.cases(12)['two-first']),1000,fuel)


def cases():
    yield 'small',list(small())
    yield 'CA38Q',[(old.query(x),x.budget,x.fuel) for x in old.cases()]
    yield 'extra',[item for _,item in extra()]


def minimum(q):
    # Enumerate the location of the first forced yes (b means none).
    # Before it, allow exactly the required positive stops.
    points = {(x,y) for x in range(q.b+1) for y in range(x+1)
              if all(holds(s,x,y) for s in q.said)}
    if not points:
        return 1
    active = {x for x,y in points}
    needed = {x-y for x,y in points if y}
    costs = []
    for last in range(q.b+1):
        sup = {(x,x-d) for x in active for d in needed if d<min(last,x)}
        sup.update((x,max(0,x-last)) for x in active)
        if sup >= points:
            costs.append(len(sup-points))
    return min(costs)


def request(mode,item):
    return old.request(mode,*item)


def check(item,answers):
    q,k,fuel = item
    g,G,r,R,s,S,test = answers
    assert g==G and r==R==s==S,(item,answers)
    route = g.split()[0]
    cost = minimum(q)
    assert test==('over' if cost>2 else 'fits'),(item,cost,answers)
    assert (route=='none')==(cost>2)
    if q.b<=4:
        wanted = old.mask(q.b,q.said)
        assert cost==min((s^wanted).bit_count() for s in nameable(q.b) if s&wanted==wanted)
        expected = old.route(q.b,wanted)
        assert (g+' ').startswith(expected+' '),(q,g,expected)
    status = r.split()[0]
    assert status in ('e','c','unsupported')
    old.cut(request('R',item),q,fuel,route,r)
    first,_ = stops.certificate(q.b,lambda x,y:all(holds(a,x,y) for a in q.said))
    assert not first or route=='none'
    return Counter([route,status]+(['early' if first else 'minimum'] if route=='none' else []))


def main():
    out = csv.writer(sys.stdout,lineterminator='\n')
    keys = 'names guard two none early minimum e c unsupported'.split()
    out.writerow(['class','requests',*keys])
    for label,items in cases():
        counts = Counter()
        modes = 'gGrRsST'
        for i in range(0,len(items),50 if label=='small' else 5):
            part = items[i:i+(50 if label=='small' else 5)]
            data = ''.join(request(mode,item)+'\n' for item in part for mode in modes)
            p = subprocess.run([sys.argv[1]],input=data,capture_output=True,text=True,timeout=240,check=True)
            lines = [x.strip() for x in p.stdout.splitlines()]
            assert len(lines)==len(modes)*len(part)
            for j,item in enumerate(part):
                counts.update(check(item,lines[j*7:j*7+7]))
        out.writerow([label,len(items),*(counts[k] for k in keys)])
        sys.stdout.flush()


if __name__=='__main__':
    main()
