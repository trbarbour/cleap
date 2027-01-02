"""Compare a compiled Main with the independent CA37G stack model."""
import csv
import importlib.util
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('ca37g_run', Path(__file__).resolve().parents[1] / 'ca37g/run.py')
assert spec and spec.loader
g = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g
spec.loader.exec_module(g)

ways = {'boundary':('T',1),'each':('F',1),'doubling':('G',1),'stride4':('F',4),'stride16':('F',16)}

def request(of, name, credit):
    c, size = ways[name]
    f = of.family
    return ' '.join(map(str, (c, size-1, credit, f.positions, len(f.blocks),
                      *(n for b in f.blocks for n in b.numbers()))))

def expected(of, name, credit):
    c, size = ways[name]
    m = g.Model(of)
    reads = 0
    while m.low < m.high:
        n = credit if c == 'T' else min(size, credit)
        m.turn(n)
        reads += 1
        credit -= n
        if not credit:
            break
        if c == 'G':
            size *= 2
    return [*m.told(),reads]

def data():
    draw = random.Random(3701)
    later = list(g.held_out(random.Random(3703),1500))
    yield 'small', [g.new_account(f,True) for f in g.small(random.Random(3702))]
    yield 'held out', later
    yield 'copies and empty', [g.with_more(draw,of) for of in later[:500]]

def check():
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['class','credit','policy','families','width','solves','empty','reads','strictly tighter','fewer solves','exact'])
    for label, ofs in data():
        for credit in (0,1,8,9,16,40,100000):
            totals = {w: Counter() for w in ways}
            for i in range(0,len(ofs),100):
                chunk = ofs[i:i+100]
                lines = [request(of,w,credit) for of in chunk for w in ways]
                output = subprocess.run([sys.argv[1]], input='\n'.join(lines)+'\n', capture_output=True,
                                        timeout=180, text=True, check=True).stdout.splitlines()
                assert len(output)==len(lines)
                for of in chunk:
                    for w in ways:
                        got = list(map(int,output.pop(0).split()))
                        assert got == expected(of,w,credit), (request(of,w,credit),got,expected(of,w,credit))
                        l,h,p,e,r = got
                        if w=='boundary':
                            low, high, cost = l,h,p
                        assert low <= l <= of.union <= h <= high and p<=cost
                        assert credit!=100000 or l==h
                        totals[w].update(width=h-l,solves=p,empties=e,reads=r,strict=h-l<high-low,saving=p<cost,exact=l==h)
            for w,row in totals.items():
                writer.writerow([label,credit,w,len(ofs),*row.values()])
            sys.stdout.flush()

if __name__=='__main__':
    check()
