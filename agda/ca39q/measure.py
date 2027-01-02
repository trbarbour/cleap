"""End-to-end, fixed by-target choice. One full reply per input."""
import csv
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from study import extra, old, request
from cases import GROUPS, EACH


def jobs():
    yield 'startup',[]
    for name,item in extra():
        if item[0].b==40:
            yield name,[item]
    yield 'cuts',[item for name,item in extra() if name=='early cuts']
    for make in ('two_little_fuel','earlier','one_y','three'):
        i = next(i for i,f in enumerate(GROUPS) if f.__name__==make)
        yield 'CA38Q '+make,[(old.query(x),x.budget,x.fuel) for x in old.cases()[i*EACH:(i+1)*EACH]]


def bench():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case requests mode round ns allocated peak_live last_live'.split())
    for name,items in jobs():
        ways = 'rR' if items else '-'
        inputs = {m:''.join(request(m,x)+'\n' for x in items).encode() for m in ways}
        expected = None
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            for m in ways[::1 if i%2==0 else -1]:
                if m not in inputs:
                    continue
                row = [name,len(items),m,i]
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=inputs[m],
                                       capture_output=True,check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    out.writerow([*row,'timeout','','',''])
                    del inputs[m]
                    continue
                elapsed = time.perf_counter_ns()-start
                if expected is None:
                    expected = p.stdout
                    assert len(expected.splitlines())==len(items)
                assert p.stdout==expected
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(z) for z in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                out.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
                sys.stdout.flush()


if __name__=='__main__':
    bench()
