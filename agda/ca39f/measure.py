"""Interleave the four routes, including their own selection, and selection alone."""
import csv
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from run import r, jobs, lines, split


def batches():
    yield 'startup',[],0
    for label,items in jobs():
        if len(items)==1:
            yield label,items*100,r.ENOUGH
        else:
            yield label,items[:100],r.ENOUGH


def bench():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case requests credit mode split round ns allocated peak_live last_live'.split())
    for label,items,c in batches():
        modes = 'DSHMT' if items else '-'
        inputs = {w:lines(items,c,w).encode() for w in modes}
        routes = [split(a.family)[0] for a in items]
        separated = sum(x[0] for x in routes)
        print(label,len(items),separated,file=sys.stderr,flush=True)
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            shift = i%len(modes)
            for w in modes[shift:]+modes[:shift]:
                if w not in inputs:
                    continue
                row = [label,len(items),c,w,separated,i]
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=inputs[w],
                                       capture_output=True,check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    out.writerow([*row,'timeout','','',''])
                    del inputs[w]
                    continue
                elapsed = time.perf_counter_ns()-start
                replies = [list(map(int,line.split())) for line in p.stdout.splitlines()]
                if w=='T':
                    assert replies==routes
                else:
                    for a,(l,h,paid) in zip(items,replies,strict=True):
                        assert l==h==a.union and paid<=c
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(z) for z in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                out.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
                sys.stdout.flush()


if __name__=='__main__':
    bench()
