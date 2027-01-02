"""Measure startup, setup, a fixed sweep, and three end-to-end counts."""
import csv
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from run import r, examples, reply


def jobs():
    yield 'startup',None,0,0
    for name,f,c in examples():
        if name in ['path 10','path 24','12 rings','12 rings after 100','positive']:
            yield name,f,c,20 if len(f.blocks)<=24 else 5


def bench():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case credit requests mode round ns allocated peak_live last_live'.split())
    for name,f,c,count in jobs():
        modes = 'PSRDBV' if count else '-'
        inputs = {mode:((r.request(mode,f,r.WHOLE,c)+'\n')*count).encode() if count else b'' for mode in modes}
        expected = {}
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            shift = i%len(modes)
            for mode in modes[shift:]+modes[:shift]:
                if mode not in inputs:
                    continue
                row = [name,c,count,mode,i]
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=inputs[mode],
                                       capture_output=True,check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    out.writerow([*row,'timeout','','',''])
                    del inputs[mode]
                    continue
                elapsed = time.perf_counter_ns()-start
                assert p.stdout==expected.setdefault(mode,p.stdout)
                if count and i==0:
                    assert len(p.stdout.splitlines())==count
                    _,groups = reply(p.stdout.splitlines()[0],len(f.blocks))
                    if mode=='R':
                        print(name,count*sum(len(ps)*(len(ps)-1)//2 for ps,_,a in groups if a),
                              count*sum(a[1] for _,_,a in groups if a),file=sys.stderr)
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(z) for z in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                out.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
                sys.stdout.flush()


if __name__=='__main__':
    bench()
