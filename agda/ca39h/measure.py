"""Use the path to the compiled CA39H Main. Keep this run separate from other studies."""
import csv
import random
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from run import g, ways, request, expected

def jobs():
    yield 'startup', [], 0
    held = list(g.held_out(random.Random(3703),100))
    for credit in [40,100000]:
        yield 'held out', held, credit
    for label,f in g.loads():
        yield label, [g.new_account(f,False)] * 5, 100000

def bench():
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['class','credit','requests','policy','solves','reads','round','ns','allocated','peak_live','last_live'])
    for label,ofs,credit in jobs():
        names = list(ways) if ofs else ['boundary']
        batches = {w: ''.join(request(of,w,credit)+'\n' for of in ofs).encode() for w in names}
        answers = {w: [expected(of,w,credit) for of in ofs] for w in names}
        print(label,credit,file=sys.stderr,flush=True)
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            shift = i % len(names)
            for w in names[shift:]+names[:shift]:
                if w not in batches:
                    continue
                results = answers[w]
                row = [label,credit,len(ofs),w,sum(a[2] for a in results),sum(a[4] for a in results),i]
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=batches[w],
                                       capture_output=True,check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    writer.writerow([*row,'timeout','','',''])
                    del batches[w]
                    continue
                elapsed = time.perf_counter_ns()-start
                assert [list(map(int,line.split())) for line in p.stdout.splitlines()] == results
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(m) for m in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                writer.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
                sys.stdout.flush()

if __name__=='__main__':
    bench()
