"""The forty planes. Keep printing queue details out of the timed reply."""
import csv
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from run import r, pairs, check
from collections import Counter

def main():
    item = next(r.earlier_loads())
    f = item.family
    assert len(f.blocks)==40
    budget = r.everything(f)+1
    def text(mode, parts):
        return r.request(mode,f,budget,parts,len(f.blocks)-1)

    if sys.argv[2]=='work':
        out = csv.writer(sys.stdout,lineterminator='\n')
        out.writerow('credit step regions paid old_low old_high new_low new_high capped_old capped_new'.split())
        for credit in (0,1,8,16,40,80,160,320):
            for step in (16,0):
                parts = r.every(step,credit)
                lines = next(pairs([text('F',parts)]))
                counts = Counter()
                check(f,parts,'F',lines,counts,False)
                a,b = (r.answer(line,len(parts)+1,True) for line in lines)
                assert b.end.low <= item.union <= b.end.high
                out.writerow([credit,step,len(b.regions),len(b.paid),a.end.low,a.end.high,
                              b.end.low,b.end.high,counts['capped_old'],counts['capped_new']])
                sys.stdout.flush()
        return

    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('credit step mode round ns allocated peak_live last_live low high probes left'.split())
    for credit,step in [(0,0),(16,16),(80,16),(320,16),(320,0)]:
        parts = r.every(step,credit)
        inputs = {w:(text('f '+str(w),parts)+'\n').encode() for w in [1,5]}
        if not credit:
            inputs = {0:b''}
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            for w in list(inputs)[::1 if i%2 else -1]:
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=inputs[w],capture_output=True,
                                       check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    out.writerow([credit,step,w,i,'timeout',*['']*7])
                    del inputs[w]
                    continue
                ns = time.perf_counter_ns()-start
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(n) for n in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                values = ['']*4
                if w:
                    end = r.answer(p.stdout.decode(),len(parts)+1,False).end
                    assert end.low<=item.union<=end.high
                    values = [end.low,end.high,end.probes,end.left]
                out.writerow([credit,step,w,i,ns,allocated,max(live) if i==8 else '',live[-1] if i==8 else '',*values])
                sys.stdout.flush()

if __name__=='__main__':
    main()
