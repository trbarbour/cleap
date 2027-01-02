"""Measure the check before request conversion, including LF framing and drains."""
import csv
import re
import subprocess
import sys
import time


def batches():
    yield 'startup',0,b'',b''
    for n in [4096,65536,524288,4194304]:
        zeros = b'0'*n
        if n<=999996:
            yield 'leading',n,b'v 999999 1\ne '+zeros+b'9\n',b'fine\n'
            yield 'oversize',n,b'g 999999 1\ne 9'+zeros+b'\n',b'too many digits\n'
        yield 'drain',n,b'g 16 1\ne x'+zeros+b'\nv 3 1\ne 0\n',b'too long\nfine\n'
        yield 'limits',n,b'g '+zeros+b' 1\ne\n',b'no limits\n'


def bench():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case zeros requests bytes round ns allocated peak_live last_live'.split())
    jobs = list(batches())
    for i in range(9):
        flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
        for name,n,data,want in jobs[i:]+jobs[:i]:
            row = [name,n,data.count(b'\n')//2,len(data),i]
            start = time.perf_counter_ns()
            try:
                p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=data,
                                   capture_output=True,check=True,timeout=60 if i==8 else 10)
            except subprocess.TimeoutExpired:
                out.writerow([*row,'timeout','','',''])
                continue
            elapsed = time.perf_counter_ns()-start
            assert p.stdout==want
            stats = p.stderr.decode().replace(',','')
            allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
            live = [int(z) for z in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
            out.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
            sys.stdout.flush()


if __name__=='__main__':
    bench()
