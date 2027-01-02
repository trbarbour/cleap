"""Fresh processes. Compare the symbol pass separately from full strict replies."""
import csv
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from run import r, tiny
from itertools import chain


def jobs():
    yield 'startup', 'empty', 0, 0, {'none':b''}, b''
    for i,x in enumerate(chain([tiny()],r.loads()),-1):
        if i not in (-1,3,4,7,8):
            continue
        count = 100 if i==-1 else 1
        args = f'1. {r.asking(x.caller.request)} {x.text}\n'
        for kind,tags in [('symbols',('st 0. ','nt ')),('strict',('fH ','nH '))]:
            if kind=='symbols' and i>4:
                continue
            want = None if kind=='symbols' else ((r.strictly(x.caller,x.text,1)+'\n')*count).encode()
            data = {k:((tag+args)*count).encode() for k,tag in zip(('old','new'),tags,strict=True)}
            yield x.name, kind, count, len(x.text), data, want


def bench():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case stage requests symbols way round ns allocated peak_live last_live'.split())
    for name,kind,count,size,data,want in jobs():
        print(name,kind,file=sys.stderr,flush=True)
        for i in range(9):
            flags = ['-G1','-A64k','-F0.1','-S'] if i==8 else ['-s']
            for way in list(data)[::1 if i%2 else -1]:
                row = [name,kind,count,size,way,i]
                start = time.perf_counter_ns()
                try:
                    p = subprocess.run([sys.argv[1],'+RTS',*flags,'-RTS'],input=data[way],
                                       capture_output=True,check=True,timeout=60 if i==8 else 10)
                except subprocess.TimeoutExpired:
                    out.writerow([*row,'timeout','','',''])
                    del data[way]
                    continue
                elapsed = time.perf_counter_ns()-start
                if want is None:
                    assert len(p.stdout.splitlines())==count and all(z.isdigit() for z in p.stdout.splitlines())
                    want = p.stdout
                assert p.stdout==want
                stats = p.stderr.decode().replace(',','')
                allocated = int(re.search(r'(\d+) bytes allocated',stats)[1])
                live = [int(z) for z in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+',stats,re.M)]
                out.writerow([*row,elapsed,allocated,max(live) if i==8 else '',live[-1] if i==8 else ''])
                sys.stdout.flush()


if __name__=='__main__':
    bench()
