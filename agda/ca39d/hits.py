"""Read GHC 9.12 coverage from an isolated copy with Direct.hs instrumented."""
import csv
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from run import r

exe = Path(sys.argv[1]).resolve()
mix = (exe.parent / '.hpc/MAlonzo.Code.CA39D.Direct.mix').read_text()
source = (exe.parent / 'MAlonzo/Code/CA39D/Direct.hs').read_text().splitlines()
locations = re.findall(r'\((\d+):\d+-\d+:\d+,([^)]*)\)', mix)

def counts(mode, requests):
    with tempfile.TemporaryDirectory() as tmp:
        tix = Path(tmp) / 'test.tix'
        data = ''.join(mode+s[1:]+'\n' for s in requests)
        process = subprocess.run([exe], input=data, capture_output=True, text=True,
            check=True, timeout=180, env=dict(os.environ, HPCTIXFILE=str(tix)))
        direct = sum(int(row.split()[3]) for row in process.stdout.splitlines())
        ticks = [int(x) for x in re.search(r' (\d+) \[([\d,]+)\]', tix.read_text())[2].split(',')]
    assert len(ticks) == len(locations)
    def branch(tag):
        line, = [i+2 for i,s in enumerate(source) if 'Store.C_'+tag+'_' in s]
        n, = [n for (l,t),n in zip(locations,ticks) if int(l)==line and t=='ExpBox True']
        return n
    line = max(i for i,s in enumerate(source) if 'Packed.d_meet' in s) - 2
    nested, = [n for (l,t),n in zip(locations,ticks) if int(l)==line and t=='ExpBox False']
    work = branch('miss'), branch('forward'), branch('backward'), nested
    assert sum(work) == direct, (mode, direct, work)
    return direct, *work

writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['cap','policy','direct','miss','forward','backward','nested'])
ofs = next(r.known())[1]
for way in r.WAYS[2:]:
    requests = [r.request(way, of.family, r.ENOUGH) for of in ofs]
    for mode in 'NBU':
        writer.writerow([int(way.cap),mode,*counts(mode,requests)])
        sys.stdout.flush()
