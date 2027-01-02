"""Interleaved whole processes. Run separately from correctness checks."""
import csv
import re
import subprocess
import sys
from time import perf_counter_ns

sys.dont_write_bytecode = True
from run import r

def sample(data, live):
    flags = ['-G1', '-A64k', '-S'] if live else ['-s']
    start = perf_counter_ns()
    try:
        p = subprocess.run([sys.argv[1], '+RTS', *flags, '-RTS'], input=data,
                           capture_output=True, check=True, timeout=60 if live else 10)
    except subprocess.TimeoutExpired:
        return None, ['timeout','','','']
    ns = perf_counter_ns() - start
    stats = p.stderr.decode().replace(',','')
    allocated = int(re.search(r'(\d+) bytes allocated', stats)[1])
    samples = [int(n) for n in re.findall(r'^\s*\d+\s+\d+\s+(\d+)\s+\d+\.\d+', stats, re.M)]
    if live:
        assert samples
    rows = [tuple(map(int, line.split()[:4])) for line in p.stdout.splitlines()]
    return rows, [ns, allocated, max(samples) if live else '', samples[-1] if live else '']

def measure():
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['case','cap','credit','policy','requests','round','ns','allocated','peak_live','last_live'])
    for job, _ in r.jobs():
        if job.way and job.way.letter != 'A':
            continue
        print(job.name, job.credit, file=sys.stderr, flush=True)
        modes = 'NBU' if job.lines else 'N'
        cap = int(job.way.cap) if job.way else 0
        inputs = {p: ''.join(p + line[1:] + '\n' for line in job.lines).encode() for p in modes}
        expected = None
        for i in range(9):
            for p in modes[i % len(modes):] + modes[:i % len(modes)]:
                if p not in inputs:
                    continue
                rows, stats = sample(inputs[p], i == 8)
                if rows is None:
                    del inputs[p]
                else:
                    if expected is None:
                        expected = rows
                    assert rows == expected and len(rows) == len(job.lines)
                out.writerow([job.name, cap, job.credit, p, len(job.lines), i, *stats])
                sys.stdout.flush()

if __name__ == '__main__':
    measure()
