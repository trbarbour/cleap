"""Run with Python 3.12 and the path of the compiled CA39D Main."""
import csv
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('ca38r_run', Path(__file__).resolve().parents[1] / 'ca38r/run.py')
assert spec and spec.loader
r = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = r
spec.loader.exec_module(r)

def ask(lines):
    data = ('\n'.join(lines) + '\n').encode()
    result = subprocess.run([sys.argv[1]], input=data, capture_output=True, check=True, timeout=300)
    return result.stdout.decode().splitlines()

def compare(ofs, way, credit):
    requests = [r.request(way, of.family, credit) for of in ofs]
    replies = [r.read(of, line) for of, line in zip(ofs, ask(requests), strict=True)]
    starts = ask([r.request(way, of.family, len(r.named_by_client(reply)))
                  for of, reply in zip(ofs, replies, strict=True)])
    trials = {p: ask([p + s[1:] for s in requests]) for p in 'NBU'}
    totals = {p: Counter() for p in trials}
    for i, (of, reply, line) in enumerate(zip(ofs, replies, starts, strict=True)):
        r.right(of, reply, requests[i])
        client = r.named_by_client(reply)
        start = r.read(of, line)
        assert not start.paid and r.named_by_client(start) == client
        predicted, joins = r.followed(start, (credit - len(client),))
        assert r.shape(reply) == r.shape(predicted)
        direct = {tuple(sorted(q)) for q in joins}
        assert len(direct) == len(joins) == reply.paid
        positive = [q for q in client if len(q) == 2 and of.shared(q)]
        again = set(client) & direct
        for p, lines in trials.items():
            retained = {'N': [], 'B': positive[-8:], 'U': positive}[p]
            made = 0 if p == 'N' else len(positive)
            hits = len(direct.intersection(retained))
            expected = [reply.low, reply.high, len(client), reply.paid, made, made - len(retained)]
            got = list(map(int, lines[i].split()))
            if got != expected:
                raise ValueError((p, requests[i], got, expected))
            totals[p].update(families=1, ordinary=len(client), direct=len(direct),
                constructed=made, evicted=made-len(retained), retained=len(retained),
                hits=hits, new_direct=len(direct)-hits,
                pairs=sum(len(q)==2 for q in again)-hits, triples=sum(len(q)==3 for q in again))
    return totals

def check(pool):
    writer = csv.writer(sys.stdout, lineterminator='\n')
    header = False
    for label, accounts in (*r.known(), *r.classes(), *((s, [a]) for s, a in r.single())):
        print(label, file=sys.stderr, flush=True)
        for way in (r.WAYS[2], r.WAYS[3]):
            for credit in r.CREDITS:
                total = {p: Counter() for p in 'NBU'}
                chunks = [accounts[i:i+100] for i in range(0, len(accounts), 100)]
                for result in pool.map(lambda chunk: compare(chunk, way, credit), chunks):
                    for p, row in result.items():
                        total[p].update(row)
                for p, row in total.items():
                    if not header:
                        writer.writerow(['family','cap','credit','policy',*row])
                        header = True
                    writer.writerow([label,int(way.cap),credit,p,*row.values()])
                sys.stdout.flush()

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        check(pool)
