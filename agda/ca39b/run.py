"""Run on Main built with agda --compile --ghc-flag=-rtsopts Main.agda."""
import csv
import random
import re
import statistics
import subprocess
import sys
import time
from collections import defaultdict
from itertools import product
from pathlib import Path

from model import cases, condition, supports, bit


def request(command, b, said, fuel=1000):
    terms = [*said, *((0, 0, 0),) * (4-len(said))]
    return ' '.join(map(str, (command, b, b+5, 4, 1000, fuel, *(n for term in terms for n in term))))


def rows(b, said):
    return [f'({x+y},{z})' for x in range(b, -1, -1) for y in range(x, -1, -1)
            for z in range(4, -1, -1) if x+2*y+1+3*z == b+5 and condition(said, x, y)]


def execute(program, lines, *flags):
    data = ''.join(line+'\n' for line in lines)
    start = time.perf_counter_ns()
    p = subprocess.run([program, '+RTS', '-M4g', *flags, '-t', '--machine-readable', '-RTS'],
                       text=True, input=data, capture_output=True, check=True, timeout=120)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    stats = dict(re.findall(r'"([^"]+)", "([^"]*)"', p.stderr))
    return p.stdout.splitlines(), elapsed, int(stats['bytes allocated']), int(stats['max_bytes_used'])


def check(program):
    rng = random.Random(39)
    todo = [(2, ((7, 1, 0), (7, 2, 2))), (4, ((3, 1, 0),))]
    for b in range(5):
        points = [(x, y) for x in range(b+1) for y in range(x+1)]
        pool = [(7, x, y) for x, y in points] + [(t, x, 0) for t in (1, 2, 3) for x in range(b+1)]
        todo.extend((b, tuple(rng.choices(pool, k=rng.randrange(5)))) for _ in range(200))
    possible = {b: supports(b) for b in range(5)}
    lines = [request(cmd, b, terms, fuel) for b, terms in todo
             for fuel in (0, 3, 1000) for cmd in 'gGeEfF']
    output = execute(program, lines)[0]
    assert len(output) == len(lines)
    for i, ((b, terms), fuel) in enumerate(product(todo, (0, 3, 1000))):
        old, new, a, c, d, e = output[6*i:6*i+6]
        mask = sum(bit(x, y) for x in range(b+1) for y in range(x+1) if condition(terms, x, y))
        ok = mask in possible[b]
        assert old == new and a == c == d == e
        assert (old != 'none') == ok == (a != 'unsupported')
        if ok:
            status, *found = a.split()
            expected = rows(b, terms)
            if status == 'e':
                assert found == expected
            else:
                rest = iter(expected)
                assert status == 'c' and fuel < 1000 and all(row in rest for row in found)
    print(len(todo), 'requests at three fuels,', len(output), 'lines checked')


def jobs(program):
    yield ('startup', 0, '-'), [], []
    for b in (10, 20, 30, 40):
        for name, terms in cases(b).items():
            old, new = [request(cmd, b, terms) for cmd in 'gG']
            expected = execute(program, [old])[0]
            assert len(expected) == 1
            kind = {'one': 'guard', 'two-first': 'two', 'two-last': 'two',
                    'three': 'none', 'one-high': 'none', 'miss': 'none'}.get(name)
            if kind:
                assert expected[0].split()[0] == kind, (name, expected)
            for cmd, line in zip('gG', (old, new)):
                yield (name, b, cmd), [line], expected


def measure(program, dest):
    todo = list(jobs(program))
    with dest.open('w', newline='') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(('case', 'bound', 'way', 'round', 'ms', 'bytes', 'live'))
        for i in range(9):
            for job, lines, expected in random.Random(i).sample(todo, len(todo)):
                flags = ('-G1', '-A64k') if i == 8 else ()
                got, ms, alloc, live = execute(program, lines, *flags)
                assert got == expected
                if i:
                    out.writerow((*job, i, round(ms, 3), alloc, live if flags else ''))
            f.flush()
            print('finished round', i, flush=True)


def table(path):
    samples = defaultdict(list)
    for row in csv.DictReader(path.open()):
        samples[row['case'], row['bound'], row['way']].append(row)
    for job, data in samples.items():
        assert [int(r['round']) for r in data] == list(range(1, 9))
        ms = [float(r['ms']) for r in data[:-1]]
        print(*job, statistics.median(ms), min(ms), max(ms),
              statistics.median(int(r['bytes']) for r in data[:-1]), data[-1]['live'])


if __name__ == '__main__':
    cmd, path, *args = sys.argv[1:]
    if cmd == 'measure':
        measure(Path(path).resolve(), Path(args[0]))
    elif cmd == 'check':
        check(Path(path).resolve())
    elif cmd == 'table':
        table(Path(path))
    else:
        raise SystemExit('check PROGRAM | measure PROGRAM RAW | table RAW')
