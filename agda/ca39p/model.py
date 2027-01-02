"""All nonempty x subsets and all shared question settings for y."""
from itertools import product, combinations
from collections import defaultdict


def options(n, settings):
    for depth in range(n):
        if settings[depth] != 'skip':
            yield n-depth
        if settings[depth] == 'stop':
            return
    yield 0


def paths(values):
    for i, v in enumerate(values):
        yield v, min(i+1, len(values)-1)


def names(b):
    table = {}
    for settings in product(('stop','skip','open'), repeat=b):
        ys = [list(options(x, settings)) for x in range(b+1)]
        for mask in range(1, 2**(b+1)):
            xs = [x for x in range(b,-1,-1) if mask >> x & 1]
            cost = {(x,y): i+j for x,i in paths(xs) for y,j in paths(ys[x])}
            pairs = tuple(cost)
            assert table.setdefault(pairs, cost) == cost
    return table


def reply(cost, guard, target, zmax, fuel):
    rows = []
    ended = True
    for (x, y), used in cost.items():
        for z, extra in paths(range(zmax, -1, -1)):
            if used + extra > fuel:
                ended = False
            elif (x, y) != guard and x + 2*y + 1 + 3*z == target:
                rows.append((x+y, z))
    return tuple(rows), ended


def study(b):
    all_named = names(b)
    groups = defaultdict(list)
    for pairs, cost in all_named.items():
        for guard in pairs:
            wanted = tuple(p for p in pairs if p != guard)
            groups[wanted].append((guard, cost))
    triangle = (b+1)*(b+2)//2
    for named in (False, True):
        tests = differences = ties = unequal = 0
        first = None
        for wanted, choices in groups.items():
            if (wanted in all_named) != named:
                continue
            for (p, a), (q, d) in combinations(choices, 2):
                ties += 1
                unequal += max(a.values()) != max(d.values()) or any(a[r] != d[r] for r in wanted)
                if b > 3:
                    continue
                for target, c, f in product(range(12), range(2), range(7)):
                    l = reply(a, p, target, c, f)
                    r = reply(d, q, target, c, f)
                    tests += 1
                    if l != r:
                        differences += 1
                        key = (target,c,f,len(wanted),wanted,p,q,l,r)
                        first = key if first is None else min(first, key)
                    if f >= 2*b+c:
                        assert l == r and l[1]
        print(b, 2**triangle, 'names' if named else 'guard', ties, unequal, tests, differences, first)
        if not named:
            assert unequal == 0
        if b < 2:
            assert differences == 0


if __name__ == '__main__':
    for bound in range(7):
        study(bound)
