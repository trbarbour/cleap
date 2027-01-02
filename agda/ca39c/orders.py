"""Check every distinct minimum superset against the moving last stop."""
from collections import Counter
from itertools import product


def draws(bound, answers):
    for depth, answer in zip(range(bound), answers):
        if answer != 'skip':
            yield bound - depth
        if answer == 'yes':
            return
    yield 0


def named(b):
    choices = list(product(('yes', 'skip', 'open'), repeat=b))
    return {frozenset((x, y) for x in draws(b, f) for y in draws(x, d))
            for f in choices for d in choices}


def predicted(h, b):
    if not h:
        return [((x, y),) for x in range(b+1) for y in range(x+1)]
    xs = {x for x, y in h}
    low = max(x-y for x, y in h)
    required = {x-y for x, y in h if y}
    high = low if low in required else max(xs)
    result = []
    for last in range(high, low-1, -1):
        cover = {(x, x-k) for x in xs for k in required if k < min(x, last)}
        cover.update((x, max(0, x-last)) for x in xs)
        assert h <= cover
        result.append(tuple(sorted(cover - h)))
    return result


def study(b):
    pairs = [(x, y) for x in range(b+1) for y in range(x+1)]
    index = {p: 1 << i for i, p in enumerate(pairs)}
    covers = named(b)
    # Subsets missing one bit inherit all best completions with that bit set.
    best = [set() for _ in range(1 << len(pairs))]
    for cover in covers:
        best[sum(index[p] for p in cover)].add(cover)
    for bit in index.values():
        for i, current in enumerate(best):
            if i & bit or not best[i | bit]:
                continue
            other = best[i | bit]
            if not current or len(next(iter(other))) < len(next(iter(current))):
                best[i] = other.copy()
            elif len(next(iter(other))) == len(next(iter(current))):
                current.update(other)
    counts = Counter()
    for i, group in enumerate(best):
        h = {p for p in pairs if i & index[p]}
        actual = sorted(tuple(sorted(s-h)) for s in group)
        assert actual == predicted(h, b), (h, actual, predicted(h, b))
        counts['distinct'] += len(group)
        counts['ties'] += len(group) > 1
        counts['two'] += len(actual[0]) == 2 and len(group) > 1
        if counts['two'] == 1 and len(actual[0]) == 2 and len(group) > 1:
            print('two-guard tie', sorted(h), actual)
    print(b, len(best), len(covers), dict(counts))


if __name__ == '__main__':
    for bound in range(5):
        study(bound)
