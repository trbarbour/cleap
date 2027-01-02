"""Independent finite model. A bit denotes a retained pair, not a route."""
from itertools import product
from math import comb


def answers(bound, names):
    for depth in range(bound):
        if names[depth] != 'no':
            yield bound - depth
        if names[depth] == 'yes':
            return
    yield 0


def bit(x, y):
    return 1 << (x * (x + 1) // 2 + y)


def supports(b):
    choices = list(product(('yes', 'no', '?'), repeat=b))
    masks = {sum(bit(x, y) for x in answers(b, f) for y in answers(x, d))
             for f in choices for d in choices}
    for _ in range(2):
        masks |= {m ^ (1 << i) for m in masks for i in range(comb(b + 2, 2)) if m & (1 << i)}
    return masks


def certificate(b, condition):
    calls = 0

    def wanted(x, y):
        nonlocal calls
        calls += 1
        return condition(x, y)

    ok = (b >= 4 and all(any(wanted(x, x-k) for x in range(k+1, b+1)) for k in range(3))
          and any(not any(wanted(x, x-k) for k in range(3))
                  and any(wanted(x, y) for y in range(x+1)) for x in range(3, b+1)))
    return ok, calls


def small():
    for b in range(5):
        possible = supports(b)
        seen = set()
        worst = 0
        for m in range(1 << comb(b+2, 2)):
            hit, calls = certificate(b, lambda x, y: m & bit(x, y))
            if hit:
                seen.add(m)
            else:
                worst = max(worst, calls)
        assert not seen & possible
        print(b, 'supported', len(possible), 'caught', len(seen),
              'missed refusals', m + 1 - len(possible) - len(seen), 'worst miss reads', worst)


def cases(b):
    return {
        'names': ((2, 3, 0),),
        'one': ((7, b, 2),),
        'two-first': ((7, 2, 1), (7, 4, 3)),
        'two-last': ((7, b-1, 2), (7, b, 3)),
        'three': ((7, b-2, 2), (7, b-1, 2), (7, b, 2)),
        'one-high': ((3, 1, 0),),
        'miss': ((3, 1, 0), (2, 1, 0)),
        'zero': ((3, 0, 0),),
        'empty': ((1, 0, 0), (1, 1, 0)),
    }


def condition(said, x, y):
    for tag, u, v in said:
        if not {1: x == u, 2: x != u, 3: y == u, 7: (x, y) != (u, v)}[tag]:
            return False
    return True


if __name__ == '__main__':
    small()
    for b in (10, 20, 30, 40):
        for name, said in cases(b).items():
            found, reads = certificate(b, lambda x, y: condition(said, x, y))
            missing = sum(not condition(said, x, y) for x in range(b+1) for y in range(x+1))
            print(b, name, 'standalone reads', reads, 'caught', found,
                  'unordered pairs of holes', comb(missing, 2))
