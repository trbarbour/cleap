"""Count the pairs of extra lists for seven fields, apart from Lean (step REP129).

For each size: all pairs, the different ones up to exchange and mirror image (as orbits), the pairs that are their own mirror
image, and those that are it after an exchange. First without step REP119's runs, then with them. Takes a second.
"""

LISTS = {
    4: "3210 4321 5432",
    5: "01435 02134 02145 02453 12435 20135 32501 34012 34501 34512 43210 "
     "45012 45032 54321",
    6: "012345 012534 102354 103254 105234 120345 123054 125034 204153 210543 304152 "
     "324150 325410 452301 453201 504132 513240 524130 534120 541032 543210",
}
ALLOWED = {n: {tuple(map(int, w)) for w in text.split()} for n, text in LISTS.items()}
SIZES = [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]
RUNS = [{0, 1, 2}, {1, 2, 3, 4}, {2, 3, 4, 5}, {4, 5, 6}]


def opened(z, w):
    """The names among seven fields, when `z` was left out."""
    return tuple(x + (x >= z) for x in w)


def named(z, w):
    """The names among six fields, when `z` is left out."""
    return tuple(x - (x > z) for x in w)


def mirror(w):
    return tuple(6 - x for x in reversed(w))


def fits(p, q):
    """Without a field of `p` alone, the list `q` is one of the allowed ones."""
    return all(named(z, q) in ALLOWED[len(q)] for z in p if z not in q)


def orbit(p, q):
    pairs = {(p, q), (mirror(p), mirror(q))}
    return pairs | {(b, a) for a, b in pairs} if len(p) == len(q) else pairs


def census(pairs):
    return (len(pairs), len({min(orbit(p, q)) for p, q in pairs}), sum((mirror(p), mirror(q)) == (p, q) for p, q in pairs),
            sum((mirror(q), mirror(p)) == (p, q) for p, q in pairs))


NEAR = {n: {opened(z, w) for z in range(7) for w in lists} for n, lists in ALLOWED.items()}
total = [0, 0]
for m, n, common in SIZES:
    every = [(p, q) for p in NEAR[m] for q in NEAR[n] if len(set(p) & set(q)) == common and fits(p, q) and fits(q, p)]
    kept = [(p, q) for p, q in every if any(set(p) & set(q) <= run for run in RUNS)]
    print((m, n, common), census(every), census(kept))
    total[0] += census(every)[1]
    total[1] += census(kept)[1]
assert total == [310, 220], total
print(total)
