"""Eight-player core / free-entry separation. Direct exact check, no shared solver."""
from itertools import combinations
from fractions import Fraction
from math import factorial
import json

if not __debug__:
    raise SystemExit("Assertions are required")

# a and b are the gates; one private partner A, B or Z per key u, v or z.
players = "abuvzABZ"
edge = {frozenset(ij): w for ij, w in (
    ("ab", -11), ("au", 6), ("av", 6), ("az", 6), ("bu", 6), ("bv", 6),
    ("bz", 6), ("uv", 0), ("uz", -2), ("vz", -2), ("uA", 11), ("vB", 11),
    ("zZ", 7))}


def worth(t):
    return 2 * sum(edge.get(frozenset(ij), -105) for ij in combinations(t, 2))


def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset, combinations(s, k))


def value(s, i):
    return sum(Fraction(factorial(len(t)) * factorial(len(s)-len(t)-1),
                        factorial(len(s))) * (worth(t | {i}) - worth(t))
               for t in subsets(s - {i}))


def partitions(s):
    if not s:
        yield ()
        return
    for p in partitions(s[1:]):
        yield p + (frozenset(s[0]),)
        for j, b in enumerate(p):
            yield p[:j] + (b | {s[0]},) + p[j+1:]


def score(p):
    return {i: payment[b, i] for b in p for i in b}


def labels(p):
    return sorted("".join(sorted(b)) for b in p)


coalitions = [s for s in subsets(players) if s]
payment = {(s, i): value(s, i) for s in coalitions for i in s}
assert len(payment) == 1024
core = []
count = 0
for p in partitions(players):
    count += 1
    h = score(p)
    if not any(all(payment[s, i] > h[i] for i in s) for s in coalitions):
        core.append(labels(p))

p = tuple(map(frozenset, ("abuv", "zZ", "A", "B")))
q = tuple(map(frozenset, ("abuvz", "Z", "A", "B")))
assert labels(p) in core
assert {s - {"z"} for s in p} == {s - {"z"} for s in q}
assert score(q)["z"] == 8 > score(p)["z"] == 7
assert count == 4140
print(json.dumps(dict(partitions=count, coalitions=len(coalitions), core=sorted(core),
                      old=dict((i, str(score(p)[i])) for i in players),
                      new=dict((i, str(score(q)[i])) for i in players)), indent=2))
