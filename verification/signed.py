"""Independent signed-cycle and strong-stability checks. No imports from reduction.py."""
from itertools import combinations, product
import json

if not __debug__:
    raise SystemExit("Run without optimization; assertions are part of this replay.")


def partitions(n):
    def grow(labels):
        if len(labels) == n:
            yield labels
            return
        for j in range(2 + max(labels)):
            yield from grow(labels + (j,))
    yield from grow((0,))


def components(n, edges):
    labels = list(range(n))
    for x, y in edges:
        a, b = labels[x], labels[y]
        if a != b:
            labels = [b if j == a else j for j in labels]
    return labels


def path(n, edges, x, y):
    """A simple positive path, or None."""
    pred = {x: -1}
    active = [x]
    while active:
        v = active.pop()
        if v == y:
            out = []
            while v != x:
                u = pred[v]
                out.append((min(v, u), max(v, u)))
                v = u
            return out
        for w in range(n):
            if w not in pred and (min(v, w), max(v, w)) in edges:
                pred[w] = v
                active.append(w)
    return None


def solve(n, w):
    pos = {e for e, a in w.items() if a > 0}
    cuts, seen = set(), set()
    cycles = 0
    for (i, j), price in w.items():
        if price >= 0:
            continue
        route = path(n, pos, i, j)
        if not route:
            continue
        # Two different routes would share the same negative closing edge.
        if any(path(n, pos - {edge}, i, j) for edge in route):
            return None
        points = {t for edge in route for t in edge}
        if points & seen:
            return None
        seen.update(points)
        cycles += 1
        # Give the negative edge priority in ties.
        cut = min([(i, j)] + route, key=lambda e: abs(w[e]))
        cuts.add(cut)
    return components(n, pos - cuts), cycles


def cert(n, w, labels):
    lost = [0] * n
    wrong = []
    for (i, j), value in w.items():
        if value and (value > 0) != (labels[i] == labels[j]):
            lost[i] += abs(value)
            lost[j] += abs(value)
            wrong.append((i, j))
    solid, blocked = [], []
    for (i, j), price in w.items():
        if not price or abs(price) < max(lost[i], lost[j]):
            continue
        if price > 0 and labels[i] == labels[j]:
            solid.append((i, j))
        if price < 0 and labels[i] != labels[j]:
            blocked.append((i, j))
    tags = components(n, solid)
    walls = {frozenset([tags[i], tags[j]]) for i, j in blocked}
    return all(tags[i] == tags[j] or frozenset([tags[i], tags[j]]) in walls
               for i, j in wrong)


def score(n, weights, p):
    out = [0] * n
    for (i, j), w in weights.items():
        if p[i] == p[j]:
            out[i] += w
            out[j] += w
    return out


def fixed_relation(p, q, stationary):
    return all((p[i] == p[j]) == (q[i] == q[j]) for i, j in combinations(stationary, 2))


def literal_check(n, p, q, old, new):
    """Definition 7, directly over all nonempty choices of movers."""
    ct = 0
    for mask in range(1, 1 << n):
        if all(old[i] < new[i] for i in range(n) if (mask >> i) & 1):
            outside = [i for i in range(n) if not (mask >> i) & 1]
            ct += fixed_relation(p, q, outside)
    return ct > 0


def survey(n):
    pair = list(combinations(range(n), 2))
    all_parts = list(partitions(n))
    tests = eligible = nontrivial = checks = literal = 0
    for ix, signs in enumerate(product((-1, 0, 1), repeat=len(pair))):
        tests += 1
        w = {e: s * (1 + ((ix ^ (i * 71)) % 5)) for i, (e, s) in enumerate(zip(pair, signs))}
        res = solve(n, w)
        if res is None:
            continue
        p, cycles = res
        eligible += 1
        nontrivial += cycles > 0
        assert cert(n, w, p)
        old = score(n, w, p)
        for q in all_parts:
            new = score(n, w, q)
            outside = [i for i in range(n) if new[i] <= old[i]]
            checks += 1
            assert len(outside) == n or not fixed_relation(p, q, outside)
            if n <= 4:
                assert not literal_check(n, p, q, old, new)
                literal += (1 << n) - 1
    return dict(n=n, sign_patterns=tests, in_class=eligible, with_cycle=nontrivial,
                all_destinations=checks, explicit_mover_subsets=literal)


def multi_cycle():
    # Free entry may hurt a receiving player; two unchanged players
    # cannot be merged, even when some third player strictly improves.
    assert literal_check(3, [0, 0, 1], [0, 1, 0], [0, 2, 1], [1, 1, 0])
    assert not literal_check(3, [0, 1, 2], [0, 0, 0], [0, 2, 1], [1, 1, 0])
    # Two disjoint frustrated cycles linked by a positive bridge.
    n = 6
    w = {(0, 1): 3, (1, 2): 1, (0, 2): -4,
         (3, 4): -1, (4, 5): 2, (3, 5): 4, (1, 4): 5}
    p, k = solve(n, w)
    assert k == 2 and cert(n, w, p)
    ct = 0
    for q in partitions(n):
        assert not literal_check(n, p, q, score(n, w, p), score(n, w, q))
        ct += (1 << n) - 1
    # The all-in-one partition above leaves a large unresolved negative pair.
    assert not cert(n, w, [0] * n)
    bad = dict(w)
    bad[(0, 4)] = -5
    assert solve(n, bad) is None
    return dict(cycles=k, explicit_mover_subsets=ct)


if __name__ == "__main__":
    print(json.dumps(dict(disjoint=multi_cycle(), sweep=[survey(n) for n in range(2, 6)]),
                     sort_keys=True, indent=2))
