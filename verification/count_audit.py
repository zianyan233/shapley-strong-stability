"""Independent exact count check for two-choice clique tests, including unsatisfiable thresholds."""
from itertools import combinations, product
import json
if not __debug__:
    raise SystemExit("Assertion checking is required")


def shape(blocks):
    return tuple(sorted(sum(1 << i for i in b) for b in blocks))


def weights(m, x, k, compat):
    # Different numbering: real keys, spoiler key, all pins, then pals, then gates.
    n = 2*m + x + 4
    base, left, right = m + 1 + x, n-2, n-1
    w = 2*m + 2
    r = 2*w + 1
    fatal = -(n*r+1)
    t = [[fatal] * n for _ in range(n)]
    for i in range(n):
        t[i][i] = 0

    def pair(i, j, a):
        assert i != j and t[i][j] == t[j][i] == fatal
        t[i][j] = t[j][i] = a

    for i, j in compat:
        pair(i, j, 0)
    for i in range(m+1):
        if i < m:
            pair(i, m, -2)
        if i < 2*x:
            pair(i, m+1+i//2, r)
        pair(i, i+base, 2*w-1 if i < m else w+1)
        pair(left, i, w)
        pair(right, i, w)
    pair(left, right, 1-k*w)
    assert all(sum(a for a in z if a > 0) < -fatal for z in t)
    return t, fatal


def arrangements(t, fatal):
    # Restricted-growth enumeration of all partitions omitting fatal pairs.
    # Such pairs make both endpoints negative, so they cannot occur at
    # stability or be newly created by a strict move from a nonnegative source.
    n = len(t)
    b = []
    val = [0]*n
    ident = [0]*n

    def rec(i):
        if i == n:
            yield shape(b), tuple(val), tuple(ident)
            return
        for index, group in enumerate(b):
            if all(t[i][j] != fatal for j in group):
                for j in group:
                    val[i] += t[i][j]
                    val[j] += t[j][i]
                ident[i] = index
                group.append(i)
                yield from rec(i+1)
                group.pop()
                for j in group:
                    val[i] -= t[i][j]
                    val[j] -= t[j][i]
        ident[i] = len(b)
        b.append([i])
        yield from rec(i+1)
        b.pop()
    return list(rec(0))


def stable(t, fatal):
    n = len(t)
    z = arrangements(t, fatal)
    winners = set()
    pairs = [(i, j, t[i][j]) for i, j in combinations(range(n), 2) if t[i][j] > 0]
    candidates = compared = 0
    for shape0, p, labels in z:
        if min(p) < 0 or any(max(p[i], p[j]) < a for i, j, a in pairs):
            continue
        candidates += 1
        for _, q, now in z:
            compared += 1
            fixed = [i for i in range(n) if q[i] <= p[i]]
            if len(fixed) == n:
                continue
            if all((labels[i] == labels[j]) == (now[i] == now[j])
                   for i, j in combinations(fixed, 2)):
                break
        else:
            winners.add(shape0)
    return winners, len(z), candidates, compared


def predictions(m, x, k, compat):
    base = m+1+x
    goal = set()
    for assignment in product((0, 1), repeat=x):
        locked = {2*i+1-a: m+1+i for i, a in enumerate(assignment)}
        free = [i for i in range(m) if i not in locked]
        if any(all(p in compat for p in combinations(s, 2)) for s in combinations(free, k)):
            continue
        blocks = [[base+m+1], [base+m+2]]
        for i in range(m+1):
            if i in locked:
                blocks.extend([[i, locked[i]], [base+i]])
            else:
                blocks.append([i, base+i])
        goal.add(shape(blocks))
    return goal


def test(m, x):
    allowed = [(i, j) for i, j in combinations(range(m), 2)
               if not (j < 2*x and i//2 == j//2)]
    cases = cells = candidates = comparisons = count = multi = no = 0
    for flags in product((False, True), repeat=len(allowed)):
        compat = set(p for p, ok in zip(allowed, flags) if ok)
        for k in range(2, m+2):
            results, total, seen, pairs = stable(*weights(m, x, k, compat))
            assert predictions(m, x, k, compat) == results
            cases += 1
            cells += total
            candidates += seen
            comparisons += pairs
            count += len(results)
            multi += len(results) > 1
            no += not results
    return dict(m=m, x=x, games=cases, partitions=cells, candidates=candidates,
                comparisons=comparisons, stable=count, multiple=multi, none=no)


if __name__ == "__main__":
    print(json.dumps([test(m, x) for m in range(2, 5) for x in range(m//2+1)], indent=2))
