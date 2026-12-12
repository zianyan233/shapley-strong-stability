"""Exact finite checks for the paired-clique reduction. Standard Python 3.10+."""
from functools import lru_cache
from itertools import combinations, product
from math import factorial
import json

if not __debug__:
    raise SystemExit("Run without optimization; assertions are part of this replay.")


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bitset(indices):
    mask = 0
    for i in indices:
        mask |= 1 << i
    return mask


def partitions(mask):
    """All set partitions in canonical block order, without symmetry assumptions."""
    if mask == 0:
        yield ()
        return
    head = mask & -mask
    rest = mask ^ head
    tail = rest
    while True:
        for others in partitions(rest ^ tail):
            yield (head | tail,) + others
        if not tail:
            break
        tail = (tail - 1) & rest


def graph(x, clauses):
    """A literal is a nonzero signed, one-based index; indices 1..x are primary."""
    req = [(i, s * (i + 1)) for i in range(x) for s in (-1, 1)]
    for j, clause in enumerate(clauses):
        assert len(clause) == 3 and all(clause)
        req.extend((x + j, lit) for lit in clause)
    k = x + len(clauses) + 2
    req.extend([(k - 2, 0), (k - 1, 0)])
    m = len(req)
    edges = {(s, t) for s, t in combinations(range(m), 2)
             if req[s][0] != req[t][0] and
             (not req[s][1] or req[s][1] != -req[t][1])}
    return m, k, edges


def winning(v, y, clauses):
    """Truth table of NOT EXISTS extension satisfying the CNF."""
    for u in product((0, 1), repeat=y):
        b = v + u
        if all(any((lit > 0) == b[abs(lit) - 1] for lit in row) for row in clauses):
            return False
    return True


def graph_win(v, m, k, edges):
    omit = {2 * i + 1 - b for i, b in enumerate(v)}
    for tup in combinations([i for i in range(m) if i not in omit], k):
        if all(e in edges for e in combinations(tup, 2)):
            return False
    return True


def weights(x, m, k, edges):
    # 0,1 are gates; real keys 2..m+1, extra key m+2;
    # each key i has mate i+(m+1); pin vertices come last.
    n = 2 + 2 * (m + 1) + x
    W = 2 * m + 2
    R = 2 * W + 1
    M = n * R + 1
    w = [[0 if i == j else -M for j in range(n)] for i in range(n)]
    assert k >= 2 and 2 * x <= m
    assert all((2 * i, 2 * i + 1) not in edges for i in range(x))

    def set_w(i, j, value):
        assert i != j and w[i][j] == -M
        w[i][j] = w[j][i] = value

    set_w(0, 1, 1 - k * W)
    for i in range(m + 1):
        for g in (0, 1):
            set_w(g, 2 + i, W)
        set_w(2 + i, 3 + m + i, W + 1 if i == m else 2 * W - 1)
        if i < m:
            set_w(2 + m, 2 + i, -2)
    for s, t in edges:
        set_w(2 + s, 2 + t, 0)
    for i in range(x):
        for b in (0, 1):
            set_w(n - x + i, 2 + 2 * i + b, R)
    assert all(w[i][i] == 0 and w[i] == [row[i] for row in w] for i in range(n))
    return w


def canonical(v, m):
    hold = {2 * i + 1 - bit: i for i, bit in enumerate(v)}
    blocks = [1, 2]
    for i in range(m + 1):
        key, pal = 1 << (2 + i), 1 << (3 + m + i)
        if i in hold:
            blocks += [key | (1 << (4 + 2 * m + hold[i])), pal]
        else:
            blocks += [key | pal]
    return tuple(sorted(blocks))


def direct_shapley(w):
    """For every player-containing subset evaluate the original factorial sum."""
    n = len(w)
    worth = [sum(w[i][j] for i in members(s) for j in members(s)) for s in range(1 << n)]
    assert worth[0] == 0
    pay = [[None] * n for _ in worth]
    ct = 0
    for whole in range(1, 1 << n):
        k = whole.bit_count()
        for i in members(whole):
            rest = whole ^ (1 << i)
            sub = rest
            total = 0
            while True:
                t = sub.bit_count()
                weight = factorial(t) * factorial(k - t - 1)
                total += weight * (worth[sub | (1 << i)] - worth[sub])
                if not sub:
                    break
                sub = (sub - 1) & rest
            q, rem = divmod(total, factorial(k))
            assert rem == 0 and q == sum(w[i][j] for j in members(whole))
            pay[whole][i] = q
            ct += 1
        assert sum(pay[whole][i] for i in members(whole)) == worth[whole]
    return pay, ct


def direct(w):
    """Enumerate every source; first prune by profitable singleton and standalone pair exits.
    For remaining sources enumerate every destination without excluding hostile pairs.
    Use precisely the maximal set of strict improvers as candidate movers.
    """
    n = len(w)
    total = (1 << n) - 1
    pay, checked = direct_shapley(w)
    viable = []
    count = 0
    clean = [all(pay[s][i] >= 0 for i in members(s)) for s in range(total + 1)]
    for pi in partitions(total):
        count += 1
        if all(clean[s] for s in pi):
            old = [0] * n
            prev = [0] * n
            for s in pi:
                for i in members(s):
                    old[i], prev[i] = s, pay[s][i]
            if any(prev[i] < w[i][j] and prev[j] < w[i][j]
                   for i, j in combinations(range(n), 2)):
                continue
            viable.append((tuple(sorted(pi)), old, prev))
    tested, stable = 0, []
    # Batch all surviving sources against the same full enumeration.
    for dest in partitions(total):
        if not viable:
            break
        now = [0] * n
        score = [0] * n
        for s in dest:
            for i in members(s):
                now[i], score[i] = s, pay[s][i]
        cut = []
        for z, (_, old, prev) in enumerate(viable):
            tested += 1
            stationary = sum(1 << i for i in range(n) if score[i] <= prev[i])
            if stationary != total and all(((old[i] ^ now[i]) & stationary) == 0
                                           for i in members(stationary)):
                cut.append(z)
        for z in reversed(cut):
            del viable[z]
    stable.extend(pi for pi, _, _ in viable)
    return set(stable), (count, tested, checked)


def exact(w):
    """Generic integer game solver. No knowledge of gates, keys, or pins.

    An edge remains fatal if it outweighs all positive incident weights at
    both endpoints. No individually rational partition has such a pair;
    neither can a deviation create one (both endpoint players would lose).
    """
    n = len(w)
    all_nodes = (1 << n) - 1
    high = [sum(max(a, 0) for a in row) for row in w]
    allowed = [bitset(j for j in range(n) if w[i][j] >= -max(high[i], high[j]))
               for i in range(n)]

    def cliques(pool, prefix=0):
        while pool:
            single = pool & -pool
            i = single.bit_length() - 1
            pool ^= single
            yield prefix | single
            yield from cliques(pool & allowed[i], prefix | single)

    val = {s: {i: sum(w[i][j] for j in members(s)) for i in members(s)}
           for s in cliques(all_nodes)}
    ir = [s for s in val if min(val[s].values()) >= 0]
    # If a pair (i,j) guarantees j a strict gain whenever separate, stable i
    # must receive the pair payoff or more. If already together we check the
    # same lower bound for i over *all* IR cells containing both explicitly.
    floor = [0] * n
    for i in range(n):
        for j in range(n):
            if w[i][j] <= 0:
                continue
            if all((i in val[s] or val[s][j] < w[i][j]) for s in ir if j in val[s]):
                floor[i] = max(floor[i], min([w[i][j]] +
                    [val[s][i] for s in ir if i in val[s] and j in val[s]]))
    pool = [[] for _ in range(n)]
    for s in ir:
        if all(v >= floor[i] for i, v in val[s].items()):
            for i in val[s]:
                pool[i].append(s)

    def sources(free):
        if not free:
            yield ()
            return
        i = min(members(free), key=lambda j: len(pool[j]))
        for s in pool[i]:
            if not s & ~free:
                for tail in sources(free ^ s):
                    yield (s,) + tail

    def blocked(pi):
        old = {i: s for s in pi for i in val[s]}
        assert len(old) == n and sum(pi) == all_nodes
        prev = [val[old[i]][i] for i in range(n)]
        cap = [max(val[s][i] for s in val if i in val[s]) for i in range(n)]
        forced = bitset(i for i in range(n) if cap[i] == prev[i])
        entries = [[] for _ in range(n)]
        for s, payoff in val.items():
            stay = [i for i in payoff if payoff[i] <= prev[i]]
            label = old[stay[0]] if stay else 0
            if any(old[i] != label for i in stay) or (label & forced) & ~s:
                continue
            gain = len(stay) < len(payoff)
            for i in payoff:
                entries[i].append((s, label, gain))
        for opts in entries:
            opts.sort(key=lambda e: (not e[2], -e[0].bit_count()))

        @lru_cache(None)
        def fill(rest, used, changed):
            if not rest:
                return changed
            i = min(members(rest), key=lambda j: len(entries[j]))
            return any(fill(rest ^ s, used | l, changed or g)
                       for s, l, g in entries[i] if not ((s & ~rest) or (l & used)))
        return fill(all_nodes, 0, False)

    candidates = list(sources(all_nodes))
    return {tuple(sorted(pi)) for pi in candidates if not blocked(pi)}, (len(val), len(candidates))


def small_tests():
    checked = []
    for x, m, k, family in [
        (0, 2, 2, [set(), {(0, 1)}]),
        (1, 2, 2, [set()]),
        (1, 3, 2, [{(1, 2)}, {(0, 2), (1, 2)}]),
    ]:
        for edges in family:
            w = weights(x, m, k, edges)
            result, counts = direct(w)
            result_fast, _ = exact(w)
            assert result == result_fast
            labels = [v for v in product((0, 1), repeat=x) if graph_win(v, m, k, edges)]
            assert result == {canonical(v, m) for v in labels}
            checked.append(dict(n=len(w), primary=x, m=m, k=k, edges=sorted(edges),
                                partitions=counts[0], destination_pairs=counts[1],
                                shapley_entries=counts[2], stable=len(result)))
    return checked


def formula_tests():
    formulas = [
        (0, 0, []),
        (0, 1, [(1, 1, 1)]),
        (0, 1, [(1, 1, 1), (-1, -1, -1)]),
        (1, 0, [(1, 1, 1)]),
        (1, 1, [(1, -1, 2)]),
        (1, 1, [(-1, 2, 2), (1, -2, -2)]),
        (1, 1, [(1, 2, 2), (1, -2, -2)]),
        (2, 1, [(1, -2, 3), (1, -2, -3)]),
    ]
    report = []
    for x, y, clauses in formulas:
        m, k, edges = graph(x, clauses)
        w = weights(x, m, k, edges)
        assert len(w) == 5 * x + 6 * len(clauses) + 8
        solutions, checks = exact(w)
        assignments = []
        for v in product((0, 1), repeat=x):
            flag = winning(v, y, clauses)
            assert flag == graph_win(v, m, k, edges) == (canonical(v, m) in solutions)
            if flag:
                assignments.append(v)
        assert solutions == {canonical(v, m) for v in assignments}
        report.append(dict(x=x, y=y, cnf=clauses, n=len(w), cells=checks[0],
                           candidates=checks[1], stable=len(solutions), winners=assignments))
    return report


def truth_table_sweep():
    # All pairs of ordered clauses over one primary and one extension variable.
    clauses = list(product((-2, -1, 1, 2), repeat=3))
    count = wins = 0
    for cnf in product(clauses, repeat=2):
        m, k, edges = graph(1, cnf)
        for v in [(0,), (1,)]:
            flag = winning(v, 1, cnf)
            assert flag == graph_win(v, m, k, edges)
            count += 1
            wins += flag
    return dict(assignment_tests=count, winners=wins)


if __name__ == "__main__":
    print(json.dumps(dict(unrestricted=small_tests(), cnf=formula_tests(),
                          truth_table=truth_table_sweep()), indent=2, sort_keys=True))
