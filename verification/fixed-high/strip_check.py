"""Finite stress tests of the strip routing argument, using only Python 3.12.

These tests exercise explicit paths and induced edge counts on labelled cells.
They do not certify the universal argument. No graph library or SAT solver used.
"""

import sys
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from typing import NamedTuple


class Contact(NamedTuple):
    path: tuple
    vertex: int
    hub: int
    parity: int
    gain: int


def edge(g, x, y):
    assert x != y and y not in g[x]
    g[x].add(y)
    g[y].add(x)


def put(g, desc, x, counter):
    # Negative numbers denote hubs. Each cell is direct or has a rooted
    # low subtree. Tuples denote a binary fork (B) or an odd cycle (C).
    if isinstance(desc, int):
        edge(g, x, desc)
        return
    k = len(desc) if desc[0] == "C" else 1
    ids = list(range(counter[0], counter[0] + k))
    counter[0] += k
    edge(g, x, ids[0])
    if desc[0] == "B":
        assert len(desc) == 3
        for sub in desc[1:]:
            put(g, sub, ids[0], counter)
    else:
        assert k >= 3 and k % 2 == 1
        for i, v in enumerate(ids):
            edge(g, v, ids[i - 1])
        for i in range(1, k):
            put(g, desc[i], ids[i], counter)


def contacts(g, i, width):
    def dfs(path):
        y = path[-1]
        if y < 0:
            inside = set(path[:-1])
            # All low-low edges on the contact, and all incident high edges.
            raw = sum(
                1 for p in inside for t in g[p] if t < 0 or (t in inside and p < t)
            )
            yield Contact(path, i, y, (i + len(path) - 1) % 2, raw - len(path) + 1)
            return
        for t in sorted(g[y]):
            if t not in path and not 0 <= t < width:
                yield from dfs(path + (t,))

    yield from dfs((i,))


def is_bipartite(g):
    shade = {}
    for x in g:
        if x in shade:
            continue
        shade[x] = 0
        todo = [x]
        while todo:
            v = todo.pop()
            for u in g[v]:
                if u not in shade:
                    shade[u] = 1 - shade[v]
                    todo.append(u)
                elif shade[u] == shade[v]:
                    return False
    return True


def count_extra(g, path, cycle):
    assert len(set(path)) == len(path) and len(path) >= 2
    assert all(y in g[x] for x, y in zip(path, path[1:]))
    if cycle:
        assert len(path) >= 3 and path[0] in g[path[-1]]
    vertices = set(path)
    return sum(len(g[x] & vertices) for x in vertices) // 2 - len(path) + (not cycle)


def check(word, stats):
    # Double odd-length words to fix absolute parity across copies.
    if len(word) % 2:
        word = word + word
    hubs = sorted({i for i in flatten(word) if isinstance(i, int)})
    R = 2 * len(hubs) + 6
    L = len(word)
    W = L * R
    g = defaultdict(set)
    nxt = [W]
    for i, desc in enumerate(word * R):
        if i:
            edge(g, i, i - 1)
        put(g, desc, i, nxt)
    assert all(len(g[x]) == (2 if x in [0, W - 1] else 3) for x in g if x >= 0)
    book = [{h: [] for h in hubs} for _ in range(R)]
    for i in range(W):
        for t in contacts(g, i, W):
            book[i // L][t.hub].append(t)
    parity = {h: {c.parity for c in book[0][h]} for h in hubs}
    best = {h: max(c.gain for c in book[0][h]) for h in hubs}
    for group in book:
        assert all({c.parity for c in group[h]} == parity[h] for h in hubs)
        assert all(max(c.gain for c in group[h]) == best[h] for h in hubs)
    direct = any(isinstance(d, int) for d in word)
    many = sum(best[h] > 0 for h in hubs)
    both = sum(best[h] >= 2 for h in hubs)
    flexible = [h for h in hubs if len(parity[h]) == 2]
    if direct:
        stats["direct"] += 1
    elif many >= 3:
        stats["three or more active"] += 1
    elif both >= 2:
        stats["double gain"] += 1
    else:
        assert len(hubs) == 2 and all(
            d[0] == "B" and isinstance(d[1], int) and isinstance(d[2], int)
            for d in word
        )
        stats["twin-free one-leaf cells"] += 1
        assert len(flexible) == 2

    def route(order, left=False, right=False, cycle=False, force=None):
        # Every segment is specified by two hub endpoints or a low boundary
        # endpoint and a hub. Reserve the first and last copy for boundaries.
        pairs = list(zip(order, order[1:]))
        if cycle:
            pairs.append((order[-1], order[0]))
        if left:
            pairs.insert(0, (None, order[0]))
        if right:
            pairs.append((order[-1], None))
        block = 1
        output = []
        requested = False

        def choose(h):
            nonlocal block, requested
            opts = book[block][h]
            block += 1
            if force is not None and not requested and h == force[0]:
                requested = True
                return min(
                    (c for c in opts if c.parity == force[1]), key=lambda x: x.gain
                )
            return max(opts, key=lambda x: x.gain)

        for a, b in pairs:
            if a is None:
                prefix = [0]
            else:
                prefix = list(reversed(choose(a).path))
            if direct and pairs.index((a, b)) == 0:
                block += 4
            if b is None:
                suffix = [W - 1]
            else:
                suffix = list(choose(b).path)
            assert prefix[-1] < suffix[0]
            piece = prefix + list(range(prefix[-1] + 1, suffix[0])) + suffix
            if output:
                assert piece[0] == output[-1]
                output += piece[1:]
            else:
                output = piece
        assert block <= R - 1
        if cycle:
            assert output[0] == output[-1]
            output.pop()
        return output

    # Vary one incidence only. Test actual simplicity and chord count
    # after the choice, including the case of a single visited hub.
    if flexible:
        for h in flexible:
            t = [route(hubs, cycle=True, force=(h, i)) for i in (0, 1)]
            assert (len(t[0]) - len(t[1])) % 2 == 1
            assert all(count_extra(g, p, True) >= 4 for p in t)
            stats["contact flips"] += 1
    else:
        assert is_bipartite(g)
        stats["aligned strips"] += 1

    # Check every boundary pair, including both low ends. In the final
    # all-single-leaf case only the parity-flip construction is needed.
    if direct or many >= 3 or both >= 2:
        for x, y in combinations([0] + hubs + [W - 1], 2):
            start = x == 0
            end = y == W - 1
            order = (
                ([] if start else [x])
                + [h for h in hubs if h not in (x, y)]
                + ([] if end else [y])
            )
            p = route(order, left=start, right=end)
            assert p[0] == x and p[-1] == y and set(hubs) <= set(p)
            assert count_extra(g, p, False) >= 4
            # Add an external path of incompatible parity, then recount.
            mid = [nxt[0]] if len(p) % 2 == 0 else [nxt[0], nxt[0] + 1]
            ext = [y] + mid + [x]
            for a, b in zip(ext, ext[1:]):
                edge(g, a, b)
            assert len(p + mid) % 2 and count_extra(g, p + mid, True) >= 4
            for a, b in zip(ext, ext[1:]):
                g[a].remove(b)
                g[b].remove(a)
            for t in mid:
                del g[t]
            stats["boundary tests"] += 1
    stats["word templates"] += 1


def flatten(w):
    for x in w:
        if isinstance(x, tuple):
            yield from flatten(x)
        else:
            yield x


def sample():
    stats = Counter()
    rng = Random(1091)
    a, b, c, d = -1, -2, -3, -4
    pair = lambda x, y: ("B", x, y)
    ab = pair(a, b)
    motifs = [
        a,
        b,
        ab,
        pair(c, ab),
        pair(a, ab),
        ("C", a, b),
        ("C", a, b, b, a),
        pair(ab, pair(b, c)),
        ("C", ab, ab),
        ("C", a, ab, b, c),
        ("C", ab, b, c, b),
        ("B", ("C", a, c), ("C", b, c)),
        ("B", ("B", d, ab), ("C", a, d, d, b)),
    ]
    for w in product(motifs, repeat=2):
        check(list(w), stats)
    for n in (2, 4, 6, 8, 10, 12):
        for _ in range(12):
            check(rng.choices(motifs, k=n), stats)
    for word in [
        [a],
        [a, b],
        [a, b, c, d],
        [ab],
        [ab, pair(b, c)],
        [ab, pair(c, d)],
        [pair(c, ab), pair(c, ab)],
    ]:
        check(word, stats)
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled")
    sample()
