"""Stress test the 18-interval routing refinement. Requires strip_check.py, Python 3.12.
Build actual graph edges, insert the required auxiliary vertices in a reserved
gap, and compute induced counts and simplicity directly. Finite tests only.
"""

import sys
from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from strip_check import contacts, count_extra, edge, flatten, is_bipartite, put


def supply(contact):
    """Edges credited to this contact, using any high neighbours."""
    low = contact.path[:-1]
    walked = {frozenset(e) for e in zip(contact.path, contact.path[1:])}
    available = {frozenset((p, q)) for p in low for q in g[p] if q < 0 or q in low}
    free = sorted(available - walked, key=lambda e: tuple(sorted(e)))
    assert len(free) == contact.gain
    return free


def initialise(word, rng):
    global g, width, table, hubs, direct, needed, parities, fresh
    # Vary lengths and orders while preserving parity sites.
    if len(word) % 2:
        word = word * 2
    blocks = []
    for j in range(18):
        step = 2 * rng.randrange(len(word) // 2)
        blocks.append((word[step:] + word[:step]) * (1 + (j % 5 == 3)))
    width = sum(map(len, blocks))
    hubs = sorted({x for x in flatten(word) if isinstance(x, int)})
    g = defaultdict(set)
    nxt = [width]
    i = 0
    for block in blocks:
        for motif in block:
            if i:
                edge(g, i - 1, i)
            put(g, motif, i, nxt)
            i += 1
    fresh = nxt[0]
    table = []
    i = 0
    for block in blocks:
        d = defaultdict(list)
        for motif in block:
            for t in contacts(g, i, width):
                d[t.hub].append(t)
            i += 1
        table.append(d)

    def profile(d):
        return {
            h: (
                {t.parity for t in d[h]},
                min(2, max(t.gain for t in d[h])),
                any(len(t.path) == 2 for t in d[h]),
            )
            for h in d
        }

    p = profile(table[0])
    assert all(profile(d) == p for d in table)
    parities = [h for h in hubs if len(p[h][0]) == 2]
    direct = next((h for h in hubs if p[h][2]), None)
    active = [h for h in hubs if p[h][1] >= 1]
    if direct is not None:
        needed = [direct]
    elif len(active) >= 3:
        needed = active[:3]
    else:
        assert len(active) == 2
        if not all(p[h][1] == 2 for h in active):
            assert all(
                isinstance(t, tuple)
                and t[0] == "B"
                and all(isinstance(x, int) for x in t[1:])
                for t in word
            )
            assert len(parities) == 2
            needed = []
        else:
            needed = active


def route(start, finish, flip, stats):
    """Build the route. flip is a high label for a cycle; otherwise build an open path."""
    cyc = flip is not None
    if cyc:
        order = [flip] + [s for s in needed if s != flip]
        pairs = list(zip(order, order[1:] + [flip]))
    else:
        order = [start] + [s for s in needed if s not in [start, finish]] + [finish]
        pairs = list(zip(order, order[1:]))
    ptr = 1
    base = set(order)
    credited = set()
    pieces = []

    def choose(h, slot, force=None):
        if h >= 0:
            return (h,)
        opts = table[slot][h]
        if force is not None:
            c = min((z for z in opts if z.parity == force), key=lambda z: z.gain)
        else:
            c = max(opts, key=lambda z: z.gain)
            if direct is None:
                for e in supply(c):
                    if len(credited) < 4:
                        credited.add(e)
        return c.path

    for i, (a, b) in enumerate(pairs):
        left = choose(a, ptr, 0 if i == 0 and cyc else None)
        if a < 0:
            ptr += 1
        if i == 0:
            gap = ptr
            ptr += 8
        right = choose(b, ptr)
        if b < 0:
            ptr += 1
        pieces.append((left, right))
    assert ptr <= 17
    aux = []
    if direct is not None:
        for j in range(4):
            t = next(t for t in table[gap + j][direct] if len(t.path) == 2)
            credited.add(frozenset(t.path))
    else:
        assert len(credited) == 4
        aux = sorted({y for e in credited for y in e if y < 0 and y not in base})
    assert len(aux) <= 4
    stats["max helpers"] = max(stats["max helpers"], len(aux))
    stats["with helpers"] += int(bool(aux))
    tmp = [pieces[0][0]]
    for j, h in enumerate(aux):
        tmp.append(table[gap + 2 * j][h][0].path)
        tmp.append(table[gap + 2 * j + 1][h][0].path)
    tmp.append(pieces[0][1])
    pieces = list(zip(tmp[::2], tmp[1::2])) + pieces[1:]

    def build():
        walk = []
        for left, right in pieces:
            assert left[0] < right[0]
            part = (
                list(reversed(left)) + list(range(left[0] + 1, right[0])) + list(right)
            )
            if walk:
                assert walk[-1] == part[0]
                walk.extend(part[1:])
            else:
                walk = part
        if cyc:
            assert walk[0] == walk[-1]
            walk.pop()
        assert count_extra(g, walk, cyc) >= 4
        actual = {frozenset((x, y)) for x in walk for y in g[x] if y in walk}
        used = {frozenset(e) for e in zip(walk, walk[1:] + walk[: int(cyc)])}
        assert credited <= actual - used
        return walk

    p = build()
    if cyc:
        pieces[0] = (choose(flip, 1, 1), pieces[0][1])
        q = build()
        assert (len(p) + len(q)) % 2 == 1
        stats["flips"] += 1
    else:
        assert (p[0], p[-1]) == (start, finish)
        mid = [fresh] if len(p) % 2 == 0 else [fresh, fresh + 1]
        outside = [finish] + mid + [start]
        for x, y in zip(outside, outside[1:]):
            edge(g, x, y)
        assert len(p + mid) % 2 and count_extra(g, p + mid, True) >= 4
        for x, y in zip(outside, outside[1:]):
            g[x].remove(y)
            g[y].remove(x)
        for x in mid:
            del g[x]
        stats["boundary pairs"] += 1


def test(words):
    rng = Random(1091)
    stats = Counter()
    for w in words:
        initialise(w, rng)
        stats["templates"] += 1
        if not needed:
            # All-cell single-leaf case handled in strip_check.py.
            assert parities
            stats["direct contradiction"] += 1
            continue
        if not parities:
            assert is_bipartite(g)
            stats["aligned"] += 1
        for h in parities:
            route(None, None, h, stats)
        pairs = list(combinations([0] + hubs + [width - 1], 2))
        if len(pairs) > 40:
            pairs = rng.sample(pairs, 40) + [(0, width - 1)]
        for x, y in pairs:
            route(x, y, None, stats)
    for key in sorted(stats):
        print(key, stats[key])


def examples():
    a, b, c, d = -1, -2, -3, -4
    for word in [
        [a],
        [a, b],
        [a, b, c, d],
        [("B", a, b)],
        [("C", a, b)],
        [("B", c, ("B", a, b))],
        [("B", a, ("B", a, b)), ("B", a, b)],
        [("B", a, b), ("B", a, c), ("B", b, c)],
    ]:
        yield word
    rng = Random(1701)
    for h in [4, 6, 8, 13, 21, 31]:
        labels = [-i - 1 for i in range(h)]
        for _ in range(9):
            rng.shuffle(labels)
            slots = []
            for j in range(0, h - 1, 2):
                x, y = labels[j : j + 2]
                z = ("B", x, y)
                slots.append(rng.choice([z, ("C", x, y), ("B", rng.choice(labels), z)]))
            if h % 2:
                slots.append(("B", labels[-1], labels[0]))
            yield slots
            yield [("B", x, y) for x, y in zip(labels, labels[1:] + [labels[0]])]
            yield slots + [rng.choice(labels)]


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions required")
    test(examples())
