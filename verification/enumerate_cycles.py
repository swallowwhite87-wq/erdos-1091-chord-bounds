# SPDX-License-Identifier: Apache-2.0
"""Erdős 1091 construction. Python 3, no external dependencies.
Run: python enumerate_cycles.py 5 7 9 11
"""

import sys
from collections import Counter


def build(n):
    if n < 5 or n % 2 == 0:
        raise ValueError("Expected an odd integer >= 5")
    adj = {v: set() for v in ["v"] + [f"{t}{i}" for i in range(n) for t in "xyab"]}
    for i in range(n):
        x, y, a, b = (t + str(i) for t in "xyab")
        for u, w in [
            (x, "x" + str((i + 1) % n)),
            (x, y),
            (y, a),
            (y, b),
            (a, b),
            ("v", a),
            ("v", b),
        ]:
            adj[u].add(w)
            adj[w].add(u)
    return adj


def color(adj, k):
    # Backtracking using saturation degree. Unused colors are interchangeable.
    used = {}

    def visit():
        if len(used) == len(adj):
            return True

        def forbidden(v):
            return {used[w] for w in adj[v] if w in used}

        v = max(
            (w for w in adj if w not in used),
            key=lambda w: (len(forbidden(w)), len(adj[w])),
        )
        for c in range(min(k, 1 + len(set(used.values())))):
            if c not in forbidden(v):
                used[v] = c
                if visit():
                    return True
                del used[v]
        return False

    if visit():
        assert all(used[i] != used[j] for i in adj for j in adj[i])
        return used.copy()


def cycles(adj):
    # Enumerate all simple undirected cycles once, by minimum vertex and orientation.
    ids = {v: i for i, v in enumerate(adj)}

    def dfs():
        v = path[-1]
        for u in adj[v]:
            if u == path[0] and len(path) >= 3 and ids[path[1]] < ids[v]:
                yield tuple(path)
            elif ids[u] > ids[path[0]] and u not in seen:
                path.append(u)
                seen.add(u)
                yield from dfs()
                seen.remove(u)
                path.pop()

    for root in adj:
        path, seen = [root], {root}
        yield from dfs()


def check(n):
    g = build(n)
    edges = [(v, w) for v in g for w in g[v] if v < w]
    assert len(g) == 4 * n + 1 and len(edges) == 7 * n
    assert not any(
        b in g[a] for v, w in edges for a in g[v] & g[w] for b in (g[v] & g[w]) - {a}
    )
    assert color(g, 3) is None and color(g, 4) is not None
    for v, w in edges:
        g[v].remove(w)
        g[w].remove(v)
        assert color(g, 3) is not None, (v, w)
        g[v].add(w)
        g[w].add(v)
    stats = Counter()
    for path in cycles(g):
        s = set(path)
        chords = sum(len(g[v] & s) for v in s) // 2 - len(path)
        stats[len(path) % 2, chords] += 1
    total = sum(stats.values())
    odd = sum(count for (parity, ch), count in stats.items() if parity)
    maximum = max(c for p, c in stats)
    oddmax = max(c for p, c in stats if p)
    assert (maximum, oddmax) == (5, 4)
    assert total == 1 + 3 * n + 16 * n * (n - 1)
    print(
        f"n={n}: V={len(g)}, E={len(edges)}, K4-free, chi=4, all edge deletions 3-colorable,"
        f" cycles={total}, odd={odd}, max={maximum}, odd max={oddmax}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    for size in list(map(int, sys.argv[1:])) or [5, 7, 9, 11]:
        check(size)
