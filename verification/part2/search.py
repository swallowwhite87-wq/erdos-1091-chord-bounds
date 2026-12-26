# SPDX-License-Identifier: Apache-2.0
"""Search edge-minimal 4-chromatic graphs with at most three chords per odd cycle.
Python 3.12, python-sat. Run python search.py 7 8 9 10
"""

from itertools import combinations
from time import perf_counter

from pysat.solvers import Solver


def colour(g):
    # All singletons are uncoloured initially.
    c = [-1] * len(g)

    def go(m):
        if min(c) >= 0:
            return True
        choices = [
            (len({c[j] for j in g[i] if c[j] >= 0}), len(g[i]), i)
            for i in range(len(g))
            if c[i] < 0
        ]
        i = max(choices)[-1]
        for x in range(min(m + 1, 3)):
            if all(c[j] != x for j in g[i]):
                c[i] = x
                if go(max(x + 1, m)):
                    return True
        c[i] = -1
        return False

    return c if go(0) else None


def obstruction(g, cap):
    # A cyclic order and any cap+1 extra edges already forbid this graph.
    def visit(first, want):
        u = path[-1]
        if len(path) == want:
            if first in g[u] and path[1] < u:
                edges = [(v, path[i - 1]) for i, v in enumerate(path)]
                extra = [
                    (v, w)
                    for i, v in enumerate(path)
                    for j, w in enumerate(path)
                    if i + 1 < j and (i, j) != (0, want - 1) and w in g[v]
                ]
                if len(extra) > cap:
                    return edges + extra[: cap + 1]
            return
        for w in g[u]:
            if w > first and w not in path:
                path.append(w)
                hit = visit(first, want)
                if hit:
                    return hit
                path.pop()

    for size in range(5, len(g) + 1, 2):
        for i in range(len(g) - size + 1):
            path = [i]
            h = visit(i, size)
            if h:
                return h


def search(n, cap=3):
    start = perf_counter()
    V = range(n)
    pairs = list(combinations(V, 2))
    E = {(i, j): e for e, (i, j) in enumerate(pairs, 1)}
    E.update({(j, i): x for (i, j), x in list(E.items())})
    last = len(pairs)
    s = Solver(name="g4")
    add = s.add_clause
    for u in V:
        # Minimum degree three.
        for a, b in combinations([v for v in V if v != u], 2):
            add([E[u, w] for w in V if w not in (u, a, b)])
    if n > 4:
        for sub in combinations(V, 4):
            add([-E[e] for e in combinations(sub, 2)])
    for u, v in pairs:
        # The lexicographically largest adjacency string over all relabellings
        # cannot increase by transposing u and v. Equal prefixes need an order.
        cond = []
        for w in V:
            if w in (u, v):
                continue
            x, y = E[u, w], E[v, w]
            add(cond + [x, -y])
            last += 1
            add(cond + [-x, -y, last])
            add(cond + [x, y, last])
            cond = [-last]
        # Nonadjacent vertices cannot have comparable neighbourhoods in a
        # vertex-critical graph. Otherwise copy the dominating vertex's colour.
        for a, b in ((u, v), (v, u)):
            clause = [E[a, b]]
            for w in V:
                if w in (u, v):
                    continue
                last += 1
                add([-last, E[a, w]])
                add([-last, -E[b, w]])
                clause.append(last)
            add(clause)
    reasons = [0, 0, 0]
    while s.solve():
        present = set(s.get_model())
        g = [set() for i in V]
        edges = [e for e in pairs if E[e] in present]
        for i, j in edges:
            g[i].add(j)
            g[j].add(i)
        c = colour(g)
        if c:
            add([E[i, j] for i, j in pairs if c[i] == c[j]])
            reasons[0] += 1
            continue
        hit = obstruction(g, cap)
        if hit:
            add([-E[e] for e in hit])
            reasons[1] += 1
            continue
        # The only remaining obstruction is a proper non-3-colourable subgraph.
        H = edges.copy()
        for i, j in edges:
            g[i].remove(j)
            g[j].remove(i)
            if colour(g) is None:
                H.remove((i, j))
            else:
                g[i].add(j)
                g[j].add(i)
        if len(H) == len(edges):
            print("FOUND", n, "cap", cap, edges, flush=True)
            return
        add([-E[e] for e in H])
        reasons[2] += 1
    print(
        f"n={n}, cap={cap}: UNSAT; cuts={reasons}; seconds={perf_counter() - start:.2f}",
        flush=True,
    )
    s.delete()


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--cap", type=int, default=3, choices=range(0, 11))
    parser.add_argument("orders", nargs="+", type=int)
    args = parser.parse_args()
    for n in args.orders:
        if n < 4:
            parser.error("Order must be at least four")
        search(n, args.cap)
