"""Construct possible low components by propagating the colours
forced when the three hubs form a triangle. Requires NetworkX.
"""

import sys
from itertools import permutations, product

import networkx as nx
from shapes import ports, sizes


def assignments(t, ks, order, parent, j=0, colour=None):
    if colour is None:
        colour = {}
    if j == len(order):
        yield colour
        return
    i = order[j]
    sons = sorted(v for v in t[i] if v != parent[i])
    top = [] if j == 0 else [colour[parent[i]][1][i]]
    rem = [c for c in range(3) if c not in top]
    if ks[i] == 1:
        opts = permutations(rem, len(sons))
        if not j:
            opts = [tuple(rem[: len(sons)])]
    else:
        opts = [(top[0] if top else 0,) * len(sons)]
    for v in opts:
        a = dict(zip(sons, v))
        if top:
            a[parent[i]] = top[0]
        if ks[i] == 1:
            missing = [k for k in rem if k not in v]
        else:
            missing = [(top[0] if top else 0)] * (ks[i] - len(a))
        colour[i] = (missing, a)
        yield from assignments(t, ks, order, parent, j + 1, colour)


def graphs(n):
    for b in range(1 + (n % 2 == 0), n + 1, 2):
        for t in [nx.empty_graph(1)] if b == 1 else nx.nonisomorphic_trees(b):
            root = max(t, key=t.degree.__getitem__)
            parent = {root: None}
            parent.update((b, a) for a, b in nx.bfs_edges(t, root))
            order = list(parent)
            for ks in sizes(t, n):
                start = [sum(ks[:i]) for i in range(b)]
                rim = [
                    (start[i] + j, start[i] + (j + 1) % k)
                    for i, k in enumerate(ks)
                    if k > 1
                    for j in range(k)
                ]
                for layout in product(*(ports(ks[i], len(t[i])) for i in range(b))):

                    def pos(i, j):
                        return start[i] + layout[i][sorted(t[i]).index(j)]

                    base = rim + [(pos(i, j), pos(j, i)) for i, j in t.edges]
                    free = [
                        [start[i] + j for j in range(k) if j not in layout[i]]
                        for i, k in enumerate(ks)
                    ]
                    for data in assignments(t, ks, order, parent):
                        deg = [0, 0, 0]
                        spokes = []
                        for i in t:
                            for j, h in enumerate(data[i][0]):
                                deg[h] += 1
                                spokes.append(
                                    (start[i] if ks[i] == 1 else free[i][j], n + h)
                                )
                        if min(deg) < 2:
                            continue
                        yield base + spokes + [(n, n + 1), (n, n + 2), (n + 1, n + 2)]


def bad(g, n):
    # DFS from a high vertex. A low-only cycle is automatically chordless.
    def loop(j, path, extra, length):
        for k in g[j]:
            if k == v:
                if length >= 5 and length % 2 and extra >= 4:
                    return True
            elif k in path or n <= k < v:
                continue
            else:
                change = len(path.intersection(g[k])) - 1
                path.add(k)
                if loop(k, path, extra + change, length + 1):
                    return True
                path.remove(k)
        return False

    for v in range(n, n + 3):
        if loop(v, {v}, -1, 1):
            return True
    return False


def run(N):
    for n in range(1, N - 2):
        total = 0
        for edges in graphs(n):
            g = [set() for _ in range(n + 3)]
            for p, q in edges:
                g[p].add(q)
                g[q].add(p)
            assert all(len(s) == 3 for s in g[:n])
            total += 1
            if not bad(g, n):
                print("possible exception", n + 3, edges, flush=True)
                return
        print("vertices", n + 3, "layouts", total, "survivors 0", flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]))
