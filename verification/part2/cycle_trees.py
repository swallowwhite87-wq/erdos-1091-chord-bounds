# SPDX-License-Identifier: Apache-2.0
"""Exhaust the cycle-tree case. Increase --max-order to search larger trees.
Requires Python 3.12 and NetworkX 3.7. No SAT solver is used here.
"""

import argparse
from collections import Counter
from itertools import permutations, product

import networkx as nx


def lengths(tree, budget, i=0):
    if i == len(tree):
        if budget == 0:
            yield ()
        return
    need = max(3, tree.degree[i]) | 1
    for n in range(need, budget - 3 * (len(tree) - i - 1) + 1, 2):
        for rest in lengths(tree, budget - n, i + 1):
            yield (n,) + rest


def shapes(k, d):
    # Fix one attachment at slot zero by rotation. Keep one mirror image.
    if d == 0:
        yield ()
        return
    for t in permutations(range(1, k), d - 1):
        if t <= tuple(k - i for i in t):
            yield (0,) + t


def graphs(N):
    for b in range(1, (N - 1) // 3 + 1):
        if (N - 1 - b) % 2:
            continue
        for tree in [nx.empty_graph(1)] if b == 1 else nx.nonisomorphic_trees(b):
            for ks in lengths(tree, N - 1):
                # Use integer labels 0...b-1, irrespective of iteration order.
                start = [sum(ks[:i]) for i in range(b)]
                for places in product(
                    *(shapes(ks[i], tree.degree[i]) for i in range(b))
                ):
                    G = nx.Graph()
                    for i in range(b):
                        nx.add_cycle(G, range(start[i], start[i] + ks[i]))

                    def terminal(i, j):
                        return start[i] + places[i][sorted(tree[i]).index(j)]

                    for i, j in tree.edges:
                        G.add_edge(terminal(i, j), terminal(j, i))
                    free = [x for x in G if G.degree[x] == 2]
                    G.add_edges_from((N - 1, x) for x in free)
                    candidate = any(
                        ks[i] == b - 1
                        and tree.degree[i] == b - 1
                        and all(ks[j] == 3 for j in tree if j != i)
                        for i in tree
                    )
                    yield G, candidate, ks, places


def audit(N):
    hist = Counter()
    for G, candidate, ks, places in graphs(N):
        assert len(G) == N and all(G.degree[i] == 3 for i in range(N - 1))
        # Direct count on induced vertex sets along cycles, independent of the proof.
        best = -1
        for c in nx.simple_cycles(G):
            if len(c) % 2 == 0:
                continue
            V = set(c)
            chords = sum(sum(y in V for y in G[x]) for x in c) // 2 - len(c)
            best = max(best, chords)
            if best > 4:
                break
        if best < 4 or (best == 4) != candidate:
            raise AssertionError((N, best, ks, places, G.edges))
        hist[min(best, 5)] += 1
    print(
        f"N={N}: labelled layouts modulo local dihedral symmetries={sum(hist.values())}, "
        f"odd maximum 4={hist[4]}, odd maximum >4={hist[5]}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-order", type=int, default=22)
    args = parser.parse_args()
    for N in range(11, args.max_order + 1):
        audit(N)
