# SPDX-License-Identifier: Apache-2.0
"""Alternative finite audit for Wheel1091.lean.
Install networkx==3.7 z3-solver==5.5.0.0 or compatible versions.
Run: python solver.py 5 7 9
"""

import sys
from functools import reduce

import networkx as nx
import z3 as z


def graph(n):
    if n < 5 or n % 2 != 1:
        raise ValueError("Odd rim >= 5 required")
    # Build from an ordinary wheel and copies of K4 by Hajós joins.
    g = nx.wheel_graph(n + 1)
    for i in range(1, n + 1):
        k4 = nx.complete_graph([0, n + 3 * i - 2, n + 3 * i - 1, n + 3 * i])
        g.remove_edge(0, i)
        k4.remove_edge(0, n + 3 * i)
        g = nx.compose(g, k4)
        g.add_edge(i, n + 3 * i)
    return g


def require(s, expected):
    result = s.check()
    if result != expected:
        raise RuntimeError(
            (expected, result, s.reason_unknown() if result == z.unknown else s.model())
        )


def check(n):
    g = graph(n)
    nodes = sorted(g)
    edges = sorted(g.edges())

    def solver():
        s = z.Solver()
        s.set(timeout=90000)
        return s

    # Standalone 3-colourability queries. Fix the colours on one triangle by symmetry.
    c = [z.Int(f"c{i}") for i in nodes]
    for omitted in [None] + edges:
        h = g.copy()
        if omitted is not None:
            h.remove_edge(*omitted)
        s = solver()
        s.add([z.And(v >= 0, v < 3) for v in c])
        s.add([c[u] != c[v] for u, v in h.edges()])
        u, v, w = next(t for t in nx.enumerate_all_cliques(h) if len(t) == 3)
        s.add(c[u] == 0, c[v] == 1, c[w] == 2)
        require(s, z.unsat if omitted is None else z.sat)
    # Choose vertices and edges directly. A connected, nonempty simple
    # 2-regular graph is a cycle. Connectivity is expressed by a descending
    # rank path from every chosen vertex to the lowest-numbered chosen vertex.
    P = [z.Bool(f"p{i}") for i in nodes]
    D = [z.Int(f"d{i}") for i in nodes]
    E = {frozenset((u, v)): z.Bool(f"e{u}_{v}") for u, v in edges}

    def e(u, v):
        return E[frozenset((u, v))]

    s = solver()
    s.add(z.Or(P))
    for u in nodes:
        inc = [(e(u, v), 1) for v in g[u]]
        s.add(z.If(P[u], z.PbEq(inc, 2), z.PbEq(inc, 0)))
        s.add(
            z.Implies(
                z.And(P[u], z.Or(P[:u])),
                z.Or([z.And(e(u, v), D[v] < D[u]) for v in g[u]]),
            )
        )
    # Count chords directly as unused edges between two selected vertices.
    chords = [(z.And(P[u], P[v], z.Not(e(u, v))), 1) for u, v in edges]
    odd = reduce(z.Xor, P)
    for parity, bound, answer in [
        (False, 5, z.sat),
        (True, 4, z.sat),
        (False, 6, z.unsat),
        (True, 5, z.unsat),
    ]:
        s.push()
        s.add(z.PbGe(chords, bound))
        if parity:
            s.add(odd)
        require(s, answer)
        s.pop()
    print(
        f"n={n}: {len(nodes)} vertices, {len(edges)} edges, 3-color UNSAT, "
        f"all {len(edges)} edge deletions SAT, >=5 SAT, odd >=4 SAT, >=6 UNSAT, odd >=5 UNSAT",
        flush=True,
    )


if __name__ == "__main__":
    print("NetworkX", nx.__version__, "Z3", z.get_version_string(), flush=True)
    for n in list(map(int, sys.argv[1:])) or [5, 7, 9]:
        check(n)
