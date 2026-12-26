# SPDX-License-Identifier: Apache-2.0
"""Cross-check small upper witnesses with NetworkX and exhaustive 3-colourings.
A selected vertex set is tested against the full ambient edge list.
"""

from itertools import product

import networkx as nx


def graph8(k):
    g = nx.Graph()
    g.add_edge("u", "v")
    for i in range(k):
        g.add_edges_from(
            [
                ("u", f"x{i}"),
                ("v", f"x{i}"),
                (f"x{i}", f"y{i}"),
                (f"y{i}", f"y{(i + 1) % k}"),
            ]
        )
    return nx.convert_node_labels_to_integers(g)


def validate(g, expected):
    n = len(g)
    assert set(g) == set(range(n)) and nx.is_connected(g)
    edges = set(g.edges)
    missing = edges.copy()
    # Pin one vertex to colour zero; every 3-colouring has such a permutation.
    for tail in product(range(3), repeat=n - 1):
        c = (0,) + tail
        bad = [e for e in edges if c[e[0]] == c[e[1]]]
        assert bad, "graph is 3-colourable"
        if len(bad) == 1:
            missing.discard(bad[0])
    assert not missing, "some single-edge deletion still needs four colours"
    # A 3-colouring after deleting an edge extends with one new colour.
    maxima = [-1, -1]
    for path in nx.simple_cycles(g):
        t = len(path) % 2
        edges_used = {frozenset((u, path[j - 1])) for j, u in enumerate(path)}
        count = sum(
            u in path and v in path and frozenset((u, v)) not in edges_used
            for u, v in edges
        )
        maxima[t] = max(maxima[t], count)
    assert maxima[1] == expected, (n, maxima)
    print(f"N={n}: 4-critical; even max={maxima[0]}; odd max={maxima[1]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    validate(nx.wheel_graph(6), 2)
    validate(
        nx.Graph(
            [
                (0, 1),
                (0, 2),
                (0, 3),
                (0, 4),
                (1, 2),
                (1, 5),
                (2, 5),
                (3, 4),
                (3, 6),
                (4, 6),
                (5, 6),
            ]
        ),
        4,
    )
    validate(graph8(3), 3)
    validate(
        nx.Graph(
            [
                (0, 1),
                (0, 2),
                (0, 3),
                (0, 4),
                (0, 5),
                (1, 2),
                (1, 6),
                (2, 6),
                (3, 4),
                (3, 5),
                (4, 7),
                (5, 8),
                (6, 7),
                (6, 8),
                (7, 8),
            ]
        ),
        6,
    )
    validate(
        nx.Graph(
            [
                (0, 1),
                (0, 2),
                (0, 3),
                (1, 2),
                (1, 3),
                (2, 4),
                (3, 6),
                (4, 5),
                (4, 6),
                (5, 7),
                (5, 8),
                (6, 9),
                (7, 8),
                (7, 9),
                (8, 9),
            ]
            + [(2, 5)]
        ),
        4,
    )
    validate(
        nx.Graph(
            [
                (0, 1),
                (0, 2),
                (0, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
                (2, 4),
                (2, 5),
                (2, 8),
                (3, 9),
                (3, 10),
                (4, 9),
                (5, 10),
                (6, 7),
                (6, 8),
                (7, 8),
                (9, 10),
            ]
        ),
        4,
    )
    validate(graph8(5), 7)
