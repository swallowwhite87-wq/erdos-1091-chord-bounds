# Part II · Computational checks

[Paper](../../paper/OddCycles.pdf) · [中文计算记录与图例](README.zh-CN.md) · [Part I verification](../README.md)

Theorem 2 is proved in the manuscript under the hypothesis of **at most one vertex of degree at least four** and order at least 11. Its Lean formalisation is planned for a future update. These experiments have different scopes.

## Cycle trees

After deleting a hub and reducing the graph to a tree of odd cycles, [cycle_trees.py](cycle_trees.py) generates tree shapes, assigns odd cycle lengths and places bridge ends in distinct positions. It factors out rotations and local reflections. Some isomorphic layouts remain. NetworkX enumerates simple cycles until a witness exceeding four chords is found, or all odd cycles have been checked.

For orders 11 through 23, all [3,731 layouts](results/tree-check.txt) agreed with the classification. Equality occurred at orders 13 and 21. This checks the prediction **after** the tree reduction. The proof that every graph in the theorem reduces to such a tree is in Section 4 of the paper.

## Small graphs without a high-vertex restriction

For each order $N$, minimise the maximum chord count over odd cycles across all 4-critical graphs of that order. The following are computational results.

| $N$ | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Observed $g_4(N)$ | 2 | 4 | 3 | 6 | 4 | 4 |

[verify_small.py](verify_small.py) checks the [explicit upper witnesses](results/witnesses.txt) using exhaustive colourings and simple cycles. The additional 12-vertex example in the log is a failed extension of the eight-vertex graph. Its maximum is seven, which says nothing about the minimum over all graphs of that order.

[search.py](search.py) encodes possible edges as Boolean variables. It enforces minimum degree three, excludes proper copies of $K_4$ and rules out comparable open neighbourhoods of nonadjacent vertices. A lexicographically maximal labelling survives the symmetry cuts. Each proposed graph yields a new constraint if it is 3-colourable, has a forbidden odd cycle, or contains a proper non-3-colourable subgraph. In the first case a monochromatic edge must be added. In the other cases at least one edge from the obstruction must be absent.

At each tabulated order a cap of one less than the displayed value returned [UNSAT](results/sat.txt). These runs do not include separately checked SAT proof certificates.

## Reproduce with Python 3.12

Run inside this directory in a fresh virtual environment. Leave assertions enabled. The final command also includes positive and redundant tests at orders 8 and 9. Timings vary.

~~~sh
python -m pip install -r requirements.txt
python cycle_trees.py --max-order 23
python verify_small.py
python search.py --cap 1 6
python search.py --cap 2 8
python search.py --cap 5 9
python search.py --cap 3 7 8 9 10 11
~~~

The [workflow](../../.github/workflows/verify.yml) compares the two deterministic output files and repeats the six lower-bound queries. Larger orders can require substantially more computation.
