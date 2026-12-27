from generate import bad
from itertools import product, permutations
from collections import Counter
from pathlib import Path

patterns = ["012", "001", "010", "011", "000"]


def parse(s, colors="012"):
    g = [set() for i in range(3)]
    it = iter(s.decode())

    def edge(i, j):
        assert i != j and i not in g[j]
        g[i].add(j)
        g[j].add(i)

    def node():
        g.append(set())
        return len(g) - 1

    def aux(t):
        if t in "abc":
            i = ord(t) - 97
            return i, int(colors[i])
        r = node()
        if t == "*":
            x, p = aux(next(it))
            y, q = aux(next(it))
            edge(r, x)
            edge(r, y)
            return r, (
                3 - p - q if p is not None and q is not None and p != q else None
            )
        assert t == "["
        cs = set()
        last = r
        for ch in it:
            if ch == "]":
                break
            z, c = aux(ch)
            y = node()
            edge(y, last)
            edge(y, z)
            last = y
            cs.add(c)
        edge(last, r)
        return r, next(iter(cs)) if len(cs) == 1 else None

    x, p = aux(next(it))
    assert next(it) == "-"
    y, q = aux(next(it))
    edge(x, y)
    assert next(it, None) is None
    return g, p is not None and p == q


def paths(g, i, j):
    def walk(path):
        cur = path[-1]
        if cur == j:
            yield len(path) % 2
            return
        for x in g[cur]:
            if x not in path and (x == j or x >= 3):
                yield from walk(path + [x])

    return set(walk([i]))


def read(mask, sig):
    return set(Path(f"run/m{mask}{sig}.dat").read_bytes().splitlines())


def cover(s):
    return sum(1 << i for i, c in enumerate(patterns) if parse(s, c)[1])


def test_external():
    c = 0
    for s in read(1, "012"):
        g, _ = parse(s)
        if cover(s) & 4:
            continue
        assert 1 in paths(g, 0, 2) or 0 in paths(g, 1, 2), s
        c += 1
    print("external-path checks:", c, flush=True)
