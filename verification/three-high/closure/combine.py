from glue import *
from time import time


def variants(base, allperm):
    return {s.translate(bytes.maketrans(b"abc", p)) for p in allperm for s in base}


def assemble(mask):
    if mask == 7:
        return read(7, "012")
    if mask == 3:
        return read(3, "012") | read(3, "010")
    if mask == 1:
        return read(1, "012") | variants(
            read(65, "010") | read(513, "010"), [b"abc", b"bac"]
        )
    if mask == 0:
        return variants(
            read(8, "000")
            | read(32, "000")
            | read(32, "001")
            | read(32, "010")
            | read(32, "012"),
            [bytes(q) for q in permutations(b"abc")],
        )


def canonical(s):
    g, _ = parse(s)
    # General colour refinement with individualised high vertices.
    # Only use as a bucket key. Confirm every deletion by isomorphism.
    import networkx as nx

    h = nx.Graph()
    for v in range(len(g)):
        h.add_node(v, hub=min(v, 3))
        for w in g[v]:
            if w < v:
                h.add_edge(v, w)
    return h


def compact(data):
    import networkx as nx

    buckets = {}
    for s in sorted(data):
        g, b = parse(s)
        if sum(bool(g[i]) for i in range(3)) < 2:
            continue
        p = tuple(map(len, g[:3]))
        key = (len(g), p, cover(s))
        h = canonical(s)
        bucket = buckets.setdefault(key, [])
        if not any(
            nx.is_isomorphic(h, t[0], node_match=lambda x, y: x == y) for t in bucket
        ):
            bucket.append((h, s))
    return [s for bucket in buckets.values() for h, s in bucket]


def solve(mask, rows):
    start = time()
    hm = [2, 8, 4]  # equal assignments AB, BC, CA
    hubs = [(0, 1), (1, 2), (2, 0)]
    pre = [hm[i] | 16 for i in range(3) if (1 << i) & mask]
    degrees = [
        sum(j in pair for i, pair in enumerate(hubs) if (1 << i) & mask)
        for j in range(3)
    ]
    pool = [[] for i in range(5)]
    for s in rows:
        D = cover(s)
        deg = [s.count(bytes([v])) for v in b"abc"]
        for i in range(5):
            if D & (1 << i):
                pool[i].append((s, D, deg))
    total = Counter()

    def minimal(sets):
        return all(d & ~union(sets[:i] + sets[i + 1 :]) for i, d in enumerate(sets))

    def union(sets):
        v = 0
        for i in sets:
            v |= i
        return v

    def go(prefix, sets, ds):
        left = 31 ^ union(sets)
        if not left:
            total["complete"] += 1
            if min(ds) >= 4:
                print("SURVIVOR", prefix, mask, sets, ds, flush=True)
                raise ValueError
            return
        idx = next(i for i in [0, 1, 2, 3, 4] if left & (1 << i))
        for s, d, degs in pool[idx]:
            test = sets + [d]
            if not minimal(test):
                continue
            new = prefix + s
            if not (31 ^ union(test)) and any(ds[k] + degs[k] < 4 for k in range(3)):
                continue
            total["test"] += 1
            f = bad(new, mask)
            assert f >= 0, (mask, new)
            if f:
                continue
            total["pass"] += 1
            go(new, test, [ds[k] + degs[k] for k in range(3)])

    go(b"", pre, degrees)
    print("finished", mask, total, round(time() - start, 3), flush=True)


if __name__ == "__main__":
    test_external()
    for mask in [7, 3, 1, 0]:
        rows = assemble(mask)
        print("input", mask, len(rows), Counter(cover(s) for s in rows), flush=True)
        kept = compact(rows)
        print("unique", mask, len(kept), Counter(cover(s) for s in kept), flush=True)
        solve(mask, kept)
