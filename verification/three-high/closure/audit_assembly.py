"""Replay every cycle test in the assembly stage with a second decoder and DFS.

Run after runall.py. The assembly logic and input tables are shared.
This check does not test the completeness of the generation rules.
"""
from functools import cache
from hashlib import sha256
from pathlib import Path

import combine
from crosscheck import decode
from generate import bad
from runall import jobs


@cache
def part(word):
    graph = decode(word, 0)
    assert all(graph.degree[i] == 3 for i in range(3, len(graph)))
    return len(graph) - 3, list(graph.edges)


def rebuild(word, mask):
    adj = [set() for _ in range(3)]
    for bit, (u, v) in enumerate(((0, 1), (1, 2), (2, 0))):
        if mask & (1 << bit):
            adj[u].add(v)
            adj[v].add(u)
    while word:
        end = word.index(b"-") + 2
        size, edges = part(word[:end])
        off = len(adj) - 3
        adj.extend(set() for _ in range(size))
        for x, y in edges:
            u = x + off if x >= 3 else x
            v = y + off if y >= 3 else y
            adj[u].add(v)
            adj[v].add(u)
        word = word[end:]
    return adj


def violates(adj):
    # Count induced edges afresh only when a path closes. No incremental
    # chord counter, bit masks or 64-vertex limit. Low cycles are chordless.
    def visit(v):
        n = len(path)
        if n >= 5 and n % 2 and start in adj[v] and path[1] < v:
            if sum(len(adj[x] & seen) for x in path) >= 2 * (n + 4):
                return True
        for w in adj[v]:
            if w >= start and w not in seen:
                path.append(w)
                seen.add(w)
                if visit(w):
                    return True
                seen.remove(w)
                path.pop()
        return False

    for start in range(3):
        path, seen = [start], {start}
        if visit(start):
            return True
    return False


def audit(mask, expected):
    counts = [0, 0]

    def compare(word, flags):
        result = bad(word, flags)
        assert result == int(violates(rebuild(word, flags))), (word, flags)
        counts[result] += 1
        return result

    rows = combine.compact(combine.assemble(mask))
    combine.bad = compare
    try:
        combine.solve(mask, rows)
    finally:
        combine.bad = bad
    assert (len(rows), sum(counts), counts[0]) == expected, counts
    print(f"mask {mask}: {len(rows)} representatives, {sum(counts)} comparisons, "
          f"{counts[0]} passed, {counts[1]} rejected", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    manifest = Path("tables.sha256").read_text().splitlines()
    assert len(manifest) == len(jobs)
    for (mask, sig), entry in zip(jobs, manifest):
        name = f"m{mask}{sig}.dat"
        digest = sha256((Path("run") / name).read_bytes()).hexdigest()
        assert entry == f"{digest}  {name}", name
    print("All eleven sorted component tables match the manifest.")
    for mask, expected in [(7, (13, 0, 0)), (3, (55, 161, 22)),
                           (1, (223, 4436, 174)), (0, (900, 245998, 872))]:
        audit(mask, expected)
