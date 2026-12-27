"""Check the signature-word and variable-length path-code mechanisms.
Python 3.12. The abstract test trees need not come from critical graphs.
No proof of the graph-specific bounds is claimed by these tests.
"""

import sys
from random import Random


def new_repeat(w, r):
    """For every possible union of a final segment, scan backwards greedily.
    Each segment must collect that whole union before a larger flag appears.
    """
    union = 0
    seen = 0
    count = 0
    for x in reversed(w):
        if x & ~union:
            union |= x
            count = 0
            seen = 0
            # A newly larger union might exist farther left, but a proper
            # suffix lacking its new bit cannot have formed a full block.
            # Recompute this last block from its entire suffix union.
            seen = union
        else:
            seen |= x
        if seen == union:
            count += 1
            seen = 0
            if count == r:
                return True
    return False


def check_words(b, r):
    # The input word is always repeat-free until the most recent appended flag.
    alphabet = list(range(1, 1 << b))
    longest = 0
    visited = 0

    def search(w):
        nonlocal longest, visited
        visited += 1
        longest = max(longest, len(w))
        assert len(w) < r**b, w
        for x in alphabet:
            nw = w + [x]
            if not new_repeat(nw, r):
                search(nw)

    search([])
    assert longest == r**b - 1
    print(f"b={b} r={r}: {visited} avoiding words, maximum length {longest}")


def tree(children, flags):
    n = len(children)
    leaves = [0] * n
    prof = flags.copy()
    for v in reversed(range(n)):
        leaves[v] = sum(leaves[t] for t in children[v]) or 1
        for t in children[v]:
            prof[v] |= prof[t]
    good = [
        [t for t in row if prof[t] == prof[v] and leaves[t] >= 2]
        for v, row in enumerate(children)
    ]
    return leaves, prof, good


def encode(path, children, prof, good):
    exceptions = []
    bits = ""
    for step, (u, v) in enumerate(zip(path, path[1:])):
        if len(children[u]) == 1:
            continue
        if v not in good[u]:
            exceptions.append((step, children[u].index(v)))
        elif len(good[u]) >= 2:
            width = (len(good[u]) - 1).bit_length()
            bits += format(good[u].index(v), f"0{width}b")
    assert len(exceptions) <= prof[0].bit_count() + 1
    return len(path) - 1, tuple(exceptions), bits


def decode(code, children, good):
    m, exception_pairs, bits = code
    exceptions = dict(exception_pairs)
    v = offset = 0
    for step in range(m):
        if len(children[v]) == 1:
            v = children[v][0]
        elif step in exceptions:
            v = children[v][exceptions[step]]
        elif len(good[v]) == 1:
            v = good[v][0]
        else:
            width = (len(good[v]) - 1).bit_length()
            j = int(bits[offset : offset + width], 2)
            offset += width
            v = good[v][j]
    assert not any(x == "1" for x in bits[offset:])
    return v


def audit(children, flags):
    leaves, prof, good = tree(children, flags)
    paths = [[0]]
    output = {}
    while paths:
        p = paths.pop()
        v = p[-1]
        output[v] = encode(p, children, prof, good)
        paths.extend(p + [w] for w in children[v])
    padding = max(len(x[2]) for x in output.values())
    seen = set()
    for goal, (m, exc, bits) in output.items():
        code = (m, exc, bits.ljust(padding, "0"))
        assert code not in seen
        seen.add(code)
        assert goal == decode(code, children, good)
    assert len(seen) == len(children)
    return padding


def code_trials():
    rng = Random(1091)
    maxbits = total = 0
    for i in range(250):
        n = rng.randrange(40, 800)
        t = [[] for _ in range(n)]
        for w in range(1, n):
            parent = (w - 1) // (2 + i % 5) if i % 3 == 0 else rng.randrange(w)
            t[parent].append(w)
        flags = [1 if i % 4 == 0 else 1 << rng.randrange(5) for _ in t]
        maxbits = max(maxbits, audit(t, flags))
        total += len(t)
    print(
        f"250 rooted trees, {total} decoded endpoints, maximum regular bit count {maxbits}"
    )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run with assertions enabled")
    for pair in [(1, 18), (2, 2), (2, 3), (3, 2)]:
        check_words(*pair)
    code_trials()
