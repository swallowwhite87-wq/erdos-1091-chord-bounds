"""Tree sizes and attachment positions for triangle.py."""
from itertools import permutations


def sizes(t, n, i=0):
    if i == len(t):
        if n == 0:
            yield ()
        return
    for k in range(1, n - (len(t) - i - 1) + 1, 2):
        if (k == 1 and 1 <= t.degree[i] <= 3) or (k >= 3 and k >= t.degree[i]):
            for rem in sizes(t, n - k, i + 1):
                yield (k,) + rem


def ports(k, d):
    if k == 1:
        yield (0,) * d
    elif d == 0:
        yield ()
    else:
        for p in permutations(range(1, k), d - 1):
            if p <= tuple(k - j for j in p):
                yield (0,) + p
