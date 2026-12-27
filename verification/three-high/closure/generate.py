import sys, time
from ctypes import CDLL, c_char_p, c_int
from pathlib import Path

bad = CDLL(
    str(
        Path(__file__)
        .resolve()
        .with_name("kernel.dll" if sys.platform == "win32" else "kernel.so")
    )
).forbid
bad.argtypes = [c_char_p, c_int]
bad.restype = c_int


def generate(mask, sig, limit=32, extra=b""):
    T = [[set() for c in range(3)] for _ in range(limit + 1)]
    P = [[set() for c in range(3)] for _ in range(limit + 1)]
    now = time.time()
    for idx, c in enumerate(sig):
        T[0][int(c)].add(bytes([97 + idx]))
    for c in range(3):
        P[0][c].add(())
    found = set()

    def ok(x):
        y = bad(extra + x, mask)
        if y < 0:
            raise ValueError(x)
        return y == 0

    for n in range(1, limit + 1):
        count = 0
        for c in range(3):
            new = T[n][c]
            for seq in P[n - 1][c]:
                if seq and len(seq) % 2 == 0 and seq <= seq[::-1]:
                    new.add(b"[" + b"".join(seq) + b"]")
            for i in range(n):
                j = n - 1 - i
                for a in T[i][(c + 1) % 3]:
                    for b in T[j][(c + 2) % 3]:
                        count += 1
                        if ok(b"*" + a + b):
                            new.add(b"*" + a + b)
                for a in T[i][c]:
                    for b in P[j][c]:
                        seq = (a,) + b
                        count += 1
                        if len(seq) > 1 and seq > seq[::-1]:
                            continue
                        if len(seq) == 1 or ok(
                            b"[" + b"".join(seq) + b"]"
                            if len(seq) % 2 == 0
                            else b"(" + b"".join(seq) + b")"
                        ):
                            P[n][c].update([seq, seq[::-1]])
            for t in new:
                for base in T[0][c]:
                    if ok(t + b"-" + base):
                        found.add(t + b"-" + base)
        print(
            n,
            count,
            [len(i) for i in T[n]],
            [len(i) for i in P[n]],
            len(found),
            round(time.time() - now, 2),
            flush=True,
        )
        if not any(T[n] + P[n]):
            tm = max(i for i in range(n) if any(T[i]))
            pm = max(i for i in range(n) if any(P[i]))
            if n >= max(tm * 2 + 1, tm + pm + 1, pm + 1):
                print("closed", tm, pm, n, flush=True)
                return found

    raise RuntimeError("No closure within resource limit")
