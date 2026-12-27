"""Run inside this directory after compiling kernel.c. Only the Python standard library
is used for generation. The final isomorphism pass uses NetworkX 3.7."""

import subprocess, contextlib, sys, concurrent.futures
from pathlib import Path

jobs = [
    (7, "012"),
    (3, "012"),
    (3, "010"),
    (1, "012"),
    (65, "010"),
    (513, "010"),
    (32, "000"),
    (8, "000"),
    (32, "012"),
    (32, "001"),
    (32, "010"),
]


def work(pair):
    from generate import generate

    mask, sig = pair
    loc = Path(f"run/m{mask}{sig}")
    with loc.with_suffix(".log").open("w") as f, contextlib.redirect_stdout(f):
        result = generate(mask, sig, 60)
    loc.with_suffix(".dat").write_bytes(b"\n".join(sorted(result)))
    return (
        mask,
        sig,
        len(result),
        loc.with_suffix(".log").read_text().splitlines()[-1],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    Path("run").mkdir(exist_ok=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        for res in ex.map(work, jobs):
            print(*res, flush=True)
    subprocess.run([sys.executable, "-B", "combine.py"], check=True)
    print("All four cases exhausted; no survivor.", flush=True)
