"""Execute reproducible checks in a clean copy, without changing the repository."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SUITES = ("wheel", "one", "small", "two", "triangle", "closure", "fixed")


def run(dirname, script, *args, reference=None):
    cwd = root / dirname
    print("Running", (cwd / script).relative_to(root), *args, flush=True)
    result = subprocess.run(
        [sys.executable, "-B", script, *map(str, args)], cwd=cwd,
        stdout=subprocess.PIPE, check=True, text=True, encoding="utf-8",
        env=dict(os.environ, PYTHONUTF8="1"),
    ).stdout.splitlines()
    if reference:
        expected = (cwd / reference).read_text(encoding="utf-8").splitlines()
        if result != expected:
            raise ValueError((script, "output differs", result, expected))
    print("\n".join(result), flush=True)
    return result


def closure():
    name = "three-high/closure"
    cwd = root / name
    if os.name == "nt":
        cmd = ["zig", "cc"] if shutil.which("zig") else ["gcc"]
        cmd += ["-O3", "-shared", "-o", "kernel.dll", "kernel.c"]
    else:
        cmd = [os.environ.get("CC", "cc"), "-O3", "-fPIC", "-shared",
               "-o", "kernel.so", "kernel.c"]
    subprocess.run(cmd, cwd=cwd, check=True)
    out = run(name, "runall.py")
    expected = (cwd / "results.txt").read_text().splitlines()
    assert out[:12] == expected[:12] and out[-1] == expected[-1]
    assert len([s for s in out if " closed " in s]) == 11
    assert not any("SURVIVOR" in s for s in out)
    run(name, "crosscheck.py", reference="crosscheck.txt")
    rows = run(name, "audit_assembly.py")
    assert [s for s in rows if not s.startswith("finished")] == (
        cwd / "assembly.txt"
    ).read_text().splitlines()


def execute(suite):
    if suite == "wheel":
        for script, key in [("enumerate_cycles", "enumeration"), ("solver", "solver")]:
            run(".", script + ".py", *range(3, 16, 2), reference=f"results/{key}.txt")
    elif suite == "one":
        run("part2", "cycle_trees.py", "--max-order", 23,
            reference="results/tree-check.txt")
    elif suite == "small":
        run("part2", "verify_small.py", reference="results/witnesses.txt")
        for cap, orders in [(1, [6]), (2, [8]), (5, [9]), (3, [7, 10, 11])]:
            rows = run("part2", "search.py", "--cap", cap, *orders)
            assert len(rows) == len(orders)
            for n, row in zip(orders, rows):
                assert row.startswith(f"n={n}, cap={cap}: UNSAT;"), row
    elif suite == "two":
        run("two-high-sharp", "check.py", 17, reference="results.txt")
    elif suite == "triangle":
        run("three-high", "triangle.py", 17, reference="triangle.txt")
    elif suite == "closure":
        closure()
    elif suite == "fixed":
        for script, key in [("strip_check", "strip"), ("routing18", "routing18"),
                            ("encoding_check", "encoding")]:
            run("fixed-high", script + ".py", reference=f"{key}-results.txt")


if __name__ == "__main__":
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run with assertions enabled and PYTHONOPTIMIZE unset.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=(*SUITES, "all"), nargs="?", default="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "verification"
        shutil.copytree(HERE, root, ignore=shutil.ignore_patterns(
            "__pycache__", "run", "*.so", "*.dll", "*.pdb", "*.lib", "*.exp"))
        for name in SUITES if args.suite == "all" else [args.suite]:
            execute(name)
            print("PASS", name, flush=True)
