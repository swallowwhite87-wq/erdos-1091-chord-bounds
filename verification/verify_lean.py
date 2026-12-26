# SPDX-License-Identifier: Apache-2.0
"""Build in isolation, check the reported axioms and replay in a fresh kernel."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERSION = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
EXPECTED = {
    "Wheel.main",
    "Wheel.unbounded",
    "Wheel.edgeDelta",
    "Wheel.delta",
    "Wheel.asymm",
    "Wheel.Cycle.direct_eq",
    "Wheel.Cycle.direct_bounds",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check():
    version = subprocess.check_output(
        ["lean", "--version"], cwd=ROOT, text=True
    ).strip()
    print(version, flush=True)
    if not re.search(r"version " + re.escape(VERSION) + r"[,\s)]", version):
        raise RuntimeError(f"Expected Lean {VERSION}")
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, text=True
    ).strip()
    bindir = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    with tempfile.TemporaryDirectory(prefix="wheel1091-") as tmp:
        shutil.copyfile(ROOT / "Wheel1091.lean", Path(tmp) / "Wheel1091.lean")
        env = dict(os.environ, LEAN_PATH=tmp)
        build = [
            bindir / ("lean" + suffix),
            "-DwarningAsError=true",
            "-o",
            "Wheel1091.olean",
            "Wheel1091.lean",
        ]
        result = subprocess.run(
            build,
            check=False,
            cwd=tmp,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        found = set()
        for name, deps in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout
        ):
            found.add(name)
            extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
            if extra:
                raise RuntimeError(f"{name} uses unexpected axioms: {sorted(extra)}")
        if EXPECTED - found:
            raise RuntimeError(f"Missing axiom reports: {sorted(EXPECTED - found)}")
        subprocess.run(
            [bindir / ("leanchecker" + suffix), "--fresh", "-v", "Wheel1091"],
            cwd=tmp,
            env=env,
            check=True,
        )
    print("Compilation, axiom audit and fresh kernel replay passed.")


if __name__ == "__main__":
    check()
