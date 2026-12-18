"""Replay the paper and extra checks with fresh project artifacts and cached dependencies."""

import os
import shutil
import subprocess
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
ROOT = PROJECT.parent


def run(folder, *command):
    print("+", *command, flush=True)
    subprocess.run(command, cwd=folder, check=True,
                   env=dict(os.environ, LEAN_NUM_THREADS="1"))


def formal(work):
    packages = ROOT / ".lake" / "packages"
    if not packages.is_dir():
        raise FileNotFoundError("Run lake build from the workspace root first")
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
    for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Audit.lean"]:
        shutil.copyfile(ROOT / file, work / file)
    src = Path(PROJECT.name) / "lean"
    shutil.copytree(ROOT / src, work / src)
    run(work, "lake", "build", "TridiscBohr")
    run(work, "lake", "env", "lean", "Audit.lean")
    run(work, "lake", "env", "lean", str(src / "Check.lean"))
    # Give the extra module the project prefix so the existing audit includes it.
    (work / "TridiscBohr").mkdir()
    shutil.copyfile(HERE / "Verify.lean", work / "TridiscBohr/Verify.lean")
    run(work, "lake", "env", "lean", "-o", ".lake/build/lib/lean/TridiscBohr/Verify.olean",
        "TridiscBohr/Verify.lean")
    (work / "Combined.lean").write_text("import TridiscBohr.Verify\n" +
                                       (work / "Audit.lean").read_text())
    run(work, "lake", "env", "lean", "Combined.lean")
    run(work, "lake", "env", "leanchecker", "-v", "TridiscBohr")


def reference_tests():
    e = run_path(str(PROJECT / "code/equation.py"))
    sizes = [sum(1 for _ in e["lattice"](384, r)) for r in (1, 2)]
    if sizes != [463189, 1852925]:
        raise ArithmeticError("level 2 lattice sizes")
    # Keep the actual seven slots but restrict the alphabet to exercise backtracking.
    keys = list(product(range(2), repeat=3))[1:]
    choices = ((-1, 0), (0, 0), (1, 0))
    with patch.dict(e["tables"].__globals__, lattice=lambda m, r: iter(choices)):
        actual = list(e["tables"](2))
    expected = [{i: v for i, v in zip(keys, values) if v != (0, 0)}
                for values in product(choices, repeat=7)]
    if actual != expected:
        raise ArithmeticError("table traversal")
    # q = (4 z1 - z1^2)/3 attains peak 1 at z1 = 1. Its score at 1 is 5/3.
    m = 12 * 3**5
    b = {(1, 0, 0): (4*m//3, 0), (2, 0, 0): (-m//3, 0)}
    a = e["witness"](3, b, F(1), F(1))
    if a != {(0, 0, 0): (F(12323, 12325), 0), (1, 0, 0): (F(16, 110925), 0),
             (2, 0, 0): (F(-4, 110925), 0)}:
        raise ArithmeticError("affine witness")
    print("Level 2 lattice sizes, 2187 restricted tables and level 3 witness passed.")


if __name__ == "__main__":
    for file in ("equation.py", "verify.py", "comparisons.py"):
        run(PROJECT, sys.executable, "-I", "-O", "code/" + file)
    reference_tests()
    run(HERE, sys.executable, "-I", "-O", "check.py")
    with TemporaryDirectory(prefix="tridisc-replay-") as directory:
        formal(Path(directory))
