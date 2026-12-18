"""Optional rerun on local source trees. Only copies and runs the pinned dependencies."""

import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

INPUT_HASHES = {
    "colbrook-factorization-2026-09-11/verification/verify_pf01_n5.py":
        "cd1e5f8f5caf4f41d3b4af6afc8d48ad81d3b750dce2b16c53df3c7046fe6d48",
    "colbrook-factorization-2026-09-11/verification/verify_pf01_n6.py":
        "0e9d1a92fd06a0e191fc7517a49c666ced6e714ad9c7914c2c7ae662d6dca36a",
    "holden-pf01-2026-09-13/submitted/code/pf01.py":
        "b2fb95aa6d52839f0d53f84ff137381b3f12ad142b258cb275c30bda60b40ef2",
    "holden-pf01-2026-09-13/submitted/code/quartic_kernel.py":
        "70de58a99893d29294b89718e777821a95dc494be1243fecbaffa7b821806266",
    "holden-pf01-2026-09-13/submitted/code/search_factors.py":
        "d4f68d2fbe43647c8fd88e5586b10a839d5a5f32223e80a40593b5ef6a862bc4",
    "holden-pf01-2026-09-13/submitted/code/verify_prior.py":
        "076a7a97fca04f270b95ca293185fc8e986dfa87c4e14d5c184030419bb88db2",
    "holden-pf01-2026-09-13/submitted/code/verify_round2.py":
        "ca4d991a6a260b07f8174540c090265b4cf0795c0933adef53b12c576ad5f1e0",
    "holden-pf01-2026-09-13/submitted/experiments/best_failed_n7_size4.npz":
        "5950bd7a21daedff33583384559ad9bf1d5c60d93331681d0ee41c8a9d084ed8",
    "holden-pf01-2026-09-13/submitted/verification/quartic_matrices.npz":
        "993931bba1b5b14c6a629d53b0b1ba4f00819644a9af5110e54ceb4baa98a60a",
    "holden-pf01-2026-09-13/verification/independent-check.py":
        "2cfb8b8cc328c302d36a79fdd57a079afe1b190730c07f2afa689f29c5346eea",
}

if not __debug__:
    raise RuntimeError("Assertions are needed in upstream scripts.")
source = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory() as temp:
    root = Path(temp)
    for relative, expected in INPUT_HASHES.items():
        data = (source / relative).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise RuntimeError(f"Unexpected revision of {relative}")
        out = root / relative
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_bytes(data)
    col = root / "colbrook-factorization-2026-09-11"
    (col / "results").mkdir()
    hold = root / "holden-pf01-2026-09-13"
    for file in [col / "verification" / f"verify_pf01_n{i}.py" for i in (5, 6)] + [
        hold / "verification/independent-check.py",
        hold / "submitted/code/verify_round2.py",
        hold / "submitted/code/verify_prior.py",
    ]:
        with (dest / (file.stem + ".txt")).open("w") as log:
            subprocess.run(
                [sys.executable, "-B", str(file)],
                cwd=file.parent,
                stdout=log,
                check=True,
            )
        print("Passed", file.name)
