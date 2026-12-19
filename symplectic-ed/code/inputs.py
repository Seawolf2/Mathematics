"""Fetch only the four archived certificate data files and verify SHA-256."""

import hashlib
import sys
from pathlib import Path
from urllib.request import urlopen

root = Path(__file__).resolve().parents[1] / "certificates"
source = (
    "https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/"
    "87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/"
    "holden-sp-continuations-2026-09-14/SP-03/submitted/certificates/"
)
dest = Path(sys.argv[1])
dest.mkdir(exist_ok=True, parents=True)
for record in (root / "SHA256SUMS").read_text().splitlines():
    expected, name = record.split()
    target = (root if name == "extra.npz" else dest) / name
    if target.exists():
        buf = target.read_bytes()
    else:
        if name == "extra.npz":
            raise FileNotFoundError(target)
        with urlopen(source + name, timeout=90) as response:
            buf = response.read()
    if hashlib.sha256(buf).hexdigest() != expected:
        raise ValueError("digest mismatch " + name)
    if not target.exists():
        with target.open("xb") as out:
            out.write(buf)
    print(name, expected, "OK")
