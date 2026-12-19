"""Assemble a standalone SP-03 source archive from the Mathematics workspace."""

import hashlib
import sys
import tomllib
import zipfile
from pathlib import Path

project = Path(__file__).resolve().parents[1]
root = project.parent
target = project / "build" / "SP03.zip"
target.parent.mkdir(exist_ok=True)
include_data = "--with-data" in sys.argv
config = tomllib.loads((root / "lakefile.toml").read_text())
assert [item["name"] for item in config["require"]] == ["TauCeti"]
assert {"name": "SP03", "srcDir": "symplectic-ed/lean"} in config["lean_lib"]
files = {
    name: (root / name).read_bytes()
    for name in [
        "lean-toolchain",
        "lake-manifest.json",
        ".github/workflows/sp03.yml",
        ".gitignore",
    ]
}
files["Audit.lean"] = (project / "lean/Dependencies.lean").read_bytes()
files["README.md"] = b"""# SP-03 standalone edition

See the [project overview and reproduction commands](symplectic-ed/README.md)
and [proposed solution](symplectic-ed/symplectic.pdf). The root Lake file selects
only SP03. The audit covers the same SP03 modules as the original dependency
check. Workspace-wide totals in the archived logs refer to the parent repository.
The optional data cache is excluded from Git and can be recovered by digest.
"""
dep = config["require"][0]
files["lakefile.toml"] = (
    f'''name = "{config["name"]}"
version = "{config["version"]}"
defaultTargets = ["SP03"]

[[require]]
name = "TauCeti"
git = "{dep["git"]}"
rev = "{dep["rev"]}"

[[lean_lib]]
name = "SP03"
srcDir = "symplectic-ed/lean"
'''
).encode()
for f in project.rglob("*"):
    if not f.is_file():
        continue
    path = f.relative_to(project)
    if path.parts[0] not in {
        "code",
        "lean",
        "logs",
        "certificates",
    } and path.name not in {
        ".gitignore",
        "README.md",
        "REPORT.md",
        "RESEARCH.md",
        "symplectic.pdf",
        "symplectic.tex",
        "check.sh",
        "requirements.txt",
    }:
        continue
    if any(p in path.parts for p in ("__pycache__", ".venv", "build", ".DS_Store")):
        continue
    files[str(f.relative_to(root))] = f.read_bytes()
if include_data:
    for line in (project / "certificates" / "SHA256SUMS").read_text().splitlines():
        digest, filename = line.split()
        if filename == "extra.npz":
            continue
        path = project / "build" / "data" / filename
        raw = path.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        files[str(path.relative_to(root))] = raw
with zipfile.ZipFile(target, "w") as archive:
    for name, data in sorted(files.items()):
        info = zipfile.ZipInfo("SP03/" + name, (2026, 12, 18, 0, 0, 0))
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
with zipfile.ZipFile(target) as archive:
    assert archive.testzip() is None
print(
    "archive",
    target.name,
    "entries",
    len(files),
    "bytes",
    target.stat().st_size,
    "sha256",
    hashlib.sha256(target.read_bytes()).hexdigest(),
)
