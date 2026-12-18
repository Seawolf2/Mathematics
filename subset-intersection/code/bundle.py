"""Create a standalone PF01 archive using the workspace dependency pins."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

project = Path(__file__).resolve().parents[1]
root = project.parent
output = project / "build" / "subset-intersection-psd-rank.zip"
output.parent.mkdir(exist_ok=True)
lake = (root / "lakefile.toml").read_text()
prefix = lake.split("[[lean_lib]]")[0].split("defaultTargets = ")[0]
require = lake.split("[[require]]", 1)[1].split("[[lean_lib]]")[0]
audit = (root / "Audit.lean").read_text()
audit = "import PF01\n\n" + audit[audit.index("/-!") :]
condition = next(line for line in audit.splitlines() if "isPrefixOf mod" in line)
audit = audit.replace(condition, "    if (`PF01).isPrefixOf mod then")
with ZipFile(output, "w", compression=ZIP_DEFLATED) as out:
    for name in ("lean-toolchain", "lake-manifest.json", ".github/workflows/subset-intersection-psd-rank.yml"):
        out.write(root / name, name)
    out.writestr(
        "lakefile.toml",
        prefix
        + 'defaultTargets = ["PF01"]\n\n[[require]]'
        + require
        + '[[lean_lib]]\nname = "PF01"\nsrcDir = "subset-intersection/lean"\n',
    )
    out.writestr("Audit.lean", audit)
    out.writestr(".gitignore", ".DS_Store\n/.lake/\n")
    out.writestr(
        "README.md",
        "# PF-01 — Real PSD rank of subset-intersection matrices\n\n"
        "[Paper](subset-intersection/subset-intersection-psd-rank.pdf) · [Reproduction](subset-intersection/README.md)"
        " · [Proof scope](subset-intersection/AUDIT.md)\n\n"
        "This standalone extraction contains only PF01. The archived workspace logs also include "
        "other projects. The standalone default build and audit cover PF01 alone. "
        "The recorded local audit covers these same 12 PF01 modules.\n\n"
        "From this directory, run the following with Elan installed.\n\n"
        "```sh\nlake exe cache get\nlake build\nlake env lean Audit.lean\n"
        "lake env lean subset-intersection/lean/Check.lean\n```\n",
    )
    for path in sorted(project.rglob("*")):
        rel = path.relative_to(project)
        if {"build", "__pycache__", ".ruff_cache", ".DS_Store"}.intersection(rel.parts):
            continue
        if path.is_file() and not path.is_symlink():
            out.write(path, path.relative_to(root))
print(output)
