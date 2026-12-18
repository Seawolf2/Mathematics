"""Bundle the single manuscript, its two Lean libraries and reproducibility files."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import re

root=Path(__file__).resolve().parents[2]
dest=root/'spectral-minimax/tr03-source.zip'
folder='TR03/'
with ZipFile(dest,'w',compression=ZIP_DEFLATED,compresslevel=9) as f:
    for name in ['lean-toolchain','lake-manifest.json','.gitignore']:
        f.write(root/name,folder+name)
    lake=(root/'lakefile.toml').read_text()
    lake=lake.replace(', "IE27"', '')
    lake=re.sub(r'\n\[\[lean_lib\]\]\nname = "IE27"\nsrcDir = "[^"]+"\n','',lake)
    lake=lake.replace('"TridiscBohr", ','')
    lake=re.sub(r'\[\[lean_lib\]\]\nname = "TridiscBohr"\nsrcDir = "[^"]+"\n\n','',lake)
    audit=(root/'Audit.lean').read_text().replace('import TridiscBohr\n','')
    audit=audit.replace('import IE27\n','').replace('(' + chr(96) + 'IE27).isPrefixOf mod || ','')
    audit=audit.replace('(' + chr(96) + 'TridiscBohr).isPrefixOf mod || ','')
    assert 'Tridisc' not in lake + audit
    f.writestr(folder+'lakefile.toml',lake)
    f.writestr(folder+'Audit.lean',audit)
    f.writestr(folder+'README.md',"""# Spectral minimax bounds for Nyström selection

Partial results for OpenProblemsInNLA TR-03. The sharp joint order remains open.

- [Results and reproduction instructions](spectral-minimax/README.md)
- [Research paper](spectral-minimax/minimax.pdf)
- [LaTeX manuscript](spectral-minimax/minimax.tex)
- [Short report](spectral-minimax/REPORT.md)

The two libraries share one Lake workspace. Use the pinned Lean toolchain and Mathlib packages.
Run the following commands from this directory.

    lake build
    lake env lean Audit.lean
    RUN_SEARCH=1 sh spectral-minimax/check.sh
""")
    base=root/'spectral-minimax'
    for p in sorted(base.rglob('*')):
        if not p.is_file() or p.is_symlink() or 'build' in p.parts or '__pycache__' in p.parts:
            continue
        if p.suffix in ['.csv','.cpp','.lean','.py','.md','.sh','.txt'] or p.name in [
                '.gitignore','minimax.tex','minimax.pdf']:
            f.write(p,folder+p.relative_to(root).as_posix())
with ZipFile(dest) as f:
    assert f.testzip() is None
    for ext in ('.tex','.pdf'):
        assert [p for p in f.namelist() if p.endswith(ext)] == [folder+'spectral-minimax/minimax'+ext]
    for lib in ('Nystrom','TR03'):
        assert folder+'spectral-minimax/lean/'+lib+'.lean' in f.namelist()
    print(len(f.namelist()),'files, CRC verified,',dest.name)
