"""Bundle only IE-27 with the workspace dependency locks and audit."""
import re
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from tomllib import loads

base = Path(__file__).resolve().parents[1]
root = base.parent
dest = base / 'ie27-source.zip'
lake = (root / 'lakefile.toml').read_text()
lake = re.sub(r'defaultTargets = .*', 'defaultTargets = ["IE27"]', lake)
header, *libraries = lake.split('[[lean_lib]]')
lake = header + next(
    '[[lean_lib]]' + block for block in libraries
    if loads(block)['name'] == 'IE27'
)
assert loads(lake)['lean_lib']==[{'name':'IE27','srcDir':'radau-disk/lean'}]
audit = (root / 'Audit.lean').read_text()
audit = re.sub(r'^import (?!IE27$).*\n','',audit,flags=re.M)
audit = re.sub(r'^    if .*\.isPrefixOf mod then$',
               '    if (`IE27).isPrefixOf mod then', audit, flags=re.M)
assert 'import IE27' in audit and 'TridiscBohr' not in audit
with ZipFile(dest,'w',compression=ZIP_DEFLATED,compresslevel=9) as f:
    for path in ['lean-toolchain','lake-manifest.json','.gitignore','.github/workflows/ie27.yml']:
        f.write(root/path,'IE27/'+path)
    f.writestr('IE27/lakefile.toml',lake)
    f.writestr('IE27/Audit.lean',audit)
    f.writestr('IE27/README.md',"""# Radau IIA spectral disk

Partial results on IE-27. See the [paper](radau-disk/radau.pdf),
[project guide](radau-disk/README.md) and [report](radau-disk/REPORT.md).
This archive has its own IE27-only Lake configuration and audit.
Follow the project guide from this directory.
""")
    for p in sorted(base.rglob('*')):
        if 'build' in p.parts or '__pycache__' in p.parts or not p.is_file() or p==dest:
            continue
        if p.suffix in ['.py','.lean','.tex','.pdf','.md','.sh','.txt','.npy','.csv'] or p.name=='.gitignore':
            f.write(p,'IE27/'+p.relative_to(root).as_posix())
with ZipFile(dest) as f:
    assert f.testzip() is None
    print(len(f.namelist()), 'files, CRC verified,',dest.name)
