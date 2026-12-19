"""Make a portable RE-03-only Lake repository without other workspace projects."""
import hashlib
import json
from pathlib import Path
import tomllib
import zipfile

root = Path(__file__).resolve().parent
repo = root.parent
data = {}
for path in root.rglob('*'):
    if not path.is_file() or any(n in path.parts for n in ('dist','__pycache__','.lake')):
        continue
    if path.name=='.DS_Store' or path.suffix not in ('.py','.md','.pdf','.tex','.txt','.lean',
                                                        '.sh','.csv','.json',''):
        continue
    data[path.relative_to(repo).as_posix()] = path.read_bytes()
for f in ('lean-toolchain','lake-manifest.json','.github/workflows/re03.yml'):
    data[f] = (repo/f).read_bytes()
config = tomllib.loads((repo/'lakefile.toml').read_text())
manifest = json.loads(data['lake-manifest.json'])
assert config['name']==manifest['name']
def table(t):
    return ''.join(k+' = '+json.dumps(v)+'\n' for k,v in t.items())
single = table(dict(name=config['name'],version=config['version'],defaultTargets=['RE03']))
for dep in config['require']:
    single += '\n[[require]]\n'+table(dep)
single += '\n[[lean_lib]]\n'+table(next(d for d in config['lean_lib'] if d['name']=='RE03'))
data['lakefile.toml'] = single.encode()
data['Audit.lean'] = data['hodlr-query/Audit.lean']
data['.gitignore'] = b'/.lake/\n.DS_Store\n'
data['README.md'] = b"""# RE-03 research package

[Manuscript](hodlr-query/hodlr.pdf) | [Build and reproduce](hodlr-query/README.md) | [Formal scope](hodlr-query/FORMAL.md)

This standalone extract contains the RE-03 library and tests. The original workspace build
log includes other projects. The standalone default build checks RE03 alone. The joint
asymptotic problem is still partially open.
"""
data['SHA256SUMS.txt'] = ''.join(hashlib.sha256(data[k]).hexdigest()+'  '+k+'\n'
                               for k in sorted(data)).encode()
out = root/'dist'/'RE03.zip'
out.parent.mkdir(exist_ok=True)
with zipfile.ZipFile(out,'w') as z:
    for name in sorted(data):
        info = zipfile.ZipInfo('RE03/'+name,date_time=(2026,12,18,0,0,0))
        info.external_attr = (0o100755 if name.endswith('.sh') else 0o100644)<<16
        z.writestr(info,data[name],compress_type=zipfile.ZIP_DEFLATED)
print(out.name,len(data),'files',hashlib.sha256(out.read_bytes()).hexdigest())
