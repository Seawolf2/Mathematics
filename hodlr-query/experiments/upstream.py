"""Verify and run the two available historical packages in a temporary directory.
Requires a local copy of the pinned original archive. No network calls.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile
import zipfile

SHA = '49d0fd71962ac6c13f738193b9e6d33823205963d4869cd65bf35a709eb30df1'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(root):
    manifest = (root/'SHA256SUMS.txt').read_text().splitlines()
    for row in manifest:
        sha,name = row.split('  ',1)
        if digest(root/name)!=sha:
            raise ValueError('checksum mismatch for '+name)
    print(root.name,len(manifest),'manifest entries verified',flush=True)

def main(archive,output):
    if digest(archive)!=SHA:
        raise ValueError('Expected the original 13 September ZIP with SHA256 '+SHA)
    print('Original ZIP SHA256',SHA,flush=True)
    output = output.resolve()
    output.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as work:
        with zipfile.ZipFile(archive) as z:
            z.extractall(work)
        root = Path(work)/'RE03_continuation'
        check(root)
        with zipfile.ZipFile(root/'prior/RE03_partial_results.zip') as z:
            z.extractall(work)
        earlier = Path(work)/'RE03_partial_results'
        check(earlier)
        for fn in ('depth_family.py','joint_regression.py','verify.py','verify_two_stage.py'):
            print('continuation code/'+fn,'present' if (root/'code'/fn).exists() else 'absent',flush=True)
        for program,name in [(root/'checks/assembly_smoke.py','smoke'),(earlier/'code/verify.py','prior')]:
            path = output/('holden-'+name+'.json')
            subprocess.run([sys.executable,str(program),'--output',str(path)],check=True,cwd=work)
            if not json.loads(path.read_text())['all_checks_passed']:
                raise ValueError('check failed for '+name)

if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
