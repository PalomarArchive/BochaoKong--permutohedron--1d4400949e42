#!/usr/bin/env python3
"""Compile Challenge with only the pinned Mathlib dependency closure on LEAN_PATH."""
import argparse, hashlib, json, os, pathlib, re, subprocess, tempfile
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('challenge',nargs='?',default='PermutohedronChallenge.lean')
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parent.parent
source=(root/args.challenge).resolve()
if not source.is_file():raise SystemExit(f'FAIL: missing {source}')
content=source.read_bytes()
if len(content)>102400 or len(content.splitlines())>1000:raise SystemExit('FAIL: Challenge exceeds 100 KiB / 1000 lines')
# This project intentionally chooses the stricter Mathlib/core-only direct import surface.
for line in re.findall(r'^\s*(?:public\s+)?import\s+(.+)$',content.decode(),re.MULTILINE):
    for module in line.split('--',1)[0].split():
        if not (module in ('Mathlib','Lean','Init') or module.startswith(('Mathlib.','Lean.','Init.'))):
            raise SystemExit(f'FAIL: direct Challenge import {module} is not Mathlib/core')
manifest=json.loads((root/'lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
if mathlib['rev']!='81a5d257c8e410db227a6665ed08f64fea08e997':raise SystemExit('FAIL: review updated Mathlib pin before isolation')
packages=root/manifest['packagesDir']
mathlib_manifest=json.loads((packages/'mathlib/lake-manifest.json').read_text())
allowed={'mathlib',*(p['name'] for p in mathlib_manifest['packages'])}
roots=[]
for name in allowed:
    package=packages/name
    if not package.exists():raise SystemExit(f'FAIL: missing Mathlib closure package {name}')
    roots.append((package/'.lake/build/lib/lean').resolve())
# Lean core resolves via LEAN_SYSROOT; project and WPT package paths never enter this list.
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,roots))
env.pop('LEAN_SRC_PATH',None)
lean=subprocess.check_output(['lake','env','which','lean'],cwd=root,text=True).strip()
with tempfile.TemporaryDirectory(prefix='permutohedron-challenge-isolation-') as directory:
    temp=pathlib.Path(directory);challenge=temp/source.name;challenge.write_bytes(content)
    command=[lean,'--root='+str(temp),str(challenge),'-o',str(temp/(source.stem+'.olean'))]
    print('Challenge SHA256:',hashlib.sha256(content).hexdigest(),flush=True)
    print('Permitted package closure:',', '.join(sorted(allowed)),flush=True)
    print('Command:', ' '.join(command),flush=True)
    subprocess.run(command,cwd=temp,env=env,check=True)
    print('PASS: copied Challenge compiled without project/WPT paths on LEAN_PATH')
