#!/usr/bin/env python3
"""Independently compile every Challenge selected by the requested configurations."""
import argparse,json,pathlib,re,subprocess
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('configs',nargs='*')
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parent.parent
configs=args.configs or [str(p.relative_to(root)) for p in sorted(root.glob('comparator*.json'))]
if not configs:raise SystemExit('FAIL: no Comparator configurations found')
modules=set()
for config in configs:
    data=json.loads((root/config).read_text())
    module=data['challenge_module']
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',module):
        raise SystemExit(f'FAIL: unsupported module name in {config}')
    modules.add(module)
for module in sorted(modules):
    subprocess.run(['python3',str(root/'scripts/isolate-challenge.py'),module.replace('.','/')+'.lean'],cwd=root,check=True)
print(f'PASS: all {len(modules)} independently configured Challenges compiled')
