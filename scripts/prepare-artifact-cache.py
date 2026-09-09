#!/usr/bin/env python3
"""Mount private COW Mathlib artifact caches onto fresh pinned source clones (Linux only)."""
import argparse,json,pathlib,platform,subprocess,os
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('cache_packages',type=pathlib.Path,help='Read-only source of already checked Linux Mathlib package caches')
parser.add_argument('overlay_state',type=pathlib.Path,help='New external directory for private upper/work layers')
args=parser.parse_args()
if platform.system()!='Linux':raise SystemExit('FAIL: artifact overlays require Linux')
root=pathlib.Path(__file__).resolve().parent.parent
cache=args.cache_packages.resolve();state=args.overlay_state.resolve()
if state.exists():raise SystemExit('FAIL: overlay state directory must be new')
if state.is_relative_to(root):raise SystemExit('FAIL: place private overlay state outside the source checkout')
manifest=json.loads((root/'lake-manifest.json').read_text())
packages=(root/manifest['packagesDir']).resolve()
mathlib_manifest=json.loads((packages/'mathlib/lake-manifest.json').read_text())
allowed={'mathlib',*(p['name'] for p in mathlib_manifest['packages'])}
expected={p['name']:p for p in manifest['packages']}
# WPT and all project artifacts are expressly outside this cache reuse.
if 'ClassicalComplexWPT' in allowed:raise SystemExit('FAIL: unexpected WPT membership in Mathlib closure')
plans=[]
for name in sorted(allowed):
    revision=expected[name]['rev'];fresh=packages/name;old=cache/name
    for source in (fresh,old):
        actual=subprocess.check_output(['git','--no-optional-locks','-C',str(source),'rev-parse','HEAD'],text=True).strip()
        dirty=subprocess.check_output(['git','--no-optional-locks','-C',str(source),'status','--porcelain','--untracked-files=no'],text=True).strip()
        if actual!=revision or dirty:raise SystemExit(f'FAIL: source pin/cleanliness mismatch for {source}')
    lower=old/'.lake/build';target=fresh/'.lake/build'
    if not lower.is_dir():raise SystemExit(f'FAIL: missing Linux artifact cache {lower}')
    if target.exists() and any(target.iterdir()):raise SystemExit(f'FAIL: new checkout already has build artifacts at {target}')
    upper=state/(name+'-upper');work=state/(name+'-work')
    if any(',' in str(p) or ':' in str(p) for p in (lower,target,upper,work)):
        raise SystemExit('FAIL: paths with colon/comma cannot be encoded safely in OverlayFS options')
    plans.append(dict(name=name,revision=revision,lower=str(lower),target=str(target),upper=str(upper),work=str(work)))
state.mkdir(parents=True)
(state/'mounts.json').write_text(json.dumps(plans,indent=2)+'\n')
for plan in plans:
    for key in ('target','upper','work'):pathlib.Path(plan[key]).mkdir(parents=True,exist_ok=True)
    options=f"lowerdir={plan['lower']},upperdir={plan['upper']},workdir={plan['work']}"
    subprocess.run(['sudo','mount','-t','overlay','overlay','-o',options,plan['target']],check=True)
    print(f"Mounted immutable {plan['name']} artifacts; writes use {plan['upper']}",flush=True)
print('PASS: all source clones remain independent; only pinned Mathlib build artifacts use COW caches')
