#!/usr/bin/env python3
"""Run Lean's actual #print axioms for every selected Solution declaration."""
import argparse,json,pathlib,re,subprocess,tempfile,sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('configs',nargs='*',default=['comparator.json'])
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parent.parent
valid_name=re.compile(r'^[A-Za-z_][A-Za-z0-9_\']*(?:\.[A-Za-z_][A-Za-z0-9_\']*)*$')
allowed={'propext','Classical.choice','Quot.sound'}
failed=False
for config in args.configs:
    path=root/config
    if not path.is_file():print(f'FAIL: missing configuration {config}');failed=True;continue
    data=json.loads(path.read_text());module=data['solution_module']
    names=data.get('theorem_names',[])+data.get('definition_names',[])
    if not names:print(f'FAIL: {config} selects no declarations');failed=True;continue
    if not all(valid_name.fullmatch(n) for n in [module,*names]):raise SystemExit('Unsupported Lean identifier in configuration')
    build=subprocess.run(['lake','build',module],cwd=root)
    if build.returncode:failed=True;continue
    with tempfile.TemporaryDirectory(prefix='permutohedron-axioms-') as temp:
        lean=pathlib.Path(temp)/'Audit.lean'
        lean.write_text('import '+module+'\n'+''.join('#print axioms '+n+'\n' for n in names))
        cmd=['lake','env','lean',str(lean)]
        print('Command:', ' '.join(cmd),flush=True)
        p=subprocess.run(cmd,cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout,end='')
        if p.returncode:failed=True;continue
        for name in names:
            normal=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^]]*)\]",p.stdout)
            none=re.search(r"'"+re.escape(name)+r"' does not depend on any axioms",p.stdout)
            if not normal and not none:print(f'FAIL: no recognized axiom report for {name}');failed=True;continue
            axioms=set(normal.group(1).replace(',',' ').split()) if normal else set()
            if axioms-allowed:print(f'FAIL: {name}: forbidden axioms {sorted(axioms-allowed)}');failed=True
            else:print(f'PASS: {name}: {sorted(axioms)}')
sys.exit(failed)
