#!/usr/bin/env python3
"""Conservative project-source hole scan; actual exported axiom audit is authoritative."""
import argparse, json, pathlib, re, sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--root',type=pathlib.Path,default=pathlib.Path(__file__).resolve().parent.parent)
parser.add_argument('--json',action='store_true')
args=parser.parse_args()
root=args.root.resolve()
challenge=set()
for config in root.glob('comparator*.json'):
    try:
        module=json.loads(config.read_text())['challenge_module']
        challenge.add(module.replace('.','/')+'.lean')
    except (KeyError, ValueError):
        pass
# Record deliberate Challenge proof holes separately even before its config is frozen.
challenge.add('PermutohedronChallenge.lean')
def strip_comments_strings(text):
    result=list(text); i=0; depth=0; string=False
    while i < len(text):
        if depth:
            if text[i:i+2]=='/-': depth+=1; result[i:i+2]='  '; i+=2
            elif text[i:i+2]=='-/': depth-=1;result[i:i+2]='  ';i+=2
            else:
                if text[i]!='\n':result[i]=' '
                i+=1
        elif string:
            if text[i]=='\\':
                result[i]=' ';i+=1
                if i<len(text):result[i]=' ';i+=1
            else:
                if text[i]=='"':string=False
                if text[i]!='\n':result[i]=' '
                i+=1
        elif text[i:i+2]=='/-':depth=1;result[i:i+2]='  ';i+=2
        elif text[i:i+2]=='--':
            end=text.find('\n',i)
            if end==-1:end=len(text)
            result[i:end]=' '*(end-i);i=end
        elif text[i]=='"':string=True;result[i]=' ';i+=1
        else:i+=1
    return ''.join(result)
findings=[];checked=[]
for path in sorted(root.rglob('*.lean')):
    rel=path.relative_to(root)
    if any(part.startswith('.') for part in rel.parts) or rel.parts[0] in ('sources','docbuild','verification'):
        continue
    checked.append(str(rel));source=strip_comments_strings(path.read_text())
    for match in re.finditer(r'\b(sorry|admit|native_decide|axiom)\b|(?<![\w.])(sorryAx|Lean\.ofReduceBool)(?![\w.])',source):
        line=source.count('\n',0,match.start())+1
        deliberate=str(rel) in challenge and match.group() in ('sorry','admit')
        findings.append(dict(file=str(rel),line=line,token=match.group(),challenge_hole=deliberate))
report=dict(scope='project Lean source; excludes downloaded dependencies, verification experiments, and sources',checked_files=checked,findings=findings,unexpected_count=sum(not f['challenge_hole'] for f in findings),challenge_holes=sum(f['challenge_hole'] for f in findings),note='A source scan does not establish the exported axiom closure.')
if args.json:print(json.dumps(report,indent=2))
else:
    for f in findings:print(f"{f['file']}:{f['line']}: {f['token']} ({'deliberate Challenge hole' if f['challenge_hole'] else 'REJECT'})")
    print(f"Scanned {len(checked)} files; {report['unexpected_count']} unexpected findings; {report['challenge_holes']} Challenge proof holes.")
sys.exit(bool(report['unexpected_count']))
