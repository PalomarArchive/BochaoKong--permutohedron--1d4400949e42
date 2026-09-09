#!/usr/bin/env python3
"""Require every configured Challenge to match its independently recorded frozen SHA256."""
import argparse,hashlib,json,pathlib,re,sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('configs',nargs='*')
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parent.parent
configs=args.configs or [str(p.relative_to(root)) for p in sorted(root.glob('comparator*.json'))]
if not configs:raise SystemExit('FAIL: no Comparator configurations selected')
required={json.loads((root/p).read_text())['challenge_module'].replace('.','/')+'.lean' for p in configs}
records={};failed=False
for checksum in sorted((root/'verification').glob('challenge*.sha256')):
    for line in checksum.read_text().splitlines():
        if not line.strip():continue
        match=re.fullmatch(r'([0-9a-f]{64})\s+\*?(.+)',line)
        if not match:raise SystemExit(f'FAIL: malformed checksum line in {checksum.relative_to(root)}')
        expected,name=match.groups();path=(root/name).resolve()
        if not path.is_relative_to(root):raise SystemExit(f'FAIL: checksum path escapes repository: {name}')
        if name in records and records[name]!=expected:raise SystemExit(f'FAIL: conflicting frozen hashes for {name}')
        records[name]=expected
        if not path.is_file():print(f'FAIL: frozen file missing: {name}');failed=True;continue
        actual=hashlib.sha256(path.read_bytes()).hexdigest()
        if actual!=expected:print(f'FAIL: {name}: frozen {expected}, actual {actual}');failed=True
        else:print(f'PASS: {name}: frozen SHA256 {actual}')
for name in sorted(required-records.keys()):
    print(f'FAIL: no independently recorded frozen SHA256 for configured {name}');failed=True
if not failed:print(f'PASS: all {len(required)} configured Challenges match their recorded freezes')
sys.exit(failed)
