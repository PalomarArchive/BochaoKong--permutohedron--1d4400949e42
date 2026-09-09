#!/usr/bin/env python3
"""Audit source pins, origins, clean dependency trees, and containment of path dependencies."""
import argparse,json,pathlib,re,subprocess,sys,urllib.parse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--manifest',default='lake-manifest.json')
parser.add_argument('--declarations-only',action='store_true',help='Audit committed manifest before packages have been restored')
args=parser.parse_args()
root=pathlib.Path(__file__).resolve().parent.parent
manifest_path=(root/args.manifest).resolve()
data=json.loads(manifest_path.read_text())
package_root=(manifest_path.parent/data['packagesDir']).resolve()
failed=not package_root.is_relative_to(root);report=[]
def git(path,*arguments):
    return subprocess.check_output(['git','-C',str(path),*arguments],text=True,stderr=subprocess.STDOUT).strip()
def url_normalized(url):return url.removesuffix('/').removesuffix('.git')
for package in data['packages']:
    entry={'name':package['name'],'type':package['type']};report.append(entry)
    if package['type']=='path':
        target=(manifest_path.parent/package['dir']).resolve()
        entry['target']=str(target);entry['contained']=target.is_relative_to(root)
        failed=failed or not entry['contained']
    elif package['type']=='git':
        expected=package['rev'];url=package['url'];entry.update(expected_revision=expected,expected_url=url)
        if not re.fullmatch('[0-9a-f]{40}',expected):entry['error']='revision is not a full lowercase SHA';failed=True;continue
        parsed=urllib.parse.urlparse(url)
        if parsed.scheme!='https' or not parsed.hostname or parsed.username or parsed.password:
            entry['error']='dependency is not a credential-free HTTPS URL';failed=True;continue
        if not args.declarations_only:
            # Manifest names can use Lean guillemets while Lake directory names do not.
            name=package['name'].removeprefix('«').removesuffix('»')
            path=package_root/name
            try:
                revision=git(path,'rev-parse','HEAD');origin=git(path,'remote','get-url','origin')
                changed=git(path,'status','--porcelain','--untracked-files=no')
                entry.update(actual_revision=revision,actual_url=origin,tracked_changes=changed)
                if revision!=expected or url_normalized(origin)!=url_normalized(url) or changed:failed=True
            except (subprocess.CalledProcessError,FileNotFoundError) as error:
                entry['error']=str(error);failed=True
    else:entry['error']='unsupported dependency kind';failed=True
print(json.dumps({'manifest':args.manifest,'declarations_only':args.declarations_only,'passed':not failed,'packages':report},indent=2))
sys.exit(failed)
