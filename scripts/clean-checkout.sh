#!/usr/bin/env bash
# Reproduce only a supplied full commit, restoring dependencies from its manifest.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
if [ "$#" -ne 2 ]; then
  echo 'usage: scripts/clean-checkout.sh FULL_COMMIT_SHA NEW_DESTINATION' >&2
  exit 2
fi
candidate=$1
checkout=$2
case "$candidate" in
  *[!0-9a-f]*|'') echo 'error: candidate must be a full lowercase SHA' >&2; exit 2;;
esac
[ "${#candidate}" -eq 40 ] || { echo 'error: candidate must contain 40 hexadecimal characters' >&2; exit 2; }
[ ! -e "$checkout" ] || { echo 'error: destination must not exist' >&2; exit 2; }
git clone --no-hardlinks --no-local "$repository_root" "$checkout"
git -C "$checkout" checkout --detach "$candidate"
cd "$checkout"
[ "$(git rev-parse HEAD)" = "$candidate" ] || { echo "error: wrong checkout commit" >&2; exit 1; }
[ -z "$(git status --porcelain)" ] || { echo "error: new checkout is not clean" >&2; exit 1; }
# Reject any external path dependency; no parent WPT folder can be consulted.
python3 - <<'PY'
import json,pathlib
root=pathlib.Path.cwd().resolve()
for manifest in root.rglob('lake-manifest.json'):
    if '.git' in manifest.parts:continue
    for package in json.loads(manifest.read_text())['packages']:
        if package['type']=='path':
            target=(manifest.parent/package['dir']).resolve()
            if not target.is_relative_to(root):raise SystemExit(f'External path dependency: {manifest}: {target}')
print('PASS: committed manifests have no dependency paths outside checkout')
PY
./scripts/restore-pinned-dependencies.sh
if [ -n "${PERMUTOHEDRON_LINUX_CACHE_PACKAGES:-}" ]; then
  : "${PERMUTOHEDRON_OVERLAY_STATE:?set a new external overlay state directory}"
  python3 scripts/prepare-artifact-cache.py "$PERMUTOHEDRON_LINUX_CACHE_PACKAGES" "$PERMUTOHEDRON_OVERLAY_STATE"
fi
./scripts/verify-all.sh
