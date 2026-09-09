#!/usr/bin/env bash
# One explicit candidate run. No dependency update, publication, or registration.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
run_dir=${PERMUTOHEDRON_RUN_DIR:-"$repository_root/verification/runs/$(date -u +%Y%m%dT%H%M%SZ)"}
mkdir -p "$run_dir"
git rev-parse HEAD > "$run_dir/commit.txt"
git status --porcelain > "$run_dir/git-status.txt"
if [ -s "$run_dir/git-status.txt" ]; then
  echo "error: full verification requires a committed clean candidate" >&2
  exit 1
fi
exec > >(tee "$run_dir/verification.log") 2>&1
printf 'Source commit: '; cat "$run_dir/commit.txt"
date -u
python3 scripts/audit-dependencies.py --declarations-only
lake exe cache get
python3 scripts/audit-dependencies.py
lake build
python3 scripts/audit-source.py
python3 scripts/audit-single-submission.py
configs=(comparator.json)
python3 scripts/audit-frozen-challenges.py "${configs[@]}"
python3 scripts/audit-axioms.py "${configs[@]}"
python3 scripts/isolate-all-challenges.py "${configs[@]}"
ruby scripts/validate-formalization.rb
./scripts/validate-metadata-schema.sh
ruby scripts/validate-submission-metadata.rb
for config in "${configs[@]}"; do
  ./scripts/verify-comparator.sh "$config"
done
./scripts/build-docs.sh
python3 scripts/check-documentation.py
git diff --exit-code
printf 'PASS: all configured candidate checks\n'
