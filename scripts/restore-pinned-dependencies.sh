#!/usr/bin/env bash
# Restore packages from the committed Lake manifest without performing lake update.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
python3 scripts/audit-dependencies.py --declarations-only
lake env true
python3 scripts/audit-dependencies.py
git diff --exit-code -- lean-toolchain lakefile.toml lakefile.lean lake-manifest.json
