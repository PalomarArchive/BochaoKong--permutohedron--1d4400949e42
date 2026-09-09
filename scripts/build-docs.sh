#!/usr/bin/env bash
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root/docbuild"
MATHLIB_NO_CACHE_ON_UPDATE=1 DISABLE_EQUATIONS=1 DOCGEN_SRC="${DOCGEN_SRC:-file}" lake build PermutohedronCover:docs
