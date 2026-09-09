#!/usr/bin/env bash
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cache=${PERMUTOHEDRON_SCHEMA_CACHE:-"$repository_root/.cache/metadata-schema"}
revision=99c678e569c7c4c0772db297c5ddd5e4c9b6322e
mkdir -p "$cache"
if [ ! -d "$cache/source/.git" ]; then
  git clone --filter=blob:none https://github.com/mathlib-initiative/formalization.yaml.git "$cache/source"
fi
git -C "$cache/source" fetch --depth 1 origin "$revision"
git -C "$cache/source" checkout --detach "$revision"
if [ ! -x "$cache/venv/bin/check-jsonschema" ]; then
  python3 -m venv "$cache/venv"
fi
"$cache/venv/bin/pip" install --disable-pip-version-check -r "$repository_root/verification/metadata-requirements.txt"
"$cache/venv/bin/pip" check
"$cache/venv/bin/check-jsonschema" --schemafile "$cache/source/schema/v0.4.schema.json" "$repository_root/formalization.yaml"
