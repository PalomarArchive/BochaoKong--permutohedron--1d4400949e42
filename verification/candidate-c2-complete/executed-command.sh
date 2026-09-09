#!/usr/bin/env bash
# Exact inner command executed through `limactl shell wpt-verify -- bash -lc`.
# This file records the completed invocation; it is not a new execution.
set -euo pipefail
run=/tmp/permutohedron-c2-ae3d1365
cd $run/source
python3 scripts/prepare-artifact-cache.py /home/kbc.guest/wpt-clean-0131cefcae8f77bf922ed355dda2463aff701913/.lake/packages $run/artifact-overlays 2>&1 | tee $run/results/artifact-cache-setup.log
systemd-run --user --wait --pipe --collect --unit=permutohedron-c2-full-ae3d1365 --property=RestrictAddressFamilies=~AF_UNIX --working-directory=$run/source --setenv=PALOMAR_COMPARATOR_CACHE=/tmp/permutohedron-verification-tools --setenv=PERMUTOHEDRON_SCHEMA_CACHE=/tmp/permutohedron-final-schema-cache --setenv=PERMUTOHEDRON_RUN_DIR=$run/results/full-run --setenv=PATH=$PATH /bin/bash ./scripts/verify-all.sh 2>&1 | tee $run/results/systemd-full-run.log
