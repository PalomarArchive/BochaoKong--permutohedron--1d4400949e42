# First committed candidate: failed structural comparison

This is **failure evidence, not a full verification certificate**. The exact checked source was commit `7ca7f7a21da74b1f5ae9199cbff2441077ee4b27` (C1). Its fresh Linux checkout restored all ten dependencies from their committed public Git pins. The original parent WPT source was unavailable, WPT was rebuilt from its fresh clone, and only immutable Mathlib dependency build artifacts were shared through private OverlayFS layers.

The full build passed all 8724 jobs. The source scan found no unexpected tokens in 49 files and identified the eighteen deliberate Challenge holes. All eighteen actual theorem axiom closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`. All three Challenge freezes and independent Mathlib-only compilations passed. Both metadata validators passed.

`comparator-consequences.json` passed its complete eight-declaration check under the unchanged current-template Landrun wrapper and outer `systemd` restriction. Its raw excerpt records:

```text
Nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

The next configuration, `comparator-monodromy.json`, stopped before replay with:

```text
uncaught exception: Challenge and solution theorem statement do not match: 'PermutohedronCover.meridian_root_path_lifting_is_transposition'
```

The independently frozen statement was not weakened. Root's elaborated-type audit located two `circleLoop` path coercions: the narrowly imported implementation selected the topology derived from `Complex.instNormedField`, whereas the Mathlib-only Challenge selected the definitionally equal C*-algebra-derived structure. A Lean `rfl` check establishes equality of the inherited structures. The correction aligns the implementation module's imports and moves the existing `positiveCircleLoop` definition verbatim before `circleLoop`, also aligning compiler-generated proof auxiliary declarations. Both public theorem types and all eight fixed definitions plus seven generated proof auxiliaries now match the Challenge in full proof-inclusive dumps (173,823 bytes; SHA256 `85bb36e716b02497b8c4946774fec170dcd6ff384dc25d885dfd98020d917663`). The corrected candidate still requires a new complete run. The exact diagnostic and its re-audit belong to `STATEMENT_AUDIT_MONODROMY.md` and `AUDIT_FINDINGS.md`.

The sequential full run exited 1 and did not reach the main configuration or documentation. A separate protected main-configuration run subsequently passed all eight targets: `main-comparator.log` records actual NanoDa and Lean acceptance and process exit 0. It is not combined with the failed monodromy run into a full certificate.

`verification.log.gz` contains the unaltered complete verification log, compressed deterministically. Its decompressed SHA256 is `75c645c99c1af3650cc256c259c364481a165c67a2d29ff5378941b82dff4533`; `result.json` records the exact partial status. `systemd-full-run.log` also records the actual process exit. Source hashes, dependency restoration, actual metadata package versions, checker source/binary identities, isolated statements, and readable axiom/replay excerpts are included.

Comparator retains the compared exports in memory and creates its replay temporary files only after successful comparison. After failure, the same untouched C1 source was diagnostically re-exported with the exact pinned exporter and original protected invocation. The resulting 76 MB Challenge and 344 MB Solution exports are kept outside Git at `/tmp/permutohedron-c1-7ca7f7a/results/monodromy-mismatch/` in the Linux VM; their hashes and sizes are recorded in `diagnostic-exports.json`. They are diagnostic data, not evidence that the failed configuration passed.

The C1 metadata environment conditionally installed `typing-extensions==4.16.0` on Python 3.12. The corrected candidate explicitly pins this observed version and enforces all schema-tool requirements even when reusing a validator virtual environment. This affects metadata-tool reproducibility only.


## Later storage and correction record

After the diagnostic evidence was preserved, C1's owned temporary source checkout and raw diagnostic exports were reclaimed for the fresh C2 run. The original source Git bundle remains preserved. Both diagnostic exports were compressed into `/tmp/permutohedron-c1-diagnostic-exports.tar.gz` on the host and verification VM, with SHA256 `2caa93300ffd0e02b788bf278c5f7867ba04e55711aa0bb74f2391fc22a62b84`; both original export hashes were reverified against that archive. The raw failure logs, exact partial verdict, and provenance above remain unchanged. Original sibling projects and original artifact-cache lowers were untouched.

The corrected C2 candidate subsequently passed the entire pipeline; see [candidate-c2-complete](../candidate-c2-complete/README.md). This later success does not change C1's failed verdict.
