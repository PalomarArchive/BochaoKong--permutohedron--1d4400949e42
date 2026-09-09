# Exact-commit verification of the single submission

There is one active configuration: [`comparator.json`](../comparator.json). It selects all eighteen original results from `PermutohedronSolution` and compares them with the standalone, Mathlib-only `PermutohedronChallenge`. All public definitions remain fixed, NanoDa is enabled, and the permitted axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

C2 and C3 passed the previous split configuration. Their logs remain historical evidence. Consolidating the statements requires its own complete replay on the exact committed candidate.

## Prepare the candidate

1. Complete and independently audit the unified Challenge, its fixed definitions, all eighteen target mappings, explanatory documentation, and human attribution. Freeze the audited unified Challenge hash. Keep the old statements/configurations as non-active snapshots.
2. Run the single-submission and metadata regression tests, the structural/source checks, and appropriate local Lean builds. These are development checks, not the final certificate.
3. Commit the intended source and reports, obtain its full SHA, and pause tracked writes. Transfer a verified Git bundle or clone the public repository into a genuinely fresh directory. Assert the exact HEAD, empty Git status, and committed file hashes.
4. Restore every dependency source and its Git metadata from the committed manifests using credential-free HTTPS and `lake env true`, without `lake update`. Audit actual revisions, origins, cleanliness, and path containment. WPT must come from its public immutable pin; no sibling source/build directory may enter the Lake path.

## Run the complete verification

Start with no project or WPT proof artifacts. New private OverlayFS upper/work layers may reuse only pinned Mathlib dependency build artifacts and pinned doc-tool package builds. All dependency source trees remain fresh Git clones, and original cache lower layers receive no writes. `lake exe cache get` still checks the fresh-source cache hashes.

Use the unchanged pinned Linux Landrun wrapper and an outer `systemd RestrictAddressFamilies=~AF_UNIX` restriction. Set `PERMUTOHEDRON_RUN_DIR` to the external or ignored receipt directory, and run:

```sh
./scripts/verify-all.sh
```

The script must perform the single-submission audit; full dependency restoration/cache/build checks; source, frozen-statement, axiom, and isolated-Challenge checks; all metadata validators; **one real Comparator invocation covering all eighteen declarations**, with NanoDa and Lean acceptance; documentation; and final source-cleanliness checks. Preserve the unmodified logs and actual process exit status. Every required phase must pass before issuing a complete receipt.

Independently rehash every committed source file after the run. Recheck actual dependency and verifier pins, all nonignored verifier-source changes, executable hashes, the metadata environment, generated project documentation, and source links. Record the selected theorem names and actual eighteen axiom closures in the receipt.

## Documentation and disk space

The first consolidated candidate uses a fresh `docbuild/.lake/build` directory and database. This avoids carrying split-submission output or stale source URLs into the new result. The five pinned doc-only package build directories (`doc-gen4`, `MD4Lean`, `BibtexQuery`, `UnicodeBasic`, `leansqlite`) may use read-only-lower artifact caches after fresh source restoration and actual pin audits. Cached sources, root/WPT proof builds, and Lake configuration artifacts outside `.lake/build` are excluded.

Public CI uses `DOCGEN_SRC=github` and verifies source links against the actual package HEAD. An offline/local run can use `DOCGEN_SRC=file` and record its exact resolved source path. The receipt must state the actual mode. Source URI settings and commit URLs are documentation inputs: changing them requires regeneration, not merely rerunning a command against an accepted old database.

Before reclaiming owned prior output, preserve a hash-verified complete documentation archive, source bundles, logs, source inventories, and checker identities outside the reclaimed directory. Wait for all writers to finish, verify and unmount every private overlay, and only then move/remove narrowly identified temporary checkouts or generated outputs. Original sibling projects and original cache lowers are outside this cleanup scope. Record the cleanup and surviving archive locations.

For a later report-only commit, completed documentation may be reused only if every relevant input, source URL, package path/pin, and freshly rebuilt analyzed artifact is unchanged. GitHub-mode links include the commit SHA, so a new commit changes that input even when Lean text is unchanged. Otherwise regenerate with normal doc-gen4 tooling; never edit its database or patch a checker to force acceptance. Label any valid reuse as cache-assisted documentation verification.

## Final receipt and public handoff

Create the final receipt only after the complete run exits zero, under `verification/runs/` or an external location. Record the exact final SHA, executed commands, process statuses, all eighteen axiom closures, single-instance Comparator/NanoDa/Lean acceptance, isolation/metadata/source checks, documentation mode and hashes, and all cache provenance. A report committed afterward needs its own reproduction; avoid an endless sequence of self-referential tracked SHA updates.

After an authorized public push, inspect every required GitHub Actions job for that exact SHA and resolve failures. CI logs for a different commit, unexecuted workflows, and historical split-replay certificates cannot substitute for this check. Public repository publication does not itself submit the project to Palomar, register an entry, or establish editorial acceptance.
