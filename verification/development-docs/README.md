# Development documentation preparation

The macOS command `./scripts/build-docs.sh` completed successfully with exit 0 after 24,314 jobs, using the committed doc-gen4 pin and supported `DOCGEN_SRC=file` mode. The command generated `docbuild/.lake/build/doc/PermutohedronCover.html`, `Main.html`, and the other library pages; the full database/intermediate/output tree occupies approximately 3.2 GiB. Generated artifacts remain ignored and are not committed.

This is **development evidence only**: implementation files changed while the build was running. It does not certify a fixed source commit. Every corrected or final committed candidate must run its selected documentation build in its own stable clean checkout.

`build.log.gz` preserves the unaltered command log with deterministic compression. Its decompressed digest and exact command status are recorded in `result.json`.
