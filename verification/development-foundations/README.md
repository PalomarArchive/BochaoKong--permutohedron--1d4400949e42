# Development verification of three foundation theorems

**PASS FOR THIS SUBSET ONLY. The full paper formalization remains INCOMPLETE.**

At 2026-09-09T06:58:58Z, a separate source snapshot was made from the active development tree. This was not a committed candidate; exact source bytes are identified by [snapshot-hashes.json](snapshot-hashes.json). The transferred archive's SHA256 was `a7015d0a5a7727c257379d3fc5a54481f9b1145ab63d4f2f6e7503ecf6ad76c3`. The Challenge hash was `ce77896efb1b112ca8128326072176ad5a70278de01d979b11fe107774ca7760`.

The configuration was `verification/foundations.json`, selecting:

| Declaration | Actual Lean axiom closure |
| --- | --- |
| `PermutohedronCover.coordinate_vertex_cover_exists` | `propext`, `Classical.choice`, `Quot.sound` |
| `PermutohedronCover.even_standard_vertex_cover_exists` | `propext`, `Classical.choice`, `Quot.sound` |
| `PermutohedronCover.fiberPolynomial_at_product` | `propext`, `Classical.choice`, `Quot.sound` |

`lake build Solution` passed. The actual [axiom audit](axiom-audit.log) passed for all three declarations. The source scan found eight deliberate Challenge theorem holes and zero unexpected findings in 29 source files; it does not count missing mathematical declarations as completed proofs. The copied Challenge also compiled under a Mathlib-only import path on Linux, with project and WPT paths excluded.

The genuine pinned Comparator completed successfully with exit 0. Its [unaltered run output](comparator-nanoda.log) records acceptance by **both NanoDa and the Lean default kernel**, followed by `Your solution is okay!`. Thus the NanoDa result is an actual replay, not merely a configuration flag. The current main eight-target configuration was not run: five required counting declarations are intentionally absent from this development Solution. Claims 4 and 5 were not selected and receive no verification credit from this run.

## Exact environment and protection

The run used the existing `wpt-verify` Lima VM, Linux `6.8.0-138-generic` aarch64. Source location: `/tmp/permutohedron-foundations-20260909T065858Z/source`. Verification tools were copied independently under `/tmp/permutohedron-verification-tools`, with the exact coordinated template revisions in [../tool-pins.json](../tool-pins.json). Project and exporter use Lean v4.32.0; the pinned Comparator itself builds against Lean v4.33.0-rc1. This distinction is recorded in [tool-environment.log](tool-environment.log), together with native-binary SHA256 digests. Landrun's build automatically selected Go 1.26.8, as the captured tool output states.

Available VM disk was insufficient for a second full Mathlib cache. With explicit root-agent authorization, the development dependency directory was a private OverlayFS copy-on-write mount:

- lower directory: the existing Linux Mathlib dependency-package cache;
- upper directory: `/tmp/permutohedron-foundations-20260909T065858Z/cache-upper`;
- work directory: `/tmp/permutohedron-foundations-20260909T065858Z/cache-work`;
- merged directory: the snapshot's `.lake/packages`.

Writes go to the private upper layer; original package files are not modified. Only 2 MiB was written to that upper layer. Every dependency revision was checked against the snapshot's committed manifest, with no tracked source differences; see [dependency-source-audit.json](dependency-source-audit.json). WPT was freshly cloned from its public Git URL at `b4a7273fe5c9752753c52e10494097569089642d`; the original sibling WPT source was not used. These foundation proofs do not import WPT and do not certify its Claim 4 application.

The standard script ran under a user service with an additional AF_UNIX restriction:

```bash
systemd-run --user --wait --pipe --collect \
  --unit=permutohedron-foundations-20260909T065858Z \
  --property=RestrictAddressFamilies=~AF_UNIX \
  --working-directory=/tmp/permutohedron-foundations-20260909T065858Z/source \
  --setenv=PALOMAR_COMPARATOR_CACHE=/tmp/permutohedron-verification-tools \
  --setenv=PATH="$PATH" \
  /bin/bash ./scripts/verify-comparator.sh verification/foundations.json
```

The exact pinned Landrun and unchanged template wrapper remained active. Its `--best-effort` flag is the prescribed flag in the pinned Comparator, not a local checker bypass. No fake Landrun, reduced axiom audit, altered kernel, or alternative independent checker was used.

This development cache arrangement is **not** the required final clean-checkout reproduction. Final verification still needs a committed candidate, the complete configuration inventory, complete proofs, independently restored immutable dependencies, documentation, and all mandatory checks. No publication or registration occurred.
