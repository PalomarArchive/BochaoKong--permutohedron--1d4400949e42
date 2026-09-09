# Complete C2 verification

**PASS.** Exact source commit `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed the complete protected Linux pipeline on 9 September 2026. The mathematical completion label is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**.

The fresh checkout was `/tmp/permutohedron-c2-ae3d1365/source` in the Linux aarch64 verification VM. It was cloned from a verified Git bundle of the committed candidate. Every source dependency and its Git metadata was restored from the committed public HTTPS pins. The parent WPT folders were unavailable; WPT and all project proof artifacts were built afresh. Only the nine pinned Mathlib-closure dependency build directories used private OverlayFS artifact caches. Their original lower layers received no writes.

The complete command is recorded in [executed-command.sh](executed-command.sh). It ran `scripts/verify-all.sh` with the pinned current-template Landrun wrapper and outer `systemd RestrictAddressFamilies=~AF_UNIX`. The actual shell and systemd main process both exited 0. The service runtime was 34 minutes 31.027 seconds. See [outer-process-result.json](outer-process-result.json).

| Check | Actual result |
| --- | --- |
| Public dependency restoration/cache validation | All ten source pins/origins clean and exact |
| Complete Lean build | 8,724 jobs passed; fresh WPT and project artifacts |
| Source scan | 49 committed Lean files, zero unexpected findings, eighteen deliberate Challenge holes |
| Axiom audit | All eighteen selected declarations have exactly the standard three axioms |
| Challenge freezes and isolation | All three hashes match; all three copied Challenges compile with Mathlib/core only |
| Metadata | Both the official template checker and pinned v0.4 schema validator passed |
| Monodromy replay | Both selected declarations accepted by Comparator, NanoDa, and Lean |
| Consequences replay | All eight selected declarations accepted by Comparator, NanoDa, and Lean |
| Main replay | All eight selected declarations accepted by Comparator, NanoDa, and Lean |
| Documentation | Complete 26,350-job build; 45 project pages and correct source links |
| Documentation dependencies | Fifteen public Git pins plus the contained root-project path audited successfully |
| Post-run integrity | All 175 committed files rehashed unchanged; empty final Git status; actual verifier sources clean and binary hashes recorded |

Machine-readable results are in [result.json](result.json). The unmodified per-configuration log segments are [monodromy](replay-ChallengeMonodromy.log), [consequences](replay-ChallengeConsequences.log), and [main](replay-PermutohedronChallenge.log). Each contains the genuine NanoDa acceptance, Lean default-kernel acceptance, and `Your solution is okay!` markers. All actual axiom closures are in [axioms.log](axioms.log), and independent compilation evidence is in [challenge-isolation.log](challenge-isolation.log).

The complete unmodified pipeline output is compressed in [verification.log.gz](verification.log.gz); its decompressed SHA256 is `83792e5f441df5b1d77200bee38a720ed02d5ca5090b74e8838da6e9817e978f`. The outer systemd output is in [systemd-full-run.log.gz](systemd-full-run.log.gz), with decompressed SHA256 `81d6db10878ab44c24d1c7fb837f25a56b6042b505d259a4b073b90a40aeb937`.

[Source hashes](source-hashes.json), [post-run source rehashing](source-unchanged-after.json), [dependency identities](dependencies-after.json), [documentation dependency identities](documentation-dependencies-after.json), [actual verifier identities](tool-environment-after.json), [Landrun build metadata](landrun-build-info.txt), and the [metadata environment](metadata-environment-after.txt) bind the evidence to the actual run. The documentation page hashes, source URLs, input inventory, and analyzed Lean artifact hashes are recorded separately for any later cache-validity comparison. No native proof/exporter artifacts are committed here.

C1's failure and partial successes remain in [candidate-c1-failure/](../candidate-c1-failure/README.md). The monodromy correction changed only the implementation import context and the placement of an existing definition, preserving the frozen Challenge. This C2 run verifies the corrected implementation and all other mandatory checks together.

These are results for C2, not an automatic certificate for a later report-only commit. Its exact final reproduction SHA and outcome must be recorded externally or in ignored `verification/runs/final-c3/README.md`. Human mathematical review, source-author endorsement, public publication, and Palomar acceptance are not claimed.
