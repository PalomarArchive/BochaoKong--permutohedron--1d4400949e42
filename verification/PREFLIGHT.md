# Verification preflight — 9 September 2026

Historical preflight status: **INCOMPLETE** at the time of these tooling probes. The later complete C2 run passed; see [candidate-c2-complete](candidate-c2-complete/README.md). The current mathematical completion status is `COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS`.

The required official pages were inspected: [submission instructions](https://palomar-registry.org/how-to-submit), [machine map](https://palomar-registry.org/llms.txt), [policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/e9c8c238f5695b10f75db7175648a1d0195352c1/CONTRIBUTING.md), [template](https://github.com/PalomarRegistry/PalomarTemplate/tree/128a6c5ce5f48622e69927ccd639cbff401022e8), [Comparator](https://github.com/leanprover/comparator), and [metadata standard](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e).

## Compatibility and pins

[tool-pins.json](tool-pins.json) records exact revisions. PalomarSubmission commit `ef2fa1eadcb246c2346ddba39b52eaa53d4bb763` declares minimum Lean `v4.28.0`; its retrieved `toolchains.json` is preserved under `upstream/`. The template and pinned exporter both declare `leanprover/lean4:v4.32.0`, matching this project. This confirms declared version compatibility; only successful replay can establish actual export compatibility.

The template's verification pins are Comparator `68a064109f01c08f47c8edc9f51d6a2bbffaa188`, lean4export `4e7915201d3f9f04470d9eae002fa695f7cdc589`, NanoDa `68d5ca9db226849b41a6fff59d796ff19d0a8840`, and Landrun `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4`. Comparator's observed branch head was newer (`2312244ac716564a61cc0bf4e107d9abf1757a61`); this project deliberately uses the current template's coordinated pins, not arbitrary branch heads.

## Template adaptations

The three scripts in `scripts/` were copied from the pinned template. Their original SHA256 digests are recorded in `tool-pins.json`; the template Apache license is preserved in `upstream/PalomarTemplate-LICENSE`. Local changes to `verify-comparator.sh` add an optional configuration-path argument and an explicit Linux requirement. They do not disable Landrun, export checks, kernel checking, or NanoDa. The wrapper and sentinel validator are unchanged.

The copied script tests have repository-root paths adjusted for `verification/template-tests/`. The template-specific test requiring special CI routing for the canonical template repository is omitted; this is a derived repository. All 15 remaining Ruby tests (79 assertions) and the Landrun-wrapper flag tests passed locally. These are tooling checks, not theorem verification.

`docbuild/` adapts the template's isolated documentation project to `PermutohedronCover`, pins doc-gen4 by full SHA, and inherits this repository's exact dependency pins. `.github/workflows/ci.yml` uses the template's pinned action revisions. No workflow run is represented as successful merely because that YAML exists.

## Local and Linux environments

The development host is Darwin arm64. Genuine Landrun verification must run under Linux. The existing Lima VM `wpt-verify` was inspected without modifying the sibling WPT project: Ubuntu noble aarch64, Linux `6.8.0-138-generic`, 8 CPUs, 16 GiB memory, approximately 7 GiB free before staging. A separate copy of existing verifier caches was made at `/tmp/permutohedron-verification-tools`; only that copy was updated. Its Comparator was successfully rebuilt at the template pin. The source WPT checkout and reusable WPT verifier cache remain unchanged.

Resource-heavy full project replay awaits a compiled candidate and coordination with the root integration agent. Missing mathematical declarations are not an environment failure and are not waived by this preflight.

## Audit boundaries

The source-hole scanner is a conservative project-source check; dependency axioms require Lean's actual closure audit. `audit-axioms.py` builds each selected Solution before asking Lean for every configured declaration's axioms. `isolate-challenge.py` copies the Challenge into a temporary directory and constructs a `LEAN_PATH` containing only the pinned Mathlib closure, excluding the project and WPT.

`verify-all.sh` requires a clean committed candidate. `clean-checkout.sh` clones a full commit into a new destination, rejects external path dependencies, and invokes the same checks. No dependency update, public push, tag, authentication, or registration is performed by these scripts.

## Landrun runtime probe

The exact pinned Landrun binary was rebuilt in the isolated Linux tool directory. A raw invocation without Comparator's prescribed flags requests Landlock ABI9 and fails on this VM's ABI4 kernel. The actual pinned Comparator constructs `--best-effort --ro / --rw /dev -ldd -add-exec` (its `Main.lean`, line 82). An innocuous `/bin/true` probe with that exact prescribed flag set exited 0. This is the upstream template's existing compatibility mode, not an added bypass. Full project comparison/replay was pending at preflight and subsequently passed in the complete C2 run. A `systemd-run --user --wait --pipe --property=RestrictAddressFamilies=~AF_UNIX /bin/true` probe also exited 0; the complete C2 invocation used this additional upstream AF_UNIX restriction.
