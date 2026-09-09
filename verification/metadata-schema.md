# Metadata schema and validation provenance

Inspected on 9 September 2026. Both validators passed in the complete C2 run at
`ae3d13659e04d886bf702e3dfa5249d750300f5c`; see [the complete evidence](candidate-c2-complete/README.md).
The proof status is `COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS`. Metadata validity remains
separate from human attribution, publication authorization, and Palomar acceptance.

## Immutable source pins

| Component | Repository revision | File SHA-256 |
| --- | --- | --- |
| Schema dispatcher | `mathlib-initiative/formalization.yaml` at `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` | `22bd0b61631535fc68efbdf01e3013362437673ac836d721dfbdf80773244ec3` |
| v0.4 schema | same revision | `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce` |
| Template Ruby metadata validator | `PalomarRegistry/PalomarTemplate` at `128a6c5ce5f48622e69927ccd639cbff401022e8` | `47eeb73febf48a2e23036e67f3223ea0562604139a7e97723c70cc4d5c269782` |

Primary sources:

- [Schema project at inspected revision](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e)
- [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
- [Palomar template at inspected revision](https://github.com/PalomarRegistry/PalomarTemplate/tree/128a6c5ce5f48622e69927ccd639cbff401022e8)
- [Template validator](https://github.com/PalomarRegistry/PalomarTemplate/blob/128a6c5ce5f48622e69927ccd639cbff401022e8/scripts/validate-formalization.rb)

The current schema version is `v0.4`. Its `authors` list is required and nonempty;
`responsible_maintainers` may be empty under this schema. Palomar's template
instructions require a responsible person's name for a submission. The draft
records Codex as the actual AI generator and leaves human maintainer attribution
unconfirmed. The read-only Git setting `user.name = BochaoKong` is evidence of
configuration, not confirmation of formalization authorship, identity, review,
or publication consent. Human names must not be inferred from it.

The project is source-based. It does not use the reserved `original-proof` source
kind. The main source's `adapts` relationship records the source repairs and the
symmetric-norm proof route. All eighteen selected declarations passed actual C2
Comparator, NanoDa, and Lean replay. Their zero proof-hole counts and standard-three
axiom lists now come from the complete candidate audit, rather than placeholders.

## Commands and evidence

The official template Ruby checker tests YAML parsing, version, description,
root license, and unresolved template sentinels. It is not a complete check of
the upstream JSON schema. Run both checks.

Development setup used a temporary Python virtual environment with
`check-jsonschema==0.37.0`; its installed `jsonschema` version was `4.26.0`.
The v0.4 schema has no external references. Validating this local versioned
schema avoids following the dispatcher's canonical `$id` back to a mutable
`main` URL while resolving relative references.

```sh
git clone https://github.com/mathlib-initiative/formalization.yaml.git /tmp/permutohedron-metadata-schema-20260909
git -C /tmp/permutohedron-metadata-schema-20260909 checkout --detach 99c678e569c7c4c0772db297c5ddd5e4c9b6322e
git clone https://github.com/PalomarRegistry/PalomarTemplate.git /tmp/permutohedron-metadata-template-20260909
git -C /tmp/permutohedron-metadata-template-20260909 checkout --detach 128a6c5ce5f48622e69927ccd639cbff401022e8
python3 -m venv /tmp/permutohedron-metadata-venv-20260909
/tmp/permutohedron-metadata-venv-20260909/bin/pip install 'check-jsonschema==0.37.0'
/tmp/permutohedron-metadata-venv-20260909/bin/check-jsonschema --schemafile /tmp/permutohedron-metadata-schema-20260909/schema/v0.4.schema.json formalization.yaml
ruby /tmp/permutohedron-metadata-template-20260909/scripts/validate-formalization.rb formalization.yaml
```

Initial draft validation on 9 September 2026 succeeded. Both commands exited 0:

```text
ok -- validation done
formalization.yaml contains no TEMPLATE values
```

The checked `formalization.yaml` SHA-256 was
`1ef94f7047f19892314516dc1061e784ca502c686f4a03e40f309e85d5f94cc3`.
These checks establish only this metadata file's schema conformance and absence
of template sentinels. Neither checker supplies a human maintainer or proves a
mathematical result. Repeat both on the final candidate snapshot and associate
their outputs with that snapshot's hash.

## Initial-draft limitations (historical)

- Human formalizer attribution and a responsible human maintainer remain to be
  confirmed. No human reviewer is listed or claimed.
- All five required numbered source results remain unverified in this draft.
- The final proof route, source repairs, axiom closure, hole counts, tool runs,
  dependency import closure, and clean-checkout evidence need final integration.
- The source has [the exact arXiv v3 record](https://arxiv.org/abs/2509.13877v3)
  and its linked CC-BY-4.0 license; the repository's Apache-2.0 license does not
  relabel the paper or third-party libraries.
- The limited prior-formalization search is recorded with queries and date in
  `formalization.yaml`; absence of an indexed result is not a novelty claim.
- Metadata must be refreshed as proofs land. A passed checker does not make
  this development submission-ready, and no publication was performed.

## Development proof-evidence amendment

After the actual three-foundation Comparator/NanoDa run, the metadata gained an explicitly scoped `development_verification` section. The template validator and the same pinned v0.4 schema both passed again. The amended metadata SHA256 is `b488ec439432d845ec3909f638abb12728887a0049df93fc2e6766047413eb26`. The complete paper status remains `INCOMPLETE`; this amendment neither fills human attribution nor asserts final clean-checkout verification.


## Complete corrected-candidate amendment

C2 passed both validators as part of its complete protected Linux run. The actual pinned schema source was rechecked clean at `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`; its installed environment is recorded in [metadata-environment-after.txt](candidate-c2-complete/metadata-environment-after.txt). The committed verification script installs all exact requirements and runs `pip check` before validation, including when reusing a virtual environment.

The final report amendment records `COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS`, all eighteen accepted declarations and actual axiom closures, complete C2 evidence, and the preserved C1 failure. The final report-only commit requires its own fresh reproduction; its exact SHA and actual result belong to the external or ignored final receipt. Human attribution, review, endorsement, and publication are still not inferred from schema conformance.

The final report metadata amendment was also validated before its report commit: both validators exited 0, all fifteen pinned Python requirements were installed, and `pip check` passed. The checked metadata SHA256 was `2692ddf238428781d60eda19f37c1c5b0ac98b2271963d7ba3317c32f6a627e2`. This check does not replace the ensuing exact-commit reproduction.
