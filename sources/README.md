# Preserved research sources

These files are third-party research sources, not project-authored Lean code. They retain their own authorship and licenses. The repository's code license does not relicense them.

## Main paper

Bochao Kong and Ji Zeng, *To cover a permutohedron*, **arXiv:2509.13877v3**, revised **9 April 2026 at 13:13:34 UTC**. The paper has five pages and the numbered results Theorem 1, Corollary 2, Theorem 3, Claim 4, and Claim 5.

- [Versioned abstract](https://arxiv.org/abs/2509.13877v3)
- [Versioned HTML](https://arxiv.org/html/2509.13877v3)
- [Versioned PDF](https://arxiv.org/pdf/2509.13877v3)
- [Versioned source](https://arxiv.org/src/2509.13877v3)
- License stated by arXiv: [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

The raw source response is `2509.13877v3/source.gz`, a gzip-compressed tar archive. Its unmodified extracted members are `tex/00README.json`, `tex/main.tex`, `tex/main.bib`, and `tex/loops.pdf`. `loops.pdf` is the original Figure 1. Source corrections are recorded separately in `SOURCE_REPAIRS.md`; the preserved originals have not been corrected or rewritten.

## Cited even-dimensional reduction

Gábor Hegedüs and Gyula Károlyi, *Covering the permutohedron by affine hyperplanes*, **arXiv:2305.06202v3**, revised **31 May 2024**; *Acta Mathematica Hungarica* 174 (2024), 453–461.

- [Versioned abstract](https://arxiv.org/abs/2305.06202v3)
- [Versioned HTML](https://arxiv.org/html/2305.06202v3)
- [Versioned PDF](https://arxiv.org/pdf/2305.06202v3)
- [Versioned source](https://arxiv.org/src/2305.06202v3)
- License linked by arXiv: [arXiv non-exclusive distribution license 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).

This source is preserved locally for the requested audit. Its arXiv distribution license is distinct from the main paper's CC BY license and is not a general third-party republication license. Publication of an archive containing it requires separate consideration; no public redistribution has been performed by this task. Its raw source response is a gzip-compressed single TeX file, saved as `source.gz` and expanded to `tex/source.tex`. The relevant reduction is on PDF page 4 after Conjecture 6, TeX lines 383–399.

## Integrity and extraction

Both versions were retrieved on 9 September 2026, approximately 06:40:43 UTC. Every raw response has an adjacent `.metadata.json` recording request URL, resolved URL, response type, status, retrieval time, size, and SHA-256 digest. `SHA256SUMS` and `manifest.json` record the raw responses and the unmodified extracted source members. `paper.txt` is a derived, layout-preserving `pdftotext` extraction; it is not authoritative where PDF, TeX, or figure interpretation matters. The PNG files are derived inspection renders of the main PDF and Figure 1.

Check archive integrity from the repository root:

```sh
shasum -a 256 -c sources/SHA256SUMS
```

PDF/TeX are the mathematical authorities; HTML was cross-checked against them. No automated summary was used as an authoritative source.
