# Four-Level Polytopes Without Triangular Two-Faces and All Three-Level 3D Polytopes Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/HXXWC.KZGDH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25725045  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25725044

## Abstract

Hadwiger's illumination conjecture asserts that every $d$-dimensional convex body can be illuminated by at most $2^d$ directions, with equality only for parallelotopes. We call a polytope $k$-level if the distances from its vertices to each facet hyperplane take at most $k$ values. First, we prove Hadwiger's illumination conjecture with its equality characterization for every four-level $d$-polytope without triangular two-faces; for an arbitrary affine function taking $m$ vertex values on a polytope without triangular two-faces, we prove the sharp bound that each extreme face has codimension at most $m-1$, and in a putative nonparallelotope needing $2^d$ lights the impossibility of sharing a light with a projected corner forces a half-width gap at every unpaired facet. Second, allowing triangular two-faces at three levels, we prove that every three-level $d$-polytope ($d\ge 2$) other than a parallelotope has illumination number at most $3\cdot 2^{d-2} + T/2$, where $T$ counts its triangular two-faces, strictly for $T>0$ and sharply for $T=0$; this settles Hadwiger's conjecture with equality through $T\le 2^{d-1}$ triangles and, via an unconditional grid obstruction in dimension three, proves that seven directions suffice for every three-level $3$-polytope other than a parallelotope regardless of triangle count. Third, we classify all vertex-generated three-level polytopes via a two-face test as affine products of segments, one specific pentagon, and diagonal cube quotients, determine their exact illumination numbers, prove a splitting theorem when triangles and quadrilaterals with unequal parallel sides are absent, and establish Hadwiger's bound with equality when the vertex compatibility graph admits a transitive orientation after removing an independent set. Finally, we prove the simultaneous illumination machinery behind these arguments: the open orthants of any two bases pair bijectively with nonempty intersections, so any two parallelotopes share $2^d$ optimal lights, and we determine two sharp restricted maxima for Martini and Soltan's simultaneous illumination problem for families of polytopes with prescribed vertex counts between $d+1$ and $3\cdot 2^{d-2}$ in dimension $d\ge 3$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

All 18 compared declarations covering the main results of version 1 are proved using only Lean's three standard axioms: 16 unconditionally, and 2 (`Theorem 1.4` and the three-dimensional branch of `Corollary 1.5`) given one explicit typed theorem hypothesis (`TenPointIllumination3D`, DOI `10.5281/zenodo.25705722`, a cited result from the literature not formalized in this repository). See [`lean/README.md`](lean/README.md) for the statement map and reproduction instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_few_level_polytopes/

## Contents

- `paper/hadwiger_illumination_few_level_polytopes_v1.pdf`: the paper (v1, 28 pages).
- `paper/hadwiger_illumination_few_level_polytopes_v1.tex`: its LaTeX source.
- `lean/`: verified Lean 4 formalization (`lean/README.md`).
- `LICENSE`: licensing terms.
- `timestamps/`: independent RFC 3161 and OpenTimestamps cryptographic proofs.
- `SHA256SUMS`: checksums of the repository files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:10:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (35 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 10:02:52 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 10:03 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
