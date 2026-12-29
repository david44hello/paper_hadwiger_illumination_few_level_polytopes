<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given one cited theorem from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs are valid in Lean 4 | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 18 compared theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_few_level_polytopes/
<!-- LIVE-LINKS-END -->

# Four-Level Polytopes Without Triangular Two-Faces and All Three-Level 3D Polytopes Satisfy Hadwiger's (1957) Illumination Conjecture — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_few_level_polytopes).

## Results Formalized

All 18 formalized declarations in `FewLevelIllumination/Paper/Statements.lean` (mapped row-by-row in `CLAIM_MAP.tsv`) cover every main theorem, corollary, and proposition of version 1:

- **Unconditional results (16 declarations, proved from Lean's three standard axioms with no external inputs):**
  - **Theorem 1.1** (`FewLevelIllumination.Paper.theorem_1_1`): Every four-level $d$-polytope ($d \ge 1$) without triangular two-faces satisfies $I(K) \le 2^d$, with equality precisely for parallelotopes.
  - **Theorem 1.2** (`FewLevelIllumination.Paper.theorem_1_2`) and **Sharpness** (`FewLevelIllumination.Paper.theorem_1_2_sharp`): For any affine function taking $m$ distinct values on the vertices of a nonempty polytope without triangular two-faces, both extreme faces have codimension at most $m - 1$ (and coincide when $m = 1$), with sharp attainment on $[0, 1]^d$.
  - **Section 5.3 Half-Width Gap** (`FewLevelIllumination.Paper.theorem_5_3_half_width_gap`): At an unpaired facet of a four-level $d$-polytope ($d \ge 3$) without triangular two-faces whose proper faces satisfy Hadwiger's bound with parallelotope equality, four vertex levels $0 < a < b < 1$ with $b \ge 1/2$ force $I(K) < 2^d$.
  - **Theorem 1.3** (`FewLevelIllumination.Paper.theorem_1_3`): Every three-level $d$-polytope ($d \ge 2$) other than a parallelotope satisfies $I(K) \le 3 \cdot 2^{d-2} + T_K / 2$, strictly when $T_K > 0$ and sharply when $T_K = 0$.
  - **Corollary 1.5, triangle-budget branch** (`FewLevelIllumination.Paper.corollary_1_5_budget`): Every three-level $d$-polytope ($d \ge 2$) with $T_K \le 2^{d-1}$ satisfies $I(K) \le 2^d$, with equality precisely for parallelotopes.
  - **Theorem 1.6** (`FewLevelIllumination.Paper.theorem_1_6`): Four-way equivalence classifying positive-dimensional three-level vertex-generated polytopes as affine products $[0, 1]^a \times H^b \times \prod Z_{k_\ell}$, together with the converse that every such product is a three-level polytope.
  - **Theorem 1.7** (`FewLevelIllumination.Paper.theorem_1_7`): Exact maximum antipodal cardinality and illumination number $2^a 3^b \prod \binom{k_\ell}{\lfloor k_\ell / 2 \rfloor}$ of every vertex-generated three-level product, the bound $3 \cdot 2^{d-2}$ off parallelotopes, and its exact equality characterization.
  - **Theorem 1.8** (`FewLevelIllumination.Paper.theorem_1_8`): Cartesian splitting theorem and illumination bounds ($I(K) \le 2^d$ with parallelotope equality, and $I(K) \le 3 \cdot 2^{d-2}$ otherwise) for three-level polytopes whose two-faces on two parallel lines are parallelograms.
  - **Theorem 1.9** (`FewLevelIllumination.Paper.theorem_1_9`): For a full-dimensional three-level $d$-polytope $K$ ($d \ge 1$) and $Y = Q \sqcup P$ with $Q \subseteq \partial K$ independent and $P \subseteq V(K)$ transitively orientable, every Borel probability measure $\mu$ with $\mu(\operatorname{int} K) = 1$ satisfies $m(Y) \le V_\mu(Y)$, the volume ratio satisfies $m(Y) \le |K + Y|/|K| \le 2^d$, and $m(Y) = 2^d$ iff $K$ is a parallelotope and $V(K) \subseteq Y$.
  - **Theorem 1.10** (`FewLevelIllumination.Paper.theorem_1_10`): Bijective pairing of open orthants of any two dual bases in $\mathbb{R}^d$ ($d \ge 1$) respecting opposites, and simultaneous illumination of any two full-dimensional parallelotopes by $2^d$ opposite-paired directions.
  - **Theorem 1.11** (`FewLevelIllumination.Paper.theorem_1_11`): Exact restricted maxima $\max I(P_1, \dots, P_m) = \sum N_i$ and $\max I(Q, P_1, \dots, P_m) = 2^d + \sum N_i - (d + 1)$ for $d \ge 3$, $m \ge 1$, and $d + 1 \le N_i \le 3 \cdot 2^{d-2}$, attained simultaneously by a common family.
  - **Theorem 1.12** (`FewLevelIllumination.Paper.theorem_1_12`): Three-section illumination theorem for a $(p + 1)$-dimensional convex body $K$ ($p \ge 1$) with all extreme points in $B \cup M \cup C$ (where $M$ is the full intermediate parallel section at height $h \in (0, 1)$), universal orthant illumination on $B$ and $M$, and $I(C) \le 2^{\dim C}$ with equality only for parallelotopes, giving $I(K) \le 2^{p+1}$ with parallelotope equality.
  - **Corollary 3.5** (`FewLevelIllumination.Paper.corollary_3_5`): For every linear coordinate basis of the direction space of a planar convex body times $[0, 1]^k$, there exists a choice of one direction per open orthant illuminating the product.
  - **Proposition 3.6** (`FewLevelIllumination.Paper.proposition_3_6`): Three-level $d$-polytopes ($d \ge 1$) without triangular two-faces satisfy $I(K) \le 2^d$, with equality precisely for parallelotopes.
  - **Corollary 5.1** (`FewLevelIllumination.Paper.corollary_5_1`): Cone contact height bound over exposed faces of the depth-1 quotient section.

- **Conditional results (2 declarations, taking one typed published theorem as an explicit hypothesis; zero custom axioms):**
  - **Theorem 1.4** (`FewLevelIllumination.Paper.theorem_1_4`): Every three-level $3$-polytope other than a parallelotope has $I(K) \le 7$, given the published hypothesis `TenPointIllumination3D`.
  - **Corollary 1.5** (`FewLevelIllumination.Paper.corollary_1_5`): Combined statement ($T_K \le 2^{d-1}$ or $d = 3$), using `TenPointIllumination3D` only in the $d = 3$ branch.

## External Assumptions

- **Zero custom Lean axioms.**
- **Zero unproved own steps.**
- **One published external input (passed as a typed hypothesis `TenPointIllumination3D` in `FewLevelIllumination/Defs.lean`):**
  - `TenPointIllumination3D`: Every set of at most $10$ boundary points of a $3$-dimensional convex body other than a parallelotope can be illuminated by at most $7$ directions (D. Goel, *Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates Three Vertices*, Zenodo, December 28, 2026, https://doi.org/10.5281/zenodo.25705722, Corollary 1.4; cited as `[6, Corollary 1.4]` in version 1). This external input is not proved in this repository; it is passed as an explicit typed hypothesis solely in `theorem_1_4` and the $d = 3$ branch of `corollary_1_5`.

See `WHAT_TO_READ.md` for a detailed proof guide, module map, and discussion of definitions and checks.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.37.1` in `lean-toolchain` is fetched automatically). From this `lean/` directory run:

```bash
bash scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

## License

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0; see [LICENSE](../LICENSE).
