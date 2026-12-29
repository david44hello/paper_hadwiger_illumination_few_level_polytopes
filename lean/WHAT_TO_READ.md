# Proof Guide (`WHAT_TO_READ.md`)

Theorem numbers refer to version 1 of *Four-Level Polytopes Without Triangular Two-Faces and All Three-Level 3D Polytopes Satisfy Hadwiger's (1957) Illumination Conjecture*.

## Note on Library Comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Where Definitions and Statements Live

- **`FewLevelIllumination/Defs.lean`**: Single library file containing every definition referenced by the top-level theorem statements (relative-hull affine dimension `affineDim`, illumination `IlluminatesBy`, `IlluminatesSet`, `Illuminates`, `minLights`, `illuminationNumber`, `simIlluminationNumber`, polytopes, vertices, exposed faces, edges, facets, two-faces, triangles, $k$-level polytopes `IsKLevel`/`IsThreeLevel`/`IsFourLevel`, parallelotopes `IsParallelotope`, affine equivalence and products, vertex generation `IsVertexGenerated`, `pentagonH`, `diagCubeQuotient`, `vgProduct`, antipodality, compatibility, transitive orientations, volume ratio and interior probability measure domination, open orthants, universal orthant illumination, and the typed published hypothesis `TenPointIllumination3D`).
- **`FewLevelIllumination/DefsWitness.lean`**: Compiled non-vacuity witnesses confirming that the core definitions match standard geometric objects on explicit examples (unit cubes, the pentagon $H$, and diagonal cube quotients $Z_k$).
- **`FewLevelIllumination/Paper/Statements.lean`**: All 18 top-level formalized declarations matching `CLAIM_MAP.tsv`.
- **`PrintAxioms.lean`**: Checks types and prints kernel axiom dependencies for all 18 declarations.

## Module Architecture

1. **Foundations and Polytope Representation:**
   - `FewLevelIllumination/Basic.lean`: Core convexity, relative interior/frontier, affine invariance, antipodality lower bounds, and unit cube illumination.
   - `FewLevelIllumination/PolytopeFacets.lean`: V-polytope to H-representation via normalized direction heights, finiteness of facets, and linear dependence along codimension-1 faces.
   - `FewLevelIllumination/PrelimBasic.lean` & `FewLevelIllumination/PrelimFirst.lean`: Planar non-parallelogram 3-light illumination (`lemma_2_1`), face-cover lifting (`lemma_2_2`), and first-layer transfer (`lemma_2_5_part1`).
2. **Simultaneous Illumination and Orthant Matching (Section 3):**
   - `FewLevelIllumination/OrthantBases.lean`: Proves **Theorem 1.10** (open-orthant bijection respecting opposites by induction on dimension and $2^d$ simultaneous lights for two parallelotopes) and **Corollary 3.5** (for every coordinate basis of the direction space of a planar convex body times $[0, 1]^k$, there exists a choice of one direction per open orthant illuminating the product).
   - `FewLevelIllumination/Sections.lean`: Proves **Theorem 1.12** (three-section illumination for convex bodies whose extreme points lie in $B \cup M \cup C$) and **Proposition 3.6** (three-level triangle-free polytopes).
   - `FewLevelIllumination/SimMaxima.lean`: Proves **Theorem 1.11** (restricted Martini–Soltan simultaneous illumination maxima with a common attaining family).
3. **Vertex-Generated Polytopes, Factor Splitting, and Transitive Orientations (Section 4):**
   - `FewLevelIllumination/FactorSplitting.lean`: Proves **Theorem 1.8** (Cartesian splitting of noncentrally symmetric two-faces and zonotope block decomposition into segments and $Z_k$).
   - `FewLevelIllumination/VertexGenerated.lean`: Classifies vertex-generated three-level polygons (without measure theory, via direct affine normalization and vertex-reflection geometry) and proves **Theorem 1.6** and **Theorem 1.7** (via explicit symmetric-chain decompositions for $Z_k$).
   - `FewLevelIllumination/TransitiveOrder.lean`: Proves **Theorem 1.9** via direct Borel earliest-active selection (giving $m(Y) \le V_\mu(Y)$ for every Borel probability $\mu$ with $\mu(\operatorname{int} K) = 1$, $m(Y) \le |K + Y|/|K| \le 2^d$, and $m(Y) = 2^d$ iff $K$ is a parallelotope and $V(K) \subseteq Y$).
4. **Four-Level Polytopes Without Triangular Two-Faces (Section 5):**
   - `FewLevelIllumination/FourLevelHeight.lean`: Proves **Theorem 1.2** (extreme-face codimension bound $m - 1$ for polytopes without triangular two-faces), **Theorem 1.2 sharpness**, and **Corollary 5.1** (cone contact height bound).
   - `FewLevelIllumination/FourLevelMain.lean`: Proves **Section 5.3 half-width gap** (`theorem_5_3_half_width_gap`) and **Theorem 1.1** (Hadwiger's conjecture with parallelotope equality for all four-level polytopes without triangular two-faces).
5. **Three-Level Polytopes with Triangular Two-Faces and Dimension Three (Section 6):**
   - `FewLevelIllumination/ThreeLevelBudgetBase.lean`, `FewLevelIllumination/ThreeLevelBudgetBox.lean`, and `FewLevelIllumination/ThreeLevelBudget.lean`: Proves Lemma 6.1 (vertex and horizontal-edge triangle charges) and **Theorem 1.3** ($I(K) \le 3 \cdot 2^{d-2} + T_K / 2$, strict for $T_K > 0$, sharp at $T_K = 0$ via $Z_3 \times [0, 1]^{d-2}$).
   - `FewLevelIllumination/ThreeLevelDim3.lean`: Proves the unconditional $3$-dimensional grid obstruction ($|V(K)| \le 10$ when $I(K) \ge 8$; this is a library lemma, not one of the 18 compared declarations) and deduces **Theorem 1.4** (given `TenPointIllumination3D`), **Corollary 1.5 (triangle-budget branch, unconditional)**, and **Corollary 1.5** (combined).

## External Input and Axiom Discipline

- No custom Lean `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, or `extern` declaration appears anywhere in the proof library.
- The sole external mathematical input is the published result cited as `[6, Corollary 1.4]` in version 1, stated as the explicit typed hypothesis `TenPointIllumination3D` in `FewLevelIllumination/Defs.lean`. It is used only in `theorem_1_4` and the $d = 3$ branch of `corollary_1_5`. All other 16 declarations in `Paper/Statements.lean` are completely unconditional.
- All proofs import Mathlib `v4.37.1` (convexity, Hahn–Banach separation, finite-dimensional linear/affine algebra, Hall's marriage theorem, and Lebesgue/Borel measure theory).

## Checks

- **Lean 4 kernel (`v4.37.1`)**: Compiles all modules and checks kernel axioms for all 18 declarations in `CLAIM_MAP.tsv` via `bash scripts/check.sh`.
- **Independent checkers**: Checked with `nanoda` (an independent Rust kernel checker) and `Comparator` (which verifies that the proved library declarations match the stated challenge types).
