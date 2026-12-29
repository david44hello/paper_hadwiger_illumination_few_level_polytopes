-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.Defs
public import FewLevelIllumination.FourLevelMain
public import FewLevelIllumination.ThreeLevelDim3
public import FewLevelIllumination.TransitiveOrder
public import FewLevelIllumination.SimMaxima
public import FewLevelIllumination.Sections

/-!
# Formal Statements of All Main Results

Theorem numbers match version 1 of the manuscript
`hadwiger_illumination_few_level_polytopes_v1.pdf` (Zenodo 25725045, December 28, 2026).
-/

@[expose] public section

namespace FewLevelIllumination.Paper

/-- **Theorem 1.1 (`\label{thm:four-level}`):** Every four-level `d`-polytope (`d ≥ 1`) with no
triangular two-face satisfies `I(K) ≤ 2^d`, with equality precisely for parallelotopes. -/
theorem theorem_1_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  theorem_1_1_proof hPoly hd h4 hNoTri

/-- **Theorem 1.2 (`\label{thm:height}`):** On a nonempty polytope `K` without triangular
two-faces, if an affine function `f` takes exactly `m` distinct values on the vertices of `K`,
then each of its two extreme faces has codimension at most `m - 1`, and the two extreme faces
coincide when `m = 1`. -/
theorem theorem_1_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (f : E →ᵃ[ℝ] ℝ) {m : ℕ}
    (hm : (f '' {v | IsVertex K v}).ncard = m) :
    affineDim K - affineDim (minFace K f) ≤ m - 1 ∧
      affineDim K - affineDim (maxFace K f) ≤ m - 1 ∧
      (m = 1 → minFace K f = maxFace K f) :=
  theorem_1_2_proof hPoly hKne hNoTri f hm

/-- **Sharpness of Theorem 1.2 (Section 1 & Abstract):** For every `d` and `r ≤ d`, the explicit
sum `coordSum d r` of `r` coordinates on `[0, 1]^d` takes `r + 1` vertex values and attains
codimension `r` at both extreme faces. -/
theorem theorem_1_2_sharp {d r : ℕ} (hr : r ≤ d) :
    HasNoTriangularTwoFace (unitCube d) ∧
      (coordSum d r '' {v | IsVertex (unitCube d) v}).ncard = r + 1 ∧
      affineDim (unitCube d) - affineDim (minFace (unitCube d) (coordSum d r)) = r ∧
      affineDim (unitCube d) - affineDim (maxFace (unitCube d) (coordSum d r)) = r :=
  theorem_1_2_sharp_proof hr

/-- **Section 5.3 Half-Width Gap (Abstract & Eq. (5.1)):** In a four-level `d`-polytope (`d ≥ 3`)
without triangular two-faces whose proper positive-dimensional faces satisfy Hadwiger's bound with
parallelotope equality, an unpaired facet whose normalized slack takes four vertex values
`0 < a < b < 1` with `1 / 2 ≤ b` forces `I(K) < 2^d` (so any putative non-parallelotope needing
`2^d` lights has `b < 1 / 2` at every unpaired facet). -/
theorem theorem_5_3_half_width_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hPoly : IsPolytope K) (hd : 3 ≤ affineDim K)
    (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K)
    (hIH : ∀ F, IsExposedFace K F → F ≠ K → 1 ≤ affineDim F →
      illuminationNumber F ≤ 2 ^ (affineDim F) ∧
        (illuminationNumber F = 2 ^ (affineDim F) ↔ IsParallelotope F))
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {x ∈ K | t x = 0})
    (hC_unpaired : ¬ IsFacet K {x ∈ K | t x = 1})
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hvals : ∀ v, IsVertex K v → t v = 0 ∨ t v = a ∨ t v = b ∨ t v = 1)
    (hva : ∃ v, IsVertex K v ∧ t v = a) (hvb : ∃ v, IsVertex K v ∧ t v = b)
    (hge : (1 : ℝ) / 2 ≤ b) :
    illuminationNumber K < 2 ^ (affineDim K) :=
  half_width_gap_unpaired hPoly hd h4 hNoTri hIH t ht hB hC_unpaired ha0 hab hb1 hvals hva hvb hge

/-- **Theorem 1.3 (`\label{thm:budget}`):** For every three-level `d`-polytope `K` (`d ≥ 2`)
other than a parallelotope, `I(K) ≤ 3 · 2^{d-2} + T_K / 2`, strictly whenever `T_K > 0`, and
sharply at `T_K = 0`. -/
theorem theorem_1_3 :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {K : Set E}, IsPolytope K → 2 ≤ affineDim K → IsThreeLevel K → ¬ IsParallelotope K →
      ((illuminationNumber K : ℝ) ≤
          3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2) ∧
        (0 < triangularTwoFaceCount K →
          (illuminationNumber K : ℝ) <
            3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2)) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ K : Set (Fin d → ℝ),
      IsPolytope K ∧ affineDim K = d ∧ IsThreeLevel K ∧ ¬ IsParallelotope K ∧
      triangularTwoFaceCount K = 0 ∧ illuminationNumber K = 3 * 2 ^ (d - 2)) :=
  theorem_1_3_proof

/-- **Theorem 1.4 (`\label{thm:three}`):** Every three-level polytope of dimension `3` other than
a parallelotope can be illuminated by at most `7` directions (given published input
`[6, Corollary 1.4]`, stated explicitly as `TenPointIllumination3D`). -/
theorem theorem_1_4 (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : affineDim K = 3)
    (h3 : IsThreeLevel K) (hNotPar : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 7 :=
  theorem_1_4_proof hD hPoly hd h3 hNotPar

/-- **Corollary 1.5, unconditional triangle-budget branch (`\label{cor:budget-hadwiger}`):**
For every three-level `d`-polytope `K` (`d ≥ 2`) with `T_K ≤ 2^{d-1}`, `I(K) ≤ 2^d` with equality
precisely for parallelotopes (zero external inputs). -/
theorem corollary_1_5_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hT : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1)) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  corollary_1_5_budget_proof hPoly hd h3 hT

/-- **Corollary 1.5 (`\label{cor:budget-hadwiger}`):** For every three-level `d`-polytope `K`
(`d ≥ 2`) with either `T_K ≤ 2^{d-1}` or `d = 3`, `I(K) ≤ 2^d` with equality precisely for
parallelotopes; conditional on published input `[6, Corollary 1.4]` (`TenPointIllumination3D`)
for the `d = 3` branch. -/
theorem corollary_1_5 (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hcase : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1) ∨ affineDim K = 3) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  corollary_1_5_proof hD hPoly hd h3 hcase

/-- **Theorem 1.6 (`\label{thm:classification}`):** Classification of positive-dimensional
three-level vertex-generated polytopes, plus the fact that every product
`[0, 1]^a × H^b × ∏_ℓ Z_{k_ℓ}` (`a + b + r ≥ 1`, `k_ℓ ≥ 3`) is a three-level polytope. -/
theorem theorem_1_6 :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {K : Set E}, IsPolytope K → 1 ≤ affineDim K → IsThreeLevel K →
      List.TFAE
        [ IsVertexGenerated K,
          ∀ F, IsTwoFace K F → IsVertexGenerated F,
          ∀ F, IsTwoFace K F →
            IsAffineEquivSet F (unitCube 2) ∨
            IsAffineEquivSet F pentagonH ∨
            IsAffineEquivSet F (diagCubeQuotient 3),
          ∃ (a b : ℕ) (ks : List ℕ),
            1 ≤ a + b + ks.length ∧ (∀ k ∈ ks, 3 ≤ k) ∧
            IsAffineEquivSet K (vgProduct a b ks) ]) ∧
    (∀ (a b : ℕ) (ks : List ℕ), 1 ≤ a + b + ks.length → (∀ k ∈ ks, 3 ≤ k) →
      IsPolytope (vgProduct a b ks) ∧ IsThreeLevel (vgProduct a b ks)) :=
  theorem_1_6_proof

/-- **Theorem 1.7 (`\label{thm:count}`):** Exact maximum pairwise antipodal cardinality and
illumination number of every vertex-generated three-level product `K ≃_aff [0, 1]^a × H^b × ∏ Z_{k_ℓ}`,
together with the `3 · 2^{d-2}` bound and exact equality characterization off parallelotopes. -/
theorem theorem_1_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℕ} {ks : List ℕ} (hne : 1 ≤ a + b + ks.length) (hks : ∀ k ∈ ks, 3 ≤ k)
    {K : Set E} (hK : IsAffineEquivSet K (vgProduct a b ks)) :
    affineDim K = a + 2 * b + (ks.map (fun k => k - 1)).sum ∧
      maxAntipodalCard K = illuminationNumber K ∧
      illuminationNumber K =
        2 ^ a * 3 ^ b * (ks.map (fun k => Nat.choose k (k / 2))).prod ∧
      (¬ IsParallelotope K →
        illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2) ∧
          (illuminationNumber K = 3 * 2 ^ (affineDim K - 2) ↔
            (b = 1 ∧ ks = []) ∨ (b = 0 ∧ (ks = [3] ∨ ks = [4])))) :=
  theorem_1_7_proof hne hks hK

/-- **Theorem 1.8 (`\label{thm:strong}`):** If `K` is a three-level `d`-polytope (`d ≥ 1`) in
which every two-face whose vertices lie on two parallel lines is a parallelogram, then `K` is
affinely a product of segments, three-level polygons, and `Z_k` (`k ≥ 3`), every noncentrally
symmetric two-face splits off as a Cartesian factor, `I(K) ≤ 2^d` with equality iff `K` is a
parallelotope, and `I(K) ≤ 3 · 2^{d-2}` otherwise. -/
theorem theorem_1_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F) :
    IsAffineProductOf IsThreeLevelFactor K ∧
      (∀ F, IsTwoFace K F → ¬ IsCentrallySymmetric F →
        ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
          IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F)) ∧
      (illuminationNumber K ≤ 2 ^ (affineDim K) ∧
        (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K)) ∧
      (¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2)) :=
  theorem_1_8_proof hPoly hd h3 hPara

/-- **Theorem 1.9 (`\label{thm:light}`):** For a full-dimensional three-level `d`-polytope `K`
(`d ≥ 1`) and `Y = Q ⊔ P` with `Q ⊆ ∂K` independent in the compatibility graph and `P ⊆ V(K)`
transitively orientable:
(1) `m(Y) ≤ V_μ(Y)` for every interior Borel probability measure `μ`;
(2) `m(Y) ≤ |K + Y| / |K| ≤ 2^d`;
(3) `m(Y) = 2^d` iff `K` is a parallelotope and `V(K) ⊆ Y`;
(4) in particular, if `V(K) = Q ⊔ P` admits such a decomposition, then `I(K) ≤ 2^d` with equality
iff `K` is a parallelotope. -/
theorem theorem_1_9 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hPoly : IsPolytope K) (hdim : affineDim K = d) (h3 : IsThreeLevel K)
    {Q P : Finset (Fin d → ℝ)} (hdisj : Disjoint Q P)
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hPsub : (P : Set (Fin d → ℝ)) ⊆ {v | IsVertex K v})
    (hQind : IsIndependentCompat K Q)
    (hPtrans : HasTransitiveOrientationCompat K P) :
    let Y := Q ∪ P
    (∀ μ : MeasureTheory.Measure (Fin d → ℝ),
      MeasureTheory.IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ measureUnionMass μ Y) ∧
    ((minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ volumeRatio K Y ∧
      volumeRatio K Y ≤ (2 : ℝ) ^ d) ∧
    (minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d ↔
      IsParallelotope K ∧ {v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ))) ∧
    ({v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ)) →
      illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K)) :=
  theorem_1_9_proof hd hPoly hdim h3 hdisj hQsub hPsub hQind hPtrans

/-- **Theorem 1.10 (`\label{thm:bases}`):** In dimension `d ≥ 1`, the open orthants of any two
linear coordinate systems pair bijectively with nonempty intersections respecting opposites.
In particular, any two full-dimensional parallelotopes in `ℝ^d` are simultaneously illuminated
by `2^d` directions occurring in opposite pairs. -/
theorem theorem_1_10 {d : ℕ} (hd : 1 ≤ d) :
    (∀ A B : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ)),
      ∃ e : (Fin d → Bool) ≃ (Fin d → Bool),
        (∀ s, (openOrthant A s ∩ openOrthant B (e s)).Nonempty) ∧
        (∀ s, e (negSign s) = negSign (e s))) ∧
    (∀ K₁ K₂ : Set (Fin d → ℝ),
      IsParallelotope K₁ → affineDim K₁ = d →
      IsParallelotope K₂ → affineDim K₂ = d →
      ∃ V : Finset (Fin d → ℝ),
        V.card = 2 ^ d ∧ (∀ v ∈ V, -v ∈ V) ∧
        Illuminates K₁ (V : Set (Fin d → ℝ)) ∧
        Illuminates K₂ (V : Set (Fin d → ℝ))) :=
  theorem_1_10_proof hd

/-- **Theorem 1.11 (`\label{thm:maxima}`):** For `d ≥ 3`, `m ≥ 1`, and prescribed vertex counts
`d + 1 ≤ N_i ≤ 3 · 2^{d-2}`, over full-dimensional `d`-polytopes `P_i` with `N_i` vertices and
a full-dimensional `d`-parallelotope `Q`:
`max I(P_1, ..., P_m) = ∑ N_i` and `max I(Q, P_1, ..., P_m) = 2^d + ∑ N_i - (d + 1)`,
with the same `P_1, ..., P_m` attaining both maxima for a suitable parallelotope `Q`. -/
theorem theorem_1_11 {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → ℕ) (hN : ∀ i, d + 1 ≤ N i ∧ N i ≤ 3 * 2 ^ (d - 2)) :
    (∀ P : Fin m → Set (Fin d → ℝ),
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) →
      simIlluminationNumber P ≤ ∑ i : Fin m, N i) ∧
    (∀ (Q : Set (Fin d → ℝ)) (P : Fin m → Set (Fin d → ℝ)),
      IsParallelotope Q → affineDim Q = d →
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) →
      simIlluminationNumber (Fin.cons Q P) ≤ 2 ^ d + (∑ i : Fin m, N i) - (d + 1)) ∧
    (∃ (P : Fin m → Set (Fin d → ℝ)) (Q : Set (Fin d → ℝ)),
      IsParallelotope Q ∧ affineDim Q = d ∧
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) ∧
      simIlluminationNumber P = ∑ i : Fin m, N i ∧
      simIlluminationNumber (Fin.cons Q P) = 2 ^ d + (∑ i : Fin m, N i) - (d + 1)) :=
  theorem_1_11_proof hd hm N hN

/-- **Theorem 1.12 (`\label{thm:sections}`):** Three-section illumination theorem: if a
`(p + 1)`-dimensional convex body `K` (`p ≥ 1`) has facet `B = {φ = 0}`, opposite supporting face
`C = {φ = 1}`, and intermediate parallel section `M = {φ = h}` (`0 < h < 1`), with all extreme
points of `K` lying in `B ∪ M ∪ C`, universal orthant illumination on `B` and `M`, and
`I(C) ≤ 2^{dim C}` with equality only for parallelotopes, then `I(K) ≤ 2^{p+1}` with equality
precisely for parallelotopes. -/
theorem theorem_1_12 {p : ℕ} (hp : 1 ≤ p) {K : Set (Fin (p + 1) → ℝ)}
    (hK : IsConvexBody K) (hdim : affineDim K = p + 1)
    (φ : (Fin (p + 1) → ℝ) →ᵃ[ℝ] ℝ) (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hBdim : affineDim {x ∈ K | φ x = 0} = p)
    (hext : Set.extremePoints ℝ K ⊆
      {x ∈ K | φ x = 0} ∪ {x ∈ K | φ x = h} ∪ {x ∈ K | φ x = 1})
    (hBorth : HasUniversalOrthantIllum {x ∈ K | φ x = 0})
    (hMorth : HasUniversalOrthantIllum {x ∈ K | φ x = h})
    (hC : illuminationNumber {x ∈ K | φ x = 1} ≤ 2 ^ (affineDim {x ∈ K | φ x = 1}) ∧
      (illuminationNumber {x ∈ K | φ x = 1} = 2 ^ (affineDim {x ∈ K | φ x = 1}) →
        IsParallelotope {x ∈ K | φ x = 1})) :
    illuminationNumber K ≤ 2 ^ (p + 1) ∧
      (illuminationNumber K = 2 ^ (p + 1) ↔ IsParallelotope K) :=
  theorem_1_12_proof hp hK hdim φ hφ hh0 hh1 hBdim hext hBorth hMorth hC

/-- **Corollary 3.5 (`\label{cor:plane}`):** A planar convex body times `k` unit segments can be
illuminated by one light in each open orthant of any given linear coordinates on its direction
space. -/
theorem corollary_3_5 {k : ℕ} {P : Set (Fin 2 → ℝ)}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    (A : Module.Basis (Fin (affineDim (P ×ˢ unitCube k))) ℝ
      (Module.Dual ℝ (vectorSpan ℝ (P ×ˢ unitCube k)))) :
    ∃ f : (Fin (affineDim (P ×ˢ unitCube k)) → Bool) → ((Fin 2 → ℝ) × (Fin k → ℝ)),
      (∀ s, f s ∈ openOrthantSub A s) ∧
      Illuminates (P ×ˢ unitCube k) (Set.range f) :=
  corollary_3_5_proof hP hPdim A

/-- **Proposition 3.6 (`\label{prop:three-level-tf}`):** Every three-level polytope `K` of
dimension `d ≥ 1` with no triangular two-face satisfies `I(K) ≤ 2^d`, with equality precisely
for parallelotopes. -/
theorem proposition_3_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  proposition_3_6_proof hPoly hd h3 hNoTri

/-- **Corollary 5.1 (`\label{cor:contact}`):** On a nonempty polytope `K` without triangular
two-faces and a nonnegative affine function `z` vanishing on `C = minFace K z` whose first
positive vertex value is normalized to `1` (`∃ v ∈ V(K), z v = 1` and
`∀ v ∈ V(K), 0 < z v → 1 ≤ z v`), every exposed face `L` of the depth-1 section `R` under the
shifted affine quotient projection `π(x) = W.mkQ (x - p₀)` lifts to an exposed face `F` of `K`
with at least `affineDim L + 2` distinct vertex values of `z`. -/
theorem corollary_5_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (z : E →ᵃ[ℝ] ℝ)
    (hz0 : ∀ x ∈ K, 0 ≤ z x)
    {p₀ : E} (hp₀ : p₀ ∈ minFace K z)
    (hC0 : ∀ x ∈ minFace K z, z x = 0)
    (hmin1 : (∃ v, IsVertex K v ∧ z v = 1) ∧ ∀ v, IsVertex K v → 0 < z v → 1 ≤ z v) :
    let W := vectorSpan ℝ (minFace K z)
    letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
    let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
    let R : Set (E ⧸ W) := {q | ∃ x ∈ K, z x = 1 ∧ π x = q}
    ∀ L : Set (E ⧸ W), IsExposedFace R L →
      let F : Set E := {x ∈ K | (z x = 0 ∧ x ∈ minFace K z) ∨
        (0 < z x ∧ ∃ q ∈ L, π x = z x • q)}
      IsExposedFace K F ∧ affineDim L + 2 ≤ (z '' {v | IsVertex F v}).ncard :=
  corollary_5_1_proof hPoly hKne hNoTri z hz0 hp₀ hC0 hmin1

end FewLevelIllumination.Paper
