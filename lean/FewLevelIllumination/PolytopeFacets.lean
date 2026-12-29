-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polytope Facet Representation, Direction Heights, and Max-Determinant Coordinates

Provides the coordinate-free polytope machinery needed for Theorems 1.1 and 1.4:
1. Every exposed face of a V-polytope `K = convexHull ℝ S` is `convexHull ℝ (S ∩ F)`,
   so `{F | IsFacet K F}` and `facetDirections K` are finite.
2. Every facet direction `W ∈ facetDirections K` admits a normalized direction height
   `IsDirectionHeight K W h`, and every direction height takes values `0` or `1` on every
   facet in its parallel class.
3. **V-polytope ⇒ Facet H-representation:** `K` equals the intersection of the `[0, 1]`-slabs
   of any complete family of direction heights inside `affineSpan ℝ K`.
4. **Max-determinant height coordinates:** linear parts of direction heights span the dual of
   `vectorSpan ℝ K`, so a determinant-maximizing `d`-tuple `σ` has `det ≠ 0`, defines an affine
   coordinate isomorphism `Ψ : (Fin d → ℝ) →ᵃ[ℝ] affineSpan ℝ K`, and satisfies the `1 × 1` and
   `2 × 2` minor bounds (1) of Section 2 (`|a_i| ≤ 1`, `|b_i| ≤ 1`, `|a_i b_j - a_j b_i| ≤ 1`).
5. **Simple vertices:** at a simple vertex `v`, its `d` incident facet functionals have linearly
   independent linear parts on `vectorSpan ℝ K`, giving affine coordinates `[0, 1]^d` when every
   facet has a parallel mate.
-/

@[expose] public section

namespace FewLevelIllumination

section ExposedFacesAndFiniteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every exposed face of a V-polytope `K = convexHull ℝ S` is the convex hull of `S ∩ F`. -/
theorem exposedFace_eq_convexHull_filter {S : Finset E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : ∀ x ∈ convexHull ℝ (S : Set E), 0 ≤ φ x) :
    {x ∈ convexHull ℝ (S : Set E) | φ x = 0} =
      convexHull ℝ ((S.filter (fun s => φ s = 0) : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hxK, hx0⟩
    rw [convexHull_eq] at hxK
    rcases hxK with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
    have hsum_zero : ∑ i ∈ t, w i * φ (z i) = 0 := by
      have hφ_eq : ∀ u : E, φ u = φ 0 + φ.linear u := fun u => by
        have := φ.map_vadd 0 u
        simp only [vadd_eq_add, add_zero] at this
        linarith
      have hcm_eq : φ (t.centerMass w z) = ∑ i ∈ t, w i * φ (z i) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hφ_eq, map_sum]
        have h1 : ∑ i ∈ t, w i * φ (z i) = ∑ i ∈ t, (w i * φ 0 + w i * φ.linear (z i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hφ_eq (z i), mul_add]
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [← hcm_eq, hx0]
    have hnonneg : ∀ i ∈ t, 0 ≤ w i * φ (z i) := fun i hi =>
      mul_nonneg (hw0 i hi) (hφ (z i) (subset_convexHull ℝ (S : Set E) (hzS i hi)))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    let t' := t.filter (fun i => w i ≠ 0)
    have hsum1 : ∑ i ∈ t', w i = 1 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not t (fun i => w i ≠ 0) w
      have hzero : ∑ i ∈ t.filter (fun i => ¬w i ≠ 0), w i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2; push Not at this; exact this
      linarith
    have hcm : t.centerMass w z = t'.centerMass w z := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hsum1]
      have hsplit := Finset.sum_filter_add_sum_filter_not t (fun i => w i ≠ 0) (fun i => w i • z i)
      have hzero : ∑ i ∈ t.filter (fun i => ¬w i ≠ 0), w i • z i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2; push Not at this; simp [this]
      rw [hzero, add_zero] at hsplit
      exact hsplit.symm
    rw [hcm, convexHull_eq]
    refine ⟨ι, t', w, z, fun i hi => hw0 i (Finset.mem_of_mem_filter i hi), hsum1, ?_, rfl⟩
    intro i hi
    have hit := Finset.mem_of_mem_filter i hi
    have hwi_ne : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hmul0 := hall i hit
    have hφ0 : φ (z i) = 0 := (mul_eq_zero.mp hmul0).resolve_left hwi_ne
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hzS i hit), hφ0⟩)
  · intro hx
    have hsub : ((S.filter (fun s => φ s = 0) : Finset E) : Set E) ⊆
        {y ∈ convexHull ℝ (S : Set E) | φ y = 0} := by
      intro s hs
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsS, hs0⟩
      exact ⟨subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr hsS), hs0⟩
    have hconv : Convex ℝ {y ∈ convexHull ℝ (S : Set E) | φ y = 0} := by
      intro a ha b hb u v hu hv huv
      refine ⟨(convex_convexHull ℝ (S : Set E)) ha.1 hb.1 hu hv huv, ?_⟩
      have := AffineMap.apply_lineMap φ a b v
      -- Wait: u • a + v • b = lineMap a b v when u + v = 1!
      have heq : u • a + v • b = AffineMap.lineMap a b v := by
        rw [AffineMap.lineMap_apply_module]
        have hu' : u = 1 - v := by linarith
        rw [hu']
      rw [heq, this, ha.2, hb.2, AffineMap.lineMap_apply_module]
      ring
    exact convexHull_min hsub hconv hx

/-- Every polytope has finitely many facets. -/
theorem finite_facets {K : Set E} (hPoly : IsPolytope K) :
    {F : Set E | IsFacet K F}.Finite := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  have hsub : {F : Set E | IsFacet (convexHull ℝ (S : Set E)) F} ⊆
      (fun T : Finset E => convexHull ℝ (T : Set E)) '' (S.powerset : Set (Finset E)) := by
    intro F hF
    rcases hF.2.2.2.1 with ⟨φ, hφ, rfl⟩
    refine ⟨S.filter (fun s => φ s = 0), Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
    exact (exposedFace_eq_convexHull_filter hφ).symm
  exact (S.powerset.finite_toSet.image _).subset hsub

/-- Every polytope has finitely many facet directions. -/
theorem finite_facetDirections {K : Set E} (hPoly : IsPolytope K) :
    (facetDirections K).Finite := by
  have hEq : facetDirections K = (fun F => vectorSpan ℝ F) '' {F | IsFacet K F} := by
    ext W; simp [facetDirections]
  rw [hEq]
  exact (finite_facets hPoly).image _

/-- Every facet of a polytope is itself a polytope. -/
theorem IsFacet.isPolytope {K F : Set E} (hPoly : IsPolytope K) (hF : IsFacet K F) :
    IsPolytope F := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  rcases hF.2.2.2.1 with ⟨φ, hφ, rfl⟩
  exact ⟨S.filter (fun s => φ s = 0), exposedFace_eq_convexHull_filter hφ⟩

end ExposedFacesAndFiniteness

section DirectionHeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any two linear functionals on `vectorSpan ℝ K` that vanish on a codimension-1 subspace `W`
are scalar multiples of each other on `vectorSpan ℝ K`. -/
theorem linear_eq_smul_of_codim_one {K : Set E} {W : Submodule ℝ E}
    (hWle : W ≤ vectorSpan ℝ K) (hWdim : Module.finrank ℝ W + 1 = affineDim K)
    {ℓ₁ ℓ₂ : E →ₗ[ℝ] ℝ} (h1W : ∀ v ∈ W, ℓ₁ v = 0) (h2W : ∀ v ∈ W, ℓ₂ v = 0)
    (h1ne : ∃ v ∈ vectorSpan ℝ K, ℓ₁ v ≠ 0) :
    ∃ α : ℝ, ∀ v ∈ vectorSpan ℝ K, ℓ₂ v = α * ℓ₁ v := by
  obtain ⟨v₀, hv₀K, hv₀ne⟩ := h1ne
  refine ⟨ℓ₂ v₀ / ℓ₁ v₀, fun v hvK => ?_⟩
  -- W ⊔ ℝ•v₀ ≤ vectorSpan ℝ K and has strictly larger finrank than W, so equals vectorSpan ℝ K!
  have hv₀_notW : v₀ ∉ W := fun h => hv₀ne (h1W v₀ h)
  have hsup : W ⊔ Submodule.span ℝ {v₀} = vectorSpan ℝ K := by
    have hle : (W ⊔ Submodule.span ℝ {v₀} : Submodule ℝ E) ≤ vectorSpan ℝ K :=
      sup_le hWle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀K))
    have hlt : W < (W ⊔ Submodule.span ℝ {v₀} : Submodule ℝ E) :=
      lt_of_le_of_ne le_sup_left fun hEq =>
        hv₀_notW (hEq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀))
    have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {v₀} : Submodule ℝ E) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hfin_le : Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {v₀} : Submodule ℝ E) ≤ affineDim K :=
      Submodule.finrank_mono hle
    have hfin_eq : Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {v₀} : Submodule ℝ E) = affineDim K := by
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [← hsup] at hvK
  rcases Submodule.mem_sup.mp hvK with ⟨w, hwW, u, hu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨t, rfl⟩
  simp only [map_add, map_smul, smul_eq_mul, h1W w hwW, h2W w hwW, zero_add]
  field_simp [hv₀ne]

/-- An affine functional constant on a nonempty set `F` has linear part vanishing on `vectorSpan ℝ F`. -/
theorem affineMap_linear_eq_zero_of_const_on {F : Set E} {φ : E →ᵃ[ℝ] ℝ} {c : ℝ}
    (hφ : ∀ x ∈ F, φ x = c) :
    ∀ v ∈ vectorSpan ℝ F, φ.linear v = 0 := by
  intro v hv
  have hsub : vectorSpan ℝ F ≤ LinearMap.ker φ.linear := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    have h1 := φ.map_vadd y (x - y)
    simp only [vadd_eq_add, sub_add_cancel] at h1
    rw [hφ x hx, hφ y hy] at h1
    rw [vsub_eq_sub]
    linarith
  exact hsub hv

/-- Conversely, if `φ.linear` vanishes on `vectorSpan ℝ F`, then `φ` is constant on `F`. -/
theorem affineMap_const_on_of_linear_eq_zero {F : Set E} (hne : F.Nonempty) {φ : E →ᵃ[ℝ] ℝ}
    (h0 : ∀ v ∈ vectorSpan ℝ F, φ.linear v = 0) :
    ∃ c : ℝ, ∀ x ∈ F, φ x = c := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨φ p, fun x hx => ?_⟩
  have hv : x - p ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hp
  have h1 := φ.map_vadd p (x - p)
  simp only [vadd_eq_add, sub_add_cancel] at h1
  rw [h1, h0 (x - p) hv, zero_add]

/-- Every facet direction `W ∈ facetDirections K` of a polytope admits a normalized direction
height `IsDirectionHeight K W h`. -/
theorem exists_directionHeight {K : Set E} (hPoly : IsPolytope K) {W : Submodule ℝ E}
    (hW : W ∈ facetDirections K) :
    ∃ h : E →ᵃ[ℝ] ℝ, IsDirectionHeight K W h := by
  rcases hW with ⟨F, hF, rfl⟩
  rcases hF.2.2.2.1 with ⟨φ, hφ_nn, hF_eq⟩
  have hKne : K.Nonempty := hF.2.1.mono hF.1
  have hcomp : IsCompact (φ '' K) := hPoly.isCompact.image φ.continuous_of_finiteDimensional
  have hconv : Convex ℝ (φ '' K) := hPoly.convex.affine_image φ
  obtain ⟨x_max, hx_maxK, hmax⟩ := hPoly.isCompact.exists_isMaxOn hKne
    φ.continuous_of_finiteDimensional.continuousOn
  have hMpos : 0 < φ x_max := by
    have hex : ∃ y ∈ K, y ∉ F := by
      by_contra hall
      push Not at hall
      exact hF.2.2.1 (Set.Subset.antisymm hF.1 hall)
    obtain ⟨y, hyK, hyF⟩ := hex
    have hy_ne : φ y ≠ 0 := fun h0 => hyF (hF_eq ▸ ⟨hyK, h0⟩)
    exact lt_of_lt_of_le (lt_of_le_of_ne (hφ_nn y hyK) (Ne.symm hy_ne)) (hmax hyK)
  let h : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x => (φ x_max)⁻¹ * φ x
      linear := (φ x_max)⁻¹ • φ.linear
      map_vadd' := fun x v => by
        have := φ.map_vadd x v
        simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul] at this ⊢
        rw [this]; ring }
  have hrange : h '' K = Set.Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨x, hxK, rfl⟩
      simp only [h, AffineMap.coe_mk, Set.mem_Icc]
      refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hφ_nn x hxK), ?_⟩
      have hle : φ x ≤ φ x_max := hmax hxK
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact hle
    · rintro ⟨ht0, ht1⟩
      obtain ⟨x₀, hx₀F⟩ := hF.2.1
      have hx₀K : x₀ ∈ K := hF.1 hx₀F
      have hφx₀ : φ x₀ = 0 := (hF_eq ▸ hx₀F).2
      refine ⟨(1 - t) • x₀ + t • x_max,
        hPoly.convex hx₀K hx_maxK (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
      have hline : (1 - t) • x₀ + t • x_max = AffineMap.lineMap x₀ x_max t := by
        rw [AffineMap.lineMap_apply_module]
      rw [hline, AffineMap.apply_lineMap]
      simp only [h, AffineMap.coe_mk, AffineMap.lineMap_apply_module, hφx₀,
        mul_zero, smul_zero, zero_add, inv_mul_cancel₀ (ne_of_gt hMpos), smul_eq_mul, mul_one]
  refine ⟨h, hrange, fun F' hF' hdir => ?_⟩
  have h0F : ∀ v ∈ vectorSpan ℝ F, h.linear v = 0 := by
    intro v hv
    have hφ0 := affineMap_linear_eq_zero_of_const_on (c := 0) (fun x hx => (hF_eq ▸ hx).2) v hv
    simp [h, hφ0]
  exact affineMap_const_on_of_linear_eq_zero hF'.2.1 (hdir ▸ h0F)

/-- For any facet `F` with defining functional `φ` and any direction height `h` for `vectorSpan ℝ F`,
every `x ∈ affineSpan ℝ K` with `h x ∈ [0, 1]` satisfies `0 ≤ φ x`. -/
theorem nonneg_defining_of_directionHeight {K F : Set E} (hF : IsFacet K F)
    {φ h : E →ᵃ[ℝ] ℝ} (hφ_nn : ∀ x ∈ K, 0 ≤ φ x) (hF_eq : F = {x ∈ K | φ x = 0})
    (hh : IsDirectionHeight K (vectorSpan ℝ F) h) :
    ∀ x ∈ affineSpan ℝ K, h x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ φ x := by
  obtain ⟨x₀, hx₀F⟩ := hF.2.1
  have hx₀K : x₀ ∈ K := hF.1 hx₀F
  have hφx₀ : φ x₀ = 0 := (hF_eq ▸ hx₀F).2
  have hφ_ne : ∃ v ∈ vectorSpan ℝ K, φ.linear v ≠ 0 := by
    have hex : ∃ y ∈ K, y ∉ F := by
      by_contra hall; push Not at hall
      exact hF.2.2.1 (Set.Subset.antisymm hF.1 hall)
    obtain ⟨y, hyK, hyF⟩ := hex
    refine ⟨y - x₀, vsub_mem_vectorSpan ℝ hyK hx₀K, ?_⟩
    have h1 := φ.map_vadd x₀ (y - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at h1
    intro h0
    rw [h0, zero_add, hφx₀] at h1
    exact hyF (hF_eq ▸ ⟨hyK, h1⟩)
  have hφW : ∀ v ∈ vectorSpan ℝ F, φ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) (fun x hx => (hF_eq ▸ hx).2)
  obtain ⟨c, hc⟩ := hh.2 F hF rfl
  have hhW : ∀ v ∈ vectorSpan ℝ F, h.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on hc
  obtain ⟨α, hα⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hF.1) hF.2.2.2.2 hφW hhW hφ_ne
  have hα_ne : α ≠ 0 := by
    intro hα0
    -- Then h is constant on K, contradicting h '' K = [0, 1]!
    have hconst : ∀ y ∈ K, h y = c := by
      intro y hyK
      have hv : y - x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hyK hx₀K
      have h1 := h.map_vadd x₀ (y - x₀)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      rw [h1, hα _ hv, hα0, zero_mul, zero_add, hc x₀ hx₀F]
    have h0 : (0 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨zero_le_one, le_rfl⟩
    rcases h0 with ⟨y₀, hy₀, hhy₀⟩
    rcases h1 with ⟨y₁, hy₁, hhy₁⟩
    linarith [hconst y₀ hy₀, hconst y₁ hy₁]
  -- On every y ∈ affineSpan ℝ K: h y - c = α * φ y
  have hrel : ∀ y ∈ affineSpan ℝ K, h y - c = α * φ y := by
    intro y hy
    have hv : y - x₀ ∈ vectorSpan ℝ K :=
      sub_mem_vectorSpan_of_mem_affineSpan hy (subset_affineSpan ℝ K hx₀K)
    have h1 := h.map_vadd x₀ (y - x₀)
    have h2 := φ.map_vadd x₀ (y - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at h1 h2
    rw [h1, hc x₀ hx₀F, add_sub_cancel_right, hα _ hv, h2, hφx₀, add_zero]
  -- Since h '' K = [0, 1] and φ ≥ 0 on K:
  -- if α > 0, c must be 0 (minimum of h on K); if α < 0, c must be 1 (maximum of h on K)!
  intro x hx_span hxIcc
  rcases lt_or_gt_of_ne hα_ne with hαneg | hαpos
  · have hc1 : c = 1 := by
      have h1 : (1 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨zero_le_one, le_rfl⟩
      rcases h1 with ⟨y₁, hy₁K, hhy₁⟩
      have hle : h y₁ ≤ c := by
        have := hrel y₁ (subset_affineSpan ℝ K hy₁K)
        have hnn := hφ_nn y₁ hy₁K
        nlinarith
      have hge : c ≤ 1 := by
        have hc_mem : c ∈ h '' K := ⟨x₀, hx₀K, hc x₀ hx₀F⟩
        rw [hh.1] at hc_mem
        exact hc_mem.2
      linarith
    have := hrel x hx_span
    rw [hc1] at this
    nlinarith [hxIcc.2]
  · have hc0 : c = 0 := by
      have h0 : (0 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨le_rfl, zero_le_one⟩
      rcases h0 with ⟨y₀, hy₀K, hhy₀⟩
      have hge : c ≤ h y₀ := by
        have := hrel y₀ (subset_affineSpan ℝ K hy₀K)
        have hnn := hφ_nn y₀ hy₀K
        nlinarith
      have hle : 0 ≤ c := by
        have hc_mem : c ∈ h '' K := ⟨x₀, hx₀K, hc x₀ hx₀F⟩
        rw [hh.1] at hc_mem
        exact hc_mem.1
      linarith
    have := hrel x hx_span
    rw [hc0, sub_zero] at this
    nlinarith [hxIcc.1]

end DirectionHeights

section FacetHRepresentation

/-- A finite family of proper affine subspaces of `Fin d → ℝ` cannot cover a nonempty open set. -/
theorem exists_mem_open_not_mem_finset_affineSubspace {d : ℕ}
    {U : Set (Fin d → ℝ)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (ℬ : Finset (AffineSubspace ℝ (Fin d → ℝ))) (hproper : ∀ A ∈ ℬ, A ≠ ⊤) :
    ∃ p ∈ U, ∀ A ∈ ℬ, p ∉ A := by
  classical
  induction ℬ using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨p, hp⟩ := hUne
    exact ⟨p, hp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert A ℬ hAnot ih =>
    have hproper' : ∀ B ∈ ℬ, B ≠ ⊤ := fun B hB => hproper B (Finset.mem_insert_of_mem hB)
    have hA_ne_top : A ≠ ⊤ := hproper A (Finset.mem_insert_self A ℬ)
    -- U' = U \ ⋃_{B ∈ ℬ} B is open; actually even simpler: U \ (A : Set _) is open and nonempty!
    have hAclosed : IsClosed (A : Set (Fin d → ℝ)) := A.isClosed_of_finiteDimensional
    have hU'open : IsOpen (U \ (A : Set (Fin d → ℝ))) := hUopen.sdiff hAclosed
    have hU'ne : (U \ (A : Set (Fin d → ℝ))).Nonempty := by
      obtain ⟨p, hpU⟩ := hUne
      by_cases hpA : p ∈ A
      · have hex : ∃ q : Fin d → ℝ, q ∉ A := by
          by_contra hall; push Not at hall
          exact hA_ne_top (eq_top_iff.mpr fun q _ => hall q)
        obtain ⟨q, hqA⟩ := hex
        have hopen_t : IsOpen {t : ℝ | p + t • (q - p) ∈ U} :=
          hUopen.preimage (continuous_const.add (continuous_id.smul continuous_const))
        rw [Metric.isOpen_iff] at hopen_t
        obtain ⟨δ, hδpos, hball⟩ := hopen_t 0 (by simpa using hpU)
        have htU : p + (δ / 2) • (q - p) ∈ U :=
          hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith))
        refine ⟨p + (δ / 2) • (q - p), htU, fun htA => hqA ?_⟩
        have hdir : (δ / 2) • (q - p) ∈ A.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction htA hpA
        have hqp : q - p ∈ A.direction := by
          have := A.direction.smul_mem (δ / 2)⁻¹ hdir
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt (half_pos hδpos)), one_smul] at this
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hqp hpA
      · exact ⟨p, hpU, hpA⟩
    obtain ⟨p, ⟨hpU, hpA⟩, hpB⟩ := ih hU'open hU'ne hproper'
    refine ⟨p, hpU, fun B hB => ?_⟩
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hpA
    · exact hpB B hB'

/-- Full-dimensional V-polytope separation by a facet: if `K = convexHull ℝ S ⊆ (Fin d → ℝ)`
has `affineDim K = d ≥ 1` and `y ∉ K`, then some facet `F` of `K` has a defining functional
`φ ≥ 0` on `K` with `φ y < 0`. -/
theorem exists_facet_separating_fullDim {d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin d → ℝ)}
    (hdim : affineDim (convexHull ℝ (S : Set (Fin d → ℝ))) = d)
    {y : Fin d → ℝ} (hy : y ∉ convexHull ℝ (S : Set (Fin d → ℝ))) :
    ∃ (F : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ),
      IsFacet (convexHull ℝ (S : Set (Fin d → ℝ))) F ∧
      (∀ x ∈ convexHull ℝ (S : Set (Fin d → ℝ)), 0 ≤ φ x) ∧
      F = {x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) | φ x = 0} ∧
      φ y < 0 := by
  classical
  let K := convexHull ℝ (S : Set (Fin d → ℝ))
  have hPoly : IsPolytope K := ⟨S, rfl⟩
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim (by rw [hdim]; exact hd)
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  have hvec_top : vectorSpan ℝ K = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
  have hspan_top : affineSpan ℝ K = ⊤ := by
    obtain ⟨p, hp⟩ := hKne
    rw [eq_top_iff]
    intro x _
    have hx : x - p ∈ vectorSpan ℝ K := hvec_top.symm ▸ Submodule.mem_top
    simpa using add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hp) hx
  have hint_eq : intrinsicInterior ℝ K = interior K := intrinsicInterior_eq_interior_of_top hspan_top
  have hint_ne : (interior K).Nonempty := hint_eq ▸ hbody.intrinsicInterior_nonempty
  -- Finite family of proper affine subspaces affineSpan ℝ (insert y T) for T ⊆ S with dim T + 1 < d
  let badSets : Finset (Finset (Fin d → ℝ)) :=
    S.powerset.filter (fun T => affineDim (T : Set (Fin d → ℝ)) + 1 < d)
  let ℬ : Finset (AffineSubspace ℝ (Fin d → ℝ)) :=
    Finset.image (fun T : Finset (Fin d → ℝ) => affineSpan ℝ (insert y (T : Set (Fin d → ℝ)))) badSets
  have hproper : ∀ A ∈ ℬ, A ≠ ⊤ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨T, hTbad, rfl⟩
    have hTlt : affineDim (T : Set (Fin d → ℝ)) + 1 < d := (Finset.mem_filter.mp hTbad).2
    intro htop
    have hdir_top : vectorSpan ℝ (insert y (T : Set (Fin d → ℝ))) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hfin_ins : Module.finrank ℝ (vectorSpan ℝ (insert y (T : Set (Fin d → ℝ)))) = d := by
      rw [hdir_top, finrank_top, Module.finrank_fin_fun]
    -- Inserting one point increases finrank of vectorSpan by at most 1!
    have hle1 : Module.finrank ℝ (vectorSpan ℝ (insert y (T : Set (Fin d → ℝ)))) ≤
        affineDim (T : Set (Fin d → ℝ)) + 1 := by
      by_cases hTne : (T : Set (Fin d → ℝ)).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hTne
        have hsub : vectorSpan ℝ (insert y (T : Set (Fin d → ℝ))) ≤
            vectorSpan ℝ (T : Set (Fin d → ℝ)) ⊔ Submodule.span ℝ {y - t₀} := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          simp only [SetLike.mem_coe]
          have hmem : ∀ z ∈ insert y (T : Set (Fin d → ℝ)),
              z - t₀ ∈ vectorSpan ℝ (T : Set (Fin d → ℝ)) ⊔ Submodule.span ℝ {y - t₀} := by
            intro z hz
            rcases Set.mem_insert_iff.mp hz with rfl | hzT
            · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
            · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hzT ht₀)
          have hsub_eq : a - b = (a - t₀) - (b - t₀) := by abel
          rw [vsub_eq_sub, hsub_eq]
          exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
        have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
          (vectorSpan ℝ (T : Set (Fin d → ℝ))) (Submodule.span ℝ {y - t₀})
        have hspan1 : Module.finrank ℝ (Submodule.span ℝ {y - t₀}) ≤ 1 := by
          by_cases h0 : y - t₀ = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]
            exact Nat.zero_le 1
          · rw [finrank_span_singleton h0]
        have hmono : Module.finrank ℝ (vectorSpan ℝ (insert y (T : Set (Fin d → ℝ)))) ≤
            Module.finrank ℝ ↥(vectorSpan ℝ (T : Set (Fin d → ℝ)) ⊔ Submodule.span ℝ {y - t₀} :
              Submodule ℝ (Fin d → ℝ)) := Submodule.finrank_mono hsub
        change Module.finrank ℝ (vectorSpan ℝ (insert y (T : Set (Fin d → ℝ)))) ≤
          Module.finrank ℝ (vectorSpan ℝ (T : Set (Fin d → ℝ))) + 1
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hTne
        have hins : insert y (T : Set (Fin d → ℝ)) = {y} := by rw [hTne]; ext; simp
        rw [hins, vectorSpan_singleton, finrank_bot]
        omega
    omega
  obtain ⟨p, hpInt, hpAvoid⟩ := exists_mem_open_not_mem_finset_affineSubspace isOpen_interior hint_ne ℬ hproper
  -- Walk along segment [p, y] to boundary point z
  let I : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • p + t • y ∈ K}
  have hIne : I.Nonempty := ⟨0, le_rfl, zero_le_one, by simpa using interior_subset hpInt⟩
  have hIbdd : BddAbove I := ⟨1, fun _ ht => ht.2.1⟩
  let t₀ := sSup I
  have ht₀_mem : t₀ ∈ I := by
    have hIcl : IsClosed I :=
      isClosed_Ici.inter (isClosed_Iic.inter (hbody.isClosed.preimage
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))))
    exact hIcl.csSup_mem hIne hIbdd
  have ht₀_pos : 0 < t₀ := by
    have hopen_t : IsOpen {t : ℝ | (1 - t) • p + t • y ∈ interior K} :=
      isOpen_interior.preimage (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    rw [Metric.isOpen_iff] at hopen_t
    obtain ⟨δ, hδpos, hball⟩ := hopen_t 0 (by simpa using hpInt)
    let t₁ := min (δ / 2) (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hδpos) (by norm_num)
    have ht₁_mem : t₁ ∈ I := ⟨le_of_lt ht₁_pos, le_trans (min_le_right _ _) (by norm_num),
      interior_subset (hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))))⟩
    exact lt_of_lt_of_le ht₁_pos (le_csSup hIbdd ht₁_mem)
  have ht₀_lt1 : t₀ < 1 := by
    rcases eq_or_lt_of_le ht₀_mem.2.1 with h1 | hlt
    · exfalso; have := ht₀_mem.2.2; rw [h1] at this; simp at this; exact hy this
    · exact hlt
  let z := (1 - t₀) • p + t₀ • y
  have hzK : z ∈ K := ht₀_mem.2.2
  have hz_not_int : z ∉ interior K := by
    intro hzint
    have hopen_t : IsOpen {t : ℝ | (1 - t) • p + t • y ∈ interior K} :=
      isOpen_interior.preimage (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    rw [Metric.isOpen_iff] at hopen_t
    obtain ⟨δ, hδpos, hball⟩ := hopen_t t₀ hzint
    let t₁ := min (t₀ + δ / 2) 1
    have ht₁_gt : t₀ < t₁ := lt_min (by linarith) ht₀_lt1
    have ht₁_dist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_left (t₀ + δ / 2) 1]
    have ht₁_mem : t₁ ∈ I := ⟨by linarith, min_le_right _ _, interior_subset (hball ht₁_dist)⟩
    linarith [le_csSup hIbdd ht₁_mem]
  -- Apply geometric Hahn-Banach to separate z from open convex interior K!
  obtain ⟨ℓ, hℓ_lt⟩ := geometric_hahn_banach_point_open hbody.1.interior isOpen_interior hz_not_int
  -- hℓ_lt : ∀ u ∈ interior K, ℓ z < ℓ u
  let φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => ℓ u - ℓ z
      linear := ℓ.toLinearMap
      map_vadd' := fun u v => by simp [vadd_eq_add]; ring }
  have hφ_int_pos : ∀ u ∈ interior K, 0 < φ u := fun u hu => sub_pos.mpr (hℓ_lt u hu)
  have hφ_nn : ∀ u ∈ K, 0 ≤ φ u := by
    intro u hu
    -- Every u ∈ K is a limit of (1 - 1/(n+1))•u + (1/(n+1))•p ∈ interior K!
    by_contra hneg
    push Not at hneg
    have hcont : Continuous (fun ε : ℝ => φ ((1 - ε) • u + ε • p)) :=
      φ.continuous_of_finiteDimensional.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hopen_ε : IsOpen {ε : ℝ | φ ((1 - ε) • u + ε • p) < 0} :=
      isOpen_Iio.preimage hcont
    rw [Metric.isOpen_iff] at hopen_ε
    obtain ⟨δ, hδpos, hball⟩ := hopen_ε 0 (by simpa using hneg)
    let ε := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (half_pos hδpos) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hmem_int : (1 - ε) • u + ε • p ∈ interior K := by
      have hseg : (1 - ε) • u + ε • p ∈ openSegment ℝ p u :=
        ⟨ε, 1 - ε, hε0, sub_pos.mpr hε1, by ring, add_comm _ _⟩
      rw [← hint_eq]
      exact hbody.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        (hint_eq.symm ▸ hpInt) (subset_intrinsicClosure hu) hseg
    have hpos := hφ_int_pos _ hmem_int
    have hlt0 : φ ((1 - ε) • u + ε • p) < 0 :=
      hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    linarith
  let F := {u ∈ K | φ u = 0}
  let T := S.filter (fun s => φ s = 0)
  have hF_hull : F = convexHull ℝ (T : Set (Fin d → ℝ)) := exposedFace_eq_convexHull_filter hφ_nn
  have hzF : z ∈ F := ⟨hzK, sub_self _⟩
  have hz_spanT : z ∈ affineSpan ℝ (T : Set (Fin d → ℝ)) := by
    have : z ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := hF_hull ▸ hzF
    exact convexHull_min (subset_affineSpan ℝ (T : Set (Fin d → ℝ))) (affineSpan ℝ _).convex this
  -- Since z = (1 - t₀)•p + t₀•y with 0 < t₀ < 1, p ∈ affineSpan ℝ (insert y T)!
  have hp_in_ins : p ∈ affineSpan ℝ (insert y (T : Set (Fin d → ℝ))) := by
    have hz_ins : z ∈ affineSpan ℝ (insert y (T : Set (Fin d → ℝ))) :=
      affineSpan_mono ℝ (Set.subset_insert y _) hz_spanT
    have hy_ins : y ∈ affineSpan ℝ (insert y (T : Set (Fin d → ℝ))) :=
      subset_affineSpan ℝ _ (Set.mem_insert y _)
    have hzy : z - y ∈ vectorSpan ℝ (insert y (T : Set (Fin d → ℝ))) :=
      sub_mem_vectorSpan_of_mem_affineSpan hz_ins hy_ins
    have hpy : p - y = (1 - t₀)⁻¹ • (z - y) := by
      have h1 : z - y = (1 - t₀) • (p - y) := by
        dsimp only [z]; module
      rw [h1, smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr ht₀_lt1)), one_smul]
    have hpy_mem : p - y ∈ vectorSpan ℝ (insert y (T : Set (Fin d → ℝ))) := by
      rw [hpy]; exact (vectorSpan ℝ _).smul_mem _ hzy
    simpa using add_mem_affineSpan_of_mem_vectorSpan hy_ins hpy_mem
  have hT_ge : d ≤ affineDim (T : Set (Fin d → ℝ)) + 1 := by
    by_contra hlt
    push Not at hlt
    have hTbad : T ∈ badSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hlt⟩
    exact hpAvoid _ (Finset.mem_image.mpr ⟨T, hTbad, rfl⟩) hp_in_ins
  have hT_le : affineDim (T : Set (Fin d → ℝ)) + 1 ≤ d := by
    -- vectorSpan ℝ T ≤ LinearMap.ker ℓ.toLinearMap, which is proper since ℓ p > ℓ z!
    have hker_le : vectorSpan ℝ (T : Set (Fin d → ℝ)) ≤ LinearMap.ker ℓ.toLinearMap := by
      have hconst : ∀ s ∈ (T : Set (Fin d → ℝ)), φ s = 0 := fun s hs =>
        (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      intro v hv
      exact affineMap_linear_eq_zero_of_const_on hconst v hv
    have hker_ne_top : LinearMap.ker ℓ.toLinearMap ≠ ⊤ := by
      intro htop
      have h1 : ℓ (p - z) = 0 := by
        change ℓ.toLinearMap (p - z) = 0
        rw [← LinearMap.mem_ker, htop]; exact Submodule.mem_top
      rw [map_sub] at h1
      linarith [hℓ_lt p hpInt]
    have hker_lt : Module.finrank ℝ (LinearMap.ker ℓ.toLinearMap) < d := by
      have hlt := Submodule.finrank_lt hker_ne_top
      rwa [Module.finrank_fin_fun] at hlt
    have hle := Submodule.finrank_mono hker_le
    change affineDim (T : Set (Fin d → ℝ)) ≤ _ at hle
    omega
  have hF_dim : affineDim F + 1 = affineDim K := by
    have hvec_eq : vectorSpan ℝ F = vectorSpan ℝ (T : Set (Fin d → ℝ)) := by
      rw [← direction_affineSpan, hF_hull, affineSpan_convexHull, direction_affineSpan]
    rw [hdim, affineDim, hvec_eq]
    change affineDim (T : Set (Fin d → ℝ)) + 1 = d
    omega
  have hF_ne_K : F ≠ K := fun hEq => by
    have hpF : p ∈ F := hEq ▸ interior_subset hpInt
    linarith [hφ_int_pos p hpInt, hpF.2]
  have hφy_neg : φ y < 0 := by
    have hφz : φ z = 0 := sub_self _
    have hφp : 0 < φ p := hφ_int_pos p hpInt
    have hlin : φ z = (1 - t₀) * φ p + t₀ * φ y := by
      have hline : z = AffineMap.lineMap p y t₀ := by
        dsimp only [z]; rw [AffineMap.lineMap_apply_module]
      rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      ring
    nlinarith
  exact ⟨F, φ, ⟨fun _ hx => hx.1, ⟨z, hzF⟩, hF_ne_K, ⟨φ, hφ_nn, rfl⟩, hF_dim⟩, hφ_nn, rfl, hφy_neg⟩

/-- **V-polytope ⇒ Facet H-representation:** for any polytope `K` of dimension `d ≥ 1`,
if `h : Fin k → (E →ᵃ[ℝ] ℝ)` supplies a direction height for every facet direction of `K`,
then `K = {x ∈ affineSpan ℝ K | ∀ j, h j x ∈ Set.Icc 0 1}`. -/
theorem polytope_eq_inter_directionHeights
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {k : ℕ} (W : Fin k → Submodule ℝ E) (hW_range : facetDirections K ⊆ Set.range W)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j)) :
    K = {x ∈ affineSpan ℝ K | ∀ j : Fin k, h j x ∈ Set.Icc (0 : ℝ) 1} := by
  ext x
  constructor
  · intro hx
    refine ⟨subset_affineSpan ℝ K hx, fun j => ?_⟩
    rw [← (hh j).1]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨hx_span, hx_slabs⟩
    by_contra hxK
    -- Build an injective affine map e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E onto affineSpan ℝ K
    obtain ⟨p₀, hp₀K⟩ := nonempty_of_one_le_affineDim hd
    have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp₀K
    let B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K) :=
      Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ K) rfl
    let L : (Fin (affineDim K) → ℝ) ≃ₗ[ℝ] vectorSpan ℝ K := B.equivFun.symm
    let e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E :=
      { toFun := fun u => p₀ + (L u : E)
        linear := (Submodule.subtype _).comp L.toLinearMap
        map_vadd' := fun u v => by
          simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_toLinearMap, map_add, Submodule.coe_add]
          abel }
    have he_inj : Function.Injective e := by
      intro u₁ u₂ hEq
      have h1 : (L u₁ : E) = (L u₂ : E) := add_left_cancel hEq
      exact L.injective (Subtype.ext h1)
    have he_range : Set.range e = (affineSpan ℝ K : Set E) := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact add_mem_affineSpan_of_mem_vectorSpan hp₀_span (L u).2
      · intro hz
        refine ⟨L.symm ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hz hp₀_span⟩, ?_⟩
        simp [e]
    -- Pull K = convexHull ℝ S back along e to K₀ = convexHull ℝ S₀ ⊆ (Fin d → ℝ)
    rcases hPoly with ⟨S, hK_eq⟩
    classical
    let pre : E → (Fin (affineDim K) → ℝ) := fun z =>
      if hz : z ∈ affineSpan ℝ K then
        L.symm ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hz hp₀_span⟩
      else 0
    have he_pre : ∀ z ∈ affineSpan ℝ K, e (pre z) = z := by
      intro z hz
      simp [pre, hz, e]
    let S₀ : Finset (Fin (affineDim K) → ℝ) := S.image pre
    have he_S₀ : e '' (S₀ : Set (Fin (affineDim K) → ℝ)) = (S : Set E) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨s, hs, rfl⟩
        have hs_span : s ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hs)
        rw [he_pre s hs_span]
        exact Finset.mem_coe.mpr hs
      · intro hz
        have hz_span : z ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hz)
        exact ⟨pre z, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩),
          he_pre z hz_span⟩
    let K₀ := convexHull ℝ (S₀ : Set (Fin (affineDim K) → ℝ))
    have he_K₀ : e '' K₀ = K := by
      have h1 : e '' K₀ = convexHull ℝ (e '' (S₀ : Set (Fin (affineDim K) → ℝ))) :=
        AffineMap.image_convexHull e _
      rw [h1, he_S₀, ← hK_eq]
    have he_memK : ∀ u ∈ K₀, e u ∈ K := fun u hu => he_K₀.subset ⟨u, hu, rfl⟩
    have hK₀_dim : affineDim K₀ = affineDim K := by
      have := affineDim_image_of_injOn e he_inj.injOn (K := K₀)
      rw [he_K₀] at this
      exact this.symm
    let y₀ := pre x
    have hy₀_not : y₀ ∉ K₀ := fun hmem => hxK (by rw [← he_K₀, ← he_pre x hx_span]; exact ⟨y₀, hmem, rfl⟩)
    obtain ⟨F₀, φ₀, hF₀, hφ₀_nn, hF₀_eq, hφ₀_neg⟩ :=
      exists_facet_separating_fullDim hd hK₀_dim hy₀_not
    let F := e '' F₀
    let ψ₀ : vectorSpan ℝ K →ₗ[ℝ] ℝ := φ₀.linear.comp L.symm.toLinearMap
    obtain ⟨ψ, hψ_ext⟩ := ψ₀.exists_extend
    let φ : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z => φ₀ 0 + ψ (z - p₀)
        linear := ψ
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, add_sub_assoc, map_add]
          ring }
    have hφ_comp : ∀ u : Fin (affineDim K) → ℝ, φ (e u) = φ₀ u := by
      intro u
      simp only [φ, AffineMap.coe_mk, e, add_sub_cancel_left]
      have h1 := LinearMap.congr_fun hψ_ext (L u)
      have h2 : ψ (L u : E) = φ₀.linear u := by simpa [ψ₀] using h1
      rw [h2]
      have h3 := φ₀.map_vadd 0 u
      simp only [vadd_eq_add, add_zero] at h3
      linarith
    have hφ_nn_K : ∀ z ∈ K, 0 ≤ φ z := by
      intro z hz
      rw [← he_K₀] at hz
      rcases hz with ⟨u, hu, rfl⟩
      rw [hφ_comp u]
      exact hφ₀_nn u hu
    have hF_eq_K : F = {z ∈ K | φ z = 0} := by
      ext z
      constructor
      · rintro ⟨u, huF₀, rfl⟩
        have huK₀ : u ∈ K₀ := hF₀.1 huF₀
        have hu0 : φ₀ u = 0 := (hF₀_eq ▸ huF₀).2
        exact ⟨he_memK u huK₀, by rw [hφ_comp u, hu0]⟩
      · rintro ⟨hzK, hφz0⟩
        rw [← he_K₀] at hzK
        rcases hzK with ⟨u, huK₀, rfl⟩
        rw [hφ_comp u] at hφz0
        exact ⟨u, hF₀_eq ▸ ⟨huK₀, hφz0⟩, rfl⟩
    have hF_isFacet : IsFacet K F := by
      refine ⟨fun z hz => by rcases hz with ⟨u, hu, rfl⟩; exact he_memK u (hF₀.1 hu),
        hF₀.2.1.image e, ?_, ⟨φ, hφ_nn_K, hF_eq_K⟩, ?_⟩
      · intro hEq
        apply hF₀.2.2.1
        ext u
        refine ⟨fun hu => hF₀.1 hu, fun hu => ?_⟩
        have heuF : e u ∈ F := hEq.symm ▸ he_memK u hu
        rcases heuF with ⟨u', hu', heq⟩
        exact he_inj heq ▸ hu'
      · rw [affineDim_image_of_injOn e he_inj.injOn, hF₀.2.2.2.2, hK₀_dim]
    have hWmem : vectorSpan ℝ F ∈ Set.range W := hW_range ⟨F, hF_isFacet, rfl⟩
    rcases hWmem with ⟨j, hjW⟩
    have hh_j : IsDirectionHeight K (vectorSpan ℝ F) (h j) := hjW ▸ hh j
    have hφx_nn : 0 ≤ φ x := nonneg_defining_of_directionHeight hF_isFacet hφ_nn_K hF_eq_K hh_j x hx_span (hx_slabs j)
    have hφx_neg : φ x < 0 := by
      rw [← he_pre x hx_span, hφ_comp]
      exact hφ₀_neg
    linarith

end FacetHRepresentation

end FewLevelIllumination
