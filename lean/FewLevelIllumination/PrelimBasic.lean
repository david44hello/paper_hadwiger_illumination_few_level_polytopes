-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PolytopeFacets
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Section 2 Preliminaries: Polygons, Tilting, Bounding Boxes, Rigidity, and Face Inheritance

Intermediate geometric lemmas for Section 2 used across Sections 3–6 (helper lemmas only; no
top-level compared paper theorems):
- Face inheritance for polytopes, `k`-levelness, and absence of triangular two-faces,
- Full-dimensional bridges (`interior`/`frontier` vs `intrinsicInterior`/`intrinsicFrontier`),
- Compatibility vs translate intersection `(U + x) ∩ (U + y) ≠ ∅` vs antipodality,
- `lemma_2_1` (`\label{lem:poly3}`): every convex polygon other than a parallelogram is illuminated
  by at most 3 directions,
- `lemma_2_2` (`\label{lem:tilt}`): tilting a finite cover of an exposed face while retaining a
  compact served subset,
- `lemma_2_3` (`\label{lem:corner}`): universal orthant illumination uses `2^p - 1` directions
  unless `K` equals its coordinate bounding box (plus Minkowski sum with a box),
- `lemma_2_4` (`\label{lem:rigidity}`): opposite parallelotope facets with pairwise antipodal
  vertices within each facet force `K` to be a parallelotope.
-/

@[expose] public section

namespace FewLevelIllumination

section FaceInheritanceAndBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every exposed face of a polytope is a polytope. -/
theorem IsExposedFace.isPolytope {K F : Set E} (hPoly : IsPolytope K) (hF : IsExposedFace K F) :
    IsPolytope F := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  rcases hF.2.2 with ⟨φ, hφ, rfl⟩
  exact ⟨S.filter (fun s => φ s = 0), exposedFace_eq_convexHull_filter hφ⟩

/-- Every vertex of an exposed face of `K` is a vertex of `K`. -/
theorem IsExposedFace.isVertex_of_isVertex {K F : Set E} (hF : IsExposedFace K F)
    {v : E} (hv : IsVertex F v) : IsVertex K v := by
  rcases hF with ⟨hFK, _, φ, hφ, rfl⟩
  refine ⟨hFK hv.1, fun x hx y hy hseg => ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hφv : φ v = 0 := hv.1.2
  have hlin : φ v = a * φ x + b * φ y := by
    have h1 : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module]
      have ha' : a = 1 - b := by linarith
      rw [ha']
    rw [← hcomb, h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    have ha' : a = 1 - b := by linarith
    rw [ha']; simp only [smul_eq_mul]
  have hφx : φ x = 0 := by
    have h1 : 0 ≤ a * φ x := mul_nonneg (le_of_lt ha) (hφ x hx)
    have h2 : 0 ≤ b * φ y := mul_nonneg (le_of_lt hb) (hφ y hy)
    have h3 : a * φ x = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha)
  have hφy : φ y = 0 := by
    have h1 : 0 ≤ a * φ x := mul_nonneg (le_of_lt ha) (hφ x hx)
    have h2 : 0 ≤ b * φ y := mul_nonneg (le_of_lt hb) (hφ y hy)
    have h3 : b * φ y = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb)
  exact hv.2 ⟨hx, hφx⟩ ⟨hy, hφy⟩ ⟨a, b, ha, hb, hab, hcomb⟩

/-- Every exposed face of an exposed face of a polytope is an exposed face of `K`. -/
theorem IsExposedFace.trans {K F G : Set E} (hPoly : IsPolytope K)
    (hF : IsExposedFace K F) (hG : IsExposedFace F G) : IsExposedFace K G := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  rcases hF with ⟨hFK, _, φ, hφ, rfl⟩
  rcases hG with ⟨hGF, hGne, ψ, hψ, rfl⟩
  let ratio : E → ℝ := fun s => if 0 < φ s then max 0 (-ψ s / φ s) else 0
  let M' : ℝ := 1 + ∑ s ∈ S, ratio s
  have hM'_pos : 0 < M' := by
    have hnn : 0 ≤ ∑ s ∈ S, ratio s := Finset.sum_nonneg fun s _ => by
      dsimp only [ratio]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    linarith
  let χ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x => ψ x + M' * φ x
      linear := ψ.linear + M' • φ.linear
      map_vadd' := fun x v => by
        have h1 := ψ.map_vadd x v
        have h2 := φ.map_vadd x v
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [h1, h2]; ring }
  have hχ_S : ∀ s ∈ S, 0 ≤ χ s ∧ (φ s > 0 → 0 < χ s) := by
    intro s hs
    have hsK : s ∈ convexHull ℝ (S : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hs)
    have hφs : 0 ≤ φ s := hφ s hsK
    rcases eq_or_lt_of_le hφs with h0 | hpos
    · have hsF : s ∈ {x ∈ convexHull ℝ (S : Set E) | φ x = 0} := ⟨hsK, h0.symm⟩
      refine ⟨?_, fun h => absurd h0.symm (ne_of_gt h)⟩
      simp only [χ, AffineMap.coe_mk, ← h0, mul_zero, add_zero]
      exact hψ s hsF
    · have hle : ratio s ≤ ∑ t ∈ S, ratio t :=
        Finset.single_le_sum (fun t _ => by dsimp only [ratio]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]) hs
      have hrat : -ψ s / φ s ≤ ratio s := by
        simp only [ratio, if_pos hpos]; exact le_max_right _ _
      have hM_gt : -ψ s / φ s < M' := by linarith
      have hmul : -ψ s < M' * φ s := (div_lt_iff₀ hpos).mp hM_gt
      have hposχ : 0 < χ s := by simp only [χ, AffineMap.coe_mk]; linarith
      exact ⟨le_of_lt hposχ, fun _ => hposχ⟩
  have hχ_K : ∀ x ∈ convexHull ℝ (S : Set E), 0 ≤ χ x := by
    intro x hx
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
    have hχ_eq : ∀ u : E, χ u = χ 0 + χ.linear u := fun u => by
      have := χ.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; linarith
    have hcm : χ (t.centerMass w z) = ∑ i ∈ t, w i * χ (z i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hχ_eq, map_sum]
      have h1 : ∑ i ∈ t, w i * χ (z i) = ∑ i ∈ t, (w i * χ 0 + w i * χ.linear (z i)) :=
        Finset.sum_congr rfl fun i _ => by rw [hχ_eq (z i), mul_add]
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [hcm]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hχ_S (z i) (Finset.mem_coe.mp (hzS i hi))).1
  refine ⟨fun x hx => hFK (hGF hx), hGne, χ, hχ_K, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxK, hφx⟩, hψx⟩
    exact ⟨hxK, by simp [χ, hφx, hψx]⟩
  · rintro ⟨hxK, hχx⟩
    have hφx0 : φ x = 0 := by
      by_contra hne
      have hφpos : 0 < φ x := lt_of_le_of_ne (hφ x hxK) (Ne.symm hne)
      -- Write x as convex combination of S; some vertex has w_i > 0 and φ(z_i) > 0, so χ(z_i) > 0
      rw [convexHull_eq] at hxK
      rcases hxK with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
      have hφ_eq : ∀ u : E, φ u = φ 0 + φ.linear u := fun u => by
        have := φ.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; linarith
      have hφcm : φ (t.centerMass w z) = ∑ i ∈ t, w i * φ (z i) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hφ_eq, map_sum]
        have h1 : ∑ i ∈ t, w i * φ (z i) = ∑ i ∈ t, (w i * φ 0 + w i * φ.linear (z i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hφ_eq (z i), mul_add]
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      have hχ_eq : ∀ u : E, χ u = χ 0 + χ.linear u := fun u => by
        have := χ.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; linarith
      have hχcm : χ (t.centerMass w z) = ∑ i ∈ t, w i * χ (z i) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hχ_eq, map_sum]
        have h1 : ∑ i ∈ t, w i * χ (z i) = ∑ i ∈ t, (w i * χ 0 + w i * χ.linear (z i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hχ_eq (z i), mul_add]
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      have hex : ∃ i ∈ t, 0 < w i * φ (z i) := by
        by_contra hall; push Not at hall
        have : ∑ i ∈ t, w i * φ (z i) ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨i₀, hi₀t, hi₀pos⟩ := hex
      have hwi₀ : 0 < w i₀ := by
        rcases eq_or_lt_of_le (hw0 i₀ hi₀t) with h0 | hp
        · rw [← h0, zero_mul] at hi₀pos; linarith
        · exact hp
      have hφi₀ : 0 < φ (z i₀) := by
        have hnn := hφ (z i₀) (subset_convexHull ℝ _ (hzS i₀ hi₀t))
        rcases eq_or_lt_of_le hnn with h0 | hp
        · rw [← h0, mul_zero] at hi₀pos; linarith
        · exact hp
      have hχi₀ : 0 < χ (z i₀) := (hχ_S (z i₀) (Finset.mem_coe.mp (hzS i₀ hi₀t))).2 hφi₀
      have hsum_pos : 0 < ∑ i ∈ t, w i * χ (z i) := by
        have hle := Finset.single_le_sum
          (fun i hi => mul_nonneg (hw0 i hi) (hχ_S (z i) (Finset.mem_coe.mp (hzS i hi))).1) hi₀t
        linarith [mul_pos hwi₀ hχi₀]
      linarith
    have hψx0 : ψ x = 0 := by simp only [χ, AffineMap.coe_mk, hφx0, mul_zero, add_zero] at hχx; exact hχx
    exact ⟨⟨hxK, hφx0⟩, hψx0⟩

private lemma exists_facet_separating_of_not_mem_pb {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) {x : E} (hx_span : x ∈ affineSpan ℝ K) (hxK : x ∉ K) :
    ∃ (F : Set E) (φ : E →ᵃ[ℝ] ℝ),
      IsFacet K F ∧ (∀ z ∈ K, 0 ≤ φ z) ∧ F = {z ∈ K | φ z = 0} ∧ φ x < 0 := by
  classical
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
  have he_inj : Function.Injective e := fun u₁ u₂ hEq => L.injective (Subtype.ext (add_left_cancel hEq))
  rcases hPoly with ⟨S, hK_eq⟩
  let pre : E → (Fin (affineDim K) → ℝ) := fun z =>
    if hz : z ∈ affineSpan ℝ K then
      L.symm ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hz hp₀_span⟩
    else 0
  have he_pre : ∀ z ∈ affineSpan ℝ K, e (pre z) = z := fun z hz => by simp [pre, hz, e]
  let S₀ : Finset (Fin (affineDim K) → ℝ) := S.image pre
  have he_S₀ : e '' (S₀ : Set (Fin (affineDim K) → ℝ)) = (S : Set E) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨s, hs, rfl⟩
      rw [he_pre s (subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hs))]
      exact Finset.mem_coe.mpr hs
    · intro hz
      exact ⟨pre z, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩),
        he_pre z (subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hz))⟩
  let K₀ := convexHull ℝ (S₀ : Set (Fin (affineDim K) → ℝ))
  have he_K₀ : e '' K₀ = K := by rw [AffineMap.image_convexHull, he_S₀, ← hK_eq]
  have he_memK : ∀ u ∈ K₀, e u ∈ K := fun u hu => he_K₀.subset ⟨u, hu, rfl⟩
  have hK₀_dim : affineDim K₀ = affineDim K := by
    have := affineDim_image_of_injOn e he_inj.injOn (K := K₀); rw [he_K₀] at this; exact this.symm
  let y₀ := pre x
  have hy₀_not : y₀ ∉ K₀ := fun hmem =>
    hxK (by rw [← he_K₀, ← he_pre x hx_span]; exact ⟨y₀, hmem, rfl⟩)
  obtain ⟨F₀, φ₀, hF₀, hφ₀_nn, hF₀_eq, hφ₀_neg⟩ := exists_facet_separating_fullDim hd hK₀_dim hy₀_not
  let F := e '' F₀
  let ψ₀ : vectorSpan ℝ K →ₗ[ℝ] ℝ := φ₀.linear.comp L.symm.toLinearMap
  obtain ⟨ψ, hψ_ext⟩ := ψ₀.exists_extend
  let φ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z => φ₀ 0 + ψ (z - p₀)
      linear := ψ
      map_vadd' := fun z v => by simp only [vadd_eq_add, add_sub_assoc, map_add]; ring }
  have hφ_comp : ∀ u : Fin (affineDim K) → ℝ, φ (e u) = φ₀ u := fun u => by
    simp only [φ, AffineMap.coe_mk, e, add_sub_cancel_left]
    have h2 : ψ (L u : E) = φ₀.linear u := by simpa [ψ₀] using LinearMap.congr_fun hψ_ext (L u)
    rw [h2]; have h3 := φ₀.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at h3; linarith
  have hφ_nn_K : ∀ z ∈ K, 0 ≤ φ z := fun z hz => by
    rw [← he_K₀] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [hφ_comp u]; exact hφ₀_nn u hu
  have hF_eq_K : F = {z ∈ K | φ z = 0} := by
    ext z; constructor
    · rintro ⟨u, huF₀, rfl⟩
      have hφu0 : φ₀ u = 0 := ((Set.ext_iff.mp hF₀_eq u).mp huF₀).2
      exact ⟨he_memK u (hF₀.1 huF₀), by rw [hφ_comp u, hφu0]⟩
    · rintro ⟨hzK, hφz0⟩
      rw [← he_K₀] at hzK; rcases hzK with ⟨u, huK₀, rfl⟩
      rw [hφ_comp u] at hφz0; exact ⟨u, hF₀_eq ▸ ⟨huK₀, hφz0⟩, rfl⟩
  have hF_isFacet : IsFacet K F := by
    refine ⟨fun z hz => by rcases hz with ⟨u, hu, rfl⟩; exact he_memK u (hF₀.1 hu),
      hF₀.2.1.image e, ?_, ⟨φ, hφ_nn_K, hF_eq_K⟩, ?_⟩
    · intro hEq; apply hF₀.2.2.1; ext u
      refine ⟨fun hu => hF₀.1 hu, fun hu => ?_⟩
      rcases (hEq.symm ▸ he_memK u hu : e u ∈ F) with ⟨u', hu', heq⟩
      exact he_inj heq ▸ hu'
    · rw [affineDim_image_of_injOn e he_inj.injOn, hF₀.2.2.2.2, hK₀_dim]
  exact ⟨F, φ, hF_isFacet, hφ_nn_K, hF_eq_K, by rw [← he_pre x hx_span, hφ_comp]; exact hφ₀_neg⟩

private lemma polytope_eq_inter_facets_pb {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {k : ℕ} (F : Fin k → Set E) (hF_all : {H | IsFacet K H} ⊆ Set.range F)
    (φ : Fin k → (E →ᵃ[ℝ] ℝ))
    (hφ : ∀ j, IsFacet K (F j) ∧ (∀ z ∈ K, 0 ≤ φ j z) ∧ F j = {z ∈ K | φ j z = 0}) :
    K = {x ∈ affineSpan ℝ K | ∀ j : Fin k, 0 ≤ φ j x} := by
  ext x; constructor
  · intro hx; exact ⟨subset_affineSpan ℝ K hx, fun j => (hφ j).2.1 x hx⟩
  · rintro ⟨hx_span, hx_nn⟩; by_contra hxK
    obtain ⟨H, ψ, hH, hψ_nn, hH_eq, hψx_neg⟩ := exists_facet_separating_of_not_mem_pb hPoly hd hx_span hxK
    obtain ⟨j, hj⟩ := hF_all hH
    have hFj := hφ j; have hEqH : H = F j := hj.symm
    obtain ⟨p, hpH⟩ := hH.2.1; have hpK : p ∈ K := hH.1 hpH
    have hψp : ψ p = 0 := (hH_eq ▸ hpH).2
    have hφp : φ j p = 0 := (hFj.2.2 ▸ (hEqH ▸ hpH)).2
    have hex_q : ∃ q ∈ K, q ∉ H := by
      by_contra hall; push Not at hall; exact hH.2.2.1 (Set.Subset.antisymm hH.1 hall)
    obtain ⟨q, hqK, hqH⟩ := hex_q
    have hψq_pos : 0 < ψ q := lt_of_le_of_ne (hψ_nn q hqK) (Ne.symm fun h0 => hqH (hH_eq ▸ ⟨hqK, h0⟩))
    have hφq_pos : 0 < φ j q := lt_of_le_of_ne (hFj.2.1 q hqK) (Ne.symm fun h0 => hqH (hEqH ▸ hFj.2.2 ▸ ⟨hqK, h0⟩))
    have hφ_ne : ∃ v ∈ vectorSpan ℝ K, (φ j).linear v ≠ 0 := by
      refine ⟨q - p, vsub_mem_vectorSpan ℝ hqK hpK, ?_⟩
      have h2 := (φ j).map_vadd p (q - p); simp only [vadd_eq_add, sub_add_cancel] at h2; linarith
    obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hH.1) hH.2.2.2.2
      (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => (hFj.2.2 ▸ (hEqH ▸ hz)).2))
      (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => (hH_eq ▸ hz).2)) hφ_ne
    have hscale : ∀ z ∈ affineSpan ℝ K, ψ z = c * φ j z := fun z hz => by
      have h1 := ψ.map_vadd p (z - p); have h2 := (φ j).map_vadd p (z - p)
      simp only [vadd_eq_add, sub_add_cancel, hψp, hφp, add_zero] at h1 h2
      rw [h1, h2, hc (z - p) (sub_mem_vectorSpan_of_mem_affineSpan hz (subset_affineSpan ℝ K hpK))]
    have hcq := hscale q (subset_affineSpan ℝ K hqK)
    have hcx := hscale x hx_span
    have hnn := hx_nn j
    nlinarith

/-- Every `k`-level polytope passes the `k`-level property to its exposed faces. -/
theorem IsExposedFace.isKLevel {k : ℕ} {K F : Set E} (hPoly : IsPolytope K)
    (hk : IsKLevel k K) (hF : IsExposedFace K F) : IsKLevel k F := by
  classical
  intro G hG ψ hψ_nn hG_eq
  have hFPoly : IsPolytope F := hF.isPolytope hPoly
  have hGPoly : IsPolytope G := hG.isPolytope hFPoly
  have hFdim_pos : 1 ≤ affineDim F := by have := hG.2.2.2.2; omega
  have hKdim_pos : 1 ≤ affineDim K := le_trans hFdim_pos (Submodule.finrank_mono (vectorSpan_mono ℝ hF.1))
  rcases hF.2.2 with ⟨φF, hφF_nn, hF_eq⟩
  obtain ⟨p, hp_int⟩ := (hGPoly.isConvexBody hG.2.1).intrinsicInterior_nonempty
  have hpG : p ∈ G := intrinsicInterior_subset hp_int
  have hpF : p ∈ F := hG.1 hpG; have hpK : p ∈ K := hF.1 hpF
  have hψp : ψ p = 0 := (hG_eq ▸ hpG).2
  have hex_q : ∃ q ∈ F, q ∉ G := by
    by_contra hall; push Not at hall; exact hG.2.2.1 (Set.Subset.antisymm hG.1 hall)
  obtain ⟨q, hqF, hqG⟩ := hex_q
  have hψq_pos : 0 < ψ q := lt_of_le_of_ne (hψ_nn q hqF) (Ne.symm fun h0 => hqG (hG_eq ▸ ⟨hqF, h0⟩))
  let u : E := p - q
  have huF : u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hpF hqF
  have hψu_neg : ψ.linear u < 0 := by
    have h1 := ψ.map_vadd q u; simp only [vadd_eq_add, u, sub_add_cancel] at h1; linarith
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset; let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set E := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet K (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {H : Set E | IsFacet K H} ⊆ Set.range Hlist := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
  choose χ hχ using fun j => (hH_isFacet j).2.2.2.1
  have hKeq := polytope_eq_inter_facets_pb hPoly hKdim_pos Hlist hH_all χ
    (fun j => ⟨hH_isFacet j, (hχ j).1, (hχ j).2⟩)
  have hnotK : ∀ n : ℕ, p + ((1 : ℝ) / ((n : ℝ) + 1)) • u ∉ K := by
    intro n hmemK
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hφp : φF p = 0 := (hF_eq ▸ hpF).2; have hφq : φF q = 0 := (hF_eq ▸ hqF).2
    have hφu : φF.linear u = 0 := by
      have h1 := φF.map_vadd q u; simp only [vadd_eq_add, u, sub_add_cancel] at h1; linarith
    have hφx : φF (p + ((1 : ℝ) / ((n : ℝ) + 1)) • u) = 0 := by
      have h1 := φF.map_vadd p (((1 : ℝ) / ((n : ℝ) + 1)) • u)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, hφu, mul_zero, hφp, add_zero] at h1
      rw [add_comm]; exact h1
    have hmemF : p + ((1 : ℝ) / ((n : ℝ) + 1)) • u ∈ F := hF_eq ▸ ⟨hmemK, hφx⟩
    have hψx : ψ (p + ((1 : ℝ) / ((n : ℝ) + 1)) • u) < 0 := by
      have h1 := ψ.map_vadd p (((1 : ℝ) / ((n : ℝ) + 1)) • u)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, hψp, add_zero] at h1
      rw [add_comm, h1]; nlinarith
    linarith [hψ_nn _ hmemF]
  have hviol : ∀ n : ℕ, ∃ j : Fin Hfin.card, χ j (p + ((1 : ℝ) / ((n : ℝ) + 1)) • u) < 0 := by
    intro n
    have hspan : p + ((1 : ℝ) / ((n : ℝ) + 1)) • u ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hpK)
        ((vectorSpan ℝ K).smul_mem _ (vectorSpan_mono ℝ hF.1 huF))
    by_contra hall; push Not at hall; exact hnotK n (hKeq ▸ ⟨hspan, hall⟩)
  choose jOf hjOf using hviol
  obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jOf
  have hj₀_bound : ∀ N : ℕ, ∃ n ≥ N, jOf n = j₀ := fun N => by
    by_contra hall; push Not at hall
    have hsub : (jOf ⁻¹' {j₀}) ⊆ ↑(Finset.range N) := fun n hn => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hall n (by omega) hn
    exact Set.not_finite.mp (Set.infinite_coe_iff.mp hj₀_inf) ((Finset.range N).finite_toSet.subset hsub)
  have hstep : ∀ n : ℕ, χ j₀ (p + ((1 : ℝ) / ((n : ℝ) + 1)) • u) =
      χ j₀ p + ((1 : ℝ) / ((n : ℝ) + 1)) * (χ j₀).linear u := fun n => by
    have h1 := (χ j₀).map_vadd p (((1 : ℝ) / ((n : ℝ) + 1)) • u)
    simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1; rw [add_comm, h1, add_comm]
  have hχp_nn : 0 ≤ χ j₀ p := (hχ j₀).1 p hpK
  have hχu_neg : (χ j₀).linear u < 0 := by
    obtain ⟨n, _, hjn⟩ := hj₀_bound 0
    have hneg := hjOf n; rw [hjn, hstep] at hneg
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  have hχp_zero : χ j₀ p = 0 := by
    by_contra hne0
    have hp_pos : 0 < χ j₀ p := lt_of_le_of_ne hχp_nn (Ne.symm hne0)
    obtain ⟨N, hN⟩ := exists_nat_gt (-(χ j₀).linear u / χ j₀ p)
    obtain ⟨n, hnN, hjn⟩ := hj₀_bound N
    have hneg := hjOf n; rw [hjn, hstep] at hneg
    have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_gt : -(χ j₀).linear u / χ j₀ p < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      linarith
    have hmul : -(χ j₀).linear u < ((n : ℝ) + 1) * χ j₀ p := (div_lt_iff₀ hp_pos).mp hn_gt
    have h1 : (1 / ((n : ℝ) + 1)) * (-(χ j₀).linear u) < χ j₀ p := by
      rw [one_div, inv_mul_lt_iff₀ hposn]; linarith
    linarith
  have hχ_G : ∀ y ∈ G, χ j₀ y = 0 := fun y hyG => by
    have hnn : 0 ≤ χ j₀ y := (hχ j₀).1 y (hF.1 (hG.1 hyG))
    obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hp_int (vsub_mem_vectorSpan ℝ hpG hyG)
    have hp2_nn : 0 ≤ χ j₀ (p + (δ / 2) • (p - y)) :=
      (hχ j₀).1 _ (hF.1 (hG.1 (intrinsicInterior_subset (hδmem (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith)))))
    have h1 := (χ j₀).map_vadd p ((δ / 2) • (p - y)); have h2 := (χ j₀).map_vadd y (p - y)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hχp_zero, add_zero] at h1 h2
    rw [add_comm] at h1; nlinarith
  obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hG.1) hG.2.2.2.2
    (affineMap_linear_eq_zero_of_const_on (c := 0) (fun y hy => (hG_eq ▸ hy).2))
    (affineMap_linear_eq_zero_of_const_on (c := 0) hχ_G) ⟨u, huF, ne_of_lt hψu_neg⟩
  have hc_pos : 0 < c := by have := hc u huF; nlinarith
  have hscaleF : ∀ z ∈ F, ψ z = c⁻¹ * χ j₀ z := fun z hzF => by
    have h1 := (χ j₀).map_vadd p (z - p); have h2 := ψ.map_vadd p (z - p)
    simp only [vadd_eq_add, sub_add_cancel, hχp_zero, hψp, add_zero] at h1 h2
    have h3 : χ j₀ z = c * ψ z := by rw [h1, h2, hc (z - p) (vsub_mem_vectorSpan ℝ hzF hpF)]
    rw [h3, inv_mul_cancel_left₀ (ne_of_gt hc_pos)]
  -- Every vertex of F is a vertex of K, so ψ '' V(F) ⊆ (c⁻¹ * ·) '' (χ j₀ '' V(K))!
  have hVK_fin : {v | IsVertex K v}.Finite := by
    obtain ⟨S, hKS⟩ := hPoly
    exact S.finite_toSet.subset fun v hv => extremePoints_convexHull_subset (hKS ▸ hv)
  have hsub : ψ '' {v | IsVertex F v} ⊆ (fun r => c⁻¹ * r) '' (χ j₀ '' {v | IsVertex K v}) := by
    rintro _ ⟨v, hvF, rfl⟩
    exact ⟨χ j₀ v, ⟨v, hF.isVertex_of_isVertex hvF, rfl⟩, (hscaleF v hvF.1).symm⟩
  calc (ψ '' {v | IsVertex F v}).ncard
      ≤ ((fun r => c⁻¹ * r) '' (χ j₀ '' {v | IsVertex K v})).ncard :=
        Set.ncard_le_ncard hsub ((hVK_fin.image _).image _)
    _ ≤ (χ j₀ '' {v | IsVertex K v}).ncard := Set.ncard_image_le (hVK_fin.image _)
    _ ≤ k := hk (Hlist j₀) (hH_isFacet j₀) (χ j₀) (hχ j₀).1 (hχ j₀).2

/-- Absence of triangular two-faces passes to exposed faces. -/
theorem IsExposedFace.hasNoTriangularTwoFace {K F : Set E} (hPoly : IsPolytope K)
    (hNoTri : HasNoTriangularTwoFace K) (hF : IsExposedFace K F) :
    HasNoTriangularTwoFace F :=
  fun G hG => hNoTri G ⟨hF.trans hPoly hG.1, hG.2⟩

/-- For a full-dimensional subset `K ⊆ Fin d → ℝ` (`affineDim K = d`), `affineSpan ℝ K = ⊤`,
`intrinsicInterior ℝ K = interior K`, and `intrinsicFrontier ℝ K = frontier K`. -/
theorem affineSpan_eq_top_of_affineDim_eq {d : ℕ} {K : Set (Fin d → ℝ)}
    (hKne : K.Nonempty) (hdim : affineDim K = d) :
    affineSpan ℝ K = ⊤ := by
  have hvec : vectorSpan ℝ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hdim
  obtain ⟨p, hp⟩ := hKne
  rw [eq_top_iff]
  intro x _
  have hv : x - p ∈ vectorSpan ℝ K := hvec.symm ▸ Submodule.mem_top
  simpa [sub_add_cancel] using add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hp) hv

theorem intrinsicInterior_eq_interior_of_affineDim_eq {d : ℕ} {K : Set (Fin d → ℝ)}
    (hKne : K.Nonempty) (hdim : affineDim K = d) :
    intrinsicInterior ℝ K = interior K :=
  intrinsicInterior_eq_interior_of_top (affineSpan_eq_top_of_affineDim_eq hKne hdim)

theorem intrinsicFrontier_eq_frontier_of_affineDim_eq {d : ℕ} {K : Set (Fin d → ℝ)}
    (hKne : K.Nonempty) (hdim : affineDim K = d) :
    intrinsicFrontier ℝ K = frontier K := by
  have htop := affineSpan_eq_top_of_affineDim_eq hKne hdim
  rw [← closure_sdiff_intrinsicInterior (𝕜 := ℝ) K, intrinsicInterior_eq_interior_of_top htop,
    frontier]

/-- Characterization of compatibility on a convex body: `x, y ∈ ∂K` satisfy `AreCompatible K x y`
iff `x ≠ y` and `(relint K + x) ∩ (relint K + y) ≠ ∅` (which, for distinct `x ≠ y`, is also
equivalent to `¬ AreAntipodal K x y`, proved below). -/
theorem areCompatible_iff_inter_nonempty {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ intrinsicFrontier ℝ K) (hy : y ∈ intrinsicFrontier ℝ K) :
    AreCompatible K x y ↔
      x ≠ y ∧ (((fun p => p + x) '' intrinsicInterior ℝ K) ∩
        ((fun p => p + y) '' intrinsicInterior ℝ K)).Nonempty := by
  have hxK : x ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hx).1
  have hyK : y ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hy).1
  constructor
  · rintro ⟨hxy, v, ⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
    refine ⟨hxy, ?_⟩
    let s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have hp₁ : x + s • v ∈ intrinsicInterior ℝ K :=
      illuminatesBy_mono hK.1 hxK hs₁ h1 hs (min_le_left s₁ s₂)
    have hp₂ : y + s • v ∈ intrinsicInterior ℝ K :=
      illuminatesBy_mono hK.1 hyK hs₂ h2 hs (min_le_right s₁ s₂)
    refine ⟨x + y + s • v, ⟨y + s • v, hp₂, ?_⟩, ⟨x + s • v, hp₁, ?_⟩⟩ <;> abel_nf
  · rintro ⟨hxy, z, ⟨p₁, hp₁, hz₁⟩, ⟨p₂, hp₂, hz₂⟩⟩
    refine ⟨hxy, p₁ - y, ⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · have hEq : p₁ + x = p₂ + y := hz₁.trans hz₂.symm
      have : x + (1 : ℝ) • (p₁ - y) = p₂ := by
        rw [one_smul]
        calc x + (p₁ - y) = (p₁ + x) - y := by abel
          _ = (p₂ + y) - y := by rw [hEq]
          _ = p₂ := by abel
      rw [this]; exact hp₂
    · have : y + (1 : ℝ) • (p₁ - y) = p₁ := by rw [one_smul]; abel
      rw [this]; exact hp₁

theorem areCompatible_iff_not_areAntipodal {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ intrinsicFrontier ℝ K) (hy : y ∈ intrinsicFrontier ℝ K) :
    AreCompatible K x y ↔ x ≠ y ∧ ¬ AreAntipodal K x y := by
  have hxK : x ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hx).1
  have hyK : y ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hy).1
  constructor
  · rintro ⟨hxy, v, hvx, hvy⟩
    exact ⟨hxy, fun hantip => not_illuminatesBy_both_of_areAntipodal hantip hvx hvy⟩
  · rintro ⟨hxy, hnot⟩
    rw [areCompatible_iff_inter_nonempty hK hx hy]
    refine ⟨hxy, ?_⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- Separate the two disjoint open convex subsets U_x, U_y inside W = vectorSpan ℝ K!
    let W := vectorSpan ℝ K
    obtain ⟨p₀, hp₀_int⟩ := hK.intrinsicInterior_nonempty
    have hp₀K : p₀ ∈ K := intrinsicInterior_subset hp₀_int
    have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp₀K
    let U₀ : Set W := {w | p₀ + (w : E) ∈ intrinsicInterior ℝ K}
    have hU₀_open : IsOpen U₀ := by
      let f : W → affineSpan ℝ K := fun w =>
        ⟨p₀ + (w : E), add_mem_affineSpan_of_mem_vectorSpan hp₀_span w.2⟩
      have hf_cont : Continuous f :=
        Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) _
      have hEq : U₀ = f ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
        ext w
        simp only [U₀, Set.mem_ofPred_eq, Set.mem_preimage, mem_intrinsicInterior]
        constructor
        · rintro ⟨a, ha_int, ha_eq⟩
          have hfa : f w = a := Subtype.ext ha_eq.symm
          rwa [hfa]
        · intro hw
          exact ⟨f w, hw, rfl⟩
      rw [hEq]
      exact isOpen_interior.preimage hf_cont
    have hU₀_conv : Convex ℝ U₀ := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change p₀ + (a • (w₁ : E) + b • (w₂ : E)) ∈ intrinsicInterior ℝ K
      have hcomb : p₀ + (a • (w₁ : E) + b • (w₂ : E)) =
          a • (p₀ + (w₁ : E)) + b • (p₀ + (w₂ : E)) := by
        calc p₀ + (a • (w₁ : E) + b • (w₂ : E))
            = (a + b) • p₀ + (a • (w₁ : E) + b • (w₂ : E)) := by rw [hab, one_smul]
          _ = a • (p₀ + (w₁ : E)) + b • (p₀ + (w₂ : E)) := by rw [add_smul, smul_add, smul_add]; abel
      rw [hcomb]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [zero_smul, zero_add, hb1, one_smul]
        exact hw₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          rw [zero_smul, add_zero, ha1, one_smul]
          exact hw₁
        · exact hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hw₁ (subset_intrinsicClosure (intrinsicInterior_subset hw₂))
            ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
    have hU₀_ne : U₀.Nonempty := ⟨0, by simpa [U₀] using hp₀_int⟩
    let wx : W := ⟨x - p₀, vsub_mem_vectorSpan ℝ hxK hp₀K⟩
    let wy : W := ⟨y - p₀, vsub_mem_vectorSpan ℝ hyK hp₀K⟩
    let Ux : Set W := (fun w => wx + w) '' U₀
    let Uy : Set W := (fun w => wy + w) '' U₀
    have hUx_conv : Convex ℝ Ux := hU₀_conv.translate wx
    have hUy_conv : Convex ℝ Uy := hU₀_conv.translate wy
    have hUx_open : IsOpen Ux := by
      have : Ux = (fun w => w - wx) ⁻¹' U₀ := by
        ext w
        simp only [Ux, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, add_sub_cancel_left]; exact hu,
          fun hw => ⟨w - wx, hw, add_sub_cancel wx w⟩⟩
      rw [this]; exact hU₀_open.preimage (continuous_id.sub continuous_const)
    have hdisj : Disjoint Ux Uy := by
      rw [Set.disjoint_iff]
      rintro w ⟨⟨w₁, hw₁, hw₁eq⟩, ⟨w₂, hw₂, hw₂eq⟩⟩
      have hval : (x - p₀) + (w₁ : E) = (y - p₀) + (w₂ : E) := by
        have := congrArg Subtype.val (hw₁eq.trans hw₂eq.symm)
        simpa [wx, wy] using this
      have hpt : (p₀ + (w₁ : E)) + x = (p₀ + (w₂ : E)) + y := by
        calc (p₀ + (w₁ : E)) + x = p₀ + ((x - p₀) + (w₁ : E)) + p₀ := by abel
          _ = p₀ + ((y - p₀) + (w₂ : E)) + p₀ := by rw [hval]
          _ = (p₀ + (w₂ : E)) + y := by abel
      have hmem : (p₀ + (w₁ : E)) + x ∈
          ((fun p => p + x) '' intrinsicInterior ℝ K) ∩
            ((fun p => p + y) '' intrinsicInterior ℝ K) :=
        ⟨⟨p₀ + (w₁ : E), hw₁, rfl⟩, ⟨p₀ + (w₂ : E), hw₂, hpt.symm⟩⟩
      rw [hempty] at hmem
      exact hmem
    obtain ⟨f, u, hfu_lt, hfu_ge⟩ := geometric_hahn_banach_open hUx_conv hUx_open hUy_conv hdisj
    -- Extend f : W →L[ℝ] ℝ to ℓ : E →ₗ[ℝ] ℝ
    obtain ⟨ℓ, hℓ_ext⟩ := f.toLinearMap.exists_extend
    have hℓ_W : ∀ w : W, ℓ (w : E) = f w := fun w => LinearMap.congr_fun hℓ_ext w
    -- For all p, q ∈ relint K: ℓ p + ℓ x < ℓ q + ℓ y
    have hstrict_int : ∀ p ∈ intrinsicInterior ℝ K, ∀ q ∈ intrinsicInterior ℝ K,
        ℓ p + ℓ x < ℓ q + ℓ y := by
      intro p hp q hq
      let wp : W := ⟨p - p₀, vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hp) hp₀K⟩
      let wq : W := ⟨q - p₀, vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hq) hp₀K⟩
      have hwpU : wp ∈ U₀ := by simpa [U₀, wp] using hp
      have hwqU : wq ∈ U₀ := by simpa [U₀, wq] using hq
      have h1 : f (wx + wp) < u := hfu_lt _ ⟨wp, hwpU, rfl⟩
      have h2 : u ≤ f (wy + wq) := hfu_ge _ ⟨wq, hwqU, rfl⟩
      have hlt : f (wx + wp) < f (wy + wq) := lt_of_lt_of_le h1 h2
      rw [← hℓ_W, ← hℓ_W] at hlt
      simp only [Submodule.coe_add, wp, wq, wx, wy, map_add, map_sub] at hlt
      linarith
    -- Extend by continuity/convexity to all p, q ∈ K: ℓ p + ℓ x ≤ ℓ q + ℓ y
    have hle_K : ∀ p ∈ K, ∀ q ∈ K, ℓ p + ℓ x ≤ ℓ q + ℓ y := by
      intro p hp q hq
      by_contra hgt; push Not at hgt
      -- Move slightly from p and q toward p₀ ∈ relint K!
      have hε : ∀ t : ℝ, 0 < t → t < 1 →
          (1 - t) • p + t • p₀ ∈ intrinsicInterior ℝ K ∧
          (1 - t) • q + t • p₀ ∈ intrinsicInterior ℝ K := by
        intro t ht0 ht1
        have hp_seg : (1 - t) • p + t • p₀ ∈ openSegment ℝ p₀ p :=
          ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, by abel⟩
        have hq_seg : (1 - t) • q + t • p₀ ∈ openSegment ℝ p₀ q :=
          ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, by abel⟩
        exact ⟨hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hp₀_int (subset_intrinsicClosure hp) hp_seg,
          hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hp₀_int (subset_intrinsicClosure hq) hq_seg⟩
      -- As t → 0+, ℓ((1-t)p + t p₀) + ℓ x - (ℓ((1-t)q + t p₀) + ℓ y) = (1-t)(ℓ p - ℓ q) + (ℓ x - ℓ y)
      let δ := (ℓ p + ℓ x) - (ℓ q + ℓ y)
      have hδ : 0 < δ := sub_pos.mpr hgt
      let t := min (1 / 2 : ℝ) (δ / (2 * (|ℓ p - ℓ q| + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hst := hstrict_int _ (hε t ht0 ht1).1 _ (hε t ht0 ht1).2
      simp only [map_add, map_smul, smul_eq_mul] at hst
      have ht_le : t ≤ δ / (2 * (|ℓ p - ℓ q| + 1)) := min_le_right _ _
      have hbound : t * |ℓ p - ℓ q| ≤ δ / 2 := by
        have hpos : (0 : ℝ) < |ℓ p - ℓ q| + 1 := by positivity
        have h1 : t * (|ℓ p - ℓ q| + 1) ≤ δ / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|ℓ p - ℓ q| + 1))).mp ht_le
          linarith
        nlinarith [le_of_lt ht0]
      have hdiff : t * (ℓ p - ℓ q) ≤ δ / 2 := by
        calc t * (ℓ p - ℓ q) ≤ t * |ℓ p - ℓ q| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ht0)
          _ ≤ δ / 2 := hbound
      linarith
    -- Now conclude AreAntipodal K x y via ℓ!
    apply hnot
    refine ⟨hxK, hyK, ℓ, fun z hz => ⟨?_, ?_⟩, ?_⟩
    · have := hle_K y hyK z hz; linarith
    · have := hle_K z hz x hxK; linarith
    · have := hstrict_int p₀ hp₀_int p₀ hp₀_int; linarith

end FaceInheritanceAndBridges

section SectionTwoLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Combinatorial cyclic 3-block partition: given `m ≥ 3` positive gaps `g : Fin m → ℝ` summing
to `2π` with each `g j < π`, unless `m = 4` with all adjacent pairs summing to `π`, there exist
3 starting indices `a : Fin 3 → ℕ` and lengths `L : Fin 3 → ℕ` covering all `j : Fin m` cyclically
such that each block has total angle strictly below `π`. -/
private lemma cyclic_three_blocks {m : ℕ} (hm : 3 ≤ m) {g : ℕ → ℝ}
    (hg_per : ∀ k, g (k + m) = g k)
    (hg_pos : ∀ k, 0 < g k) (hg_lt : ∀ k, g k < Real.pi)
    (hg_sum : ∑ j ∈ Finset.range m, g j = 2 * Real.pi)
    (hNotPar : ¬ (m = 4 ∧ ∀ j : ℕ, g j + g (j + 1) = Real.pi)) :
    ∃ (start len : Fin 3 → ℕ),
      (∀ r : Fin 3, ∑ k ∈ Finset.range (len r), g (start r + k) < Real.pi) ∧
      (∀ j < m, ∃ (r : Fin 3) (k : ℕ), k < len r ∧ (start r + k) % m = j) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Periodic sum helper: ∑_{k < m} g (s + k) = 2π for any shift s
  have hshift_sum : ∀ s : ℕ, ∑ k ∈ Finset.range m, g (s + k) = 2 * Real.pi := by
    intro s
    induction s with
    | zero => simpa using hg_sum
    | succ s ih =>
      have h1 := Finset.sum_range_succ (fun k => g (s + k)) m
      have h2 := Finset.sum_range_succ' (fun k => g (s + k)) m
      have h3 : g (s + m) = g s := hg_per s
      have h4 : ∑ k ∈ Finset.range m, g (s + (k + 1)) = ∑ k ∈ Finset.range m, g (s + 1 + k) :=
        Finset.sum_congr rfl fun k _ => by ring_nf
      simp only [Nat.add_zero] at h2
      linarith
  by_cases hm3 : m = 3
  · subst hm3
    refine ⟨![0, 1, 2], ![1, 1, 1], fun r => by fin_cases r <;> simpa using hg_lt _, fun j hj => ?_⟩
    interval_cases j
    · exact ⟨0, 0, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by simp⟩
    · exact ⟨2, 0, by norm_num, by simp⟩
  · have hm4 : 4 ≤ m := by omega
    -- Find shift s with g s + g (s + 1) < π
    have hex_pair : ∃ s < m, g s + g (s + 1) < Real.pi := by
      by_contra hall; push Not at hall
      have hge_all : ∀ k, Real.pi ≤ g k + g (k + 1) := fun k => by
        have hper : g k = g (k % m) ∧ g (k + 1) = g (k % m + 1) := by
          have hmod : ∀ n, g n = g (n % m) := fun n => by
            induction n using Nat.strong_induction_on with
            | ind n ih =>
              by_cases hlt : n < m
              · rw [Nat.mod_eq_of_lt hlt]
              · have hge : m ≤ n := not_lt.mp hlt
                have hsub : n = (n - m) + m := (Nat.sub_add_cancel hge).symm
                rw [hsub, hg_per, Nat.add_mod_right]
                exact ih (n - m) (by omega)
          exact ⟨hmod k, by rw [hmod (k + 1), hmod (k % m + 1)]; congr 1; simp [Nat.add_mod]⟩
        rw [hper.1, hper.2]; exact hall (k % m) (Nat.mod_lt k (by omega))
      have hsum2 : ∑ j ∈ Finset.range m, (g j + g (j + 1)) = 4 * Real.pi := by
        rw [Finset.sum_add_distrib, hg_sum]
        have h1 : ∑ j ∈ Finset.range m, g (j + 1) = ∑ j ∈ Finset.range m, g (1 + j) :=
          Finset.sum_congr rfl fun j _ => by ring_nf
        rw [h1, hshift_sum 1]; ring
      have hsum_ge : (m : ℝ) * Real.pi ≤ ∑ j ∈ Finset.range m, (g j + g (j + 1)) := by
        calc (m : ℝ) * Real.pi = ∑ _j ∈ Finset.range m, Real.pi := by simp
          _ ≤ ∑ j ∈ Finset.range m, (g j + g (j + 1)) := Finset.sum_le_sum fun j _ => hge_all j
      have hm_le4 : m ≤ 4 := by
        have : (m : ℝ) ≤ 4 := by nlinarith
        exact_mod_cast this
      have hm_eq4 : m = 4 := by omega
      apply hNotPar
      refine ⟨hm_eq4, fun k => ?_⟩
      -- Every pair g j + g (j + 1) = π since sum of 4 terms ≥ π equals 4π!
      have heq_lt : ∀ j < m, g j + g (j + 1) = Real.pi := fun j hj => by
        by_contra hne
        have hgt : Real.pi < g j + g (j + 1) := lt_of_le_of_ne (hge_all j) (Ne.symm hne)
        have hsum_gt : (m : ℝ) * Real.pi < ∑ i ∈ Finset.range m, (g i + g (i + 1)) := by
          rw [show (m : ℝ) * Real.pi = ∑ _i ∈ Finset.range m, Real.pi by simp]
          exact Finset.sum_lt_sum (fun i _ => hge_all i) ⟨j, Finset.mem_range.mpr hj, hgt⟩
        rw [hsum2, hm_eq4] at hsum_gt; push_cast at hsum_gt; linarith
      have hmod : ∀ n, g n = g (n % m) := fun n => by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          by_cases hlt : n < m
          · rw [Nat.mod_eq_of_lt hlt]
          · have hge : m ≤ n := not_lt.mp hlt
            have hsub : n = (n - m) + m := (Nat.sub_add_cancel hge).symm
            rw [hsub, hg_per, Nat.add_mod_right]; exact ih (n - m) (by omega)
      have h1 : g k = g (k % m) := hmod k
      have h2 : g (k + 1) = g (k % m + 1) := by
        rw [hmod (k + 1), hmod (k % m + 1)]; congr 1; simp [Nat.add_mod]
      rw [h1, h2]; exact heq_lt (k % m) (Nat.mod_lt k (by omega))
    obtain ⟨s, _, hs_lt⟩ := hex_pair
    -- Work with shifted sequence h k := g (s + k)
    let h : ℕ → ℝ := fun k => g (s + k)
    have hh_pos : ∀ k, 0 < h k := fun k => hg_pos (s + k)
    have hh_lt : ∀ k, h k < Real.pi := fun k => hg_lt (s + k)
    have hh_sum : ∑ k ∈ Finset.range m, h k = 2 * Real.pi := hshift_sum s
    have hh01 : h 0 + h 1 < Real.pi := hs_lt
    -- Helper: sum of h over [a, b) = ∑_{i < b - a} h (a + i)
    have hsplit : ∀ a b : ℕ, a ≤ b →
        (∑ i ∈ Finset.range a, h i) + (∑ i ∈ Finset.range (b - a), h (a + i)) =
          ∑ i ∈ Finset.range b, h i := fun a b hab => by
      have h1 := Finset.sum_range_add h a (b - a)
      rw [Nat.add_sub_of_le hab] at h1
      exact h1.symm
    -- Pick largest k in [2, m - 1] with ∑_{i < k} h i < π
    let Sk := (Finset.range m).filter (fun k => ∑ i ∈ Finset.range k, h i < Real.pi)
    have h2Sk : 2 ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; exact hh01⟩
    let k := Sk.max' ⟨2, h2Sk⟩
    have hk_mem : k ∈ Sk := Finset.max'_mem Sk ⟨2, h2Sk⟩
    have hk_ge2 : 2 ≤ k := Finset.le_max' Sk 2 h2Sk
    have hk_lt_m : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_sum_lt : ∑ i ∈ Finset.range k, h i < Real.pi := (Finset.mem_filter.mp hk_mem).2
    have hk1_sum_ge : Real.pi ≤ ∑ i ∈ Finset.range (k + 1), h i := by
      by_cases hkm : k + 1 < m
      · by_contra hlt; push Not at hlt
        have hmem : k + 1 ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hlt⟩
        have := Finset.le_max' Sk (k + 1) hmem; omega
      · have hEq : k + 1 = m := by omega
        rw [hEq, hh_sum]; linarith
    -- Pick largest l in [k + 1, m] with ∑_{i < l - k} h (k + i) < π
    let Sl := (Finset.range (m + 1)).filter (fun l => k < l ∧ ∑ i ∈ Finset.range (l - k), h (k + i) < Real.pi)
    have hk1Sl : k + 1 ∈ Sl := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by
      simp [hh_lt k]⟩
    let l := Sl.max' ⟨k + 1, hk1Sl⟩
    have hl_mem : l ∈ Sl := Finset.max'_mem Sl ⟨k + 1, hk1Sl⟩
    have hl_ge : k + 1 ≤ l := Finset.le_max' Sl (k + 1) hk1Sl
    have hl_le_m : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
    have hl_sum_lt : ∑ i ∈ Finset.range (l - k), h (k + i) < Real.pi := (Finset.mem_filter.mp hl_mem).2.2
    -- Helper to finish once we have 3 intervals in [0, m) (shifted by s)!
    have hcov_of_three : ∀ (a0 n0 a1 n1 a2 n2 : ℕ),
        (∑ i ∈ Finset.range n0, h (a0 + i) < Real.pi) →
        (∑ i ∈ Finset.range n1, h (a1 + i) < Real.pi) →
        (∑ i ∈ Finset.range n2, h (a2 + i) < Real.pi) →
        (∀ t < m, (∃ i < n0, (a0 + i) % m = t) ∨ (∃ i < n1, (a1 + i) % m = t) ∨ (∃ i < n2, (a2 + i) % m = t)) →
        ∃ (start len : Fin 3 → ℕ),
          (∀ r : Fin 3, ∑ i ∈ Finset.range (len r), g (start r + i) < Real.pi) ∧
          (∀ j < m, ∃ (r : Fin 3) (i : ℕ), i < len r ∧ (start r + i) % m = j) := by
      intro a0 n0 a1 n1 a2 n2 h0 h1 h2 hcov
      refine ⟨![s + a0, s + a1, s + a2], ![n0, n1, n2], ?_, ?_⟩
      · intro r; fin_cases r
        · simpa [h, Nat.add_assoc] using h0
        · simpa [h, Nat.add_assoc] using h1
        · simpa [h, Nat.add_assoc] using h2
      · intro j hj
        let t := (j + m - s % m) % m
        have ht : t < m := Nat.mod_lt _ (by omega)
        have hst : (s + t) % m = j := by
          have hsm : s % m < m := Nat.mod_lt s (by omega)
          dsimp only [t]
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
            Nat.add_sub_of_le (by omega : s % m ≤ j + m), Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rcases hcov t ht with ⟨i, hi, hit⟩ | ⟨i, hi, hit⟩ | ⟨i, hi, hit⟩
        · refine ⟨0, i, hi, ?_⟩
          change (s + a0 + i) % m = j
          rw [Nat.add_assoc, ← Nat.add_mod_mod, hit]; exact hst
        · refine ⟨1, i, hi, ?_⟩
          change (s + a1 + i) % m = j
          rw [Nat.add_assoc, ← Nat.add_mod_mod, hit]; exact hst
        · refine ⟨2, i, hi, ?_⟩
          change (s + a2 + i) % m = j
          rw [Nat.add_assoc, ← Nat.add_mod_mod, hit]; exact hst
    by_cases hlm : l = m
    · -- Only 2 blocks [0, k) and [k, m); split [0, k) into [0, 1) and [1, k)!
      have h1k_lt : ∑ i ∈ Finset.range (k - 1), h (1 + i) < Real.pi := by
        have h1 := hsplit 1 k (by omega)
        rw [Finset.sum_range_one] at h1
        linarith [hh_pos 0]
      refine hcov_of_three 0 1 1 (k - 1) k (m - k) (by simpa using hh_lt 0) h1k_lt (hlm ▸ hl_sum_lt) ?_
      intro t ht
      by_cases ht0 : t = 0
      · left; exact ⟨0, by norm_num, by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)⟩
      · by_cases htk : t < k
        · right; left; exact ⟨t - 1, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
        · right; right; exact ⟨t - k, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
    · have hl_lt_m : l < m := by omega
      by_cases hrem : ∑ i ∈ Finset.range (m - l), h (l + i) < Real.pi
      · -- 3 blocks [0, k), [k, l), [l, m)!
        refine hcov_of_three 0 k k (l - k) l (m - l) (by simpa using hk_sum_lt) hl_sum_lt hrem ?_
        intro t ht
        by_cases htk : t < k
        · left; exact ⟨t, htk, by simpa using Nat.mod_eq_of_lt ht⟩
        · by_cases htl : t < l
          · right; left; exact ⟨t - k, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
          · right; right; exact ⟨t - l, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
      · -- Tail sum [l, m) ≥ π! Forces l = k + 1, ∑_{< k+1} h = π, ∑_{[k+1, m)} h = π, h k + h (k+1) ≥ π!
        push Not at hrem
        have htot_k1 : (∑ i ∈ Finset.range (k + 1), h i) + (∑ i ∈ Finset.range (m - (k + 1)), h (k + 1 + i)) = 2 * Real.pi := by
          rw [hsplit (k + 1) m (by omega), hh_sum]
        have htail_split : (∑ i ∈ Finset.range (l - (k + 1)), h (k + 1 + i)) +
            (∑ i ∈ Finset.range (m - l), h (l + i)) = ∑ i ∈ Finset.range (m - (k + 1)), h (k + 1 + i) := by
          have h1 := Finset.sum_range_add (fun i => h (k + 1 + i)) (l - (k + 1)) (m - l)
          have h2 : l - (k + 1) + (m - l) = m - (k + 1) := by omega
          rw [h2] at h1; rw [h1]; congr 1
          exact Finset.sum_congr rfl fun i _ => by congr 1; omega
        have hmid_nn : 0 ≤ ∑ i ∈ Finset.range (l - (k + 1)), h (k + 1 + i) :=
          Finset.sum_nonneg fun i _ => le_of_lt (hh_pos _)
        have hmid_eq0 : ∑ i ∈ Finset.range (l - (k + 1)), h (k + 1 + i) = 0 := by linarith
        have hl_eq : l = k + 1 := by
          by_contra hne
          have hpos : 0 < l - (k + 1) := by omega
          have hle := Finset.single_le_sum (fun i _ => le_of_lt (hh_pos (k + 1 + i))) (Finset.mem_range.mpr hpos)
          linarith [hh_pos (k + 1 + 0)]
        have hk1_eq_pi : ∑ i ∈ Finset.range (k + 1), h i = Real.pi := by linarith
        have htail_eq_pi : ∑ i ∈ Finset.range (m - (k + 1)), h (k + 1 + i) = Real.pi := by linarith
        -- Maximality of l = k + 1 gives h k + h (k + 1) ≥ π!
        have hk_k1_ge : Real.pi ≤ h k + h (k + 1) := by
          have hnot : k + 2 ∉ Sl := fun hmem => by
            have := Finset.le_max' Sl (k + 2) hmem; omega
          simp only [Sl, Finset.mem_filter, Finset.mem_range, not_and] at hnot
          have hge := not_lt.mp (hnot (by omega) (by omega))
          have h2 : k + 2 - k = 2 := by omega
          rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hge
          simpa using hge
        rcases eq_or_lt_of_le hk_k1_ge with hk_k1_eq | hk_k1_gt
        · -- Subcase C2: h k + h (k + 1) = π! Use blocks [1, k+1), [k+1, k+2), [k+2, m+1)!
          have hb0 : ∑ i ∈ Finset.range k, h (1 + i) < Real.pi := by
            have h1 := hsplit 1 (k + 1) (by omega)
            rw [Finset.sum_range_one, hk1_eq_pi] at h1
            have : k + 1 - 1 = k := by omega
            rw [this] at h1; linarith [hh_pos 0]
          have hb2 : ∑ i ∈ Finset.range (m - (k + 1)), h (k + 2 + i) < Real.pi := by
            have h1 : m - (k + 1) = (m - (k + 2)) + 1 := by omega
            rw [h1, Finset.sum_range_succ]
            have htail2 : h (k + 1) + ∑ i ∈ Finset.range (m - (k + 2)), h (k + 2 + i) = Real.pi := by
              have h2 := Finset.sum_range_succ' (fun i => h (k + 1 + i)) (m - (k + 2))
              rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h2
              rw [htail_eq_pi] at h2
              have h3 : ∑ i ∈ Finset.range (m - (k + 2)), h (k + 1 + (i + 1)) =
                  ∑ i ∈ Finset.range (m - (k + 2)), h (k + 2 + i) :=
                Finset.sum_congr rfl fun i _ => by congr 1; omega
              linarith
            have hlast : h (k + 2 + (m - (k + 2))) = h 0 := by
              rw [Nat.add_sub_of_le (by omega : k + 2 ≤ m)]
              change g (s + m) = g (s + 0); rw [hg_per, Nat.add_zero]
            have hsum_k : (∑ i ∈ Finset.range k, h i) + h k = Real.pi := by
              rw [← Finset.sum_range_succ, hk1_eq_pi]
            have hh0_lt : h 0 < ∑ i ∈ Finset.range k, h i := by
              have h2 := hsplit 1 k (by omega)
              rw [Finset.sum_range_one] at h2
              have hpos_rest : 0 < ∑ i ∈ Finset.range (k - 1), h (1 + i) := by
                have hle := Finset.single_le_sum (fun i _ => le_of_lt (hh_pos (1 + i)))
                  (Finset.mem_range.mpr (by omega : 0 < k - 1))
                linarith [hh_pos 1]
              linarith
            linarith
          refine hcov_of_three 1 k (k + 1) 1 (k + 2) (m - (k + 1)) hb0 (by simpa using hh_lt (k + 1)) hb2 ?_
          intro t ht
          by_cases ht0 : t = 0
          · right; right; refine ⟨m - (k + 2), by omega, ?_⟩
            rw [Nat.add_sub_of_le (by omega : k + 2 ≤ m), Nat.mod_self, ht0]
          · by_cases htk1 : t < k + 1
            · left; exact ⟨t - 1, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
            · by_cases hteq : t = k + 1
              · right; left; exact ⟨0, by norm_num, by rw [Nat.add_zero, ← hteq]; exact Nat.mod_eq_of_lt ht⟩
              · right; right; exact ⟨t - (k + 2), by omega, by rw [Nat.add_sub_of_le (by omega)]; exact Nat.mod_eq_of_lt ht⟩
        · -- Subcase C1: h k + h (k + 1) > π! Use blocks [k, k+1), [k+1, k+2), [k+2, m+k)!
          have hb2 : ∑ i ∈ Finset.range (m - 2), h (k + 2 + i) < Real.pi := by
            have htot_shift : ∑ i ∈ Finset.range m, h (k + i) = 2 * Real.pi := by
              have : ∑ i ∈ Finset.range m, h (k + i) = ∑ i ∈ Finset.range m, g ((s + k) + i) :=
                Finset.sum_congr rfl fun i _ => by simp only [h, Nat.add_assoc]
              rw [this, hshift_sum (s + k)]
            have hsp : (∑ i ∈ Finset.range 2, h (k + i)) +
                (∑ i ∈ Finset.range (m - 2), h (k + 2 + i)) = ∑ i ∈ Finset.range m, h (k + i) := by
              have h1 := Finset.sum_range_add (fun i => h (k + i)) 2 (m - 2)
              rw [Nat.add_sub_of_le (by omega : 2 ≤ m)] at h1; rw [h1]; congr 1
              exact Finset.sum_congr rfl fun i _ => by congr 1; omega
            rw [Finset.sum_range_succ, Finset.sum_range_one] at hsp
            simp only [Nat.add_zero] at hsp
            linarith
          refine hcov_of_three k 1 (k + 1) 1 (k + 2) (m - 2)
            (by simpa using hh_lt k) (by simpa using hh_lt (k + 1)) hb2 ?_
          intro t ht
          by_cases htk : t = k
          · left; exact ⟨0, by norm_num, by rw [Nat.add_zero, ← htk]; exact Nat.mod_eq_of_lt ht⟩
          · by_cases htk1 : t = k + 1
            · right; left; exact ⟨0, by norm_num, by rw [Nat.add_zero, ← htk1]; exact Nat.mod_eq_of_lt ht⟩
            · right; right
              by_cases hgt : k + 2 ≤ t
              · exact ⟨t - (k + 2), by omega, by rw [Nat.add_sub_of_le hgt]; exact Nat.mod_eq_of_lt ht⟩
              · refine ⟨m - (k + 2) + t, by omega, ?_⟩
                have hEq : k + 2 + (m - (k + 2) + t) = m + t := by omega
                rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Full-dimensional planar case of Lemma 2.1 (`K₀ ⊆ ℝ²`, `affineDim K₀ = 2`). -/
private lemma lemma_2_1_fullDim {K₀ : Set (Fin 2 → ℝ)} (hK₀_poly : IsPolytope K₀)
    (hK₀_dim : affineDim K₀ = 2) (hK₀_notPar : ¬ IsParallelotope K₀) :
    illuminationNumber K₀ ≤ 3 := by
  classical
  -- Step 2: Facet H-representation of K₀ ⊆ ℝ² and unit outward normals sorted by Complex.arg
  have hK₀_ne : K₀.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hK₀_body : IsConvexBody K₀ := hK₀_poly.isConvexBody hK₀_ne
  have hK₀_top : affineSpan ℝ K₀ = ⊤ := affineSpan_eq_top_of_affineDim_eq hK₀_ne hK₀_dim
  have hK₀_int : intrinsicInterior ℝ K₀ = interior K₀ :=
    intrinsicInterior_eq_interior_of_affineDim_eq hK₀_ne hK₀_dim
  obtain ⟨q₀, hq₀_int⟩ := hK₀_body.intrinsicInterior_nonempty
  have hq₀K₀ : q₀ ∈ K₀ := intrinsicInterior_subset hq₀_int
  have hHfin : {H : Set (Fin 2 → ℝ) | IsFacet K₀ H}.Finite := finite_facets hK₀_poly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Fraw : Fin Hfin.card → Set (Fin 2 → ℝ) := fun j => (eH.symm j).1
  have hFraw_facet : ∀ j, IsFacet K₀ (Fraw j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hFraw_all : {H : Set (Fin 2 → ℝ) | IsFacet K₀ H} ⊆ Set.range Fraw := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Fraw]⟩
  choose φraw hφraw using fun j => (hFraw_facet j).2.2.2.1
  have hK₀_eq_raw : K₀ = {x | ∀ j : Fin Hfin.card, 0 ≤ φraw j x} := by
    have h1 := polytope_eq_inter_facets_pb hK₀_poly (by omega) Fraw hFraw_all φraw
      (fun j => ⟨hFraw_facet j, (hφraw j).1, (hφraw j).2⟩)
    rw [hK₀_top] at h1; simpa using h1
  -- Extract unit outward normal u_raw j and scale factor r_raw j > 0 for each facet j
  let aRaw : Fin Hfin.card → ℝ := fun j => -((φraw j).linear (Pi.single 0 1))
  let bRaw : Fin Hfin.card → ℝ := fun j => -((φraw j).linear (Pi.single 1 1))
  let rRaw : Fin Hfin.card → ℝ := fun j => Real.sqrt (aRaw j ^ 2 + bRaw j ^ 2)
  have hφraw_lin : ∀ (j : Fin Hfin.card) (v : Fin 2 → ℝ),
      (φraw j).linear v = -(aRaw j * v 0 + bRaw j * v 1) := fun j v => by
    have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, aRaw, bRaw]; ring
  have hrRaw_pos : ∀ j : Fin Hfin.card, 0 < rRaw j := fun j => by
    apply Real.sqrt_pos.mpr
    by_contra hle; push Not at hle
    have ha0 : aRaw j = 0 := by nlinarith [sq_nonneg (aRaw j), sq_nonneg (bRaw j)]
    have hb0 : bRaw j = 0 := by nlinarith [sq_nonneg (aRaw j), sq_nonneg (bRaw j)]
    obtain ⟨p, hpF⟩ := (hFraw_facet j).2.1
    have hp0 : φraw j p = 0 := ((hφraw j).2 ▸ hpF).2
    have hconst : ∀ z ∈ K₀, φraw j z = 0 := fun z hz => by
      have h1 := (φraw j).map_vadd p (z - p)
      simp only [vadd_eq_add, sub_add_cancel, hφraw_lin, ha0, hb0, zero_mul, add_zero, neg_zero, hp0] at h1
      exact h1
    exact (hFraw_facet j).2.2.1 (Set.Subset.antisymm (hFraw_facet j).1 fun z hz => (hφraw j).2 ▸ ⟨hz, hconst z hz⟩)
  let uRaw : Fin Hfin.card → (Fin 2 → ℝ) := fun j k => if k = 0 then aRaw j / rRaw j else bRaw j / rRaw j
  have huRaw_unit : ∀ j, uRaw j 0 ^ 2 + uRaw j 1 ^ 2 = 1 := fun j => by
    have hrne : rRaw j ≠ 0 := ne_of_gt (hrRaw_pos j)
    have hsq : rRaw j ^ 2 = aRaw j ^ 2 + bRaw j ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [uRaw, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hrne)]
  have hφraw_dot : ∀ (j : Fin Hfin.card) (v : Fin 2 → ℝ),
      (φraw j).linear v = -rRaw j * (uRaw j 0 * v 0 + uRaw j 1 * v 1) := fun j v => by
    have hrne : rRaw j ≠ 0 := ne_of_gt (hrRaw_pos j)
    rw [hφraw_lin]
    simp only [uRaw, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    field_simp [hrne]
  have huRaw_inj : Function.Injective uRaw := by
    intro i j hEq
    have hFi_eq : Fraw i = Fraw j := by
      have hratio : ∀ z ∈ K₀, φraw i z / rRaw i - φraw j z / rRaw j =
          φraw i q₀ / rRaw i - φraw j q₀ / rRaw j := fun z _ => by
        have h1 := (φraw i).map_vadd q₀ (z - q₀); have h2 := (φraw j).map_vadd q₀ (z - q₀)
        simp only [vadd_eq_add, sub_add_cancel, hφraw_dot, hEq] at h1 h2
        have hri : rRaw i ≠ 0 := ne_of_gt (hrRaw_pos i)
        have hrj : rRaw j ≠ 0 := ne_of_gt (hrRaw_pos j)
        rw [h1, h2]; field_simp [hri, hrj]; ring
      obtain ⟨pi, hpi⟩ := (hFraw_facet i).2.1
      obtain ⟨pj, hpj⟩ := (hFraw_facet j).2.1
      have hpi0 : φraw i pi = 0 := ((hφraw i).2 ▸ hpi).2
      have hpj0 : φraw j pj = 0 := ((hφraw j).2 ▸ hpj).2
      have h1 := hratio pi ((hFraw_facet i).1 hpi)
      have h2 := hratio pj ((hFraw_facet j).1 hpj)
      rw [hpi0, zero_div, zero_sub] at h1
      rw [hpj0, zero_div, sub_zero] at h2
      have hc0 : φraw i q₀ / rRaw i - φraw j q₀ / rRaw j = 0 := by
        have hnn1 : 0 ≤ φraw j pi / rRaw j := div_nonneg ((hφraw j).1 pi ((hFraw_facet i).1 hpi)) (le_of_lt (hrRaw_pos j))
        have hnn2 : 0 ≤ φraw i pj / rRaw i := div_nonneg ((hφraw i).1 pj ((hFraw_facet j).1 hpj)) (le_of_lt (hrRaw_pos i))
        linarith
      ext z; rw [(hφraw i).2, (hφraw j).2]; constructor
      · rintro ⟨hz, hi0⟩
        have h3 := hratio z hz; rw [hi0, zero_div, zero_sub, hc0] at h3
        have : φraw j z / rRaw j = 0 := by linarith
        exact ⟨hz, (div_eq_zero_iff.mp this).resolve_right (ne_of_gt (hrRaw_pos j))⟩
      · rintro ⟨hz, hj0⟩
        have h3 := hratio z hz; rw [hj0, zero_div, sub_zero, hc0] at h3
        exact ⟨hz, (div_eq_zero_iff.mp h3).resolve_right (ne_of_gt (hrRaw_pos i))⟩
    exact eH.symm.injective (Subtype.ext hFi_eq)
  -- Angles θRaw j := Complex.arg ⟨uRaw j 0, uRaw j 1⟩ ∈ (-π, π]
  let zOf : Fin Hfin.card → ℂ := fun j => ⟨uRaw j 0, uRaw j 1⟩
  have hzOf_norm : ∀ j, ‖zOf j‖ = 1 := fun j => by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [zOf, ← sq, huRaw_unit j, Real.sqrt_one]
  let θRaw : Fin Hfin.card → ℝ := fun j => Complex.arg (zOf j)
  have huRaw_cos_sin : ∀ j, uRaw j 0 = Real.cos (θRaw j) ∧ uRaw j 1 = Real.sin (θRaw j) := fun j => by
    have hne : zOf j ≠ 0 := by intro h0; have := hzOf_norm j; rw [h0, norm_zero] at this; norm_num at this
    have h1 : Real.cos (θRaw j) = (zOf j).re / ‖zOf j‖ := Complex.cos_arg hne
    have h2 : Real.sin (θRaw j) = (zOf j).im / ‖zOf j‖ := Complex.sin_arg (zOf j)
    rw [hzOf_norm j, div_one] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hθRaw_inj : Function.Injective θRaw := fun i j hEq => by
    apply huRaw_inj; ext k; fin_cases k
    · change uRaw i 0 = uRaw j 0; rw [(huRaw_cos_sin i).1, (huRaw_cos_sin j).1, hEq]
    · change uRaw i 1 = uRaw j 1; rw [(huRaw_cos_sin i).2, (huRaw_cos_sin j).2, hEq]
  -- Sort facets in strictly increasing order of θRaw!
  let m : ℕ := Hfin.card
  let Θset : Finset ℝ := Finset.univ.image θRaw
  have hΘcard : Θset.card = m := by
    dsimp only [Θset, m]
    rw [Finset.card_image_of_injective Finset.univ hθRaw_inj, Finset.card_univ, Fintype.card_fin]
  let ord := Θset.orderEmbOfFin hΘcard
  have hex_idx : ∀ j : Fin m, ∃ i : Fin Hfin.card, θRaw i = ord j := fun j => by
    have hmem : ord j ∈ Θset := Θset.orderEmbOfFin_mem hΘcard j
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := fun j₁ j₂ hEq =>
    ord.injective ((hidx j₁).symm.trans (congrArg θRaw hEq |>.trans (hidx j₂)))
  have hidx_bij : Function.Bijective idx := (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩
  let F : Fin m → Set (Fin 2 → ℝ) := fun j => Fraw (idx j)
  let φ : Fin m → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun j => φraw (idx j)
  let u : Fin m → (Fin 2 → ℝ) := fun j => uRaw (idx j)
  let rF : Fin m → ℝ := fun j => rRaw (idx j)
  let θ : Fin m → ℝ := fun j => ord j
  have hθ_strict : StrictMono θ := ord.strictMono
  have hθ_range : ∀ j, -Real.pi < θ j ∧ θ j ≤ Real.pi := fun j => by
    rw [show θ j = θRaw (idx j) from (hidx j).symm]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hu_cs : ∀ j, u j 0 = Real.cos (θ j) ∧ u j 1 = Real.sin (θ j) := fun j => by
    rw [show θ j = θRaw (idx j) from (hidx j).symm]; exact huRaw_cos_sin (idx j)
  have hφ_dot : ∀ (j : Fin m) (v : Fin 2 → ℝ),
      (φ j).linear v = -rF j * (u j 0 * v 0 + u j 1 * v 1) := fun j v => hφraw_dot (idx j) v
  have hrF_pos : ∀ j, 0 < rF j := fun j => hrRaw_pos (idx j)
  have hK₀_eq : K₀ = {x | ∀ j : Fin m, 0 ≤ φ j x} := by
    rw [hK₀_eq_raw]; ext x; simp only [Set.mem_ofPred_eq]; constructor
    · exact fun h j => h (idx j)
    · intro h i; obtain ⟨j, rfl⟩ := hidx_bij.2 i; exact h j
  -- Show m ≥ 1 (so Fin m is nonempty!) and define cyclic gaps g : ℕ → ℝ!
  have hm_pos : 1 ≤ m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    have hK₀_univ : K₀ = Set.univ := by
      rw [hK₀_eq]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j; exact False.elim (by have := j.2; omega)
    obtain ⟨R, hR⟩ := hK₀_body.2.1.isBounded.subset_closedBall 0
    have hle := hR (hK₀_univ.symm ▸ Set.mem_univ (fun _ : Fin 2 => R + 1))
    simp only [Metric.mem_closedBall, dist_zero_right] at hle
    have hR0 : 0 ≤ R := by have := hR (hK₀_univ.symm ▸ Set.mem_univ 0); simpa using this
    have h1 : |R + 1| ≤ ‖(fun _ : Fin 2 => R + 1)‖ := norm_le_pi_norm (fun _ : Fin 2 => R + 1) 0
    rw [abs_of_pos (by linarith)] at h1; linarith
  -- Extend θ periodically to θext : ℕ → ℝ: θext k = θ ⟨k % m, _⟩ + 2π * (k / m)
  let θext : ℕ → ℝ := fun k => θ ⟨k % m, Nat.mod_lt k (by omega)⟩ + 2 * Real.pi * ((k / m : ℕ) : ℝ)
  have hθext_lt : ∀ k : ℕ, θext k < θext (k + 1) := fun k => by
    by_cases hlast : k % m + 1 < m
    · have hdiv : (k + 1) / m = k / m := by
        have h1 : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have h2 : k + 1 = m * (k / m) + (k % m + 1) := by omega
        rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlast, add_zero]
      have hmod : (k + 1) % m = k % m + 1 := by
        have h1 : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have h2 : k + 1 = m * (k / m) + (k % m + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
      dsimp only [θext]; rw [hdiv]
      have hlt : θ ⟨k % m, Nat.mod_lt k (by omega)⟩ < θ ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩ :=
        hθ_strict (by change k % m < (k + 1) % m; omega)
      linarith
    · have hklt : k % m < m := Nat.mod_lt k (by omega)
      have hmod_eq : k % m = m - 1 := by omega
      have hmul_eq : k + 1 = m * (k / m + 1) := by
        rw [Nat.mul_add, mul_one]
        have hdm := Nat.div_add_mod k m
        omega
      have hdiv : (k + 1) / m = k / m + 1 := by
        rw [hmul_eq, Nat.mul_div_right _ (by omega)]
      have hmod0 : (k + 1) % m = 0 := by
        rw [hmul_eq, Nat.mul_mod_right]
      dsimp only [θext]; rw [hdiv]; push_cast
      have hlo := (hθ_range ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩).1
      have hhi := (hθ_range ⟨k % m, Nat.mod_lt k (by omega)⟩).2
      linarith
  have hθext_per : ∀ k : ℕ, θext (k + m) = θext k + 2 * Real.pi := fun k => by
    dsimp only [θext]
    have h1 : (k + m) % m = k % m := Nat.add_mod_right k m
    have h2 : (k + m) / m = k / m + 1 := Nat.add_div_right k (by omega)
    simp only [h1, h2, Nat.cast_add, Nat.cast_one]; ring
  have hθext_cs : ∀ k : ℕ,
      Real.cos (θext k) = u ⟨k % m, Nat.mod_lt k (by omega)⟩ 0 ∧
      Real.sin (θext k) = u ⟨k % m, Nat.mod_lt k (by omega)⟩ 1 := fun k => by
    dsimp only [θext]
    rw [show 2 * Real.pi * ((k / m : ℕ) : ℝ) = ((k / m : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact ⟨(hu_cs _).1.symm, (hu_cs _).2.symm⟩
  let g : ℕ → ℝ := fun k => θext (k + 1) - θext k
  have hg_per : ∀ k, g (k + m) = g k := fun k => by
    dsimp only [g]; rw [show k + m + 1 = (k + 1) + m by omega, hθext_per, hθext_per]; ring
  have hg_pos : ∀ k, 0 < g k := fun k => sub_pos.mpr (hθext_lt k)
  have hg_sum : ∑ j ∈ Finset.range m, g j = 2 * Real.pi := by
    have htel := Finset.sum_range_sub θext m
    have h0 : θext m = θext 0 + 2 * Real.pi := by simpa using hθext_per 0
    dsimp only [g]; linarith
  -- Every cyclic gap g k < π (otherwise K₀ contains an infinite ray, contradicting compactness!)
  have hg_lt : ∀ k, g k < Real.pi := fun k => by
    by_contra hge; push Not at hge
    let α : ℝ := θext k + g k / 2
    let v : Fin 2 → ℝ := fun i => if i = 0 then Real.cos α else Real.sin α
    have hdot_le0 : ∀ j : Fin m, u j 0 * v 0 + u j 1 * v 1 ≤ 0 := fun j => by
      -- Pick representative k' of j in [k + 1, k + m] so θext (k + 1) ≤ θext k' ≤ θext (k + m)
      let d := (j.val + m - (k + 1) % m) % m
      let k' := k + 1 + d
      have hk'_mod : k' % m = j.val := by
        have h2 : (k + 1) % m < m := Nat.mod_lt _ (by omega)
        dsimp only [k', d]
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hk'_lo : k + 1 ≤ k' := by omega
      have hk'_hi : k' ≤ k + m := by have : d < m := Nat.mod_lt _ (by omega); omega
      have hθext_mono : Monotone θext := strictMono_nat_of_lt_succ hθext_lt |>.monotone
      have hlo : θext (k + 1) ≤ θext k' := hθext_mono hk'_lo
      have hhi : θext k' ≤ θext (k + m) := hθext_mono hk'_hi
      rw [hθext_per k] at hhi
      have hcs := hθext_cs k'
      have hfin_eq : (⟨k' % m, Nat.mod_lt k' (by omega)⟩ : Fin m) = j := Fin.ext hk'_mod
      rw [hfin_eq] at hcs
      have hdot : u j 0 * v 0 + u j 1 * v 1 = Real.cos (θext k' - α) := by
        simp only [v, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, ← hcs.1, ← hcs.2, Real.cos_sub]
      rw [hdot]
      have hdiff_lo : Real.pi / 2 ≤ θext k' - α := by dsimp only [α, g]; linarith
      have hdiff_hi : θext k' - α ≤ 3 * Real.pi / 2 := by dsimp only [α, g]; linarith
      have hcos_eq : Real.cos (θext k' - α) = -Real.cos ((θext k' - α) - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg]
      rw [hcos_eq]
      have hnn : 0 ≤ Real.cos ((θext k' - α) - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    have hray : ∀ t : ℝ, 0 ≤ t → q₀ + t • v ∈ K₀ := fun t ht => by
      rw [hK₀_eq]; intro j
      have h1 := (φ j).map_vadd q₀ (t • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
      rw [add_comm (t • v) q₀, hφ_dot] at h1; rw [h1]
      have hnn1 : 0 ≤ φ j q₀ := (hφraw (idx j)).1 q₀ hq₀K₀
      have hnn2 : 0 ≤ -rF j * (u j 0 * v 0 + u j 1 * v 1) := by nlinarith [hrF_pos j, hdot_le0 j]
      have hnn3 : 0 ≤ t * (-rF j * (u j 0 * v 0 + u j 1 * v 1)) := mul_nonneg ht hnn2
      linarith
    obtain ⟨R, hR⟩ := hK₀_body.2.1.isBounded.subset_closedBall q₀
    have hR0 : 0 ≤ R := by have := hR hq₀K₀; simpa using this
    have hv_norm : 1 / 2 ≤ ‖v‖ := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        simp only [v, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; exact Real.cos_sq_add_sin_sq α
      have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
      have h2 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
      have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
        have a0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
        have a1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      have hsq2 : (1 / 2 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by linarith
      nlinarith [norm_nonneg v]
    have hle := hR (hray (2 * (R + 1)) (by linarith))
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (R + 1))] at hle
    nlinarith
  have hm3 : 3 ≤ m := by
    have hlt : ∑ j ∈ Finset.range m, g j < ∑ _j ∈ Finset.range m, Real.pi :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j _ => hg_lt j
    rw [hg_sum] at hlt; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hm_gt2 : (2 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have : 2 < m := by exact_mod_cast hm_gt2
    omega
  -- Check ¬ (m = 4 ∧ ∀ j, g j + g (j + 1) = π), else K₀ is a parallelogram!
  have hNotPar_g : ¬ (m = 4 ∧ ∀ j : ℕ, g j + g (j + 1) = Real.pi) := by
    rintro ⟨hm4, hgp⟩
    apply hK₀_notPar
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let j2 : Fin m := ⟨2, by omega⟩
    let j3 : Fin m := ⟨3, by omega⟩
    have hθ2 : θext 2 = θext 0 + Real.pi := by have := hgp 0; dsimp only [g] at this; linarith
    have hθ3 : θext 3 = θext 1 + Real.pi := by have := hgp 1; dsimp only [g] at this; linarith
    have hu2 : u j2 = -u j0 := by
      have h0 := hθext_cs 0; have h2 := hθext_cs 2
      have h0' : (⟨0 % m, Nat.mod_lt 0 (by omega)⟩ : Fin m) = j0 := Fin.ext (by simp [j0])
      have h2' : (⟨2 % m, Nat.mod_lt 2 (by omega)⟩ : Fin m) = j2 := Fin.ext (by simp [j2, hm4])
      rw [h0'] at h0; rw [h2'] at h2
      ext k; fin_cases k
      · change u j2 0 = -u j0 0; rw [← h2.1, ← h0.1, hθ2, Real.cos_add_pi]
      · change u j2 1 = -u j0 1; rw [← h2.2, ← h0.2, hθ2, Real.sin_add_pi]
    have hu3 : u j3 = -u j1 := by
      have h1 := hθext_cs 1; have h3 := hθext_cs 3
      have h1' : (⟨1 % m, Nat.mod_lt 1 (by omega)⟩ : Fin m) = j1 := Fin.ext (by simp [j1, hm4])
      have h3' : (⟨3 % m, Nat.mod_lt 3 (by omega)⟩ : Fin m) = j3 := Fin.ext (by simp [j3, hm4])
      rw [h1'] at h1; rw [h3'] at h3
      ext k; fin_cases k
      · change u j3 0 = -u j1 0; rw [← h3.1, ← h1.1, hθ3, Real.cos_add_pi]
      · change u j3 1 = -u j1 1; rw [← h3.2, ← h1.2, hθ3, Real.sin_add_pi]
    -- Show φ j2 is a constant minus (rF j2 / rF j0) * φ j0, and similarly for j3 and j1!
    have hsum02 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ z : Fin 2 → ℝ, φ j2 z / rF j2 = C0 - φ j0 z / rF j0 := by
      let C0 := φ j0 q₀ / rF j0 + φ j2 q₀ / rF j2
      have hC0_eq : ∀ z : Fin 2 → ℝ, φ j2 z / rF j2 = C0 - φ j0 z / rF j0 := fun z => by
        have h1 := (φ j0).map_vadd q₀ (z - q₀); have h2 := (φ j2).map_vadd q₀ (z - q₀)
        simp only [vadd_eq_add, sub_add_cancel, hφ_dot, hu2, Pi.neg_apply] at h1 h2
        have hr0 : rF j0 ≠ 0 := ne_of_gt (hrF_pos j0); have hr2 : rF j2 ≠ 0 := ne_of_gt (hrF_pos j2)
        dsimp only [C0]; rw [h1, h2]; field_simp [hr0, hr2]; ring
      have hC0_pos : 0 < C0 := by
        obtain ⟨p0, hp0⟩ := (hFraw_facet (idx j0)).2.1
        obtain ⟨p2, hp2⟩ := (hFraw_facet (idx j2)).2.1
        have hp00 : φ j0 p0 = 0 := ((hφraw (idx j0)).2 ▸ hp0).2
        have hp20 : φ j2 p2 = 0 := ((hφraw (idx j2)).2 ▸ hp2).2
        have h1 := hC0_eq p0; rw [hp00, zero_div, sub_zero] at h1
        have hnn : 0 ≤ C0 := h1 ▸ div_nonneg ((hφraw (idx j2)).1 p0 ((hFraw_facet (idx j0)).1 hp0)) (le_of_lt (hrF_pos j2))
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso
          have hall0 : ∀ z ∈ K₀, φ j0 z = 0 := fun z hz => by
            have h2 := hC0_eq z; rw [← h0, zero_sub] at h2
            have hn0 : 0 ≤ φ j0 z / rF j0 := div_nonneg ((hφraw (idx j0)).1 z hz) (le_of_lt (hrF_pos j0))
            have hn2 : 0 ≤ φ j2 z / rF j2 := div_nonneg ((hφraw (idx j2)).1 z hz) (le_of_lt (hrF_pos j2))
            have hq0 : φ j0 z / rF j0 = 0 := by linarith
            exact (div_eq_zero_iff.mp hq0).resolve_right (ne_of_gt (hrF_pos j0))
          exact (hFraw_facet (idx j0)).2.2.1 (Set.Subset.antisymm (hFraw_facet (idx j0)).1 fun z hz =>
            (hφraw (idx j0)).2 ▸ ⟨hz, hall0 z hz⟩)
        · exact hpos
      exact ⟨C0, hC0_pos, hC0_eq⟩
    have hsum13 : ∃ C1 : ℝ, 0 < C1 ∧ ∀ z : Fin 2 → ℝ, φ j3 z / rF j3 = C1 - φ j1 z / rF j1 := by
      let C1 := φ j1 q₀ / rF j1 + φ j3 q₀ / rF j3
      have hC1_eq : ∀ z : Fin 2 → ℝ, φ j3 z / rF j3 = C1 - φ j1 z / rF j1 := fun z => by
        have h1 := (φ j1).map_vadd q₀ (z - q₀); have h2 := (φ j3).map_vadd q₀ (z - q₀)
        simp only [vadd_eq_add, sub_add_cancel, hφ_dot, hu3, Pi.neg_apply] at h1 h2
        have hr1 : rF j1 ≠ 0 := ne_of_gt (hrF_pos j1); have hr3 : rF j3 ≠ 0 := ne_of_gt (hrF_pos j3)
        dsimp only [C1]; rw [h1, h2]; field_simp [hr1, hr3]; ring
      have hC1_pos : 0 < C1 := by
        obtain ⟨p1, hp1⟩ := (hFraw_facet (idx j1)).2.1
        have hp10 : φ j1 p1 = 0 := ((hφraw (idx j1)).2 ▸ hp1).2
        have h1 := hC1_eq p1; rw [hp10, zero_div, sub_zero] at h1
        have hnn : 0 ≤ C1 := h1 ▸ div_nonneg ((hφraw (idx j3)).1 p1 ((hFraw_facet (idx j1)).1 hp1)) (le_of_lt (hrF_pos j3))
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exfalso
          have hall0 : ∀ z ∈ K₀, φ j1 z = 0 := fun z hz => by
            have h2 := hC1_eq z; rw [← h0, zero_sub] at h2
            have hn1 : 0 ≤ φ j1 z / rF j1 := div_nonneg ((hφraw (idx j1)).1 z hz) (le_of_lt (hrF_pos j1))
            have hn3 : 0 ≤ φ j3 z / rF j3 := div_nonneg ((hφraw (idx j3)).1 z hz) (le_of_lt (hrF_pos j3))
            exact (div_eq_zero_iff.mp (by linarith : φ j1 z / rF j1 = 0)).resolve_right (ne_of_gt (hrF_pos j1))
          exact (hFraw_facet (idx j1)).2.2.1 (Set.Subset.antisymm (hFraw_facet (idx j1)).1 fun z hz =>
            (hφraw (idx j1)).2 ▸ ⟨hz, hall0 z hz⟩)
        · exact hpos
      exact ⟨C1, hC1_pos, hC1_eq⟩
    obtain ⟨C0, hC0_pos, hC0_eq⟩ := hsum02
    obtain ⟨C1, hC1_pos, hC1_eq⟩ := hsum13
    -- Build invertible affine map Ψ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) mapping K₀ onto unitCube 2!
    let Ψ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun z k => if k = 0 then φ j0 z / (rF j0 * C0) else φ j1 z / (rF j1 * C1)
        linear :=
          { toFun := fun v k => if k = 0 then (φ j0).linear v / (rF j0 * C0) else (φ j1).linear v / (rF j1 * C1)
            map_add' := fun a b => by ext k; by_cases hk : k = 0 <;> simp [hk, map_add, add_div]
            map_smul' := fun c a => by ext k; by_cases hk : k = 0 <;> simp [hk, map_smul, mul_div_assoc] }
        map_vadd' := fun z v => by
          ext k; simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          split_ifs
          · have h1 := (φ j0).map_vadd z v; simp only [vadd_eq_add] at h1; rw [h1, add_div]
          · have h1 := (φ j1).map_vadd z v; simp only [vadd_eq_add] at h1; rw [h1, add_div] }
    have hΨ_inj : Function.Injective Ψ := by
      intro x y hEq
      have h0 : (φ j0).linear (x - y) = 0 := by
        have h := congrFun hEq 0; simp only [Ψ, AffineMap.coe_mk, ↓reduceIte] at h
        have h1 := (φ j0).map_vadd y (x - y); simp only [vadd_eq_add, sub_add_cancel] at h1
        have hpos : rF j0 * C0 ≠ 0 := ne_of_gt (mul_pos (hrF_pos j0) hC0_pos)
        have h2 := (div_left_inj' hpos).mp h; linarith
      have h1 : (φ j1).linear (x - y) = 0 := by
        have h := congrFun hEq 1; simp only [Ψ, AffineMap.coe_mk, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h
        have h2 := (φ j1).map_vadd y (x - y); simp only [vadd_eq_add, sub_add_cancel] at h2
        have hpos : rF j1 * C1 ≠ 0 := ne_of_gt (mul_pos (hrF_pos j1) hC1_pos)
        have h3 := (div_left_inj' hpos).mp h; linarith
      rw [hφ_dot] at h0 h1
      have hd0 : u j0 0 * (x - y) 0 + u j0 1 * (x - y) 1 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (ne_of_gt (hrF_pos j0)))
      have hd1 : u j1 0 * (x - y) 0 + u j1 1 * (x - y) 1 = 0 :=
        (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (ne_of_gt (hrF_pos j1)))
      -- Determinant u j0 0 * u j1 1 - u j0 1 * u j1 0 = sin (θ j1 - θ j0) = sin (g 0) > 0!
      have hdet : u j0 0 * u j1 1 - u j0 1 * u j1 0 = Real.sin (g 0) := by
        have hc0 := hθext_cs 0; have hc1 := hθext_cs 1
        have h0' : (⟨0 % m, Nat.mod_lt 0 (by omega)⟩ : Fin m) = j0 := Fin.ext (by simp [j0])
        have h1' : (⟨1 % m, Nat.mod_lt 1 (by omega)⟩ : Fin m) = j1 := Fin.ext (by simp [j1, hm4])
        rw [h0'] at hc0; rw [h1'] at hc1
        rw [← hc0.1, ← hc0.2, ← hc1.1, ← hc1.2, show g 0 = θext 1 - θext 0 from rfl, Real.sin_sub]
        ring
      have hsin_pos : 0 < Real.sin (g 0) := Real.sin_pos_of_pos_of_lt_pi (hg_pos 0) (hg_lt 0)
      have hcr0 : (u j0 0 * u j1 1 - u j0 1 * u j1 0) * (x - y) 0 =
          u j1 1 * (u j0 0 * (x - y) 0 + u j0 1 * (x - y) 1) -
          u j0 1 * (u j1 0 * (x - y) 0 + u j1 1 * (x - y) 1) := by ring
      have hcr1 : (u j0 0 * u j1 1 - u j0 1 * u j1 0) * (x - y) 1 =
          u j0 0 * (u j1 0 * (x - y) 0 + u j1 1 * (x - y) 1) -
          u j1 0 * (u j0 0 * (x - y) 0 + u j0 1 * (x - y) 1) := by ring
      rw [hdet, hd0, hd1, mul_zero, mul_zero, sub_self] at hcr0 hcr1
      have hx0 : (x - y) 0 = 0 := (mul_eq_zero.mp hcr0).resolve_left (ne_of_gt hsin_pos)
      have hx1 : (x - y) 1 = 0 := (mul_eq_zero.mp hcr1).resolve_left (ne_of_gt hsin_pos)
      ext k; fin_cases k
      · change x 0 = y 0; simp only [Pi.sub_apply] at hx0; linarith
      · change x 1 = y 1; simp only [Pi.sub_apply] at hx1; linarith
    have hΨ_surj : Function.Surjective Ψ := by
      -- Linear part of Ψ is an injective endomorphism of finite-dimensional Fin 2 → ℝ, hence bijective!
      have hlin_inj : Function.Injective Ψ.linear := fun u₁ u₂ h => by
        have h1 := Ψ.map_vadd 0 u₁; have h2 := Ψ.map_vadd 0 u₂
        simp only [vadd_eq_add, add_zero] at h1 h2; exact hΨ_inj (by rw [h1, h2, h])
      let ΨL : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofInjectiveEndo Ψ.linear hlin_inj
      intro y
      refine ⟨ΨL.symm (y - Ψ 0), ?_⟩
      have h1 := Ψ.map_vadd 0 (ΨL.symm (y - Ψ 0))
      simp only [vadd_eq_add, add_zero] at h1
      change Ψ (ΨL.symm (y - Ψ 0)) = y
      rw [h1]; change ΨL (ΨL.symm (y - Ψ 0)) + Ψ 0 = y
      rw [ΨL.apply_symm_apply, sub_add_cancel]
    have hΨ_img : Ψ '' K₀ = unitCube 2 := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩ k
        have hz0 : 0 ≤ φ j0 z := (hK₀_eq ▸ hz) j0
        have hz1 : 0 ≤ φ j1 z := (hK₀_eq ▸ hz) j1
        have hz2 : 0 ≤ φ j2 z := (hK₀_eq ▸ hz) j2
        have hz3 : 0 ≤ φ j3 z := (hK₀_eq ▸ hz) j3
        fin_cases k
        · simp only [Ψ, AffineMap.coe_mk, ↓reduceIte, Set.mem_Icc]
          have hpos0 : 0 < rF j0 * C0 := mul_pos (hrF_pos j0) hC0_pos
          have hleC0 : φ j0 z / rF j0 ≤ C0 := by
            have := hC0_eq z; have hnn : 0 ≤ φ j2 z / rF j2 := div_nonneg hz2 (le_of_lt (hrF_pos j2)); linarith
          refine ⟨div_nonneg hz0 (le_of_lt hpos0), (div_le_one hpos0).mpr ?_⟩
          have := (div_le_iff₀ (hrF_pos j0)).mp hleC0; linarith
        · simp only [Ψ, AffineMap.coe_mk, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_Icc]
          have hpos1 : 0 < rF j1 * C1 := mul_pos (hrF_pos j1) hC1_pos
          have hleC1 : φ j1 z / rF j1 ≤ C1 := by
            have := hC1_eq z; have hnn : 0 ≤ φ j3 z / rF j3 := div_nonneg hz3 (le_of_lt (hrF_pos j3)); linarith
          refine ⟨div_nonneg hz1 (le_of_lt hpos1), (div_le_one hpos1).mpr ?_⟩
          have := (div_le_iff₀ (hrF_pos j1)).mp hleC1; linarith
      · intro hy
        obtain ⟨z, rfl⟩ := hΨ_surj y
        refine ⟨z, ?_, rfl⟩
        rw [hK₀_eq]; intro j
        have hy0 := hy 0; have hy1 := hy 1
        simp only [Ψ, AffineMap.coe_mk, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Set.mem_Icc] at hy0 hy1
        have hpos0 : 0 < rF j0 * C0 := mul_pos (hrF_pos j0) hC0_pos
        have hpos1 : 0 < rF j1 * C1 := mul_pos (hrF_pos j1) hC1_pos
        have hjlt : j.val < 4 := by have := j.2; omega
        interval_cases hjv : j.val
        · have hjEq : j = j0 := Fin.ext hjv; rw [hjEq]
          exact (div_nonneg_iff.mp hy0.1).elim (fun h => h.1) (fun h => by linarith)
        · have hjEq : j = j1 := Fin.ext hjv; rw [hjEq]
          exact (div_nonneg_iff.mp hy1.1).elim (fun h => h.1) (fun h => by linarith)
        · have hjEq : j = j2 := Fin.ext hjv; rw [hjEq]
          have hle : φ j0 z ≤ rF j0 * C0 := (div_le_one hpos0).mp hy0.2
          have hle2 : φ j0 z / rF j0 ≤ C0 := (div_le_iff₀ (hrF_pos j0)).mpr (by linarith)
          have hnn : 0 ≤ φ j2 z / rF j2 := by linarith [hC0_eq z]
          exact (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith [hrF_pos j2])
        · have hjEq : j = j3 := Fin.ext hjv; rw [hjEq]
          have hle : φ j1 z ≤ rF j1 * C1 := (div_le_one hpos1).mp hy1.2
          have hle2 : φ j1 z / rF j1 ≤ C1 := (div_le_iff₀ (hrF_pos j1)).mpr (by linarith)
          have hnn : 0 ≤ φ j3 z / rF j3 := by linarith [hC1_eq z]
          exact (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith [hrF_pos j3])
    exact (isParallelotope_image_of_injOn Ψ hΨ_inj.injOn).mp (hΨ_img ▸ isParallelotope_unitCube 2)
  -- Step 3: At any vertex x of K₀, all active facets lie in a cyclically adjacent pair {j, (j+1)%m}!
  have hvertex_adj : ∀ x, IsVertex K₀ x →
      ∃ j : ℕ, j < m ∧ ∀ i : Fin m, φ i x = 0 → i.val = j ∨ i.val = (j + 1) % m := by
    intro x hxV
    -- First show: if a ≠ b are active at x, no c can lie strictly inside the short arc between a and b!
    have hno_between : ∀ (k₁ k₂ k₃ : ℕ), k₁ < k₂ → k₂ < k₃ → θext k₃ - θext k₁ < Real.pi →
        φ ⟨k₁ % m, Nat.mod_lt _ (by omega)⟩ x = 0 →
        φ ⟨k₃ % m, Nat.mod_lt _ (by omega)⟩ x = 0 → False := by
      intro k₁ k₂ k₃ h12 h23 hlt_pi hφ1 hφ3
      let i₁ : Fin m := ⟨k₁ % m, Nat.mod_lt _ (by omega)⟩
      let i₂ : Fin m := ⟨k₂ % m, Nat.mod_lt _ (by omega)⟩
      let i₃ : Fin m := ⟨k₃ % m, Nat.mod_lt _ (by omega)⟩
      have hθext_s : StrictMono θext := strictMono_nat_of_lt_succ hθext_lt
      have hα12 : 0 < θext k₂ - θext k₁ := sub_pos.mpr (hθext_s h12)
      have hα23 : 0 < θext k₃ - θext k₂ := sub_pos.mpr (hθext_s h23)
      have hα13 : 0 < θext k₃ - θext k₁ := sub_pos.mpr (hθext_s (lt_trans h12 h23))
      have hs12 : 0 < Real.sin (θext k₂ - θext k₁) := Real.sin_pos_of_pos_of_lt_pi hα12 (by linarith)
      have hs23 : 0 < Real.sin (θext k₃ - θext k₂) := Real.sin_pos_of_pos_of_lt_pi hα23 (by linarith)
      have hs13 : 0 < Real.sin (θext k₃ - θext k₁) := Real.sin_pos_of_pos_of_lt_pi hα13 hlt_pi
      -- Key trig identity: sin(α₃ - α₁) • u i₂ = sin(α₃ - α₂) • u i₁ + sin(α₂ - α₁) • u i₃!
      have hlin_u : ∀ c : Fin 2,
          Real.sin (θext k₃ - θext k₁) * u i₂ c =
            Real.sin (θext k₃ - θext k₂) * u i₁ c + Real.sin (θext k₂ - θext k₁) * u i₃ c := fun c => by
        have hc1 := hθext_cs k₁; have hc2 := hθext_cs k₂; have hc3 := hθext_cs k₃
        fin_cases c
        · change Real.sin (θext k₃ - θext k₁) * u i₂ 0 =
              Real.sin (θext k₃ - θext k₂) * u i₁ 0 + Real.sin (θext k₂ - θext k₁) * u i₃ 0
          rw [← hc1.1, ← hc2.1, ← hc3.1, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
        · change Real.sin (θext k₃ - θext k₁) * u i₂ 1 =
              Real.sin (θext k₃ - θext k₂) * u i₁ 1 + Real.sin (θext k₂ - θext k₁) * u i₃ 1
          rw [← hc1.2, ← hc2.2, ← hc3.2, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      -- For every z ∈ F i₂, z = x, contradicting affineDim (F i₂) = 1!
      have hF2_sing : ∀ z ∈ F i₂, z = x := fun z hzF => by
        have hzK : z ∈ K₀ := (hFraw_facet (idx i₂)).1 hzF
        have hφ2z : φ i₂ z = 0 := ((Set.ext_iff.mp (hφraw (idx i₂)).2 z).mp hzF).2
        have hdot : ∀ i : Fin m, u i 0 * (z - x) 0 + u i 1 * (z - x) 1 = (φ i x - φ i z) / rF i := fun i => by
          have h1 := (φ i).map_vadd x (z - x)
          simp only [vadd_eq_add, sub_add_cancel, hφ_dot] at h1
          have hne : rF i ≠ 0 := ne_of_gt (hrF_pos i)
          rw [h1]; field_simp [hne]; ring
        have hd1_le : u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1 ≤ 0 := by
          rw [hdot i₁, hφ1, zero_sub, neg_div]; linarith [div_nonneg ((hφraw (idx i₁)).1 z hzK) (le_of_lt (hrF_pos i₁))]
        have hd3_le : u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1 ≤ 0 := by
          rw [hdot i₃, hφ3, zero_sub, neg_div]; linarith [div_nonneg ((hφraw (idx i₃)).1 z hzK) (le_of_lt (hrF_pos i₃))]
        have hd2_ge : 0 ≤ u i₂ 0 * (z - x) 0 + u i₂ 1 * (z - x) 1 := by
          rw [hdot i₂, hφ2z, sub_zero]; exact div_nonneg ((hφraw (idx i₂)).1 x hxV.1) (le_of_lt (hrF_pos i₂))
        have hcomb : Real.sin (θext k₃ - θext k₁) * (u i₂ 0 * (z - x) 0 + u i₂ 1 * (z - x) 1) =
            Real.sin (θext k₃ - θext k₂) * (u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1) +
            Real.sin (θext k₂ - θext k₁) * (u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1) := by
          have h0 := hlin_u 0; have h1 := hlin_u 1
          calc Real.sin (θext k₃ - θext k₁) * (u i₂ 0 * (z - x) 0 + u i₂ 1 * (z - x) 1)
              = (Real.sin (θext k₃ - θext k₁) * u i₂ 0) * (z - x) 0 +
                (Real.sin (θext k₃ - θext k₁) * u i₂ 1) * (z - x) 1 := by ring
            _ = (Real.sin (θext k₃ - θext k₂) * u i₁ 0 + Real.sin (θext k₂ - θext k₁) * u i₃ 0) * (z - x) 0 +
                (Real.sin (θext k₃ - θext k₂) * u i₁ 1 + Real.sin (θext k₂ - θext k₁) * u i₃ 1) * (z - x) 1 := by rw [h0, h1]
            _ = _ := by ring
        have hLHS_nn : 0 ≤ Real.sin (θext k₃ - θext k₁) * (u i₂ 0 * (z - x) 0 + u i₂ 1 * (z - x) 1) :=
          mul_nonneg (le_of_lt hs13) hd2_ge
        have ht1_np : Real.sin (θext k₃ - θext k₂) * (u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs23) hd1_le
        have ht3_np : Real.sin (θext k₂ - θext k₁) * (u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs12) hd3_le
        have hd1_eq0 : u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1 = 0 :=
          (mul_eq_zero.mp (by linarith : Real.sin (θext k₃ - θext k₂) * (u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1) = 0)).resolve_left (ne_of_gt hs23)
        have hd3_eq0 : u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1 = 0 :=
          (mul_eq_zero.mp (by linarith : Real.sin (θext k₂ - θext k₁) * (u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1) = 0)).resolve_left (ne_of_gt hs12)
        have hdet : u i₁ 0 * u i₃ 1 - u i₁ 1 * u i₃ 0 = Real.sin (θext k₃ - θext k₁) := by
          have hc1 := hθext_cs k₁; have hc3 := hθext_cs k₃
          rw [← hc1.1, ← hc1.2, ← hc3.1, ← hc3.2, Real.sin_sub]; ring
        have hcr0 : (u i₁ 0 * u i₃ 1 - u i₁ 1 * u i₃ 0) * (z - x) 0 =
            u i₃ 1 * (u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1) -
            u i₁ 1 * (u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1) := by ring
        have hcr1 : (u i₁ 0 * u i₃ 1 - u i₁ 1 * u i₃ 0) * (z - x) 1 =
            u i₁ 0 * (u i₃ 0 * (z - x) 0 + u i₃ 1 * (z - x) 1) -
            u i₃ 0 * (u i₁ 0 * (z - x) 0 + u i₁ 1 * (z - x) 1) := by ring
        rw [hdet, hd1_eq0, hd3_eq0, mul_zero, mul_zero, sub_self] at hcr0 hcr1
        have hzx0 : (z - x) 0 = 0 := (mul_eq_zero.mp hcr0).resolve_left (ne_of_gt hs13)
        have hzx1 : (z - x) 1 = 0 := (mul_eq_zero.mp hcr1).resolve_left (ne_of_gt hs13)
        ext c; fin_cases c
        · change z 0 = x 0; simp only [Pi.sub_apply] at hzx0; linarith
        · change z 1 = x 1; simp only [Pi.sub_apply] at hzx1; linarith
      obtain ⟨p, hpF⟩ := (hFraw_facet (idx i₂)).2.1
      have hF2_bot : vectorSpan ℝ (F i₂) = ⊥ := by
        rw [eq_bot_iff, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        simp [hF2_sing a ha, hF2_sing b hb]
      have hdim0 : affineDim (F i₂) = 0 := by rw [affineDim, hF2_bot, finrank_bot]
      have hdim1 : affineDim (F i₂) + 1 = affineDim K₀ := (hFraw_facet (idx i₂)).2.2.2.2
      omega
    -- Also: no two opposite normals can BOTH be active at x (since q₀ ∈ interior K₀ has φ i q₀ > 0 for all i!)
    have hno_opp : ∀ (k₁ k₂ : ℕ), θext k₂ - θext k₁ = Real.pi →
        φ ⟨k₁ % m, Nat.mod_lt _ (by omega)⟩ x = 0 →
        φ ⟨k₂ % m, Nat.mod_lt _ (by omega)⟩ x = 0 → False := by
      intro k₁ k₂ hpi_eq hφ1 hφ2
      let i₁ : Fin m := ⟨k₁ % m, Nat.mod_lt _ (by omega)⟩
      let i₂ : Fin m := ⟨k₂ % m, Nat.mod_lt _ (by omega)⟩
      have hu_opp : u i₂ = -u i₁ := by
        have hc1 := hθext_cs k₁; have hc2 := hθext_cs k₂
        ext c; fin_cases c
        · change u i₂ 0 = -u i₁ 0
          rw [← hc2.1, ← hc1.1, show θext k₂ = θext k₁ + Real.pi by linarith, Real.cos_add_pi]
        · change u i₂ 1 = -u i₁ 1
          rw [← hc2.2, ← hc1.2, show θext k₂ = θext k₁ + Real.pi by linarith, Real.sin_add_pi]
      have h1 := (φ i₁).map_vadd x (q₀ - x); have h2 := (φ i₂).map_vadd x (q₀ - x)
      simp only [vadd_eq_add, sub_add_cancel, hφ1, hφ2, add_zero, hφ_dot, hu_opp, Pi.neg_apply] at h1 h2
      have hpos : ∀ j : Fin m, 0 < φ j q₀ := fun j => by
        rcases eq_or_lt_of_le ((hφraw (idx j)).1 q₀ hq₀K₀) with h0 | hp
        · exfalso
          obtain ⟨δ, hδ_pos, hδ_mem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hq₀_int
            (v := u j) (by rw [← direction_affineSpan, hK₀_top]; simp)
          have hmem : q₀ + (δ / 2) • u j ∈ K₀ :=
            intrinsicInterior_subset (hδ_mem (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith))
          have h3 := (φ j).map_vadd q₀ ((δ / 2) • u j)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, ← h0, add_zero] at h3
          rw [add_comm _ q₀, hφ_dot] at h3
          have hunit : u j 0 * u j 0 + u j 1 * u j 1 = 1 := by
            have := huRaw_unit (idx j); dsimp only [u]; linarith [sq (uRaw (idx j) 0), sq (uRaw (idx j) 1)]
          have hnn' : 0 ≤ φ j (q₀ + (δ / 2) • u j) := (hφraw (idx j)).1 _ hmem
          rw [hunit, mul_one] at h3
          have hneg : (δ / 2) * (-rF j) < 0 := mul_neg_of_pos_of_neg (half_pos hδ_pos) (neg_lt_zero.mpr (hrF_pos j))
          linarith
        · exact hp
      have hpos1 : 0 < φ i₁ q₀ := hpos i₁
      have hpos2 : 0 < φ i₂ q₀ := hpos i₂
      have hd1 : u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1 < 0 := by
        by_contra hge; push Not at hge
        have hnp : -rF i₁ * (u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (hrF_pos i₁))) hge
        linarith
      have h2' : φ i₂ q₀ = rF i₂ * (u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1) := by linarith
      have hneg2 : rF i₂ * (u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1) < 0 :=
        mul_neg_of_pos_of_neg (hrF_pos i₂) hd1
      linarith
    -- Now let Ix = {i : Fin m | φ i x = 0}!
    let Ix : Finset (Fin m) := Finset.univ.filter (fun i => φ i x = 0)
    by_cases hIempty : Ix = ∅
    · refine ⟨0, by omega, fun i hi => False.elim ?_⟩
      have : i ∈ Ix := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hIempty] at this; exact Finset.notMem_empty i this
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIempty
      have hφi₀ : φ i₀ x = 0 := (Finset.mem_filter.mp hi₀).2
      -- Any other active facet i ∈ Ix must be cyclically adjacent to i₀!
      have hadj : ∀ i ∈ Ix, i = i₀ ∨ i.val = (i₀.val + 1) % m ∨ i₀.val = (i.val + 1) % m := by
        intro i hi
        by_cases heq : i = i₀
        · exact Or.inl heq
        · have hφi : φ i x = 0 := (Finset.mem_filter.mp hi).2
          -- Represent i as k₂ in (i₀.val, i₀.val + m)
          let d := (i.val + m - i₀.val) % m
          have hd_pos : 0 < d := by
            by_contra h0; push Not at h0
            have hd0 : d = 0 := by omega
            have h1 : (i.val + m - i₀.val) % m = 0 := hd0
            by_cases hle : i₀.val ≤ i.val
            · have : i.val + m - i₀.val = m + (i.val - i₀.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - i₀.val < m)] at h1
              exact heq (Fin.ext (by omega))
            · have : i.val + m - i₀.val < m := by omega
              rw [Nat.mod_eq_of_lt this] at h1; omega
          have hd_lt : d < m := Nat.mod_lt _ (by omega)
          let k₁ := i₀.val
          let k₂ := i₀.val + d
          let k₃ := i₀.val + m
          have hk₁_mod : (⟨k₁ % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
            Fin.ext (Nat.mod_eq_of_lt i₀.2)
          have hk₂_mod : (⟨k₂ % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
            apply Fin.ext
            change (i₀.val + d) % m = i.val
            dsimp only [d]
            rw [Nat.add_mod_mod, Nat.add_sub_of_le (by have := i₀.2; omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          have hk₃_mod : (⟨k₃ % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
            Fin.ext (by change (i₀.val + m) % m = i₀.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
          have hsum_2pi : (θext k₂ - θext k₁) + (θext k₃ - θext k₂) = 2 * Real.pi := by
            have := hθext_per k₁; linarith
          rcases lt_trichotomy (θext k₂ - θext k₁) Real.pi with hlt | heq_pi | hgt
          · -- Short arc is [k₁, k₂]; must have d = 1!
            have hd1 : d = 1 := by
              by_contra hne1
              exact hno_between k₁ (k₁ + 1) k₂ (by omega) (by omega) hlt (hk₁_mod.symm ▸ hφi₀) (hk₂_mod.symm ▸ hφi)
            right; left
            have := congrArg Fin.val hk₂_mod; simpa [k₂, hd1] using this.symm
          · exact False.elim (hno_opp k₁ k₂ heq_pi (hk₁_mod.symm ▸ hφi₀) (hk₂_mod.symm ▸ hφi))
          · -- Short arc is [k₂, k₃]; must have k₃ = k₂ + 1, i.e. d = m - 1!
            have hd_m1 : d = m - 1 := by
              by_contra hne
              exact hno_between k₂ (k₂ + 1) k₃ (by omega) (by omega) (by linarith)
                (hk₂_mod.symm ▸ hφi) (hk₃_mod.symm ▸ hφi₀)
            right; right
            have h1 : (k₂ + 1) % m = i₀.val := by
              have : k₂ + 1 = i₀.val + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
            have h2 : i.val = k₂ % m := (congrArg Fin.val hk₂_mod).symm
            rw [h2, Nat.mod_add_mod, h1]
      -- Can BOTH (i₀ + 1) % m and (i₀ - 1) % m be in Ix? No, since m ≥ 3 and hno_between forbids 3 consecutive!
      by_cases hex_next : ∃ i ∈ Ix, i.val = (i₀.val + 1) % m
      · obtain ⟨i₁, hi₁, hi₁_val⟩ := hex_next
        refine ⟨i₀.val, i₀.2, fun i hi => ?_⟩
        rcases hadj i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr h1
        · -- Impossible: i, i₀, i₁ would be 3 consecutive active facets!
          exfalso
          have hφi₁ : φ i₁ x = 0 := (Finset.mem_filter.mp hi₁).2
          have hmod_i : (⟨i.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
          have hmod_i1 : (⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₁ := by
            apply Fin.ext
            change (i.val + 2) % m = i₁.val
            have h1 : (i.val + 2) % m = ((i.val + 1) % m + 1) % m := by
              rw [show i.val + 2 = (i.val + 1) + 1 by omega, Nat.mod_add_mod]
            rw [h1, ← h2, hi₁_val]
          have hgap2 : θext (i.val + 2) - θext i.val = g i.val + g (i.val + 1) := by dsimp only [g]; ring
          -- Check if g i.val + g (i.val + 1) < π, = π, or > π
          rcases lt_trichotomy (θext (i.val + 2) - θext i.val) Real.pi with hlt | heq_pi | hgt
          · exact hno_between i.val (i.val + 1) (i.val + 2) (by omega) (by omega) hlt
              (hmod_i.symm ▸ hi) (hmod_i1.symm ▸ hφi₁)
          · exact hno_opp i.val (i.val + 2) heq_pi (hmod_i.symm ▸ hi) (hmod_i1.symm ▸ hφi₁)
          · by_cases hm4 : 4 ≤ m
            · have hmod_im : (⟨(i.val + m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
                Fin.ext (by change (i.val + m) % m = i.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
              have hlt' : θext (i.val + m) - θext (i.val + 2) < Real.pi := by
                have := hθext_per i.val; linarith
              exact hno_between (i.val + 2) (i.val + 3) (i.val + m) (by omega) (by omega) hlt'
                (hmod_i1.symm ▸ hφi₁) (hmod_im.symm ▸ hi)
            · have hm_eq3 : m = 3 := by omega
              -- Three positive sin weights sum to 0 on u i, u i₀, u i₁!
              have h1 := hθext_cs i.val; have h2' := hθext_cs (i.val + 1); have h3 := hθext_cs (i.val + 2)
              have hmod_i0 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ := Fin.ext h2.symm
              rw [hmod_i] at h1; rw [hmod_i0] at h2'; rw [hmod_i1] at h3
              have hs0 : 0 < Real.sin (θext (i.val + 1) - θext i.val) :=
                Real.sin_pos_of_pos_of_lt_pi (hg_pos _) (hg_lt _)
              have hs1 : 0 < Real.sin (θext (i.val + 2) - θext (i.val + 1)) :=
                Real.sin_pos_of_pos_of_lt_pi (hg_pos _) (hg_lt _)
              have hs2 : 0 < Real.sin (θext (i.val + 3) - θext (i.val + 2)) :=
                Real.sin_pos_of_pos_of_lt_pi (hg_pos _) (hg_lt _)
              have hper3 : θext (i.val + 3) = θext i.val + 2 * Real.pi := by
                have h := hθext_per i.val
                have h3 : i.val + 3 = i.val + m := by omega
                rw [h3]; exact h
              have hzero_vec : ∀ c : Fin 2,
                  Real.sin (θext (i.val + 2) - θext (i.val + 1)) * u i c +
                  Real.sin (θext (i.val + 3) - θext (i.val + 2)) * u i₀ c +
                  Real.sin (θext (i.val + 1) - θext i.val) * u i₁ c = 0 := fun c => by
                fin_cases c
                · change Real.sin (θext (i.val + 2) - θext (i.val + 1)) * u i 0 +
                      Real.sin (θext (i.val + 3) - θext (i.val + 2)) * u i₀ 0 +
                      Real.sin (θext (i.val + 1) - θext i.val) * u i₁ 0 = 0
                  rw [← h1.1, ← h2'.1, ← h3.1, hper3,
                    show θext i.val + 2 * Real.pi - θext (i.val + 2) =
                      (θext i.val - θext (i.val + 2)) + 2 * Real.pi by ring,
                    Real.sin_add_two_pi, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
                · change Real.sin (θext (i.val + 2) - θext (i.val + 1)) * u i 1 +
                      Real.sin (θext (i.val + 3) - θext (i.val + 2)) * u i₀ 1 +
                      Real.sin (θext (i.val + 1) - θext i.val) * u i₁ 1 = 0
                  rw [← h1.2, ← h2'.2, ← h3.2, hper3,
                    show θext i.val + 2 * Real.pi - θext (i.val + 2) =
                      (θext i.val - θext (i.val + 2)) + 2 * Real.pi by ring,
                    Real.sin_add_two_pi, Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
              -- Dot with q₀ - x gives positive sum = 0!
              have hdot_pos : ∀ j : Fin m, φ j x = 0 → u j 0 * (q₀ - x) 0 + u j 1 * (q₀ - x) 1 < 0 := fun j hj0 => by
                have hmv := (φ j).map_vadd x (q₀ - x)
                simp only [vadd_eq_add, sub_add_cancel, hj0, add_zero, hφ_dot] at hmv
                have hposq : 0 < φ j q₀ := by
                  rcases eq_or_lt_of_le ((hφraw (idx j)).1 q₀ hq₀K₀) with h0 | hp
                  · exfalso
                    obtain ⟨δ, hδ_pos, hδ_mem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hq₀_int
                      (v := u j) (by rw [← direction_affineSpan, hK₀_top]; simp)
                    have hmem : q₀ + (δ / 2) • u j ∈ K₀ :=
                      intrinsicInterior_subset (hδ_mem (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith))
                    have hmv' := (φ j).map_vadd q₀ ((δ / 2) • u j)
                    simp only [vadd_eq_add, map_smul, smul_eq_mul, ← h0, add_zero] at hmv'
                    rw [add_comm _ q₀, hφ_dot] at hmv'
                    have hunit : u j 0 * u j 0 + u j 1 * u j 1 = 1 := by
                      have := huRaw_unit (idx j); dsimp only [u]; linarith [sq (uRaw (idx j) 0), sq (uRaw (idx j) 1)]
                    have hnn' : 0 ≤ φ j (q₀ + (δ / 2) • u j) := (hφraw (idx j)).1 _ hmem
                    rw [hunit, mul_one] at hmv'
                    have hneg : (δ / 2) * (-rF j) < 0 := mul_neg_of_pos_of_neg (half_pos hδ_pos) (neg_lt_zero.mpr (hrF_pos j))
                    linarith
                  · exact hp
                by_contra hge; push Not at hge
                have hnp : -rF j * (u j 0 * (q₀ - x) 0 + u j 1 * (q₀ - x) 1) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (hrF_pos j))) hge
                linarith
              have hd_i := hdot_pos i hi
              have hd_i0 := hdot_pos i₀ hφi₀
              have hd_i1 := hdot_pos i₁ hφi₁
              have h0 := hzero_vec 0; have h1' := hzero_vec 1
              have hsum0 : Real.sin (θext (i.val + 2) - θext (i.val + 1)) * (u i 0 * (q₀ - x) 0 + u i 1 * (q₀ - x) 1) +
                  Real.sin (θext (i.val + 3) - θext (i.val + 2)) * (u i₀ 0 * (q₀ - x) 0 + u i₀ 1 * (q₀ - x) 1) +
                  Real.sin (θext (i.val + 1) - θext i.val) * (u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1) = 0 := by
                calc _ = (Real.sin (θext (i.val + 2) - θext (i.val + 1)) * u i 0 +
                          Real.sin (θext (i.val + 3) - θext (i.val + 2)) * u i₀ 0 +
                          Real.sin (θext (i.val + 1) - θext i.val) * u i₁ 0) * (q₀ - x) 0 +
                         (Real.sin (θext (i.val + 2) - θext (i.val + 1)) * u i 1 +
                          Real.sin (θext (i.val + 3) - θext (i.val + 2)) * u i₀ 1 +
                          Real.sin (θext (i.val + 1) - θext i.val) * u i₁ 1) * (q₀ - x) 1 := by ring
                  _ = 0 := by rw [h0, h1', zero_mul, zero_mul, add_zero]
              have ht1 : Real.sin (θext (i.val + 2) - θext (i.val + 1)) * (u i 0 * (q₀ - x) 0 + u i 1 * (q₀ - x) 1) < 0 :=
                mul_neg_of_pos_of_neg hs1 hd_i
              have ht2 : Real.sin (θext (i.val + 3) - θext (i.val + 2)) * (u i₀ 0 * (q₀ - x) 0 + u i₀ 1 * (q₀ - x) 1) < 0 :=
                mul_neg_of_pos_of_neg hs2 hd_i0
              have ht3 : Real.sin (θext (i.val + 1) - θext i.val) * (u i₁ 0 * (q₀ - x) 0 + u i₁ 1 * (q₀ - x) 1) < 0 :=
                mul_neg_of_pos_of_neg hs0 hd_i1
              linarith
      · -- No (i₀ + 1) % m in Ix! So every active facet is either i₀ or (i₀ + m - 1) % m!
        let jprev := (i₀.val + m - 1) % m
        have hjprev_lt : jprev < m := Nat.mod_lt _ (by omega)
        have hjprev_next : (jprev + 1) % m = i₀.val := by
          have h1 : (jprev + 1) % m = (i₀.val + m - 1 + 1) % m := by
            dsimp only [jprev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ i₀.val + m), Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
        refine ⟨jprev, hjprev_lt, fun i hi => ?_⟩
        rcases hadj i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) with rfl | h1 | h2
        · exact Or.inr hjprev_next.symm
        · exact False.elim (hex_next ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, h1⟩)
        · left
          have h1 : (i.val + 1 + (m - 1)) % m = (i₀.val + (m - 1)) % m := by
            rw [← Nat.mod_add_mod, h2]
          have h2' : i.val + 1 + (m - 1) = i.val + m := by omega
          have h3' : i₀.val + (m - 1) = i₀.val + m - 1 := by omega
          rw [h2', h3', Nat.add_mod_right, Nat.mod_eq_of_lt i.2] at h1
          exact h1
  -- Step 4: Apply cyclic_three_blocks to get 3 directions illuminating all vertices of K₀!
  obtain ⟨start, len, hlen_lt, hcov⟩ := cyclic_three_blocks hm3 hg_per hg_pos hg_lt hg_sum hNotPar_g
  let mid : Fin 3 → ℝ := fun r => (θext (start r) + θext (start r + len r)) / 2
  let dir : Fin 3 → (Fin 2 → ℝ) := fun r c => if c = 0 then -Real.cos (mid r) else -Real.sin (mid r)
  let V : Finset (Fin 2 → ℝ) := Finset.univ.image dir
  have hV_card : V.card ≤ 3 := by
    calc V.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  have hV_illum : Illuminates K₀ (V : Set (Fin 2 → ℝ)) := by
    refine illuminates_of_vertices hK₀_poly fun x hxV => ?_
    obtain ⟨j, hjm, hj_act⟩ := hvertex_adj x hxV
    obtain ⟨r, k, hk_lt, hk_mod⟩ := hcov j hjm
    refine ⟨dir r, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩), ?_⟩
    -- Show dir r illuminates x: for every active i, (φ i).linear (dir r) > 0!
    have hsum_len : θext (start r + len r) - θext (start r) < Real.pi := by
      have htel : ∑ t ∈ Finset.range (len r), g (start r + t) = θext (start r + len r) - θext (start r) := by
        have h1 := Finset.sum_range_sub (fun t => θext (start r + t)) (len r)
        simpa [g, Nat.add_assoc] using h1
      linarith [hlen_lt r]
    have hθext_mono : Monotone θext := (strictMono_nat_of_lt_succ hθext_lt).monotone
    have hlin_pos : ∀ i : Fin m, φ i x = 0 → 0 < (φ i).linear (dir r) := fun i hi0 => by
      -- Either i.val = j = (start r + k) % m or i.val = (j + 1) % m = (start r + k + 1) % m!
      have hex_idx : ∃ a : ℕ, start r ≤ a ∧ a ≤ start r + len r ∧ a % m = i.val := by
        rcases hj_act i hi0 with h1 | h2
        · exact ⟨start r + k, by omega, by omega, hk_mod.trans h1.symm⟩
        · refine ⟨start r + k + 1, by omega, by omega, ?_⟩
          rw [← Nat.mod_add_mod, hk_mod]; exact h2.symm
      obtain ⟨a, ha_lo, ha_hi, ha_mod⟩ := hex_idx
      have hcs := hθext_cs a
      have hfin : (⟨a % m, Nat.mod_lt a (by omega)⟩ : Fin m) = i := Fin.ext ha_mod
      rw [hfin] at hcs
      have hdot : u i 0 * dir r 0 + u i 1 * dir r 1 = -Real.cos (θext a - mid r) := by
        simp only [dir, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, ← hcs.1, ← hcs.2, Real.cos_sub]
        ring
      have hlo : θext (start r) ≤ θext a := hθext_mono ha_lo
      have hhi : θext a ≤ θext (start r + len r) := hθext_mono ha_hi
      have hcos_pos : 0 < Real.cos (θext a - mid r) :=
        Real.cos_pos_of_mem_Ioo ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      rw [hφ_dot, hdot]
      nlinarith [hrF_pos i]
    -- Pick s > 0 small enough so φ i (x + s • dir r) > 0 for ALL i : Fin m, hence x + s • dir r ∈ interior K₀!
    let sb : Fin m → ℝ := fun i => if 0 < φ i x then φ i x / (|(φ i).linear (dir r)| + 1) else 1
    have hsb_pos : ∀ i : Fin m, 0 < sb i := fun i => by
      dsimp only [sb]; split_ifs with h
      · exact div_pos h (by positivity)
      · exact zero_lt_one
    have hsb_ne : (Finset.univ.image sb : Finset ℝ).Nonempty :=
      ⟨sb ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    let s : ℝ := (Finset.univ.image sb : Finset ℝ).min' hsb_ne / 2
    have hs_pos : 0 < s := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image sb : Finset ℝ) hsb_ne)
      dsimp only [s]; rw [← hi]; exact half_pos (hsb_pos i)
    refine ⟨s, hs_pos, ?_⟩
    rw [hK₀_int]
    let U : Set (Fin 2 → ℝ) := ⋂ i : Fin m, (φ i) ⁻¹' Set.Ioi (0 : ℝ)
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_Ioi.preimage (φ i).continuous_of_finiteDimensional
    have hU_sub : U ⊆ K₀ := fun z hz => by
      rw [hK₀_eq]; intro i
      exact le_of_lt (Set.mem_iInter.mp hz i)
    refine interior_maximal hU_sub hU_open (Set.mem_iInter.mpr fun i => ?_)
    have h1 := (φ i).map_vadd x (s • dir r)
    simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
    rw [add_comm (s • dir r) x] at h1
    change 0 < φ i (x + s • dir r); rw [h1]
    rcases eq_or_lt_of_le ((hφraw (idx i)).1 x hxV.1) with h0 | hpos
    · rw [← h0, add_zero]; exact mul_pos hs_pos (hlin_pos i h0.symm)
    · have hpos' : 0 < φ i x := hpos
      have hslt : s < sb i := by
        have hle := Finset.min'_le (Finset.univ.image sb : Finset ℝ) (sb i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        dsimp only [s]; linarith [hsb_pos i]
      simp only [sb, if_pos hpos'] at hslt
      have hmul : s * (|(φ i).linear (dir r)| + 1) < φ i x := (lt_div_iff₀ (by positivity)).mp hslt
      have habs : -(s * (φ i).linear (dir r)) ≤ s * |(φ i).linear (dir r)| := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs ((φ i).linear (dir r))) (le_of_lt hs_pos)
        linarith
      linarith
  exact le_trans (illuminationNumber_le_of_illuminates (hK₀_body.intrinsicFrontier_nonempty (by omega)) hV_illum) hV_card

/-- **Lemma 2.1 (`\label{lem:poly3}`):** Every convex polygon other than a parallelogram can be
illuminated by at most three directions. -/
theorem lemma_2_1 {K : Set E} (hPoly : IsPolytope K) (hdim : affineDim K = 2)
    (hNotPar : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 3 := by
  classical
  obtain ⟨p₀, hp₀K⟩ := nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K)
  have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp₀K
  let B : Module.Basis (Fin 2) ℝ (vectorSpan ℝ K) := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ K) hdim
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] vectorSpan ℝ K := B.equivFun.symm
  let e : (Fin 2 → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun u => p₀ + (L u : E)
      linear := (Submodule.subtype _).comp L.toLinearMap
      map_vadd' := fun u v => by
        simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearEquiv.coe_toLinearMap, map_add, Submodule.coe_add]; abel }
  have he_inj : Function.Injective e := fun u₁ u₂ hEq => L.injective (Subtype.ext (add_left_cancel hEq))
  rcases hPoly with ⟨S, hK_eq⟩
  let pre : E → (Fin 2 → ℝ) := fun z =>
    if hz : z ∈ affineSpan ℝ K then L.symm ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hz hp₀_span⟩ else 0
  have he_pre : ∀ z ∈ affineSpan ℝ K, e (pre z) = z := fun z hz => by simp [pre, hz, e]
  let S₀ : Finset (Fin 2 → ℝ) := S.image pre
  have he_S₀ : e '' (S₀ : Set (Fin 2 → ℝ)) = (S : Set E) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨s, hs, rfl⟩
      rw [he_pre s (subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hs))]; exact Finset.mem_coe.mpr hs
    · intro hz
      exact ⟨pre z, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩),
        he_pre z (subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hz))⟩
  let K₀ : Set (Fin 2 → ℝ) := convexHull ℝ (S₀ : Set (Fin 2 → ℝ))
  have hK₀_poly : IsPolytope K₀ := ⟨S₀, rfl⟩
  have he_K₀ : e '' K₀ = K := by rw [AffineMap.image_convexHull, he_S₀, ← hK_eq]
  have hK₀_dim : affineDim K₀ = 2 := by
    have := affineDim_image_of_injOn e he_inj.injOn (K := K₀); rw [he_K₀] at this; exact this.symm.trans hdim
  have hK₀_notPar : ¬ IsParallelotope K₀ := fun hP =>
    hNotPar (he_K₀ ▸ (isParallelotope_image_of_injOn e he_inj.injOn (K := K₀)).mpr hP)
  rw [← he_K₀, illuminationNumber_image_of_injOn e he_inj.injOn]
  exact lemma_2_1_fullDim hK₀_poly hK₀_dim hK₀_notPar

/-- **Lemma 2.2 (`\label{lem:tilt}`):** Let `K` be a convex body and `A ⊆ ∂K` a nonempty exposed
face. Any finite set of directions `V` that either illuminates `A` in its own affine hull when
`1 ≤ affineDim A`, or contains `0` when `affineDim A = 0` (so `A` is a singleton), can be tilted
to a set `W` of at most `V.card` directions illuminating `A` in `K`, while retaining coverage in
`K` of any compact subset `S ⊆ ∂K` already illuminated by `V`. -/
theorem lemma_2_2 {K A S : Set E} (hK : IsConvexBody K)
    (hA : IsExposedFace K A) (hAfront : A ⊆ intrinsicFrontier ℝ K)
    (hScomp : IsCompact S) (hSsub : S ⊆ intrinsicFrontier ℝ K)
    {V : Finset E} (hVA : (1 ≤ affineDim A ∧ Illuminates A (V : Set E)) ∨ (affineDim A = 0 ∧ (0 : E) ∈ V))
    (hVS : IlluminatesSet K (V : Set E) S) :
    ∃ W : Finset E, W.card ≤ V.card ∧
      IlluminatesSet K (W : Set E) A ∧ IlluminatesSet K (W : Set E) S := by
  classical
  -- A is a convex body (closed exposed face of compact convex K)
  have hA_body : IsConvexBody A := by
    rcases hA.2.2 with ⟨φ, _, rfl⟩
    refine ⟨fun a ha b hb s t hs ht hst => ⟨hK.1 ha.1 hb.1 hs ht hst, ?_⟩,
      hK.2.1.inter_right (isClosed_singleton.preimage φ.continuous_of_finiteDimensional), hA.2.1⟩
    have hs' : s = 1 - t := by linarith
    have hline : s • a + t • b = AffineMap.lineMap a b t := by rw [AffineMap.lineMap_apply_module, hs']
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs', ha.2, hb.2]; simp
  obtain ⟨a₀, ha₀_int⟩ := hA_body.intrinsicInterior_nonempty
  have ha₀A : a₀ ∈ A := intrinsicInterior_subset ha₀_int
  have ha₀K : a₀ ∈ K := hA.1 ha₀A
  obtain ⟨w, hw_int⟩ := hK.intrinsicInterior_nonempty
  have hwK : w ∈ K := intrinsicInterior_subset hw_int
  let d₀ : E := w - a₀
  have hd₀_K : d₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hwK ha₀K
  -- Extract ambient open sets GK, GA representing intrinsicInterior ℝ K and intrinsicInterior ℝ A
  have hGK_ex : ∃ G : Set E, IsOpen G ∧ ∀ z ∈ affineSpan ℝ K, z ∈ intrinsicInterior ℝ K ↔ z ∈ G := by
    obtain ⟨G, hG_open, hG_pre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ((↑) ⁻¹' K : Set (affineSpan ℝ K))))
    refine ⟨G, hG_open, fun z hz => ?_⟩
    rw [mem_intrinsicInterior]
    constructor
    · rintro ⟨a, ha_int, ha_eq⟩
      have h1 : a ∈ Subtype.val ⁻¹' G := hG_pre.symm ▸ ha_int
      exact ha_eq ▸ h1
    · intro hzG
      refine ⟨⟨z, hz⟩, hG_pre ▸ hzG, rfl⟩
  obtain ⟨GK, hGK_open, hGK_iff⟩ := hGK_ex
  have hGA_ex : ∃ G : Set E, IsOpen G ∧ ∀ z ∈ affineSpan ℝ A, z ∈ intrinsicInterior ℝ A ↔ z ∈ G := by
    obtain ⟨G, hG_open, hG_pre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ((↑) ⁻¹' A : Set (affineSpan ℝ A))))
    refine ⟨G, hG_open, fun z hz => ?_⟩
    rw [mem_intrinsicInterior]
    constructor
    · rintro ⟨a, ha_int, ha_eq⟩
      have h1 : a ∈ Subtype.val ⁻¹' G := hG_pre.symm ▸ ha_int
      exact ha_eq ▸ h1
    · intro hzG
      refine ⟨⟨z, hz⟩, hG_pre ▸ hzG, rfl⟩
  obtain ⟨GA, hGA_open, hGA_iff⟩ := hGA_ex
  -- Step 1: Find εS > 0 such that for all 0 < ε < εS, V.image (· + ε • d₀) illuminates S in K!
  have hS_eps : ∃ εS : ℝ, 0 < εS ∧ ∀ ε : ℝ, 0 < ε → ε < εS →
      IlluminatesSet K ((V.image fun v => v + ε • d₀ : Finset E) : Set E) S := by
    by_cases hSne : S.Nonempty
    · have hloc : ∀ y ∈ S, ∃ (r : ℝ) (v : E) (τ : ℝ), 0 < r ∧ v ∈ V ∧ 0 < τ ∧
          ∀ y' ∈ S, dist y' y < r → ∀ ε : ℝ, 0 < ε → ε < r →
            y' + τ • (v + ε • d₀) ∈ intrinsicInterior ℝ K := by
        intro y hyS
        obtain ⟨v, hvV, τ, hτ_pos, hmem_int⟩ := hVS y hyS
        have hyK : y ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hSsub hyS).1
        have hvK : v ∈ vectorSpan ℝ K := by
          have h1 : (y + τ • v) - y ∈ vectorSpan ℝ K :=
            vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem_int) hyK
          rw [add_sub_cancel_left] at h1
          have h2 := (vectorSpan ℝ K).smul_mem τ⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hτ_pos), one_smul] at h2
        let f : E × ℝ → E := fun p => p.1 + τ • (v + p.2 • d₀)
        have hf_cont : Continuous f := by fun_prop
        have hf0 : f (y, 0) ∈ GK := by
          have : f (y, 0) = y + τ • v := by simp [f]
          rw [this]
          exact (hGK_iff _ (subset_affineSpan ℝ K (intrinsicInterior_subset hmem_int))).mp hmem_int
        have hopen_pre : IsOpen (f ⁻¹' GK) := hGK_open.preimage hf_cont
        obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre (y, 0) hf0
        refine ⟨r, v, τ, hr_pos, Finset.mem_coe.mp hvV, hτ_pos, fun y' hy'S hy'd ε hε0 hεr => ?_⟩
        have hy'K : y' ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hSsub hy'S).1
        have hdist : dist (y', ε) (y, 0) < r := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hy'd, by simpa [Real.dist_eq, abs_of_pos hε0] using hεr⟩
        have hGmem : y' + τ • (v + ε • d₀) ∈ GK := hball hdist
        have hspan : y' + τ • (v + ε • d₀) ∈ affineSpan ℝ K :=
          add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hy'K)
            ((vectorSpan ℝ K).smul_mem τ ((vectorSpan ℝ K).add_mem hvK ((vectorSpan ℝ K).smul_mem ε hd₀_K)))
        exact (hGK_iff _ hspan).mpr hGmem
      choose rOf vOf τOf hr_pos hv_mem hτ_pos hball_ok using fun y : S => hloc y.1 y.2
      obtain ⟨t, ht_cov⟩ := hScomp.elim_finite_subcover (fun y : S => Metric.ball y.1 (rOf y))
        (fun y => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
      have htne : t.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hSne
        have hmem := ht_cov hy₀
        rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyt, _⟩
        exact ⟨y, hyt⟩
      let εS : ℝ := (t.image rOf : Finset ℝ).min' (htne.image _)
      have hεS_pos : 0 < εS := by
        obtain ⟨y, _, hyEq⟩ := Finset.mem_image.mp (Finset.min'_mem (t.image rOf : Finset ℝ) (htne.image _))
        dsimp only [εS]; rw [← hyEq]; exact hr_pos y
      refine ⟨εS, hεS_pos, fun ε hε0 hεS y' hy'S => ?_⟩
      rcases Set.mem_iUnion₂.mp (ht_cov hy'S) with ⟨y, hyt, hy'ball⟩
      have hle : εS ≤ rOf y := Finset.min'_le (t.image rOf : Finset ℝ) (rOf y) (Finset.mem_image.mpr ⟨y, hyt, rfl⟩)
      exact ⟨vOf y + ε • d₀, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨vOf y, hv_mem y, rfl⟩),
        τOf y, hτ_pos y, hball_ok y y' hy'S hy'ball ε hε0 (lt_of_lt_of_le hεS hle)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, zero_lt_one, fun _ _ _ y hy => by rw [hSne] at hy; exact hy.elim⟩
  obtain ⟨εS, hεS_pos, hS_ok⟩ := hS_eps
  -- Step 2: Find εA > 0 such that for all 0 < ε < εA, V.image (· + ε • d₀) illuminates A in K!
  have hA_eps : ∃ εA : ℝ, 0 < εA ∧ ∀ ε : ℝ, 0 < ε → ε < εA →
      IlluminatesSet K ((V.image fun v => v + ε • d₀ : Finset E) : Set E) A := by
    rcases hVA with ⟨hAdim1, hV_illumA⟩ | ⟨hAdim0, h0V⟩
    · -- First: every x ∈ A has some v ∈ V, τ > 0 with x + τ • v ∈ intrinsicInterior ℝ A!
      have hA_each : ∀ x ∈ A, ∃ v ∈ V, ∃ τ : ℝ, 0 < τ ∧ x + τ • v ∈ intrinsicInterior ℝ A := by
        intro x hxA
        by_cases hx_int : x ∈ intrinsicInterior ℝ A
        · obtain ⟨x₀, hx₀_front⟩ := hA_body.intrinsicFrontier_nonempty hAdim1
          obtain ⟨v₀, hv₀V, τ₀, hτ₀, hmem₀⟩ := hV_illumA x₀ hx₀_front
          have hx₀A : x₀ ∈ A := (intrinsicFrontier_eq_sdiff hA_body.isClosed ▸ hx₀_front).1
          have hv₀A : v₀ ∈ vectorSpan ℝ A := by
            have h1 : (x₀ + τ₀ • v₀) - x₀ ∈ vectorSpan ℝ A :=
              vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem₀) hx₀A
            rw [add_sub_cancel_left] at h1
            have h2 := (vectorSpan ℝ A).smul_mem τ₀⁻¹ h1
            rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hτ₀), one_smul] at h2
          obtain ⟨δ, hδ_pos, hδ_mem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hx_int hv₀A
          exact ⟨v₀, Finset.mem_coe.mp hv₀V, δ / 2, half_pos hδ_pos,
            hδ_mem (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith)⟩
        · have hx_front : x ∈ intrinsicFrontier ℝ A :=
            intrinsicFrontier_eq_sdiff hA_body.isClosed ▸ ⟨hxA, hx_int⟩
          obtain ⟨v, hvV, τ, hτ, hmem⟩ := hV_illumA x hx_front
          exact ⟨v, Finset.mem_coe.mp hvV, τ, hτ, hmem⟩
      -- Local tilting lemma around each x ∈ A
      have hlocA : ∀ x ∈ A, ∃ (r : ℝ) (v : E) (τ : ℝ), 0 < r ∧ v ∈ V ∧ 0 < τ ∧
          ∀ x' ∈ A, dist x' x < r → ∀ ε : ℝ, 0 < ε → ε < r →
            x' + τ • (v + ε • d₀) ∈ intrinsicInterior ℝ K := by
        intro x hxA
        obtain ⟨v, hvV, τ, hτ_pos, hmem_intA⟩ := hA_each x hxA
        have hvA : v ∈ vectorSpan ℝ A := by
          have h1 : (x + τ • v) - x ∈ vectorSpan ℝ A :=
            vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem_intA) hxA
          rw [add_sub_cancel_left] at h1
          have h2 := (vectorSpan ℝ A).smul_mem τ⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hτ_pos), one_smul] at h2
        let pFn : E × ℝ → E := fun q => a₀ + (1 - τ * q.2)⁻¹ • ((q.1 + τ • v) - a₀)
        have hp_cont : ContinuousAt pFn (x, 0) := by
          have hden : (1 : ℝ) - τ * (0 : ℝ) ≠ 0 := by norm_num
          have h1 : ContinuousAt (fun q : E × ℝ => (1 - τ * q.2)⁻¹) (x, 0) :=
            (continuousAt_const.sub (continuousAt_const.mul continuous_snd.continuousAt)).inv₀ hden
          have h2 : ContinuousAt (fun q : E × ℝ => (q.1 + τ • v) - a₀) (x, 0) :=
            (continuous_fst.continuousAt.add continuousAt_const).sub continuousAt_const
          exact continuousAt_const.add (h1.smul h2)
        have hp0 : pFn (x, 0) ∈ GA := by
          have : pFn (x, 0) = x + τ • v := by simp [pFn]
          rw [this]
          exact (hGA_iff _ (subset_affineSpan ℝ A (intrinsicInterior_subset hmem_intA))).mp hmem_intA
        have hnhds : pFn ⁻¹' GA ∈ nhds (x, (0 : ℝ)) := hp_cont (hGA_open.mem_nhds hp0)
        obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let r := min r₀ (1 / (2 * τ))
        have hr_pos : 0 < r := lt_min hr₀_pos (div_pos zero_lt_one (by linarith))
        refine ⟨r, v, τ, hr_pos, hvV, hτ_pos, fun x' hx'A hx'd ε hε0 hεr => ?_⟩
        have hε_r₀ : ε < r₀ := lt_of_lt_of_le hεr (min_le_left _ _)
        have hx'd_r₀ : dist x' x < r₀ := lt_of_lt_of_le hx'd (min_le_left _ _)
        have hdist : dist (x', ε) (x, 0) < r₀ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hx'd_r₀, by simpa [Real.dist_eq, abs_of_pos hε0] using hε_r₀⟩
        have hGAmem : pFn (x', ε) ∈ GA := hball hdist
        have hs_lt1 : τ * ε < 1 := by
          have hε_half : ε < 1 / (2 * τ) := lt_of_lt_of_le hεr (min_le_right _ _)
          have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * τ)).mp hε_half
          linarith
        have hp_spanA : pFn (x', ε) ∈ affineSpan ℝ A := by
          have hsub : (x' + τ • v) - a₀ ∈ vectorSpan ℝ A := by
            have : (x' + τ • v) - a₀ = (x' - a₀) + τ • v := by abel
            rw [this]
            exact (vectorSpan ℝ A).add_mem (vsub_mem_vectorSpan ℝ hx'A ha₀A) ((vectorSpan ℝ A).smul_mem τ hvA)
          exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ A ha₀A)
            ((vectorSpan ℝ A).smul_mem _ hsub)
        have hp_K : pFn (x', ε) ∈ K :=
          hA.1 (intrinsicInterior_subset ((hGA_iff _ hp_spanA).mpr hGAmem))
        let s := τ * ε
        have hs0 : 0 < s := mul_pos hτ_pos hε0
        have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
        have hcomb : x' + τ • (v + ε • d₀) = s • w + (1 - s) • pFn (x', ε) := by
          dsimp only [pFn, d₀, s]
          rw [smul_add, smul_add, smul_smul, smul_smul,
            mul_inv_cancel₀ (ne_of_gt h1ms), one_smul]
          module
        have hseg : x' + τ • (v + ε • d₀) ∈ openSegment ℝ w (pFn (x', ε)) :=
          ⟨s, 1 - s, hs0, h1ms, by ring, hcomb.symm⟩
        exact hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hw_int (subset_intrinsicClosure hp_K) hseg
      choose rOf vOf τOf hr_pos hv_mem hτ_pos hball_ok using fun x : A => hlocA x.1 x.2
      obtain ⟨t, ht_cov⟩ := hA_body.2.1.elim_finite_subcover (fun x : A => Metric.ball x.1 (rOf x))
        (fun x => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
      have htne : t.Nonempty := by
        have hmem := ht_cov ha₀A
        rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxt, _⟩
        exact ⟨x, hxt⟩
      let εA : ℝ := (t.image rOf : Finset ℝ).min' (htne.image _)
      have hεA_pos : 0 < εA := by
        obtain ⟨x, _, hxEq⟩ := Finset.mem_image.mp (Finset.min'_mem (t.image rOf : Finset ℝ) (htne.image _))
        dsimp only [εA]; rw [← hxEq]; exact hr_pos x
      refine ⟨εA, hεA_pos, fun ε hε0 hεA x' hx'A => ?_⟩
      rcases Set.mem_iUnion₂.mp (ht_cov hx'A) with ⟨x, hxt, hx'ball⟩
      have hle : εA ≤ rOf x := Finset.min'_le (t.image rOf : Finset ℝ) (rOf x) (Finset.mem_image.mpr ⟨x, hxt, rfl⟩)
      exact ⟨vOf x + ε • d₀, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨vOf x, hv_mem x, rfl⟩),
        τOf x, hτ_pos x, hball_ok x x' hx'A hx'ball ε hε0 (lt_of_lt_of_le hεA hle)⟩
    · -- affineDim A = 0 and 0 ∈ V: A = {a₀}, and 0 + ε • (w - a₀) illuminates a₀ for EVERY ε > 0!
      have hAbot : vectorSpan ℝ A = ⊥ := Submodule.finrank_eq_zero.mp hAdim0
      refine ⟨1, zero_lt_one, fun ε hε0 _ x hxA => ?_⟩
      have hxa₀ : x = a₀ := by
        have hmem : x - a₀ ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hxA ha₀A
        rw [hAbot, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
      refine ⟨0 + ε • d₀, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0V, rfl⟩),
        ε⁻¹, inv_pos.mpr hε0, ?_⟩
      rw [hxa₀, zero_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hε0), one_smul]
      simpa [d₀] using hw_int
  obtain ⟨εA, hεA_pos, hA_ok⟩ := hA_eps
  let ε : ℝ := min εS εA / 2
  have hε0 : 0 < ε := half_pos (lt_min hεS_pos hεA_pos)
  have hε_S : ε < εS := lt_of_lt_of_le (half_lt_self (lt_min hεS_pos hεA_pos)) (min_le_left _ _)
  have hε_A : ε < εA := lt_of_lt_of_le (half_lt_self (lt_min hεS_pos hεA_pos)) (min_le_right _ _)
  exact ⟨V.image (fun v => v + ε • d₀), Finset.card_image_le, hA_ok ε hε0 hε_A, hS_ok ε hε0 hε_S⟩

/-- Every point of `unitCube p` is a convex combination of `cornerVec` corners (Bernstein identity). -/
private lemma unitCube_subset_convexHull_corners (p : ℕ) :
    unitCube p ⊆ convexHull ℝ (Set.range (cornerVec (d := p))) := by
  intro y hy
  let w : (Fin p → Bool) → ℝ := fun b => ∏ k : Fin p, if b k then y k else 1 - y k
  have hw0 : ∀ b : Fin p → Bool, 0 ≤ w b := fun b =>
    Finset.prod_nonneg fun k _ => by split_ifs; exact (hy k).1; linarith [(hy k).2]
  have hw1 : ∑ b : Fin p → Bool, w b = 1 := by
    have hps := Fintype.prod_sum (fun (k : Fin p) (b : Bool) => if b then y k else 1 - y k)
    have h1 : ∏ k : Fin p, ∑ b : Bool, (if b then y k else 1 - y k) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      simp [Fintype.sum_bool]
    exact hps.symm.trans h1
  have hy_eq : ∑ b : Fin p → Bool, w b • cornerVec b = y := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerVec]
    have hterm : ∀ b : Fin p → Bool,
        w b * (if b j then (1 : ℝ) else 0) =
          ∏ k : Fin p, (if k = j then (if b k then y k else 0) else (if b k then y k else 1 - y k)) := by
      intro b
      by_cases hbj : b j = true
      · simp only [hbj, ↓reduceIte, mul_one, w]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp [hbj]
        · simp [hkj]
      · have hbf : b j = false := Bool.eq_false_iff.mpr hbj
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hbf])
    simp_rw [hterm]
    have hps := Fintype.prod_sum (fun (k : Fin p) (b : Bool) =>
      if k = j then (if b then y k else 0) else (if b then y k else 1 - y k))
    rw [← hps]
    rw [Finset.prod_eq_single j]
    · simp [Fintype.sum_bool]
    · intro k _ hkj; simp [hkj, Fintype.sum_bool]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [convexHull_eq]
  refine ⟨Fin p → Bool, Finset.univ, w, cornerVec, fun b _ => hw0 b, hw1,
    fun b _ => ⟨b, rfl⟩, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hy_eq]

/-- **Lemma 2.3 (`\label{lem:corner}`):**
(1) If a convex body `K ⊆ ℝ^p` (`p ≥ 1`, `affineDim K = p`) has universal orthant illumination
in some linear coordinates `A`, then `I(K) ≤ 2^p - 1` unless `K` is a parallelotope (its
coordinate bounding box).
(2) Any Minkowski sum of a full-dimensional parallelotope and a nonempty compact convex set in
`ℝ^p` has universal orthant illumination. -/
theorem lemma_2_3 {p : ℕ} (hp : 1 ≤ p) {K : Set (Fin p → ℝ)}
    (hK : IsConvexBody K) (hdim : affineDim K = p)
    (horth : HasUniversalOrthantIllum K) (hNotPar : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 2 ^ p - 1 := by
  classical
  rcases horth with ⟨A, hA_orth⟩
  have hvecK : vectorSpan ℝ K = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
  let eTop : (Fin p → ℝ) ≃ₗ[ℝ] vectorSpan ℝ K :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ (vectorSpan ℝ K) hvecK.symm)
  let idxK : Fin p ≃ Fin (affineDim K) := Equiv.cast (by rw [hdim])
  let L : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun v k => A (idxK k) (eTop v)
      map_add' := fun v w => by ext k; simp [map_add]
      map_smul' := fun c v => by ext k; simp [map_smul] }
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hEq
    ext j
    let dv : vectorSpan ℝ K := eTop (v₁ - v₂)
    have h0 : ∀ k : Fin (affineDim K), A k dv = 0 := fun k => by
      have h := congrFun hEq (idxK.symm k)
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply] at h
      dsimp only [dv]; rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
    let projV : Module.Dual ℝ (vectorSpan ℝ K) :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).comp eTop.symm.toLinearMap
    have hproj : projV ∈ Submodule.span ℝ (Set.range A) := by
      rw [A.span_eq]; exact Submodule.mem_top
    have hvan : ∀ f ∈ Submodule.span ℝ (Set.range A), f dv = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hf
      rintro _ ⟨k, rfl⟩; exact h0 k
    have hj := hvan projV hproj
    simp only [projV, dv, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.proj_apply, Pi.sub_apply] at hj
    linarith
  let Leq : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofInjectiveEndo L hL_inj
  -- Find min m_k and max M_k of coordinate k on L '' K
  have hmin_ex : ∀ k : Fin p, ∃ x ∈ K, ∀ z ∈ K, Leq x k ≤ Leq z k := fun k =>
    hK.2.1.exists_isMinOn hK.2.2 ((continuous_apply k).comp Leq.continuous_of_finiteDimensional).continuousOn
  have hmax_ex : ∀ k : Fin p, ∃ x ∈ K, ∀ z ∈ K, Leq z k ≤ Leq x k := fun k =>
    hK.2.1.exists_isMaxOn hK.2.2 ((continuous_apply k).comp Leq.continuous_of_finiteDimensional).continuousOn
  choose xmin hxminK hxmin using hmin_ex
  choose xmax hxmaxK hxmax using hmax_ex
  let m : Fin p → ℝ := fun k => Leq (xmin k) k
  let M : Fin p → ℝ := fun k => Leq (xmax k) k
  have hm_lt_M : ∀ k : Fin p, m k < M k := fun k => by
    have hle : m k ≤ M k := hxmin k (xmax k) (hxmaxK k)
    rcases eq_or_lt_of_le hle with hEq | hlt
    · exfalso
      have hconst : ∀ z ∈ K, Leq z k = m k := fun z hz =>
        le_antisymm (hEq ▸ hxmax k z hz) (hxmin k z hz)
      have hvec_sub : vectorSpan ℝ (Leq '' K) ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, vsub_eq_sub, Pi.sub_apply]
        rw [hconst a ha, hconst b hb, sub_self]
      have hker_dim : Module.finrank ℝ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k)) < p := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k)
        have hrg : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k) = ⊤ :=
          LinearMap.range_eq_top.mpr fun r => ⟨Pi.single k r, by simp⟩
        rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
        omega
      have hLK_dim : affineDim (Leq '' K) = p := by
        have h1 := affineDim_image_of_injOn Leq.toAffineMap Leq.injective.injOn (K := K)
        exact h1.trans hdim
      have hle_dim := Submodule.finrank_mono hvec_sub
      change affineDim (Leq '' K) ≤ _ at hle_dim
      omega
    · exact hlt
  -- Normalize bounding box to unitCube p
  let T : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
    { toFun := fun x k => (Leq x k - m k) / (M k - m k)
      linear :=
        { toFun := fun v k => Leq v k / (M k - m k)
          map_add' := fun u v => by ext k; simp [map_add, add_div]
          map_smul' := fun c u => by ext k; simp [map_smul, mul_div_assoc] }
      map_vadd' := fun x v => by
        ext k; simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply]
        have hpos : M k - m k ≠ 0 := ne_of_gt (sub_pos.mpr (hm_lt_M k))
        field_simp [hpos]; ring }
  have hT_inj : Function.Injective T := fun x y hEq => by
    apply Leq.injective; ext k
    have hk : (Leq x k - m k) / (M k - m k) = (Leq y k - m k) / (M k - m k) := congrFun hEq k
    have hpos : M k - m k ≠ 0 := ne_of_gt (sub_pos.mpr (hm_lt_M k))
    have h1 := (div_left_inj' hpos).mp hk
    linarith
  let K' : Set (Fin p → ℝ) := T '' K
  have hK'_sub : K' ⊆ unitCube p := by
    rintro _ ⟨x, hx, rfl⟩ k
    have hpos : 0 < M k - m k := sub_pos.mpr (hm_lt_M k)
    exact ⟨div_nonneg (sub_nonneg.mpr (hxmin k x hx)) (le_of_lt hpos),
      (div_le_one hpos).mpr (sub_le_sub_right (hxmax k x hx) _)⟩
  have hK'_conv : Convex ℝ K' := hK.1.affine_image T
  have hK'_ne_cube : K' ≠ unitCube p := fun hEq => by
    have hpar : IsParallelotope K' := hEq ▸ isParallelotope_unitCube p
    exact hNotPar ((isParallelotope_image_of_injOn T hT_inj.injOn).mp hpar)
  -- Some corner c₀ of unitCube p is missing from K'!
  have hex_miss : ∃ c₀ : Fin p → Bool, cornerVec c₀ ∉ K' := by
    by_contra hall; push Not at hall
    apply hK'_ne_cube
    refine Set.Subset.antisymm hK'_sub ?_
    refine (unitCube_subset_convexHull_corners p).trans (convexHull_min ?_ hK'_conv)
    rintro _ ⟨c₀, rfl⟩; exact hall c₀
  obtain ⟨c₀, hc₀_miss⟩ := hex_miss
  -- Reflect coordinates where c₀ k = false so that the all-ones corner is missing!
  let R : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
    { toFun := fun z k => if c₀ k then z k else 1 - z k
      linear :=
        { toFun := fun v k => if c₀ k then v k else -v k
          map_add' := fun u v => by ext k; by_cases hc : c₀ k <;> simp [hc] <;> ring
          map_smul' := fun c u => by ext k; by_cases hc : c₀ k <;> simp [hc] }
      map_vadd' := fun z v => by ext k; simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]; split_ifs <;> ring }
  have hR_inv : ∀ z, R (R z) = z := fun z => by
    ext k; dsimp only [R, AffineMap.coe_mk]; cases c₀ k <;> simp
  have hR_inj : Function.Injective R := Function.LeftInverse.injective hR_inv
  let RT : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) := R.comp T
  have hRT_inj : Function.Injective RT := hR_inj.comp hT_inj
  let K'' : Set (Fin p → ℝ) := RT '' K
  have hK''_eq : K'' = R '' K' := Set.image_comp R T K
  have hK''_body : IsConvexBody K'' :=
    ⟨hK.1.affine_image RT, hK.2.1.image RT.continuous_of_finiteDimensional, hK.2.2.image RT⟩
  have hK''_dim : affineDim K'' = p :=
    (affineDim_image_of_injOn RT hRT_inj.injOn).trans hdim
  have hK''_int : intrinsicInterior ℝ K'' = interior K'' :=
    intrinsicInterior_eq_interior_of_affineDim_eq hK''_body.2.2 hK''_dim
  have hK''_front : intrinsicFrontier ℝ K'' = frontier K'' :=
    intrinsicFrontier_eq_frontier_of_affineDim_eq hK''_body.2.2 hK''_dim
  have hK''_sub : K'' ⊆ unitCube p := by
    rw [hK''_eq]; rintro _ ⟨z, hz, rfl⟩ k
    have hzk := hK'_sub hz k
    change (if c₀ k then z k else 1 - z k) ∈ Set.Icc (0 : ℝ) 1
    cases hc : c₀ k
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith [hzk.2], by linarith [hzk.1]⟩
    · simp only [hc, ↓reduceIte]; exact hzk
  have hones_miss : (fun _ : Fin p => (1 : ℝ)) ∉ K'' := by
    rw [hK''_eq]; rintro ⟨z, hz, hRz⟩
    apply hc₀_miss
    have hz_eq : z = cornerVec c₀ := by
      have h1 := congrArg R hRz
      change R (R z) = R (fun _ => 1) at h1
      rw [hR_inv] at h1; rw [h1]
      ext k; change (if c₀ k then (1 : ℝ) else 1 - 1) = _; cases hc : c₀ k <;> simp [hc, cornerVec]
    exact hz_eq ▸ hz
  have hK''_attains1 : ∀ k : Fin p, ∃ y ∈ K'', y k = 1 := fun k => by
    cases hc : c₀ k
    · refine ⟨RT (xmin k), ⟨xmin k, hxminK k, rfl⟩, ?_⟩
      simp [RT, R, T, hc, m]
    · refine ⟨RT (xmax k), ⟨xmax k, hxmaxK k, rfl⟩, ?_⟩
      have hpos : M k - m k ≠ 0 := ne_of_gt (sub_pos.mpr (hm_lt_M k))
      simp [RT, R, T, hc, M, m, div_self hpos]
  -- Standard universal orthant illumination on K''!
  have hK''_orth : ∀ f : (Fin p → Bool) → (Fin p → ℝ),
      (∀ s k, if s k then 0 < f s k else f s k < 0) →
      Illuminates K'' (Set.range f) := by
    intro f hf
    let perm : (Fin (affineDim K) → Bool) → (Fin p → Bool) :=
      fun s k => if c₀ k then s (idxK k) else !(s (idxK k))
    let g : (Fin (affineDim K) → Bool) → (Fin p → ℝ) := fun s =>
      Leq.symm (fun k => (M k - m k) * (if c₀ k then f (perm s) k else -(f (perm s) k)))
    have hg_orth : ∀ s, g s ∈ openOrthantSub A s := fun s => by
      refine ⟨hvecK.symm ▸ Submodule.mem_top, fun k' => ?_⟩
      let k := idxK.symm k'
      have hk' : idxK k = k' := Equiv.apply_symm_apply idxK k'
      have hAk : A k' ⟨g s, hvecK.symm ▸ Submodule.mem_top⟩ = Leq (g s) k := by
        change A k' (eTop (g s)) = A (idxK k) (eTop (g s)); rw [hk']
      rw [hAk, Leq.apply_symm_apply]
      have hpos : 0 < M k - m k := sub_pos.mpr (hm_lt_M k)
      have hfk := hf (perm s) k
      cases hc : c₀ k
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, perm, hk'] at hfk ⊢
        cases hs : s k'
        · simp only [hs, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hfk ⊢
          nlinarith
        · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfk ⊢
          nlinarith
      · simp only [hc, ↓reduceIte, perm, hk'] at hfk ⊢
        cases hs : s k'
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hfk ⊢
          nlinarith
        · simp only [hs, ↓reduceIte] at hfk ⊢
          nlinarith
    have hg_illum := hA_orth g hg_orth
    intro z hz_front
    rw [intrinsicFrontier_image_of_injOn RT hRT_inj.injOn] at hz_front
    rcases hz_front with ⟨x, hx_front, rfl⟩
    obtain ⟨v, ⟨s, rfl⟩, hill⟩ := hg_illum x hx_front
    have hRTg : RT.linear (g s) = f (perm s) := by
      ext k
      change R.linear (T.linear (g s)) k = f (perm s) k
      simp only [R, T, LinearMap.coe_mk, AddHom.coe_mk, g, Leq.apply_symm_apply]
      have hpos : M k - m k ≠ 0 := ne_of_gt (sub_pos.mpr (hm_lt_M k))
      cases hc : c₀ k <;> simp [hc, neg_div, mul_div_cancel_left₀ _ hpos]
    refine ⟨f (perm s), ⟨perm s, rfl⟩, ?_⟩
    rw [← hRTg]
    exact illuminatesBy_image_of_injOn_forward RT hRT_inj.injOn hill
  -- Positive distance δ = min_{x ∈ K''} max_k (1 - x k) > 0
  have hpne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let gap : (Fin p → ℝ) → ℝ := fun x => Finset.univ.sup' hpne (fun k => 1 - x k)
  have hgap_cont : Continuous gap := by
    have : ∀ (s : Finset (Fin p)) (hs : s.Nonempty), Continuous (fun x : Fin p → ℝ => s.sup' hs (fun k => 1 - x k)) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => exact False.elim (Finset.not_nonempty_empty hs)
      | cons a s ha ih =>
        by_cases hse : s.Nonempty
        · simp_rw [Finset.sup'_cons hse]
          exact (continuous_const.sub (continuous_apply a)).sup (ih hse)
        · rw [Finset.not_nonempty_iff_eq_empty] at hse; subst hse
          simpa using (by fun_prop : Continuous fun x : Fin p → ℝ => 1 - x a)
    exact this Finset.univ hpne
  obtain ⟨x₀, hx₀K'', hx₀_min⟩ := hK''_body.2.1.exists_isMinOn hK''_body.2.2 hgap_cont.continuousOn
  let δ := gap x₀
  have hδ_pos : 0 < δ := by
    have hex_lt : ∃ k : Fin p, x₀ k < 1 := by
      by_contra hall; push Not at hall
      apply hones_miss
      have hEq : x₀ = fun _ => 1 := funext fun k => le_antisymm (hK''_sub hx₀K'' k).2 (hall k)
      exact hEq ▸ hx₀K''
    obtain ⟨k, hk⟩ := hex_lt
    have hle : 1 - x₀ k ≤ gap x₀ := Finset.le_sup' (fun j => 1 - x₀ j) (Finset.mem_univ k)
    linarith
  have hgap_ge : ∀ x ∈ K'', ∃ i : Fin p, δ ≤ 1 - x i := fun x hx => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hpne (fun k => 1 - x k)
    have hmin : gap x₀ ≤ gap x := hx₀_min hx
    exact ⟨i, by linarith⟩
  -- Build 2^p - 1 directions omitting s₀ = fun _ => false!
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  let s₀ : Fin p → Bool := fun _ => false
  let singleSign : Fin p → (Fin p → Bool) := fun i k => decide (k = i)
  let dirOf : (Fin p → Bool) → (Fin p → ℝ) := fun s =>
    if h : ∃ i : Fin p, s = singleSign i then
      fun k => if k = Classical.choose h then ε else -1
    else
      fun k => if s k then 1 else -1
  let V : Finset (Fin p → ℝ) := (Finset.univ.erase s₀).image dirOf
  have hV_card : V.card ≤ 2 ^ p - 1 := by
    calc V.card ≤ (Finset.univ.erase s₀).card := Finset.card_image_le
      _ = (Finset.univ : Finset (Fin p → Bool)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ s₀)
      _ = 2 ^ p - 1 := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdir_orth : ∀ (s : Fin p → Bool) (k : Fin p),
      if s k then 0 < dirOf s k else dirOf s k < 0 := by
    intro s k
    by_cases h : ∃ i : Fin p, s = singleSign i
    · simp only [dirOf, dif_pos h]
      have hs := Classical.choose_spec h
      have hsk : s k = decide (k = Classical.choose h) := congrFun hs k
      rw [hsk]
      by_cases hki : k = Classical.choose h
      · simp [hki, hε_pos]
      · simp [hki]
    · simp only [dirOf, dif_neg h]
      cases s k <;> norm_num
  have hdir_single : ∀ i : Fin p, dirOf (singleSign i) = fun k => if k = i then ε else -1 := by
    intro i
    have hex : ∃ j : Fin p, singleSign i = singleSign j := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := by
      have hspec := congrFun (Classical.choose_spec hex) i
      simp only [singleSign, decide_true] at hspec
      exact (of_decide_eq_true hspec.symm).symm
    simp only [dirOf, dif_pos hex, hch]
  -- Show V illuminates K''!
  have hV_illum : Illuminates K'' (V : Set (Fin p → ℝ)) := by
    intro x hx_front
    by_contra hnot_V
    have hxK'' : x ∈ K'' := (intrinsicFrontier_eq_sdiff hK''_body.isClosed ▸ hx_front).1
    -- Every nonzero sign pattern s ≠ s₀ has dirOf s ∈ V failing at x; hence EVERY vector in
    -- the all-negative orthant s₀ MUST illuminate x!
    have hs₀_all : ∀ u : Fin p → ℝ, (∀ k, u k < 0) → IlluminatesBy K'' u x := by
      intro u hu
      by_contra hu_fail
      let f : (Fin p → Bool) → (Fin p → ℝ) := fun s => if s = s₀ then u else dirOf s
      have hf_orth : ∀ s k, if s k then 0 < f s k else f s k < 0 := fun s k => by
        by_cases hs : s = s₀
        · subst hs; simp [f, s₀, hu k]
        · simp only [f, if_neg hs]; exact hdir_orth s k
      obtain ⟨v, ⟨s, rfl⟩, hv_ill⟩ := hK''_orth f hf_orth x hx_front
      by_cases hs : s = s₀
      · simp only [f, if_pos hs] at hv_ill; exact hu_fail hv_ill
      · simp only [f, if_neg hs] at hv_ill
        exact hnot_V ⟨dirOf s, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩, rfl⟩), hv_ill⟩
    -- Pick i with δ ≤ 1 - x i; consider u := dirOf (singleSign i) ∈ V!
    obtain ⟨i, hi_gap⟩ := hgap_ge x hxK''
    have hsi_ne : singleSign i ≠ s₀ := fun h => by
      have := congrFun h i; simp [singleSign, s₀] at this
    let u : Fin p → ℝ := fun k => if k = i then ε else -1
    have hu_fail : ¬ IlluminatesBy K'' u x := fun hill =>
      hnot_V ⟨u, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨singleSign i, Finset.mem_erase.mpr ⟨hsi_ne, Finset.mem_univ _⟩, hdir_single i⟩), hill⟩
    -- Separate open convex interior K'' from the convex ray Rray = {x + t • u | t > 0}!
    let Rray : Set (Fin p → ℝ) := {z | ∃ t : ℝ, 0 < t ∧ z = x + t • u}
    have hRray_conv : Convex ℝ Rray := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, by rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith, ?_⟩
      calc a • (x + t₁ • u) + b • (x + t₂ • u)
          = (a + b) • x + (a * t₁ + b * t₂) • u := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
        _ = x + (a * t₁ + b * t₂) • u := by rw [hab, one_smul]
    have hdisj : Disjoint (interior K'') Rray := by
      rw [Set.disjoint_iff]
      rintro z ⟨hz_int, t, ht, rfl⟩
      exact hu_fail ⟨t, ht, hK''_int.symm ▸ hz_int⟩
    obtain ⟨w, c, hw_lt, hw_ge⟩ :=
      geometric_hahn_banach_open hK''_body.1.interior isOpen_interior hRray_conv hdisj
    obtain ⟨p₀, hp₀_int⟩ := hK''_body.intrinsicInterior_nonempty
    have hp₀_int' : p₀ ∈ interior K'' := hK''_int ▸ hp₀_int
    have hwc_K'' : ∀ z ∈ K'', w z ≤ c := fun z hz => by
      by_contra hgt; push Not at hgt
      let η : ℝ := min (1 / 2 : ℝ) ((w z - c) / (2 * (|w p₀ - w z| + 1)))
      have hη0 : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hgt) (by positivity))
      have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hseg : (1 - η) • z + η • p₀ ∈ openSegment ℝ p₀ z :=
        ⟨η, 1 - η, hη0, sub_pos.mpr hη1, by ring, by abel⟩
      have hmem_int : (1 - η) • z + η • p₀ ∈ interior K'' := hK''_int ▸
        hK''_body.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hp₀_int (subset_intrinsicClosure hz) hseg
      have hlt := hw_lt _ hmem_int
      simp only [map_add, map_smul, smul_eq_mul] at hlt
      have hη_le : η ≤ (w z - c) / (2 * (|w p₀ - w z| + 1)) := min_le_right _ _
      have hmul : η * (|w p₀ - w z| + 1) ≤ (w z - c) / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|w p₀ - w z| + 1))).mp hη_le
        linarith
      have habs : η * (w z - w p₀) ≤ η * |w p₀ - w z| := by
        have : w z - w p₀ ≤ |w p₀ - w z| := by rw [abs_sub_comm]; exact le_abs_self _
        exact mul_le_mul_of_nonneg_left this (le_of_lt hη0)
      nlinarith
    have hwx_ge : c ≤ w x := by
      by_contra hlt; push Not at hlt
      let t : ℝ := (c - w x) / (2 * (|w u| + 1))
      have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
      have hge := hw_ge (x + t • u) ⟨t, ht0, rfl⟩
      simp only [map_add, map_smul, smul_eq_mul] at hge
      have hmul : t * (|w u| + 1) = (c - w x) / 2 := by
        dsimp only [t]; have hne : |w u| + 1 ≠ 0 := by positivity
        field_simp [hne]
      have habs : t * w u ≤ t * |w u| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ht0)
      nlinarith
    have hwx_eq : w x = c := le_antisymm (hwc_K'' x hxK'') hwx_ge
    have hwu_nn : 0 ≤ w u := by
      have hge := hw_ge (x + (1 : ℝ) • u) ⟨1, zero_lt_one, rfl⟩
      simp only [one_smul, map_add, hwx_eq] at hge; linarith
    -- Every coordinate weight wk k := w (Pi.single k 1) is nonnegative!
    let wk : Fin p → ℝ := fun k => w (Pi.single k 1)
    have hw_expand : ∀ v : Fin p → ℝ, w v = ∑ k : Fin p, v k * wk k := fun v => by
      have hv : v = ∑ k : Fin p, v k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    have hwk_nn : ∀ k : Fin p, 0 ≤ wk k := fun k => by
      by_contra hneg; push Not at hneg
      let Sabs : ℝ := ∑ j : Fin p, |wk j|
      have hSnn : 0 ≤ Sabs := Finset.sum_nonneg fun _ _ => abs_nonneg _
      let η : ℝ := (-wk k) / (2 * (Sabs + 1))
      have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
      let zneg : Fin p → ℝ := fun j => if j = k then -1 else -η
      have hzneg_neg : ∀ j : Fin p, zneg j < 0 := fun j => by
        dsimp only [zneg]; split_ifs <;> linarith
      obtain ⟨t, ht, hmem_int⟩ := hs₀_all zneg hzneg_neg
      have hle := hwc_K'' (x + t • zneg) (intrinsicInterior_subset hmem_int)
      rw [map_add, map_smul, smul_eq_mul, hwx_eq] at hle
      have hwz_pos : 0 < w zneg := by
        rw [hw_expand zneg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hk_term : zneg k * wk k = -wk k := by simp [zneg]
        have hrest : |∑ j ∈ Finset.univ.erase k, zneg j * wk j| ≤ η * Sabs := by
          calc |∑ j ∈ Finset.univ.erase k, zneg j * wk j|
              ≤ ∑ j ∈ Finset.univ.erase k, |zneg j * wk j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j ∈ Finset.univ.erase k, η * |wk j| := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk : j ≠ k := Finset.ne_of_mem_erase hj
                simp [zneg, hjk, abs_mul, abs_neg, abs_of_pos hη_pos]
            _ = η * ∑ j ∈ Finset.univ.erase k, |wk j| := (Finset.mul_sum _ _ _).symm
            _ ≤ η * Sabs := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _)
                (le_of_lt hη_pos)
        have hηS : η * Sabs ≤ (-wk k) / 2 := by
          have h1 : η * (Sabs + 1) = (-wk k) / 2 := by
            dsimp only [η]; have hne : Sabs + 1 ≠ 0 := by linarith
            field_simp [hne]
          nlinarith
        have hlo := (abs_le.mp hrest).1
        linarith
      nlinarith
    -- Now compare w u ≥ 0 with w y ≤ w x for y ∈ K'' with y i = 1!
    have hwu_eval : w u = ε * wk i - ∑ j ∈ Finset.univ.erase i, wk j := by
      rw [hw_expand u, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_t : u i * wk i = ε * wk i := by simp [u]
      have hrest : ∑ j ∈ Finset.univ.erase i, u j * wk j = -(∑ j ∈ Finset.univ.erase i, wk j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj; simp [u, hji]
      rw [hi_t, hrest]; ring
    have hwki_pos : 0 < wk i := by
      rcases eq_or_lt_of_le (hwk_nn i) with h0 | hpos
      · exfalso
        have hwu0 : w u = -(∑ j ∈ Finset.univ.erase i, wk j) := by
          rw [hwu_eval, ← h0, mul_zero, zero_sub]
        have hsum0 : ∑ j ∈ Finset.univ.erase i, wk j = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => hwk_nn j)
        have hall0 : ∀ j : Fin p, wk j = 0 := fun j => by
          by_cases hji : j = i
          · exact hji ▸ h0.symm
          · have hle := Finset.single_le_sum (fun l _ => hwk_nn l) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            exact le_antisymm (by linarith) (hwk_nn j)
        have hw0 : ∀ z, w z = 0 := fun z => by
          rw [hw_expand z]; exact Finset.sum_eq_zero fun j _ => by rw [hall0 j, mul_zero]
        have hlt := hw_lt p₀ hp₀_int'
        rw [hw0 p₀, ← hwx_eq, hw0 x] at hlt
        exact lt_irrefl 0 hlt
      · exact hpos
    obtain ⟨y, hyK'', hyi⟩ := hK''_attains1 i
    have hwy_le : w y ≤ w x := by rw [hwx_eq]; exact hwc_K'' y hyK''
    have hdiff_nn : 0 ≤ w (x - y) := by rw [map_sub]; linarith
    rw [hw_expand (x - y), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hdiff_nn
    have hrest_le : ∑ j ∈ Finset.univ.erase i, (x - y) j * wk j ≤ ∑ j ∈ Finset.univ.erase i, wk j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hxj : x j ≤ 1 := (hK''_sub hxK'' j).2
      have hyj : 0 ≤ y j := (hK''_sub hyK'' j).1
      simp only [Pi.sub_apply]
      nlinarith [hwk_nn j]
    have hi_term : (x - y) i * wk i = -(1 - x i) * wk i := by simp only [Pi.sub_apply, hyi]; ring
    rw [hi_term] at hdiff_nn
    -- δ * wk i ≤ (1 - x i) * wk i ≤ ∑_{j ≠ i} wk j ≤ ε * wk i = (δ / 2) * wk i, contradiction!
    have hstep1 : δ * wk i ≤ (1 - x i) * wk i := mul_le_mul_of_nonneg_right hi_gap (le_of_lt hwki_pos)
    have hstep2 : ε * wk i = (δ / 2) * wk i := rfl
    nlinarith [hwu_nn, hwu_eval, hdiff_nn, hrest_le, hstep1, hstep2, hδ_pos, hwki_pos]
  -- Conclude illuminationNumber K = illuminationNumber K'' ≤ V.card ≤ 2^p - 1!
  rw [← illuminationNumber_image_of_injOn RT hRT_inj.injOn (K := K)]
  exact le_trans (illuminationNumber_le_of_illuminates (hK''_body.intrinsicFrontier_nonempty (by omega)) hV_illum) hV_card

theorem lemma_2_3_minkowski_sum {p : ℕ} (hp : 1 ≤ p) {B C : Set (Fin p → ℝ)}
    (hB : IsParallelotope B) (hBdim : affineDim B = p)
    (hC : IsConvexBody C) :
    HasUniversalOrthantIllum ((fun xy : (Fin p → ℝ) × (Fin p → ℝ) => xy.1 + xy.2) '' (B ×ˢ C)) := by
  classical
  let M : Set (Fin p → ℝ) := (fun xy : (Fin p → ℝ) × (Fin p → ℝ) => xy.1 + xy.2) '' (B ×ˢ C)
  rcases hB with ⟨e0, he0_inj, he0_img⟩
  let castB : (Fin p → ℝ) ≃ₗ[ℝ] (Fin (affineDim B) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hBdim]))
  let e : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) := e0.comp castB.toAffineMap
  have he_inj : Function.Injective e := he0_inj.comp castB.injective
  have he_img : e '' unitCube p = B := by
    rw [← he0_img]; ext z
    simp only [e, Set.mem_image, AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨castB u, fun k => hu _, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨castB.symm u, fun k => hu _, ?_⟩
      change e0 (castB (castB.symm u)) = e0 u; rw [castB.apply_symm_apply]
  have hlin_inj : Function.Injective e.linear := fun u₁ u₂ hEq => by
    have h1 := e.map_vadd 0 u₁; have h2 := e.map_vadd 0 u₂
    simp only [vadd_eq_add, add_zero] at h1 h2; exact he_inj (by rw [h1, h2, hEq])
  let L : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofInjectiveEndo e.linear hlin_inj
  have hBne : B.Nonempty := ⟨e 0, he_img ▸ ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hBcomp : IsCompact B := he_img ▸ (isConvexBody_unitCube p).2.1.image e.continuous_of_finiteDimensional
  have hMcomp : IsCompact M :=
    (hBcomp.prod hC.2.1).image (continuous_fst.add continuous_snd)
  obtain ⟨c₀, hc₀⟩ := hC.2.2
  have hMne : M.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hBne
    exact ⟨b₀ + c₀, ⟨(b₀, c₀), ⟨hb₀, hc₀⟩, rfl⟩⟩
  have hMdim : affineDim M = p := by
    apply le_antisymm (le_trans (Submodule.finrank_le _) (by rw [Module.finrank_fin_fun]))
    have hBtr : (fun b => b + c₀) '' B ⊆ M := by
      rintro _ ⟨b, hb, rfl⟩; exact ⟨(b, c₀), ⟨hb, hc₀⟩, rfl⟩
    let tr : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
      { toFun := fun b => b + c₀, linear := LinearMap.id
        map_vadd' := fun b v => by simp only [vadd_eq_add, LinearMap.id_apply]; abel }
    have htr_inj : Function.Injective tr := fun a b h => add_right_cancel h
    have hdim_tr : affineDim ((fun b => b + c₀) '' B) = p :=
      (affineDim_image_of_injOn tr htr_inj.injOn (K := B)).trans hBdim
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hBtr)
    exact le_trans (le_of_eq hdim_tr.symm) hle
  have hvecM : vectorSpan ℝ M = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hMdim)
  have hMint : intrinsicInterior ℝ M = interior M :=
    intrinsicInterior_eq_interior_of_affineDim_eq hMne hMdim
  have hBint : intrinsicInterior ℝ B = interior B :=
    intrinsicInterior_eq_interior_of_affineDim_eq hBne hBdim
  have hadd_int : ∀ b ∈ interior B, ∀ c ∈ C, b + c ∈ interior M := fun b hb c hc => by
    let U : Set (Fin p → ℝ) := (fun x => x - c) ⁻¹' interior B
    have hU_open : IsOpen U := isOpen_interior.preimage (continuous_id.sub continuous_const)
    have hU_sub : U ⊆ M := fun x hx =>
      ⟨(x - c, c), ⟨interior_subset hx, hc⟩, sub_add_cancel x c⟩
    exact interior_maximal hU_sub hU_open (by simpa [U] using hb)
  -- Coordinate dual basis A_M on vectorSpan ℝ M pulled back from L.symm!
  let eTopM : vectorSpan ℝ M ≃ₗ[ℝ] (Fin p → ℝ) :=
    (LinearEquiv.ofEq _ _ hvecM).trans Submodule.topEquiv
  let idxM : Fin p ≃ Fin (affineDim M) := Equiv.cast (by rw [hMdim])
  let stdDual : Module.Basis (Fin p) ℝ (Module.Dual ℝ (Fin p → ℝ)) := (Pi.basisFun ℝ (Fin p)).dualBasis
  let AM : Module.Basis (Fin (affineDim M)) ℝ (Module.Dual ℝ (vectorSpan ℝ M)) :=
    (stdDual.map (LinearEquiv.dualMap (eTopM.trans L.symm))).reindex idxM
  have hAM_eval : ∀ (k : Fin p) (v : Fin p → ℝ) (hv : v ∈ vectorSpan ℝ M),
      AM (idxM k) ⟨v, hv⟩ = L.symm v k := fun k v hv => by
    simp only [AM, stdDual, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.map_apply, LinearEquiv.dualMap_apply, LinearEquiv.trans_apply,
      eTopM, Module.Basis.dualBasis_apply, Pi.basisFun_repr]
    rfl
  refine ⟨AM, fun f hf x hx_front => ?_⟩
  have hxM : x ∈ M := (intrinsicFrontier_eq_sdiff hMcomp.isClosed ▸ hx_front).1
  rcases hxM with ⟨⟨b, c⟩, ⟨hbB, hcC⟩, rfl⟩
  rw [← he_img] at hbB
  rcases hbB with ⟨y, hy_cube, rfl⟩
  let sP : Fin p → Bool := fun k => decide (y k < 1 / 2)
  let sM : Fin (affineDim M) → Bool := fun k' => sP (idxM.symm k')
  let v := f sM
  let u := L.symm v
  have hu_sign : ∀ k : Fin p, if sP k then 0 < u k else u k < 0 := fun k => by
    rcases hf sM with ⟨hvM, hsigns⟩
    have hk' := hsigns (idxM k)
    have hsEq : sM (idxM k) = sP k := by simp [sM]
    rw [hsEq, hAM_eval k v hvM] at hk'
    exact hk'
  let bd : Fin p → ℝ := fun k => if y k < 1 / 2 then (1 - y k) / (|u k| + 1) else y k / (|u k| + 1)
  have hbd_pos : ∀ k : Fin p, 0 < bd k := fun k => by
    dsimp only [bd]; split_ifs with h
    · exact div_pos (by linarith [(hy_cube k).2]) (by positivity)
    · exact div_pos (by linarith) (by positivity)
  have hbd_ne : (Finset.univ.image bd : Finset ℝ).Nonempty :=
    ⟨bd ⟨0, hp⟩, Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩⟩
  let t0 : ℝ := (Finset.univ.image bd : Finset ℝ).min' hbd_ne / 2
  have ht0_pos : 0 < t0 := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image bd : Finset ℝ) hbd_ne)
    dsimp only [t0]; rw [← hk]; exact half_pos (hbd_pos k)
  have ht0_lt : ∀ k : Fin p, t0 < bd k := fun k => by
    have hle := Finset.min'_le (Finset.univ.image bd : Finset ℝ) (bd k)
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    dsimp only [t0]; linarith [hbd_pos k]
  have hy_int : y + t0 • u ∈ intrinsicInterior ℝ (unitCube p) := by
    rw [intrinsicInterior_unitCube]; intro k
    have htk := ht0_lt k; have hdu : (0 : ℝ) < |u k| + 1 := by positivity
    have hy0 : 0 ≤ y k := (hy_cube k).1; have hy1 : y k ≤ 1 := (hy_cube k).2
    have hs := hu_sign k
    by_cases hlt : y k < 1 / 2
    · simp only [sP, hlt, decide_true, ↓reduceIte] at hs
      simp only [bd, if_pos hlt] at htk
      have hmul : t0 * (|u k| + 1) < 1 - y k := (lt_div_iff₀ hdu).mp htk
      have h1 : t0 * u k ≤ t0 * |u k| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ht0_pos)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
    · simp only [sP, hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [bd, if_neg hlt] at htk
      have hmul : t0 * (|u k| + 1) < y k := (lt_div_iff₀ hdu).mp htk
      have h1 : t0 * (-u k) ≤ t0 * |u k| := mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt ht0_pos)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
  have hb_int : e y + t0 • v ∈ interior B := by
    rw [← hBint, ← he_img]
    have hv_eq : e.linear u = v := L.apply_symm_apply v
    have h2 : e (y + t0 • u) = e y + t0 • v := by
      have hmap := e.map_vadd y (t0 • u)
      simp only [vadd_eq_add, map_smul, hv_eq] at hmap
      rw [add_comm (t0 • u) y] at hmap; rw [hmap, add_comm]
    rw [← h2, intrinsicInterior_image_of_injOn e he_inj.injOn]
    exact ⟨y + t0 • u, hy_int, rfl⟩
  refine ⟨v, ⟨sM, rfl⟩, t0, ht0_pos, ?_⟩
  rw [hMint]
  have hsum : e y + c + t0 • v = (e y + t0 • v) + c := by abel
  rw [hsum]
  exact hadd_int _ hb_int c hcC

/-- Helper for Lemma 2.4: given a parallelotope supporting facet `B = {x ∈ K | φ x = 0}` of
codimension 1 whose distinct vertices are pairwise antipodal in `K`, construct an affine map
`Ψ : E →ᵃ[ℝ] (Fin p → ℝ) × ℝ` injective on `affineSpan ℝ K` with `(Ψ z).2 = φ z`,
`Ψ '' B = unitCube p ×ˢ {0}`, and `Ψ '' K ⊆ unitCube p ×ˢ [0, 1]`. -/
private lemma exists_prism_coords {K : Set E} (hK : IsConvexBody K) (hd : 2 ≤ affineDim K)
    (φ : E →ᵃ[ℝ] ℝ) (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {p : ℕ} (hp : affineDim {x ∈ K | φ x = 0} = p) (hpd : p + 1 = affineDim K)
    (hBpar : IsParallelotope {x ∈ K | φ x = 0})
    (hBantip : ∀ x y, IsVertex {z ∈ K | φ z = 0} x → IsVertex {z ∈ K | φ z = 0} y →
      x ≠ y → AreAntipodal K x y) :
    ∃ Ψ : E →ᵃ[ℝ] (Fin p → ℝ) × ℝ,
      Set.InjOn Ψ (affineSpan ℝ K) ∧
      (∀ z, (Ψ z).2 = φ z) ∧
      Ψ '' {x ∈ K | φ x = 0} = unitCube p ×ˢ {(0 : ℝ)} ∧
      Ψ '' K ⊆ unitCube p ×ˢ Set.Icc (0 : ℝ) 1 := by
  classical
  let B : Set E := {x ∈ K | φ x = 0}
  rcases hBpar with ⟨eB0, heB0_inj, heB0_img⟩
  let castB : (Fin p → ℝ) ≃ₗ[ℝ] (Fin (affineDim B) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [show affineDim B = p from hp]))
  let eB : (Fin p → ℝ) →ᵃ[ℝ] E := eB0.comp castB.toAffineMap
  have heB_inj : Function.Injective eB := heB0_inj.comp castB.injective
  have heB_img : eB '' unitCube p = B := by
    dsimp only [B]; rw [← heB0_img]; ext z
    simp only [eB, Set.mem_image, AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨castB u, fun k => hu _, rfl⟩
    · rintro ⟨u, hu, rfl⟩; refine ⟨castB.symm u, fun k => hu _, ?_⟩
      change eB0 (castB (castB.symm u)) = eB0 u; rw [castB.apply_symm_apply]
  have hcorner_vert : ∀ b : Fin p → Bool, IsVertex B (eB (cornerVec b)) := fun b => by
    refine ⟨heB_img ▸ ⟨cornerVec b, cornerVec_mem_unitCube b, rfl⟩, fun x hx y hy hseg => ?_⟩
    rcases heB_img.symm ▸ hx with ⟨u, hu, rfl⟩
    rcases heB_img.symm ▸ hy with ⟨v, hv, rfl⟩
    rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
    have hs' : s = 1 - t := by linarith
    have hline : s • u + t • v = AffineMap.lineMap u v t := by rw [AffineMap.lineMap_apply_module, hs']
    have hcomb' : s • u + t • v = cornerVec b := heB_inj (by
      rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs']; exact hcomb)
    apply congrArg eB; ext k
    have hk : s * u k + t * v k = cornerVec b k := congrFun hcomb' k
    cases hb : b k
    · simp only [cornerVec, hb, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      have h1 : 0 ≤ s * u k := mul_nonneg (le_of_lt hs) (hu k).1
      have h2 : 0 ≤ t * v k := mul_nonneg (le_of_lt ht) (hv k).1
      exact (mul_eq_zero.mp (by linarith : s * u k = 0)).resolve_left (ne_of_gt hs)
    · simp only [cornerVec, hb, ↓reduceIte] at hk ⊢
      have h1 : s * u k ≤ s * 1 := mul_le_mul_of_nonneg_left (hu k).2 (le_of_lt hs)
      have h2 : t * v k ≤ t * 1 := mul_le_mul_of_nonneg_left (hv k).2 (le_of_lt ht)
      have h3 : s * (1 - u k) = 0 := by linarith
      linarith [(mul_eq_zero.mp h3).resolve_left (ne_of_gt hs)]
  let o : E := eB 0
  have ho_vert : IsVertex B o := by
    have h0 : (0 : Fin p → ℝ) = cornerVec (fun _ => false) := by ext k; simp [cornerVec]
    dsimp only [o]; rw [h0]; exact hcorner_vert (fun _ => false)
  -- For each i : Fin p, antipodality of o and eB (Pi.single i 1) gives ψ_i : E →ᵃ[ℝ] ℝ
  have hψ_ex : ∀ i : Fin p, ∃ ψ : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ ∀ u : Fin p → ℝ, ψ (eB u) = u i := by
    intro i
    let vi : E := eB (Pi.single i 1)
    have hvi_vert : IsVertex B vi := by
      have h1 : Pi.single i (1 : ℝ) = cornerVec (fun k => decide (k = i)) := by
        ext k; simp [cornerVec, Pi.single_apply]
      dsimp only [vi]; rw [h1]; exact hcorner_vert (fun k => decide (k = i))
    have hne : o ≠ vi := fun h => by
      have h0 := congrFun (heB_inj h) i; simp at h0
    obtain ⟨_, _, ℓ, hℓ, hlt⟩ := hBantip o vi ho_vert hvi_vert hne
    have hden : 0 < ℓ vi - ℓ o := sub_pos.mpr hlt
    let ψ : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z => (ℓ z - ℓ o) / (ℓ vi - ℓ o)
        linear := (ℓ vi - ℓ o)⁻¹ • ℓ
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul, map_add]
          have hne0 : ℓ vi - ℓ o ≠ 0 := ne_of_gt hden
          field_simp [hne0]; ring }
    have hψ_K : ∀ z ∈ K, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z hz =>
      ⟨div_nonneg (sub_nonneg.mpr (hℓ z hz).1) (le_of_lt hden),
       (div_le_one hden).mpr (sub_le_sub_right (hℓ z hz).2 _)⟩
    have hψ_o : ψ o = 0 := by simp [ψ]
    have hψ_vi : ψ vi = 1 := by simp [ψ, div_self (ne_of_gt hden)]
    have hψ_vj : ∀ j : Fin p, j ≠ i → ψ (eB (Pi.single j 1)) = 0 := fun j hji => by
      have hvjB : eB (Pi.single j 1) ∈ B := heB_img ▸ ⟨Pi.single j 1, fun k => by
        by_cases hkj : k = j <;> simp [hkj], rfl⟩
      have hsumB : eB (Pi.single i 1 + Pi.single j 1) ∈ B := heB_img ▸ ⟨Pi.single i 1 + Pi.single j 1,
        fun k => by
          by_cases hki : k = i
          · subst hki; simp [hji.symm]
          · by_cases hkj : k = j
            · subst hkj; simp [hji]
            · simp [hki, hkj], rfl⟩
      have hlin_sum : ψ (eB (Pi.single i 1 + Pi.single j 1)) =
          ψ vi + ψ (eB (Pi.single j 1)) := by
        have h1 := eB.map_vadd 0 (Pi.single i 1 + Pi.single j 1)
        have h2 := eB.map_vadd 0 (Pi.single i 1)
        have h3 := eB.map_vadd 0 (Pi.single j 1)
        simp only [vadd_eq_add, add_zero, map_add] at h1 h2 h3
        have h4 : eB (Pi.single i 1 + Pi.single j 1) =
            o + (eB.linear (Pi.single i 1) + eB.linear (Pi.single j 1)) := by
          dsimp only [o]; rw [h1]; abel
        have h5 := ψ.map_vadd o (eB.linear (Pi.single i 1) + eB.linear (Pi.single j 1))
        have h6 := ψ.map_vadd o (eB.linear (Pi.single i 1))
        have h7 := ψ.map_vadd o (eB.linear (Pi.single j 1))
        simp only [vadd_eq_add, map_add, hψ_o, add_zero] at h5 h6 h7
        rw [add_comm _ o] at h5 h6 h7
        rw [h4, h5]
        have hvi_eq : vi = o + eB.linear (Pi.single i 1) := by dsimp only [vi, o]; rw [h2]; abel
        have hvj_eq : eB (Pi.single j 1) = o + eB.linear (Pi.single j 1) := by dsimp only [o]; rw [h3]; abel
        rw [hvi_eq, hvj_eq, h6, h7]
      have hle1 := (hψ_K _ hsumB.1).2
      have hge0 := (hψ_K _ hvjB.1).1
      linarith [hψ_vi, hlin_sum]
    have hψ_eB : ∀ u : Fin p → ℝ, ψ (eB u) = u i := fun u => by
      have hu : u = ∑ j : Fin p, u j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have heBu : eB u = o + ∑ j : Fin p, u j • eB.linear (Pi.single j 1) := by
        have h1 := eB.map_vadd 0 u
        simp only [vadd_eq_add, add_zero] at h1
        conv_lhs => rw [h1, hu, map_sum]
        rw [add_comm]; dsimp only [o]; congr 1
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hlin_j : ∀ j : Fin p, ψ.linear (eB.linear (Pi.single j 1)) = if j = i then 1 else 0 := fun j => by
        have h1 := eB.map_vadd 0 (Pi.single j 1)
        simp only [vadd_eq_add, add_zero] at h1
        have h2 := ψ.map_vadd o (eB.linear (Pi.single j 1))
        simp only [vadd_eq_add, hψ_o, add_zero] at h2
        rw [add_comm _ o] at h2
        have h3 : o + eB.linear (Pi.single j 1) = eB (Pi.single j 1) := by dsimp only [o]; rw [h1]; abel
        rw [h3] at h2
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, ← h2]; exact hψ_vi
        · rw [if_neg hji, ← h2]; exact hψ_vj j hji
      have h5 := ψ.map_vadd o (∑ j : Fin p, u j • eB.linear (Pi.single j 1))
      simp only [vadd_eq_add, hψ_o, add_zero, map_sum, map_smul, smul_eq_mul] at h5
      rw [add_comm _ o] at h5
      rw [heBu, h5]
      simp_rw [hlin_j]
      simp
    exact ⟨ψ, hψ_K, hψ_eB⟩
  choose ψ hψ_K hψ_eB using hψ_ex
  let Ψ : E →ᵃ[ℝ] (Fin p → ℝ) × ℝ :=
    { toFun := fun z => (fun i => ψ i z, φ z)
      linear :=
        { toFun := fun v => (fun i => (ψ i).linear v, φ.linear v)
          map_add' := fun u v => by ext i; exact map_add (ψ i).linear u v; exact map_add φ.linear u v
          map_smul' := fun c u => by ext i; exact map_smul (ψ i).linear c u; exact map_smul φ.linear c u }
      map_vadd' := fun z v => by
        ext i
        · exact (ψ i).map_vadd z v
        · exact φ.map_vadd z v }
  -- Check Ψ is injective on affineSpan ℝ K!
  have hΨ_inj : Set.InjOn Ψ (affineSpan ℝ K) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hdiff_K : z₁ - z₂ ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan hz₁ hz₂
    have hφ0 : φ.linear (z₁ - z₂) = 0 := by
      have h1 := φ.map_vadd z₂ (z₁ - z₂)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      have hφeq : φ z₁ = φ z₂ := congrArg Prod.snd hEq
      linarith
    -- vectorSpan ℝ B = (vectorSpan ℝ K) ⊓ ker φ.linear!
    have hB_le_ker : vectorSpan ℝ B ≤ LinearMap.ker φ.linear := fun v hv =>
      LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun z hz => hz.2) v hv)
    have hker_lt : LinearMap.ker φ.linear ⊓ vectorSpan ℝ K < vectorSpan ℝ K := by
      refine lt_of_le_of_ne inf_le_right fun hEq' => ?_
      obtain ⟨c₀, hc₀K, hc₀1⟩ : ∃ c₀ ∈ K, φ c₀ = 1 := by
        have h1 : (1 : ℝ) ∈ φ '' K := hφ.symm ▸ ⟨zero_le_one, le_rfl⟩
        exact h1
      have hoK : o ∈ K := ho_vert.1.1
      have hmem : c₀ - o ∈ LinearMap.ker φ.linear := (hEq'.symm ▸ vsub_mem_vectorSpan ℝ hc₀K hoK).1
      have h1 := φ.map_vadd o (c₀ - o)
      simp only [vadd_eq_add, sub_add_cancel, ho_vert.1.2, hc₀1, LinearMap.mem_ker.mp hmem, add_zero] at h1
      norm_num at h1
    have hfin_lt : Module.finrank ℝ ↥(LinearMap.ker φ.linear ⊓ vectorSpan ℝ K) < affineDim K :=
      Submodule.finrank_lt_finrank_of_lt hker_lt
    have hB_eq_inf : vectorSpan ℝ B = LinearMap.ker φ.linear ⊓ vectorSpan ℝ K :=
      Submodule.eq_of_le_of_finrank_eq (le_inf hB_le_ker (vectorSpan_mono ℝ fun _ hz => hz.1)) (by
        have hle_fin := Submodule.finrank_mono (le_inf hB_le_ker (vectorSpan_mono ℝ fun _ hz => hz.1))
        have hBp : affineDim B = p := hp
        change affineDim B ≤ _ at hle_fin
        change affineDim B = _
        omega)
    have hdiff_B : z₁ - z₂ ∈ vectorSpan ℝ B := hB_eq_inf.symm ▸ ⟨hφ0, hdiff_K⟩
    -- vectorSpan ℝ B = LinearMap.range eB.linear!
    have hvecB_eq : vectorSpan ℝ B = LinearMap.range eB.linear := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [← heB_img, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨u₁, _, rfl⟩, _, ⟨u₂, _, rfl⟩, rfl⟩
        refine ⟨u₁ - u₂, ?_⟩
        have h1 := eB.map_vadd u₂ (u₁ - u₂)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      · have hlin_inj : Function.Injective eB.linear := fun u₁ u₂ h => by
          have h1 := eB.map_vadd 0 u₁; have h2 := eB.map_vadd 0 u₂
          simp only [vadd_eq_add, add_zero] at h1 h2; exact heB_inj (by rw [h1, h2, h])
        have hrn := LinearMap.finrank_range_of_inj hlin_inj
        rw [Module.finrank_fin_fun] at hrn
        have hBp : affineDim B = p := hp
        change affineDim B = _; omega
    rcases hvecB_eq ▸ hdiff_B with ⟨u, hu_eq⟩
    have hu0 : u = 0 := by
      ext i
      have hψeq : ψ i z₁ = ψ i z₂ := congrFun (congrArg Prod.fst hEq) i
      have h1 := (ψ i).map_vadd z₂ (z₁ - z₂)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      have hψlin0 : (ψ i).linear (z₁ - z₂) = 0 := by linarith
      have h2 := eB.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at h2
      have h3 := (ψ i).map_vadd o (eB.linear u)
      simp only [vadd_eq_add] at h3
      rw [add_comm _ o] at h3
      have ho_eB : o + eB.linear u = eB u := by dsimp only [o]; rw [h2]; abel
      rw [ho_eB, hψ_eB i u, show ψ i o = 0 from hψ_eB i 0, add_zero] at h3
      rw [hu_eq, hψlin0] at h3
      exact h3
    rw [hu0, map_zero] at hu_eq
    exact sub_eq_zero.mp hu_eq.symm
  -- Check images of B and K!
  refine ⟨Ψ, hΨ_inj, fun _ => rfl, ?_, ?_⟩
  · ext ⟨u, t⟩
    simp only [Ψ, AffineMap.coe_mk, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hzB, hEq⟩
      have hzB' : z ∈ B := hzB
      rcases heB_img.symm ▸ hzB' with ⟨v, hv, rfl⟩
      have hu : (fun i => ψ i (eB v)) = u := congrArg Prod.fst hEq
      have ht : φ (eB v) = t := congrArg Prod.snd hEq
      have hvu : v = u := by
        ext i; have hi := congrFun hu i; rw [hψ_eB i v] at hi; exact hi
      exact ⟨hvu ▸ hv, ht.symm.trans hzB.2⟩
    · rintro ⟨hu, rfl⟩
      have heuB : eB u ∈ B := heB_img ▸ ⟨u, hu, rfl⟩
      refine ⟨eB u, heuB, Prod.ext ?_ heuB.2⟩
      ext i; exact hψ_eB i u
  · rintro _ ⟨z, hzK, rfl⟩
    exact ⟨fun i => hψ_K i z hzK, hφ ▸ ⟨z, hzK, rfl⟩⟩

/-- **Lemma 2.4 (`\label{lem:rigidity}`):** Let `K` be a convex body with opposite parallel
supporting facets `B = {φ = 0}` and `C = {φ = 1}`. If `B` and `C` are parallelotopes and every
pair of distinct vertices within `B`, and likewise within `C`, is antipodal in `K`, then `K` is
a parallelotope. -/
theorem lemma_2_4 {K : Set E} (hK : IsConvexBody K) (hd : 2 ≤ affineDim K)
    (φ : E →ᵃ[ℝ] ℝ) (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    (hBdim : affineDim {x ∈ K | φ x = 0} + 1 = affineDim K)
    (hCdim : affineDim {x ∈ K | φ x = 1} + 1 = affineDim K)
    (hBpar : IsParallelotope {x ∈ K | φ x = 0})
    (hCpar : IsParallelotope {x ∈ K | φ x = 1})
    (hBantip : ∀ x y, IsVertex {z ∈ K | φ z = 0} x → IsVertex {z ∈ K | φ z = 0} y →
      x ≠ y → AreAntipodal K x y)
    (hCantip : ∀ x y, IsVertex {z ∈ K | φ z = 1} x → IsVertex {z ∈ K | φ z = 1} y →
      x ≠ y → AreAntipodal K x y) :
    IsParallelotope K := by
  classical
  let B : Set E := {x ∈ K | φ x = 0}
  let C : Set E := {x ∈ K | φ x = 1}
  let p : ℕ := affineDim B
  have hCdim_p : affineDim C = p := by dsimp only [p, B, C]; omega
  obtain ⟨Ψ, hΨ_inj, hΨ_snd, hΨ_B, hΨ_K⟩ :=
    exists_prism_coords hK hd φ hφ (p := p) rfl hBdim hBpar hBantip
  let φRev : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z => 1 - φ z
      linear := -φ.linear
      map_vadd' := fun z v => by have := φ.map_vadd z v; simp only [vadd_eq_add, LinearMap.neg_apply] at this ⊢; linarith }
  have hφRev_img : φRev '' K = Set.Icc (0 : ℝ) 1 := by
    ext r; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : φ z ∈ Set.Icc (0 : ℝ) 1 := hφ ▸ ⟨z, hz, rfl⟩
      change (0 : ℝ) ≤ 1 - φ z ∧ 1 - φ z ≤ 1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · rintro ⟨hr0, hr1⟩
      have h1 : 1 - r ∈ φ '' K := hφ.symm ▸ ⟨by linarith, by linarith⟩
      rcases h1 with ⟨z, hz, hφz⟩
      exact ⟨z, hz, by change 1 - φ z = r; linarith⟩
  have hC_eq_rev : {x ∈ K | φRev x = 0} = C := by
    ext z; simp only [C, φRev, AffineMap.coe_mk, Set.mem_ofPred_eq]; constructor <;> rintro ⟨hz, h⟩ <;> exact ⟨hz, by linarith⟩
  obtain ⟨Ψ', hΨ'_inj, hΨ'_snd, hΨ'_C, hΨ'_K⟩ :=
    exists_prism_coords hK hd φRev hφRev_img (p := p) (hC_eq_rev.symm ▸ hCdim_p)
      hBdim (hC_eq_rev.symm ▸ hCpar) (hC_eq_rev.symm ▸ hCantip)
  rw [hC_eq_rev] at hΨ'_C
  -- Compare horizontal volumes of B and C via the linear isomorphism M between horizontal coords on W₀ = vectorSpan ℝ B!
  have hBne : B.Nonempty := by
    have : (0 : ℝ) ∈ φ '' K := hφ.symm ▸ ⟨le_rfl, zero_le_one⟩
    rcases this with ⟨z, hz, h0⟩; exact ⟨z, hz, h0⟩
  have hCne : C.Nonempty := by
    have : (1 : ℝ) ∈ φ '' K := hφ.symm ▸ ⟨zero_le_one, le_rfl⟩
    rcases this with ⟨z, hz, h1⟩; exact ⟨z, hz, h1⟩
  -- Both vectorSpan ℝ B and vectorSpan ℝ C equal (ker φ.linear) ⊓ (vectorSpan ℝ K)
  have hW_eq : vectorSpan ℝ B = vectorSpan ℝ C := by
    have hB_le : vectorSpan ℝ B ≤ LinearMap.ker φ.linear ⊓ vectorSpan ℝ K :=
      le_inf (fun v hv => LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun _ h => h.2) v hv))
        (vectorSpan_mono ℝ fun _ h => h.1)
    have hC_le : vectorSpan ℝ C ≤ LinearMap.ker φ.linear ⊓ vectorSpan ℝ K :=
      le_inf (fun v hv => LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := C) (c := 1) (fun _ h => h.2) v hv))
        (vectorSpan_mono ℝ fun _ h => h.1)
    have hker_lt : LinearMap.ker φ.linear ⊓ vectorSpan ℝ K < vectorSpan ℝ K := by
      refine lt_of_le_of_ne inf_le_right fun hEq => ?_
      obtain ⟨b₀, hb₀⟩ := hBne; obtain ⟨c₀, hc₀⟩ := hCne
      have hmem : c₀ - b₀ ∈ LinearMap.ker φ.linear := (hEq.symm ▸ vsub_mem_vectorSpan ℝ hc₀.1 hb₀.1).1
      have h1 := φ.map_vadd b₀ (c₀ - b₀)
      simp only [vadd_eq_add, sub_add_cancel, hb₀.2, hc₀.2, LinearMap.mem_ker.mp hmem, add_zero] at h1
      norm_num at h1
    have hfin_lt : Module.finrank ℝ ↥(LinearMap.ker φ.linear ⊓ vectorSpan ℝ K) < affineDim K :=
      Submodule.finrank_lt_finrank_of_lt hker_lt
    have hB_eq := Submodule.eq_of_le_of_finrank_eq hB_le (by
      have := Submodule.finrank_mono hB_le; have hBd : affineDim B + 1 = affineDim K := hBdim
      change affineDim B ≤ _ at this; change affineDim B = _; omega)
    have hC_eq := Submodule.eq_of_le_of_finrank_eq hC_le (by
      have := Submodule.finrank_mono hC_le; have hCd : affineDim C + 1 = affineDim K := hCdim
      change affineDim C ≤ _ at this; change affineDim C = _; omega)
    exact hB_eq.trans hC_eq.symm
  let W₀ := vectorSpan ℝ B
  let π₁ : ((Fin p → ℝ) × ℝ) →ₗ[ℝ] (Fin p → ℝ) := LinearMap.fst ℝ (Fin p → ℝ) ℝ
  let L₁ : W₀ →ₗ[ℝ] (Fin p → ℝ) := (π₁.comp Ψ.linear).domRestrict W₀
  let L₂ : W₀ →ₗ[ℝ] (Fin p → ℝ) := (π₁.comp Ψ'.linear).domRestrict W₀
  have hL₁_inj : Function.Injective L₁ := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    obtain ⟨b₀, hb₀⟩ := hBne
    have hBK : B ⊆ K := fun _ h => h.1
    have hz1 : b₀ + u₁ ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hb₀.1) (vectorSpan_mono ℝ hBK hu₁)
    have hz2 : b₀ + u₂ ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hb₀.1) (vectorSpan_mono ℝ hBK hu₂)
    have hφ1 : φ (b₀ + u₁) = 0 := by
      have h1 := φ.map_vadd b₀ u₁; simp only [vadd_eq_add] at h1; rw [add_comm] at h1
      rw [h1, affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun _ h => h.2) u₁ hu₁, hb₀.2, zero_add]
    have hφ2 : φ (b₀ + u₂) = 0 := by
      have h1 := φ.map_vadd b₀ u₂; simp only [vadd_eq_add] at h1; rw [add_comm] at h1
      rw [h1, affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun _ h => h.2) u₂ hu₂, hb₀.2, zero_add]
    have hΨeq : Ψ (b₀ + u₁) = Ψ (b₀ + u₂) := by
      apply Prod.ext
      · have h1 := Ψ.map_vadd b₀ u₁; have h2 := Ψ.map_vadd b₀ u₂
        simp only [vadd_eq_add] at h1 h2; rw [add_comm u₁ b₀] at h1; rw [add_comm u₂ b₀] at h2
        have h1' := congrArg Prod.fst h1; have h2' := congrArg Prod.fst h2
        simp only [Prod.fst_add] at h1' h2'
        have hEq' : (Ψ.linear u₁).1 = (Ψ.linear u₂).1 := hEq
        rw [h1', h2', hEq']
      · rw [hΨ_snd, hΨ_snd, hφ1, hφ2]
    exact Subtype.ext (add_left_cancel (hΨ_inj hz1 hz2 hΨeq))
  have hL₂_inj : Function.Injective L₂ := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    obtain ⟨b₀, hb₀⟩ := hBne
    have hBK : B ⊆ K := fun _ h => h.1
    have hz1 : b₀ + u₁ ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hb₀.1) (vectorSpan_mono ℝ hBK hu₁)
    have hz2 : b₀ + u₂ ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hb₀.1) (vectorSpan_mono ℝ hBK hu₂)
    have hφ1 : φ (b₀ + u₁) = 0 := by
      have h1 := φ.map_vadd b₀ u₁; simp only [vadd_eq_add] at h1; rw [add_comm] at h1
      rw [h1, affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun _ h => h.2) u₁ hu₁, hb₀.2, zero_add]
    have hφ2 : φ (b₀ + u₂) = 0 := by
      have h1 := φ.map_vadd b₀ u₂; simp only [vadd_eq_add] at h1; rw [add_comm] at h1
      rw [h1, affineMap_linear_eq_zero_of_const_on (F := B) (c := 0) (fun _ h => h.2) u₂ hu₂, hb₀.2, zero_add]
    have hΨ'eq : Ψ' (b₀ + u₁) = Ψ' (b₀ + u₂) := by
      apply Prod.ext
      · have h1 := Ψ'.map_vadd b₀ u₁; have h2 := Ψ'.map_vadd b₀ u₂
        simp only [vadd_eq_add] at h1 h2; rw [add_comm u₁ b₀] at h1; rw [add_comm u₂ b₀] at h2
        have h1' := congrArg Prod.fst h1; have h2' := congrArg Prod.fst h2
        simp only [Prod.fst_add] at h1' h2'
        have hEq' : (Ψ'.linear u₁).1 = (Ψ'.linear u₂).1 := hEq
        rw [h1', h2', hEq']
      · rw [hΨ'_snd, hΨ'_snd]; change 1 - φ (b₀ + u₁) = 1 - φ (b₀ + u₂); rw [hφ1, hφ2]
    exact Subtype.ext (add_left_cancel (hΨ'_inj hz1 hz2 hΨ'eq))
  have hW₀_dim : Module.finrank ℝ W₀ = Module.finrank ℝ (Fin p → ℝ) := by
    rw [Module.finrank_fin_fun]; rfl
  let eL₁ : W₀ ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofInjective L₁ hL₁_inj |>.trans
    (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hL₁_inj, hW₀_dim])))
  let eL₂ : W₀ ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofInjective L₂ hL₂_inj |>.trans
    (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hL₂_inj, hW₀_dim])))
  let M : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := eL₁.symm.trans eL₂
  -- Show M '' unitCube p is a translate of π₁ '' (Ψ' '' B) ⊆ unitCube p!
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨c₀, hc₀⟩ := hCne
  have hM_B : (fun u => u + ((Ψ' b₀).1 - M (Ψ b₀).1)) '' (M '' unitCube p) ⊆ unitCube p := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have huB : (u, (0 : ℝ)) ∈ Ψ '' B := hΨ_B.symm ▸ ⟨hu, rfl⟩
    rcases huB with ⟨b, hbB, hΨb⟩
    have hbu : b - b₀ ∈ W₀ := vsub_mem_vectorSpan ℝ hbB hb₀
    have hL1_val : eL₁ ⟨b - b₀, hbu⟩ = u - (Ψ b₀).1 := by
      have h1 := Ψ.map_vadd b₀ (b - b₀)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add, hΨb] at h1'
      change (Ψ.linear (b - b₀)).1 = u - (Ψ b₀).1
      rw [h1']; abel
    have hL2_val : eL₂ ⟨b - b₀, hbu⟩ = (Ψ' b).1 - (Ψ' b₀).1 := by
      have h1 := Ψ'.map_vadd b₀ (b - b₀)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add] at h1'
      change (Ψ'.linear (b - b₀)).1 = (Ψ' b).1 - (Ψ' b₀).1
      rw [h1']; abel
    have hMu : M (u - (Ψ b₀).1) = (Ψ' b).1 - (Ψ' b₀).1 := by
      rw [← hL1_val]; simp [M, hL2_val]
    have hEq : M u + ((Ψ' b₀).1 - M (Ψ b₀).1) = (Ψ' b).1 := by
      rw [map_sub] at hMu
      calc M u + ((Ψ' b₀).1 - M (Ψ b₀).1) = (M u - M (Ψ b₀).1) + (Ψ' b₀).1 := by abel
        _ = ((Ψ' b).1 - (Ψ' b₀).1) + (Ψ' b₀).1 := by rw [hMu]
        _ = (Ψ' b).1 := by abel
    change M u + ((Ψ' b₀).1 - M (Ψ b₀).1) ∈ unitCube p
    rw [hEq]
    exact (hΨ'_K ⟨b, hbB.1, rfl⟩).1
  have hM_C : (fun u => u + ((Ψ c₀).1 - M.symm (Ψ' c₀).1)) '' (M.symm '' unitCube p) =
      Prod.fst '' (Ψ '' C) := by
    ext x; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have huC : (u, (0 : ℝ)) ∈ Ψ' '' C := hΨ'_C.symm ▸ ⟨hu, rfl⟩
      rcases huC with ⟨c, hcC, hΨ'c⟩
      have hcu : c - c₀ ∈ W₀ := by
        dsimp only [W₀]; rw [hW_eq]; exact vsub_mem_vectorSpan ℝ hcC hc₀
      have hL2_val : eL₂ ⟨c - c₀, hcu⟩ = u - (Ψ' c₀).1 := by
        have h1 := Ψ'.map_vadd c₀ (c - c₀)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add, hΨ'c] at h1'
        change (Ψ'.linear (c - c₀)).1 = u - (Ψ' c₀).1
        rw [h1']; abel
      have hL1_val : eL₁ ⟨c - c₀, hcu⟩ = (Ψ c).1 - (Ψ c₀).1 := by
        have h1 := Ψ.map_vadd c₀ (c - c₀)
        simp only [vadd_eq_add, sub_add_cancel] at h1
        have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add] at h1'
        change (Ψ.linear (c - c₀)).1 = (Ψ c).1 - (Ψ c₀).1
        rw [h1']; abel
      have hMu : M.symm (u - (Ψ' c₀).1) = (Ψ c).1 - (Ψ c₀).1 := by
        rw [← hL2_val]; simp [M, hL1_val]
      have hEq : M.symm u + ((Ψ c₀).1 - M.symm (Ψ' c₀).1) = (Ψ c).1 := by
        rw [map_sub] at hMu
        calc M.symm u + ((Ψ c₀).1 - M.symm (Ψ' c₀).1) = (M.symm u - M.symm (Ψ' c₀).1) + (Ψ c₀).1 := by abel
          _ = ((Ψ c).1 - (Ψ c₀).1) + (Ψ c₀).1 := by rw [hMu]
          _ = (Ψ c).1 := by abel
      change M.symm u + ((Ψ c₀).1 - M.symm (Ψ' c₀).1) ∈ Prod.fst '' (Ψ '' C)
      rw [hEq]; exact ⟨Ψ c, ⟨c, hcC, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨c, hcC, rfl⟩, rfl⟩
      have hΨ'c_mem : Ψ' c ∈ unitCube p ×ˢ {(0 : ℝ)} := hΨ'_C ▸ ⟨c, hcC, rfl⟩
      have hΨ'c : (Ψ' c).1 ∈ unitCube p := hΨ'c_mem.1
      refine ⟨M.symm (Ψ' c).1, ⟨(Ψ' c).1, hΨ'c, rfl⟩, ?_⟩
      have hcu : c - c₀ ∈ W₀ := by
        dsimp only [W₀]; rw [hW_eq]; exact vsub_mem_vectorSpan ℝ hcC hc₀
      have hL2_val : eL₂ ⟨c - c₀, hcu⟩ = (Ψ' c).1 - (Ψ' c₀).1 := by
        have h1 := Ψ'.map_vadd c₀ (c - c₀); simp only [vadd_eq_add, sub_add_cancel] at h1
        have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add] at h1'
        change (Ψ'.linear (c - c₀)).1 = (Ψ' c).1 - (Ψ' c₀).1; rw [h1']; abel
      have hL1_val : eL₁ ⟨c - c₀, hcu⟩ = (Ψ c).1 - (Ψ c₀).1 := by
        have h1 := Ψ.map_vadd c₀ (c - c₀); simp only [vadd_eq_add, sub_add_cancel] at h1
        have h1' := congrArg Prod.fst h1; simp only [Prod.fst_add] at h1'
        change (Ψ.linear (c - c₀)).1 = (Ψ c).1 - (Ψ c₀).1; rw [h1']; abel
      have hMu : M.symm ((Ψ' c).1 - (Ψ' c₀).1) = (Ψ c).1 - (Ψ c₀).1 := by
        rw [← hL2_val]; simp [M, hL1_val]
      rw [map_sub] at hMu
      calc M.symm (Ψ' c).1 + ((Ψ c₀).1 - M.symm (Ψ' c₀).1)
          = (M.symm (Ψ' c).1 - M.symm (Ψ' c₀).1) + (Ψ c₀).1 := by abel
        _ = ((Ψ c).1 - (Ψ c₀).1) + (Ψ c₀).1 := by rw [hMu]
        _ = (Ψ c).1 := by abel
  -- Compute Lebesgue volumes of unitCube p, M '' unitCube p, M.symm '' unitCube p!
  have hvol_cube : MeasureTheory.volume (unitCube p) = 1 := by
    rw [unitCube_eq_pi, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  let C₁ : Set (Fin p → ℝ) := Prod.fst '' (Ψ '' C)
  have hC₁_sub : C₁ ⊆ unitCube p := by
    rintro _ ⟨_, ⟨c, hcC, rfl⟩, rfl⟩; exact (hΨ_K ⟨c, hcC.1, rfl⟩).1
  have hdet_M : |LinearMap.det (M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| ≤ 1 := by
    have h1 : MeasureTheory.volume (M '' unitCube p) ≤ 1 := by
      have htr : MeasureTheory.volume ((fun u => u + ((Ψ' b₀).1 - M (Ψ b₀).1)) '' (M '' unitCube p)) =
          MeasureTheory.volume (M '' unitCube p) := by
        have hpre : (fun u => u + ((Ψ' b₀).1 - M (Ψ b₀).1)) '' (M '' unitCube p) =
            (fun u => u + -((Ψ' b₀).1 - M (Ψ b₀).1)) ⁻¹' (M '' unitCube p) := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, add_neg_cancel_right]; exact hy,
            fun hx => ⟨x + -((Ψ' b₀).1 - M (Ψ b₀).1), hx, by abel⟩⟩
        rw [hpre, MeasureTheory.measure_preimage_add_right]
      rw [← htr, ← hvol_cube]
      exact MeasureTheory.measure_mono hM_B
    have hlin_vol : MeasureTheory.volume ((M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) '' unitCube p) =
        ENNReal.ofReal |LinearMap.det (M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| * MeasureTheory.volume (unitCube p) :=
      MeasureTheory.Measure.addHaar_image_linearMap _ _ _
    change MeasureTheory.volume ((M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) '' unitCube p) ≤ 1 at h1
    rw [hlin_vol, hvol_cube, mul_one] at h1
    exact ENNReal.ofReal_le_one.mp h1
  have hvol_C₁ : MeasureTheory.volume C₁ = ENNReal.ofReal |LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| := by
    have htr : MeasureTheory.volume C₁ = MeasureTheory.volume (M.symm '' unitCube p) := by
      dsimp only [C₁]; rw [← hM_C]
      have hpre : (fun u => u + ((Ψ c₀).1 - M.symm (Ψ' c₀).1)) '' (M.symm '' unitCube p) =
          (fun u => u + -((Ψ c₀).1 - M.symm (Ψ' c₀).1)) ⁻¹' (M.symm '' unitCube p) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, add_neg_cancel_right]; exact hy,
          fun hx => ⟨x + -((Ψ c₀).1 - M.symm (Ψ' c₀).1), hx, by abel⟩⟩
      rw [hpre, MeasureTheory.measure_preimage_add_right]
    have hlin_vol : MeasureTheory.volume ((M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) '' unitCube p) =
        ENNReal.ofReal |LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| * MeasureTheory.volume (unitCube p) :=
      MeasureTheory.Measure.addHaar_image_linearMap _ _ _
    change MeasureTheory.volume C₁ = MeasureTheory.volume ((M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) '' unitCube p) at htr
    rw [htr, hlin_vol, hvol_cube, mul_one]
  have hdet_Msymm : |LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| ≤ 1 := by
    have h1 : MeasureTheory.volume C₁ ≤ 1 := by rw [← hvol_cube]; exact MeasureTheory.measure_mono hC₁_sub
    rw [hvol_C₁] at h1
    exact ENNReal.ofReal_le_one.mp h1
  have hdet_prod : |LinearMap.det (M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| *
      |LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp]
    have hcomp : (M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)).comp (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id, abs_one]
  have hdet_eq1 : |LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det (M : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))),
      abs_nonneg (LinearMap.det (M.symm : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)))]
  have hvol_C₁_eq1 : MeasureTheory.volume C₁ = 1 := by rw [hvol_C₁, hdet_eq1, ENNReal.ofReal_one]
  -- Closed subset C₁ ⊆ unitCube p with volume 1 must equal unitCube p!
  have hC₁_closed : IsClosed C₁ :=
    (((hK.2.1.inter_right (isClosed_singleton.preimage φ.continuous_of_finiteDimensional)).image
      Ψ.continuous_of_finiteDimensional).image continuous_fst).isClosed
  have hint_sub_C₁ : interior (unitCube p) ⊆ C₁ := by
    intro u hu
    by_contra hu_not
    let U := interior (unitCube p) \ C₁
    have hU_open : IsOpen U := isOpen_interior.sdiff hC₁_closed
    have hU_ne : U.Nonempty := ⟨u, hu, hu_not⟩
    have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos _ hU_ne
    have hdisj : Disjoint C₁ U := Set.disjoint_left.mpr fun _ hx hU => hU.2 hx
    have hunion : C₁ ∪ U ⊆ unitCube p := Set.union_subset hC₁_sub (fun _ h => interior_subset h.1)
    have hadd : MeasureTheory.volume C₁ + MeasureTheory.volume U ≤ MeasureTheory.volume (unitCube p) := by
      rw [← MeasureTheory.measure_union hdisj hU_open.measurableSet]
      exact MeasureTheory.measure_mono hunion
    rw [hvol_C₁_eq1, hvol_cube] at hadd
    have h1 : (1 : ENNReal) + MeasureTheory.volume U ≤ 1 + 0 := by simpa using hadd
    have h0 : MeasureTheory.volume U ≤ 0 := (ENNReal.add_le_add_iff_left (by simp)).mp h1
    exact absurd (lt_of_lt_of_le hU_pos h0) (lt_irrefl 0)
  have hC₁_eq : C₁ = unitCube p := by
    apply Set.Subset.antisymm hC₁_sub
    have hcl : unitCube p ⊆ closure (interior (unitCube p)) := by
      intro u hu
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (p + 1 : ℝ)))
      have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      let v : Fin p → ℝ := fun k => (1 - δ) * u k + δ * (1 / 2)
      refine ⟨v, ?_, ?_⟩
      · rw [← intrinsicInterior_eq_interior_of_top (affineSpan_unitCube p), intrinsicInterior_unitCube]
        intro k
        have h0 : 0 ≤ u k := (hu k).1; have h1 : u k ≤ 1 := (hu k).2
        dsimp only [v]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [dist_pi_lt_iff hε]
        intro k
        have hk := hu k
        have h1 : |u k - v k| = δ * |u k - 1 / 2| := by
          dsimp only [v]
          rw [show u k - ((1 - δ) * u k + δ * (1 / 2)) = δ * (u k - 1 / 2) by ring, abs_mul, abs_of_pos hδ0]
        have h2 : |u k - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
        have h3 : δ ≤ ε / (2 * (p + 1 : ℝ)) := min_le_right _ _
        have h4 : δ * (1 / 2) < ε := by
          have hp1 : (1 : ℝ) ≤ (p + 1 : ℝ) := by exact_mod_cast Nat.succ_pos p
          have h5 : δ ≤ ε / 2 := le_trans h3 (div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) (by linarith))
          linarith
        rw [Real.dist_eq, h1]; nlinarith
    exact hcl.trans (hC₁_closed.closure_subset_iff.mpr hint_sub_C₁)
  -- Therefore Ψ '' C = unitCube p ×ˢ {1}, so Ψ '' K = unitCube p ×ˢ [0, 1] ≃ unitCube (p + 1)!
  have hΨ_C : Ψ '' C = unitCube p ×ˢ {(1 : ℝ)} := by
    ext ⟨u, t⟩; constructor
    · rintro ⟨c, hcC, hEq⟩
      rw [← hEq]
      exact ⟨hC₁_eq ▸ ⟨Ψ c, ⟨c, hcC, rfl⟩, rfl⟩, hΨ_snd c ▸ hcC.2⟩
    · rintro ⟨hu, rfl⟩
      rcases (hC₁_eq.symm ▸ hu : u ∈ C₁) with ⟨_, ⟨c, hcC, rfl⟩, hfst⟩
      exact ⟨c, hcC, Prod.ext hfst (hΨ_snd c ▸ hcC.2)⟩
  have hΨ_K_eq : Ψ '' K = unitCube p ×ˢ Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm hΨ_K
    rintro ⟨u, t⟩ ⟨hu, ht0, ht1⟩
    have h0 : (u, (0 : ℝ)) ∈ Ψ '' K := by
      rcases (hΨ_B.symm ▸ ⟨hu, rfl⟩ : (u, (0 : ℝ)) ∈ Ψ '' B) with ⟨b, hbB, hEq⟩
      exact ⟨b, hbB.1, hEq⟩
    have h1 : (u, (1 : ℝ)) ∈ Ψ '' K := by
      rcases (hΨ_C.symm ▸ ⟨hu, rfl⟩ : (u, (1 : ℝ)) ∈ Ψ '' C) with ⟨c, hcC, hEq⟩
      exact ⟨c, hcC.1, hEq⟩
    have hcomb : (u, t) = (1 - t) • (u, (0 : ℝ)) + t • (u, (1 : ℝ)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst]; ext k; simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [hcomb]
    exact (hK.1.affine_image Ψ) h0 h1 (sub_nonneg.mpr ht1) ht0 (by ring)
  -- Pull back unitCube (p + 1) along the affine isomorphism unitCube (p + 1) ≃ unitCube p ×ˢ [0, 1] = Ψ '' K!
  let eProd : (Fin (p + 1) → ℝ) ≃ₗ[ℝ] ((Fin p → ℝ) × ℝ) :=
    { toFun := fun v => (fun i => v i.castSucc, v (Fin.last p))
      invFun := fun q => Fin.snoc q.1 q.2
      left_inv := fun v => by ext k; refine Fin.lastCases ?_ ?_ k <;> simp
      right_inv := fun q => by apply Prod.ext; ext i; simp; simp
      map_add' := fun u v => by apply Prod.ext; ext i; simp; simp
      map_smul' := fun c u => by apply Prod.ext; ext i; simp; simp }
  have heProd_cube : eProd '' unitCube (p + 1) = unitCube p ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨u, t⟩; constructor
    · rintro ⟨v, hv, hEq⟩
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      exact ⟨fun i => h1 ▸ hv i.castSucc, h2 ▸ hv (Fin.last p)⟩
    · rintro ⟨hu, ht⟩
      refine ⟨Fin.snoc u t, fun k => Fin.lastCases (by simpa using ht) (fun i => by simpa using hu i) k, ?_⟩
      exact eProd.right_inv (u, t)
  have hΨ_par : IsParallelotope (Ψ '' K) := by
    rw [hΨ_K_eq, ← heProd_cube]
    exact (isParallelotope_image_of_injOn eProd.toAffineMap eProd.injective.injOn).mpr (isParallelotope_unitCube (p + 1))
  exact (isParallelotope_image_of_injOn Ψ hΨ_inj).mp hΨ_par

end SectionTwoLemmas

end FewLevelIllumination
