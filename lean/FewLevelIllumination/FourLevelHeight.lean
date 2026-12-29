-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PrelimBasic

/-!
# Section 5.1: Extreme-Face Codimension Bound and Cone Contact Corollary

Complete theorem proofs (together with auxiliary polytope face-lattice lemmas):
- `theorem_1_2_proof` (`\label{thm:height}`): On a nonempty polytope without triangular
  two-faces, an affine function taking `m` distinct vertex values has both extreme faces of
  codimension `≤ m - 1` (coinciding when `m = 1`),
- `theorem_1_2_sharp_proof`: Sharpness via coordinate sums on unit cubes `[0, 1]^d`,
- `corollary_5_1_proof` (`\label{cor:contact}`): On a nonempty polytope `K` without triangular
  two-faces and a nonnegative affine function `z` vanishing on `C = minFace K z` whose first
  positive vertex value is normalized to `1`, every exposed `j`-face `L` of the depth-1 quotient
  section lifts to an exposed face `F` of `K` with at least `j + 2` distinct vertex depths.
-/

@[expose] public section

namespace FewLevelIllumination

section HeightBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Auxiliary polytope face-lattice lemmas -/

/-- Any point in `affineSpan ℝ K \ K` of a positive-dimensional polytope `K` is strictly
separated from `K` by the nonnegative defining functional of some facet of `K`. -/
theorem exists_facet_separating_of_not_mem {K : Set E} (hPoly : IsPolytope K)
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
  have he_inj : Function.Injective e := by
    intro u₁ u₂ hEq
    have h1 : (L u₁ : E) = (L u₂ : E) := add_left_cancel hEq
    exact L.injective (Subtype.ext h1)
  rcases hPoly with ⟨S, hK_eq⟩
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
  have hy₀_not : y₀ ∉ K₀ := fun hmem =>
    hxK (by rw [← he_K₀, ← he_pre x hx_span]; exact ⟨y₀, hmem, rfl⟩)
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
  have hφx_neg : φ x < 0 := by
    rw [← he_pre x hx_span, hφ_comp]
    exact hφ₀_neg
  exact ⟨F, φ, hF_isFacet, hφ_nn_K, hF_eq_K, hφx_neg⟩

/-- Facet H-representation: a positive-dimensional polytope is cut out inside its affine hull
by one nonnegative defining functional per facet. -/
theorem polytope_eq_inter_facets {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {k : ℕ} (F : Fin k → Set E) (hF_all : {H | IsFacet K H} ⊆ Set.range F)
    (φ : Fin k → (E →ᵃ[ℝ] ℝ))
    (hφ : ∀ j, IsFacet K (F j) ∧ (∀ z ∈ K, 0 ≤ φ j z) ∧ F j = {z ∈ K | φ j z = 0}) :
    K = {x ∈ affineSpan ℝ K | ∀ j : Fin k, 0 ≤ φ j x} := by
  ext x
  constructor
  · intro hx
    exact ⟨subset_affineSpan ℝ K hx, fun j => (hφ j).2.1 x hx⟩
  · rintro ⟨hx_span, hx_nn⟩
    by_contra hxK
    obtain ⟨H, ψ, hH, hψ_nn, hH_eq, hψx_neg⟩ :=
      exists_facet_separating_of_not_mem hPoly hd hx_span hxK
    obtain ⟨j, hj⟩ := hF_all hH
    have hFj := hφ j
    have hEqH : H = F j := hj.symm
    obtain ⟨p, hpH⟩ := hH.2.1
    have hpK : p ∈ K := hH.1 hpH
    have hψp : ψ p = 0 := (hH_eq ▸ hpH).2
    have hφp : φ j p = 0 := (hFj.2.2 ▸ (hEqH ▸ hpH)).2
    have hex_q : ∃ q ∈ K, q ∉ H := by
      by_contra hall; push Not at hall
      exact hH.2.2.1 (Set.Subset.antisymm hH.1 hall)
    obtain ⟨q, hqK, hqH⟩ := hex_q
    have hψq_pos : 0 < ψ q :=
      lt_of_le_of_ne (hψ_nn q hqK) (Ne.symm fun h0 => hqH (hH_eq ▸ ⟨hqK, h0⟩))
    have hφq_pos : 0 < φ j q :=
      lt_of_le_of_ne (hFj.2.1 q hqK) (Ne.symm fun h0 => hqH (hEqH ▸ hFj.2.2 ▸ ⟨hqK, h0⟩))
    have hφ_ne : ∃ v ∈ vectorSpan ℝ K, (φ j).linear v ≠ 0 := by
      refine ⟨q - p, vsub_mem_vectorSpan ℝ hqK hpK, ?_⟩
      have h2 := (φ j).map_vadd p (q - p)
      simp only [vadd_eq_add, sub_add_cancel] at h2
      linarith
    obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hH.1) hH.2.2.2.2
      (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => (hFj.2.2 ▸ (hEqH ▸ hz)).2))
      (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => (hH_eq ▸ hz).2))
      hφ_ne
    have hscale : ∀ z ∈ affineSpan ℝ K, ψ z = c * φ j z := by
      intro z hz
      have hzp : z - p ∈ vectorSpan ℝ K :=
        sub_mem_vectorSpan_of_mem_affineSpan hz (subset_affineSpan ℝ K hpK)
      have h1 := ψ.map_vadd p (z - p)
      have h2 := (φ j).map_vadd p (z - p)
      simp only [vadd_eq_add, sub_add_cancel] at h1 h2
      have h3 := hc (z - p) hzp
      rw [h1, h2, hψp, hφp, add_zero, add_zero, h3]
    have hcq : ψ q = c * φ j q := hscale q (subset_affineSpan ℝ K hqK)
    have hc_pos : 0 < c := by nlinarith
    have hcx : ψ x = c * φ j x := hscale x hx_span
    have hnn := hx_nn j
    nlinarith

/-- Every polytope of dimension `≥ 1` has at least one facet. -/
theorem exists_facet_of_one_le_affineDim {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) : ∃ F, IsFacet K F := by
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim hd
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  obtain ⟨p, hp_int⟩ := hbody.intrinsicInterior_nonempty
  obtain ⟨q, hq_front⟩ := hbody.intrinsicFrontier_nonempty hd
  have hpK : p ∈ K := intrinsicInterior_subset hp_int
  have hqK : q ∈ K := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hq_front).1
  have hq_not_int : q ∉ intrinsicInterior ℝ K :=
    (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hq_front).2
  let y := q + (q - p)
  have hy_span : y ∈ affineSpan ℝ K :=
    add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hqK)
      (vsub_mem_vectorSpan ℝ hqK hpK)
  have hy_notK : y ∉ K := by
    intro hyK
    have hq_seg : q ∈ openSegment ℝ p y := by
      refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp only [y]; module
    exact hq_not_int (hbody.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hp_int (subset_intrinsicClosure hyK) hq_seg)
  obtain ⟨F, _, hF, _⟩ := exists_facet_separating_of_not_mem hPoly hd hy_span hy_notK
  exact ⟨F, hF⟩

/-- Every facet `G` of an exposed face `F` of a polytope `K` is cut out by some facet `H` of `K`:
`F ∩ H = G`. -/
theorem exists_facet_inter_eq_facet_of_exposedFace {K F G : Set E} (hPoly : IsPolytope K)
    (hF : IsExposedFace K F) (hG : IsFacet F G) :
    ∃ H, IsFacet K H ∧ F ∩ H = G := by
  classical
  have hFPoly : IsPolytope F := hF.isPolytope hPoly
  have hGPoly : IsPolytope G := hG.isPolytope hFPoly
  have hFdim_pos : 1 ≤ affineDim F := by have := hG.2.2.2.2; omega
  have hKdim_pos : 1 ≤ affineDim K :=
    le_trans hFdim_pos (Submodule.finrank_mono (vectorSpan_mono ℝ hF.1))
  rcases hF.2.2 with ⟨φF, hφF_nn, hF_eq⟩
  rcases hG.2.2.2.1 with ⟨ψ, hψ_nn, hG_eq⟩
  obtain ⟨p, hp_int⟩ := (hGPoly.isConvexBody hG.2.1).intrinsicInterior_nonempty
  have hpG : p ∈ G := intrinsicInterior_subset hp_int
  have hpF : p ∈ F := hG.1 hpG
  have hpK : p ∈ K := hF.1 hpF
  have hψp : ψ p = 0 := (hG_eq ▸ hpG).2
  have hex_q : ∃ q ∈ F, q ∉ G := by
    by_contra hall; push Not at hall
    exact hG.2.2.1 (Set.Subset.antisymm hG.1 hall)
  obtain ⟨q, hqF, hqG⟩ := hex_q
  have hψq_pos : 0 < ψ q :=
    lt_of_le_of_ne (hψ_nn q hqF) (Ne.symm fun h0 => hqG (hG_eq ▸ ⟨hqF, h0⟩))
  let u : E := p - q
  have huF : u ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hpF hqF
  have hψu_neg : ψ.linear u < 0 := by
    have h1 := ψ.map_vadd q u
    simp only [vadd_eq_add, u, sub_add_cancel] at h1
    linarith
  -- Enumerate all facets of K and pick defining functionals
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set E := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet K (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {H : Set E | IsFacet K H} ⊆ Set.range Hlist := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
  choose χ hχ using fun j => (hH_isFacet j).2.2.2.1
  have hKeq := polytope_eq_inter_facets hPoly hKdim_pos Hlist hH_all χ
    (fun j => ⟨hH_isFacet j, (hχ j).1, (hχ j).2⟩)
  -- For every n : ℕ, p + (1/(n+1))•u ∈ affineSpan ℝ K \ K
  have hnotK : ∀ n : ℕ, p + ((1 : ℝ) / ((n : ℝ) + 1)) • u ∉ K := by
    intro n hmemK
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hφp : φF p = 0 := (hF_eq ▸ hpF).2
    have hφq : φF q = 0 := (hF_eq ▸ hqF).2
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
    by_contra hall; push Not at hall
    exact hnotK n (hKeq ▸ ⟨hspan, hall⟩)
  choose jOf hjOf using hviol
  obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber jOf
  have hj₀_bound : ∀ N : ℕ, ∃ n ≥ N, jOf n = j₀ := by
    intro N
    by_contra hall; push Not at hall
    have hsub : (jOf ⁻¹' {j₀}) ⊆ ↑(Finset.range N) := fun n hn => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge; exact hall n (by omega) hn
    exact Set.not_finite.mp (Set.infinite_coe_iff.mp hj₀_inf) ((Finset.range N).finite_toSet.subset hsub)
  have hstep : ∀ n : ℕ, χ j₀ (p + ((1 : ℝ) / ((n : ℝ) + 1)) • u) =
      χ j₀ p + ((1 : ℝ) / ((n : ℝ) + 1)) * (χ j₀).linear u := fun n => by
    have h1 := (χ j₀).map_vadd p (((1 : ℝ) / ((n : ℝ) + 1)) • u)
    simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
    rw [add_comm, h1, add_comm]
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
  -- Since p ∈ relint G and χ j₀ ≥ 0 on G with χ j₀ p = 0, χ j₀ = 0 on G
  have hχ_G : ∀ y ∈ G, χ j₀ y = 0 := by
    intro y hyG
    have hyK : y ∈ K := hF.1 (hG.1 hyG)
    have hnn : 0 ≤ χ j₀ y := (hχ j₀).1 y hyK
    have hv : p - y ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hpG hyG
    obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hp_int hv
    have hp2_G : p + (δ / 2) • (p - y) ∈ G :=
      intrinsicInterior_subset (hδmem (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))
    have hp2_nn : 0 ≤ χ j₀ (p + (δ / 2) • (p - y)) := (hχ j₀).1 _ (hF.1 (hG.1 hp2_G))
    have hlin : χ j₀ (p + (δ / 2) • (p - y)) = -(δ / 2) * χ j₀ y := by
      have h1 := (χ j₀).map_vadd p ((δ / 2) • (p - y))
      have h2 := (χ j₀).map_vadd y (p - y)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hχp_zero, add_zero] at h1 h2
      rw [add_comm] at h1
      nlinarith
    nlinarith
  -- On vectorSpan ℝ F, (χ j₀).linear = c • ψ.linear for some c > 0
  obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hG.1) hG.2.2.2.2
    (affineMap_linear_eq_zero_of_const_on (c := 0) (fun y hy => (hG_eq ▸ hy).2))
    (affineMap_linear_eq_zero_of_const_on (c := 0) hχ_G)
    ⟨u, huF, ne_of_lt hψu_neg⟩
  have hc_pos : 0 < c := by
    have hcu := hc u huF
    nlinarith
  have hscaleF : ∀ z ∈ F, χ j₀ z = c * ψ z := by
    intro z hzF
    have hzp : z - p ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hzF hpF
    have h1 := (χ j₀).map_vadd p (z - p)
    have h2 := ψ.map_vadd p (z - p)
    simp only [vadd_eq_add, sub_add_cancel, hχp_zero, hψp, add_zero] at h1 h2
    rw [h1, h2, hc (z - p) hzp]
  refine ⟨Hlist j₀, hH_isFacet j₀, ?_⟩
  ext z
  constructor
  · rintro ⟨hzF, hzH⟩
    have hχz : χ j₀ z = 0 := ((hχ j₀).2 ▸ hzH).2
    have hψz : ψ z = 0 := by
      have := hscaleF z hzF
      nlinarith
    exact hG_eq ▸ ⟨hzF, hψz⟩
  · intro hzG
    have hzF : z ∈ F := hG.1 hzG
    have hψz : ψ z = 0 := (hG_eq ▸ hzG).2
    have hχz : χ j₀ z = 0 := by rw [hscaleF z hzF, hψz, mul_zero]
    exact ⟨hzF, (hχ j₀).2 ▸ ⟨hF.1 hzF, hχz⟩⟩

/-- For any vertex `x` of a positive-dimensional polytope `K` and any other point `v ∈ K`,
some facet of `K` contains `x` and misses `v`. -/
theorem exists_facet_mem_not_mem {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {x v : E} (hx : IsVertex K x) (hvK : v ∈ K) (hvx : v ≠ x) :
    ∃ H, IsFacet K H ∧ x ∈ H ∧ v ∉ H := by
  classical
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set E := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet K (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {H : Set E | IsFacet K H} ⊆ Set.range Hlist := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
  choose χ hχ using fun j => (hH_isFacet j).2.2.2.1
  have hKeq := polytope_eq_inter_facets hPoly hd Hlist hH_all χ
    (fun j => ⟨hH_isFacet j, (hχ j).1, (hχ j).2⟩)
  by_contra hnone
  push Not at hnone
  -- Every facet containing x also contains v
  have hall_imp : ∀ j : Fin Hfin.card, χ j x = 0 → χ j v = 0 := by
    intro j h0
    have hxH : x ∈ Hlist j := (hχ j).2 ▸ ⟨hx.1, h0⟩
    have hvH : v ∈ Hlist j := hnone (Hlist j) (hH_isFacet j) hxH
    exact ((hχ j).2 ▸ hvH).2
  -- Pick ε > 0 small enough that χ j (x + ε • (x - v)) ≥ 0 for every facet j
  let stepBound : Fin Hfin.card → ℝ := fun j =>
    if 0 < χ j x then χ j x / (|χ j x - χ j v| + 1) else 1
  have hsb_pos : ∀ j, 0 < stepBound j := by
    intro j; dsimp only [stepBound]; split_ifs with h
    · exact div_pos h (by positivity)
    · exact zero_lt_one
  let ε : ℝ := (Finset.univ.image stepBound : Finset ℝ).min'
    (by
      obtain ⟨H₀, hH₀⟩ := exists_facet_of_one_le_affineDim hPoly hd
      obtain ⟨j₀, _⟩ := hH_all hH₀
      exact ⟨stepBound j₀, Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩⟩)
  have hε_pos : 0 < ε := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image stepBound : Finset ℝ) _)
    dsimp only [ε]; rw [← hj]; exact hsb_pos j
  have hε_le : ∀ j, ε ≤ stepBound j := fun j =>
    Finset.min'_le (Finset.univ.image stepBound : Finset ℝ) _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let y : E := x + ε • (x - v)
  have hy_span : y ∈ affineSpan ℝ K :=
    add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx.1)
      ((vectorSpan ℝ K).smul_mem ε (vsub_mem_vectorSpan ℝ hx.1 hvK))
  have hy_nn : ∀ j, 0 ≤ χ j y := by
    intro j
    have hval : χ j y = χ j x + ε * (χ j x - χ j v) := by
      have h1 := (χ j).map_vadd x (ε • (x - v))
      have h2 := (χ j).map_vadd v (x - v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
      rw [add_comm] at h1
      dsimp only [y]
      nlinarith
    rw [hval]
    rcases eq_or_lt_of_le ((hχ j).1 x hx.1) with h0 | hpos
    · have hv0 := hall_imp j h0.symm
      rw [← h0, hv0]; linarith
    · have hle : ε ≤ χ j x / (|χ j x - χ j v| + 1) := by
        have := hε_le j; simp only [stepBound, if_pos hpos] at this; exact this
      have hposd : (0 : ℝ) < |χ j x - χ j v| + 1 := by positivity
      have hmul : ε * (|χ j x - χ j v| + 1) ≤ χ j x := (le_div_iff₀ hposd).mp hle
      have habs : -(χ j x - χ j v) ≤ |χ j x - χ j v| := neg_le_abs _
      nlinarith
  have hyK : y ∈ K := hKeq ▸ ⟨hy_span, hy_nn⟩
  have hx_seg : x ∈ openSegment ℝ v y := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε_pos (by linarith),
      div_pos zero_lt_one (by linarith), by field_simp; ring, ?_⟩
    have h1 : (1 + ε) ≠ 0 := by linarith
    dsimp only [y]
    have hc1 : ε / (1 + ε) - 1 / (1 + ε) * ε = 0 := by field_simp; ring
    have hc2 : 1 / (1 + ε) + 1 / (1 + ε) * ε = 1 := by field_simp
    calc (ε / (1 + ε)) • v + (1 / (1 + ε)) • (x + ε • (x - v))
        = (ε / (1 + ε) - 1 / (1 + ε) * ε) • v + (1 / (1 + ε) + 1 / (1 + ε) * ε) • x := by
          rw [smul_add, smul_smul, smul_sub, sub_smul, add_smul]; abel
      _ = x := by rw [hc1, hc2, zero_smul, zero_add, one_smul]
  exact hvx (hx.2 hvK hyK hx_seg)

/-- Every exposed face of dimension `≥ 1` of a polytope contains an edge (1-dimensional exposed
face) of the polytope. -/
theorem exists_edge_subset_of_exposedFace {K G : Set E} (hPoly : IsPolytope K)
    (hG : IsExposedFace K G) (hd : 1 ≤ affineDim G) :
    ∃ e : Set E, e ⊆ G ∧ IsEdge K e := by
  suffices ∀ n : ℕ, ∀ F : Set E, IsExposedFace K F → 1 ≤ affineDim F → affineDim F ≤ n →
      ∃ e : Set E, e ⊆ F ∧ IsEdge K e from this (affineDim G) G hG hd le_rfl
  intro n
  induction n with
  | zero => intro F _ h1 h0; omega
  | succ m ih =>
    intro F hF h1 hm
    by_cases heq : affineDim F = 1
    · exact ⟨F, Set.Subset.rfl, hF.1, hF.2.1, hF.2.2, heq⟩
    · have hge2 : 2 ≤ affineDim F := by omega
      obtain ⟨H, hH⟩ := exists_facet_of_one_le_affineDim (hF.isPolytope hPoly) h1
      have hHexp : IsExposedFace F H := ⟨hH.1, hH.2.1, hH.2.2.2.1⟩
      have hHK : IsExposedFace K H := hF.trans hPoly hHexp
      have hHdim : affineDim H + 1 = affineDim F := hH.2.2.2.2
      obtain ⟨e, heH, heEdge⟩ := ih H hHK (by omega) (by omega)
      exact ⟨e, heH.trans hH.1, heEdge⟩

/-- A 1-dimensional polytope has two distinct vertices `a, b` such that `e = convexHull {a, b}`. -/
theorem edge_eq_convexHull_two_vertices {e : Set E} (hPoly : IsPolytope e)
    (hdim : affineDim e = 1) :
    ∃ a b : E, a ≠ b ∧ IsVertex e a ∧ IsVertex e b ∧
      e = convexHull ℝ ({a, b} : Set E) ∧ {v | IsVertex e v} = {a, b} := by
  classical
  have hene : e.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hbody : IsConvexBody e := hPoly.isConvexBody hene
  -- Choose a nonconstant linear functional ℓ on vectorSpan ℝ e (dim 1)
  let B : Module.Basis (Fin 1) ℝ (vectorSpan ℝ e) :=
    Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ e) hdim
  let f₀ : vectorSpan ℝ e →ₗ[ℝ] ℝ := (B.coord 0)
  obtain ⟨ℓ, hℓ_ext⟩ := f₀.exists_extend
  have hℓ_inj : ∀ x ∈ e, ∀ y ∈ e, ℓ x = ℓ y → x = y := by
    intro x hx y hy hEq
    have hxy : x - y ∈ vectorSpan ℝ e := vsub_mem_vectorSpan ℝ hx hy
    have h0 : f₀ ⟨x - y, hxy⟩ = 0 := by
      have h1 := LinearMap.congr_fun hℓ_ext ⟨x - y, hxy⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
      rw [← h1, map_sub, hEq, sub_self]
    have hvec0 : (⟨x - y, hxy⟩ : vectorSpan ℝ e) = 0 := by
      rw [← B.sum_repr ⟨x - y, hxy⟩]
      simp only [Fin.sum_univ_one]
      have : B.repr ⟨x - y, hxy⟩ 0 = 0 := h0
      rw [this, zero_smul]
    exact sub_eq_zero.mp (congrArg Subtype.val hvec0)
  have hcont : ContinuousOn (fun z : E => ℓ z) e := ℓ.continuous_of_finiteDimensional.continuousOn
  obtain ⟨a, hae, hamin⟩ := hbody.2.1.exists_isMinOn hene hcont
  obtain ⟨b, hbe, hbmax⟩ := hbody.2.1.exists_isMaxOn hene hcont
  have hab : a ≠ b := by
    intro heq
    have hconst : ∀ z ∈ e, ℓ z = ℓ a := fun z hz =>
      le_antisymm (heq ▸ hbmax hz) (hamin hz)
    have hsub : ∀ z ∈ e, z = a := fun z hz => hℓ_inj z hz a hae (hconst z hz)
    have he_sub : e = {a} := Set.Subset.antisymm (fun z hz => hsub z hz) (Set.singleton_subset_iff.mpr hae)
    have h0 : affineDim e = 0 := by rw [he_sub, affineDim, vectorSpan_singleton, finrank_bot]
    omega
  have hℓlt : ℓ a < ℓ b := lt_of_le_of_ne (hamin hbe) (fun h => hab (hℓ_inj a hae b hbe h))
  have he_eq : e = convexHull ℝ ({a, b} : Set E) := by
    apply Set.Subset.antisymm
    · intro z hz
      have hlo : ℓ a ≤ ℓ z := hamin hz
      have hhi : ℓ z ≤ ℓ b := hbmax hz
      let t := (ℓ z - ℓ a) / (ℓ b - ℓ a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr (le_of_lt hℓlt))
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hℓlt)).mpr (by linarith)
      let w := (1 - t) • a + t • b
      have hw_hull : w ∈ convexHull ℝ ({a, b} : Set E) := by
        have hseg : w ∈ segment ℝ a b := ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩
        rw [← convexHull_pair] at hseg
        exact hseg
      have hw_e : w ∈ e := hbody.1 hae hbe (sub_nonneg.mpr ht1) ht0 (by ring)
      have hℓw : ℓ w = ℓ z := by
        simp only [w, map_add, map_smul, smul_eq_mul, t]
        have hne : ℓ b - ℓ a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hℓlt)
        field_simp; ring
      have hzw : z = w := hℓ_inj z hz w hw_e hℓw.symm
      rw [hzw]; exact hw_hull
    · exact convexHull_min (Set.pair_subset hae hbe) hbody.1
  have hva : IsVertex e a := by
    refine ⟨hae, fun x hx y hy hseg => ?_⟩
    rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
    have hlin : ℓ a = s * ℓ x + t * ℓ y := by
      rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hℓx : ℓ x = ℓ a := by
      have h1 : ℓ a ≤ ℓ x := hamin hx
      have h2 : ℓ a ≤ ℓ y := hamin hy
      have h3 : s * ℓ a ≤ s * ℓ x := mul_le_mul_of_nonneg_left h1 (le_of_lt hs)
      have h4 : t * ℓ a ≤ t * ℓ y := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
      have h5 : s * (ℓ x - ℓ a) = 0 := by
        have hst' : (s + t) * ℓ a = ℓ a := by rw [hst, one_mul]
        linarith
      have h6 : ℓ x - ℓ a = 0 := (mul_eq_zero.mp h5).resolve_left (ne_of_gt hs)
      linarith
    exact hℓ_inj x hx a hae hℓx
  have hvb : IsVertex e b := by
    refine ⟨hbe, fun x hx y hy hseg => ?_⟩
    rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
    have hlin : ℓ b = s * ℓ x + t * ℓ y := by
      rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hℓx : ℓ x = ℓ b := by
      have h1 : ℓ x ≤ ℓ b := hbmax hx
      have h2 : ℓ y ≤ ℓ b := hbmax hy
      have h3 : s * ℓ x ≤ s * ℓ b := mul_le_mul_of_nonneg_left h1 (le_of_lt hs)
      have h4 : t * ℓ y ≤ t * ℓ b := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
      have h5 : s * (ℓ b - ℓ x) = 0 := by
        have hst' : (s + t) * ℓ b = ℓ b := by rw [hst, one_mul]
        linarith
      have h6 : ℓ b - ℓ x = 0 := (mul_eq_zero.mp h5).resolve_left (ne_of_gt hs)
      linarith
    exact hℓ_inj x hx b hbe hℓx
  have hvset : {v | IsVertex e v} = {a, b} := by
    apply Set.Subset.antisymm
    · intro v hv
      have : v ∈ Set.extremePoints ℝ (convexHull ℝ ({a, b} : Set E)) := he_eq ▸ hv
      exact extremePoints_convexHull_subset this
    · intro v hv
      rcases hv with rfl | rfl
      · exact hva
      · exact hvb
  exact ⟨a, b, hab, hva, hvb, he_eq, hvset⟩

/-- Core half of Theorem 1.2: `affineDim K - affineDim (minFace K f) ≤ m - 1`. -/
private theorem theorem_1_2_minFace_codim {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (f : E →ᵃ[ℝ] ℝ) {m : ℕ}
    (hm : (f '' {v | IsVertex K v}).ncard = m) :
    affineDim K - affineDim (minFace K f) ≤ m - 1 := by
  classical
  -- Strong induction on n = affineDim K
  suffices ∀ n : ℕ, ∀ K : Set E, IsPolytope K → K.Nonempty → HasNoTriangularTwoFace K →
      affineDim K = n → ∀ (f : E →ᵃ[ℝ] ℝ) {m : ℕ},
      (f '' {v | IsVertex K v}).ncard = m →
      affineDim K - affineDim (minFace K f) ≤ m - 1 from
    this (affineDim K) K hPoly hKne hNoTri rfl f hm
  intro n
  induction n with
  | zero =>
    intro K _ _ _ hdim _ _ _
    rw [hdim]; simp
  | succ d ih =>
    intro K hPoly hKne hNoTri hdim f m hm
    have hbody : IsConvexBody K := hPoly.isConvexBody hKne
    -- Minimum of f on K is attained at some point and C = minFace K f is a nonempty exposed face
    have hf_cont : ContinuousOn (fun z : E => f z) K := f.continuous_of_finiteDimensional.continuousOn
    obtain ⟨p_min, hp_minK, hp_min⟩ := hbody.2.1.exists_isMinOn hKne hf_cont
    let c₀ := f p_min
    let φmin : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z => f z - c₀
        linear := f.linear
        map_vadd' := fun z v => by have := f.map_vadd z v; simp only [vadd_eq_add] at this ⊢; linarith }
    have hφmin_nn : ∀ z ∈ K, 0 ≤ φmin z := fun z hz => sub_nonneg.mpr (hp_min hz)
    have hC_eq : minFace K f = {z ∈ K | φmin z = 0} := by
      ext z
      constructor
      · rintro ⟨hzK, hzmin⟩
        exact ⟨hzK, sub_eq_zero.mpr (le_antisymm (hzmin p_min hp_minK) (hp_min hzK))⟩
      · rintro ⟨hzK, h0⟩
        have hfz : f z = c₀ := sub_eq_zero.mp h0
        exact ⟨hzK, fun y hy => hfz ▸ hp_min hy⟩
    have hC_exp : IsExposedFace K (minFace K f) :=
      ⟨fun _ hz => hz.1, ⟨p_min, hp_minK, fun y hy => hp_min hy⟩, φmin, hφmin_nn, hC_eq⟩
    have hCPoly : IsPolytope (minFace K f) := hC_exp.isPolytope hPoly
    -- Vertices of K are finite
    have ⟨S, hKS⟩ := hPoly
    have hVfin : {v | IsVertex K v}.Finite :=
      S.finite_toSet.subset (fun v hv => extremePoints_convexHull_subset (hKS ▸ hv))
    -- If m ≤ 1, then f is constant on K, so minFace K f = K
    by_cases hm1 : m ≤ 1
    · have hf_const : ∀ z ∈ K, f z = c₀ := by
        -- Every vertex has f v = c₀ (since minFace K f has a vertex with f = c₀ and image has ncard ≤ 1)
        have hC_eqV := hCPoly.eq_convexHull_extremePoints
        have hCv_ne : {v | IsVertex (minFace K f) v}.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have h0 : minFace K f = ∅ := by
            rw [hC_eqV]
            change convexHull ℝ {v | IsVertex (minFace K f) v} = ∅
            rw [hempty, convexHull_empty]
          obtain ⟨z₀, hz₀⟩ := hC_exp.2.1
          rw [h0] at hz₀
          exact hz₀
        obtain ⟨v₀, hv₀C⟩ := hCv_ne
        have hv₀K : IsVertex K v₀ := hC_exp.isVertex_of_isVertex hv₀C
        have hfv₀ : f v₀ = c₀ := sub_eq_zero.mp ((hC_eq ▸ hv₀C.1).2)
        have hV_const : ∀ v, IsVertex K v → f v = c₀ := by
          intro v hv
          have hsub : {f v₀, f v} ⊆ f '' {w | IsVertex K w} := by
            rintro _ (rfl | rfl)
            · exact ⟨v₀, hv₀K, rfl⟩
            · exact ⟨v, hv, rfl⟩
          by_contra hne
          have h2 : ({f v₀, f v} : Set ℝ).ncard = 2 := Set.ncard_pair (by rw [hfv₀]; exact Ne.symm hne)
          have hle := Set.ncard_le_ncard hsub (hVfin.image f)
          omega
        intro z hz
        rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hz
        rcases hz with ⟨ι, t, w, u, _, hw1, huV, rfl⟩
        have hf_eq : ∀ y : E, f y = f 0 + f.linear y := fun y => by
          have := f.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf_eq, map_sum]
        have hsum : ∑ i ∈ t, w i * f (u i) = ∑ i ∈ t, (w i * f 0 + w i * f.linear (u i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hf_eq (u i), mul_add]
        have hsum2 : ∑ i ∈ t, w i * f (u i) = c₀ := by
          calc ∑ i ∈ t, w i * f (u i) = ∑ i ∈ t, w i * c₀ :=
                Finset.sum_congr rfl fun i hi => by rw [hV_const (u i) (huV i hi)]
            _ = (∑ i ∈ t, w i) * c₀ := by rw [← Finset.sum_mul]
            _ = c₀ := by rw [hw1, one_mul]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul] at hsum
        have hlin : ∑ i ∈ t, f.linear (w i • u i) = ∑ i ∈ t, w i * f.linear (u i) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        linarith
      have hC_eq_K : minFace K f = K := by
        ext z; exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun y hy => by rw [hf_const z hz, hf_const y hy]⟩⟩
      rw [hC_eq_K, Nat.sub_self]; exact Nat.zero_le _
    -- Now m ≥ 2! Split on whether affineDim (minFace K f) ≥ 1 or = 0
    by_cases hCpos : 1 ≤ affineDim (minFace K f)
    · -- Case 1: dim C > 0. Pick a facet G of C and lift to a facet H of K with C ∩ H = G!
      obtain ⟨G, hG⟩ := exists_facet_of_one_le_affineDim hCPoly hCpos
      obtain ⟨H, hH, hCH⟩ := exists_facet_inter_eq_facet_of_exposedFace hPoly hC_exp hG
      have hHexp : IsExposedFace K H := ⟨hH.1, hH.2.1, hH.2.2.2.1⟩
      have hHPoly : IsPolytope H := hH.isPolytope hPoly
      have hHNoTri : HasNoTriangularTwoFace H := hHexp.hasNoTriangularTwoFace hPoly hNoTri
      have hHdim : affineDim H = d := by have := hH.2.2.2.2; omega
      have hminH : minFace H f = G := by
        ext z
        constructor
        · rintro ⟨hzH, hzmin⟩
          obtain ⟨g₀, hg₀G⟩ := hG.2.1
          have hg₀C : g₀ ∈ minFace K f := hG.1 hg₀G
          have hg₀H : g₀ ∈ H := (hCH ▸ hg₀G).2
          have hfz : f z = c₀ := by
            have h1 := hzmin g₀ hg₀H
            have h2 : f g₀ - c₀ = 0 := (hC_eq ▸ hg₀C).2
            exact le_antisymm (by linarith) (hp_min (hH.1 hzH))
          have hzC : z ∈ minFace K f := hC_eq ▸ ⟨hH.1 hzH, sub_eq_zero.mpr hfz⟩
          exact hCH ▸ ⟨hzC, hzH⟩
        · intro hzG
          have hzC : z ∈ minFace K f := hG.1 hzG
          have hzH : z ∈ H := (hCH ▸ hzG).2
          exact ⟨hzH, fun y hy => hzC.2 y (hH.1 hy)⟩
      have hsub : f '' {v | IsVertex H v} ⊆ f '' {v | IsVertex K v} := by
        rintro _ ⟨v, hvH, rfl⟩
        exact ⟨v, hHexp.isVertex_of_isVertex hvH, rfl⟩
      have hmH_le : (f '' {v | IsVertex H v}).ncard ≤ m :=
        hm ▸ Set.ncard_le_ncard hsub (hVfin.image f)
      have hIH := ih H hHPoly hH.2.1 hHNoTri hHdim f rfl
      rw [hminH, hHdim] at hIH
      have hGdim : affineDim G + 1 = affineDim (minFace K f) := hG.2.2.2.2
      rw [hdim]; omega
    · -- Case 2: dim C = 0, so C = {v₀} is a single vertex!
      have hCdim0 : affineDim (minFace K f) = 0 := by omega
      have hC_eqV := hCPoly.eq_convexHull_extremePoints
      have hCv_ne : {v | IsVertex (minFace K f) v}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have h0 : minFace K f = ∅ := by
          rw [hC_eqV]
          change convexHull ℝ {v | IsVertex (minFace K f) v} = ∅
          rw [hempty, convexHull_empty]
        obtain ⟨z₀, hz₀⟩ := hC_exp.2.1
        rw [h0] at hz₀
        exact hz₀
      obtain ⟨v₀, hv₀C⟩ := hCv_ne
      have hv₀K : IsVertex K v₀ := hC_exp.isVertex_of_isVertex hv₀C
      have hC_sing : minFace K f = {v₀} := by
        ext z
        constructor
        · intro hzC
          have hzv : z - v₀ ∈ vectorSpan ℝ (minFace K f) := vsub_mem_vectorSpan ℝ hzC hv₀C.1
          have hbot : vectorSpan ℝ (minFace K f) = ⊥ :=
            Submodule.finrank_eq_zero.mp hCdim0
          rw [hbot, Submodule.mem_bot] at hzv
          exact sub_eq_zero.mp hzv
        · rintro rfl; exact hv₀C.1
      have hfv₀ : f v₀ = c₀ := sub_eq_zero.mp ((hC_eq ▸ hv₀C.1).2)
      -- Positive vertex values of φmin = f - c₀
      let Vpos : Set E := {v | IsVertex K v ∧ 0 < φmin v}
      have hVpos_fin : Vpos.Finite := hVfin.subset fun _ hv => hv.1
      have hVpos_ne : Vpos.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : f '' {v | IsVertex K v} ⊆ {c₀} := by
          rintro _ ⟨v, hv, rfl⟩
          have hnn := hφmin_nn v hv.1
          have h0 : φmin v = 0 := by
            by_contra hne
            have hpos : 0 < φmin v := lt_of_le_of_ne hnn (Ne.symm hne)
            have hvmem : v ∈ Vpos := ⟨hv, hpos⟩
            rw [hempty] at hvmem
            exact hvmem
          exact sub_eq_zero.mp h0
        have hle := Set.ncard_le_ncard hsub (Set.finite_singleton c₀)
        rw [Set.ncard_singleton] at hle
        omega
      -- Let δ = minimum positive value of φmin on V(K), attained at vertex x
      let VposFin := hVpos_fin.toFinset
      have hVposFin_ne : (VposFin.image φmin).Nonempty := by
        obtain ⟨w, hw⟩ := hVpos_ne
        exact ⟨φmin w, Finset.mem_image.mpr ⟨w, hVpos_fin.mem_toFinset.mpr hw, rfl⟩⟩
      let δ := (VposFin.image φmin).min' hVposFin_ne
      obtain ⟨x, hxFin, hφx⟩ := Finset.mem_image.mp (Finset.min'_mem _ hVposFin_ne)
      have hxVpos : x ∈ Vpos := hVpos_fin.mem_toFinset.mp hxFin
      have hxK : IsVertex K x := hxVpos.1
      have hδ_pos : 0 < δ := by dsimp only [δ]; rw [← hφx]; exact hxVpos.2
      have hδ_min : ∀ v, IsVertex K v → 0 < φmin v → δ ≤ φmin v := by
        intro v hv hpos
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hVpos_fin.mem_toFinset.mpr ⟨hv, hpos⟩, rfl⟩)
      -- Normalized height t = (1 / δ) * φmin: t v₀ = 0, t x = 1, every other vertex has t ≥ 1
      let t : E →ᵃ[ℝ] ℝ :=
        { toFun := fun z => δ⁻¹ * φmin z
          linear := δ⁻¹ • φmin.linear
          map_vadd' := fun z u => by
            have := φmin.map_vadd z u
            simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul] at this ⊢
            rw [this]; ring }
      have ht_nn : ∀ z ∈ K, 0 ≤ t z := fun z hz => mul_nonneg (inv_nonneg.mpr (le_of_lt hδ_pos)) (hφmin_nn z hz)
      have htv₀ : t v₀ = 0 := by dsimp only [t, φmin, AffineMap.coe_mk]; rw [hfv₀, sub_self, mul_zero]
      have htx : t x = 1 := by dsimp only [t, AffineMap.coe_mk]; rw [hφx, inv_mul_cancel₀ (ne_of_gt hδ_pos)]
      have ht_ge1 : ∀ v, IsVertex K v → v ≠ v₀ → 1 ≤ t v := by
        intro v hv hne
        have hpos : 0 < φmin v := by
          rcases eq_or_lt_of_le (hφmin_nn v hv.1) with h0 | hp
          · exfalso
            have hvC : v ∈ minFace K f := hC_eq ▸ ⟨hv.1, h0.symm⟩
            rw [hC_sing] at hvC; exact hne hvC
          · exact hp
        have hle := hδ_min v hv hpos
        change 1 ≤ δ⁻¹ * φmin v
        rw [← inv_mul_cancel₀ (ne_of_gt hδ_pos)]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hδ_pos))
      -- Pick a facet F through x missing v₀!
      have hv₀x : v₀ ≠ x := fun h => by rw [h, htx] at htv₀; norm_num at htv₀
      obtain ⟨F, hF, hxF, hv₀F⟩ := exists_facet_mem_not_mem hPoly (by omega) hxK hv₀K.1 hv₀x
      have hFexp : IsExposedFace K F := ⟨hF.1, hF.2.1, hF.2.2.2.1⟩
      have hFPoly : IsPolytope F := hF.isPolytope hPoly
      have hFNoTri : HasNoTriangularTwoFace F := hFexp.hasNoTriangularTwoFace hPoly hNoTri
      have hFdim : affineDim F = d := by have := hF.2.2.2.2; omega
      -- Every vertex of F is a vertex of K distinct from v₀, so t ≥ 1 on F!
      have htF_ge1 : ∀ z ∈ F, 1 ≤ t z := by
        intro z hzF
        rw [hFPoly.eq_convexHull_extremePoints, convexHull_eq] at hzF
        rcases hzF with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
        have ht_eq : ∀ y : E, t y = t 0 + t.linear y := fun y => by
          have := t.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, ht_eq, map_sum]
        have hlin : ∑ i ∈ s, t.linear (w i • u i) = ∑ i ∈ s, w i * t.linear (u i) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        rw [hlin]
        have hsum : t 0 + ∑ i ∈ s, w i * t.linear (u i) = ∑ i ∈ s, w i * t (u i) := by
          calc t 0 + ∑ i ∈ s, w i * t.linear (u i)
              = (∑ i ∈ s, w i) * t 0 + ∑ i ∈ s, w i * t.linear (u i) := by rw [hw1, one_mul]
            _ = ∑ i ∈ s, (w i * t 0 + w i * t.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
            _ = ∑ i ∈ s, w i * t (u i) := Finset.sum_congr rfl fun i _ => by rw [ht_eq (u i), mul_add]
        rw [hsum]
        calc (1 : ℝ) = ∑ i ∈ s, w i * 1 := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ i ∈ s, w i * t (u i) := Finset.sum_le_sum fun i hi => by
              have huF : IsVertex F (u i) := huV i hi
              have huK : IsVertex K (u i) := hFexp.isVertex_of_isVertex huF
              have hne : u i ≠ v₀ := fun h => hv₀F (h ▸ huF.1)
              exact mul_le_mul_of_nonneg_left (ht_ge1 (u i) huK hne) (hw0 i hi)
      -- minFace F f = {z ∈ F | t z = 1} is an exposed face of F (hence of K)
      have hminF_eq : minFace F f = {z ∈ F | t z = 1} := by
        ext z
        have hft : ∀ y : E, f y = c₀ + δ * t y := fun y => by
          simp only [t, φmin, AffineMap.coe_mk]
          field_simp [ne_of_gt hδ_pos]; ring
        constructor
        · rintro ⟨hzF, hzmin⟩
          have h1 := hzmin x hxF
          rw [hft z, hft x, htx] at h1
          have h2 := htF_ge1 z hzF
          exact ⟨hzF, by nlinarith⟩
        · rintro ⟨hzF, htz⟩
          refine ⟨hzF, fun y hyF => ?_⟩
          rw [hft z, hft y, htz]
          have h2 := htF_ge1 y hyF
          nlinarith
      -- Show affineDim (minFace F f) = 0 (otherwise an edge at height 1 forms a triangle with v₀!)
      have hminF_dim0 : affineDim (minFace F f) = 0 := by
        by_contra hne0
        have hge1 : 1 ≤ affineDim (minFace F f) := Nat.pos_of_ne_zero hne0
        let tF : E →ᵃ[ℝ] ℝ :=
          { toFun := fun z => t z - 1
            linear := t.linear
            map_vadd' := fun z u => by have := t.map_vadd z u; simp only [vadd_eq_add] at this ⊢; linarith }
        have hGF_exp : IsExposedFace F (minFace F f) :=
          ⟨fun _ hz => hz.1, ⟨x, hminF_eq ▸ ⟨hxF, htx⟩⟩, tF,
            fun z hz => sub_nonneg.mpr (htF_ge1 z hz),
            by rw [hminF_eq]; ext z; simp [tF, sub_eq_zero]⟩
        have hGK_exp : IsExposedFace K (minFace F f) := hFexp.trans hPoly hGF_exp
        obtain ⟨e, heG, heEdge⟩ := exists_edge_subset_of_exposedFace hPoly hGK_exp hge1
        have heExp : IsExposedFace K e := ⟨heEdge.1, heEdge.2.1, heEdge.2.2.1⟩
        obtain ⟨a, b, hab, hva_e, hvb_e, he_hull, he_verts⟩ :=
          edge_eq_convexHull_two_vertices (heExp.isPolytope hPoly) heEdge.2.2.2
        have hvaK : IsVertex K a := heExp.isVertex_of_isVertex hva_e
        have hvbK : IsVertex K b := heExp.isVertex_of_isVertex hvb_e
        have hta : t a = 1 := (hminF_eq ▸ heG hva_e.1).2
        have htb : t b = 1 := (hminF_eq ▸ heG hvb_e.1).2
        rcases heEdge.2.2.1 with ⟨ψe, hψe_nn, he_eq⟩
        have hψa : ψe a = 0 := (he_eq ▸ hva_e.1).2
        have hψb : ψe b = 0 := (he_eq ▸ hvb_e.1).2
        have hv₀_not_e : v₀ ∉ e := fun hv => by
          have := (hminF_eq ▸ heG hv).2; linarith
        have hM_pos : 0 < ψe v₀ :=
          lt_of_le_of_ne (hψe_nn v₀ hv₀K.1) (Ne.symm fun h0 => hv₀_not_e (he_eq ▸ ⟨hv₀K.1, h0⟩))
        let M := ψe v₀
        let χ : E →ᵃ[ℝ] ℝ :=
          { toFun := fun z => ψe z + M * (t z - 1)
            linear := ψe.linear + M • t.linear
            map_vadd' := fun z u => by
              have h1 := ψe.map_vadd z u; have h2 := t.map_vadd z u
              simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
              rw [h1, h2]; ring }
        have hχ_v₀ : χ v₀ = 0 := by simp [χ, M, htv₀]
        have hχ_a : χ a = 0 := by simp [χ, hψa, hta]
        have hχ_b : χ b = 0 := by simp [χ, hψb, htb]
        have hχ_V_pos : ∀ v, IsVertex K v → v ≠ v₀ → v ≠ a → v ≠ b → 0 < χ v := by
          intro v hv hnv hna hnb
          have htv : 1 ≤ t v := ht_ge1 v hv hnv
          have hv_not_e : v ∉ e := by
            intro hve
            have hve_vert : IsVertex e v :=
              ⟨hve, fun u₁ hu₁ u₂ hu₂ hseg => hv.2 (heEdge.1 hu₁) (heEdge.1 hu₂) hseg⟩
            have : v ∈ ({a, b} : Set E) := he_verts ▸ hve_vert
            rcases this with rfl | rfl
            · exact hna rfl
            · exact hnb rfl
          have hψv_pos : 0 < ψe v :=
            lt_of_le_of_ne (hψe_nn v hv.1) (Ne.symm fun h0 => hv_not_e (he_eq ▸ ⟨hv.1, h0⟩))
          change 0 < ψe v + M * (t v - 1)
          nlinarith
        have hχ_V_nn : ∀ v, IsVertex K v → 0 ≤ χ v := by
          intro v hv
          by_cases h1 : v = v₀
          · rw [h1, hχ_v₀]
          · by_cases h2 : v = a
            · rw [h2, hχ_a]
            · by_cases h3 : v = b
              · rw [h3, hχ_b]
              · exact le_of_lt (hχ_V_pos v hv h1 h2 h3)
        have hχ_K : ∀ z ∈ K, 0 ≤ χ z := by
          intro z hz
          rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hz
          rcases hz with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
          have hχ_eq : ∀ y : E, χ y = χ 0 + χ.linear y := fun y => by
            have := χ.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hχ_eq, map_sum]
          have hlin : ∑ i ∈ s, χ.linear (w i • u i) = ∑ i ∈ s, w i * χ.linear (u i) :=
            Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
          rw [hlin]
          have hsum : χ 0 + ∑ i ∈ s, w i * χ.linear (u i) = ∑ i ∈ s, w i * χ (u i) := by
            calc χ 0 + ∑ i ∈ s, w i * χ.linear (u i)
                = (∑ i ∈ s, w i) * χ 0 + ∑ i ∈ s, w i * χ.linear (u i) := by rw [hw1, one_mul]
              _ = ∑ i ∈ s, (w i * χ 0 + w i * χ.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
              _ = ∑ i ∈ s, w i * χ (u i) := Finset.sum_congr rfl fun i _ => by rw [hχ_eq (u i), mul_add]
          rw [hsum]
          exact Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hχ_V_nn (u i) (huV i hi))
        let T := {z ∈ K | χ z = 0}
        have hT_exp : IsExposedFace K T := ⟨fun _ hz => hz.1, ⟨v₀, hv₀K.1, hχ_v₀⟩, χ, hχ_K, rfl⟩
        have hT_poly : IsPolytope T := hT_exp.isPolytope hPoly
        have hT_verts : {v | IsVertex T v} = {v₀, a, b} := by
          ext v
          constructor
          · intro hvT
            have hvK : IsVertex K v := hT_exp.isVertex_of_isVertex hvT
            have hχv : χ v = 0 := hvT.1.2
            by_contra hnot
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
            linarith [hχ_V_pos v hvK hnot.1 hnot.2.1 hnot.2.2]
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨hv₀K.1, hχ_v₀⟩, fun u₁ hu₁ u₂ hu₂ hseg => hv₀K.2 hu₁.1 hu₂.1 hseg⟩
            · exact ⟨⟨hvaK.1, hχ_a⟩, fun u₁ hu₁ u₂ hu₂ hseg => hvaK.2 hu₁.1 hu₂.1 hseg⟩
            · exact ⟨⟨hvbK.1, hχ_b⟩, fun u₁ hu₁ u₂ hu₂ hseg => hvbK.2 hu₁.1 hu₂.1 hseg⟩
        have hT_hull : T = convexHull ℝ ({v₀, a, b} : Set E) := by
          rw [hT_poly.eq_convexHull_extremePoints]
          change convexHull ℝ {v | IsVertex T v} = _
          rw [hT_verts]
        -- Show affineDim T = 2 using linear independence of (a - v₀) and (b - v₀)
        have hT_dim : affineDim T = 2 := by
          have hvec : vectorSpan ℝ T = Submodule.span ℝ ({a - v₀, b - v₀} : Set E) := by
            rw [← direction_affineSpan, hT_hull, affineSpan_convexHull, direction_affineSpan]
            apply le_antisymm
            · rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
              simp only [SetLike.mem_coe, vsub_eq_sub]
              have hmem : ∀ z ∈ ({v₀, a, b} : Set E), z - v₀ ∈ Submodule.span ℝ ({a - v₀, b - v₀} : Set E) := by
                rintro z (rfl | rfl | rfl)
                · simp
                · exact Submodule.subset_span (Set.mem_insert _ _)
                · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
              have hsub : u₁ - u₂ = (u₁ - v₀) - (u₂ - v₀) := by abel
              rw [hsub]
              exact Submodule.sub_mem _ (hmem u₁ hu₁) (hmem u₂ hu₂)
            · rw [Submodule.span_le]
              rintro _ (rfl | rfl)
              · exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
              · exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) (Set.mem_insert _ _)
          have hind : LinearIndependent ℝ ![a - v₀, b - v₀] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
            have htg : t.linear (g 0 • (a - v₀) + g 1 • (b - v₀)) = 0 := by rw [hg, map_zero]
            have hta_lin : t.linear (a - v₀) = 1 := by
              have h1 := t.map_vadd v₀ (a - v₀); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
            have htb_lin : t.linear (b - v₀) = 1 := by
              have h1 := t.map_vadd v₀ (b - v₀); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hta_lin, htb_lin, mul_one, mul_one] at htg
            have hg1 : g 1 = -g 0 := by linarith
            rw [hg1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hg
            have hdiff : (a - v₀) - (b - v₀) = a - b := by abel
            rw [hdiff] at hg
            have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hab)
            intro i; fin_cases i
            · exact hg0
            · show g 1 = 0; rw [hg1, hg0, neg_zero]
          rw [affineDim, hvec]
          have hrange : ({a - v₀, b - v₀} : Set E) = Set.range ![a - v₀, b - v₀] := by
            ext u
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eq_comm]
          rw [hrange, finrank_span_eq_card hind, Fintype.card_fin]
        have hT_card : {v | IsVertex T v}.ncard = 3 := by
          rw [hT_verts]
          have hne_va : v₀ ≠ a := fun h => by rw [h, hta] at htv₀; norm_num at htv₀
          have hne_vb : v₀ ≠ b := fun h => by rw [h, htb] at htv₀; norm_num at htv₀
          rw [Set.ncard_insert_of_notMem (by simp [hne_va, hne_vb]), Set.ncard_pair hab]
        exact hNoTri T ⟨hT_exp, hT_dim⟩ ⟨hT_poly, hT_dim, hT_card⟩
      -- Count vertex values of f on F: strictly contained in values on K since c₀ = f v₀ is missed!
      have hsubF : f '' {v | IsVertex F v} ⊆ (f '' {v | IsVertex K v}) \ {c₀} := by
        rintro _ ⟨v, hvF, rfl⟩
        have hvK : IsVertex K v := hFexp.isVertex_of_isVertex hvF
        refine ⟨⟨v, hvK, rfl⟩, ?_⟩
        intro hc
        have hfv : f v = c₀ := hc
        have hvC : v ∈ minFace K f := hC_eq ▸ ⟨hvK.1, sub_eq_zero.mpr hfv⟩
        rw [hC_sing] at hvC
        exact hv₀F (hvC ▸ hvF.1)
      have hc₀_mem : c₀ ∈ f '' {v | IsVertex K v} := ⟨v₀, hv₀K, hfv₀⟩
      have hmF_le : (f '' {v | IsVertex F v}).ncard ≤ m - 1 := by
        have hle := Set.ncard_le_ncard hsubF ((hVfin.image f).diff)
        rw [Set.ncard_diff_singleton_of_mem hc₀_mem, hm] at hle
        exact hle
      have hIH := ih F hFPoly hF.2.1 hFNoTri hFdim f rfl
      rw [hFdim, hminF_dim0] at hIH
      rw [hdim, hCdim0]
      omega

/-- **Theorem 1.2 (`\label{thm:height}`):** Extreme-face codimension bound `≤ m - 1`. -/
theorem theorem_1_2_proof {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (f : E →ᵃ[ℝ] ℝ) {m : ℕ}
    (hm : (f '' {v | IsVertex K v}).ncard = m) :
    affineDim K - affineDim (minFace K f) ≤ m - 1 ∧
      affineDim K - affineDim (maxFace K f) ≤ m - 1 ∧
      (m = 1 → minFace K f = maxFace K f) := by
  have hmin := theorem_1_2_minFace_codim hPoly hKne hNoTri f hm
  -- Apply to -f for maxFace
  let negf : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z => -f z
      linear := -f.linear
      map_vadd' := fun z u => by have := f.map_vadd z u; simp only [vadd_eq_add, LinearMap.neg_apply] at this ⊢; linarith }
  have hnegf_min : minFace K negf = maxFace K f := by
    ext z
    simp only [minFace, maxFace, negf, AffineMap.coe_mk, Set.mem_setOf_eq, neg_le_neg_iff]
  have hnegf_card : (negf '' {v | IsVertex K v}).ncard = m := by
    have hEq : negf '' {v | IsVertex K v} = Neg.neg '' (f '' {v | IsVertex K v}) := by
      ext y
      simp only [Set.mem_image, negf, AffineMap.coe_mk]
      exact ⟨fun ⟨v, hv, h⟩ => ⟨f v, ⟨v, hv, rfl⟩, h⟩, fun ⟨_, ⟨v, hv, rfl⟩, h⟩ => ⟨v, hv, h⟩⟩
    rw [hEq, Set.ncard_image_of_injective _ neg_injective, hm]
  have hmax : affineDim K - affineDim (maxFace K f) ≤ m - 1 :=
    hnegf_min ▸ theorem_1_2_minFace_codim hPoly hKne hNoTri negf hnegf_card
  refine ⟨hmin, hmax, fun hm1 => ?_⟩
  -- When m = 1, f is constant on V(K), hence constant on K, so minFace = K = maxFace
  have ⟨S, hKS⟩ := hPoly
  have hVfin : {v | IsVertex K v}.Finite :=
    S.finite_toSet.subset (fun v hv => extremePoints_convexHull_subset (hKS ▸ hv))
  have hKeqV := hPoly.eq_convexHull_extremePoints
  have hVne : {v | IsVertex K v}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : K = ∅ := by
      rw [hKeqV]
      change convexHull ℝ {v | IsVertex K v} = ∅
      rw [hempty, convexHull_empty]
    obtain ⟨z₀, hz₀⟩ := hKne
    rw [h0] at hz₀
    exact hz₀
  obtain ⟨v₀, hv₀⟩ := hVne
  have hV_const : ∀ v, IsVertex K v → f v = f v₀ := by
    intro v hv
    by_contra hne
    have hsub : {f v₀, f v} ⊆ f '' {w | IsVertex K w} := by
      rintro _ (rfl | rfl)
      · exact ⟨v₀, hv₀, rfl⟩
      · exact ⟨v, hv, rfl⟩
    have h2 : ({f v₀, f v} : Set ℝ).ncard = 2 := Set.ncard_pair (Ne.symm hne)
    have hle := Set.ncard_le_ncard hsub (hVfin.image f)
    omega
  have hf_const : ∀ z ∈ K, f z = f v₀ := by
    intro z hz
    rw [hKeqV, convexHull_eq] at hz
    rcases hz with ⟨ι, s, w, u, _, hw1, huV, rfl⟩
    have hf_eq : ∀ y : E, f y = f 0 + f.linear y := fun y => by
      have := f.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf_eq, map_sum]
    have hlin : ∑ i ∈ s, f.linear (w i • u i) = ∑ i ∈ s, w i * f.linear (u i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [hlin]
    have hsum : f 0 + ∑ i ∈ s, w i * f.linear (u i) = ∑ i ∈ s, w i * f (u i) := by
      calc f 0 + ∑ i ∈ s, w i * f.linear (u i)
          = (∑ i ∈ s, w i) * f 0 + ∑ i ∈ s, w i * f.linear (u i) := by rw [hw1, one_mul]
        _ = ∑ i ∈ s, (w i * f 0 + w i * f.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
        _ = ∑ i ∈ s, w i * f (u i) := Finset.sum_congr rfl fun i _ => by rw [hf_eq (u i), mul_add]
    rw [hsum]
    calc ∑ i ∈ s, w i * f (u i) = ∑ i ∈ s, w i * f v₀ :=
          Finset.sum_congr rfl fun i hi => by rw [hV_const (u i) (huV i hi)]
      _ = (∑ i ∈ s, w i) * f v₀ := by rw [← Finset.sum_mul]
      _ = f v₀ := by rw [hw1, one_mul]
  ext z
  simp only [minFace, maxFace, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hzK, _⟩; exact ⟨hzK, fun y hy => by rw [hf_const z hzK, hf_const y hy]⟩
  · rintro ⟨hzK, _⟩; exact ⟨hzK, fun y hy => by rw [hf_const z hzK, hf_const y hy]⟩

/-! ### Sharpness on `[0, 1]^d` -/

/-- The vertices of `unitCube d` are precisely the `{0, 1}^d` corners `Set.range cornerVec`. -/
private theorem vertices_unitCube (d : ℕ) :
    {v | IsVertex (unitCube d) v} = Set.range (@cornerVec d) := by
  ext v
  constructor
  · intro hv
    have hv_bool : ∀ i : Fin d, v i = 0 ∨ v i = 1 := by
      intro i
      have hi : v i ∈ Set.Icc (0 : ℝ) 1 := hv.1 i
      by_contra hneither
      push Not at hneither
      have h0 : 0 < v i := lt_of_le_of_ne hi.1 (Ne.symm hneither.1)
      have h1 : v i < 1 := lt_of_le_of_ne hi.2 hneither.2
      let δ := min (v i) (1 - v i) / 2
      have hδ : 0 < δ := half_pos (lt_min h0 (sub_pos.mpr h1))
      let x : Fin d → ℝ := Function.update v i (v i - δ)
      let y : Fin d → ℝ := Function.update v i (v i + δ)
      have hx : x ∈ unitCube d := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [x, Function.update_self]
          have hle1 : δ ≤ v j := le_trans (half_le_self (le_of_lt (lt_min h0 (sub_pos.mpr h1)))) (min_le_left _ _)
          exact ⟨by linarith, by linarith⟩
        · simp only [x, Function.update_of_ne hj]; exact hv.1 j
      have hy : y ∈ unitCube d := fun j => by
        by_cases hj : j = i
        · subst hj; simp only [y, Function.update_self]
          have hle2 : δ ≤ 1 - v j := le_trans (half_le_self (le_of_lt (lt_min h0 (sub_pos.mpr h1)))) (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        · simp only [y, Function.update_of_ne hj]; exact hv.1 j
      have hseg : v ∈ openSegment ℝ x y := by
        refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [x, y]; ring
        · simp [x, y, hj]; ring
      have hEq := hv.2 hx hy hseg
      have hxi : x i = v i := congrFun hEq i
      simp only [x, Function.update_self] at hxi
      linarith
    refine ⟨fun i => decide (v i = 1), ?_⟩
    ext i
    simp only [cornerVec]
    rcases hv_bool i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨b, rfl⟩
    refine ⟨cornerVec_mem_unitCube b, fun x hx y hy hseg => ?_⟩
    rcases hseg with ⟨a, c, ha, hc, hac, hcomb⟩
    ext i
    have hi : a * x i + c * y i = cornerVec b i := congrFun hcomb i
    have hxi := hx i; have hyi := hy i
    cases hb : b i
    · simp only [cornerVec, hb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      have h1 : 0 ≤ a * x i := mul_nonneg (le_of_lt ha) hxi.1
      have h2 : 0 ≤ c * y i := mul_nonneg (le_of_lt hc) hyi.1
      have h3 : a * x i = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha)
    · simp only [cornerVec, hb, ↓reduceIte] at hi ⊢
      have h1 : a * x i ≤ a * 1 := mul_le_mul_of_nonneg_left hxi.2 (le_of_lt ha)
      have h2 : c * y i ≤ c * 1 := mul_le_mul_of_nonneg_left hyi.2 (le_of_lt hc)
      have h3 : a * (1 - x i) = 0 := by linarith
      have h4 : 1 - x i = 0 := (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha)
      linarith

/-- Every exposed face of `unitCube d` is affinely equivalent to `unitCube k` for `k = affineDim F`,
and has `2 ^ (affineDim F)` vertices. -/
private theorem exposedFace_unitCube_vertices_ncard {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : IsExposedFace (unitCube d) F) :
    {v | IsVertex F v}.ncard = 2 ^ (affineDim F) := by
  classical
  rcases hF with ⟨_, ⟨x₀, hx₀F⟩, φ, hφ_nn, hF_eq⟩
  let w : Fin d → ℝ := fun i => φ.linear (Pi.single i (1 : ℝ))
  have hφ_form : ∀ x : Fin d → ℝ, φ x = φ 0 + ∑ i : Fin d, w i * x i := by
    intro x
    have h1 := φ.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1, add_comm]
    congr 1
    have hx_sum : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Define canonical minimizer m_min in unitCube d: 0 where w i > 0, 1 where w i < 0, 0 where w i = 0
  let xMin : Fin d → ℝ := fun i => if w i < 0 then 1 else 0
  have hxMin_mem : xMin ∈ unitCube d := fun i => by dsimp only [xMin]; split_ifs <;> norm_num
  have hφ_ge_min : ∀ x ∈ unitCube d, φ xMin ≤ φ x := by
    intro x hx
    rw [hφ_form xMin, hφ_form x]
    have hsum : ∑ i : Fin d, w i * xMin i ≤ ∑ i : Fin d, w i * x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := hx i
      dsimp only [xMin]
      split_ifs with hlt
      · nlinarith [hxi.1, hxi.2]
      · push Not at hlt; nlinarith [hxi.1, hxi.2]
    linarith
  have hφxMin0 : φ xMin = 0 := by
    have hx₀0 : φ x₀ = 0 := (hF_eq ▸ hx₀F).2
    have hx₀K : x₀ ∈ unitCube d := (hF_eq ▸ hx₀F).1
    exact le_antisymm (hx₀0 ▸ hφ_ge_min x₀ hx₀K) (hφ_nn xMin hxMin_mem)
  -- Characterize F by coordinates where w i ≠ 0
  have hF_coord : F = {x ∈ unitCube d | ∀ i : Fin d, (0 < w i → x i = 0) ∧ (w i < 0 → x i = 1)} := by
    ext x
    rw [hF_eq]
    constructor
    · rintro ⟨hxK, hφx0⟩
      refine ⟨hxK, fun i => ?_⟩
      have hsum0 : ∑ j : Fin d, (w j * x j - w j * xMin j) = 0 := by
        have h1 := hφ_form x; have h2 := hφ_form xMin
        rw [Finset.sum_sub_distrib]; linarith
      have hterm_nn : ∀ j : Fin d, 0 ≤ w j * x j - w j * xMin j := fun j => by
        have hxj := hxK j
        dsimp only [xMin]
        split_ifs with hlt
        · nlinarith [hxj.1, hxj.2]
        · push Not at hlt; nlinarith [hxj.1, hxj.2]
      have hterm0 : w i * x i - w i * xMin i = 0 := by
        have hle := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
        linarith [hterm_nn i]
      have hxi := hxK i
      constructor
      · intro hpos
        have hnot : ¬ w i < 0 := by linarith
        have hmin0 : xMin i = 0 := by simp [xMin, hnot]
        rw [hmin0, mul_zero, sub_zero] at hterm0
        exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
      · intro hneg
        have hmin1 : xMin i = 1 := by simp [xMin, hneg]
        rw [hmin1, mul_one] at hterm0
        have h1 : w i * (x i - 1) = 0 := by linarith
        have h2 : x i - 1 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_lt hneg)
        linarith
    · rintro ⟨hxK, hcond⟩
      refine ⟨hxK, ?_⟩
      have hsum : ∑ i : Fin d, w i * x i = ∑ i : Fin d, w i * xMin i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
        · rw [(hcond i).2 hneg]; simp [xMin, hneg]
        · rw [hzero, zero_mul, zero_mul]
        · rw [(hcond i).1 hpos, mul_zero]
          have hnot : ¬ w i < 0 := by linarith
          simp [xMin, hnot]
      rw [hφ_form x, hsum, ← hφ_form xMin, hφxMin0]
  -- Embed unitCube (I.card) into F via free coordinates I = {i | w i = 0}
  let I : Finset (Fin d) := Finset.univ.filter (fun i => w i = 0)
  let eI := I.equivFin
  let L : (Fin I.card → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u i => if h : i ∈ I then u (eI ⟨i, h⟩) else 0
      map_add' := fun u v => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  let e : (Fin I.card → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u => xMin + L u
      linear := L
      map_vadd' := fun u v => by simp only [vadd_eq_add, map_add]; abel }
  have he_inj : Function.Injective e := by
    intro u₁ u₂ hEq
    have hL : L u₁ = L u₂ := add_left_cancel hEq
    ext k
    have hi : L u₁ (eI.symm k).1 = L u₂ (eI.symm k).1 := congrFun hL (eI.symm k).1
    change (if h : (eI.symm k).1 ∈ I then u₁ (eI ⟨(eI.symm k).1, h⟩) else 0) =
      (if h : (eI.symm k).1 ∈ I then u₂ (eI ⟨(eI.symm k).1, h⟩) else 0) at hi
    rw [dif_pos (eI.symm k).2, dif_pos (eI.symm k).2] at hi
    simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using hi
  have he_img : e '' unitCube I.card = F := by
    rw [hF_coord]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [e, AffineMap.coe_mk, Pi.add_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi
        · have hw0 : w i = 0 := (Finset.mem_filter.mp hi).2
          have hnot : ¬ w i < 0 := by linarith
          simp only [xMin, if_neg hnot, zero_add]
          exact hu (eI ⟨i, hi⟩)
        · rw [add_zero]; exact hxMin_mem i
      · simp only [e, AffineMap.coe_mk, Pi.add_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · intro hpos
          have hnot : i ∉ I := fun hi => by linarith [(Finset.mem_filter.mp hi).2]
          have hnot2 : ¬ w i < 0 := by linarith
          simp [hnot, xMin, hnot2]
        · intro hneg
          have hnot : i ∉ I := fun hi => by linarith [(Finset.mem_filter.mp hi).2]
          simp [hnot, xMin, hneg]
    · rintro ⟨hxK, hcond⟩
      refine ⟨fun k => x (eI.symm k).1, fun k => hxK (eI.symm k).1, ?_⟩
      ext i
      simp only [e, AffineMap.coe_mk, Pi.add_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi : i ∈ I
      · have hw0 : w i = 0 := (Finset.mem_filter.mp hi).2
        have hnot : ¬ w i < 0 := by linarith
        simp [hi, xMin, hnot]
      · simp only [hi, ↓reduceDIte, add_zero]
        have hwne : w i ≠ 0 := fun h0 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
        rcases lt_or_gt_of_ne hwne with hneg | hpos
        · simp [xMin, hneg, (hcond i).2 hneg]
        · have hnot : ¬ w i < 0 := by linarith
          simp [xMin, hnot, (hcond i).1 hpos]
  have hFdim : affineDim F = I.card := by
    rw [← he_img, affineDim_image_of_injOn e he_inj.injOn, affineDim_unitCube]
  -- Vertices of F are e '' {v | IsVertex (unitCube I.card) v}
  have hverts_eq : {v | IsVertex F v} = e '' {v | IsVertex (unitCube I.card) v} := by
    ext z
    constructor
    · intro hzF
      have hz_img : z ∈ e '' unitCube I.card := he_img.symm ▸ hzF.1
      rcases hz_img with ⟨u, hu, rfl⟩
      refine ⟨u, ⟨hu, fun a ha b hb hseg => ?_⟩, rfl⟩
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      have he_seg : e u ∈ openSegment ℝ (e a) (e b) := by
        refine ⟨s, t, hs, ht, hst, ?_⟩
        have hs' : s = 1 - t := by linarith
        have hline : s • a + t • b = AffineMap.lineMap a b t := by
          rw [AffineMap.lineMap_apply_module, hs']
        rw [← hcomb, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs']
      exact he_inj (hzF.2 (he_img ▸ ⟨a, ha, rfl⟩) (he_img ▸ ⟨b, hb, rfl⟩) he_seg)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨he_img ▸ ⟨u, hu.1, rfl⟩, fun x hx y hy hseg => ?_⟩
      rcases he_img.symm ▸ hx with ⟨a, ha, rfl⟩
      rcases he_img.symm ▸ hy with ⟨b, hb, rfl⟩
      rcases hseg with ⟨s, t, hs, ht, hst, hcomb⟩
      have hu_seg : u ∈ openSegment ℝ a b := by
        refine ⟨s, t, hs, ht, hst, he_inj ?_⟩
        have hs' : s = 1 - t := by linarith
        have hline : s • a + t • b = AffineMap.lineMap a b t := by
          rw [AffineMap.lineMap_apply_module, hs']
        rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs', hcomb]
      exact congrArg e (hu.2 ha hb hu_seg)
  rw [hverts_eq, Set.ncard_image_of_injective _ he_inj, vertices_unitCube,
    Set.ncard_range_of_injective cornerVec_injective, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hFdim]

/-- Sharpness of Theorem 1.2 on `[0, 1]^d` via the explicit sum `coordSum d r` of the first `r`
coordinates. -/
theorem theorem_1_2_sharp_proof {d r : ℕ} (hr : r ≤ d) :
    HasNoTriangularTwoFace (unitCube d) ∧
      (coordSum d r '' {v | IsVertex (unitCube d) v}).ncard = r + 1 ∧
      affineDim (unitCube d) - affineDim (minFace (unitCube d) (coordSum d r)) = r ∧
      affineDim (unitCube d) - affineDim (maxFace (unitCube d) (coordSum d r)) = r := by
  classical
  -- 1. No triangular two-face
  have hNoTri : HasNoTriangularTwoFace (unitCube d) := by
    intro F hF hTri
    have hcard := exposedFace_unitCube_vertices_ncard hF.1
    rw [hF.2] at hcard
    have := hTri.2.2
    omega
  -- 2. Image of coordSum d r on vertices of unitCube d is (Nat.cast) '' {0, ..., r}
  have hImg : coordSum d r '' {v | IsVertex (unitCube d) v} =
      ((Nat.cast : ℕ → ℝ) '' Set.Iic r) := by
    rw [vertices_unitCube]
    ext y
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < r ∧ b i = true)
      refine ⟨S.card, ?_, ?_⟩
      · have hsub : S ⊆ Finset.univ.filter (fun i : Fin d => i.val < r) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
        have hcard_r : (Finset.univ.filter (fun i : Fin d => i.val < r)).card = r := by
          have hbij : (Finset.univ.filter (fun i : Fin d => i.val < r)).card = (Finset.range r).card := by
            refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
            have hkr : k < r := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
          rw [hbij, Finset.card_range]
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_r)
      · simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, cornerVec]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i.val < r <;> cases hb : b i <;> simp [h1, hb]
    · rintro ⟨k, hk, rfl⟩
      have hkr : k ≤ r := hk
      let b : Fin d → Bool := fun i => decide (i.val < k)
      refine ⟨cornerVec b, ⟨b, rfl⟩, ?_⟩
      simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, cornerVec, b]
      have hcard_k : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
        have hbij : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = (Finset.range k).card := by
          refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h) (fun j hj => ?_)
          have hjk : j < k := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
        rw [hbij, Finset.card_range]
      calc (∑ i : Fin d, if i.val < r then if decide (i.val < k) = true then (1 : ℝ) else 0 else 0)
          = ∑ i : Fin d, if i.val < k then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : i.val < k
            · have h2 : i.val < r := by omega
              simp [h1, h2]
            · by_cases h2 : i.val < r <;> simp [h1, h2]
        _ = ((Finset.univ.filter (fun i : Fin d => i.val < k)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp only [Nat.cast_one]
        _ = (k : ℝ) := by rw [hcard_k]
  have hCard : (coordSum d r '' {v | IsVertex (unitCube d) v}).ncard = r + 1 := by
    rw [hImg, Set.ncard_image_of_injective _ Nat.cast_injective]
    have hEq : Set.Iic r = (Finset.range (r + 1) : Set ℕ) := by ext n; simp [Nat.lt_succ_iff]
    rw [hEq, Set.ncard_coe_finset, Finset.card_range]
  -- 3. Dimensions of minFace and maxFace via explicit affine embeddings of unitCube (d - r)
  have hmin_eq : minFace (unitCube d) (coordSum d r) =
      {x ∈ unitCube d | ∀ i : Fin d, i.val < r → x i = 0} := by
    have h0_mem : (0 : Fin d → ℝ) ∈ unitCube d := fun _ => ⟨le_rfl, zero_le_one⟩
    have hcs_nn : ∀ x ∈ unitCube d, 0 ≤ coordSum d r x := fun x hx => by
      simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_nonneg fun i _ => by
        by_cases hi : i.val < r
        · simp [hi, (hx i).1]
        · simp [hi]
    have hcs_0 : coordSum d r 0 = 0 := by
      simp [coordSum]
    ext x
    constructor
    · rintro ⟨hxK, hxmin⟩
      have hle0 : coordSum d r x ≤ 0 := hcs_0 ▸ hxmin 0 h0_mem
      have h0 : coordSum d r x = 0 := le_antisymm hle0 (hcs_nn x hxK)
      refine ⟨hxK, fun i hi => ?_⟩
      simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hnn : ∀ j : Fin d, 0 ≤ (if j.val < r then x j else 0) := fun j => by
        split_ifs; exact (hxK j).1; exact le_rfl
      have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      simp only [if_pos hi] at hle
      exact le_antisymm (by linarith) (hxK i).1
    · rintro ⟨hxK, hzeros⟩
      have h0 : coordSum d r x = 0 := by
        simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.val < r
          · simp [hi, hzeros i hi]
          · simp [hi]
      exact ⟨hxK, fun y hy => h0.symm ▸ hcs_nn y hy⟩
  let Lmin : (Fin (d - r) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u i => if h : r ≤ i.val then u ⟨i.val - r, by omega⟩ else 0
      map_add' := fun u v => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hLmin_inj : Function.Injective Lmin := by
    intro u₁ u₂ hEq
    ext k
    have hi := congrFun hEq ⟨r + k.val, by omega⟩
    have hge : r ≤ r + k.val := Nat.le_add_right r k.val
    simp only [Lmin, LinearMap.coe_mk, AddHom.coe_mk, hge, ↓reduceDIte, Nat.add_sub_cancel_left] at hi
    exact hi
  have hLmin_img : Lmin.toAffineMap '' unitCube (d - r) = minFace (unitCube d) (coordSum d r) := by
    rw [hmin_eq]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · simp only [LinearMap.coe_toAffineMap, Lmin, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · exact hu ⟨i.val - r, by omega⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · have hnot : ¬ r ≤ i.val := by omega
        simp [Lmin, hnot]
    · rintro ⟨hxK, hzeros⟩
      refine ⟨fun k => x ⟨r + k.val, by omega⟩, fun k => hxK ⟨r + k.val, by omega⟩, ?_⟩
      ext i
      simp only [LinearMap.coe_toAffineMap, Lmin, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : r ≤ i.val
      · simp only [h, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · simp only [h, ↓reduceDIte]; exact (hzeros i (by omega)).symm
  have hmin_dim : affineDim (minFace (unitCube d) (coordSum d r)) = d - r := by
    rw [← hLmin_img, affineDim_image_of_injOn Lmin.toAffineMap hLmin_inj.injOn, affineDim_unitCube]
  -- 4. maxFace = translate of minFace by (1 if i < r else 0)
  have hmax_eq : maxFace (unitCube d) (coordSum d r) =
      {x ∈ unitCube d | ∀ i : Fin d, i.val < r → x i = 1} := by
    let p1 : Fin d → ℝ := fun i => if i.val < r then 1 else 0
    have hp1_mem : p1 ∈ unitCube d := fun i => by dsimp only [p1]; split_ifs <;> norm_num
    have hcs_le : ∀ x ∈ unitCube d, coordSum d r x ≤ coordSum d r p1 := fun x hx => by
      simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, p1]
      exact Finset.sum_le_sum fun i _ => by split_ifs; exact (hx i).2; exact le_rfl
    ext x
    constructor
    · rintro ⟨hxK, hxmax⟩
      have hge := hxmax p1 hp1_mem
      have hEq : coordSum d r x = coordSum d r p1 := le_antisymm (hcs_le x hxK) hge
      refine ⟨hxK, fun i hi => ?_⟩
      have hp1_sum : coordSum d r p1 = ∑ j : Fin d, if j.val < r then (1 : ℝ) else 0 := by
        simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, p1]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
      rw [hp1_sum] at hEq
      simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk] at hEq
      have hdiff0 : ∑ j : Fin d, ((if j.val < r then (1 : ℝ) else 0) - (if j.val < r then x j else 0)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hnn : ∀ j : Fin d, 0 ≤ (if j.val < r then (1 : ℝ) else 0) - (if j.val < r then x j else 0) := fun j => by
        split_ifs; linarith [(hxK j).2]; linarith
      have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      simp only [ite_eq_left hi] at hle
      exact le_antisymm (hxK i).2 (by linarith)
    · rintro ⟨hxK, hones⟩
      have hEq : coordSum d r x = coordSum d r p1 := by
        simp only [coordSum, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, p1]
        exact Finset.sum_congr rfl fun i _ => by
          by_cases hi : i.val < r
          · simp [hi, hones i hi]
          · simp [hi]
      exact ⟨hxK, fun y hy => hEq.symm ▸ hcs_le y hy⟩
  let shift : Fin d → ℝ := fun i => if i.val < r then 1 else 0
  let emax : (Fin (d - r) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u => shift + Lmin u
      linear := Lmin
      map_vadd' := fun u v => by simp only [vadd_eq_add, map_add]; abel }
  have hemax_inj : Function.Injective emax := fun u₁ u₂ hEq => hLmin_inj (add_left_cancel hEq)
  have hemax_img : emax '' unitCube (d - r) = maxFace (unitCube d) (coordSum d r) := by
    rw [hmax_eq]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · simp only [emax, AffineMap.coe_mk, Pi.add_apply, shift, Lmin, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : r ≤ i.val
        · have hnot : ¬ i.val < r := by omega
          simp only [if_neg hnot, h, ↓reduceDIte, zero_add]
          exact hu ⟨i.val - r, by omega⟩
        · have hlt : i.val < r := by omega
          simp only [if_pos hlt, h, ↓reduceDIte, add_zero]
          exact ⟨zero_le_one, le_rfl⟩
      · have hnot : ¬ r ≤ i.val := by omega
        simp [emax, shift, Lmin, hi, hnot]
    · rintro ⟨hxK, hones⟩
      refine ⟨fun k => x ⟨r + k.val, by omega⟩, fun k => hxK ⟨r + k.val, by omega⟩, ?_⟩
      ext i
      simp only [emax, AffineMap.coe_mk, Pi.add_apply, shift, Lmin, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : r ≤ i.val
      · have hnot : ¬ i.val < r := by omega
        simp only [if_neg hnot, h, ↓reduceDIte, zero_add]
        congr 1; apply Fin.ext; dsimp only; omega
      · have hlt : i.val < r := by omega
        simp only [if_pos hlt, h, ↓reduceDIte, add_zero]
        exact (hones i hlt).symm
  have hmax_dim : affineDim (maxFace (unitCube d) (coordSum d r)) = d - r := by
    rw [← hemax_img, affineDim_image_of_injOn emax hemax_inj.injOn, affineDim_unitCube]
  rw [affineDim_unitCube, hmin_dim, hmax_dim]
  exact ⟨hNoTri, hCard, by omega, by omega⟩

/-! ### Corollary 5.1: Cone contact height bound -/

/-- **Corollary 5.1 (`\label{cor:contact}`):** Cone contact height bound over faces of the
depth-1 projected section `R`. -/
theorem corollary_5_1_proof {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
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
      IsExposedFace K F ∧ affineDim L + 2 ≤ (z '' {v | IsVertex F v}).ncard := by
  classical
  intro W π R L hL F
  letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  have hp₀K : p₀ ∈ K := hp₀.1
  have hzp₀ : z p₀ = 0 := hC0 p₀ hp₀
  have hC_iff : ∀ x ∈ K, x ∈ minFace K z ↔ z x = 0 := fun x hx =>
    ⟨fun h => hC0 x h, fun h0 => ⟨hx, fun y hy => h0.symm ▸ hz0 y hy⟩⟩
  have hπ_C : ∀ x ∈ minFace K z, π x = 0 := fun x hx => by
    dsimp only [π]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact vsub_mem_vectorSpan ℝ hx hp₀
  have hπ_aff : ∀ x u : E, π (x + u) = π x + W.mkQ u := fun x u => by
    simp only [π, add_sub_right_comm, map_add]
  -- R is convex!
  have hR_conv : Convex ℝ R := by
    rintro q₁ ⟨x₁, hx₁K, hzx₁, rfl⟩ q₂ ⟨x₂, hx₂K, hzx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hPoly.convex hx₁K hx₂K ha hb hab, ?_, ?_⟩
    · have ha' : a = 1 - b := by linarith
      have hline : a • x₁ + b • x₂ = AffineMap.lineMap x₁ x₂ b := by
        rw [AffineMap.lineMap_apply_module, ha']
      rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hzx₁, hzx₂]
      simp only [smul_eq_mul, mul_one]; ring
    · dsimp only [π]
      have h1 : a • x₁ + b • x₂ - p₀ = a • (x₁ - p₀) + b • (x₂ - p₀) := by
        calc a • x₁ + b • x₂ - p₀ = a • x₁ + b • x₂ - (a + b) • p₀ := by rw [hab, one_smul]
          _ = a • (x₁ - p₀) + b • (x₂ - p₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [h1, map_add, map_smul, map_smul]
  -- Key cone inclusion: for every x ∈ K with z x > 0, (z x)⁻¹ • π x ∈ R!
  have hcone : ∀ x ∈ K, 0 < z x → (z x)⁻¹ • π x ∈ R := by
    intro x hxK hzx
    rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hxK
    rcases hxK with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
    let sPos := s.filter (fun i => 0 < z (u i))
    have hzx_eq : z (s.centerMass w u) = ∑ i ∈ sPos, w i * z (u i) := by
      have hz_eq : ∀ y : E, z y = z 0 + z.linear y := fun y => by
        have := z.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hz_eq, map_sum]
      have hlin : ∑ i ∈ s, z.linear (w i • u i) = ∑ i ∈ s, w i * z.linear (u i) :=
        Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hlin]
      have hsum : z 0 + ∑ i ∈ s, w i * z.linear (u i) = ∑ i ∈ s, w i * z (u i) := by
        calc z 0 + ∑ i ∈ s, w i * z.linear (u i)
            = (∑ i ∈ s, w i) * z 0 + ∑ i ∈ s, w i * z.linear (u i) := by rw [hw1, one_mul]
          _ = ∑ i ∈ s, (w i * z 0 + w i * z.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
          _ = ∑ i ∈ s, w i * z (u i) := Finset.sum_congr rfl fun i _ => by rw [hz_eq (u i), mul_add]
      rw [hsum]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with hp
      · rfl
      · have h0 : z (u i) = 0 := le_antisymm (not_lt.mp hp) (hz0 (u i) (huV i hi).1)
        rw [h0, mul_zero]
    -- For each i ∈ sPos, q i := (z (u i))⁻¹ • π (u i) ∈ R
    let q : ι → E ⧸ W := fun i => (z (u i))⁻¹ • π (u i)
    have hqR : ∀ i ∈ sPos, q i ∈ R := by
      intro i hi
      have his : i ∈ s := (Finset.mem_filter.mp hi).1
      have hzi_pos : 0 < z (u i) := (Finset.mem_filter.mp hi).2
      have hzi_ge1 : 1 ≤ z (u i) := hmin1.2 (u i) (huV i his) hzi_pos
      let α := (z (u i))⁻¹
      have hα0 : 0 ≤ α := inv_nonneg.mpr (le_of_lt hzi_pos)
      have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ hzi_ge1
      let y := (1 - α) • p₀ + α • u i
      refine ⟨y, hPoly.convex hp₀K (huV i his).1 (sub_nonneg.mpr hα1) hα0 (by ring), ?_, ?_⟩
      · have hline : y = AffineMap.lineMap p₀ (u i) α := by
          dsimp only [y]; rw [AffineMap.lineMap_apply_module]
        rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hzp₀]
        simp only [smul_eq_mul, mul_zero, zero_add, α, inv_mul_cancel₀ (ne_of_gt hzi_pos)]
      · dsimp only [π, y, q]
        have hsub : (1 - α) • p₀ + α • u i - p₀ = α • (u i - p₀) := by module
        rw [hsub, map_smul]
    -- Express (z x)⁻¹ • π x as a convex combination of {q i | i ∈ sPos}
    let wt : ι → ℝ := fun i => (w i * z (u i)) / z (s.centerMass w u)
    have hwt0 : ∀ i ∈ sPos, 0 ≤ wt i := fun i hi =>
      div_nonneg (mul_nonneg (hw0 i (Finset.mem_filter.mp hi).1) (le_of_lt (Finset.mem_filter.mp hi).2))
        (le_of_lt hzx)
    have hwt1 : ∑ i ∈ sPos, wt i = 1 := by
      simp only [wt, ← Finset.sum_div, ← hzx_eq, div_self (ne_of_gt hzx)]
    have hcomb : (z (s.centerMass w u))⁻¹ • π (s.centerMass w u) = sPos.centerMass wt q := by
      have hπcm : π (s.centerMass w u) = ∑ i ∈ s, w i • π (u i) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        dsimp only [π]
        have hsub : (∑ i ∈ s, w i • u i) - p₀ = ∑ i ∈ s, w i • (u i - p₀) := by
          calc (∑ i ∈ s, w i • u i) - p₀
              = (∑ i ∈ s, w i • u i) - (∑ i ∈ s, w i) • p₀ := by rw [hw1, one_smul]
            _ = (∑ i ∈ s, w i • u i) - ∑ i ∈ s, w i • p₀ := by rw [Finset.sum_smul]
            _ = ∑ i ∈ s, (w i • u i - w i • p₀) := by rw [Finset.sum_sub_distrib]
            _ = ∑ i ∈ s, w i • (u i - p₀) := Finset.sum_congr rfl fun i _ => by rw [smul_sub]
        rw [hsub, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1, hπcm, Finset.smul_sum]
      have hzero : ∑ i ∈ s, (z (s.centerMass w u))⁻¹ • (w i • π (u i)) =
          ∑ i ∈ sPos, (z (s.centerMass w u))⁻¹ • (w i • π (u i)) := by
        symm; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        split_ifs with hp
        · rfl
        · have h0 : z (u i) = 0 := le_antisymm (not_lt.mp hp) (hz0 (u i) (huV i hi).1)
          have huC : u i ∈ minFace K z := (hC_iff (u i) (huV i hi).1).mpr h0
          rw [hπ_C (u i) huC, smul_zero, smul_zero]
      rw [hzero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hzi_ne : z (u i) ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
      simp only [wt, q, smul_smul]
      congr 1; field_simp [hzi_ne, ne_of_gt hzx]
    rw [hcomb]
    exact hR_conv.centerMass_mem hwt0 (by rw [hwt1]; exact zero_lt_one) (fun i hi => hqR i hi)
  -- 1. Expose F via ψ x = ξ.linear (π x) + (ξ 0) * z x
  rcases hL with ⟨hLR, hLne, ξ, hξ_nn, hL_eq⟩
  let ψ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun x => ξ.linear (π x) + ξ 0 * z x
      linear := ξ.linear.comp W.mkQ + (ξ 0) • z.linear
      map_vadd' := fun x u => by
        have h1 := hπ_aff x u
        have h2 := z.map_vadd x u
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          smul_eq_mul] at h1 h2 ⊢
        rw [add_comm] at h1
        rw [h1, map_add, h2]; ring }
  have hξ_form : ∀ q : E ⧸ W, ξ q = ξ 0 + ξ.linear q := fun q => by
    have := ξ.map_vadd 0 q; simp only [vadd_eq_add, add_zero] at this; linarith
  have hψ_pos_eq : ∀ x : E, 0 < z x → ψ x = z x * ξ ((z x)⁻¹ • π x) := fun x hzx => by
    dsimp only [ψ, AffineMap.coe_mk]
    rw [hξ_form ((z x)⁻¹ • π x), map_smul, smul_eq_mul]
    field_simp [ne_of_gt hzx]; ring
  have hψ_nn : ∀ x ∈ K, 0 ≤ ψ x := by
    intro x hxK
    rcases eq_or_lt_of_le (hz0 x hxK) with h0 | hpos
    · have hxC : x ∈ minFace K z := (hC_iff x hxK).mpr h0.symm
      simp [ψ, hπ_C x hxC, ← h0]
    · rw [hψ_pos_eq x hpos]
      exact mul_nonneg (le_of_lt hpos) (hξ_nn _ (hcone x hxK hpos))
  have hF_eq : F = {x ∈ K | ψ x = 0} := by
    ext x
    constructor
    · rintro ⟨hxK, ⟨h0, hxC⟩ | ⟨hpos, q, hqL, hπq⟩⟩
      · exact ⟨hxK, by simp [ψ, hπ_C x hxC, h0]⟩
      · have hq0 : ξ q = 0 := (hL_eq ▸ hqL).2
        have hinv : (z x)⁻¹ • π x = q := by
          rw [hπq, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
        exact ⟨hxK, by rw [hψ_pos_eq x hpos, hinv, hq0, mul_zero]⟩
    · rintro ⟨hxK, hψx0⟩
      refine ⟨hxK, ?_⟩
      rcases eq_or_lt_of_le (hz0 x hxK) with h0 | hpos
      · left; exact ⟨h0.symm, (hC_iff x hxK).mpr h0.symm⟩
      · right
        rw [hψ_pos_eq x hpos] at hψx0
        have hξ0 : ξ ((z x)⁻¹ • π x) = 0 := (mul_eq_zero.mp hψx0).resolve_left (ne_of_gt hpos)
        have hqL : (z x)⁻¹ • π x ∈ L := hL_eq ▸ ⟨hcone x hxK hpos, hξ0⟩
        exact ⟨hpos, (z x)⁻¹ • π x, hqL, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]⟩
  have hF_exp : IsExposedFace K F :=
    ⟨fun _ hx => hx.1, ⟨p₀, hp₀K, Or.inl ⟨hzp₀, hp₀⟩⟩, ψ, hψ_nn, hF_eq⟩
  -- 2. Dimension lower bound: affineDim (minFace K z) + affineDim L + 1 ≤ affineDim F
  have hC_sub_F : minFace K z ⊆ F := fun x hx => ⟨hx.1, Or.inl ⟨hC0 x hx, hx⟩⟩
  have hminF_eq : minFace F z = minFace K z := by
    ext x
    constructor
    · rintro ⟨hxF, hxmin⟩
      have hxK : x ∈ K := hF_exp.1 hxF
      have h0 : z x = 0 := le_antisymm (hzp₀ ▸ hxmin p₀ (hC_sub_F hp₀)) (hz0 x hxK)
      exact (hC_iff x hxK).mpr h0
    · intro hxC
      exact ⟨hC_sub_F hxC, fun y hyF => (hC0 x hxC).symm ▸ hz0 y (hF_exp.1 hyF)⟩
  -- Lift points of L to F at z = 1
  have hL_lift : ∀ q ∈ L, ∃ x ∈ F, z x = 1 ∧ π x = q := by
    intro q hqL
    rcases hLR hqL with ⟨x, hxK, hzx, hπx⟩
    exact ⟨x, ⟨hxK, Or.inr ⟨by linarith, q, hqL, by rw [hzx, one_smul, hπx]⟩⟩, hzx, hπx⟩
  -- Linear map Φ : vectorSpan ℝ F →ₗ[ℝ] (E ⧸ W) × ℝ, u ↦ (W.mkQ u, z.linear u)
  let Φ_full : E →ₗ[ℝ] (E ⧸ W) × ℝ := W.mkQ.prod z.linear
  let Φ : vectorSpan ℝ F →ₗ[ℝ] (E ⧸ W) × ℝ := Φ_full.domRestrict (vectorSpan ℝ F)
  -- Kernel contains W (embedded into vectorSpan ℝ F)
  have hW_le_VF : W ≤ vectorSpan ℝ F := vectorSpan_mono ℝ hC_sub_F
  let iW : W →ₗ[ℝ] LinearMap.ker Φ :=
    { toFun := fun w => ⟨⟨w.1, hW_le_VF w.2⟩, by
        rw [LinearMap.mem_ker]
        apply Prod.ext
        · change W.mkQ w.1 = 0
          exact (Submodule.Quotient.mk_eq_zero W).mpr w.2
        · change z.linear w.1 = 0
          exact affineMap_linear_eq_zero_of_const_on hC0 w.1 w.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hiW_inj : Function.Injective iW := fun _ _ h => Subtype.ext (congrArg (fun a => a.1.1) h)
  have hker_ge : affineDim (minFace K z) ≤ Module.finrank ℝ (LinearMap.ker Φ) :=
    LinearMap.finrank_le_finrank_of_injective hiW_inj
  -- Range contains (vectorSpan ℝ L × {0}) ⊔ span {(q₀, 1)}!
  obtain ⟨q₀, hq₀L⟩ := hLne
  obtain ⟨x₀, hx₀F, hzx₀, hπx₀⟩ := hL_lift q₀ hq₀L
  let A : Submodule ℝ ((E ⧸ W) × ℝ) := (vectorSpan ℝ L).prod ⊥
  have hA_le_range : A ≤ LinearMap.range Φ := by
    rintro ⟨q, r⟩ ⟨hq, hr⟩
    have hr0 : r = 0 := (Submodule.mem_bot ℝ).mp hr
    subst hr0
    -- Every q ∈ vectorSpan ℝ L lifts to u ∈ vectorSpan ℝ F with Φ u = (q, 0)
    have hspan_le : vectorSpan ℝ L ≤ (LinearMap.range Φ).comap (LinearMap.inl ℝ (E ⧸ W) ℝ) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨q₁, hq₁, q₂, hq₂, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.inl_apply, vsub_eq_sub]
      obtain ⟨x₁, hx₁F, hzx₁, hπx₁⟩ := hL_lift q₁ hq₁
      obtain ⟨x₂, hx₂F, hzx₂, hπx₂⟩ := hL_lift q₂ hq₂
      refine ⟨⟨x₁ - x₂, vsub_mem_vectorSpan ℝ hx₁F hx₂F⟩, ?_⟩
      apply Prod.ext
      · change W.mkQ (x₁ - x₂) = q₁ - q₂
        have hsub : x₁ - x₂ = (x₁ - p₀) - (x₂ - p₀) := by abel
        rw [hsub, map_sub]; exact congrArg₂ (· - ·) hπx₁ hπx₂
      · change z.linear (x₁ - x₂) = 0
        have h1 := z.map_vadd x₂ (x₁ - x₂); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
    exact hspan_le hq
  have hq₀1_mem : (q₀, (1 : ℝ)) ∈ LinearMap.range Φ := by
    refine ⟨⟨x₀ - p₀, vsub_mem_vectorSpan ℝ hx₀F (hC_sub_F hp₀)⟩, ?_⟩
    apply Prod.ext
    · exact hπx₀
    · change z.linear (x₀ - p₀) = 1
      have h1 := z.map_vadd p₀ (x₀ - p₀); simp only [vadd_eq_add, sub_add_cancel] at h1; linarith
  have hq₀1_notA : (q₀, (1 : ℝ)) ∉ A := by
    rintro ⟨_, h1⟩
    have : (1 : ℝ) = 0 := (Submodule.mem_bot ℝ).mp h1
    norm_num at this
  have hA_finrank : Module.finrank ℝ A = affineDim L := by
    let eA : A ≃ₗ[ℝ] vectorSpan ℝ L :=
      { toFun := fun a => ⟨a.1.1, a.2.1⟩
        invFun := fun q => ⟨(q.1, 0), q.2, Submodule.zero_mem ⊥⟩
        left_inv := fun ⟨⟨q, r⟩, hq, hr⟩ => by
          have hr0 : r = 0 := (Submodule.mem_bot ℝ).mp hr
          subst hr0; rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eA.finrank_eq
  have hrange_gt : affineDim L < Module.finrank ℝ (LinearMap.range Φ) := by
    rw [← hA_finrank]
    have hlt : A < LinearMap.range Φ := lt_of_le_of_ne hA_le_range (fun hEq => hq₀1_notA (hEq ▸ hq₀1_mem))
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hrank_null := LinearMap.finrank_range_add_finrank_ker Φ
  have hFdim_ge : affineDim (minFace K z) + affineDim L + 1 ≤ affineDim F := by
    change affineDim (minFace K z) + affineDim L + 1 ≤ Module.finrank ℝ (vectorSpan ℝ F)
    omega
  -- 3. Apply Theorem 1.2 to F!
  have hcodim := (theorem_1_2_proof (hF_exp.isPolytope hPoly) hF_exp.2.1
    (hF_exp.hasNoTriangularTwoFace hPoly hNoTri) z rfl).1
  rw [hminF_eq] at hcodim
  exact ⟨hF_exp, by omega⟩

end HeightBound

end FewLevelIllumination
