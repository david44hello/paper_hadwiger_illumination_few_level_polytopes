-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.FourLevelHeight
public import FewLevelIllumination.PrelimFirst
public import FewLevelIllumination.OrthantBases
public import FewLevelIllumination.FactorSplitting

/-!
# Section 5.2–5.4: Hadwiger Illumination for Four-Level Polytopes Without Triangular Two-Faces

Proves `half_width_gap_unpaired` (Section 5.3) and `theorem_1_1_proof` (`\label{thm:four-level}`):
every four-level `d`-polytope (`d ≥ 1`) without triangular two-faces satisfies `I(K) ≤ 2^d`, with
equality iff `K` is a parallelotope.
Uses induction on `d`, Section 5.2 (parallel facets & unpaired facet existence via `lemma_4_3_zonotope`
and `lemma_2_3_minkowski_sum`), Section 5.3 (half-width gap `b < 1/2` for all unpaired facets),
and Section 5.4 (`q = 2` square contradiction via `corollary_5_1_proof`, `q = 1` segment quotient
finishing in `3 · 2^k < 2^d` lights via `theorem_1_10_proof` and `lemma_2_1`).
-/

@[expose] public section

namespace FewLevelIllumination

section FourLevelMainHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A polytope of positive affine dimension is nonempty. -/
private lemma nonempty_of_pos_dim {K : Set E} (hd : 1 ≤ affineDim K) : K.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, affineDim, vectorSpan_empty, finrank_bot] at hd; omega

/-- Strict linear lower value on a convex set around an intrinsic-interior point. -/
private lemma fl_linear_strict_on_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {f : E →ₗ[ℝ] ℝ} {z : E}
    (hz : z ∈ intrinsicInterior ℝ K) (hnc : ∃ x₁ ∈ K, ∃ x₂ ∈ K, f x₁ ≠ f x₂) :
    ∃ w ∈ K, f w < f z := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnc
  have hv : x₁ - x₂ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx₁ hx₂
  obtain ⟨δ, hδ, hδ_mem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv
  have hhalf : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  have hneg : |-(δ / 2)| < δ := by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
  have hfv : f (x₁ - x₂) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hfv with hlt | hgt
  · refine ⟨z + (δ / 2) • (x₁ - x₂), intrinsicInterior_subset (hδ_mem (δ / 2) hhalf), ?_⟩
    rw [map_add, map_smul, smul_eq_mul]; nlinarith [half_pos hδ]
  · refine ⟨z + (-(δ / 2)) • (x₁ - x₂), intrinsicInterior_subset (hδ_mem (-(δ / 2)) hneg), ?_⟩
    rw [map_add, map_smul, smul_eq_mul]; nlinarith [half_pos hδ]

/-- Image of `vectorSpan` under an `AffineMap`. -/
private lemma vectorSpan_image_affineMap {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (S : Set E) :
    vectorSpan ℝ (f '' S) = Submodule.map f.linear (vectorSpan ℝ S) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_vsub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, f.linearMap_vsub x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, (f.linearMap_vsub x y).symm⟩

/-- Wrapper matching `(hconv, hz, hv) → ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → z + t • v ∈ intrinsicInterior`. -/
private lemma fl_exists_pos_add_smul_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {z v : E} (_hconv : Convex ℝ K)
    (hz : z ∈ intrinsicInterior ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → z + t • v ∈ intrinsicInterior ℝ K := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv
  refine ⟨δ / 2, half_pos hδ, fun t ht htle => hmem t ?_⟩
  rw [abs_of_pos ht]; linarith

/-- Wrapper for `illuminationNumber_le_of_illuminates` using positive dimension of a convex body. -/
private lemma fl_illuminationNumber_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hbody : IsConvexBody K) (hd : 1 ≤ affineDim K)
    {V : Finset E} (hV : Illuminates K (V : Set E)) :
    illuminationNumber K ≤ V.card :=
  illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty hd) hV

/-- Facet-slack characterization of illumination at a point `y ∈ K` along a direction
`d ∈ vectorSpan ℝ K`: `d` illuminates `y` in `K` iff `φ.linear d > 0` for every facet slack `φ`
vanishing at `y`. -/
private lemma illuminatesBy_iff_forall_facet {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) {y d : E} (hy : y ∈ K) (hdW : d ∈ vectorSpan ℝ K) :
    IlluminatesBy K d y ↔
      ∀ F (φ : E →ᵃ[ℝ] ℝ), IsFacet K F → (∀ z ∈ K, 0 ≤ φ z) →
        F = {z ∈ K | φ z = 0} → φ y = 0 → 0 < φ.linear d := by
  classical
  have hKne : K.Nonempty := nonempty_of_pos_dim hd
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  constructor
  · rintro ⟨s, hs, hmem⟩ F φ hF hφ_nn hF_eq hφy
    have hnot_const : ∃ z ∈ K, φ z ≠ 0 := by
      by_contra hall; push Not at hall
      apply hF.2.2.1; rw [hF_eq]; ext z; simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
      exact hall z
    obtain ⟨z₀, hz₀K, hz₀ne⟩ := hnot_const
    have hgt : 0 < φ (y + s • d) := by
      by_contra hle; push Not at hle
      have h0 : φ (y + s • d) = 0 := le_antisymm hle (hφ_nn _ (intrinsicInterior_subset hmem))
      have hmin : ∀ z ∈ K, φ (y + s • d) ≤ φ z := fun z hz => h0.symm ▸ hφ_nn z hz
      have hlt := fl_linear_strict_on_int (K := K) (f := φ.linear) hmem
        (by
          have h1 := φ.linearMap_vsub z₀ (y + s • d)
          simp only [vsub_eq_sub, map_sub, h0, sub_zero] at h1
          exact ⟨z₀, hz₀K, y + s • d, intrinsicInterior_subset hmem, fun hEq => hz₀ne (by linarith)⟩)
      obtain ⟨w, hwK, hlt_w⟩ := hlt
      have h1 := φ.linearMap_vsub w (y + s • d)
      simp only [vsub_eq_sub, map_sub, h0, sub_zero] at h1
      have hnn := hφ_nn w hwK
      linarith
    have hval := φ.map_vadd y (s • d)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, hφy, add_zero] at hval
    rw [add_comm y (s • d), hval] at hgt
    nlinarith
  · intro hall
    have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
    let Hfin := hHfin.toFinset
    let eH := Hfin.equivFin
    let Hlist : Fin Hfin.card → Set E := fun j => (eH.symm j).1
    have hH_isFacet : ∀ j, IsFacet K (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
    have hH_all : {H : Set E | IsFacet K H} ⊆ Set.range Hlist := fun H hH =>
      ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
    choose φ hφ using fun j => (hH_isFacet j).2.2.2.1
    have hKeq := polytope_eq_inter_facets hPoly hd Hlist hH_all φ
      (fun j => ⟨hH_isFacet j, (hφ j).1, (hφ j).2⟩)
    -- Pick s > 0 small enough that φ j (y + s • d) > 0 for EVERY facet j!
    let posJ : Finset (Fin Hfin.card) := Finset.univ.filter fun j => 0 < φ j y
    have hs_ex : ∃ s : ℝ, 0 < s ∧ ∀ j : Fin Hfin.card, 0 < φ j (y + s • d) := by
      let bd : Fin Hfin.card → ℝ := fun j => φ j y / (2 * (|(φ j).linear d| + 1))
      by_cases hpe : posJ = ∅
      · refine ⟨1, zero_lt_one, fun j => ?_⟩
        have hφ0 : φ j y = 0 := by
          have hnn := (hφ j).1 y hy
          by_contra hne
          have hpos : 0 < φ j y := lt_of_le_of_ne hnn (Ne.symm hne)
          have : j ∈ posJ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
          rw [hpe] at this; exact Finset.notMem_empty _ this
        have hlin_pos : 0 < (φ j).linear d := hall (Hlist j) (φ j) (hH_isFacet j) (hφ j).1 (hφ j).2 hφ0
        have hval := (φ j).map_vadd y ((1 : ℝ) • d)
        simp only [vadd_eq_add, one_smul, hφ0, add_zero] at hval; rw [add_comm y ((1 : ℝ) • d), one_smul, hval]; exact hlin_pos
      · have hne : (posJ.image bd).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hpe).image bd
        let s := (posJ.image bd).min' hne
        have hs_pos : 0 < s := by
          obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
          dsimp only [s]; rw [← hj_eq]
          exact div_pos (Finset.mem_filter.mp hj).2 (by positivity)
        refine ⟨s, hs_pos, fun j => ?_⟩
        have hval := (φ j).map_vadd y (s • d)
        simp only [vadd_eq_add, map_smul, smul_eq_mul] at hval
        rw [add_comm y (s • d), hval]
        by_cases hj : j ∈ posJ
        · have hle : s ≤ bd j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          have hmul : s * (|(φ j).linear d| + 1) ≤ φ j y / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|(φ j).linear d| + 1))).mp hle; linarith
          have habs : |s * (φ j).linear d| ≤ φ j y / 2 := by
            rw [abs_mul, abs_of_pos hs_pos]; nlinarith [abs_nonneg ((φ j).linear d)]
          have hpos_y : 0 < φ j y := (Finset.mem_filter.mp hj).2
          linarith [(abs_le.mp habs).1]
        · have hφ0 : φ j y = 0 := by
            have hnn := (hφ j).1 y hy
            by_contra hne0
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne hnn (Ne.symm hne0)⟩)
          have hlin_pos : 0 < (φ j).linear d := hall (Hlist j) (φ j) (hH_isFacet j) (hφ j).1 (hφ j).2 hφ0
          rw [hφ0, add_zero]; exact mul_pos hs_pos hlin_pos
    obtain ⟨s, hs_pos, hφ_pos⟩ := hs_ex
    refine ⟨s, hs_pos, ?_⟩
    -- Show y + s • d ∈ intrinsicInterior ℝ K via the open set {x | ∀ j, 0 < φ j x} in affineSpan ℝ K!
    have hys_span : y + s • d ∈ affineSpan ℝ K :=
      add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hy) ((vectorSpan ℝ K).smul_mem s hdW)
    rw [mem_intrinsicInterior]
    refine ⟨⟨y + s • d, hys_span⟩, ?_, rfl⟩
    let U : Set (affineSpan ℝ K) := ⋂ j : Fin Hfin.card, {p | 0 < φ j p.1}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j =>
      isOpen_Ioi.preimage ((φ j).continuous_of_finiteDimensional.comp continuous_subtypeVal)
    have hU_sub : U ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := fun p hp => by
      have hp1 : p.1 ∈ K := by
        have hmem : p.1 ∈ {x ∈ affineSpan ℝ K | ∀ j : Fin Hfin.card, 0 ≤ φ j x} :=
          ⟨p.2, fun j => le_of_lt (Set.mem_iInter.mp hp j)⟩
        rwa [← hKeq] at hmem
      exact hp1
    have hys_U : (⟨y + s • d, hys_span⟩ : affineSpan ℝ K) ∈ U := Set.mem_iInter.mpr hφ_pos
    exact interior_maximal hU_sub hU_open hys_U

/-- For a polytope `K` with `1 ≤ affineDim K` and any `y ∈ K`, the set of illuminating directions
`{d : vectorSpan ℝ K | IlluminatesBy K d.1 y}` is open. -/
private lemma isOpen_illuminatesBy_vectorSpan {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) {y : E} (hy : y ∈ K) :
    IsOpen ({d : vectorSpan ℝ K | IlluminatesBy K d.1 y} : Set (vectorSpan ℝ K)) := by
  classical
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  choose φ hφ using fun j : Hfin => (hHfin.mem_toFinset.mp j.2).2.2.2.1
  let act := Hfin.attach.filter fun j => φ j y = 0
  have hEq : ({d : vectorSpan ℝ K | IlluminatesBy K d.1 y} : Set (vectorSpan ℝ K)) =
      ⋂ j ∈ act, {d : vectorSpan ℝ K | 0 < (φ j).linear d.1} := by
    ext d; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [illuminatesBy_iff_forall_facet hPoly hd hy d.2]
    constructor
    · intro hall j hj
      exact hall j.1 (φ j) (hHfin.mem_toFinset.mp j.2) (hφ j).1 (hφ j).2 (Finset.mem_filter.mp hj).2
    · intro hall F ψ hF hψ_nn hF_eq hψy
      let j : Hfin := ⟨F, hHfin.mem_toFinset.mpr hF⟩
      have hφy : φ j y = 0 := by
        have hyF : y ∈ F := hF_eq.symm ▸ ⟨hy, hψy⟩
        have hy' : y ∈ {z ∈ K | φ j z = 0} := (hφ j).2 ▸ hyF
        exact hy'.2
      have hj_act : j ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hφy⟩
      have hpos_φ : 0 < (φ j).linear d.1 := hall j hj_act
      -- Since both ψ and φ j are nonnegative facet slacks of F, ψ.linear = c • (φ j).linear on vectorSpan ℝ K with c > 0!
      have hcodim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ K) := hF.2.2.2.2
      have hFsub : vectorSpan ℝ F ≤ vectorSpan ℝ K := vectorSpan_mono ℝ hF.1
      have hψ_van : ∀ v ∈ vectorSpan ℝ F, ψ.linear v = 0 :=
        affineMap_linear_eq_zero_of_const_on (c := 0) fun x hx => (hF_eq ▸ hx).2
      have hφ_van : ∀ v ∈ vectorSpan ℝ F, (φ j).linear v = 0 :=
        affineMap_linear_eq_zero_of_const_on (c := 0) fun x hx => (show x ∈ {z ∈ K | φ j z = 0} from (hφ j).2 ▸ hx).2
      have hφ_ne : ∃ v ∈ vectorSpan ℝ K, (φ j).linear v ≠ 0 := ⟨d.1, d.2, ne_of_gt hpos_φ⟩
      obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one hFsub hcodim hφ_van hψ_van hφ_ne
      -- Show c > 0 by evaluating on a point z ∈ K \ F!
      have hex_out : ∃ z ∈ K, z ∉ F := by
        by_contra h0; push Not at h0
        exact hF.2.2.1 (Set.Subset.antisymm hF.1 h0)
      obtain ⟨z, hzK, hzF⟩ := hex_out
      have hψz : 0 < ψ z := lt_of_le_of_ne (hψ_nn z hzK) (fun h0 => hzF (hF_eq.symm ▸ ⟨hzK, h0.symm⟩))
      have hφz : 0 < φ j z := lt_of_le_of_ne ((hφ j).1 z hzK) (fun h0 => hzF (show z ∈ j.1 from (hφ j).2.symm ▸ ⟨hzK, h0.symm⟩))
      have hzy : z - y ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hzK hy
      have hψ_zy : ψ.linear (z - y) = ψ z := by
        have := ψ.linearMap_vsub z y; simp only [vsub_eq_sub, hψy, sub_zero] at this; exact this
      have hφ_zy : (φ j).linear (z - y) = φ j z := by
        have := (φ j).linearMap_vsub z y; simp only [vsub_eq_sub, hφy, sub_zero] at this; exact this
      have hcz : ψ z = c * φ j z := by
        have := hc (z - y) hzy; rw [hψ_zy, hφ_zy] at this; exact this
      have hc_pos : 0 < c := by nlinarith
      rw [hc d.1 d.2]; exact mul_pos hc_pos hpos_φ
  rw [hEq]
  exact isOpen_biInter_finset fun j _ =>
    isOpen_Ioi.preimage ((φ j).linear.continuous_of_finiteDimensional.comp continuous_subtypeVal)

/-- **Quotient-light lifting lemma (Sections 5.3 & 5.4):** Given a nonempty exposed face `C ⊆ K`,
quotient projection `π x = W.mkQ (x - p₀)` modulo `W = vectorSpan ℝ C` onto `P = π '' K`, a
relative cover `V_C ⊆ W` of `C` (or `{0}` when `dim C = 0`), and lifted quotient directions
`W_Q ⊆ vectorSpan ℝ K`: for any finite set `Y ⊆ K` where each `y ∈ Y` transfers maximizing
functionals to some `u ∈ C` and has `π y` illuminated in `P` by some `W.mkQ w` (`w ∈ W_Q`), for all
sufficiently small `ε > 0` every `y ∈ Y` is illuminated in `K` by some `v + ε • w` (`v ∈ V_C`,
`w ∈ W_Q`). -/
private lemma lift_quotient_lights {K C : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K)
    (hC : IsExposedFace K C) {p₀ : E} (hp₀ : p₀ ∈ C)
    {V_C W_Q Y : Finset E}
    (hVC_W : ∀ v ∈ V_C, v ∈ vectorSpan ℝ C)
    (hVC_ill : (1 ≤ affineDim C ∧ Illuminates C (V_C : Set E)) ∨ (affineDim C = 0 ∧ (0 : E) ∈ V_C))
    (hWQ_W : ∀ w ∈ W_Q, w ∈ vectorSpan ℝ K)
    (hY_K : (Y : Set E) ⊆ K)
    (hY_trans : ∀ y ∈ Y, ∃ u ∈ C, ∀ f : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, f z ≤ f y) → ∀ z ∈ C, f z ≤ f u)
    (hY_quot : letI : IsClosed (vectorSpan ℝ C : Set E) := Submodule.isClosed_of_finiteDimensional _
      let π : E → E ⧸ vectorSpan ℝ C := fun x => (vectorSpan ℝ C).mkQ (x - p₀)
      ∀ y ∈ Y, ∃ w ∈ W_Q, IlluminatesBy (π '' K) ((vectorSpan ℝ C).mkQ w) (π y)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ y ∈ Y, ∃ v ∈ V_C, ∃ w ∈ W_Q, IlluminatesBy K (v + ε • w) y := by
  classical
  let W := vectorSpan ℝ C
  letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
  let P : Set (E ⧸ W) := π '' K
  have hC_poly : IsPolytope C := hC.isPolytope hPoly
  have hC_body : IsConvexBody C := hC_poly.isConvexBody hC.2.1
  have hVC_ne : V_C.Nonempty := by
    rcases hVC_ill with ⟨hC1, hCill⟩ | ⟨_, h0⟩
    · obtain ⟨x, hx⟩ := hC_body.intrinsicFrontier_nonempty hC1
      obtain ⟨v, hv, _⟩ := hCill x hx
      exact ⟨v, Finset.mem_coe.mp hv⟩
    · exact ⟨0, h0⟩
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  choose φ hφ using fun j : Hfin => (hHfin.mem_toFinset.mp j.2).2.2.2.1
  -- For each y ∈ Y, choose u_y ∈ C, v_y ∈ V_C, w_y ∈ W_Q, and ε_y > 0!
  have hper_y : ∀ y ∈ Y, ∃ v ∈ V_C, ∃ w ∈ W_Q, ∃ εy : ℝ, 0 < εy ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εy → IlluminatesBy K (v + ε • w) y := by
    intro y hyY
    have hyK : y ∈ K := hY_K (Finset.mem_coe.mpr hyY)
    obtain ⟨u, huC, hu_trans⟩ := hY_trans y hyY
    obtain ⟨w, hwQ, hw_illP⟩ := hY_quot y hyY
    -- Pick v ∈ V_C illuminating u in C if u ∈ intrinsicFrontier ℝ C, else any v ∈ V_C!
    have hex_v : ∃ v ∈ V_C, (u ∈ intrinsicFrontier ℝ C → IlluminatesBy C v u) := by
      by_cases hu_fr : u ∈ intrinsicFrontier ℝ C
      · rcases hVC_ill with ⟨_, hCill⟩ | ⟨hC0, _⟩
        · obtain ⟨v, hv, hv_ill⟩ := hCill u hu_fr
          exact ⟨v, Finset.mem_coe.mp hv, fun _ => hv_ill⟩
        · exfalso
          have hbot : vectorSpan ℝ C = ⊥ := Submodule.finrank_eq_zero.mp hC0
          have hsing : C = {u} := Set.Subset.antisymm (fun z hz => by
            have := vsub_mem_vectorSpan ℝ hz huC; rw [hbot, Submodule.mem_bot] at this
            exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp this)) (Set.singleton_subset_iff.mpr huC)
          rw [hsing, intrinsicFrontier_singleton] at hu_fr; exact hu_fr
      · obtain ⟨v, hv⟩ := hVC_ne; exact ⟨v, hv, fun h => absurd h hu_fr⟩
    obtain ⟨v, hvC, hv_illC⟩ := hex_v
    have hvW : v ∈ W := hVC_W v hvC
    have hvWK : v ∈ vectorSpan ℝ K := vectorSpan_mono ℝ hC.1 hvW
    have hwWK : w ∈ vectorSpan ℝ K := hWQ_W w hwQ
    -- For every active facet j at y (φ j y = 0), either (φ j).linear v > 0, OR (φ j).linear v = 0 ∧ (φ j).linear w > 0!
    have hact_ok : ∀ j : Hfin, φ j y = 0 →
        0 < (φ j).linear v ∨ ((φ j).linear v = 0 ∧ 0 < (φ j).linear w) := fun j hφy => by
      have hF : IsFacet K j.1 := hHfin.mem_toFinset.mp j.2
      -- -φ j is maximized on K at y, so -φ j is maximized on C at u (i.e. φ j is minimized on C at u)!
      have hu_min : ∀ z ∈ C, φ j u ≤ φ j z := fun z hz => by
        have h1 := hu_trans (-(φ j)) (fun x hx => by simp only [AffineMap.coe_neg, Pi.neg_apply, hφy, neg_zero]; linarith [(hφ j).1 x hx]) z hz
        simp only [AffineMap.coe_neg, Pi.neg_apply] at h1; linarith
      by_cases hconstC : ∀ z ∈ C, φ j z = φ j u
      · right
        have hvanW : ∀ x ∈ W, (φ j).linear x = 0 := affineMap_linear_eq_zero_of_const_on hconstC
        refine ⟨hvanW v hvW, ?_⟩
        -- Descend φ j along π to P!
        have hker : W ≤ LinearMap.ker (φ j).linear := fun x hx => LinearMap.mem_ker.mpr (hvanW x hx)
        let φQ_lin : (E ⧸ W) →ₗ[ℝ] ℝ := W.liftQ (φ j).linear hker
        let φQ : (E ⧸ W) →ᵃ[ℝ] ℝ := φQ_lin.toAffineMap + AffineMap.const ℝ (E ⧸ W) (φ j p₀)
        have hφQ_comp : ∀ x : E, φQ (π x) = φ j x := fun x => by
          have h1 := (φ j).linearMap_vsub x p₀; simp only [vsub_eq_sub] at h1
          change φQ_lin (W.mkQ (x - p₀)) + φ j p₀ = φ j x
          have h2 : φQ_lin (W.mkQ (x - p₀)) = (φ j).linear (x - p₀) := rfl
          rw [h2, h1]; ring
        rcases hw_illP with ⟨s, hs, hmemP⟩
        have hφQ_nonconst : ∃ q₁ ∈ P, ∃ q₂ ∈ P, φQ_lin q₁ ≠ φQ_lin q₂ := by
          have hex_out : ∃ z ∈ K, z ∉ j.1 := by
            by_contra hall; push Not at hall; exact hF.2.2.1 (Set.Subset.antisymm hF.1 hall)
          obtain ⟨z, hzK, hzj⟩ := hex_out
          have hφz_pos : 0 < φ j z := lt_of_le_of_ne ((hφ j).1 z hzK) (fun h0 => hzj ((hφ j).2.symm ▸ ⟨hzK, h0.symm⟩))
          refine ⟨π z, ⟨z, hzK, rfl⟩, π y, ⟨y, hyK, rfl⟩, fun hEq => ?_⟩
          have h1 : φQ (π z) = φQ (π y) := by change φQ_lin (π z) + φ j p₀ = φQ_lin (π y) + φ j p₀; rw [hEq]
          rw [hφQ_comp, hφQ_comp, hφy] at h1; linarith
        have hlt := fl_linear_strict_on_int (K := P) (f := φQ_lin) hmemP hφQ_nonconst
        obtain ⟨q, hqP, hq_lt⟩ := hlt
        rcases hqP with ⟨z, hzK, rfl⟩
        have hφQ_nn : ∀ x ∈ K, 0 ≤ φQ (π x) := fun x hx => by rw [hφQ_comp]; exact (hφ j).1 x hx
        have hφQ_val : φQ (π y + s • W.mkQ w) = s * (φ j).linear w := by
          change φQ_lin (π y + s • W.mkQ w) + φ j p₀ = s * (φ j).linear w
          rw [map_add, map_smul, smul_eq_mul]
          have h1 : φQ_lin (π y) + φ j p₀ = 0 := by
            have := hφQ_comp y; rw [hφy] at this; exact this
          have h2 : φQ_lin (W.mkQ w) = (φ j).linear w := rfl
          rw [h2]; linarith
        have hpos_rhs : 0 < φQ (π y + s • W.mkQ w) := by
          have h1 : φQ (π z) < φQ (π y + s • W.mkQ w) := by
            change φQ_lin (π z) + φ j p₀ < φQ_lin (π y + s • W.mkQ w) + φ j p₀; linarith
          linarith [hφQ_nn z hzK]
        rw [hφQ_val] at hpos_rhs; nlinarith
      · left
        push Not at hconstC
        obtain ⟨z₀, hz₀C, hz₀ne⟩ := hconstC
        have hu_not_int : u ∉ intrinsicInterior ℝ C := fun hu_int => by
          have hnc : ∃ x₁ ∈ C, ∃ x₂ ∈ C, (φ j).linear x₁ ≠ (φ j).linear x₂ :=
            ⟨z₀, hz₀C, u, huC, fun hEq => hz₀ne (by
              have h1 := (φ j).linearMap_vsub z₀ u; simp only [vsub_eq_sub, map_sub, hEq, sub_self] at h1
              linarith)⟩
          obtain ⟨z, hzC, hlt⟩ := fl_linear_strict_on_int (K := C) (f := (φ j).linear) hu_int hnc
          have h1 := (φ j).linearMap_vsub z u; simp only [vsub_eq_sub, map_sub] at h1
          linarith [hu_min z hzC]
        have hu_fr : u ∈ intrinsicFrontier ℝ C := (intrinsicFrontier_eq_sdiff hC_body.isClosed).symm ▸ ⟨huC, hu_not_int⟩
        rcases hv_illC hu_fr with ⟨s, hs, hmemC⟩
        have hnc : ∃ x₁ ∈ C, ∃ x₂ ∈ C, (φ j).linear x₁ ≠ (φ j).linear x₂ :=
          ⟨z₀, hz₀C, u, huC, fun hEq => hz₀ne (by
            have h1 := (φ j).linearMap_vsub z₀ u; simp only [vsub_eq_sub, map_sub, hEq, sub_self] at h1
            linarith)⟩
        obtain ⟨z, hzC, hlt⟩ := fl_linear_strict_on_int (K := C) (f := (φ j).linear) hmemC hnc
        have h1 := (φ j).linearMap_vsub (u + s • v) z; simp only [vsub_eq_sub, map_sub] at h1
        have h2 := (φ j).map_vadd u (s • v); simp only [vadd_eq_add, map_smul, smul_eq_mul] at h2
        rw [add_comm (s • v) u] at h2
        have h3 := hu_min z hzC
        nlinarith
    -- Pick εy > 0 smaller than (φ j).linear v / (2 * (|(φ j).linear w| + 1)) across all active facets j with (φ j).linear v > 0!
    let actPos := Hfin.attach.filter fun j => φ j y = 0 ∧ 0 < (φ j).linear v
    have hεy_ex : ∃ εy : ℝ, 0 < εy ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εy →
        ∀ j : Hfin, φ j y = 0 → 0 < (φ j).linear (v + ε • w) := by
      let bd : Hfin → ℝ := fun j => (φ j).linear v / (2 * (|(φ j).linear w| + 1))
      by_cases hpe : actPos = ∅
      · refine ⟨1, zero_lt_one, fun ε hε0 _ j hφy => ?_⟩
        rcases hact_ok j hφy with hpos | ⟨hv0, hwpos⟩
        · exfalso
          have : j ∈ actPos := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hφy, hpos⟩
          rw [hpe] at this; exact Finset.notMem_empty _ this
        · rw [map_add, map_smul, smul_eq_mul, hv0, zero_add]; exact mul_pos hε0 hwpos
      · have hne : (actPos.image bd).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hpe).image bd
        let εy := (actPos.image bd).min' hne
        have hεy_pos : 0 < εy := by
          obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
          dsimp only [εy]; rw [← hj_eq]
          exact div_pos (Finset.mem_filter.mp hj).2.2 (by positivity)
        refine ⟨εy, hεy_pos, fun ε hε0 hεle j hφy => ?_⟩
        rw [map_add, map_smul, smul_eq_mul]
        rcases hact_ok j hφy with hpos | ⟨hv0, hwpos⟩
        · have hj : j ∈ actPos := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hφy, hpos⟩
          have hle : ε ≤ bd j := le_trans hεle (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
          have hmul : ε * (|(φ j).linear w| + 1) ≤ (φ j).linear v / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|(φ j).linear w| + 1))).mp hle; linarith
          have habs : |ε * (φ j).linear w| ≤ (φ j).linear v / 2 := by
            rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg ((φ j).linear w)]
          linarith [(abs_le.mp habs).1]
        · rw [hv0, zero_add]; exact mul_pos hε0 hwpos
    obtain ⟨εy, hεy_pos, hεy_ok⟩ := hεy_ex
    refine ⟨v, hvC, w, hwQ, εy, hεy_pos, fun ε hε0 hεle => ?_⟩
    rw [illuminatesBy_iff_forall_facet hPoly (by omega) hyK (Submodule.add_mem _ hvWK (Submodule.smul_mem _ ε hwWK))]
    intro F ψ hF hψ_nn hF_eq hψy
    let j : Hfin := ⟨F, hHfin.mem_toFinset.mpr hF⟩
    have hφy : φ j y = 0 := by
      have hyF : y ∈ F := hF_eq.symm ▸ ⟨hyK, hψy⟩
      have hy' : y ∈ {z ∈ K | φ j z = 0} := (hφ j).2 ▸ hyF
      exact hy'.2
    have hpos_φ := hεy_ok ε hε0 hεle j hφy
    have hcodim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ K) := hF.2.2.2.2
    have hFsub : vectorSpan ℝ F ≤ vectorSpan ℝ K := vectorSpan_mono ℝ hF.1
    have hψ_van : ∀ x ∈ vectorSpan ℝ F, ψ.linear x = 0 :=
      affineMap_linear_eq_zero_of_const_on (c := 0) fun x hx => (hF_eq ▸ hx).2
    have hφ_van : ∀ x ∈ vectorSpan ℝ F, (φ j).linear x = 0 :=
      affineMap_linear_eq_zero_of_const_on (c := 0) fun x hx => (show x ∈ {z ∈ K | φ j z = 0} from (hφ j).2 ▸ hx).2
    obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one hFsub hcodim hφ_van hψ_van
      ⟨v + ε • w, Submodule.add_mem _ hvWK (Submodule.smul_mem _ ε hwWK), ne_of_gt hpos_φ⟩
    obtain ⟨z, hzK, hzF⟩ : ∃ z ∈ K, z ∉ F := by
      by_contra h0; push Not at h0; exact hF.2.2.1 (Set.Subset.antisymm hF.1 h0)
    have hψz : 0 < ψ z := lt_of_le_of_ne (hψ_nn z hzK) (fun h0 => hzF (hF_eq.symm ▸ ⟨hzK, h0.symm⟩))
    have hφz : 0 < φ j z := lt_of_le_of_ne ((hφ j).1 z hzK) (fun h0 => hzF (show z ∈ j.1 from (hφ j).2.symm ▸ ⟨hzK, h0.symm⟩))
    have hcz : ψ z = c * φ j z := by
      have h1 := hc (z - y) (vsub_mem_vectorSpan ℝ hzK hyK)
      have h2 := ψ.linearMap_vsub z y; simp only [vsub_eq_sub, hψy, sub_zero] at h2
      have h3 := (φ j).linearMap_vsub z y; simp only [vsub_eq_sub, hφy, sub_zero] at h3
      rw [h2, h3] at h1; exact h1
    have hc_pos : 0 < c := by nlinarith
    rw [hc _ (Submodule.add_mem _ hvWK (Submodule.smul_mem _ ε hwWK))]
    exact mul_pos hc_pos hpos_φ
  -- Take minimum of εy across all y ∈ Y!
  choose vOf hvOf wOf hwOf εOf hεOf_pos hεOf_ok using hper_y
  by_cases hYe : Y = ∅
  · exact ⟨1, zero_lt_one, fun _ _ _ y hy => False.elim (by rw [hYe] at hy; exact Finset.notMem_empty _ hy)⟩
  · have hne : (Y.attach.image fun y => εOf y.1 y.2).Nonempty := by
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
      exact ⟨εOf y hy, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩
    let ε₀ := (Y.attach.image fun y => εOf y.1 y.2).min' hne
    have hε₀_pos : 0 < ε₀ := by
      obtain ⟨⟨y, hy⟩, _, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      dsimp only [ε₀]; rw [← hy_eq]
      exact hεOf_pos y hy
    refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle y hy => ?_⟩
    have hle : ε ≤ εOf y hy := le_trans hεle
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
    exact ⟨vOf y hy, hvOf y hy, wOf y hy, hwOf y hy, hεOf_ok y hy ε hε0 hle⟩

/-- Avoid finitely many proper linear subspaces inside any nonempty open subset of `Fin d → ℝ`. -/
private lemma exists_mem_open_avoid_subspaces_fm {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hUne : U.Nonempty)
    (H : Finset (Submodule ℝ (Fin d → ℝ))) (hH : ∀ M ∈ H, M ≠ ⊤) :
    ∃ x ∈ U, ∀ M ∈ H, x ∉ M := by
  classical
  induction H using Finset.induction_on generalizing U with
  | empty => rcases hUne with ⟨x, hx⟩; exact ⟨x, hx, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert M H' hMnot ih =>
    have hM_ne : M ≠ ⊤ := hH M (Finset.mem_insert_self M H')
    have hM_closed : IsClosed (M : Set (Fin d → ℝ)) := Submodule.isClosed_of_finiteDimensional M
    have hU'_open : IsOpen (U \ (M : Set (Fin d → ℝ))) := hU.sdiff hM_closed
    have hU'_ne : (U \ (M : Set (Fin d → ℝ))).Nonempty := by
      rcases hUne with ⟨x, hx⟩
      by_cases hxM : x ∈ M
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
        have hex_out : ∃ v : Fin d → ℝ, v ∉ M := by
          by_contra hall; push Not at hall
          exact hM_ne (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨v, hvM⟩ := hex_out
        have hv_ne : v ≠ 0 := fun h0 => hvM (h0.symm ▸ M.zero_mem)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let t : ℝ := r / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hr (by positivity)
        refine ⟨x + t • v, hball ?_, fun hmem => hvM ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp [ne_of_gt hv_pos]
          linarith
        · have htv : t • v ∈ M := by simpa using M.sub_mem hmem hxM
          have := M.smul_mem t⁻¹ htv
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at this
      · exact ⟨x, hx, hxM⟩
    obtain ⟨x, ⟨hxU, hxM⟩, hxH'⟩ := ih hU'_open hU'_ne (fun N hN => hH N (Finset.mem_insert_of_mem hN))
    exact ⟨x, hxU, fun N hN => by
      rcases Finset.mem_insert.mp hN with rfl | hN'
      · exact hxM
      · exact hxH' N hN'⟩

/-- Every 1-dimensional polytope is a parallelotope. -/
private lemma isParallelotope_of_affineDim_one {K : Set E} (hPoly : IsPolytope K)
    (h1 : affineDim K = 1) : IsParallelotope K := by
  have hKne : K.Nonempty := nonempty_of_pos_dim (by omega)
  have hEdge : IsEdge K K := ⟨subset_rfl, hKne, ⟨0, fun _ _ => le_rfl, by simp⟩, h1⟩
  obtain ⟨u, v, huv, hu, hv, hKeq⟩ := edge_eq_convexHull_two_vertices hPoly h1
  let e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun t => u + t ⟨0, by omega⟩ • (v - u)
      linear :=
        { toFun := fun t => t ⟨0, by omega⟩ • (v - u)
          map_add' := fun a b => by simp [add_smul]
          map_smul' := fun c a => by simp [smul_smul] }
      map_vadd' := fun p w => by simp [add_smul]; abel }
  have he_inj : Function.Injective e := fun a b hEq => by
    have hsub : (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) • (v - u) = 0 := by
      have : a ⟨0, by omega⟩ • (v - u) = b ⟨0, by omega⟩ • (v - u) := add_left_cancel hEq
      rw [sub_smul]; exact sub_eq_zero.mpr this
    have h0 : a ⟨0, by omega⟩ = b ⟨0, by omega⟩ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr huv.symm))
    ext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega); rw [hi]; exact h0
  refine ⟨e, he_inj, ?_⟩
  ext x
  have hxK : x ∈ K ↔ x ∈ segment ℝ u v := by rw [hKeq.1, convexHull_pair]
  rw [hxK, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t ⟨0, by omega⟩, ht ⟨0, by omega⟩, ?_⟩
    simp only [e, AffineMap.coe_mk]; module
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun _ => s, fun _ => hs, ?_⟩
    simp only [e, AffineMap.coe_mk]; module

/-- **Parallelotope completion of one horizontal light (Section 5.3):** If `B ⊆ K` is a parallelotope
of dimension `p ≥ 1` and `u₀ ∈ vectorSpan ℝ B` illuminates every point of a finite set `Y₀ ⊆ K` in `K`,
then there is a cover `V_B ⊆ vectorSpan ℝ B` of `B` of cardinality `≤ 2^p` containing a perturbed
direction `u₀'` that still illuminates every point of `Y₀` in `K`. -/
private lemma parallelotope_completion_of_one_horiz {K B : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) (hBK : B ⊆ K) (hBpar : IsParallelotope B) {p : ℕ}
    (hp : affineDim B = p) (hp1 : 1 ≤ p) {u₀ : E} (hu₀B : u₀ ∈ vectorSpan ℝ B)
    {Y₀ : Finset E} (hY₀ : (Y₀ : Set E) ⊆ K) (hu₀_ill : ∀ y ∈ Y₀, IlluminatesBy K u₀ y) :
    ∃ V_B : Finset E, V_B.card ≤ 2 ^ p ∧
      (∀ v ∈ V_B, v ∈ vectorSpan ℝ B) ∧
      Illuminates B (V_B : Set E) ∧
      ∃ u₀' ∈ V_B, ∀ y ∈ Y₀, IlluminatesBy K u₀' y := by
  classical
  rcases hBpar with ⟨e0, he0_inj, he0_img⟩
  let castP : (Fin p → ℝ) ≃ₗ[ℝ] (Fin (affineDim B) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hp])).symm
  let e : (Fin p → ℝ) →ᵃ[ℝ] E := e0.comp castP.toAffineMap
  have he_inj : Function.Injective e := he0_inj.comp castP.injective
  have he_img : e '' unitCube p = B := by
    rw [← he0_img]
    have hcube_cast : castP '' unitCube p = unitCube (affineDim B) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩ i; exact hx _
      · intro hu; refine ⟨castP.symm u, fun i => hu _, castP.apply_symm_apply u⟩
    change (e0 ∘ castP) '' unitCube p = e0 '' unitCube (affineDim B)
    rw [Set.image_comp, hcube_cast]
  have he_lin_mem : ∀ c : Fin p → ℝ, e.linear c ∈ vectorSpan ℝ B := fun c => by
    have h1 : e.linear c = e c - e 0 := by
      have := e.linearMap_vsub c 0; simp only [vsub_eq_sub, sub_zero] at this; exact this
    have hcube_top : vectorSpan ℝ (unitCube p) = ⊤ := vectorSpan_unitCube p
    have hc_mem : c ∈ vectorSpan ℝ (unitCube p) := hcube_top.symm ▸ Submodule.mem_top
    rw [← he_img]
    have hmap : vectorSpan ℝ (e '' unitCube p) = Submodule.map e.linear (vectorSpan ℝ (unitCube p)) := by
      rw [vectorSpan_image_affineMap]
    rw [hmap]; exact Submodule.mem_map_of_mem hc_mem
  let eL_to : (Fin p → ℝ) →ₗ[ℝ] vectorSpan ℝ B :=
    { toFun := fun c => ⟨e.linear c, he_lin_mem c⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (map_smul _ r a) }
  have heL_inj : Function.Injective eL_to := fun a b hEq => by
    have h1 : e.linear a = e.linear b := congrArg Subtype.val hEq
    have h2 : e a = e b := by
      have ha := e.map_vadd 0 a; have hb := e.map_vadd 0 b
      simp only [vadd_eq_add, add_zero] at ha hb; rw [ha, hb, h1]
    exact he_inj h2
  have heL_surj : Function.Surjective eL_to :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun]; exact hp.symm)).mp heL_inj
  let eL : (Fin p → ℝ) ≃ₗ[ℝ] vectorSpan ℝ B := LinearEquiv.ofBijective eL_to ⟨heL_inj, heL_surj⟩
  let incl : (Fin p → ℝ) →ₗ[ℝ] vectorSpan ℝ K :=
    (Submodule.inclusion (vectorSpan_mono ℝ hBK)).comp eL.toLinearMap
  let U : Set (Fin p → ℝ) := ⋂ y ∈ Y₀, {c | IlluminatesBy K (eL c).1 y}
  have hU_open : IsOpen U := isOpen_biInter_finset fun y hy => by
    have hopenK := isOpen_illuminatesBy_vectorSpan hPoly hd (hY₀ (Finset.mem_coe.mpr hy))
    exact hopenK.preimage incl.continuous_of_finiteDimensional
  let c₀ : Fin p → ℝ := eL.symm ⟨u₀, hu₀B⟩
  have hU_ne : U.Nonempty := ⟨c₀, Set.mem_iInter₂.mpr fun y hy => by
    change IlluminatesBy K (eL (eL.symm ⟨u₀, hu₀B⟩)).1 y
    rw [eL.apply_symm_apply]; exact hu₀_ill y hy⟩
  let H : Finset (Submodule ℝ (Fin p → ℝ)) :=
    Finset.univ.image fun i : Fin p => LinearMap.ker (LinearMap.proj i : (Fin p → ℝ) →ₗ[ℝ] ℝ)
  have hH_ne : ∀ M ∈ H, M ≠ ⊤ := fun M hM => by
    rcases Finset.mem_image.mp hM with ⟨i, _, rfl⟩
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker (LinearMap.proj i : (Fin p → ℝ) →ₗ[ℝ] ℝ) :=
      htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hmem
    norm_num at hmem
  obtain ⟨c₀', hc₀'U, hc₀'H⟩ := exists_mem_open_avoid_subspaces_fm hU_open hU_ne H hH_ne
  have hc₀'_nz : ∀ i : Fin p, c₀' i ≠ 0 := fun i h0 =>
    hc₀'H _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) (LinearMap.mem_ker.mpr h0)
  let s₀ : Fin p → Bool := fun i => decide (0 < c₀' i)
  let dirOf : (Fin p → Bool) → (Fin p → ℝ) := fun s =>
    if s = s₀ then c₀' else fun i => if s i then 1 else -1
  have hdirOf_sign : ∀ (s : Fin p → Bool) (i : Fin p),
      (s i = true → 0 < dirOf s i) ∧ (s i = false → dirOf s i < 0) := fun s i => by
    dsimp only [dirOf]
    by_cases hs : s = s₀
    · rw [if_pos hs, hs]
      rcases lt_or_gt_of_ne (hc₀'_nz i) with hn | hp'
      · simp [s₀, not_lt.mpr (le_of_lt hn), hn]
      · simp [s₀, hp']
    · rw [if_neg hs]; cases s i <;> simp
  let V_B : Finset E := Finset.univ.image fun s : Fin p → Bool => (eL (dirOf s)).1
  refine ⟨V_B, ?_, ?_, ?_, (eL c₀').1, ?_, fun y hy => Set.mem_iInter₂.mp hc₀'U y hy⟩
  · calc V_B.card ≤ (Finset.univ : Finset (Fin p → Bool)).card := Finset.card_image_le
      _ = 2 ^ p := by simp [Fintype.card_pi, Fintype.card_bool]
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩; exact (eL (dirOf s)).2
  · intro x hxB
    have hx_mem : x ∈ B := by
      have hBclosed : IsClosed B := by
        rw [← he_img]; exact ((isConvexBody_unitCube p).2.1.image e.continuous_of_finiteDimensional).isClosed
      exact (intrinsicFrontier_eq_sdiff hBclosed ▸ hxB).1
    rw [← he_img] at hx_mem
    rcases hx_mem with ⟨u, hu, rfl⟩
    let s : Fin p → Bool := fun i => if u i = 0 then true else if u i = 1 then false else true
    let c := dirOf s
    refine ⟨(eL c).1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩), ?_⟩
    -- Find t > 0 such that u + t • c ∈ (0, 1)^p = intrinsicInterior ℝ (unitCube p)!
    let bd : Fin p → ℝ := fun i =>
      let margin := if 0 < c i then 1 - u i else u i
      margin / (2 * (|c i| + 1))
    have hbd_pos : ∀ i : Fin p, 0 < bd i := fun i => by
      have hui := hu i
      dsimp only [bd]
      by_cases hc : 0 < c i
      · rw [if_pos hc]
        have hu_lt1 : u i < 1 := lt_of_le_of_ne hui.2 fun h1 => by
          have hs_f : s i = false := by simp [s, h1]
          linarith [(hdirOf_sign s i).2 hs_f]
        exact div_pos (sub_pos.mpr hu_lt1) (by positivity)
      · rw [if_neg hc]
        have hu_pos : 0 < u i := lt_of_le_of_ne hui.1 fun h0 => by
          have hs_t : s i = true := by simp [s, h0.symm]
          exact hc ((hdirOf_sign s i).1 hs_t)
        exact div_pos hu_pos (by positivity)
    have hne_bd : (Finset.univ.image bd : Finset ℝ).Nonempty :=
      ⟨bd ⟨0, hp1⟩, Finset.mem_image.mpr ⟨⟨0, hp1⟩, Finset.mem_univ _, rfl⟩⟩
    let t := (Finset.univ.image bd : Finset ℝ).min' hne_bd
    have ht_pos : 0 < t := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_bd)
      dsimp only [t]; rw [← hi]; exact hbd_pos i
    have hut_int : u + t • c ∈ intrinsicInterior ℝ (unitCube p) := by
      rw [intrinsicInterior_unitCube]
      intro i
      have hle : t ≤ bd i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hui := hu i
      have hci_ne : c i ≠ 0 := by cases hs : s i <;> [exact ne_of_lt ((hdirOf_sign s i).2 hs); exact ne_of_gt ((hdirOf_sign s i).1 hs)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
      rcases lt_or_gt_of_ne hci_ne with hcn | hcp
      · have hbd' : bd i = u i / (2 * (|c i| + 1)) := by simp [bd, not_lt.mpr (le_of_lt hcn)]
        rw [hbd'] at hle
        have hmul : t * (|c i| + 1) ≤ u i / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c i| + 1))).mp hle; linarith
        have habs : |t * c i| ≤ u i / 2 := by rw [abs_mul, abs_of_pos ht_pos]; nlinarith [abs_nonneg (c i)]
        have hu_pos : 0 < u i := lt_of_le_of_ne hui.1 fun h0 => by
          have hs_t : s i = true := by simp [s, h0.symm]
          linarith [(hdirOf_sign s i).1 hs_t]
        exact ⟨by linarith [(abs_le.mp habs).1], by nlinarith [hui.2]⟩
      · have hbd' : bd i = (1 - u i) / (2 * (|c i| + 1)) := by simp [bd, hcp]
        rw [hbd'] at hle
        have hmul : t * (|c i| + 1) ≤ (1 - u i) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c i| + 1))).mp hle; linarith
        have habs : |t * c i| ≤ (1 - u i) / 2 := by rw [abs_mul, abs_of_pos ht_pos]; nlinarith [abs_nonneg (c i)]
        have hu_lt1 : u i < 1 := lt_of_le_of_ne hui.2 fun h1 => by
          have hs_f : s i = false := by simp [s, h1]
          linarith [(hdirOf_sign s i).2 hs_f]
        exact ⟨by nlinarith [hui.1], by linarith [(abs_le.mp habs).2]⟩
    refine ⟨t, ht_pos, ?_⟩
    have hEq : e u + t • (eL c).1 = e (u + t • c) := by
      have h1 := e.map_vadd u (t • c)
      simp only [vadd_eq_add, map_smul] at h1
      change e u + t • e.linear c = e (u + t • c); rw [add_comm u (t • c), h1, add_comm]
    rw [hEq, ← he_img, intrinsicInterior_image_of_injOn e he_inj.injOn]
    exact ⟨u + t • c, hut_int, rfl⟩
  · exact Finset.mem_image.mpr ⟨s₀, Finset.mem_univ s₀, by simp [dirOf]⟩

/-- On the unit cube `[0, 1]^q` (`q ≥ 1`), omitting a single corner `cornerVec s`, the remaining
points of `[0, 1]^q` are illuminated in `[0, 1]^q` by `2^q - 1` directions. -/
private lemma cube_minus_corner_illum {q : ℕ} (hq : 1 ≤ q) (s : Fin q → Bool) :
    ∃ D : Finset (Fin q → ℝ), D.card ≤ 2 ^ q - 1 ∧
      ∀ u ∈ unitCube q, u ≠ cornerVec s → ∃ d ∈ D, IlluminatesBy (unitCube q) d u := by
  classical
  let sOpp : Fin q → Bool := fun i => !(s i)
  let signs : Finset (Fin q → Bool) := Finset.univ.erase sOpp
  let dir : (Fin q → Bool) → (Fin q → ℝ) := fun σ i => if σ i then 1 else -1
  refine ⟨signs.image dir, ?_, ?_⟩
  · calc (signs.image dir).card ≤ signs.card := Finset.card_image_le
      _ = (Finset.univ : Finset (Fin q → Bool)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ sOpp)
      _ = 2 ^ q - 1 := by simp [Fintype.card_pi, Fintype.card_bool]
  · intro u hu hne
    -- Choose σ ∈ signs pointing strictly inward at every active bound (u i = 0 or u i = 1)!
    have hσ_ex : ∃ σ ∈ signs, ∀ i : Fin q, (u i = 0 → σ i = true) ∧ (u i = 1 → σ i = false) := by
      by_cases hex : ∃ i₀ : Fin q, (u i₀ = 0 ∧ s i₀ = true) ∨ (u i₀ = 1 ∧ s i₀ = false)
      · rcases hex with ⟨i₀, ⟨h0, hs⟩ | ⟨h1, hs⟩⟩
        · let σ : Fin q → Bool := fun i => if u i = 0 then true else if u i = 1 then false else s i
          refine ⟨σ, Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ _⟩, fun i => ⟨fun hi0 => by simp [σ, hi0], fun hi1 => by simp [σ, hi1]⟩⟩
          have := congrFun hEq i₀; simp [σ, sOpp, h0, hs] at this
        · let σ : Fin q → Bool := fun i => if u i = 0 then true else if u i = 1 then false else s i
          refine ⟨σ, Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ _⟩, fun i => ⟨fun hi0 => by simp [σ, hi0], fun hi1 => by simp [σ, hi1]⟩⟩
          have := congrFun hEq i₀; simp [σ, sOpp, h1, hs] at this
      · push Not at hex
        have hex_ne : ∃ i₀ : Fin q, u i₀ ≠ cornerVec s i₀ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex_ne
        have hi₀_0 : u i₀ ≠ 0 := fun h0 => by
          have hsf : s i₀ = false := by cases hs : s i₀; rfl; exact False.elim ((hex i₀).1 h0 hs)
          exact hi₀ (by simp [cornerVec, hsf, h0])
        have hi₀_1 : u i₀ ≠ 1 := fun h1 => by
          have hst : s i₀ = true := by cases hs : s i₀; exact False.elim ((hex i₀).2 h1 hs); rfl
          exact hi₀ (by simp [cornerVec, hst, h1])
        let σ : Fin q → Bool := fun i => if i = i₀ then s i₀ else !(s i)
        refine ⟨σ, Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ _⟩, fun i => ⟨fun hi0 => ?_, fun hi1 => ?_⟩⟩
        · have := congrFun hEq i₀; simp [σ, sOpp] at this
        · have hne0 : i ≠ i₀ := fun h => hi₀_0 (h ▸ hi0)
          have hsf : s i = false := by cases hs : s i; rfl; exact False.elim ((hex i).1 hi0 hs)
          simp [σ, hne0, hsf]
        · have hne1 : i ≠ i₀ := fun h => hi₀_1 (h ▸ hi1)
          have hst : s i = true := by cases hs : s i; exact False.elim ((hex i).2 hi1 hs); rfl
          simp [σ, hne1, hst]
    obtain ⟨σ, hσ_mem, hσ_ok⟩ := hσ_ex
    refine ⟨dir σ, Finset.mem_image.mpr ⟨σ, hσ_mem, rfl⟩, ?_⟩
    -- Choose small t > 0 so u + t • dir σ ∈ (0, 1)^q!
    let bd : Fin q → ℝ := fun i => if σ i then (1 - u i) / 2 else u i / 2
    have hbd_pos : ∀ i : Fin q, 0 < bd i := fun i => by
      have hui := hu i
      dsimp only [bd]; cases hσi : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : u i ≠ 0 := fun h0 => by have := (hσ_ok i).1 h0; rw [hσi] at this; exact Bool.false_ne_true this
        linarith [lt_of_le_of_ne hui.1 (Ne.symm this)]
      · simp only [↓reduceIte]
        have : u i ≠ 1 := fun h1 => by have := (hσ_ok i).2 h1; rw [hσi] at this; exact Bool.noConfusion this
        linarith [lt_of_le_of_ne hui.2 this]
    have hne_bd : (Finset.univ.image bd : Finset ℝ).Nonempty :=
      ⟨bd ⟨0, hq⟩, Finset.mem_image.mpr ⟨⟨0, hq⟩, Finset.mem_univ _, rfl⟩⟩
    let t := (Finset.univ.image bd : Finset ℝ).min' hne_bd
    have ht_pos : 0 < t := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_bd)
      dsimp only [t]; rw [← hi]; exact hbd_pos i
    refine ⟨t, ht_pos, ?_⟩
    rw [intrinsicInterior_unitCube]
    intro i
    have hle : t ≤ bd i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hui := hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, Set.mem_Ioo]
    dsimp only [bd] at hle
    cases hσi : σ i
    · simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      have hu_pos : 0 < u i := lt_of_le_of_ne hui.1 fun h0 => by
        have := (hσ_ok i).1 h0.symm; rw [hσi] at this; exact Bool.false_ne_true this
      exact ⟨by linarith, by linarith [hui.2]⟩
    · simp only [hσi, ↓reduceIte] at hle ⊢
      have hu_lt1 : u i < 1 := lt_of_le_of_ne hui.2 fun h1 => by
        have := (hσ_ok i).2 h1; rw [hσi] at this; exact Bool.noConfusion this
      exact ⟨by linarith [hui.1], by linarith⟩

/-- In a polytope `P` with linear depth `zQ` taking image `[0, H]` (`H > 0`), for any `0 < Z < H`
such that the horizontal slice `P_Z = {y ∈ P | zQ y = Z}` has `affineDim P_Z + 1 = affineDim P`,
we have `intrinsicInterior ℝ P_Z ⊆ intrinsicInterior ℝ P`. -/
private lemma intrinsicInterior_slice_subset {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {P : Set Q} (hPoly : IsPolytope P)
    (hd : 2 ≤ affineDim P) (zQ : Q →ₗ[ℝ] ℝ) {H Z : ℝ} (hZ0 : 0 < Z) (hZH : Z < H)
    (h0P : (0 : Q) ∈ P) (hHP : ∃ y ∈ P, zQ y = H)
    (hdimZ : affineDim {y ∈ P | zQ y = Z} + 1 = affineDim P) :
    intrinsicInterior ℝ {y ∈ P | zQ y = Z} ⊆ intrinsicInterior ℝ P := by
  classical
  let PZ : Set Q := {y ∈ P | zQ y = Z}
  have hHfin : {F : Set Q | IsFacet P F}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set Q := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet P (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {F : Set Q | IsFacet P F} ⊆ Set.range Hlist := fun F hF =>
    ⟨eH ⟨F, hHfin.mem_toFinset.mpr hF⟩, by simp [Hlist]⟩
  choose φ hφ using fun j => (hH_isFacet j).2.2.2.1
  have hPeq := polytope_eq_inter_facets hPoly (by omega) Hlist hH_all φ
    (fun j => ⟨hH_isFacet j, (hφ j).1, (hφ j).2⟩)
  intro x hx
  have hxPZ : x ∈ PZ := intrinsicInterior_subset hx
  have hφ_pos : ∀ j : Fin Hfin.card, 0 < φ j x := fun j => by
    by_contra hle; push Not at hle
    have h0 : φ j x = 0 := le_antisymm hle ((hφ j).1 x hxPZ.1)
    -- If φ j were not constant on PZ, fl_linear_strict_on_int would give y ∈ PZ with φ j y < 0!
    have hconst : ∀ y ∈ PZ, φ j y = 0 := fun y hy => by
      by_contra hne
      have hnc : ∃ a ∈ PZ, ∃ b ∈ PZ, (φ j).linear a ≠ (φ j).linear b :=
        ⟨y, hy, x, hxPZ, fun hEq => hne (by
          have h1 := (φ j).linearMap_vsub y x; simp only [vsub_eq_sub, map_sub, hEq, sub_self, h0, sub_zero] at h1
          exact h1.symm)⟩
      obtain ⟨w, hwPZ, hlt⟩ := fl_linear_strict_on_int (K := PZ) (f := (φ j).linear) hx hnc
      have h1 := (φ j).linearMap_vsub w x; simp only [vsub_eq_sub, map_sub, h0, sub_zero] at h1
      linarith [(hφ j).1 w hwPZ.1]
    have hvan : ∀ v ∈ vectorSpan ℝ PZ, (φ j).linear v = 0 := affineMap_linear_eq_zero_of_const_on hconst
    have hvanZ : ∀ v ∈ vectorSpan ℝ PZ, zQ v = 0 :=
      affineMap_linear_eq_zero_of_const_on (F := PZ) (φ := zQ.toAffineMap) (c := Z) fun y hy => hy.2
    have hz_ne : ∃ v ∈ vectorSpan ℝ P, zQ v ≠ 0 := by
      rcases hHP with ⟨yH, hyHP, hyHZ⟩
      exact ⟨yH - 0, vsub_mem_vectorSpan ℝ hyHP h0P, by simp [hyHZ]; linarith⟩
    obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (K := P) (W := vectorSpan ℝ PZ) (vectorSpan_mono ℝ (fun _ h => h.1)) hdimZ hvanZ hvan hz_ne
    have hφ_form : ∀ y ∈ P, φ j y = c * (zQ y - Z) := fun y hy => by
      have h1 := (φ j).linearMap_vsub y x; simp only [vsub_eq_sub, h0, sub_zero] at h1
      have h2 := hc (y - x) (vsub_mem_vectorSpan ℝ hy hxPZ.1)
      rw [map_sub zQ y x, hxPZ.2] at h2
      rw [← h1, h2]
    have hc_le : c ≤ 0 := by
      have := (hφ j).1 0 h0P; rw [hφ_form 0 h0P, map_zero] at this; nlinarith
    have hc_ge : 0 ≤ c := by
      rcases hHP with ⟨yH, hyHP, hyHZ⟩
      have := (hφ j).1 yH hyHP; rw [hφ_form yH hyHP, hyHZ] at this; nlinarith
    have hc0 : c = 0 := le_antisymm hc_le hc_ge
    apply (hH_isFacet j).2.2.1
    rw [(hφ j).2]; ext y; simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro hy; rw [hφ_form y hy, hc0, zero_mul]
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ P hxPZ.1⟩, ?_, rfl⟩
  let U : Set (affineSpan ℝ P) := ⋂ j : Fin Hfin.card, {p | 0 < φ j p.1}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_Ioi.preimage ((φ j).continuous_of_finiteDimensional.comp continuous_subtypeVal)
  have hU_sub : U ⊆ ((↑) ⁻¹' P : Set (affineSpan ℝ P)) := fun p hp => by
    have hp1 : p.1 ∈ P := by
      have hmem : p.1 ∈ {x ∈ affineSpan ℝ P | ∀ j : Fin Hfin.card, 0 ≤ φ j x} :=
        ⟨p.2, fun j => le_of_lt (Set.mem_iInter.mp hp j)⟩
      rwa [← hPeq] at hmem
    exact hp1
  exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hφ_pos)

/-- **First-layer maximizing-functional transfer (works even when `minFace K s` is not a facet):**
Combines `lemma_2_5_part2` and `lemma_2_5_part1` to supply `u ∈ minFace K s` to which every
affine functional maximized on `K` at a first-layer vertex `x` transfers. -/
private lemma first_layer_max_transfer {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K)
    (hNoTri : HasNoTriangularTwoFace K) (s : E →ᵃ[ℝ] ℝ) (hs0 : ∀ z ∈ K, 0 ≤ s z)
    (hA0 : ∀ z ∈ minFace K s, s z = 0)
    {x : E} (hx : IsVertex K x) (hxs0 : 0 < s x) (hxsmax : ∃ y ∈ K, s x < s y)
    (hfirst : ∀ w, IsVertex K w → 0 < s w → s x ≤ s w) :
    ∃ u ∈ minFace K s, ∀ f : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, f z ≤ f x) → ∀ z ∈ minFace K s, f z ≤ f u := by
  obtain ⟨u, ⟨hxu, hsu⟩, huniq⟩ := lemma_2_5_part2 hPoly hd hNoTri s hs0 hA0 hx hxs0 hxsmax hfirst
  have hsu0 : s u = 0 := by
    by_contra hne
    have hpos : 0 < s u := lt_of_le_of_ne (hs0 u hxu.2.1.1) (Ne.symm hne)
    linarith [hfirst u hxu.2.1 hpos]
  have huA : u ∈ minFace K s := ⟨hxu.2.1.1, fun z hz => hsu0.symm ▸ hs0 z hz⟩
  have hu_vert : IsVertex (minFace K s) u :=
    ⟨huA, fun _ h1 _ h2 hseg => hxu.2.1.2 h1.1 h2.1 hseg⟩
  have hpath_uniq : ∀ w, IsVertex (minFace K s) w → DescendingEdgePath K s x w → w = u := by
    intro w hw hpath
    cases hpath with
    | refl _ => exact absurd (hA0 x hw.1) (ne_of_gt hxs0)
    | step hnb hlt hrest =>
      have hnb_eq : _ = u := huniq _ ⟨hnb, hlt⟩
      subst hnb_eq
      cases hrest with
      | refl _ => rfl
      | step hnb2 hlt2 _ => linarith [hs0 _ hnb2.2.1.1, hsu0]
  exact ⟨u, huA, (lemma_2_5_part1 hPoly hd s hs0 hA0 hx hxs0 hxsmax hu_vert hpath_uniq).1⟩

set_option maxHeartbeats 800000 in
/-- **Section 5.3 Core Quotient Structure:** Under the assumptions of `half_width_gap_unpaired`
(with `2^d ≤ I(K)`), sets up the quotient `P = π '' K` modulo `W = vectorSpan ℝ C` and establishes:
(1) `q ∈ {1, 2}`, `affineDim P = q + 1`, `affineDim R = q`;
(2) no `≤ 2^q` quotient lights with a horizontal light can illuminate `{0} ∪ π '' (b-layer)`;
(3) `R` is a parallelotope;
(4) every corner of `R` is a projected depth-1 vertex and satisfies the interior exclusion (5.1);
(5) `b < 1 / 2` (equivalently `H = (1 - b)⁻¹ < 2`). -/
private lemma unpaired_facet_quotient_structure {K : Set E} (hPoly : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K)
    (hIH : ∀ F, IsExposedFace K F → F ≠ K → 1 ≤ affineDim F →
      illuminationNumber F ≤ 2 ^ (affineDim F) ∧
        (illuminationNumber F = 2 ^ (affineDim F) ↔ IsParallelotope F))
    (hBig : 2 ^ (affineDim K) ≤ illuminationNumber K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {x ∈ K | t x = 0})
    (hC_unpaired : ¬ IsFacet K {x ∈ K | t x = 1})
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hvals : ∀ v, IsVertex K v → t v = 0 ∨ t v = a ∨ t v = b ∨ t v = 1)
    (hva : ∃ v, IsVertex K v ∧ t v = a) (hvb : ∃ v, IsVertex K v ∧ t v = b)
    {p₀ : E} (hp₀ : p₀ ∈ {x ∈ K | t x = 1}) :
    let C : Set E := {x ∈ K | t x = 1}
    let W := vectorSpan ℝ C
    letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
    let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
    let P : Set (E ⧸ W) := π '' K
    let H : ℝ := (1 - b)⁻¹
    let q : ℕ := (affineDim K - 1) - affineDim C
    ∃ zQ : (E ⧸ W) →ₗ[ℝ] ℝ,
      (∀ x : E, zQ (π x) = (1 - b)⁻¹ * (1 - t x)) ∧
      (q = 1 ∨ q = 2) ∧
      affineDim P = q + 1 ∧
      affineDim {y ∈ P | zQ y = 1} = q ∧
      IsParallelotope {y ∈ P | zQ y = 1} ∧
      b < (1 : ℝ) / 2 ∧
      ∀ (eR : (Fin q → ℝ) →ᵃ[ℝ] (E ⧸ W)), Function.Injective eR →
        eR '' unitCube q = {y ∈ P | zQ y = 1} →
        ∀ s : Fin q → Bool,
          (∃ v, IsVertex K v ∧ t v = b ∧ π v = eR (cornerVec s)) ∧
          (∀ Z : ℝ, 1 < Z → Z ≤ H →
            Disjoint (intrinsicInterior ℝ {y ∈ P | zQ y = Z})
              ((fun w => eR (cornerVec s) + (Z - 1) • w) '' intrinsicInterior ℝ {y ∈ P | zQ y = 1})) := by
  classical
  let d := affineDim K
  let p := d - 1
  let B : Set E := {x ∈ K | t x = 0}
  let C : Set E := {x ∈ K | t x = 1}
  let k := affineDim C
  let q := p - k
  let W := vectorSpan ℝ C
  letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
  let P : Set (E ⧸ W) := π '' K
  let H : ℝ := (1 - b)⁻¹
  have hKne : K.Nonempty := nonempty_of_pos_dim (by omega)
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
  have ht_bounds : ∀ x ∈ K, 0 ≤ t x ∧ t x ≤ 1 := fun x hx =>
    Set.mem_Icc.mp (ht ▸ ⟨x, hx, rfl⟩)
  have hB_dim : affineDim B = p := by have := hB.2.2.2.2; dsimp only [B, p, d] at *; omega
  have hB_exp : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hC_exp : IsExposedFace K C :=
    ⟨fun _ h => h.1, ⟨p₀, hp₀⟩, AffineMap.const ℝ E 1 - t,
      fun x hx => sub_nonneg.mpr (ht_bounds x hx).2, by ext x; simp [C, sub_eq_zero]; tauto⟩
  have hC_neK : C ≠ K := fun hEq => by
    obtain ⟨xB, hxB⟩ := hB.2.1
    have : xB ∈ C := hEq.symm ▸ hB.1 hxB
    linarith [hxB.2, this.2]
  have hB_neK : B ≠ K := hB.2.2.1
  have hB_poly : IsPolytope B := hB_exp.isPolytope hPoly
  have hC_poly : IsPolytope C := hC_exp.isPolytope hPoly
  -- Show k < p (since C is not a facet) and d - k ≤ 3 (by theorem_1_2_proof)!
  have hk_lt_p : k < p := by
    have hk_le : k ≤ d := Submodule.finrank_mono (vectorSpan_mono ℝ hC_exp.1)
    have hk_ne_d : k ≠ d := fun hEq => by
      -- Proper exposed face cannot have affineDim = d!
      have hvec : vectorSpan ℝ C = vectorSpan ℝ K :=
        Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hC_exp.1) hEq
      obtain ⟨xB, hxB⟩ := hB.2.1
      have hsub : xB - p₀ ∈ vectorSpan ℝ C := hvec.symm ▸ vsub_mem_vectorSpan ℝ (hB.1 hxB) hp₀.1
      have h0 : t.linear (xB - p₀) = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ hx => hx.2) (xB - p₀) hsub
      have h1 := t.linearMap_vsub xB p₀; simp only [vsub_eq_sub, hxB.2, hp₀.2] at h1; linarith
    have hk_ne_p : k ≠ p := fun hEq =>
      hC_unpaired ⟨hC_exp.1, hC_exp.2.1, hC_neK, hC_exp.2.2, by dsimp only [C, k, p, d] at hEq ⊢; omega⟩
    omega
  have hV_fin : {v | IsVertex K v}.Finite := by
    rcases hPoly with ⟨S, rfl⟩; exact S.finite_toSet.subset extremePoints_convexHull_subset
  let V := hV_fin.toFinset
  have hV_eq : (V : Set E) = {v | IsVertex K v} := by ext x; simp [V, hV_fin.mem_toFinset]
  have hK_eq : K = convexHull ℝ (V : Set E) := by rw [hV_eq]; exact hPoly.eq_convexHull_extremePoints
  have ht_ncard : (t '' {v | IsVertex K v}).ncard = 4 := by
    have hEq : t '' {v | IsVertex K v} = {0, a, b, 1} := by
      ext r; constructor
      · rintro ⟨v, hv, rfl⟩
        rcases hvals v hv with h | h | h | h <;> simp [h]
      · rintro (rfl | rfl | rfl | rfl)
        · have hBext : (Set.extremePoints ℝ B).Nonempty := by
            by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
            have h1 := hB_poly.eq_convexHull_extremePoints; rw [hE, convexHull_empty] at h1
            exact hB.2.1.ne_empty h1
          obtain ⟨v, hvB⟩ := hBext
          exact ⟨v, hB_exp.isVertex_of_isVertex hvB, hvB.1.2⟩
        · rcases hva with ⟨v, hv, htv⟩; exact ⟨v, hv, htv⟩
        · rcases hvb with ⟨v, hv, htv⟩; exact ⟨v, hv, htv⟩
        · have hCext : (Set.extremePoints ℝ C).Nonempty := by
            by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
            have h1 := hC_poly.eq_convexHull_extremePoints; rw [hE, convexHull_empty] at h1
            exact hC_exp.2.1.ne_empty h1
          obtain ⟨v, hvC⟩ := hCext
          exact ⟨v, hC_exp.isVertex_of_isVertex hvC, hvC.1.2⟩
    rw [hEq]
    have h0a : (0 : ℝ) ∉ ({a, b, 1} : Set ℝ) := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨ne_of_lt ha0, by linarith, by linarith⟩
    have hab' : a ∉ ({b, 1} : Set ℝ) := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨ne_of_lt hab, by linarith⟩
    have hb1' : b ∉ ({1} : Set ℝ) := by simp only [Set.mem_singleton_iff]; exact ne_of_lt hb1
    rw [Set.ncard_insert_of_notMem h0a (by simp), Set.ncard_insert_of_notMem hab' (by simp),
      Set.ncard_insert_of_notMem hb1' (Set.finite_singleton 1), Set.ncard_singleton]
  have hmaxC : maxFace K t = C := by
    ext x; simp only [maxFace, Set.mem_setOf_eq, C]
    constructor
    · rintro ⟨hxK, hmax⟩; exact ⟨hxK, le_antisymm (ht_bounds x hxK).2 (by simpa [hp₀.2] using hmax p₀ hp₀.1)⟩
    · rintro ⟨hxK, hx1⟩; exact ⟨hxK, fun y hy => by rw [hx1]; exact (ht_bounds y hy).2⟩
  have hq_le2 : q ≤ 2 := by
    have hthm := (theorem_1_2_proof hPoly hKne hNoTri t ht_ncard).2.1
    rw [hmaxC] at hthm; dsimp only [q, p, k, d] at *; omega
  have hq_pos : 1 ≤ q := by dsimp only [q, p, k]; omega
  have hq_12 : q = 1 ∨ q = 2 := by omega
  -- Construct zQ : (E ⧸ W) →ₗ[ℝ] ℝ with zQ (π x) = (1 - b)⁻¹ * (1 - t x)!
  have hW_ker_t : W ≤ LinearMap.ker t.linear := fun v hv =>
    LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ hx => hx.2) v hv)
  let zQ : (E ⧸ W) →ₗ[ℝ] ℝ :=
    W.liftQ ((-(1 - b)⁻¹) • t.linear) (fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.mem_ker.mp (hW_ker_t hv), smul_zero])
  have hzQ_comp : ∀ x : E, zQ (π x) = (1 - b)⁻¹ * (1 - t x) := fun x => by
    have h1 := t.linearMap_vsub x p₀; simp only [vsub_eq_sub, hp₀.2] at h1
    change (-(1 - b)⁻¹) * t.linear (x - p₀) = (1 - b)⁻¹ * (1 - t x)
    rw [h1]; ring
  -- Compute affineDim P = q + 1 and affineDim (π '' B) = q and affineDim R = q!
  have hP_poly : IsPolytope P := ⟨V.image π, by
    change π '' K = _
    let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
      { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
    have hπf : (πAff : E → E ⧸ W) = π := rfl
    rw [← hπf, hK_eq, Finset.coe_image, ← AffineMap.image_convexHull]⟩
  have h0P : (0 : E ⧸ W) ∈ P := ⟨p₀, hp₀.1, by simp [π]⟩
  have hvecP : vectorSpan ℝ P = Submodule.map W.mkQ (vectorSpan ℝ K) := by
    let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
      { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
    change vectorSpan ℝ (πAff '' K) = _
    exact vectorSpan_image_affineMap πAff K
  have hP_dim : affineDim P = q + 1 := by
    let fK := W.mkQ.domRestrict (vectorSpan ℝ K)
    have hker : LinearMap.ker fK = Submodule.map (Submodule.inclusion (vectorSpan_mono ℝ hC_exp.1)) ⊤ := by
      ext ⟨v, hvK⟩; simp only [LinearMap.mem_ker, fK, LinearMap.domRestrict_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map, Submodule.mem_top,
        true_and, Submodule.coe_inclusion]
      exact ⟨fun hvW => ⟨⟨v, hvW⟩, rfl⟩, fun ⟨⟨u, huW⟩, hEq⟩ => by
        have : u = v := congrArg Subtype.val hEq; exact this ▸ huW⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker fK) = k := by
      rw [hker, ← LinearMap.range_eq_map]
      have hinj : Function.Injective (Submodule.inclusion (vectorSpan_mono ℝ hC_exp.1)) :=
        Submodule.inclusion_injective _
      exact LinearMap.finrank_range_of_inj hinj
    have hrange_eq : LinearMap.range fK = vectorSpan ℝ P := by
      rw [hvecP]; ext y; simp [fK]
    have hrn := LinearMap.finrank_range_add_finrank_ker fK
    rw [hrange_eq, hker_dim] at hrn
    have hP_d : affineDim P + k = d := hrn
    dsimp only [q, p] at hk_lt_p ⊢; omega
  -- Note W ≤ vectorSpan ℝ B (since t.linear = 0 on W, and vectorSpan ℝ B = ker t.linear ∩ vectorSpan ℝ K)!
  have hW_le_B : W ≤ vectorSpan ℝ B := by
    have hBt_ker : vectorSpan ℝ B ≤ Submodule.map (vectorSpan ℝ K).subtype (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) := by
      intro v hv
      exact Submodule.mem_map.mpr ⟨⟨v, vectorSpan_mono ℝ hB.1 hv⟩,
        LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := B) (φ := t) (c := 0) (fun _ h => h.2) v hv), rfl⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) = p := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (t.linear.domRestrict (vectorSpan ℝ K))
      have hrg : Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) = 1 := by
        have hne : LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K)) ≠ ⊥ := fun hbot => by
          obtain ⟨xB, hxB⟩ := hB.2.1
          have hmem : t.linear (p₀ - xB) ∈ LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K)) :=
            ⟨⟨p₀ - xB, vsub_mem_vectorSpan ℝ hp₀.1 (hB.1 hxB)⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have h1 := t.linearMap_vsub p₀ xB; simp only [vsub_eq_sub, hp₀.2, hxB.2] at h1; linarith
        have hle1 : Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) ≤ 1 :=
          le_trans (Submodule.finrank_le _) (by rw [Module.finrank_self])
        have hpos : 0 < Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
        omega
      rw [hrg] at hrn
      have hKfin : Module.finrank ℝ (vectorSpan ℝ K) = d := rfl
      rw [hKfin] at hrn; dsimp only [p, d] at *; omega
    have hB_eq_ker : vectorSpan ℝ B =
        Submodule.map (vectorSpan ℝ K).subtype (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) := by
      refine Submodule.eq_of_le_of_finrank_eq hBt_ker ?_
      rw [Submodule.finrank_map_subtype_eq, hker_dim]; exact hB_dim
    intro v hvW
    rw [hB_eq_ker]
    exact Submodule.mem_map.mpr ⟨⟨v, vectorSpan_mono ℝ hC_exp.1 hvW⟩,
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hW_ker_t hvW)), rfl⟩
  let PH : Set (E ⧸ W) := {y ∈ P | zQ y = H}
  have hPH_eq : PH = π '' B := by
    ext y; constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hyH⟩
      rw [hzQ_comp] at hyH
      have hx0 : t x = 0 := by
        have := mul_left_cancel₀ (inv_ne_zero (ne_of_gt h1b_pos)) (by dsimp only [H] at hyH; linarith : (1 - b)⁻¹ * (1 - t x) = (1 - b)⁻¹ * 1)
        linarith
      exact ⟨x, ⟨hxK, hx0⟩, rfl⟩
    · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩
      exact ⟨⟨x, hxK, rfl⟩, by rw [hzQ_comp, hx0]; simp [H]⟩
  have hPH_dim : affineDim PH = q := by
    rw [hPH_eq]
    have hvecPH : vectorSpan ℝ (π '' B) = Submodule.map W.mkQ (vectorSpan ℝ B) := by
      let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
        { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
      change vectorSpan ℝ (πAff '' B) = _
      exact vectorSpan_image_affineMap πAff B
    let fB := W.mkQ.domRestrict (vectorSpan ℝ B)
    have hker : LinearMap.ker fB = Submodule.map (Submodule.inclusion hW_le_B) ⊤ := by
      ext ⟨v, hvB⟩; simp only [LinearMap.mem_ker, fB, LinearMap.domRestrict_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map, Submodule.mem_top,
        true_and, Submodule.coe_inclusion]
      exact ⟨fun hvW => ⟨⟨v, hvW⟩, rfl⟩, fun ⟨⟨u, huW⟩, hEq⟩ => by have : u = v := congrArg Subtype.val hEq; exact this ▸ huW⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker fB) = k := by
      rw [hker, ← LinearMap.range_eq_map]
      have hinj : Function.Injective (Submodule.inclusion hW_le_B) := Submodule.inclusion_injective _
      exact LinearMap.finrank_range_of_inj hinj
    have hrn := LinearMap.finrank_range_add_finrank_ker fB
    have hrg : LinearMap.range fB = vectorSpan ℝ (π '' B) := by rw [hvecPH]; ext y; simp [fB]
    rw [hrg, hker_dim] at hrn
    dsimp only [affineDim, q, p] at hrn hB_dim ⊢; omega
  have hH_gt1 : 1 < H := by
    dsimp only [H]; exact (one_lt_inv₀ h1b_pos).mpr (by linarith)
  have hHP : ∃ y ∈ P, zQ y = H := by
    obtain ⟨xB, hxB⟩ := hB.2.1
    exact ⟨π xB, ⟨xB, hB.1 hxB, rfl⟩, by rw [hzQ_comp, hxB.2]; simp [H]⟩
  -- For any Z ∈ (0, H], P_Z := {y ∈ P | zQ y = Z} satisfies (Z/H) • PH ⊆ P_Z and affineDim P_Z = q!
  have hPZ_dim : ∀ Z : ℝ, 0 < Z → Z ≤ H → affineDim {y ∈ P | zQ y = Z} = q := fun Z hZ0 hZH => by
    let PZ : Set (E ⧸ W) := {y ∈ P | zQ y = Z}
    have hsub : (fun y : E ⧸ W => (Z / H) • y) '' PH ⊆ PZ := by
      rintro _ ⟨y, ⟨hyP, hyH⟩, rfl⟩
      have h01 : 0 ≤ Z / H ∧ Z / H ≤ 1 := ⟨div_nonneg (le_of_lt hZ0) (by linarith), (div_le_one (by linarith)).mpr hZH⟩
      have hmemP : (Z / H) • y ∈ P := by
        have hconv := hP_poly.convex h0P hyP (sub_nonneg.mpr h01.2) h01.1 (by ring)
        simpa using hconv
      exact ⟨hmemP, by rw [map_smul, hyH, smul_eq_mul, div_mul_cancel₀ _ (by linarith)]⟩
    have hge : q ≤ affineDim PZ := by
      have hinj : Function.Injective (fun y : E ⧸ W => (Z / H) • y) := fun u₁ u₂ h =>
        smul_right_injective (E ⧸ W) (ne_of_gt (div_pos hZ0 (by linarith))) h
      let S_aff : (E ⧸ W) →ᵃ[ℝ] (E ⧸ W) := ((Z / H) • LinearMap.id).toAffineMap
      have hdim_img : affineDim (S_aff '' PH) = affineDim PH := affineDim_image_of_injOn S_aff hinj.injOn
      rw [hPH_dim] at hdim_img
      rw [← hdim_img]; exact Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
    have hle : affineDim PZ ≤ q := by
      have hsub_P : vectorSpan ℝ PZ ≤ vectorSpan ℝ P := vectorSpan_mono ℝ (fun _ h => h.1)
      have hne_top : vectorSpan ℝ PZ ≠ vectorSpan ℝ P := fun hEq => by
        rcases hHP with ⟨yH, hyHP, hyHZ⟩
        have hmem : yH - 0 ∈ vectorSpan ℝ PZ := hEq.symm ▸ vsub_mem_vectorSpan ℝ hyHP h0P
        have h0 := affineMap_linear_eq_zero_of_const_on (F := PZ) (φ := zQ.toAffineMap) (c := Z) (fun _ h => h.2) (yH - 0) hmem
        simp only [LinearMap.toAffineMap_linear, sub_zero, hyHZ] at h0; linarith
      have hlt : affineDim PZ < affineDim P := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hsub_P hne_top)
      rw [hP_dim] at hlt; omega
    exact le_antisymm hle hge
  let R : Set (E ⧸ W) := {y ∈ P | zQ y = 1}
  have hR_dim : affineDim R = q := hPZ_dim 1 zero_lt_one (le_of_lt hH_gt1)
  have hR_poly : IsPolytope R := by
    -- R = P ∩ {zQ = 1} is a compact convex slice of a polytope: wait, let's get IsPolytope R via vertices of P!
    -- Even simpler: every point in R is a convex combination of (vertices of P with zQ = 1) and (segment crossings of edges with zQ < 1 and zQ > 1)!
    -- Wait: we only need IsConvexBody R (and IsPolytope R when q = 2 for lemma_2_1)!
    -- Let's prove IsPolytope R directly: every point in P = conv VP with zQ = 1 is a convex combination of {v ∈ VP | zQ v = 1} ∪ {cross(u, v) | zQ u < 1 < zQ v}!
    obtain ⟨VP, hVP⟩ := hP_poly
    let S1 : Finset (E ⧸ W) := VP.filter fun v => zQ v = 1
    let crossPairs : Finset ((E ⧸ W) × (E ⧸ W)) := (VP ×ˢ VP).filter fun uv => zQ uv.1 < 1 ∧ 1 < zQ uv.2
    let crossPt : (E ⧸ W) × (E ⧸ W) → (E ⧸ W) := fun uv =>
      let lam := (1 - zQ uv.1) / (zQ uv.2 - zQ uv.1)
      (1 - lam) • uv.1 + lam • uv.2
    let SR : Finset (E ⧸ W) := S1 ∪ crossPairs.image crossPt
    refine ⟨SR, ?_⟩
    apply Set.Subset.antisymm
    · intro x ⟨hxP, hxz⟩
      rw [hVP, convexHull_eq] at hxP
      rcases hxP with ⟨ι, s, w, u, hw0, hw1, huVP, rfl⟩
      let sL := s.filter fun i => zQ (u i) < 1
      let sE := s.filter fun i => zQ (u i) = 1
      let sG := s.filter fun i => 1 < zQ (u i)
      let WL := ∑ i ∈ sL, w i * (1 - zQ (u i))
      let WG := ∑ j ∈ sG, w j * (zQ (u j) - 1)
      have hz_sum : ∑ i ∈ s, w i * zQ (u i) = 1 := by
        have h1 := congrArg zQ (Finset.centerMass_eq_of_sum_1 s u hw1)
        rw [map_sum] at h1
        have h2 : ∑ i ∈ s, zQ (w i • u i) = ∑ i ∈ s, w i * zQ (u i) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        rw [← h2, ← h1, hxz]
      have hW_eq : WL = WG := by
        have h0 : ∑ i ∈ s, w i * (zQ (u i) - 1) = 0 := by
          have : ∑ i ∈ s, w i * (zQ (u i) - 1) = (∑ i ∈ s, w i * zQ (u i)) - (∑ i ∈ s, w i) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hz_sum, hw1, sub_self]
        have hpart : s = sL ∪ (sE ∪ sG) := by
          ext i; simp only [sL, sE, sG, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi; rcases lt_trichotomy (zQ (u i)) 1 with h | h | h
            · exact Or.inl ⟨hi, h⟩
            · exact Or.inr (Or.inl ⟨hi, h⟩)
            · exact Or.inr (Or.inr ⟨hi, h⟩)
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        have hd1 : Disjoint sL (sE ∪ sG) := Finset.disjoint_left.mpr fun i h1 h2 => by
          have hl := (Finset.mem_filter.mp h1).2
          rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h).2]
        have hd2 : Disjoint sE sG := Finset.disjoint_left.mpr fun i h1 h2 => by
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2] at h0
        have hE0 : ∑ i ∈ sE, w i * (zQ (u i) - 1) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero]
        have hLneg : ∑ i ∈ sL, w i * (zQ (u i) - 1) = -WL := by
          dsimp only [WL]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hE0, zero_add, hLneg] at h0; dsimp only [WG]; linarith
      by_cases hWL0 : WL = 0
      · have hWG0 : WG = 0 := hW_eq ▸ hWL0
        have hwL0 : ∀ i ∈ sL, w i = 0 := fun i hi => by
          have hle := Finset.single_le_sum (fun k hk => mul_nonneg (hw0 k (Finset.mem_filter.mp hk).1)
            (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hk).2))) hi
          have hpos : 0 < 1 - zQ (u i) := sub_pos.mpr (Finset.mem_filter.mp hi).2
          have h0' : w i * (1 - zQ (u i)) = 0 := le_antisymm (by linarith) (mul_nonneg (hw0 i (Finset.mem_filter.mp hi).1) (le_of_lt hpos))
          exact (mul_eq_zero.mp h0').resolve_right (ne_of_gt hpos)
        have hwG0 : ∀ j ∈ sG, w j = 0 := fun j hj => by
          have hle := Finset.single_le_sum (fun k hk => mul_nonneg (hw0 k (Finset.mem_filter.mp hk).1)
            (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hk).2))) hj
          have hpos : 0 < zQ (u j) - 1 := sub_pos.mpr (Finset.mem_filter.mp hj).2
          have h0' : w j * (zQ (u j) - 1) = 0 := le_antisymm (by linarith) (mul_nonneg (hw0 j (Finset.mem_filter.mp hj).1) (le_of_lt hpos))
          exact (mul_eq_zero.mp h0').resolve_right (ne_of_gt hpos)
        have hsumE : ∑ i ∈ sE, w i = 1 := by
          have hpart : s = sL ∪ (sE ∪ sG) := by
            ext i; simp only [sL, sE, sG, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hi => by rcases lt_trichotomy (zQ (u i)) 1 with h | h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr (Or.inl ⟨hi, h⟩); exact Or.inr (Or.inr ⟨hi, h⟩)],
              fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
          have hd1 : Disjoint sL (sE ∪ sG) := Finset.disjoint_left.mpr fun i h1 h2 => by
            rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h).2]
          have hd2 : Disjoint sE sG := Finset.disjoint_left.mpr fun i h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2,
            Finset.sum_eq_zero hwL0, Finset.sum_eq_zero hwG0, zero_add, add_zero] at hw1
          exact hw1
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        have hcmE : ∑ i ∈ s, w i • u i = ∑ i ∈ sE, w i • u i := by
          have hpart : s = sL ∪ (sE ∪ sG) := by
            ext i; simp only [sL, sE, sG, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hi => by rcases lt_trichotomy (zQ (u i)) 1 with h | h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr (Or.inl ⟨hi, h⟩); exact Or.inr (Or.inr ⟨hi, h⟩)],
              fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
          have hd1 : Disjoint sL (sE ∪ sG) := Finset.disjoint_left.mpr fun i h1 h2 => by
            rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h).2]
          have hd2 : Disjoint sE sG := Finset.disjoint_left.mpr fun i h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          have h1 : ∑ i ∈ sL, w i • u i = 0 := Finset.sum_eq_zero (fun i hi => by rw [hwL0 i hi, zero_smul])
          have h2 : ∑ j ∈ sG, w j • u j = 0 := Finset.sum_eq_zero (fun j hj => by rw [hwG0 j hj, zero_smul])
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, h1, h2, zero_add, add_zero]
        rw [hcmE, convexHull_eq]
        refine ⟨ι, sE, w, u, fun i hi => hw0 i (Finset.mem_filter.mp hi).1, hsumE,
          fun i hi => Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_coe.mp (huVP i (Finset.mem_filter.mp hi).1), (Finset.mem_filter.mp hi).2⟩)),
          by rw [Finset.centerMass_eq_of_sum_1 _ _ hsumE]⟩
      · have hWL_pos : 0 < WL := lt_of_le_of_ne
          (Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i (Finset.mem_filter.mp hi).1)
            (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hi).2))) (Ne.symm hWL0)
        -- Express x as convex combination of sE and pairs (i, j) ∈ sL ×ˢ sG with weight w_i w_j (z_j - z_i) / WL!
        let idx := Sum ι (ι × ι)
        let tIdx : Finset idx := sE.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (sL ×ˢ sG).map ⟨Sum.inr, Sum.inr_injective⟩
        let cIdx : idx → ℝ := fun
          | Sum.inl i => w i
          | Sum.inr (i, j) => w i * w j * (zQ (u j) - zQ (u i)) / WL
        let pIdx : idx → E ⧸ W := fun
          | Sum.inl i => u i
          | Sum.inr (i, j) => crossPt (u i, u j)
        have hdisj : Disjoint (sE.map ⟨Sum.inl, Sum.inl_injective⟩) ((sL ×ˢ sG).map ⟨Sum.inr, Sum.inr_injective⟩) :=
          Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
        have hsum_c : ∑ z ∈ tIdx, cIdx z = 1 := by
          rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
          dsimp only [Function.Embedding.coeFn_mk, cIdx]
          have hpair : ∑ p ∈ sL ×ˢ sG, w p.1 * w p.2 * (zQ (u p.2) - zQ (u p.1)) / WL =
              ∑ i ∈ sL, w i + ∑ j ∈ sG, w j := by
            rw [Finset.sum_product]
            have h1 : ∀ i ∈ sL, ∑ j ∈ sG, w i * w j * (zQ (u j) - zQ (u i)) / WL =
                w i * (WG / WL) + w i * (1 - zQ (u i)) * (∑ j ∈ sG, w j) / WL := fun i _ => by
              have hsplit : ∀ j ∈ sG, w i * w j * (zQ (u j) - zQ (u i)) / WL =
                  (w i / WL) * (w j * (zQ (u j) - 1)) + (w i * (1 - zQ (u i)) / WL) * w j := fun j _ => by ring
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              dsimp only [WG]; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
            have h2 : ∑ i ∈ sL, w i * (1 - zQ (u i)) * (∑ j ∈ sG, w j) / WL =
                (WL / WL) * ∑ j ∈ sG, w j := by
              have h3 : ∀ i ∈ sL, w i * (1 - zQ (u i)) * (∑ j ∈ sG, w j) / WL =
                  (w i * (1 - zQ (u i))) * ((∑ j ∈ sG, w j) / WL) := fun i _ => by ring
              rw [Finset.sum_congr rfl h3, ← Finset.sum_mul]; dsimp only [WL]; ring
            rw [h2, ← hW_eq, div_self (ne_of_gt hWL_pos), mul_one, one_mul]
          rw [hpair]
          have hpart : s = sL ∪ (sE ∪ sG) := by
            ext i; simp only [sL, sE, sG, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hi => by rcases lt_trichotomy (zQ (u i)) 1 with h | h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr (Or.inl ⟨hi, h⟩); exact Or.inr (Or.inr ⟨hi, h⟩)],
              fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
          have hd1 : Disjoint sL (sE ∪ sG) := Finset.disjoint_left.mpr fun i h1 h2 => by
            rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h).2]
          have hd2 : Disjoint sE sG := Finset.disjoint_left.mpr fun i h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2] at hw1; linarith
        have hsum_p : ∑ z ∈ tIdx, cIdx z • pIdx z = s.centerMass w u := by
          rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, Finset.centerMass_eq_of_sum_1 _ _ hw1]
          dsimp only [Function.Embedding.coeFn_mk, cIdx, pIdx]
          have hpair : ∑ p ∈ sL ×ˢ sG, (w p.1 * w p.2 * (zQ (u p.2) - zQ (u p.1)) / WL) • crossPt (u p.1, u p.2) =
              ∑ i ∈ sL, w i • u i + ∑ j ∈ sG, w j • u j := by
            rw [Finset.sum_product]
            have hterm : ∀ i ∈ sL, ∀ j ∈ sG,
                (w i * w j * (zQ (u j) - zQ (u i)) / WL) • crossPt (u i, u j) =
                (w i * (w j * (zQ (u j) - 1)) / WL) • u i + (w i * (1 - zQ (u i)) * w j / WL) • u j := fun i hi j hj => by
              have hdiff : zQ (u j) - zQ (u i) ≠ 0 := by linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
              dsimp only [crossPt]
              rw [smul_add, smul_smul, smul_smul]
              congr 1 <;> [congr 1; congr 1] <;> field_simp [hdiff, ne_of_gt hWL_pos] <;> ring
            have h1 : ∀ i ∈ sL, ∑ j ∈ sG, (w i * w j * (zQ (u j) - zQ (u i)) / WL) • crossPt (u i, u j) =
                ((WG / WL) * w i) • u i + (w i * (1 - zQ (u i)) / WL) • ∑ j ∈ sG, w j • u j := fun i hi => by
              rw [Finset.sum_congr rfl (fun j hj => hterm i hi j hj), Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_smul]; congr 1
                have : ∀ j ∈ sG, w i * (w j * (zQ (u j) - 1)) / WL = (w i / WL) * (w j * (zQ (u j) - 1)) := fun j _ => by ring
                rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; dsimp only [WG]; ring
              · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_smul]
            have h2 : ∑ i ∈ sL, w i * (1 - zQ (u i)) / WL = 1 := by
              rw [← Finset.sum_div]; exact div_self (ne_of_gt hWL_pos)
            rw [h2, one_smul, ← hW_eq, div_self (ne_of_gt hWL_pos)]
            congr 1; refine Finset.sum_congr rfl fun i _ => by rw [one_mul]
          rw [hpair]
          have hpart : s = sL ∪ (sE ∪ sG) := by
            ext i; simp only [sL, sE, sG, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hi => by rcases lt_trichotomy (zQ (u i)) 1 with h | h | h <;> [exact Or.inl ⟨hi, h⟩; exact Or.inr (Or.inl ⟨hi, h⟩); exact Or.inr (Or.inr ⟨hi, h⟩)],
              fun h => by rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi⟩
          have hd1 : Disjoint sL (sE ∪ sG) := Finset.disjoint_left.mpr fun i h1 h2 => by
            rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h).2]
          have hd2 : Disjoint sE sG := Finset.disjoint_left.mpr fun i h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]; abel
        rw [convexHull_eq]
        refine ⟨idx, tIdx, cIdx, pIdx, fun z hz => ?_, hsum_c, fun z hz => ?_, by rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_c]; exact hsum_p⟩
        · rcases Finset.mem_union.mp hz with h | h
          · rcases Finset.mem_map.mp h with ⟨i, hi, rfl⟩; exact hw0 i (Finset.mem_filter.mp hi).1
          · rcases Finset.mem_map.mp h with ⟨⟨i, j⟩, hij, rfl⟩
            have hi := Finset.mem_filter.mp (Finset.mem_product.mp hij).1
            have hj := Finset.mem_filter.mp (Finset.mem_product.mp hij).2
            exact div_nonneg (mul_nonneg (mul_nonneg (hw0 i hi.1) (hw0 j hj.1)) (by linarith [hi.2, hj.2])) (le_of_lt hWL_pos)
        · rcases Finset.mem_union.mp hz with h | h
          · rcases Finset.mem_map.mp h with ⟨i, hi, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_coe.mp (huVP i (Finset.mem_filter.mp hi).1), (Finset.mem_filter.mp hi).2⟩))
          · rcases Finset.mem_map.mp h with ⟨⟨i, j⟩, hij, rfl⟩
            have hi := Finset.mem_filter.mp (Finset.mem_product.mp hij).1
            have hj := Finset.mem_filter.mp (Finset.mem_product.mp hij).2
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(u i, u j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_coe.mp (huVP i hi.1), Finset.mem_coe.mp (huVP j hj.1)⟩, hi.2, hj.2⟩, rfl⟩))
    · have hR_conv : Convex ℝ R := by
        intro x hx y hy r s hr hs hrs
        refine ⟨(hVP.symm ▸ convex_convexHull ℝ (VP : Set (E ⧸ W))) hx.1 hy.1 hr hs hrs, ?_⟩
        change zQ (r • x + s • y) = 1
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]; linarith
      refine convexHull_min ?_ hR_conv
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact ⟨hVP ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp h).1), (Finset.mem_filter.mp h).2⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, huv, rfl⟩
        have h1 := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
        have h2 := (Finset.mem_filter.mp huv).2
        have hdiff : 0 < zQ v - zQ u := by linarith [h2.1, h2.2]
        let lam := (1 - zQ u) / (zQ v - zQ u)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith [h2.1]) (le_of_lt hdiff)
        have hlam1 : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith [h2.2])
        refine ⟨hVP ▸ (convex_convexHull ℝ (VP : Set (E ⧸ W))) (subset_convexHull ℝ _ (Finset.mem_coe.mpr h1.1))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr h1.2)) (sub_nonneg.mpr hlam1) hlam0 (by ring), ?_⟩
        dsimp only [crossPt]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hne : zQ v - zQ u ≠ 0 := ne_of_gt hdiff
        field_simp [hne]; ring
  -- Key lifting exclusion: P cannot be illuminated on {0} ∪ π '' (b-layer) by ≤ 2^q lights containing a horizontal light!
  let Vb : Finset E := V.filter fun v => t v = b
  let Va : Finset E := V.filter fun v => t v = a
  let VC : Finset E := V.filter fun v => t v = 1
  have hno_2q_with_horiz : ∀ (WQ_P : Finset (E ⧸ W)), WQ_P.card ≤ 2 ^ q →
      (∀ w ∈ WQ_P, w ∈ vectorSpan ℝ P) →
      (∃ w₀ ∈ WQ_P, zQ w₀ = 0) →
      (∃ w ∈ WQ_P, IlluminatesBy P w 0) →
      (∀ v ∈ Vb, ∃ w ∈ WQ_P, IlluminatesBy P w (π v)) →
      False := by
    intro WQ_P hWQ_card hWQ_vec ⟨w₀, hw₀_mem, hw₀_z0⟩ h0_ill hVb_ill
    -- Lift each w ∈ WQ_P to a vector in vectorSpan ℝ K (with w₀ lifted into vectorSpan ℝ B)!
    have hlift_ex : ∀ w ∈ WQ_P, ∃ u ∈ vectorSpan ℝ K, W.mkQ u = w := fun w hw => by
      have hwP := hWQ_vec w hw; rw [hvecP] at hwP
      rcases Submodule.mem_map.mp hwP with ⟨u, huK, huEq⟩
      exact ⟨u, huK, huEq⟩
    choose liftOf hliftK hliftQ using hlift_ex
    let W_Q : Finset E := WQ_P.attach.image fun w => liftOf w.1 w.2
    have hWQ_K : ∀ u ∈ W_Q, u ∈ vectorSpan ℝ K := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩; exact hliftK w.1 w.2
    -- Relative cover V_C ⊆ W of C with V_C.card ≤ 2^k!
    have hVC_ex : ∃ V_C : Finset E, V_C.card ≤ 2 ^ k ∧ (∀ v ∈ V_C, v ∈ W) ∧
        ((1 ≤ k ∧ Illuminates C (V_C : Set E)) ∨ (k = 0 ∧ (0 : E) ∈ V_C)) := by
      by_cases hk0 : k = 0
      · exact ⟨{0}, by simp [hk0], fun v hv => by rw [Finset.mem_singleton.mp hv]; exact W.zero_mem,
          Or.inr ⟨hk0, Finset.mem_singleton_self 0⟩⟩
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hC_ih := (hIH C hC_exp hC_neK hk1).1
        obtain ⟨V_C0, hVC0_card, hVC0_ill⟩ := exists_finset_illuminates_of_illuminationNumber (hC_poly.isConvexBody hC_exp.2.1) hk1
        let V_C := V_C0.filter fun v => v ∈ W
        refine ⟨V_C, le_trans (Finset.card_filter_le _ _) (le_trans (le_of_eq hVC0_card) hC_ih),
          fun v hv => (Finset.mem_filter.mp hv).2, Or.inl ⟨hk1, fun x hxC => ?_⟩⟩
        obtain ⟨v, hv, ⟨s, hs, hmem⟩⟩ := hVC0_ill x hxC
        have hx_in_C : x ∈ C := (intrinsicFrontier_eq_sdiff (hC_poly.isClosed) ▸ hxC).1
        have hvW : v ∈ W := by
          have hsv : s • v ∈ W := by
            have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem) hx_in_C
            simpa [vsub_eq_sub] using this
          have := W.smul_mem s⁻¹ hsv
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at this
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hv, hvW⟩), ⟨s, hs, hmem⟩⟩
    obtain ⟨V_C, hVC_card, hVC_W, hVC_ill⟩ := hVC_ex
    -- Apply lift_quotient_lights on Y = VC ∪ Vb!
    let Y : Finset E := VC ∪ Vb
    have hY_K : (Y : Set E) ⊆ K := fun y hy => by
      have hvV : y ∈ V := by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h | h <;> exact (Finset.mem_filter.mp h).1
      exact (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr hvV).1
    have hY_trans : ∀ y ∈ Y, ∃ u ∈ C, ∀ f : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, f z ≤ f y) → ∀ z ∈ C, f z ≤ f u := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyC | hyb
      · have hyC' : y ∈ C := ⟨hY_K (Finset.mem_coe.mpr hy), (Finset.mem_filter.mp hyC).2⟩
        exact ⟨y, hyC', fun f hf z hz => hf z hz.1⟩
      · have hyV : IsVertex K y := show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hyb).1
        have hty : t y = b := (Finset.mem_filter.mp hyb).2
        let s : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - t
        have hs_eval : ∀ x : E, s x = 1 - t x := fun x => rfl
        have hs0 : ∀ z ∈ K, 0 ≤ s z := fun z hz => sub_nonneg.mpr (ht_bounds z hz).2
        have hminC : minFace K s = C := by
          ext z; simp only [minFace, Set.mem_setOf_eq, C, hs_eval]
          constructor
          · rintro ⟨hzK, hmin⟩
            have h1 := hmin p₀ hp₀.1; rw [hp₀.2] at h1
            exact ⟨hzK, le_antisymm (ht_bounds z hzK).2 (by linarith)⟩
          · rintro ⟨hzK, hz1⟩; exact ⟨hzK, fun w hw => by rw [hz1]; linarith [(ht_bounds w hw).2]⟩
        obtain ⟨xB, hxB⟩ := hB.2.1
        obtain ⟨u, huM, hu_tr⟩ := first_layer_max_transfer hPoly (by omega) hNoTri s hs0
          (fun z hz => by rw [hminC] at hz; rw [hs_eval, hz.2, sub_self]) hyV (by rw [hs_eval, hty]; linarith)
          ⟨xB, hB.1 hxB, by rw [hs_eval, hs_eval, hty, hxB.2]; linarith⟩
          (fun w hw hsw => by
            change 0 < 1 - t w at hsw; change 1 - t y ≤ 1 - t w
            rcases hvals w hw with h | h | h | h <;> rw [h] at hsw ⊢ <;> linarith)
        rw [hminC] at huM hu_tr
        exact ⟨u, huM, hu_tr⟩
    have hY_quot : ∀ y ∈ Y, ∃ u ∈ W_Q, IlluminatesBy P (W.mkQ u) (π y) := fun y hy => by
      rcases Finset.mem_union.mp hy with hyC | hyb
      · rcases h0_ill with ⟨w, hw, hw_ill⟩
        have hπy : π y = 0 := by
          have hyC' : y ∈ C := ⟨hY_K (Finset.mem_coe.mpr hy), (Finset.mem_filter.mp hyC).2⟩
          exact (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hyC' hp₀)
        refine ⟨liftOf w hw, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rw [hliftQ w hw, hπy]; exact hw_ill
      · rcases hVb_ill y hyb with ⟨w, hw, hw_ill⟩
        exact ⟨liftOf w hw, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩,
          (hliftQ w hw).symm ▸ hw_ill⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := lift_quotient_lights hPoly (by omega) hC_exp hp₀ hVC_W hVC_ill hWQ_K hY_K hY_trans hY_quot
    -- Fix ε = ε₀ > 0! Let L_all := {v + ε₀ • u | v ∈ V_C, u ∈ W_Q}; cardinality ≤ 2^k * 2^q = 2^p!
    let pairDir : E × E → E := fun vu => vu.1 + ε₀ • vu.2
    have hVC_ne : V_C.Nonempty := by
      rcases hVC_ill with ⟨hk1, hCill⟩ | ⟨_, h0⟩
      · obtain ⟨x, hx⟩ := (hC_poly.isConvexBody hC_exp.2.1).intrinsicFrontier_nonempty hk1
        obtain ⟨v, hv, _⟩ := hCill x hx; exact ⟨v, Finset.mem_coe.mp hv⟩
      · exact ⟨0, h0⟩
    have hB_first : ∀ (V_B : Finset E), Illuminates B (V_B : Set E) →
        ∀ x ∈ Va, ∃ v ∈ V_B, IlluminatesBy K v x := fun V_B hVB x hx => by
      have hxV : IsVertex K x := show x ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
      have htx : t x = a := (Finset.mem_filter.mp hx).2
      have hminB : minFace K t = B := by
        ext z; simp only [minFace, Set.mem_setOf_eq, B]
        constructor
        · rintro ⟨hzK, hmin⟩
          obtain ⟨xB, hxB⟩ := hB.2.1
          have := hmin xB (hB.1 hxB); rw [hxB.2] at this
          exact ⟨hzK, le_antisymm this (ht_bounds z hzK).1⟩
        · rintro ⟨hzK, hz0⟩; exact ⟨hzK, fun w hw => hz0.symm ▸ (ht_bounds w hw).1⟩
      obtain ⟨u, huB, _, hu_ill⟩ := first_layer_transfer_of_no_triangle hPoly (by omega) hNoTri t
        (fun z hz => (ht_bounds z hz).1) (fun z hz => by rw [hminB] at hz; exact hz.2)
        (hminB.symm ▸ hB) hxV (by linarith) ⟨p₀, hp₀.1, by rw [hp₀.2]; linarith⟩
        (fun w hw htw => by rcases hvals w hw with h | h | h | h <;> rw [h] at htw ⊢ <;> linarith)
      rw [hminB] at huB hu_ill
      have hu_fr : u ∈ intrinsicFrontier ℝ B := by
        have hBbody := hB_poly.isConvexBody hB.2.1
        have hBpos : 1 ≤ affineDim B := by dsimp only [p, d] at hB_dim; omega
        exact (intrinsicFrontier_eq_sdiff hBbody.isClosed).symm ▸ ⟨huB.1, fun hu_int => by
          obtain ⟨x₁, hx₁⟩ := hBbody.intrinsicFrontier_nonempty hBpos
          have hx₁B : x₁ ∈ B := (intrinsicFrontier_eq_sdiff hBbody.isClosed ▸ hx₁).1
          have hne : x₁ ≠ u := fun h => by rw [h] at hx₁; exact (intrinsicFrontier_eq_sdiff hBbody.isClosed ▸ hx₁).2 hu_int
          -- Since u ∈ intrinsicInterior ℝ B, extending segment from x₁ past u stays in B!
          obtain ⟨δ, hδ_pos, hδ_mem⟩ := fl_exists_pos_add_smul_int hBbody.1 hu_int
            (vsub_mem_vectorSpan ℝ huB.1 hx₁B)
          have hmem2 : u + δ • (u - x₁) ∈ B := intrinsicInterior_subset (hδ_mem δ hδ_pos le_rfl)
          have hseg : u ∈ openSegment ℝ x₁ (u + δ • (u - x₁)) :=
            ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
              by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
                have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
                calc (δ / (1 + δ)) • x₁ + (1 / (1 + δ)) • (u + δ • (u - x₁))
                    = (1 / (1 + δ) + δ / (1 + δ)) • u + (δ / (1 + δ) - δ / (1 + δ)) • x₁ := by
                        rw [smul_add, smul_smul, smul_sub]; module
                  _ = u := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self (by linarith : (1 : ℝ) + δ ≠ 0), one_smul]⟩
          exact hne (huB.2 hx₁B hmem2 hseg)⟩
      obtain ⟨v, hv, hv_ill⟩ := hVB u hu_fr
      exact ⟨v, Finset.mem_coe.mp hv, hu_ill v hv_ill⟩
    -- Split into B not parallelotope vs B parallelotope!
    have hB_ih := hIH B hB_exp hB_neK (by dsimp only [p, d] at hB_dim; omega)
    by_cases hBpar : IsParallelotope B
    · -- B IS a parallelotope! Pick ONE lifted horizontal light u₀ = v₀ + ε₀ • (liftOf w₀)!
      obtain ⟨v₀, hv₀C⟩ := hVC_ne
      let u₀_lift : E := liftOf w₀ hw₀_mem
      let u₀ : E := v₀ + ε₀ • u₀_lift
      have hu₀_B : u₀ ∈ vectorSpan ℝ B := by
        have hv₀B : v₀ ∈ vectorSpan ℝ B := hW_le_B (hVC_W v₀ hv₀C)
        have hu₀_t0 : t.linear u₀_lift = 0 := by
          have h1 := congrArg zQ (hliftQ w₀ hw₀_mem)
          rw [hw₀_z0] at h1
          have h2 : zQ (W.mkQ u₀_lift) = -(1 - b)⁻¹ * t.linear u₀_lift := rfl
          rw [h2] at h1
          have hne : -(1 - b)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (ne_of_gt h1b_pos))
          exact (mul_eq_zero.mp h1).resolve_left hne
        -- u₀_lift ∈ ker t.linear ∩ vectorSpan ℝ K = vectorSpan ℝ B!
        have hu₀_lift_B : u₀_lift ∈ vectorSpan ℝ B := by
          have hBt_ker : vectorSpan ℝ B ≤ Submodule.map (vectorSpan ℝ K).subtype
              (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) := fun v hv =>
            Submodule.mem_map.mpr ⟨⟨v, vectorSpan_mono ℝ hB.1 hv⟩,
              LinearMap.mem_ker.mpr (affineMap_linear_eq_zero_of_const_on (F := B) (φ := t) (c := 0) (fun _ h => h.2) v hv), rfl⟩
          have hker_dim : Module.finrank ℝ (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) = p := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (t.linear.domRestrict (vectorSpan ℝ K))
            have hrg : Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) = 1 := by
              have hne : LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K)) ≠ ⊥ := fun hbot => by
                obtain ⟨xB, hxB⟩ := hB.2.1
                have hmem : t.linear (p₀ - xB) ∈ LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K)) :=
                  ⟨⟨p₀ - xB, vsub_mem_vectorSpan ℝ hp₀.1 (hB.1 hxB)⟩, rfl⟩
                rw [hbot, Submodule.mem_bot] at hmem
                have h1 := t.linearMap_vsub p₀ xB; simp only [vsub_eq_sub, hp₀.2, hxB.2] at h1; linarith
              have hle1 : Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) ≤ 1 :=
                le_trans (Submodule.finrank_le _) (by rw [Module.finrank_self])
              have hpos : 0 < Module.finrank ℝ (LinearMap.range (t.linear.domRestrict (vectorSpan ℝ K))) :=
                Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
              omega
            have hKfin : Module.finrank ℝ (vectorSpan ℝ K) = d := rfl
            rw [hKfin, hrg] at hrn
            dsimp only [p, d] at *; omega
          have hB_eq_ker : vectorSpan ℝ B =
              Submodule.map (vectorSpan ℝ K).subtype (LinearMap.ker (t.linear.domRestrict (vectorSpan ℝ K))) := by
            refine Submodule.eq_of_le_of_finrank_eq hBt_ker ?_
            rw [Submodule.finrank_map_subtype_eq, hker_dim]; exact hB_dim
          rw [hB_eq_ker]
          exact Submodule.mem_map.mpr ⟨⟨u₀_lift, hliftK w₀ hw₀_mem⟩, LinearMap.mem_ker.mpr hu₀_t0, rfl⟩
        exact Submodule.add_mem _ hv₀B (Submodule.smul_mem _ ε₀ hu₀_lift_B)
      let Y₀ : Finset E := Y.filter fun y => IlluminatesBy K u₀ y
      obtain ⟨V_B, hVB_card, _, hVB_ill, u₀', hu₀'_mem, hu₀'_ill⟩ :=
        parallelotope_completion_of_one_horiz hPoly (by omega) hB.1 hBpar hB_dim (by dsimp only [p, d]; omega)
          hu₀_B (fun y hy => hY_K (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1))
          (fun y hy => (Finset.mem_filter.mp hy).2)
      -- Tilt V_B using lemma_2_2 to cover B ∪ Va ∪ Y₀ in ≤ 2^p lights!
      have hB_front : B ⊆ intrinsicFrontier ℝ K := fun x hxB =>
        (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hB.1 hxB, fun hx_int => by
          have hnc : ∃ x₁ ∈ K, ∃ x₂ ∈ K, t.linear x₁ ≠ t.linear x₂ :=
            ⟨p₀, hp₀.1, x, hB.1 hxB, fun hEq => by
              have h1 := t.linearMap_vsub p₀ x; simp only [vsub_eq_sub, map_sub, hEq, sub_self, hp₀.2, hxB.2] at h1
              linarith⟩
          obtain ⟨z, hzK, hlt⟩ := fl_linear_strict_on_int (K := K) (f := t.linear) hx_int hnc
          have h1 := t.linearMap_vsub z x; simp only [vsub_eq_sub, map_sub, hxB.2, sub_zero] at h1
          linarith [(ht_bounds z hzK).1]⟩
      have hVaY₀_front : ((Va ∪ Y₀ : Finset E) : Set E) ⊆ intrinsicFrontier ℝ K := fun y hy => by
        have hyV : IsVertex K y := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h | h
          · exact show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp h).1
          · rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with h1 | h1 <;>
              exact show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp h1).1
        exact (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hyV.1, fun hy_int => by
          obtain ⟨x₁, hx₁⟩ := hbody.intrinsicFrontier_nonempty (by omega)
          have hx₁K : x₁ ∈ K := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).1
          have hne : x₁ ≠ y := fun h => by rw [h] at hx₁; exact (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).2 hy_int
          obtain ⟨δ, hδ_pos, hδ_mem⟩ := fl_exists_pos_add_smul_int hbody.1 hy_int
            (vsub_mem_vectorSpan ℝ hyV.1 hx₁K)
          have hmem2 : y + δ • (y - x₁) ∈ K := intrinsicInterior_subset (hδ_mem δ hδ_pos le_rfl)
          have hseg : y ∈ openSegment ℝ x₁ (y + δ • (y - x₁)) :=
            ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
              by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
                have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
                calc (δ / (1 + δ)) • x₁ + (1 / (1 + δ)) • (y + δ • (y - x₁))
                    = (1 / (1 + δ) + δ / (1 + δ)) • y + (δ / (1 + δ) - δ / (1 + δ)) • x₁ := by
                        rw [smul_add, smul_smul, smul_sub]; module
                  _ = y := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self (by linarith : (1 : ℝ) + δ ≠ 0), one_smul]⟩
          exact hne (hyV.2 hx₁K hmem2 hseg)⟩
      obtain ⟨W_B, hWB_card, hWB_B, hWB_S⟩ := lemma_2_2 hbody hB_exp hB_front (Finset.finite_toSet _).isCompact
        hVaY₀_front (Or.inl ⟨by dsimp only [p, d] at hB_dim; omega, hVB_ill⟩)
        (fun y hy => by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h | h
          · obtain ⟨v, hv, hv_ill⟩ := hB_first V_B hVB_ill y h
            exact ⟨v, Finset.mem_coe.mpr hv, hv_ill⟩
          · exact ⟨u₀', Finset.mem_coe.mpr hu₀'_mem, hu₀'_ill y h⟩)
      -- Keep all lifted pairs EXCEPT (v₀, u₀_lift)!
      let remPairs : Finset (E × E) := (V_C ×ˢ W_Q).erase (v₀, u₀_lift)
      let W_rem : Finset E := remPairs.image pairDir
      have hpair_mem : (v₀, u₀_lift) ∈ V_C ×ˢ W_Q :=
        Finset.mem_product.mpr ⟨hv₀C, Finset.mem_image.mpr ⟨⟨w₀, hw₀_mem⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hWrem_card : W_rem.card ≤ 2 ^ p - 1 := by
        have hWQ_card' : W_Q.card ≤ 2 ^ q := le_trans Finset.card_image_le (by simpa using hWQ_card)
        have hprod_le : (V_C ×ˢ W_Q).card ≤ 2 ^ p := by
          rw [Finset.card_product]
          calc V_C.card * W_Q.card ≤ 2 ^ k * 2 ^ q := Nat.mul_le_mul hVC_card hWQ_card'
            _ = 2 ^ (k + q) := (pow_add 2 k q).symm
            _ = 2 ^ p := by congr 1; dsimp only [q]; omega
        calc W_rem.card ≤ remPairs.card := Finset.card_image_le
          _ = (V_C ×ˢ W_Q).card - 1 := Finset.card_erase_of_mem hpair_mem
          _ ≤ 2 ^ p - 1 := Nat.sub_le_sub_right hprod_le 1
      have hcov : Illuminates K ((W_B ∪ W_rem : Finset E) : Set E) := by
        refine illuminates_of_vertices hPoly fun x hxV => ?_
        have hxFin : x ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hxV)
        rcases hvals x hxV with h0 | ha' | hb' | h1
        · obtain ⟨w, hw, hw_ill⟩ := hWB_B x ⟨hxV.1, h0⟩
          exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
        · obtain ⟨w, hw, hw_ill⟩ := hWB_S x (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxFin, ha'⟩)))
          exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
        · have hxY : x ∈ Y := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxFin, hb'⟩)
          by_cases hx0 : IlluminatesBy K u₀ x
          · obtain ⟨w, hw, hw_ill⟩ := hWB_S x (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxY, hx0⟩)))
            exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
          · obtain ⟨v, hv, u, hu, hvu_ill⟩ := hε₀_ok ε₀ hε₀_pos le_rfl x hxY
            have hne_pair : (v, u) ≠ (v₀, u₀_lift) := fun hEq => by
              have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
              dsimp only at h1 h2; rw [h1, h2] at hvu_ill; exact hx0 hvu_ill
            exact ⟨v + ε₀ • u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(v, u), Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_product.mpr ⟨hv, hu⟩⟩, rfl⟩)), hvu_ill⟩
        · have hxY : x ∈ Y := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxFin, h1⟩)
          by_cases hx0 : IlluminatesBy K u₀ x
          · obtain ⟨w, hw, hw_ill⟩ := hWB_S x (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxY, hx0⟩)))
            exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
          · obtain ⟨v, hv, u, hu, hvu_ill⟩ := hε₀_ok ε₀ hε₀_pos le_rfl x hxY
            have hne_pair : (v, u) ≠ (v₀, u₀_lift) := fun hEq => by
              have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
              dsimp only at h1 h2; rw [h1, h2] at hvu_ill; exact hx0 hvu_ill
            exact ⟨v + ε₀ • u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(v, u), Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_product.mpr ⟨hv, hu⟩⟩, rfl⟩)), hvu_ill⟩
      have hI_le := fl_illuminationNumber_le hbody (by omega) hcov
      have htot : (W_B ∪ W_rem).card < 2 ^ d := by
        have h2p_pos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
        have h2d : 2 ^ d = 2 ^ p + 2 ^ p := by
          have : d = p + 1 := by dsimp only [p, d]; omega
          rw [this, pow_succ]; omega
        have h1 : (W_B ∪ W_rem).card ≤ W_B.card + W_rem.card := Finset.card_union_le _ _
        have h2 : W_B.card ≤ 2 ^ p := le_trans hWB_card hVB_card
        omega
      dsimp only [d] at htot; omega
    · -- B is NOT a parallelotope! Then I(B) ≤ 2^p - 1, and lifted lights cost ≤ 2^p, total ≤ 2^d - 1!
      have hIB_lt : illuminationNumber B < 2 ^ p :=
        lt_of_le_of_ne (hB_dim ▸ hB_ih.1) (fun hEq => hBpar (hB_ih.2.mp (hB_dim.symm ▸ hEq)))
      obtain ⟨V_B, hVB_card, hVB_ill⟩ := exists_finset_illuminates_of_illuminationNumber (hB_poly.isConvexBody hB.2.1) (by dsimp only [p, d] at hB_dim; omega)
      have hB_front : B ⊆ intrinsicFrontier ℝ K := fun x hxB =>
        (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hB.1 hxB, fun hx_int => by
          have hnc : ∃ x₁ ∈ K, ∃ x₂ ∈ K, t.linear x₁ ≠ t.linear x₂ :=
            ⟨p₀, hp₀.1, x, hB.1 hxB, fun hEq => by
              have h1 := t.linearMap_vsub p₀ x; simp only [vsub_eq_sub, map_sub, hEq, sub_self, hp₀.2, hxB.2] at h1
              linarith⟩
          obtain ⟨z, hzK, hlt⟩ := fl_linear_strict_on_int (K := K) (f := t.linear) hx_int hnc
          have h1 := t.linearMap_vsub z x; simp only [vsub_eq_sub, map_sub, hxB.2, sub_zero] at h1
          linarith [(ht_bounds z hzK).1]⟩
      have hVa_front : (Va : Set E) ⊆ intrinsicFrontier ℝ K := fun y hy => by
        have hyV : IsVertex K y := show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
        exact (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hyV.1, fun hy_int => by
          obtain ⟨x₁, hx₁⟩ := hbody.intrinsicFrontier_nonempty (by omega)
          have hx₁K : x₁ ∈ K := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).1
          have hne : x₁ ≠ y := fun h => by rw [h] at hx₁; exact (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).2 hy_int
          obtain ⟨δ, hδ_pos, hδ_mem⟩ := fl_exists_pos_add_smul_int hbody.1 hy_int
            (vsub_mem_vectorSpan ℝ hyV.1 hx₁K)
          have hmem2 : y + δ • (y - x₁) ∈ K := intrinsicInterior_subset (hδ_mem δ hδ_pos le_rfl)
          have hseg : y ∈ openSegment ℝ x₁ (y + δ • (y - x₁)) :=
            ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
              by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
                have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
                calc (δ / (1 + δ)) • x₁ + (1 / (1 + δ)) • (y + δ • (y - x₁))
                    = (1 / (1 + δ) + δ / (1 + δ)) • y + (δ / (1 + δ) - δ / (1 + δ)) • x₁ := by
                        rw [smul_add, smul_smul, smul_sub]; module
                  _ = y := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self (by linarith : (1 : ℝ) + δ ≠ 0), one_smul]⟩
          exact hne (hyV.2 hx₁K hmem2 hseg)⟩
      obtain ⟨W_B, hWB_card, hWB_B, hWB_S⟩ := lemma_2_2 hbody hB_exp hB_front (Finset.finite_toSet _).isCompact
        hVa_front (Or.inl ⟨by dsimp only [p, d] at hB_dim; omega, hVB_ill⟩)
        (fun y hy => by
          obtain ⟨v, hv, hv_ill⟩ := hB_first V_B hVB_ill y (Finset.mem_coe.mp hy)
          exact ⟨v, Finset.mem_coe.mpr hv, hv_ill⟩)
      let W_all : Finset E := (V_C ×ˢ W_Q).image pairDir
      have hWall_card : W_all.card ≤ 2 ^ p := by
        have hWQ_card' : W_Q.card ≤ 2 ^ q := le_trans Finset.card_image_le (by simpa using hWQ_card)
        calc W_all.card ≤ (V_C ×ˢ W_Q).card := Finset.card_image_le
          _ = V_C.card * W_Q.card := Finset.card_product _ _
          _ ≤ 2 ^ k * 2 ^ q := Nat.mul_le_mul hVC_card hWQ_card'
          _ = 2 ^ (k + q) := (pow_add 2 k q).symm
          _ = 2 ^ p := by congr 1; dsimp only [q]; omega
      have hcov : Illuminates K ((W_B ∪ W_all : Finset E) : Set E) := by
        refine illuminates_of_vertices hPoly fun x hxV => ?_
        have hxFin : x ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hxV)
        rcases hvals x hxV with h0 | ha' | hb' | h1
        · obtain ⟨w, hw, hw_ill⟩ := hWB_B x ⟨hxV.1, h0⟩
          exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
        · obtain ⟨w, hw, hw_ill⟩ := hWB_S x (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxFin, ha'⟩))
          exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
        · have hxY : x ∈ Y := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxFin, hb'⟩)
          obtain ⟨v, hv, u, hu, hvu_ill⟩ := hε₀_ok ε₀ hε₀_pos le_rfl x hxY
          exact ⟨v + ε₀ • u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, rfl⟩)), hvu_ill⟩
        · have hxY : x ∈ Y := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxFin, h1⟩)
          obtain ⟨v, hv, u, hu, hvu_ill⟩ := hε₀_ok ε₀ hε₀_pos le_rfl x hxY
          exact ⟨v + ε₀ • u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, rfl⟩)), hvu_ill⟩
      have hI_le := fl_illuminationNumber_le hbody (by omega) hcov
      have h2d : 2 ^ d = 2 ^ p + 2 ^ p := by
        have : d = p + 1 := by dsimp only [p, d]; omega
        rw [this, pow_succ]; omega
      have h1 : (W_B ∪ W_all).card ≤ W_B.card + W_all.card := Finset.card_union_le _ _
      have hWB_lt : W_B.card < 2 ^ p := lt_of_le_of_lt (hWB_card.trans (le_of_eq hVB_card)) hIB_lt
      dsimp only [d] at h2d; omega
  -- Helper: any direction illuminating a point in R also illuminates it in P!
  have hR_int_sub_P : intrinsicInterior ℝ R ⊆ intrinsicInterior ℝ P :=
    intrinsicInterior_slice_subset hP_poly (by omega) zQ zero_lt_one hH_gt1 h0P hHP (by rw [hR_dim, hP_dim])
  have hill_P_of_R : ∀ {u x : E ⧸ W}, IlluminatesBy R u x → IlluminatesBy P u x := fun ⟨s, hs, hmem⟩ =>
    ⟨s, hs, hR_int_sub_P hmem⟩
  -- Deduce that R IS a parallelotope!
  have hR_par : IsParallelotope R := by
    rcases hq_12 with hq1 | hq2
    · exact isParallelotope_of_affineDim_one hR_poly (hR_dim.trans hq1)
    · by_contra hNotPar
      have hIR3 : illuminationNumber R ≤ 3 := lemma_2_1 hR_poly (hR_dim.trans hq2) hNotPar
      have hRne : R.Nonempty := nonempty_of_pos_dim (by omega)
      have hRbody : IsConvexBody R := hR_poly.isConvexBody hRne
      obtain ⟨VR0, hVR0_card, hVR0_ill⟩ := exists_finset_illuminates_of_illuminationNumber hRbody (by omega)
      let VR := VR0.filter fun u => u ∈ vectorSpan ℝ R
      have hVR_card : VR.card ≤ 3 := le_trans (Finset.card_filter_le _ _) (le_trans (le_of_eq hVR0_card) hIR3)
      have hVR_ill : Illuminates R (VR : Set (E ⧸ W)) := fun x hx => by
        obtain ⟨u, hu, ⟨s, hs, hmem⟩⟩ := hVR0_ill x hx
        have hxR : x ∈ R := (intrinsicFrontier_eq_sdiff hRbody.isClosed ▸ hx).1
        have huR : u ∈ vectorSpan ℝ R := by
          have hsu : s • u ∈ vectorSpan ℝ R := by
            have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem) hxR; simpa [vsub_eq_sub] using this
          have := (vectorSpan ℝ R).smul_mem s⁻¹ hsu
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at this
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hu, huR⟩), ⟨s, hs, hmem⟩⟩
      -- Pick one interior point w_int ∈ intrinsicInterior ℝ R (so w_int illuminates 0 in P)!
      obtain ⟨w_int, hw_int⟩ := hRbody.intrinsicInterior_nonempty
      have hVR_ne : VR.Nonempty := by
        obtain ⟨x, hx⟩ := hRbody.intrinsicFrontier_nonempty (by omega)
        obtain ⟨u, hu, _⟩ := hVR_ill x hx; exact ⟨u, Finset.mem_coe.mp hu⟩
      obtain ⟨u₀, hu₀_VR⟩ := hVR_ne
      apply hno_2q_with_horiz (insert w_int VR)
      · calc (insert w_int VR).card ≤ VR.card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 + 1 := by omega
          _ = 2 ^ q := by rw [hq2]; norm_num
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwR
        · have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hw_int).1 h0P
          rwa [vsub_eq_sub, sub_zero] at this
        · exact vectorSpan_mono ℝ (fun _ (h : _ ∈ R) => h.1) (Finset.mem_filter.mp hwR).2
      · exact ⟨u₀, Finset.mem_insert_of_mem hu₀_VR,
          affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ h => h.2) u₀ (Finset.mem_filter.mp hu₀_VR).2⟩
      · exact ⟨w_int, Finset.mem_insert_self _ _, ⟨1, zero_lt_one, by rw [zero_add, one_smul]; exact hR_int_sub_P hw_int⟩⟩
      · intro v hv
        have hvP : π v ∈ R := ⟨⟨v, (show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1).1, rfl⟩,
          by rw [hzQ_comp, (Finset.mem_filter.mp hv).2]; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)⟩
        by_cases hv_int : π v ∈ intrinsicInterior ℝ R
        · have hwP : w_int ∈ vectorSpan ℝ P := by
            have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hw_int).1 h0P
            rwa [vsub_eq_sub, sub_zero] at this
          obtain ⟨δ, hδ, hδ_mem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior (hR_int_sub_P hv_int) hwP
          exact ⟨w_int, Finset.mem_insert_self _ _, δ / 2, half_pos hδ, hδ_mem (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)⟩
        · have hv_fr : π v ∈ intrinsicFrontier ℝ R := (intrinsicFrontier_eq_sdiff hRbody.isClosed).symm ▸ ⟨hvP, hv_int⟩
          obtain ⟨u, hu, hu_ill⟩ := hVR_ill (π v) hv_fr
          exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_coe.mp hu), hill_P_of_R hu_ill⟩
  -- Prove corner projection & interior exclusion for any parallelotope parametrization eR of R!
  have hcorners_excl : ∀ (eR : (Fin q → ℝ) →ᵃ[ℝ] (E ⧸ W)), Function.Injective eR →
      eR '' unitCube q = R →
      ∀ s : Fin q → Bool,
        (∃ v, IsVertex K v ∧ t v = b ∧ π v = eR (cornerVec s)) ∧
        (∀ Z : ℝ, 1 < Z → Z ≤ H →
          Disjoint (intrinsicInterior ℝ {y ∈ P | zQ y = Z})
            ((fun w => eR (cornerVec s) + (Z - 1) • w) '' intrinsicInterior ℝ R)) := by
    intro eR heR_inj heR_img s
    let r : E ⧸ W := eR (cornerVec s)
    -- Obtain 2^q - 1 horizontal lights in vectorSpan ℝ R illuminating every point of R \ {r} in P!
    obtain ⟨D_cube, hD_card, hD_ill⟩ := cube_minus_corner_illum hq_pos s
    let D_R : Finset (E ⧸ W) := D_cube.image eR.linear
    have hDR_card : D_R.card ≤ 2 ^ q - 1 := le_trans Finset.card_image_le hD_card
    have hDR_vec : ∀ u ∈ D_R, u ∈ vectorSpan ℝ R := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨d, _, rfl⟩
      have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
        rw [vectorSpan_image_affineMap]
      rw [← heR_img, hmap]
      exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top)
    have hDR_ne : D_R.Nonempty := by
      -- Since 1 ≤ q, 2^q - 1 ≥ 1; e.g. u = (1/2, ..., 1/2) ≠ cornerVec s is illuminated by D_cube!
      have hmid : (fun _ : Fin q => (1 : ℝ) / 2) ∈ unitCube q := fun _ => ⟨by norm_num, by norm_num⟩
      have hne_mid : (fun _ : Fin q => (1 : ℝ) / 2) ≠ cornerVec s := fun hEq => by
        have h0 := congrFun hEq ⟨0, hq_pos⟩; dsimp only [cornerVec] at h0
        cases hs0 : s ⟨0, hq_pos⟩ <;> simp [hs0] at h0 <;> norm_num at h0
      obtain ⟨d, hd, _⟩ := hD_ill _ hmid hne_mid
      exact ⟨eR.linear d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    have hDR_ill : ∀ x ∈ R, x ≠ r → ∃ u ∈ D_R, IlluminatesBy P u x := fun x hxR hxne => by
      rw [← heR_img] at hxR; rcases hxR with ⟨u, hu, rfl⟩
      have hune : u ≠ cornerVec s := fun h => hxne (congrArg eR h)
      obtain ⟨d, hd, ⟨t0, ht0, hmem⟩⟩ := hD_ill u hu hune
      refine ⟨eR.linear d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, hill_P_of_R ⟨t0, ht0, ?_⟩⟩
      have hEq : eR u + t0 • eR.linear d = eR (u + t0 • d) := by
        have := eR.map_vadd u (t0 • d); simp only [vadd_eq_add, map_smul] at this; rw [add_comm u (t0 • d), this, add_comm]
      rw [hEq, ← heR_img, intrinsicInterior_image_of_injOn (K := unitCube q) eR heR_inj.injOn]
      exact ⟨u + t0 • d, hmem, rfl⟩
    have hno_common : ∀ w_dir ∈ vectorSpan ℝ P, IlluminatesBy P w_dir 0 → IlluminatesBy P w_dir r → False := by
      intro w_dir hw_vec hw0 hwr
      obtain ⟨u₀, hu₀_DR⟩ := hDR_ne
      apply hno_2q_with_horiz (insert w_dir D_R)
      · have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
        calc (insert w_dir D_R).card ≤ D_R.card + 1 := Finset.card_insert_le _ _
          _ ≤ (2 ^ q - 1) + 1 := by omega
          _ = 2 ^ q := by omega
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwR
        · exact hw_vec
        · exact vectorSpan_mono ℝ (fun _ (h : _ ∈ R) => h.1) (hDR_vec w hwR)
      · exact ⟨u₀, Finset.mem_insert_of_mem hu₀_DR,
          affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ h => h.2) u₀ (hDR_vec u₀ hu₀_DR)⟩
      · exact ⟨w_dir, Finset.mem_insert_self _ _, hw0⟩
      · intro v hv
        have hvR : π v ∈ R := ⟨⟨v, (show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1).1, rfl⟩,
          by rw [hzQ_comp, (Finset.mem_filter.mp hv).2]; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)⟩
        by_cases hvr : π v = r
        · exact ⟨w_dir, Finset.mem_insert_self _ _, hvr ▸ hwr⟩
        · obtain ⟨u, hu, hu_ill⟩ := hDR_ill (π v) hvR hvr
          exact ⟨u, Finset.mem_insert_of_mem hu, hu_ill⟩
    constructor
    · -- Every corner r must appear in π '' Vb (else w_int for 0 plus D_R would cover {0} ∪ π '' Vb)!
      by_contra hmiss; push Not at hmiss
      have hRbody := hR_poly.isConvexBody (nonempty_of_pos_dim (by omega))
      obtain ⟨w_int, hw_int⟩ := hRbody.intrinsicInterior_nonempty
      obtain ⟨u₀, hu₀_DR⟩ := hDR_ne
      apply hno_2q_with_horiz (insert w_int D_R)
      · have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
        calc (insert w_int D_R).card ≤ D_R.card + 1 := Finset.card_insert_le _ _
          _ ≤ (2 ^ q - 1) + 1 := by omega
          _ = 2 ^ q := by omega
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwR
        · have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hw_int).1 h0P; rwa [vsub_eq_sub, sub_zero] at this
        · exact vectorSpan_mono ℝ (fun _ (h : _ ∈ R) => h.1) (hDR_vec w hwR)
      · exact ⟨u₀, Finset.mem_insert_of_mem hu₀_DR,
          affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ h => h.2) u₀ (hDR_vec u₀ hu₀_DR)⟩
      · exact ⟨w_int, Finset.mem_insert_self _ _, ⟨1, zero_lt_one, by rw [zero_add, one_smul]; exact hR_int_sub_P hw_int⟩⟩
      · intro v hv
        have hvV : IsVertex K v := show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1
        have htv : t v = b := (Finset.mem_filter.mp hv).2
        have hvR : π v ∈ R := ⟨⟨v, hvV.1, rfl⟩, by rw [hzQ_comp, htv]; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)⟩
        obtain ⟨u, hu, hu_ill⟩ := hDR_ill (π v) hvR (hmiss v hvV htv)
        exact ⟨u, Finset.mem_insert_of_mem hu, hu_ill⟩
    · -- Interior exclusion (5.1) for every Z ∈ (1, H]!
      intro Z hZ1 hZH
      rw [Set.disjoint_left]
      rintro y hyZ ⟨w, hwR, rfl⟩
      have hwP_vec : w ∈ vectorSpan ℝ P := by
        have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hwR).1 h0P; rwa [vsub_eq_sub, sub_zero] at this
      have hw_ill0 : IlluminatesBy P w 0 := ⟨1, zero_lt_one, by rw [zero_add, one_smul]; exact hR_int_sub_P hwR⟩
      have hw_illr : IlluminatesBy P w r := by
        rcases lt_or_eq_of_le hZH with hZlt | rfl
        · have hPZ_sub : intrinsicInterior ℝ {y ∈ P | zQ y = Z} ⊆ intrinsicInterior ℝ P :=
            intrinsicInterior_slice_subset hP_poly (by omega) zQ (by linarith) hZlt h0P hHP
              (by rw [hPZ_dim Z (by linarith) hZH, hP_dim])
          exact ⟨Z - 1, sub_pos.mpr hZ1, hPZ_sub hyZ⟩
        · -- Z = H: midpoint r + ((H - 1)/2) • w lies in intrinsicInterior ℝ P!
          refine ⟨(H - 1) / 2, half_pos (sub_pos.mpr hZ1), ?_⟩
          have hrP : r ∈ P := (heR_img ▸ ⟨cornerVec s, cornerVec_mem_unitCube s, rfl⟩ : r ∈ R).1
          have hyPH : r + (H - 1) • w ∈ PH := intrinsicInterior_subset hyZ
          have hmid_eq : r + ((H - 1) / 2) • w = ((1 : ℝ) / 2) • r + ((1 : ℝ) / 2) • (r + (H - 1) • w) := by module
          have hmidP : r + ((H - 1) / 2) • w ∈ P := by
            rw [hmid_eq]; exact hP_poly.convex hrP hyPH.1 (by norm_num) (by norm_num) (by norm_num)
          -- Show every facet slack φ of P is strictly positive at r + ((H - 1)/2) • w!
          have hHfin : {F : Set (E ⧸ W) | IsFacet P F}.Finite := finite_facets hP_poly
          let Hfin := hHfin.toFinset
          let eH := Hfin.equivFin
          let Hlist : Fin Hfin.card → Set (E ⧸ W) := fun j => (eH.symm j).1
          have hH_isFacet : ∀ j, IsFacet P (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
          have hH_all : {F : Set (E ⧸ W) | IsFacet P F} ⊆ Set.range Hlist := fun F hF =>
            ⟨eH ⟨F, hHfin.mem_toFinset.mpr hF⟩, by simp [Hlist]⟩
          choose φ hφ using fun j => (hH_isFacet j).2.2.2.1
          have hPeq := polytope_eq_inter_facets hP_poly (by omega) Hlist hH_all φ
            (fun j => ⟨hH_isFacet j, (hφ j).1, (hφ j).2⟩)
          have hpos_all : ∀ j : Fin Hfin.card, 0 < φ j (r + ((H - 1) / 2) • w) := fun j => by
            by_contra hle; push Not at hle
            have h0 : φ j (r + ((H - 1) / 2) • w) = 0 := le_antisymm hle ((hφ j).1 _ hmidP)
            have hmid_val : φ j (r + ((H - 1) / 2) • w) = (1 / 2) * φ j r + (1 / 2) * φ j (r + (H - 1) • w) := by
              have h1 := (φ j).map_vadd r (((H - 1) / 2) • w)
              have h2 := (φ j).map_vadd r ((H - 1) • w)
              simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1 h2
              rw [add_comm (((H - 1) / 2) • w) r] at h1
              rw [add_comm ((H - 1) • w) r] at h2
              linarith
            have hr0 : φ j r = 0 := by nlinarith [(hφ j).1 r hrP, (hφ j).1 _ hyPH.1]
            have hy0 : φ j (r + (H - 1) • w) = 0 := by nlinarith [(hφ j).1 r hrP, (hφ j).1 _ hyPH.1]
            -- Since r + (H - 1) • w ∈ intrinsicInterior ℝ PH and φ j ≥ 0 on PH, φ j = 0 identically on PH!
            have hconstPH : ∀ u ∈ PH, φ j u = 0 := fun u hu => by
              by_contra hne
              have hnc : ∃ a ∈ PH, ∃ b ∈ PH, (φ j).linear a ≠ (φ j).linear b :=
                ⟨u, hu, r + (H - 1) • w, hyPH, fun hEq => hne (by
                  have h1 := (φ j).linearMap_vsub u (r + (H - 1) • w)
                  simp only [vsub_eq_sub, map_sub, hEq, sub_self, hy0, sub_zero] at h1; exact h1.symm)⟩
              obtain ⟨z, hzPH, hlt⟩ := fl_linear_strict_on_int (K := PH) (f := (φ j).linear) hyZ hnc
              have h1 := (φ j).linearMap_vsub z (r + (H - 1) • w)
              simp only [vsub_eq_sub, map_sub, hy0, sub_zero] at h1
              linarith [(hφ j).1 z hzPH.1]
            have hvan : ∀ v ∈ vectorSpan ℝ PH, (φ j).linear v = 0 := affineMap_linear_eq_zero_of_const_on hconstPH
            have hvanZ : ∀ v ∈ vectorSpan ℝ PH, zQ v = 0 :=
              affineMap_linear_eq_zero_of_const_on (F := PH) (φ := zQ.toAffineMap) (c := H) (fun _ h => h.2)
            have hz_ne : ∃ v ∈ vectorSpan ℝ P, zQ v ≠ 0 :=
              ⟨(r + (H - 1) • w) - 0, vsub_mem_vectorSpan ℝ hyPH.1 h0P, by simp [hyPH.2]; linarith⟩
            obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (K := P) (W := vectorSpan ℝ PH) (vectorSpan_mono ℝ (fun _ h => h.1))
              (by change affineDim PH + 1 = affineDim P; rw [hPH_dim, hP_dim]) hvanZ hvan hz_ne
            have hφ_form : ∀ u ∈ P, φ j u = c * (zQ u - H) := fun u hu => by
              have h1 := (φ j).linearMap_vsub u (r + (H - 1) • w)
              simp only [vsub_eq_sub, map_sub, hy0, sub_zero] at h1
              have h2 := hc (u - (r + (H - 1) • w)) (vsub_mem_vectorSpan ℝ hu hyPH.1)
              rw [map_sub, map_sub, hyPH.2] at h2; linarith
            have hr_z : zQ r = 1 := (heR_img ▸ ⟨cornerVec s, cornerVec_mem_unitCube s, rfl⟩ : r ∈ R).2
            have hc0 : c = 0 := by
              have := hφ_form r hrP; rw [hr0, hr_z] at this
              exact (mul_eq_zero.mp this.symm).resolve_right (by linarith)
            apply (hH_isFacet j).2.2.1
            rw [(hφ j).2]; ext u; simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
            intro hu; rw [hφ_form u hu, hc0, zero_mul]
          rw [mem_intrinsicInterior]
          refine ⟨⟨r + ((H - 1) / 2) • w, subset_affineSpan ℝ P hmidP⟩, ?_, rfl⟩
          let U : Set (affineSpan ℝ P) := ⋂ j : Fin Hfin.card, {x | 0 < φ j x.1}
          have hU_open : IsOpen U := isOpen_iInter_of_finite fun j =>
            isOpen_Ioi.preimage ((φ j).continuous_of_finiteDimensional.comp continuous_subtypeVal)
          have hU_sub : U ⊆ ((↑) ⁻¹' P : Set (affineSpan ℝ P)) := fun x hx => by
            have hx1 : x.1 ∈ {z ∈ affineSpan ℝ P | ∀ j : Fin Hfin.card, 0 ≤ φ j z} :=
              ⟨x.2, fun j => le_of_lt (Set.mem_iInter.mp hx j)⟩
            rwa [← hPeq] at hx1
          exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hpos_all)
      exact hno_common w hwP_vec hw_ill0 hw_illr
  -- Deduce b < 1 / 2 (i.e. H < 2) from hcorners_excl!
  have hb_lt_half : b < (1 : ℝ) / 2 := by
    by_contra hge; push Not at hge
    have hH_ge2 : (2 : ℝ) ≤ H := by
      dsimp only [H]; rw [le_inv_comm₀ (by norm_num) h1b_pos]; linarith
    rcases hR_par with ⟨eR0, heR0_inj, heR0_img⟩
    let castQ : (Fin q → ℝ) ≃ₗ[ℝ] (Fin (affineDim R) → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hR_dim])).symm
    let eR : (Fin q → ℝ) →ᵃ[ℝ] (E ⧸ W) := eR0.comp castQ.toAffineMap
    have heR_inj : Function.Injective eR := heR0_inj.comp castQ.injective
    have heR_img : eR '' unitCube q = R := by
      rw [← heR0_img]
      have hc : castQ '' unitCube q = unitCube (affineDim R) := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩ i; exact hx _
        · intro hu; refine ⟨castQ.symm u, fun i => hu _, castQ.apply_symm_apply u⟩
      change (eR0 ∘ castQ) '' unitCube q = eR0 '' unitCube (affineDim R); rw [Set.image_comp, hc]
    -- Parameterize affineSpan ℝ PH via eH_aff u := H • eR u (so PH ⊆ eH_aff '' unitCube q)!
    let eH_aff : (Fin q → ℝ) →ᵃ[ℝ] (E ⧸ W) := H • eR
    have heH_inj : Function.Injective eH_aff := fun u₁ u₂ h =>
      heR_inj (smul_right_injective (E ⧸ W) (by linarith : H ≠ 0) h)
    have hPH_sub_HR : PH ⊆ eH_aff '' unitCube q := fun y ⟨hyP, hyH⟩ => by
      have hHinv : H⁻¹ • y ∈ R := by
        have h01 : 0 ≤ H⁻¹ ∧ H⁻¹ ≤ 1 := ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
        have hconv := hP_poly.convex h0P hyP (sub_nonneg.mpr h01.2) h01.1 (by ring)
        exact ⟨by simpa using hconv, by rw [map_smul, hyH, smul_eq_mul, inv_mul_cancel₀ (by linarith)]⟩
      rw [← heR_img] at hHinv; rcases hHinv with ⟨u, hu, huEq⟩
      refine ⟨u, hu, ?_⟩
      change H • eR u = y; rw [huEq, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    -- Pull PH back to Q_H := eH_aff⁻¹(PH) ⊆ unitCube q; it has full dimension q, so nonempty interior in Fin q → ℝ!
    let QH : Set (Fin q → ℝ) := eH_aff ⁻¹' PH
    have hQH_img : eH_aff '' QH = PH := Set.image_preimage_eq_iff.mpr
      (Set.Subset.trans hPH_sub_HR (Set.image_subset_range _ _))
    have hQH_dim : affineDim QH = q := by
      have := affineDim_image_of_injOn eH_aff heH_inj.injOn (K := QH)
      rw [hQH_img, hPH_dim] at this; exact this.symm
    have hQH_poly : IsPolytope QH := by
      -- PH = π '' B is a polytope, and eH_aff is injective onto PH!
      have hPH_poly : IsPolytope PH := by
        rw [hPH_eq]
        obtain ⟨VB, hVB⟩ := hB_poly
        let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
          { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
        refine ⟨VB.image π, ?_⟩
        change πAff '' B = _; rw [hVB, Finset.coe_image, AffineMap.image_convexHull]; rfl
      obtain ⟨SP, hSP⟩ := hPH_poly
      have hSP_sub : ∀ x ∈ SP, x ∈ Set.range eH_aff := fun x hx =>
        Set.image_subset_range _ _ (hPH_sub_HR (hSP.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)))
      choose pre hpre using hSP_sub
      refine ⟨SP.attach.image fun x => pre x.1 x.2, ?_⟩
      apply Set.image_injective.mpr heH_inj
      rw [hQH_img, AffineMap.image_convexHull, hSP]
      congr 1; ext y; constructor
      · intro hy
        have hy' : y ∈ SP := Finset.mem_coe.mp hy
        exact ⟨pre y hy', Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy'⟩, Finset.mem_attach _ _, rfl⟩), hpre y hy'⟩
      · rintro ⟨_, hmem, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨⟨x, hx⟩, _, rfl⟩
        rw [hpre x hx]; exact Finset.mem_coe.mpr hx
    have hQH_body : IsConvexBody QH := hQH_poly.isConvexBody (nonempty_of_pos_dim (by omega))
    obtain ⟨u₀, hu₀_int⟩ := hQH_body.intrinsicInterior_nonempty
    have hQH_int_eq : intrinsicInterior ℝ QH = interior QH :=
      intrinsicInterior_eq_interior_of_affineDim_eq hQH_body.2.2 hQH_dim
    have hU_open : IsOpen (interior QH) := isOpen_interior
    have hU_ne : (interior QH).Nonempty := ⟨u₀, hQH_int_eq ▸ hu₀_int⟩
    -- Pick u ∈ interior QH avoiding the 4q affine hyperplanes {H * u i = 0, 1, H - 1, H}!
    -- Shift to u₀ so hyperplanes become linear? Better: just pick u ∈ interior QH with H * u i ≠ 1 and H * u i ≠ H - 1 and 0 < u i < 1!
    -- Even easier: since interior QH is open and nonempty, take a ball B(u₀, r0) ⊆ interior QH and tweak each coordinate i independently!
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hU_open u₀ (hQH_int_eq ▸ hu₀_int)
    have hQH_sub_cube : QH ⊆ unitCube q := fun u hu => by
      rcases hPH_sub_HR hu with ⟨v, hv, hvEq⟩; rwa [← heH_inj hvEq]
    -- For each i : Fin q, find a small δ_i ∈ (-r0/2, r0/2) so that u i := u₀ i + δ_i avoids {0, 1/H, (H-1)/H, 1}!
    have hu_avoid : ∀ i : Fin q, ∃ x : ℝ, |x - u₀ i| < r0 / 2 ∧
        x ≠ 0 ∧ x ≠ 1 / H ∧ x ≠ (H - 1) / H ∧ x ≠ 1 := fun i => by
      let bad : Finset ℝ := {0, 1 / H, (H - 1) / H, 1}
      let cands : Finset ℝ := (Finset.range 5).image fun m : ℕ => u₀ i + ((m : ℝ) / 10) * (r0 / 2)
      have hcands_card : cands.card = 5 := by
        rw [Finset.card_image_of_injective _ fun m₁ m₂ h => by
          have : ((m₁ : ℝ) / 10) * (r0 / 2) = ((m₂ : ℝ) / 10) * (r0 / 2) := add_left_cancel h
          have h1 : (m₁ : ℝ) = m₂ := by nlinarith
          exact Nat.cast_injective h1]
        exact Finset.card_range 5
      have hbad_le : bad.card ≤ 4 := by
        have h1 := Finset.card_insert_le (0 : ℝ) {1 / H, (H - 1) / H, 1}
        have h2 := Finset.card_insert_le (1 / H) {(H - 1) / H, 1}
        have h3 := Finset.card_insert_le ((H - 1) / H) {1}
        have h4 : ({1} : Finset ℝ).card = 1 := Finset.card_singleton 1
        dsimp only [bad]; omega
      have hdiff_ne : (cands \ bad).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter cands bad
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := cands) (s₂ := bad))
        omega)
      obtain ⟨x, hx⟩ := hdiff_ne
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1 with ⟨m, hm, rfl⟩
      have hm5 : m < 5 := Finset.mem_range.mp hm
      have hnot : u₀ i + ((m : ℝ) / 10) * (r0 / 2) ∉ bad := (Finset.mem_sdiff.mp hx).2
      refine ⟨u₀ i + ((m : ℝ) / 10) * (r0 / 2), ?_, ?_, ?_, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hm5
        nlinarith [hr0]
      · intro h; exact hnot (by simp [bad, h])
      · intro h; exact hnot (by simp [bad, h])
      · intro h; exact hnot (by simp [bad, h])
      · intro h; exact hnot (by simp [bad, h])
    choose u hu_dist hu_0 hu_1H hu_H1 hu_1 using hu_avoid
    have hu_in_int : u ∈ interior QH := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hr0]
      intro i; rw [Real.dist_eq]; linarith [hu_dist i])
    have hu_cube : u ∈ unitCube q := hQH_sub_cube (interior_subset hu_in_int)
    -- Pick corner s i := decide (1 ≤ H * u i); then v i ∈ (0, 1) satisfies cornerVec s + (H - 1) • v = H • u!
    let s : Fin q → Bool := fun i => decide (1 ≤ H * u i)
    let v : Fin q → ℝ := fun i => if s i then (H * u i - 1) / (H - 1) else (H * u i) / (H - 1)
    have hv_int : v ∈ intrinsicInterior ℝ (unitCube q) := by
      rw [intrinsicInterior_unitCube]; intro i
      have hui := hu_cube i
      have hu_pos : 0 < u i := lt_of_le_of_ne hui.1 (Ne.symm (hu_0 i))
      have hu_lt1 : u i < 1 := lt_of_le_of_ne hui.2 (hu_1 i)
      have hHu_ne1 : H * u i ≠ 1 := fun h => hu_1H i (eq_div_of_mul_eq (by linarith) (by linarith))
      have hHu_neH1 : H * u i ≠ H - 1 := fun h => hu_H1 i (eq_div_of_mul_eq (by linarith) (by linarith))
      dsimp only [v, s]; simp only [Set.mem_Ioo]
      by_cases h1 : 1 ≤ H * u i
      · simp only [h1, decide_true, ↓reduceIte]
        have hgt1 : 1 < H * u i := lt_of_le_of_ne h1 (Ne.symm hHu_ne1)
        exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by nlinarith)⟩
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt1 : H * u i < 1 := not_le.mp h1
        exact ⟨div_pos (by nlinarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hcomb_eq : eR (cornerVec s) + (H - 1) • eR v = eH_aff u := by
      have hvec : cornerVec s + (H - 1) • v = H • u := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVec, v]
        cases s i
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact mul_div_cancel₀ _ (by linarith)
        · simp only [↓reduceIte]
          rw [mul_div_cancel₀ _ (by linarith)]; ring
      have h1 := eR.map_vadd 0 (cornerVec s); have h2 := eR.map_vadd 0 v; have h3 := eR.map_vadd 0 u
      simp only [vadd_eq_add, add_zero] at h1 h2 h3
      change eR (cornerVec s) + (H - 1) • eR v = H • eR u
      rw [h1, h2, h3]
      have hlin : eR.linear (cornerVec s) + (H - 1) • eR.linear v = H • eR.linear u := by
        rw [← map_smul, ← map_add, hvec, map_smul]
      calc (eR.linear (cornerVec s) + eR 0) + (H - 1) • (eR.linear v + eR 0)
          = (eR.linear (cornerVec s) + (H - 1) • eR.linear v) + H • eR 0 := by module
        _ = H • eR.linear u + H • eR 0 := by rw [hlin]
        _ = H • (eR.linear u + eR 0) := by module
    have hy_in_intPH : eH_aff u ∈ intrinsicInterior ℝ PH := by
      rw [← hQH_img, intrinsicInterior_image_of_injOn eH_aff heH_inj.injOn]
      exact ⟨u, hQH_int_eq.symm ▸ hu_in_int, rfl⟩
    have hw_in_intR : eR v ∈ intrinsicInterior ℝ R := by
      rw [← heR_img, intrinsicInterior_image_of_injOn eR heR_inj.injOn]
      exact ⟨v, hv_int, rfl⟩
    exact Set.disjoint_left.mp ((hcorners_excl eR heR_inj heR_img s).2 H hH_gt1 le_rfl)
      hy_in_intPH ⟨eR v, hw_in_intR, hcomb_eq⟩
  exact ⟨zQ, hzQ_comp, hq_12, hP_dim, hR_dim, hR_par, hb_lt_half, hcorners_excl⟩

/-- **Section 5.3 Half-Width Gap (Abstract & Eq. (5.1)):** In a four-level `d`-polytope (`d ≥ 3`)
without triangular two-faces whose proper positive-dimensional faces satisfy Hadwiger's bound with
parallelotope equality, if `B = {t = 0}` is an unpaired facet with normalized slack `t : K → [0, 1]`
taking four vertex values `0 < a < b < 1` and `1 / 2 ≤ b`, then `I(K) < 2^d` (equivalently, any
putative non-parallelotope counterexample with `I(K) ≥ 2^d` satisfies `b < 1 / 2` at every
unpaired facet). -/
theorem half_width_gap_unpaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
    illuminationNumber K < 2 ^ (affineDim K) := by
  by_contra hnot
  have hBig : 2 ^ (affineDim K) ≤ illuminationNumber K := Nat.le_of_not_lt hnot
  have h1_mem : (1 : ℝ) ∈ t '' K := ht.symm ▸ ⟨zero_le_one, le_rfl⟩
  rcases h1_mem with ⟨p₀, hp₀K, hp₀t⟩
  obtain ⟨_, _, _, _, _, _, hb_lt, _⟩ :=
    unpaired_facet_quotient_structure hPoly hd h4 hNoTri hIH hBig t ht hB hC_unpaired
      ha0 hab hb1 hvals hva hvb ⟨hp₀K, hp₀t⟩
  linarith

/-- Every proper exposed face of a positive-dimensional polytope is contained in some facet. -/
private lemma exists_facet_superset_of_proper_exposedFace {K F : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) (hF : IsExposedFace K F) (hFne : F ≠ K) :
    ∃ H : Set E, IsFacet K H ∧ F ⊆ H := by
  classical
  have hFpoly : IsPolytope F := hF.isPolytope hPoly
  have hFbody : IsConvexBody F := hFpoly.isConvexBody hF.2.1
  have hKne : K.Nonempty := nonempty_of_pos_dim hd
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set E := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet K (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {H : Set E | IsFacet K H} ⊆ Set.range Hlist := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
  choose φ hφ using fun j => (hH_isFacet j).2.2.2.1
  have hKeq := polytope_eq_inter_facets hPoly hd Hlist hH_all φ
    (fun j => ⟨hH_isFacet j, (hφ j).1, (hφ j).2⟩)
  -- Pick x₀ ∈ intrinsicInterior ℝ F (if dim F ≥ 1) or the unique point of F (if dim F = 0)!
  have hx₀_ex : ∃ x₀ ∈ F, ∀ ψ : E →ᵃ[ℝ] ℝ, (∀ z ∈ F, 0 ≤ ψ z) → ψ x₀ = 0 → ∀ z ∈ F, ψ z = 0 := by
    by_cases hF0 : affineDim F = 0
    · obtain ⟨x₀, hx₀⟩ := hF.2.1
      refine ⟨x₀, hx₀, fun ψ _ h0 z hz => ?_⟩
      have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hF0
      have hsub := vsub_mem_vectorSpan ℝ hz hx₀
      rw [hbot, Submodule.mem_bot] at hsub
      have : z = x₀ := sub_eq_zero.mp hsub
      rw [this, h0]
    · obtain ⟨x₀, hx₀_int⟩ := hFbody.intrinsicInterior_nonempty
      have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀_int
      refine ⟨x₀, hx₀F, fun ψ hψ_nn h0 z hz => ?_⟩
      by_contra hne
      have hnc : ∃ a ∈ F, ∃ b ∈ F, ψ.linear a ≠ ψ.linear b :=
        ⟨z, hz, x₀, hx₀F, fun hEq => hne (by
          have h1 := ψ.linearMap_vsub z x₀; simp only [vsub_eq_sub, map_sub, hEq, sub_self, h0, sub_zero] at h1
          exact h1.symm)⟩
      obtain ⟨w, hwF, hlt⟩ := fl_linear_strict_on_int (K := F) (f := ψ.linear) hx₀_int hnc
      have h1 := ψ.linearMap_vsub w x₀; simp only [vsub_eq_sub, map_sub, h0, sub_zero] at h1
      linarith [hψ_nn w hwF]
  obtain ⟨x₀, hx₀F, hx₀_van⟩ := hx₀_ex
  -- Since F is a proper exposed face, x₀ ∉ intrinsicInterior ℝ K, so some facet slack φ j vanishes at x₀!
  have hx₀_not_int : x₀ ∉ intrinsicInterior ℝ K := fun hx_int => by
    rcases hF.2.2 with ⟨ψ, hψ_nn, hF_eq⟩
    have hψ0 : ψ x₀ = 0 := (hF_eq ▸ hx₀F).2
    have hex_out : ∃ z ∈ K, z ∉ F := by
      by_contra hall; push Not at hall; exact hFne (Set.Subset.antisymm hF.1 hall)
    obtain ⟨z, hzK, hzF⟩ := hex_out
    have hψz : ψ z ≠ 0 := fun h0 => hzF (hF_eq.symm ▸ ⟨hzK, h0⟩)
    have hnc : ∃ a ∈ K, ∃ b ∈ K, ψ.linear a ≠ ψ.linear b :=
      ⟨z, hzK, x₀, hF.1 hx₀F, fun hEq => hψz (by
        have h1 := ψ.linearMap_vsub z x₀; simp only [vsub_eq_sub, map_sub, hEq, sub_self, hψ0, sub_zero] at h1
        exact h1.symm)⟩
    obtain ⟨w, hwK, hlt⟩ := fl_linear_strict_on_int (K := K) (f := ψ.linear) hx_int hnc
    have h1 := ψ.linearMap_vsub w x₀; simp only [vsub_eq_sub, map_sub, hψ0, sub_zero] at h1
    linarith [hψ_nn w hwK]
  have hex_j : ∃ j : Fin Hfin.card, φ j x₀ = 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ j, 0 < φ j x₀ := fun j => lt_of_le_of_ne ((hφ j).1 x₀ (hF.1 hx₀F)) (Ne.symm (hall j))
    apply hx₀_not_int
    rw [mem_intrinsicInterior]
    refine ⟨⟨x₀, subset_affineSpan ℝ K (hF.1 hx₀F)⟩, ?_, rfl⟩
    let U : Set (affineSpan ℝ K) := ⋂ j : Fin Hfin.card, {p | 0 < φ j p.1}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j =>
      isOpen_Ioi.preimage ((φ j).continuous_of_finiteDimensional.comp continuous_subtypeVal)
    have hU_sub : U ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := fun p hp => by
      have hp1 : p.1 ∈ K := by
        have hmem : p.1 ∈ {x ∈ affineSpan ℝ K | ∀ j : Fin Hfin.card, 0 ≤ φ j x} :=
          ⟨p.2, fun j => le_of_lt (Set.mem_iInter.mp hp j)⟩
        rwa [← hKeq] at hmem
      exact hp1
    exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hpos)
  obtain ⟨j, hj0⟩ := hex_j
  refine ⟨Hlist j, hH_isFacet j, fun z hzF => ?_⟩
  exact (hφ j).2.symm ▸ ⟨hF.1 hzF, hx₀_van (φ j) (fun w hw => (hφ j).1 w (hF.1 hw)) hj0 z hzF⟩

/-- Every facet `G` of a parallelotope `F` (`affineDim F = p ≥ 1`) is a parallelotope (when `p ≥ 2`)
and has a parallel translate `G + w₀ ⊆ F` such that every vertex of `F` lies in `G ∪ (· + w₀) '' G`. -/
private lemma parallelotope_facet_is_parallelotope_and_translate {F G : Set E}
    (hFpar : IsParallelotope F) (hG : IsFacet F G) :
    (2 ≤ affineDim F → IsParallelotope G) ∧
      ∃ w₀ : E, (∀ x ∈ G, x + w₀ ∈ F) ∧
        ∀ v, IsVertex F v → v ∈ G ∨ ∃ u ∈ G, v = u + w₀ := by
  classical
  set p := affineDim F
  rcases hFpar with ⟨e, he_inj, he_img⟩
  rcases hG with ⟨hGF, hGne, hGneF, ⟨φ, hφ_nn, hG_eq⟩, hGdim⟩
  -- Pull φ back to φ' = φ ∘ e on unitCube p!
  let φ' : (Fin p → ℝ) →ᵃ[ℝ] ℝ := φ.comp e
  have hφ'_nn : ∀ u ∈ unitCube p, 0 ≤ φ' u := fun u hu => hφ_nn (e u) (he_img.le ⟨u, hu, rfl⟩)
  let c : Fin p → ℝ := fun i => φ'.linear (Pi.single i 1)
  have hφ'_lin : ∀ u : Fin p → ℝ, φ'.linear u = ∑ i : Fin p, c i * u i := fun u => by
    have hu : u = ∑ i : Fin p, u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  -- Minimum of φ' on unitCube p is attained at uMin i := if 0 ≤ c i then 0 else 1, and equals 0!
  let uMin : Fin p → ℝ := fun i => if 0 ≤ c i then 0 else 1
  have huMin_cube : uMin ∈ unitCube p := fun i => by dsimp only [uMin]; split_ifs <;> simp
  have hφ'_min : ∀ u ∈ unitCube p, φ' u - φ' uMin = ∑ i : Fin p, |c i| * (if 0 ≤ c i then u i else 1 - u i) := fun u hu => by
    have h1 := φ'.linearMap_vsub u uMin; simp only [vsub_eq_sub] at h1
    rw [← h1, hφ'_lin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, uMin]
    by_cases hci : 0 ≤ c i
    · simp only [hci, ↓reduceIte, sub_zero, abs_of_nonneg hci]
    · simp only [hci, ↓reduceIte, abs_of_neg (not_le.mp hci)]; ring
  have hφ'_uMin0 : φ' uMin = 0 := by
    obtain ⟨xG, hxG⟩ := hGne
    rcases he_img.symm.le (hGF hxG) with ⟨uG, huG, rfl⟩
    have h0 : φ' uG = 0 := (hG_eq ▸ hxG).2
    have hdiff_nn : 0 ≤ φ' uG - φ' uMin := by
      rw [hφ'_min uG huG]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) ?_
      have := huG i; split_ifs <;> linarith [this.1, this.2]
    linarith [hφ'_nn uMin huMin_cube]
  have hG_pre : e ⁻¹' G = {u ∈ unitCube p | ∀ i : Fin p, c i ≠ 0 → u i = uMin i} := by
    ext u; simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro huG
      rcases he_img.symm.le (hGF huG) with ⟨u', hu', hEq⟩
      have hu_cube : u ∈ unitCube p := (he_inj hEq) ▸ hu'
      have h0 : ∑ i : Fin p, |c i| * (if 0 ≤ c i then u i else 1 - u i) = 0 := by
        rw [← hφ'_min u hu_cube, hφ'_uMin0, sub_zero]; exact (hG_eq ▸ huG).2
      refine ⟨hu_cube, fun i hci => ?_⟩
      have hterm0 : |c i| * (if 0 ≤ c i then u i else 1 - u i) = 0 := by
        have hle := Finset.single_le_sum (f := fun j => |c j| * (if 0 ≤ c j then u j else 1 - u j))
          (fun j _ => mul_nonneg (abs_nonneg (c j))
            (show 0 ≤ (if 0 ≤ c j then u j else 1 - u j) by have := hu_cube j; split_ifs <;> linarith [this.1, this.2])) (Finset.mem_univ i)
        have hnn := mul_nonneg (abs_nonneg (c i))
          (show 0 ≤ (if 0 ≤ c i then u i else 1 - u i) by have := hu_cube i; split_ifs <;> linarith [this.1, this.2])
        linarith
      have hfac0 := (mul_eq_zero.mp hterm0).resolve_left (abs_ne_zero.mpr hci)
      dsimp only [uMin]; split_ifs at hfac0 ⊢ <;> linarith
    · rintro ⟨hu_cube, hall⟩
      have h0 : φ' u = 0 := by
        have hsub : φ' u - φ' uMin = 0 := by
          rw [hφ'_min u hu_cube]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hci : c i = 0
          · simp [hci]
          · rw [hall i hci]; by_cases hc0 : 0 ≤ c i <;> simp [uMin, hc0]
        linarith
      exact hG_eq.symm ▸ ⟨he_img.le ⟨u, hu_cube, rfl⟩, h0⟩
  -- Count nonzero coordinates S_nz := {i | c i ≠ 0}; since affineDim G = p - 1, S_nz.card = 1!
  let S_nz : Finset (Fin p) := Finset.univ.filter fun i => c i ≠ 0
  have hS_ne : S_nz.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hGneF; apply Set.Subset.antisymm hGF
    intro x hx; rcases he_img.symm.le hx with ⟨u, hu, rfl⟩
    have : u ∈ e ⁻¹' G := hG_pre.symm ▸ ⟨hu, fun i hci => by
      have : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      rw [hE] at this; exact False.elim (Finset.notMem_empty _ this)⟩
    exact this
  have hS_card1 : S_nz.card = 1 := by
    have hpre_img : e '' (e ⁻¹' G) = G := Set.image_preimage_eq_iff.mpr
      (Set.Subset.trans hGF (he_img.symm.le.trans (Set.image_subset_range _ _)))
    have hpre_dim : affineDim (e ⁻¹' G) = affineDim G := by
      have := affineDim_image_of_injOn e he_inj.injOn (K := e ⁻¹' G); rw [hpre_img] at this; exact this.symm
    have hvec_le : vectorSpan ℝ (e ⁻¹' G) ≤ Submodule.span ℝ ((Finset.univ \ S_nz).image (fun i : Fin p => Pi.single i (1 : ℝ)) : Set (Fin p → ℝ)) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [hG_pre] at hu hv
      have hdecomp : u - v = ∑ i ∈ Finset.univ \ S_nz, (u i - v i) • Pi.single i (1 : ℝ) := by
        ext j; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_sdiff, Finset.mem_univ, true_and, S_nz, Finset.mem_filter, not_not]
        by_cases hcj : c j = 0
        · simp [hcj]
        · simp [hcj, hu.2 j hcj, hv.2 j hcj]
      change u - v ∈ _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
    have hdim_le : affineDim (e ⁻¹' G) ≤ p - S_nz.card := by
      have h1 := Submodule.finrank_mono hvec_le
      have h2 : Module.finrank ℝ (Submodule.span ℝ ((Finset.univ \ S_nz).image (fun i : Fin p => Pi.single i (1 : ℝ)) : Set (Fin p → ℝ))) ≤
          ((Finset.univ \ S_nz).image (fun i : Fin p => Pi.single i (1 : ℝ))).card := finrank_span_finset_le_card _
      have h3 : ((Finset.univ \ S_nz).image (fun i : Fin p => Pi.single i (1 : ℝ))).card ≤ (Finset.univ \ S_nz).card := Finset.card_image_le
      have h4 : (Finset.univ \ S_nz).card = p - S_nz.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      exact le_trans h1 (le_trans h2 (le_trans h3 (le_of_eq h4)))
    have hpos : 1 ≤ S_nz.card := Finset.card_pos.mpr hS_ne
    have hSle : S_nz.card ≤ p := by
      have := Finset.card_le_univ S_nz; rwa [Fintype.card_fin] at this
    have hdim_le' : affineDim G ≤ p - S_nz.card := hpre_dim ▸ hdim_le
    have hGdim' : affineDim G + 1 = p := hGdim
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hS_card1
  have hG_pre_i₀ : e ⁻¹' G = {u ∈ unitCube p | u i₀ = uMin i₀} := by
    rw [hG_pre]; ext u; simp only [Set.mem_setOf_eq, and_congr_right_iff]
    intro _
    constructor
    · intro h; have hi0 : i₀ ∈ S_nz := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      exact h i₀ (Finset.mem_filter.mp hi0).2
    · intro h i hci
      have : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      rw [hi₀_eq, Finset.mem_singleton] at this; rw [this]; exact h
  constructor
  · intro hp2
    have hGdim_pos : 1 ≤ affineDim G := by dsimp only [p] at hp2; omega
    have hdim_eq : affineDim G + 1 = p := hGdim
    let i₀' : Fin (affineDim G + 1) := ⟨i₀.val, by omega⟩
    let castG : (Fin (affineDim G + 1) → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (finCongr hdim_eq).symm
    let ins : (Fin (affineDim G) → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
      { toFun := fun x => castG (Fin.insertNth (α := fun _ => ℝ) i₀' (uMin i₀) x)
        linear :=
          { toFun := fun x => castG (Fin.insertNth (α := fun _ => ℝ) i₀' 0 x)
            map_add' := fun x y => by rw [← map_add]; congr 1; ext j; refine Fin.succAboveCases i₀' (by simp) (fun r => by simp) j
            map_smul' := fun r x => by rw [← map_smul]; congr 1; ext j; refine Fin.succAboveCases i₀' (by simp) (fun q => by simp) j }
        map_vadd' := fun x v => by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
          congr 1; ext j; refine Fin.succAboveCases i₀' (by simp) (fun q => by simp [add_comm]) j }
    have hins_inj : Function.Injective ins := fun x y hEq => by
      have h1 := castG.injective hEq
      ext q; have := congrFun h1 (i₀'.succAbove q); simpa using this
    refine ⟨e.comp ins, he_inj.comp hins_inj, ?_⟩
    have hins_img : ins '' unitCube (affineDim G) = e ⁻¹' G := by
      rw [hG_pre_i₀]; ext u; simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j => ?_, ?_⟩
        · change Fin.insertNth (α := fun _ => ℝ) i₀' (uMin i₀) x ((finCongr hdim_eq).symm j) ∈ Set.Icc 0 1
          refine Fin.succAboveCases i₀' ?_ ?_ ((finCongr hdim_eq).symm j)
          · simpa using huMin_cube i₀
          · intro q; simpa using hx q
        · have hcast_i₀ : (finCongr hdim_eq).symm i₀ = i₀' := Fin.ext (by simp [i₀', Fin.val_cast])
          change Fin.insertNth (α := fun _ => ℝ) i₀' (uMin i₀) x ((finCongr hdim_eq).symm i₀) = uMin i₀
          rw [hcast_i₀, Fin.insertNth_apply_same]
      · rintro ⟨hu, hui₀⟩
        let x : Fin (affineDim G) → ℝ := Fin.removeNth i₀' (castG.symm u)
        refine ⟨x, fun q => ?_, ?_⟩
        · dsimp only [x, Fin.removeNth]; exact hu _
        · change castG (Fin.insertNth (α := fun _ => ℝ) i₀' (uMin i₀) x) = u
          apply castG.symm.injective; rw [castG.symm_apply_apply]
          ext j; refine Fin.succAboveCases i₀' ?_ ?_ j
          · simp only [Fin.insertNth_apply_same]
            have hcast_i₀ : (finCongr hdim_eq) i₀' = i₀ := Fin.ext (by simp [i₀', Fin.val_cast])
            change uMin i₀ = u ((finCongr hdim_eq) i₀'); rw [hcast_i₀]; exact hui₀.symm
          · intro q; simp [x, Fin.removeNth]
    change (e ∘ ins) '' unitCube (affineDim G) = G
    rw [Set.image_comp, hins_img, Set.image_preimage_eq_iff.mpr (Set.Subset.trans hGF (he_img.symm.le.trans (Set.image_subset_range _ _)))]
  · -- Produce w₀ = e.linear (if uMin i₀ = 0 then Pi.single i₀ 1 else -Pi.single i₀ 1)!
    let step : Fin p → ℝ := if 0 ≤ c i₀ then Pi.single i₀ 1 else -Pi.single i₀ 1
    let w₀ : E := e.linear step
    refine ⟨w₀, fun x hxG => ?_, fun v hvF => ?_⟩
    · rcases he_img.symm.le (hGF hxG) with ⟨u, hu, rfl⟩
      have hui₀ : u i₀ = uMin i₀ := (hG_pre_i₀ ▸ (show u ∈ e ⁻¹' G from hxG)).2
      have hEq : e u + w₀ = e (u + step) := by
        have := e.map_vadd u step; simp only [vadd_eq_add] at this; rw [add_comm u step, this, add_comm]
      rw [hEq]; apply he_img.le; refine ⟨u + step, fun j => ?_, rfl⟩
      by_cases hj : j = i₀
      · subst hj; simp only [Pi.add_apply, hui₀, uMin, step]
        split_ifs <;> simp
      · have h0 : step j = 0 := by dsimp only [step]; split_ifs <;> simp [Pi.single_eq_of_ne hj]
        simp only [Pi.add_apply, h0, add_zero]; exact hu j
    · -- Every vertex v of F = e '' unitCube p has form e (cornerVec s)!
      rcases he_img.symm.le hvF.1 with ⟨u, hu, rfl⟩
      have hui₀_01 : u i₀ = 0 ∨ u i₀ = 1 := by
        by_contra hnot; push Not at hnot
        have hu_pos : 0 < u i₀ := lt_of_le_of_ne (hu i₀).1 (Ne.symm hnot.1)
        have hu_lt1 : u i₀ < 1 := lt_of_le_of_ne (hu i₀).2 hnot.2
        let δ := min (u i₀) (1 - u i₀) / 2
        have hδ : 0 < δ := half_pos (lt_min hu_pos (sub_pos.mpr hu_lt1))
        let u1 : Fin p → ℝ := u + δ • Pi.single i₀ 1
        let u2 : Fin p → ℝ := u - δ • Pi.single i₀ 1
        have hu1 : u1 ∈ unitCube p := fun j => by
          by_cases hj : j = i₀
          · subst hj; simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Set.mem_Icc]
            have : δ ≤ (1 - u j) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            exact ⟨by linarith, by linarith⟩
          · simp only [u1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]; exact hu j
        have hu2 : u2 ∈ unitCube p := fun j => by
          by_cases hj : j = i₀
          · subst hj; simp only [u2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Set.mem_Icc]
            have : δ ≤ u j / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            exact ⟨by linarith, by linarith⟩
          · simp only [u2, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, sub_zero]; exact hu j
        have hseg : e u ∈ openSegment ℝ (e u1) (e u2) := by
          refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          have hmid : ((1 : ℝ) / 2) • u1 + ((1 : ℝ) / 2) • u2 = u := by dsimp only [u1, u2]; module
          have hline : ((1 : ℝ) / 2) • e u1 + ((1 : ℝ) / 2) • e u2 = e (((1 : ℝ) / 2) • u1 + ((1 : ℝ) / 2) • u2) := by
            have h1 := e.apply_lineMap u1 u2 ((1 : ℝ) / 2)
            rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h1
            have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            rw [this] at h1; exact h1.symm
          rw [hline, hmid]
        have hEq := hvF.2 (he_img.le ⟨u1, hu1, rfl⟩) (he_img.le ⟨u2, hu2, rfl⟩) hseg
        have := congrFun (he_inj hEq) i₀
        simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at this; linarith
      by_cases hmatch : u i₀ = uMin i₀
      · left; exact show u ∈ e ⁻¹' G from hG_pre_i₀.symm ▸ ⟨hu, hmatch⟩
      · right
        let u' : Fin p → ℝ := u - step
        have hu'_cube : u' ∈ unitCube p := fun j => by
          by_cases hj : j = i₀
          · subst hj; simp only [u', Pi.sub_apply, step, uMin] at hmatch ⊢
            rcases hui₀_01 with h0 | h1
            · by_cases hci : 0 ≤ c j <;> simp [h0, hci] at hmatch ⊢
            · by_cases hci : 0 ≤ c j <;> simp [h1, hci] at hmatch ⊢
          · have h0 : step j = 0 := by dsimp only [step]; split_ifs <;> simp [Pi.single_eq_of_ne hj]
            simp only [u', Pi.sub_apply, h0, sub_zero]; exact hu j
        have hu'_i₀ : u' i₀ = uMin i₀ := by
          simp only [u', Pi.sub_apply, step, uMin] at hmatch ⊢
          rcases hui₀_01 with h0 | h1
          · by_cases hci : 0 ≤ c i₀ <;> simp [h0, hci] at hmatch ⊢
          · by_cases hci : 0 ≤ c i₀ <;> simp [h1, hci] at hmatch ⊢
        have hu'G : e u' ∈ G := show u' ∈ e ⁻¹' G from hG_pre_i₀.symm ▸ ⟨hu'_cube, hu'_i₀⟩
        refine ⟨e u', hu'G, ?_⟩
        have := e.map_vadd u' step; simp only [vadd_eq_add, u'] at this; rw [add_comm step (u - step), sub_add_cancel] at this; rw [this, add_comm]

/-- A non-parallelotope polytope whose two-faces are all centrally symmetric satisfies `I(K) < 2^d`. -/
private lemma zonotope_strict_illum_of_not_parallelotope {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) (hNotPar : ¬ IsParallelotope K)
    (hSym : ∀ F, IsTwoFace K F → IsCentrallySymmetric F) :
    illuminationNumber K < 2 ^ (affineDim K) := by
  classical
  let d := affineDim K
  have hKne : K.Nonempty := nonempty_of_pos_dim hd
  obtain ⟨c, n, g, hK_zono⟩ := lemma_4_3_zonotope hPoly hd hSym
  -- Every g i lies in vectorSpan ℝ K, and range g spans vectorSpan ℝ K!
  have hg_mem : ∀ i : Fin n, g i ∈ vectorSpan ℝ K := fun i => by
    have hcK : c ∈ K := hK_zono ▸ ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hcgK : c + g i ∈ K := hK_zono ▸ ⟨fun j => if j = i then 1 else 0,
      fun j => by by_cases h : j = i <;> simp [h], by simp⟩
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hcgK hcK
  have hspan_eq : Submodule.span ℝ (Set.range fun i : Fin n => (⟨g i, hg_mem i⟩ : vectorSpan ℝ K)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨v, hv⟩ _
    have hsub : vectorSpan ℝ K ≤ Submodule.span ℝ (Set.range g) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases (hK_zono ▸ hx) with ⟨tx, _, rfl⟩
      rcases (hK_zono ▸ hy) with ⟨ty, _, rfl⟩
      change (c + ∑ i, tx i • g i) - (c + ∑ i, ty i • g i) ∈ _
      have hEq : (c + ∑ i, tx i • g i) - (c + ∑ i, ty i • g i) = ∑ i, (tx i - ty i) • g i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
      rw [hEq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hle_K : Submodule.span ℝ (Set.range g) ≤ vectorSpan ℝ K :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg_mem i)
    have hmem_map : v ∈ Submodule.map (vectorSpan ℝ K).subtype
        (Submodule.span ℝ (Set.range fun i : Fin n => (⟨g i, hg_mem i⟩ : vectorSpan ℝ K))) := by
      rw [Submodule.map_span]
      have himg : (vectorSpan ℝ K).subtype '' (Set.range fun i : Fin n => (⟨g i, hg_mem i⟩ : vectorSpan ℝ K)) = Set.range g := by
        ext x; simp
      rw [himg]; exact hsub hv
    rcases Submodule.mem_map.mp hmem_map with ⟨⟨u, hu⟩, hmem, huv⟩
    have hEq : (⟨u, hu⟩ : vectorSpan ℝ K) = ⟨v, hv⟩ := Subtype.ext huv
    exact hEq ▸ hmem
  -- Extract a basis of vectorSpan ℝ K from the generators g i!
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℝ (Set.range fun i : Fin n => (⟨g i, hg_mem i⟩ : vectorSpan ℝ K))
  rw [hspan_eq] at hs_span
  let Bs := Module.Basis.mk hs_ind (by rw [Subtype.range_coe]; exact le_of_eq hs_span.symm)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  haveI : Fintype s := hs_fin.fintype
  have hs_card : Fintype.card s = d := by
    have := Module.finrank_eq_card_basis Bs; exact this.symm
  let eS : Fin d ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hpick : ∀ k : Fin d, ∃ i : Fin n, (⟨g i, hg_mem i⟩ : vectorSpan ℝ K) = (eS k).1 := fun k =>
    hs_sub (eS k).2
  choose idx hidx using hpick
  have hidx_inj : Function.Injective idx := fun k₁ k₂ hEq => by
    have h1 : (eS k₁).1 = (eS k₂).1 := (hidx k₁).symm.trans ((congrArg (fun i => (⟨g i, hg_mem i⟩ : vectorSpan ℝ K)) hEq).trans (hidx k₂))
    exact eS.injective (Subtype.ext h1)
  let B : Module.Basis (Fin d) ℝ (vectorSpan ℝ K) := Bs.reindex eS.symm
  have hB_apply : ∀ k : Fin d, B k = ⟨g (idx k), hg_mem (idx k)⟩ := fun k => by
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, Bs, Module.Basis.coe_mk]
    exact (hidx k).symm
  let Ψ : (Fin d → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun u => c + (B.equivFun.symm u).1
      linear := (vectorSpan ℝ K).subtype.comp B.equivFun.symm.toLinearMap
      map_vadd' := fun u v => by simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, map_add, Submodule.coe_add]; abel }
  have hΨ_inj : Function.Injective Ψ := fun u₁ u₂ hEq => by
    have h1 : (B.equivFun.symm u₁).1 = (B.equivFun.symm u₂).1 := add_left_cancel hEq
    exact B.equivFun.symm.injective (Subtype.ext h1)
  -- Split K = Ψ '' (unitCube d + C₀), where C₀ is the zonotope of remaining generators!
  let remIdx : Finset (Fin n) := Finset.univ \ (Finset.univ.image idx)
  let C₀ : Set (Fin d → ℝ) :=
    {y | ∃ t : Fin n → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧
      y = ∑ j ∈ remIdx, t j • B.equivFun ⟨g j, hg_mem j⟩}
  have hC₀_body : IsConvexBody C₀ := by
    let φC : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun t => ∑ j ∈ remIdx, t j • B.equivFun ⟨g j, hg_mem j⟩
        map_add' := fun t₁ t₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r t => by simp [Finset.smul_sum, smul_smul] }
    have hEq : C₀ = φC '' unitCube n := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [hEq]
    exact ⟨(isConvexBody_unitCube n).1.linear_image φC,
      (isConvexBody_unitCube n).2.1.image φC.continuous_of_finiteDimensional,
      (isConvexBody_unitCube n).2.2.image φC⟩
  let K' : Set (Fin d → ℝ) := (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => xy.1 + xy.2) '' (unitCube d ×ˢ C₀)
  have hΨ_img : Ψ '' K' = K := by
    rw [hK_zono]; ext x; constructor
    · rintro ⟨_, ⟨⟨u, y⟩, ⟨hu, ⟨t, ht, rfl⟩⟩, rfl⟩, rfl⟩
      let tAll : Fin n → ℝ := fun j =>
        if h : ∃ k : Fin d, idx k = j then u (Classical.choose h) else t j
      refine ⟨tAll, fun j => by dsimp only [tAll]; split_ifs with h; exact hu _; exact ht j, ?_⟩
      have hsplit : (Finset.univ : Finset (Fin n)) = Finset.univ.image idx ∪ remIdx := by
        ext j; simp [remIdx, em]
      have hdisj : Disjoint (Finset.univ.image idx) remIdx := Finset.disjoint_sdiff
      have hsum_K : ∑ j : Fin n, tAll j • g j = (B.equivFun.symm (u + ∑ j ∈ remIdx, t j • B.equivFun ⟨g j, hg_mem j⟩)).1 := by
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun k₁ _ k₂ _ h => hidx_inj h),
          map_add, Submodule.coe_add]
        congr 1
        · have h1 : B.equivFun.symm u = ∑ k : Fin d, u k • B k := by
            rw [Module.Basis.equivFun_symm_apply]
          rw [h1]; change _ = (vectorSpan ℝ K).subtype _; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hex : ∃ k' : Fin d, idx k' = idx k := ⟨k, rfl⟩
          have hch : Classical.choose hex = k := hidx_inj (Classical.choose_spec hex)
          simp only [tAll, dif_pos hex, hch, hB_apply]; rfl
        · rw [map_sum]; change _ = (vectorSpan ℝ K).subtype _; rw [map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hnot : ¬ ∃ k : Fin d, idx k = j := by
            intro ⟨k, hk⟩
            have : j ∈ Finset.univ.image idx := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
            exact (Finset.mem_sdiff.mp hj).2 this
          simp only [tAll, dif_neg hnot, map_smul, LinearEquiv.symm_apply_apply]; rfl
      change c + (B.equivFun.symm (u + ∑ j ∈ remIdx, t j • B.equivFun ⟨g j, hg_mem j⟩)).1 = c + ∑ j, tAll j • g j
      rw [hsum_K]
    · rintro ⟨t, ht, rfl⟩
      let u : Fin d → ℝ := fun k => t (idx k)
      let y : Fin d → ℝ := ∑ j ∈ remIdx, t j • B.equivFun ⟨g j, hg_mem j⟩
      refine ⟨u + y, ⟨(u, y), ⟨fun k => ht (idx k), ⟨t, ht, rfl⟩⟩, rfl⟩, ?_⟩
      have hsplit : (Finset.univ : Finset (Fin n)) = Finset.univ.image idx ∪ remIdx := by
        ext j; simp [remIdx, em]
      have hdisj : Disjoint (Finset.univ.image idx) remIdx := Finset.disjoint_sdiff
      change c + (B.equivFun.symm (u + y)).1 = c + ∑ j, t j • g j
      congr 1
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun k₁ _ k₂ _ h => hidx_inj h),
        map_add, Submodule.coe_add]
      congr 1
      · rw [Module.Basis.equivFun_symm_apply]; change (vectorSpan ℝ K).subtype _ = _; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [u, hB_apply]
      · dsimp only [y]; rw [map_sum]; change (vectorSpan ℝ K).subtype _ = _; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [map_smul]
  have hK'_body : IsConvexBody K' := by
    let addM : (Fin d → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _
    have hEq : K' = addM '' (unitCube d ×ˢ C₀) := rfl
    rw [hEq]
    exact ⟨((isConvexBody_unitCube d).1.prod hC₀_body.1).linear_image addM,
      ((isConvexBody_unitCube d).2.1.prod hC₀_body.2.1).image addM.continuous_of_finiteDimensional,
      ((isConvexBody_unitCube d).2.2.prod hC₀_body.2.2).image addM⟩
  have hK'_dim : affineDim K' = d := by
    have := affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := K'); rw [hΨ_img] at this; exact this.symm
  have hK'_notPar : ¬ IsParallelotope K' := fun hPar =>
    hNotPar (hΨ_img ▸ (isParallelotope_image_of_injOn Ψ hΨ_inj.injOn).mpr hPar)
  have hK'_orth : HasUniversalOrthantIllum K' :=
    lemma_2_3_minkowski_sum hd (isParallelotope_unitCube d) (affineDim_unitCube d) hC₀_body
  have hK'_le : illuminationNumber K' ≤ 2 ^ d - 1 :=
    lemma_2_3 hd hK'_body hK'_dim hK'_orth hK'_notPar
  have hI_eq : illuminationNumber K = illuminationNumber K' := by
    rw [← hΨ_img]; exact illuminationNumber_image_of_injOn Ψ hΨ_inj.injOn
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  dsimp only [d] at *; omega

set_option maxHeartbeats 1600000 in
/-- **Theorem 1.1 (`\label{thm:four-level}`):** Four-level `d`-polytopes without triangular
two-faces satisfy Hadwiger's illumination conjecture with parallelotope equality. -/
theorem theorem_1_1_proof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  classical
  -- Strong induction on d := affineDim K (generalizing K)!
  suffices hmain : ∀ n : ℕ, ∀ (K : Set E), IsPolytope K → 1 ≤ affineDim K → affineDim K = n →
      IsFourLevel K → HasNoTriangularTwoFace K →
      illuminationNumber K ≤ 2 ^ (affineDim K) ∧
        (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) from
    hmain (affineDim K) K hPoly hd rfl h4 hNoTri
  intro n
  induction n using Nat.strong_induction_on with
  | ind d ih =>
    intro K hPoly hd1 hdim h4 hNoTri
    -- Base cases d = 1 and d = 2, and parallelotope case for all d!
    by_cases hPar : IsParallelotope K
    · have hEq := illuminationNumber_of_isParallelotope hPar
      exact ⟨le_of_eq hEq, ⟨fun _ => hPar, fun _ => hEq⟩⟩
    · -- Since ¬ IsParallelotope K, it suffices to prove illuminationNumber K < 2 ^ affineDim K!
      suffices hlt : illuminationNumber K < 2 ^ (affineDim K) by
        exact ⟨le_of_lt hlt, ⟨fun hEq => by omega, fun h => absurd h hPar⟩⟩
      by_cases hd1' : d = 1
      · exact False.elim (hPar (isParallelotope_of_affineDim_one hPoly (hdim.trans hd1')))
      · by_cases hd2' : d = 2
        · have hle3 := lemma_2_1 hPoly (hdim.trans hd2') hPar
          rw [hdim, hd2']; norm_num at hle3 ⊢; omega
        · have hd3 : 3 ≤ affineDim K := by omega
          have hKne : K.Nonempty := nonempty_of_pos_dim hd1
          have hbody : IsConvexBody K := hPoly.isConvexBody hKne
          -- Induction hypothesis for all proper positive-dimensional exposed faces of K!
          have hIH : ∀ F, IsExposedFace K F → F ≠ K → 1 ≤ affineDim F →
              illuminationNumber F ≤ 2 ^ (affineDim F) ∧
                (illuminationNumber F = 2 ^ (affineDim F) ↔ IsParallelotope F) := fun F hF hFne hF1 => by
            have hFlt : affineDim F < d := by
              have hle : affineDim F ≤ affineDim K := Submodule.finrank_mono (vectorSpan_mono ℝ hF.1)
              have hne : affineDim F ≠ affineDim K := fun hEq => by
                rcases hF.2.2 with ⟨φ, hφ_nn, hF_eq⟩
                have hvec : vectorSpan ℝ F = vectorSpan ℝ K :=
                  Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hF.1) hEq
                obtain ⟨x₀, hx₀F⟩ := hF.2.1
                have hφ_van : ∀ v ∈ vectorSpan ℝ K, φ.linear v = 0 := fun v hv =>
                  affineMap_linear_eq_zero_of_const_on (c := 0) (fun _ h => (hF_eq ▸ h).2) v (hvec.symm ▸ hv)
                apply hFne; apply Set.Subset.antisymm hF.1; intro z hzK
                have h1 := φ.linearMap_vsub z x₀; simp only [vsub_eq_sub, (hF_eq ▸ hx₀F).2, sub_zero] at h1
                have h0 := hφ_van (z - x₀) (vsub_mem_vectorSpan ℝ hzK (hF.1 hx₀F))
                exact hF_eq.symm ▸ ⟨hzK, h1.symm.trans h0⟩
              omega
            exact ih (affineDim F) hFlt F (hF.isPolytope hPoly) hF1 rfl
              (hF.isKLevel hPoly h4) (hF.hasNoTriangularTwoFace hPoly hNoTri)
          -- Suppose for contradiction that 2^d ≤ illuminationNumber K!
          by_contra hnot_lt
          have hBig : 2 ^ (affineDim K) ≤ illuminationNumber K := Nat.le_of_not_lt hnot_lt
          let p := affineDim K - 1
          have h2d_eq : 2 ^ (affineDim K) = 2 ^ p + 2 ^ p := by
            have : affineDim K = p + 1 := by dsimp only [p]; omega
            rw [this, pow_succ]; omega
          have hV_fin : {v | IsVertex K v}.Finite := by
            rcases hPoly with ⟨S, rfl⟩; exact S.finite_toSet.subset extremePoints_convexHull_subset
          let V := hV_fin.toFinset
          have hV_eq : (V : Set E) = {v | IsVertex K v} := by ext x; simp [V, hV_fin.mem_toFinset]
          -- Helper: vertices of K lie in intrinsicFrontier ℝ K!
          have hver_front : ∀ v, IsVertex K v → v ∈ intrinsicFrontier ℝ K := fun v hv =>
            (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hv.1, fun hv_int => by
              obtain ⟨x₁, hx₁⟩ := hbody.intrinsicFrontier_nonempty hd1
              have hx₁K : x₁ ∈ K := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).1
              have hne : x₁ ≠ v := fun h => by rw [h] at hx₁; exact (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx₁).2 hv_int
              obtain ⟨δ, hδ_pos, hδ_mem⟩ := fl_exists_pos_add_smul_int hbody.1 hv_int
                (vsub_mem_vectorSpan ℝ hv.1 hx₁K)
              have hmem2 : v + δ • (v - x₁) ∈ K := intrinsicInterior_subset (hδ_mem δ hδ_pos le_rfl)
              have hseg : v ∈ openSegment ℝ x₁ (v + δ • (v - x₁)) :=
                ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
                  by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
                    have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
                    calc (δ / (1 + δ)) • x₁ + (1 / (1 + δ)) • (v + δ • (v - x₁))
                        = (1 / (1 + δ) + δ / (1 + δ)) • v + (δ / (1 + δ) - δ / (1 + δ)) • x₁ := by
                            rw [smul_add, smul_smul, smul_sub]; module
                      _ = v := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self (by linarith : (1 : ℝ) + δ ≠ 0), one_smul]⟩
              exact hne (hv.2 hx₁K hmem2 hseg)⟩
          -- Helper: proper exposed face lies in intrinsicFrontier ℝ K!
          have hexp_front : ∀ F, IsExposedFace K F → F ≠ K → F ⊆ intrinsicFrontier ℝ K := fun F hF hFne x hxF =>
            (intrinsicFrontier_eq_sdiff hbody.isClosed).symm ▸ ⟨hF.1 hxF, fun hx_int => by
              rcases hF.2.2 with ⟨φ, hφ_nn, hF_eq⟩
              have hφ0 : φ x = 0 := (hF_eq ▸ hxF).2
              obtain ⟨z, hzK, hzF⟩ : ∃ z ∈ K, z ∉ F := by
                by_contra h0; push Not at h0; exact hFne (Set.Subset.antisymm hF.1 h0)
              have hnc : ∃ a ∈ K, ∃ b ∈ K, φ.linear a ≠ φ.linear b :=
                ⟨z, hzK, x, hF.1 hxF, fun hEq => hzF (hF_eq.symm ▸ ⟨hzK, by
                  have h1 := φ.linearMap_vsub z x; simp only [vsub_eq_sub, map_sub, hEq, sub_self, hφ0, sub_zero] at h1
                  exact h1.symm⟩)⟩
              obtain ⟨w, hwK, hlt⟩ := fl_linear_strict_on_int (K := K) (f := φ.linear) hx_int hnc
              have h1 := φ.linearMap_vsub w x; simp only [vsub_eq_sub, map_sub, hφ0, sub_zero] at h1
              linarith [hφ_nn w hwK]⟩
          -- Helper: normalize any facet slack to t : K → [0, 1]!
          have hnorm_facet : ∀ B, IsFacet K B → ∃ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 ∧
              B = {x ∈ K | t x = 0} := fun B hB => by
            rcases hB.2.2.2.1 with ⟨φ, hφ_nn, hB_eq⟩
            obtain ⟨xMax, hxMaxK, hxMax⟩ := hbody.2.1.exists_isMaxOn hKne φ.continuous_of_finiteDimensional.continuousOn
            have hMpos : 0 < φ xMax := by
              obtain ⟨z, hzK, hzB⟩ : ∃ z ∈ K, z ∉ B := by
                by_contra h0; push Not at h0; exact hB.2.2.1 (Set.Subset.antisymm hB.1 h0)
              have hφz : 0 < φ z := lt_of_le_of_ne (hφ_nn z hzK) (fun h0 => hzB (hB_eq.symm ▸ ⟨hzK, h0.symm⟩))
              have hle : φ z ≤ φ xMax := hxMax hzK
              linarith
            let t : E →ᵃ[ℝ] ℝ := (φ xMax)⁻¹ • φ
            refine ⟨t, ?_, ?_⟩
            · apply Set.Subset.antisymm
              · rintro _ ⟨x, hxK, rfl⟩
                exact ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hφ_nn x hxK),
                  (inv_mul_le_one₀ hMpos).mpr (hxMax hxK)⟩
              · intro r ⟨hr0, hr1⟩
                obtain ⟨x0, hx0B⟩ := hB.2.1
                have hx0φ : φ x0 = 0 := (hB_eq ▸ hx0B).2
                let z := (1 - r) • x0 + r • xMax
                have hzK : z ∈ K := hbody.1 (hB.1 hx0B) hxMaxK (sub_nonneg.mpr hr1) hr0 (by ring)
                refine ⟨z, hzK, ?_⟩
                have hz_line : z = AffineMap.lineMap x0 xMax r := by
                  rw [AffineMap.lineMap_apply_module]
                have hφz : φ z = r * φ xMax := by
                  rw [hz_line, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hx0φ]; simp
                change (φ xMax)⁻¹ * φ z = r
                rw [hφz, mul_left_comm, inv_mul_cancel₀ (ne_of_gt hMpos), mul_one]
            · rw [hB_eq]; ext x; simp only [Set.mem_setOf_eq, and_congr_right_iff]
              intro _; change φ x = 0 ↔ (φ xMax)⁻¹ * φ x = 0
              exact (mul_eq_zero_iff_left (inv_ne_zero (ne_of_gt hMpos))).symm
          -- Helper: tilt cover of a facet A to cover A plus a single first-layer (or empty) set!
          have htilt_facet_first : ∀ (A : Set E) (s : E →ᵃ[ℝ] ℝ) (hs : s '' K = Set.Icc (0 : ℝ) 1)
              (hA : IsFacet K A) (hAeq : A = {x ∈ K | s x = 0})
              (S : Finset E) (hS_sub : ∀ x ∈ S, IsVertex K x ∧ 0 < s x ∧ s x < 1 ∧
                ∀ w, IsVertex K w → 0 < s w → s x ≤ s w),
              ∃ W_A : Finset E, W_A.card ≤ illuminationNumber A ∧
                IlluminatesSet K (W_A : Set E) A ∧ IlluminatesSet K (W_A : Set E) (S : Set E) := by
            intro A s hs hA hAeq S hS_sub
            have hAexp : IsExposedFace K A := ⟨hA.1, hA.2.1, hA.2.2.2.1⟩
            have hApoly : IsPolytope A := hAexp.isPolytope hPoly
            have hAbody : IsConvexBody A := hApoly.isConvexBody hA.2.1
            have hAdim : affineDim A = p := by have := hA.2.2.2.2; dsimp only [p]; omega
            obtain ⟨V_A, hVA_card, hVA_ill⟩ := exists_finset_illuminates_of_illuminationNumber hAbody (by omega)
            have hminA : minFace K s = A := by
              rw [hAeq]; ext x; simp only [minFace, Set.mem_setOf_eq]
              constructor
              · rintro ⟨hxK, hmin⟩
                obtain ⟨x0, hx0K, hx0s⟩ : (0 : ℝ) ∈ s '' K := hs.symm.le ⟨le_rfl, zero_le_one⟩
                have hle := hmin x0 hx0K; rw [hx0s] at hle
                have hge := (Set.mem_Icc.mp (hs.le ⟨x, hxK, rfl⟩)).1
                exact ⟨hxK, le_antisymm hle hge⟩
              · rintro ⟨hxK, hx0⟩; exact ⟨hxK, fun y hy => hx0.symm ▸ (Set.mem_Icc.mp (hs.le ⟨y, hy, rfl⟩)).1⟩
            obtain ⟨x1, hx1K, hx1s⟩ : (1 : ℝ) ∈ s '' K := hs.symm.le ⟨zero_le_one, le_rfl⟩
            have hVA_S : IlluminatesSet K (V_A : Set E) (S : Set E) := fun x hx => by
              obtain ⟨hxV, hsx0, hsx1, hfirst⟩ := hS_sub x (Finset.mem_coe.mp hx)
              obtain ⟨u, huA, _, hu_ill⟩ := first_layer_transfer_of_no_triangle hPoly (by omega) hNoTri s
                (fun z hz => (Set.mem_Icc.mp (hs.le ⟨z, hz, rfl⟩)).1)
                (fun z hz => (hAeq ▸ (hminA ▸ hz)).2) (hminA.symm ▸ hA) hxV hsx0 ⟨x1, hx1K, by linarith⟩ hfirst
              rw [hminA] at huA hu_ill
              have hu_fr : u ∈ intrinsicFrontier ℝ A := (intrinsicFrontier_eq_sdiff hAbody.isClosed).symm ▸
                ⟨huA.1, fun hu_int => by
                  obtain ⟨y1, hy1⟩ := hAbody.intrinsicFrontier_nonempty (by omega)
                  have hy1A : y1 ∈ A := (intrinsicFrontier_eq_sdiff hAbody.isClosed ▸ hy1).1
                  have hne : y1 ≠ u := fun h => by rw [h] at hy1; exact (intrinsicFrontier_eq_sdiff hAbody.isClosed ▸ hy1).2 hu_int
                  obtain ⟨δ, hδ_pos, hδ_mem⟩ := fl_exists_pos_add_smul_int hAbody.1 hu_int
                    (vsub_mem_vectorSpan ℝ huA.1 hy1A)
                  have hmem2 : u + δ • (u - y1) ∈ A := intrinsicInterior_subset (hδ_mem δ hδ_pos le_rfl)
                  have hseg : u ∈ openSegment ℝ y1 (u + δ • (u - y1)) :=
                    ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
                      by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
                        have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
                        calc (δ / (1 + δ)) • y1 + (1 / (1 + δ)) • (u + δ • (u - y1))
                            = (1 / (1 + δ) + δ / (1 + δ)) • u + (δ / (1 + δ) - δ / (1 + δ)) • y1 := by
                                rw [smul_add, smul_smul, smul_sub]; module
                          _ = u := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self (by linarith : (1 : ℝ) + δ ≠ 0), one_smul]⟩
                  exact hne (huA.2 hy1A hmem2 hseg)⟩
              obtain ⟨v, hv, hv_ill⟩ := hVA_ill u hu_fr
              exact ⟨v, hv, hu_ill v hv_ill⟩
            obtain ⟨W_A, hWA_card, hWA_A, hWA_S⟩ := lemma_2_2 hbody hAexp (hexp_front A hAexp hA.2.2.1)
              (Finset.finite_toSet S).isCompact (fun x hx => hver_front x (hS_sub x (Finset.mem_coe.mp hx)).1)
              (Or.inl ⟨by omega, hVA_ill⟩) hVA_S
            exact ⟨W_A, le_trans hWA_card (le_of_eq hVA_card), hWA_A, hWA_S⟩
          -- STEP 5.2a: Every normalized facet slack t takes EXACTLY 4 distinct values on V(K)!
          have hfour_vals : ∀ (t : E →ᵃ[ℝ] ℝ), t '' K = Set.Icc (0 : ℝ) 1 →
              IsFacet K {x ∈ K | t x = 0} →
              ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
                (∀ v, IsVertex K v → t v = 0 ∨ t v = a ∨ t v = b ∨ t v = 1) ∧
                (∃ v, IsVertex K v ∧ t v = a) ∧ (∃ v, IsVertex K v ∧ t v = b) := by
            intro t ht hB
            let B : Set E := {x ∈ K | t x = 0}
            let C : Set E := {x ∈ K | t x = 1}
            have hBexp : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
            have hCne : C.Nonempty := by
              obtain ⟨x, hxK, hx1⟩ : (1 : ℝ) ∈ t '' K := ht.symm.le ⟨zero_le_one, le_rfl⟩
              exact ⟨x, hxK, hx1⟩
            have hCexp : IsExposedFace K C := ⟨fun _ h => h.1, hCne, AffineMap.const ℝ E 1 - t,
              fun x hx => sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hx, rfl⟩)).2,
              by ext x; change (x ∈ K ∧ t x = 1) ↔ (x ∈ K ∧ 1 - t x = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩
            have hCneK : C ≠ K := fun hEq => by
              obtain ⟨xB, hxB⟩ := hB.2.1; have : xB ∈ C := hEq.symm ▸ hB.1 hxB; linarith [hxB.2, this.2]
            -- From h4, t takes ≤ 4 values on V(K); let vals := V.image t!
            have hvals_card : (V.image t).card ≤ 4 := by
              have h4t := h4 B hB t (fun x hx => (Set.mem_Icc.mp (ht.le ⟨x, hx, rfl⟩)).1) rfl
              have hEq : t '' {v | IsVertex K v} = ((V.image t : Finset ℝ) : Set ℝ) := by
                rw [← hV_eq, Finset.coe_image]
              rw [hEq, Set.ncard_coe_finset] at h4t; exact h4t
            have h0_mem : (0 : ℝ) ∈ V.image t := by
              have hBpoly := hBexp.isPolytope hPoly
              have hBne' : (convexHull ℝ (Set.extremePoints ℝ B)).Nonempty := by
                rw [← hBpoly.eq_convexHull_extremePoints]; exact hB.2.1
              obtain ⟨v, hvB⟩ := convexHull_nonempty_iff.mp hBne'
              exact Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp (hV_eq.symm ▸ hBexp.isVertex_of_isVertex hvB), hvB.1.2⟩
            have h1_mem : (1 : ℝ) ∈ V.image t := by
              have hCpoly := hCexp.isPolytope hPoly
              have hCne' : (convexHull ℝ (Set.extremePoints ℝ C)).Nonempty := by
                rw [← hCpoly.eq_convexHull_extremePoints]; exact hCne
              obtain ⟨v, hvC⟩ := convexHull_nonempty_iff.mp hCne'
              exact Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp (hV_eq.symm ▸ hCexp.isVertex_of_isVertex hvC), hvC.1.2⟩
            let midVals : Finset ℝ := (V.image t).filter fun r => 0 < r ∧ r < 1
            have hmid_le2 : midVals.card ≤ 2 := by
              have hsub : insert (0 : ℝ) (insert 1 midVals) ⊆ V.image t := by
                intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr1
                · exact h0_mem
                · rcases Finset.mem_insert.mp hr1 with rfl | hr2
                  · exact h1_mem
                  · exact (Finset.mem_filter.mp hr2).1
              have h0not : (0 : ℝ) ∉ insert (1 : ℝ) midVals := by
                intro h; rcases Finset.mem_insert.mp h with h0 | h0
                · norm_num at h0
                · linarith [(Finset.mem_filter.mp h0).2.1]
              have h1not : (1 : ℝ) ∉ midVals := fun h => by linarith [(Finset.mem_filter.mp h).2.2]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem h1not] at hcard; omega
            have hmid_eq2 : midVals.card = 2 := by
              by_contra hne2
              have hmid_le1 : midVals.card ≤ 1 := by omega
              -- At most one intermediate vertex value! First show both B and C are parallelotope facets!
              let Vmid : Finset E := V.filter fun v => 0 < t v ∧ t v < 1
              have hVmid_first : ∀ x ∈ Vmid, IsVertex K x ∧ 0 < t x ∧ t x < 1 ∧
                  ∀ w, IsVertex K w → 0 < t w → t x ≤ t w := fun x hx => by
                have hxV : IsVertex K x := show x ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
                have htx := (Finset.mem_filter.mp hx).2
                refine ⟨hxV, htx.1, htx.2, fun w hw htw => ?_⟩
                by_cases htw1 : t w = 1
                · linarith
                · have htw_lt1 : t w < 1 := lt_of_le_of_ne (Set.mem_Icc.mp (ht.le ⟨w, hw.1, rfl⟩)).2 htw1
                  have hm1 : t x ∈ midVals := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, htx⟩
                  have hm2 : t w ∈ midVals := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_coe.mp (hV_eq.symm ▸ hw), rfl⟩, htw, htw_lt1⟩
                  exact le_of_eq (Finset.card_le_one.mp hmid_le1 _ hm1 _ hm2)
              obtain ⟨W_B, hWB_card, hWB_B, hWB_mid⟩ := htilt_facet_first B t ht hB rfl Vmid hVmid_first
              -- Cover C in ≤ I(C) lights (if dim C ≥ 1) or 1 light (if dim C = 0)!
              have hWC_ex : ∃ W_C : Finset E, W_C.card ≤ 2 ^ (affineDim C) ∧
                  (affineDim C = 0 → W_C.card ≤ 1) ∧
                  (1 ≤ affineDim C → W_C.card ≤ illuminationNumber C) ∧
                  IlluminatesSet K (W_C : Set E) C := by
                by_cases hC0 : affineDim C = 0
                · obtain ⟨p_int, hp_int⟩ := hbody.intrinsicInterior_nonempty
                  obtain ⟨c₀, hc₀C⟩ := hCne
                  refine ⟨{p_int - c₀}, by rw [Finset.card_singleton]; exact Nat.one_le_pow _ 2 (by norm_num),
                    fun _ => by simp, fun h => by omega, fun x hxC => ?_⟩
                  have hbot : vectorSpan ℝ C = ⊥ := Submodule.finrank_eq_zero.mp hC0
                  have hx_eq : x = c₀ := sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hbot ▸ vsub_mem_vectorSpan ℝ hxC hc₀C))
                  exact ⟨p_int - c₀, Finset.mem_coe.mpr (Finset.mem_singleton_self _), 1, zero_lt_one,
                    by rw [hx_eq, one_smul, add_sub_cancel]; exact hp_int⟩
                · have hC1 : 1 ≤ affineDim C := Nat.pos_of_ne_zero hC0
                  have hCpoly := hCexp.isPolytope hPoly
                  obtain ⟨V_C, hVC_card, hVC_ill⟩ := exists_finset_illuminates_of_illuminationNumber (hCpoly.isConvexBody hCne) (by omega)
                  obtain ⟨W_C, hWC_card, hWC_C, _⟩ := lemma_2_2 hbody hCexp (hexp_front C hCexp hCneK)
                    isCompact_empty (Set.empty_subset _) (Or.inl ⟨hC1, hVC_ill⟩) (fun _ h => False.elim h)
                  exact ⟨W_C, le_trans hWC_card (le_trans (le_of_eq hVC_card) (hIH C hCexp hCneK hC1).1),
                    fun h => by omega, fun _ => le_trans hWC_card (le_of_eq hVC_card), hWC_C⟩
              obtain ⟨W_C, hWC_2c, hWC_0, hWC_IC, hWC_C⟩ := hWC_ex
              have hcov_BC : Illuminates K ((W_B ∪ W_C : Finset E) : Set E) :=
                illuminates_of_vertices hPoly fun x hxV => by
                  have hx_bd := Set.mem_Icc.mp (ht.le ⟨x, hxV.1, rfl⟩)
                  by_cases h0 : t x = 0
                  · obtain ⟨w, hw, hw_ill⟩ := hWB_B x ⟨hxV.1, h0⟩
                    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
                  · by_cases h1 : t x = 1
                    · obtain ⟨w, hw, hw_ill⟩ := hWC_C x ⟨hxV.1, h1⟩
                      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hw)), hw_ill⟩
                    · have hxM : x ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hV_eq.symm ▸ hxV),
                        lt_of_le_of_ne hx_bd.1 (Ne.symm h0), lt_of_le_of_ne hx_bd.2 h1⟩
                      obtain ⟨w, hw, hw_ill⟩ := hWB_mid x (Finset.mem_coe.mpr hxM)
                      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
              have hBdim : affineDim B = p := by have h := hB.2.2.2.2; change affineDim B + 1 = affineDim K at h; dsimp only [p]; omega
              have hIB_ih := hIH B hBexp hB.2.2.1 (by dsimp only [p] at hBdim; omega)
              have hI_le := fl_illuminationNumber_le hbody (by omega) hcov_BC
              have hU_le : (W_B ∪ W_C).card ≤ W_B.card + W_C.card := Finset.card_union_le _ _
              have hC_dim_p : affineDim C = p := by
                have hCle : affineDim C ≤ p := by
                  have hle : affineDim C ≤ affineDim K := Submodule.finrank_mono (vectorSpan_mono ℝ hCexp.1)
                  have hne : affineDim C ≠ affineDim K := fun hEq => by
                    have hvec : vectorSpan ℝ C = vectorSpan ℝ K := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCexp.1) hEq
                    obtain ⟨xB, hxB⟩ := hB.2.1; obtain ⟨xC, hxC⟩ := hCne
                    have h0 := affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ (h : _ ∈ C) => h.2)
                      (xB - xC) (hvec.symm ▸ vsub_mem_vectorSpan ℝ (hB.1 hxB) hxC.1)
                    have h1 := t.linearMap_vsub xB xC; simp only [vsub_eq_sub, hxB.2, hxC.2] at h1; linarith
                  dsimp only [p]; omega
                by_contra hne_p
                have hClt : affineDim C < p := lt_of_le_of_ne hCle hne_p
                have h2c_lt : 2 ^ (affineDim C) < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hClt
                have hIB_le : illuminationNumber B ≤ 2 ^ p := hBdim ▸ hIB_ih.1
                omega
              have hCfacet : IsFacet K C := ⟨hCexp.1, hCexp.2.1, hCneK, hCexp.2.2, by dsimp only [p] at hC_dim_p; omega⟩
              have hIC_ih := hIH C hCexp hCneK (by omega)
              have hIB_eq : illuminationNumber B = 2 ^ p := by
                have h1 : illuminationNumber B ≤ 2 ^ p := hBdim ▸ hIB_ih.1
                have h2 : W_C.card ≤ 2 ^ p := hC_dim_p ▸ hWC_2c
                omega
              have hIC_eq : illuminationNumber C = 2 ^ p := by
                have h1 : illuminationNumber C ≤ 2 ^ p := hC_dim_p ▸ hIC_ih.1
                have h2 : W_C.card ≤ illuminationNumber C := hWC_IC (by omega)
                omega
              have hBpar : IsParallelotope B := hIB_ih.2.mp (hBdim.symm ▸ hIB_eq)
              have hCpar : IsParallelotope C := hIC_ih.2.mp (hC_dim_p.symm ▸ hIC_eq)
              -- Now use lemma_2_4: show every pair of distinct vertices of B (and of C) is antipodal in K!
              have hantip_side : ∀ (A D : Set E) (s : E →ᵃ[ℝ] ℝ), s '' K = Set.Icc (0 : ℝ) 1 →
                  IsFacet K A → A = {x ∈ K | s x = 0} →
                  IsFacet K D → D = {x ∈ K | s x = 1} →
                  IsParallelotope A → IsParallelotope D →
                  ((V.image s).filter fun r => 0 < r ∧ r < 1).card ≤ 1 →
                  (∀ x y, IsVertex A x → IsVertex A y → x ≠ y → AreAntipodal K x y) := by
                intro A D s hs hA hAeq hD hDeq hApar hDpar hmidS_le1 x y hxA hyA hxy
                by_contra hnot_antip
                have hAexp : IsExposedFace K A := ⟨hA.1, hA.2.1, hA.2.2.2.1⟩
                obtain ⟨_, v₀, hv₀x, hv₀y⟩ := (areCompatible_iff_not_areAntipodal hbody
                  (hver_front x (hAexp.isVertex_of_isVertex hxA))
                  (hver_front y (hAexp.isVertex_of_isVertex hyA))).mpr ⟨hxy, hnot_antip⟩
                let s' : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - s
                have hs' : s' '' K = Set.Icc (0 : ℝ) 1 := by
                  ext r; simp only [Set.mem_image, s', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, Set.mem_Icc]
                  constructor
                  · rintro ⟨z, hzK, rfl⟩; have := Set.mem_Icc.mp (hs.le ⟨z, hzK, rfl⟩); constructor <;> linarith
                  · rintro ⟨hr0, hr1⟩
                    obtain ⟨z, hzK, hzs⟩ : 1 - r ∈ s '' K := hs.symm.le ⟨by linarith, by linarith⟩
                    exact ⟨z, hzK, by linarith⟩
                have hDeq' : D = {z ∈ K | s' z = 0} := by
                  rw [hDeq]; ext z; change (z ∈ K ∧ s z = 1) ↔ (z ∈ K ∧ 1 - s z = 0)
                  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
                let VmidS : Finset E := V.filter fun v => 0 < s' v ∧ s' v < 1
                have hVmidS_first : ∀ z ∈ VmidS, IsVertex K z ∧ 0 < s' z ∧ s' z < 1 ∧
                    ∀ w, IsVertex K w → 0 < s' w → s' z ≤ s' w := fun z hz => by
                  have hzV : IsVertex K z := show z ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1
                  have hsz := (Finset.mem_filter.mp hz).2
                  refine ⟨hzV, hsz.1, hsz.2, fun w hw hsw => ?_⟩
                  by_cases hsw1 : s' w = 1
                  · linarith
                  · have hsw_lt1 : s' w < 1 := lt_of_le_of_ne (Set.mem_Icc.mp (hs'.le ⟨w, hw.1, rfl⟩)).2 hsw1
                    have h1 : s z ∈ (V.image s).filter fun r => 0 < r ∧ r < 1 :=
                      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, rfl⟩,
                        by change 0 < 1 - s z ∧ 1 - s z < 1 at hsz; constructor <;> linarith⟩
                    have h2 : s w ∈ (V.image s).filter fun r => 0 < r ∧ r < 1 :=
                      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, Finset.mem_coe.mp (hV_eq.symm ▸ hw), rfl⟩,
                        by change 0 < 1 - s w at hsw; change 1 - s w < 1 at hsw_lt1; constructor <;> linarith⟩
                    have hEq := Finset.card_le_one.mp hmidS_le1 _ h1 _ h2
                    change 1 - s z ≤ 1 - s w; linarith
                obtain ⟨W_D, hWD_card, hWD_D, hWD_mid⟩ := htilt_facet_first D s' hs' hD hDeq' VmidS hVmidS_first
                -- VA = vertices of A has card ≤ 2^p (every vertex of A = eA '' unitCube p is a corner)!
                let VA : Finset E := V.filter fun v => s v = 0
                have hVA_card : VA.card ≤ 2 ^ p := by
                  rcases hApar with ⟨eA, heA_inj, heA_img⟩
                  have hAdim : affineDim A = p := by have := hA.2.2.2.2; dsimp only [p]; omega
                  have hsub : VA ⊆ (Finset.univ.image fun σ : Fin (affineDim A) → Bool => eA (cornerVec σ)) := by
                    intro z hz
                    have hzV : IsVertex K z := show z ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1
                    have hzA : z ∈ A := hAeq.symm ▸ ⟨hzV.1, (Finset.mem_filter.mp hz).2⟩
                    have hzA_vert : IsVertex A z := ⟨hzA, fun _ h1 _ h2 hseg => hzV.2 (hA.1 h1) (hA.1 h2) hseg⟩
                    rw [← heA_img] at hzA; rcases hzA with ⟨u, hu, rfl⟩
                    have hu01 : ∀ i, u i = 0 ∨ u i = 1 := fun i => by
                      by_contra hnot; push Not at hnot
                      have hu_pos : 0 < u i := lt_of_le_of_ne (hu i).1 (Ne.symm hnot.1)
                      have hu_lt1 : u i < 1 := lt_of_le_of_ne (hu i).2 hnot.2
                      let δ := min (u i) (1 - u i) / 2
                      have hδ : 0 < δ := half_pos (lt_min hu_pos (sub_pos.mpr hu_lt1))
                      let u1 := u + δ • Pi.single i 1; let u2 := u - δ • Pi.single i 1
                      have hu1 : u1 ∈ unitCube (affineDim A) := fun j => by
                        by_cases hj : j = i
                        · subst hj; simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Set.mem_Icc]
                          have : δ ≤ (1 - u j) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
                          exact ⟨by linarith, by linarith⟩
                        · simp only [u1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]; exact hu j
                      have hu2 : u2 ∈ unitCube (affineDim A) := fun j => by
                        by_cases hj : j = i
                        · subst hj; simp only [u2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Set.mem_Icc]
                          have : δ ≤ u j / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
                          exact ⟨by linarith, by linarith⟩
                        · simp only [u2, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, sub_zero]; exact hu j
                      have hseg : eA u ∈ openSegment ℝ (eA u1) (eA u2) := by
                        refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
                        have hmid : ((1 : ℝ) / 2) • u1 + ((1 : ℝ) / 2) • u2 = u := by dsimp only [u1, u2]; module
                        have h1 := eA.apply_lineMap u1 u2 ((1 : ℝ) / 2)
                        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
                        rw [← h1, hmid]
                      have hEq := hzA_vert.2 (heA_img.le ⟨u1, hu1, rfl⟩) (heA_img.le ⟨u2, hu2, rfl⟩) hseg
                      have := congrFun (heA_inj hEq) i
                      simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at this; linarith
                    refine Finset.mem_image.mpr ⟨fun i => decide (u i = 1), Finset.mem_univ _, congrArg eA ?_⟩
                    ext i; dsimp only [cornerVec]; rcases hu01 i with hi0 | hi1
                    · simp [hi0]
                    · simp [hi1]
                  calc VA.card ≤ (Finset.univ.image fun σ : Fin (affineDim A) → Bool => eA (cornerVec σ)).card := Finset.card_le_card hsub
                    _ ≤ (Finset.univ : Finset (Fin (affineDim A) → Bool)).card := Finset.card_image_le
                    _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, hAdim]
                obtain ⟨p_int, hp_int⟩ := hbody.intrinsicInterior_nonempty
                let W_A : Finset E := insert v₀ (((VA.erase x).erase y).image fun z => p_int - z)
                have hxVA : x ∈ VA := Finset.mem_filter.mpr
                  ⟨Finset.mem_coe.mp (hV_eq.symm ▸ hAexp.isVertex_of_isVertex hxA), (hAeq ▸ hxA.1).2⟩
                have hyVA : y ∈ VA.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr
                  ⟨Finset.mem_coe.mp (hV_eq.symm ▸ hAexp.isVertex_of_isVertex hyA), (hAeq ▸ hyA.1).2⟩⟩
                have hWA_card : W_A.card ≤ 2 ^ p - 1 := by
                  have h1 : (((VA.erase x).erase y).image fun z => p_int - z).card ≤ ((VA.erase x).erase y).card := Finset.card_image_le
                  have h2 : ((VA.erase x).erase y).card = VA.card - 2 := by
                    rw [Finset.card_erase_of_mem hyVA, Finset.card_erase_of_mem hxVA]; omega
                  have h3 : W_A.card ≤ (((VA.erase x).erase y).image fun z => p_int - z).card + 1 := Finset.card_insert_le _ _
                  have hVA2 : 2 ≤ VA.card := by
                    have hsub : ({x, y} : Finset E) ⊆ VA := fun z hz => by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact hxVA
                      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_of_mem_erase hyVA
                    have := Finset.card_le_card hsub; rwa [Finset.card_pair hxy] at this
                  omega
                have hcov : Illuminates K ((W_A ∪ W_D : Finset E) : Set E) :=
                  illuminates_of_vertices hPoly fun z hzV => by
                    have hzF : z ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hzV)
                    have hz_bd := Set.mem_Icc.mp (hs.le ⟨z, hzV.1, rfl⟩)
                    by_cases h0 : s z = 0
                    · by_cases hzx : z = x
                      · exact ⟨v₀, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hzx ▸ hv₀x⟩
                      · by_cases hzy : z = y
                        · exact ⟨v₀, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hzy ▸ hv₀y⟩
                        · have hz_er : z ∈ (VA.erase x).erase y :=
                            Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨hzF, h0⟩⟩⟩
                          exact ⟨p_int - z, Finset.mem_coe.mpr (Finset.mem_union_left _
                            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hz_er, rfl⟩))),
                            1, zero_lt_one, by rw [one_smul, add_sub_cancel]; exact hp_int⟩
                    · by_cases h1 : s z = 1
                      · obtain ⟨w, hw, hw_ill⟩ := hWD_D z (hDeq.symm ▸ ⟨hzV.1, h1⟩)
                        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hw)), hw_ill⟩
                      · have hzM : z ∈ VmidS := Finset.mem_filter.mpr ⟨hzF, by
                          change 0 < 1 - s z ∧ 1 - s z < 1
                          exact ⟨sub_pos.mpr (lt_of_le_of_ne hz_bd.2 h1), by linarith [lt_of_le_of_ne hz_bd.1 (Ne.symm h0)]⟩⟩
                        obtain ⟨w, hw, hw_ill⟩ := hWD_mid z (Finset.mem_coe.mpr hzM)
                        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hw)), hw_ill⟩
                have hI_le := fl_illuminationNumber_le hbody (by omega) hcov
                have hDdim : affineDim D = p := by have := hD.2.2.2.2; dsimp only [p]; omega
                have hID_eq : illuminationNumber D = 2 ^ p := (illuminationNumber_of_isParallelotope hDpar).trans (by rw [hDdim])
                have h1 : (W_A ∪ W_D).card ≤ W_A.card + W_D.card := Finset.card_union_le _ _
                have h2p_pos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
                omega
              have hBantip := hantip_side B C t ht hB rfl hCfacet rfl hBpar hCpar hmid_le1
              let t' : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - t
              have ht' : t' '' K = Set.Icc (0 : ℝ) 1 := by
                ext r; simp only [Set.mem_image, t', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, Set.mem_Icc]
                constructor
                · rintro ⟨z, hzK, rfl⟩; have := Set.mem_Icc.mp (ht.le ⟨z, hzK, rfl⟩); constructor <;> linarith
                · rintro ⟨hr0, hr1⟩
                  obtain ⟨z, hzK, hzt⟩ : 1 - r ∈ t '' K := ht.symm.le ⟨by linarith, by linarith⟩
                  exact ⟨z, hzK, by linarith⟩
              have hmid'_le1 : ((V.image t').filter fun r => 0 < r ∧ r < 1).card ≤ 1 := by
                have hEq : ((V.image t').filter fun r => 0 < r ∧ r < 1) = midVals.image (fun r => 1 - r) := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_image, midVals, t', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply]
                  constructor
                  · rintro ⟨⟨v, hv, rfl⟩, h1, h2⟩; exact ⟨t v, ⟨⟨v, hv, rfl⟩, by linarith, by linarith⟩, rfl⟩
                  · rintro ⟨y, ⟨⟨v, hv, rfl⟩, h1, h2⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, by linarith, by linarith⟩
                rw [hEq]; exact le_trans Finset.card_image_le hmid_le1
              have hCantip := hantip_side C B t' ht' hCfacet
                (by ext x; change (x ∈ K ∧ t x = 1) ↔ (x ∈ K ∧ 1 - t x = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
                hB (by ext x; change (x ∈ K ∧ t x = 0) ↔ (x ∈ K ∧ 1 - t x = 1); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩)
                hCpar hBpar hmid'_le1
              exact hPar (lemma_2_4 hbody (by omega) t ht hB.2.2.2.2 hCfacet.2.2.2.2 hBpar hCpar hBantip hCantip)
            -- Now midVals.card = 2 ⇒ extract a < b!
            obtain ⟨r₁, r₂, hrne, hmid_eq⟩ := Finset.card_eq_two.mp hmid_eq2
            have hr1_mem : r₁ ∈ midVals := hmid_eq.symm ▸ Finset.mem_insert_self r₁ {r₂}
            have hr2_mem : r₂ ∈ midVals := hmid_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
            have hord : ∃ a b : ℝ, a < b ∧ midVals = {a, b} := by
              rcases lt_or_gt_of_ne hrne with hlt | hgt
              · exact ⟨r₁, r₂, hlt, hmid_eq⟩
              · exact ⟨r₂, r₁, hgt, by rw [hmid_eq, Finset.pair_comm]⟩
            obtain ⟨a, b, hab, hmid_ab⟩ := hord
            have ha_mem : a ∈ midVals := hmid_ab.symm ▸ Finset.mem_insert_self a {b}
            have hb_mem : b ∈ midVals := hmid_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            have ha_bd := (Finset.mem_filter.mp ha_mem).2
            have hb_bd := (Finset.mem_filter.mp hb_mem).2
            obtain ⟨va, hvaV, hva_t⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1
            obtain ⟨vb, hvbV, hvb_t⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb_mem).1
            refine ⟨a, b, ha_bd.1, hab, hb_bd.2, fun v hv => ?_,
              ⟨va, show va ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr hvaV, hva_t⟩,
              ⟨vb, show vb ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr hvbV, hvb_t⟩⟩
            have hv_bd := Set.mem_Icc.mp (ht.le ⟨v, hv.1, rfl⟩)
            by_cases h0 : t v = 0
            · exact Or.inl h0
            · by_cases h1 : t v = 1
              · exact Or.inr (Or.inr (Or.inr h1))
              · have hvm : t v ∈ midVals := Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp (hV_eq.symm ▸ hv), rfl⟩,
                    lt_of_le_of_ne hv_bd.1 (Ne.symm h0), lt_of_le_of_ne hv_bd.2 h1⟩
                rw [hmid_ab, Finset.mem_insert, Finset.mem_singleton] at hvm
                rcases hvm with h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
          -- STEP 5.2b: Every paired facet pair (B, C) consists of two parallelotopes!
          have hpaired_par : ∀ (t : E →ᵃ[ℝ] ℝ), t '' K = Set.Icc (0 : ℝ) 1 →
              IsFacet K {x ∈ K | t x = 0} → IsFacet K {x ∈ K | t x = 1} →
              IsParallelotope {x ∈ K | t x = 0} ∧ IsParallelotope {x ∈ K | t x = 1} := by
            intro t ht hB hC
            obtain ⟨a, b, ha0, hab, hb1, hvals, _, _⟩ := hfour_vals t ht hB
            let B := {x ∈ K | t x = 0}; let C := {x ∈ K | t x = 1}
            let Va := V.filter fun v => t v = a
            let Vb := V.filter fun v => t v = b
            obtain ⟨W_B, hWB_card, hWB_B, hWB_a⟩ := htilt_facet_first B t ht hB rfl Va fun x hx => by
              have hxV : IsVertex K x := show x ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
              have htx := (Finset.mem_filter.mp hx).2
              exact ⟨hxV, by linarith, by linarith, fun w hw htw => by
                rcases hvals w hw with h | h | h | h <;> rw [h] at htw ⊢ <;> linarith⟩
            let s' : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - t
            have hs' : s' '' K = Set.Icc (0 : ℝ) 1 := by
              ext r; simp only [Set.mem_image, s', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, Set.mem_Icc]
              constructor
              · rintro ⟨z, hzK, rfl⟩; have := Set.mem_Icc.mp (ht.le ⟨z, hzK, rfl⟩); constructor <;> linarith
              · rintro ⟨hr0, hr1⟩
                obtain ⟨z, hzK, hzs⟩ : 1 - r ∈ t '' K := ht.symm.le ⟨by linarith, by linarith⟩
                exact ⟨z, hzK, by linarith⟩
            have hCeq' : C = {x ∈ K | s' x = 0} := by
              ext x; simp only [C, Set.mem_setOf_eq, s', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, sub_eq_zero]; tauto
            obtain ⟨W_C, hWC_card, hWC_C, hWC_b⟩ := htilt_facet_first C s' hs' hC hCeq' Vb fun x hx => by
              have hxV : IsVertex K x := show x ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
              have htx := (Finset.mem_filter.mp hx).2
              have hsx : s' x = 1 - b := by simp [s', htx]
              refine ⟨hxV, by linarith, by linarith, fun w hw hsw => ?_⟩
              have hs'w : s' w = 1 - t w := rfl
              rcases hvals w hw with h | h | h | h <;> rw [hs'w, h] at hsw ⊢ <;> linarith
            have hcov : Illuminates K ((W_B ∪ W_C : Finset E) : Set E) :=
              illuminates_of_vertices hPoly fun x hxV => by
                have hxF : x ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hxV)
                rcases hvals x hxV with h0 | ha' | hb' | h1
                · obtain ⟨w, hw, hw_ill⟩ := hWB_B x ⟨hxV.1, h0⟩
                  exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
                · obtain ⟨w, hw, hw_ill⟩ := hWB_a x (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxF, ha'⟩))
                  exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw)), hw_ill⟩
                · obtain ⟨w, hw, hw_ill⟩ := hWC_b x (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxF, hb'⟩))
                  exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hw)), hw_ill⟩
                · obtain ⟨w, hw, hw_ill⟩ := hWC_C x ⟨hxV.1, h1⟩
                  exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hw)), hw_ill⟩
            have hI_le := fl_illuminationNumber_le hbody (by omega) hcov
            have hBdim : affineDim B = p := by have := hB.2.2.2.2; dsimp only [B, p] at *; omega
            have hCdim : affineDim C = p := by have := hC.2.2.2.2; dsimp only [C, p] at *; omega
            have hBih := hIH B ⟨hB.1, hB.2.1, hB.2.2.2.1⟩ hB.2.2.1 (by omega)
            have hCih := hIH C ⟨hC.1, hC.2.1, hC.2.2.2.1⟩ hC.2.2.1 (by omega)
            have h1 : (W_B ∪ W_C).card ≤ W_B.card + W_C.card := Finset.card_union_le _ _
            have hIB_le : illuminationNumber B ≤ 2 ^ p := hBdim ▸ hBih.1
            have hIC_le : illuminationNumber C ≤ 2 ^ p := hCdim ▸ hCih.1
            have hB_eq : illuminationNumber B = 2 ^ affineDim B := by rw [hBdim]; omega
            have hC_eq : illuminationNumber C = 2 ^ affineDim C := by rw [hCdim]; omega
            exact ⟨hBih.2.mp hB_eq, hCih.2.mp hC_eq⟩
          -- STEP 5.2c: K must have at least one UNPAIRED facet!
          have hex_unpaired : ∃ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 ∧
              IsFacet K {x ∈ K | t x = 0} ∧ ¬ IsFacet K {x ∈ K | t x = 1} := by
            by_contra hall_paired; push Not at hall_paired
            -- Every facet is paired, hence a parallelotope ⇒ every 2-face is a parallelogram ⇒ centrally symmetric!
            have hSym2 : ∀ F, IsTwoFace K F → IsCentrallySymmetric F := fun F ⟨hFexp, hFdim⟩ => by
              have hFneK : F ≠ K := fun hEq => by rw [hEq] at hFdim; omega
              obtain ⟨H, hHfacet, hFH⟩ := exists_facet_superset_of_proper_exposedFace hPoly hd1 hFexp hFneK
              obtain ⟨tH, htH, hHeq⟩ := hnorm_facet H hHfacet
              have hHpar : IsParallelotope H := (hpaired_par tH htH (hHeq ▸ hHfacet) (hall_paired tH htH (hHeq ▸ hHfacet))).1 |> (hHeq ▸ ·)
              -- F is a 2-face of the parallelotope H, hence a parallelotope (parallelogram), hence centrally symmetric!
              -- Iterate parallelotope_facet_is_parallelotope_and_translate on H down to F!
              have hpar_exp : ∀ m : ℕ, ∀ (A G : Set E), IsParallelotope A → IsExposedFace A G →
                  2 ≤ affineDim G → affineDim A - affineDim G = m → IsParallelotope G := by
                intro m; induction m with
                | zero =>
                  intro A G hApar hGA hG2 hm0
                  have hA_eq_G : G = A := by
                    have hle : affineDim G ≤ affineDim A := Submodule.finrank_mono (vectorSpan_mono ℝ hGA.1)
                    have hdim_eq : affineDim G = affineDim A := by omega
                    have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hGA.1) hdim_eq
                    rcases hGA.2.2 with ⟨φ, _, hG_eq⟩
                    obtain ⟨x₀, hx₀G⟩ := hGA.2.1
                    have hvan := affineMap_linear_eq_zero_of_const_on (F := G) (φ := φ) (c := 0) (fun _ h => (hG_eq ▸ h).2)
                    apply Set.Subset.antisymm hGA.1; intro z hzA
                    have h1 := φ.linearMap_vsub z x₀; simp only [vsub_eq_sub, (hG_eq ▸ hx₀G).2, sub_zero] at h1
                    exact hG_eq.symm ▸ ⟨hzA, h1.symm.trans (hvan _ (hvec.symm ▸ vsub_mem_vectorSpan ℝ hzA (hGA.1 hx₀G)))⟩
                  exact hA_eq_G.symm ▸ hApar
                | succ m' ihM =>
                  intro A G hApar hGA hG2 hm
                  have hGneA : G ≠ A := fun hEq => by rw [hEq] at hm; omega
                  have hApoly : IsPolytope A := by
                    rcases hApar with ⟨eA, _, heA_img⟩
                    have hcube_hull : ∀ m : ℕ, unitCube m = convexHull ℝ ((Finset.univ.image (cornerVec (d := m)) : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
                      intro m
                      apply Set.Subset.antisymm
                      · intro x hx
                        let w : (Fin m → Bool) → ℝ := fun σ => ∏ i : Fin m, (if σ i then x i else 1 - x i)
                        have hw_nn : ∀ σ, 0 ≤ w σ := fun σ =>
                          Finset.prod_nonneg fun i _ => by cases σ i <;> simp [(hx i).1, sub_nonneg.mpr (hx i).2]
                        have hw_sum : ∑ σ : Fin m → Bool, w σ = 1 := by
                          have h1 := (Fintype.prod_sum (fun (i : Fin m) (b : Bool) => if b then x i else 1 - x i)).symm
                          have h2 : ∏ i : Fin m, ∑ b : Bool, (if b then x i else 1 - x i) = 1 :=
                            Finset.prod_eq_one fun i _ => by simp [Fintype.sum_bool]
                          exact h1.trans h2
                        rw [convexHull_eq]
                        refine ⟨Fin m → Bool, Finset.univ, w, cornerVec, fun σ _ => hw_nn σ, hw_sum,
                          fun σ _ => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩), ?_⟩
                        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
                        ext j
                        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerVec, mul_ite, mul_one, mul_zero]
                        have hterm : ∀ σ : Fin m → Bool, (if σ j = true then w σ else 0) =
                            ∏ i : Fin m, (if i = j then (if σ i then x i else 0) else (if σ i then x i else 1 - x i)) := fun σ => by
                          by_cases hσj : σ j = true
                          · simp only [hσj, ↓reduceIte]; dsimp only [w]
                            refine Finset.prod_congr rfl fun i _ => ?_
                            by_cases hij : i = j
                            · subst hij; simp [hσj]
                            · simp [hij]
                          · simp only [hσj, ↓reduceIte]
                            symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hσj])
                        simp_rw [hterm]
                        rw [(Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
                          if i = j then (if b then x i else 0) else (if b then x i else 1 - x i))).symm]
                        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                        have hrest : ∏ i ∈ Finset.univ.erase j, ∑ b : Bool,
                            (if i = j then (if b then x i else 0) else (if b then x i else 1 - x i)) = 1 :=
                          Finset.prod_eq_one fun i hi => by
                            simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
                        rw [hrest, mul_one, Fintype.sum_bool]; simp
                      · refine convexHull_min ?_ (isConvexBody_unitCube m).1
                        rintro _ h; rcases Finset.mem_image.mp (Finset.mem_coe.mp h) with ⟨σ, _, rfl⟩
                        exact cornerVec_mem_unitCube σ
                    refine ⟨(Finset.univ.image (cornerVec (d := affineDim A))).image eA, ?_⟩
                    calc A = eA '' unitCube (affineDim A) := heA_img.symm
                      _ = eA '' convexHull ℝ ((Finset.univ.image (cornerVec (d := affineDim A)) : Finset _) : Set _) := by rw [hcube_hull (affineDim A)]
                      _ = _ := by simp only [AffineMap.image_convexHull, Finset.coe_image]
                  have hA2 : 2 ≤ affineDim A := by have := Submodule.finrank_mono (vectorSpan_mono ℝ hGA.1); dsimp only [affineDim] at hG2 ⊢; omega
                  obtain ⟨H', hH'f, hGH'⟩ := exists_facet_superset_of_proper_exposedFace hApoly (Nat.le_of_succ_le hA2) hGA hGneA
                  have hH'par : IsParallelotope H' := (parallelotope_facet_is_parallelotope_and_translate hApar hH'f).1 hA2
                  have hGH'_exp : IsExposedFace H' G := by
                    rcases hGA.2.2 with ⟨φ, hφ_nn, hG_eq⟩
                    exact ⟨hGH', hGA.2.1, φ, fun z hz => hφ_nn z (hH'f.1 hz),
                      Set.ext fun z => ⟨fun hz => ⟨hGH' hz, (hG_eq ▸ hz).2⟩, fun ⟨hzH, h0⟩ => hG_eq.symm ▸ ⟨hH'f.1 hzH, h0⟩⟩⟩
                  have hGH'_le : affineDim G ≤ affineDim H' := Submodule.finrank_mono (vectorSpan_mono ℝ hGH')
                  exact ihM H' G hH'par hGH'_exp hG2 (by have := hH'f.2.2.2.2; omega)
              have hFH_exp : IsExposedFace H F := by
                rcases hFexp.2.2 with ⟨φ, hφ_nn, hF_eq⟩
                exact ⟨hFH, hFexp.2.1, φ, fun z hz => hφ_nn z (hHfacet.1 hz),
                  Set.ext fun z => ⟨fun hz => ⟨hFH hz, (hF_eq ▸ hz).2⟩, fun ⟨hzH, h0⟩ => hF_eq.symm ▸ ⟨hHfacet.1 hzH, h0⟩⟩⟩
              have hFpar := hpar_exp (affineDim H - affineDim F) H F hHpar hFH_exp (by omega) rfl
              rcases hFpar with ⟨eF, _, heF_img⟩
              refine ⟨eF (fun _ => (1 : ℝ) / 2), fun x => ?_⟩
              have hmemF : ∀ z, z ∈ F ↔ z ∈ eF '' unitCube (affineDim F) := fun z => by rw [heF_img]
              rw [hmemF, hmemF]; constructor
              · rintro ⟨u, hu, rfl⟩
                refine ⟨fun i => 1 - u i, fun i => ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩, ?_⟩
                have h1 := eF.map_vadd 0 u; have h2 := eF.map_vadd 0 (fun _ => (1 : ℝ) / 2)
                have h3 := eF.map_vadd 0 (fun i => 1 - u i)
                simp only [vadd_eq_add, add_zero] at h1 h2 h3
                rw [h1, h2, h3]
                have hlin : (2 : ℝ) • eF.linear (fun _ => (1 : ℝ) / 2) - eF.linear u = eF.linear (fun i => 1 - u i) := by
                  rw [← map_smul, ← map_sub]; congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
                calc eF.linear (fun i => 1 - u i) + eF 0
                    = ((2 : ℝ) • eF.linear (fun _ => (1 : ℝ) / 2) - eF.linear u) + eF 0 := by rw [hlin]
                  _ = (2 : ℝ) • (eF.linear (fun _ => (1 : ℝ) / 2) + eF 0) - (eF.linear u + eF 0) := by module
              · rintro ⟨u, hu, hEq⟩
                have hxEq : x = (2 : ℝ) • eF (fun _ => (1 : ℝ) / 2) - eF u := by
                  have := congrArg (fun z => (2 : ℝ) • eF (fun _ => (1 : ℝ) / 2) - z) hEq
                  have hL : (2 : ℝ) • eF (fun _ => (1 : ℝ) / 2) - ((2 : ℝ) • eF (fun _ => (1 : ℝ) / 2) - x) = x := by abel
                  rw [hL] at this; exact this.symm
                rw [hxEq]
                refine ⟨fun i => 1 - u i, fun i => ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩, ?_⟩
                have h1 := eF.map_vadd 0 u; have h2 := eF.map_vadd 0 (fun _ => (1 : ℝ) / 2)
                have h3 := eF.map_vadd 0 (fun i => 1 - u i)
                simp only [vadd_eq_add, add_zero] at h1 h2 h3
                rw [h1, h2, h3]
                have hlin : (2 : ℝ) • eF.linear (fun _ => (1 : ℝ) / 2) - eF.linear u = eF.linear (fun i => 1 - u i) := by
                  rw [← map_smul, ← map_sub]; congr 1; ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
                calc eF.linear (fun i => 1 - u i) + eF 0
                    = ((2 : ℝ) • eF.linear (fun _ => (1 : ℝ) / 2) - eF.linear u) + eF 0 := by rw [hlin]
                  _ = (2 : ℝ) • (eF.linear (fun _ => (1 : ℝ) / 2) + eF 0) - (eF.linear u + eF 0) := by module
            have hlt_zono := zonotope_strict_illum_of_not_parallelotope hPoly hd1 hPar hSym2
            omega
          -- STEP 5.4: Pick an unpaired facet B with normalized slack t, and finish q = 2 and q = 1!
          obtain ⟨t, ht, hB, hC_unpaired⟩ := hex_unpaired
          obtain ⟨a, b, ha0, hab, hb1, hvals, hva, hvb⟩ := hfour_vals t ht hB
          obtain ⟨p₀, hp₀K, hp₀t⟩ : (1 : ℝ) ∈ t '' K := ht.symm ▸ ⟨zero_le_one, le_rfl⟩
          obtain ⟨zQ, hzQ_comp, hq_12, hP_dim, hR_dim, hR_par, hb_lt_half, hcorners_excl⟩ :=
            unpaired_facet_quotient_structure hPoly hd3 h4 hNoTri hIH hBig t ht hB hC_unpaired
              ha0 hab hb1 hvals hva hvb ⟨hp₀K, hp₀t⟩
          let B : Set E := {x ∈ K | t x = 0}
          let C : Set E := {x ∈ K | t x = 1}
          let k := affineDim C
          let q := p - k
          let W := vectorSpan ℝ C
          letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
          let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
          let P : Set (E ⧸ W) := π '' K
          let R : Set (E ⧸ W) := {y ∈ P | zQ y = 1}
          let H : ℝ := (1 - b)⁻¹
          have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
          have hH_gt1 : 1 < H := (one_lt_inv₀ h1b_pos).mpr (by linarith)
          have hH_lt2 : H < 2 := by
            dsimp only [H]; rw [inv_lt_comm₀ h1b_pos (by norm_num)]; linarith
          have hq_pos : 1 ≤ q := by dsimp only [q, p, k, C]; rcases hq_12 with h | h <;> omega
          have h0P : (0 : E ⧸ W) ∈ P := ⟨p₀, hp₀K, by simp [π]⟩
          have hP_poly : IsPolytope P := ⟨V.image π, by
            let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
              { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
            change πAff '' K = _
            have hKeq : K = convexHull ℝ (V : Set E) := by rw [hV_eq]; exact hPoly.eq_convexHull_extremePoints
            rw [hKeq, Finset.coe_image, AffineMap.image_convexHull]; rfl⟩
          have hvecP : vectorSpan ℝ P = Submodule.map W.mkQ (vectorSpan ℝ K) := by
            let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
              { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
            change vectorSpan ℝ (πAff '' K) = _
            rw [vectorSpan_image_affineMap]
          -- Parametrize R = eR '' unitCube q and build coordinate functionals x_aff i : E →ᵃ[ℝ] ℝ!
          rcases hR_par with ⟨eR0, heR0_inj, heR0_img⟩
          let castQ : (Fin q → ℝ) ≃ₗ[ℝ] (Fin (affineDim R) → ℝ) :=
            LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hR_dim])).symm
          let eR : (Fin q → ℝ) →ᵃ[ℝ] (E ⧸ W) := eR0.comp castQ.toAffineMap
          have heR_inj : Function.Injective eR := heR0_inj.comp castQ.injective
          have heR_img : eR '' unitCube q = R := by
            dsimp only [R, P, π, W, C]; rw [← heR0_img]
            have hc : castQ '' unitCube q = unitCube (affineDim R) := by
              ext u; constructor
              · rintro ⟨x, hx, rfl⟩ i; exact hx _
              · intro hu; refine ⟨castQ.symm u, fun i => hu _, castQ.apply_symm_apply u⟩
            change (eR0 ∘ castQ) '' unitCube q = eR0 '' unitCube (affineDim R); rw [Set.image_comp, hc]
          have heR0_R : eR 0 ∈ R := heR_img ▸ ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
          have heR_lin_mem : ∀ u : Fin q → ℝ, eR.linear u ∈ vectorSpan ℝ P := fun u => by
            have h1 : eR.linear u ∈ vectorSpan ℝ R := by
              have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                rw [vectorSpan_image_affineMap]
              rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top)
            exact vectorSpan_mono ℝ (fun _ (h : _ ∈ R) => h.1) h1
          have heR0_memP : eR 0 ∈ vectorSpan ℝ P := by
            have := vsub_mem_vectorSpan ℝ heR0_R.1 h0P; simpa using this
          let L_coord : (Fin q → ℝ) × ℝ →ₗ[ℝ] vectorSpan ℝ P :=
            { toFun := fun us => ⟨eR.linear us.1 + us.2 • eR 0,
                Submodule.add_mem _ (heR_lin_mem us.1) (Submodule.smul_mem _ us.2 heR0_memP)⟩
              map_add' := fun a b => Subtype.ext (by simp [map_add, add_smul]; abel)
              map_smul' := fun r a => Subtype.ext (by simp [map_smul, smul_add, smul_smul]) }
          have hL_inj : Function.Injective L_coord := fun ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ hEq => by
            have hv : eR.linear (u₁ - u₂) + (s₁ - s₂) • eR 0 = 0 := by
              have h1 := congrArg Subtype.val hEq; dsimp only [L_coord, LinearMap.coe_mk, AddHom.coe_mk] at h1
              rw [map_sub, sub_smul]; calc eR.linear u₁ - eR.linear u₂ + (s₁ • eR 0 - s₂ • eR 0)
                  = (eR.linear u₁ + s₁ • eR 0) - (eR.linear u₂ + s₂ • eR 0) := by abel
                _ = 0 := sub_eq_zero.mpr h1
            have hz0 : zQ (eR.linear (u₁ - u₂)) = 0 := by
              have h1 : eR.linear (u₁ - u₂) ∈ vectorSpan ℝ R := by
                have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                  rw [vectorSpan_image_affineMap]
                rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top)
              exact affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ (h : _ ∈ R) => h.2) _ h1
            have hs_eq : s₁ = s₂ := by
              have := congrArg zQ hv
              rw [map_add, map_smul, hz0, zero_add, heR0_R.2, smul_eq_mul, mul_one, zQ.map_zero] at this
              linarith
            subst hs_eq
            simp only [sub_self, zero_smul, add_zero] at hv
            have hu_eq : u₁ = u₂ := by
              have h1 := eR.map_vadd 0 u₁; have h2 := eR.map_vadd 0 u₂
              simp only [vadd_eq_add, add_zero] at h1 h2
              have hlin_eq : eR.linear u₁ = eR.linear u₂ := sub_eq_zero.mp (by rwa [map_sub] at hv)
              exact heR_inj (by rw [h1, h2, hlin_eq])
            exact Prod.ext hu_eq rfl
          have hL_surj : Function.Surjective L_coord :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; exact hP_dim.symm)).mp hL_inj
          let eP : ((Fin q → ℝ) × ℝ) ≃ₗ[ℝ] vectorSpan ℝ P := LinearEquiv.ofBijective L_coord ⟨hL_inj, hL_surj⟩
          -- Extend coordinate linear forms from vectorSpan ℝ P to E ⧸ W!
          have hcoord_ex : ∀ i : Fin q, ∃ φi : (E ⧸ W) →ₗ[ℝ] ℝ,
              ∀ u : Fin q → ℝ, ∀ s : ℝ, φi (eR.linear u + s • eR 0) = u i := fun i => by
            let f0 : vectorSpan ℝ P →ₗ[ℝ] ℝ := ((LinearMap.proj i).comp (LinearMap.fst ℝ (Fin q → ℝ) ℝ)).comp eP.symm.toLinearMap
            obtain ⟨φi, hφi⟩ := f0.exists_extend
            refine ⟨φi, fun u s => ?_⟩
            have h1 := LinearMap.congr_fun hφi (eP (u, s))
            have h2 : (eP (u, s)).1 = eR.linear u + s • eR 0 := rfl
            have h3 : f0 (eP (u, s)) = u i := by
              simp only [f0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
                LinearMap.fst_apply, LinearMap.proj_apply]
            have h4 : φi (eP (u, s)).1 = f0 (eP (u, s)) := h1
            rw [h2, h3] at h4; exact h4
          choose coordQ hcoordQ using hcoord_ex
          let z_aff : E →ᵃ[ℝ] ℝ := (1 - b)⁻¹ • (AffineMap.const ℝ E 1 - t)
          have hz_eval : ∀ x : E, z_aff x = zQ (π x) := fun x => by
            rw [hzQ_comp]; rfl
          let x_aff : Fin q → (E →ᵃ[ℝ] ℝ) := fun i =>
            { toFun := fun x => coordQ i (π x)
              linear := (coordQ i).comp W.mkQ
              map_vadd' := fun x v => by
                change coordQ i (W.mkQ (v + x - p₀)) = coordQ i (W.mkQ v) + coordQ i (W.mkQ (x - p₀))
                rw [add_sub_assoc, map_add, map_add] }
          have hx_of_eR : ∀ (i : Fin q) (u : Fin q → ℝ) (s : ℝ),
              coordQ i (s • eR u) = s * u i := fun i u s => by
            have heRu : eR u = eR.linear u + (1 : ℝ) • eR 0 := by
              have := eR.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; rw [one_smul]; exact this
            rw [heRu, smul_add, smul_smul, mul_one, ← map_smul, hcoordQ i (s • u) s]; simp [smul_eq_mul]
          -- Clean version of hx_bounds that works for ALL x ∈ K (including 0 < z_aff x < 1) via vertices!
          have hx_bounds_all : ∀ (i : Fin q) (x : E), x ∈ K → 0 ≤ x_aff i x ∧ x_aff i x ≤ z_aff x := fun i => by
            have hver : ∀ v, IsVertex K v → 0 ≤ x_aff i v ∧ x_aff i v ≤ z_aff v := fun v hv => by
              rcases hvals v hv with h0 | ha' | hb' | h1
              · have hzv : 1 ≤ z_aff v := by change 1 ≤ (1 - b)⁻¹ * (1 - t v); rw [h0]; simp only [sub_zero, mul_one]; exact le_of_lt hH_gt1
                have hz_pos : 0 < z_aff v := by linarith
                have hmemR : (z_aff v)⁻¹ • π v ∈ R := by
                  have h01 : 0 ≤ (z_aff v)⁻¹ ∧ (z_aff v)⁻¹ ≤ 1 := ⟨inv_nonneg.mpr (le_of_lt hz_pos), inv_le_one_of_one_le₀ hzv⟩
                  have hconv := hP_poly.convex h0P ⟨v, hv.1, rfl⟩ (sub_nonneg.mpr h01.2) h01.1 (by ring)
                  exact ⟨by simpa using hconv, by rw [map_smul, ← hz_eval, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hz_pos)]⟩
                rw [← heR_img] at hmemR; rcases hmemR with ⟨u, hu, huEq⟩
                have hπv : π v = z_aff v • eR u := by rw [huEq, smul_smul, mul_inv_cancel₀ (ne_of_gt hz_pos), one_smul]
                change 0 ≤ coordQ i (π v) ∧ coordQ i (π v) ≤ z_aff v; rw [hπv, hx_of_eR]
                exact ⟨mul_nonneg (le_of_lt hz_pos) (hu i).1, by nlinarith [(hu i).2, hz_pos]⟩
              · have hzv : 1 ≤ z_aff v := by
                  change 1 ≤ (1 - b)⁻¹ * (1 - t v); rw [ha']
                  exact (le_inv_mul_iff₀ h1b_pos).mpr (by linarith)
                have hz_pos : 0 < z_aff v := by linarith
                have hmemR : (z_aff v)⁻¹ • π v ∈ R := by
                  have h01 : 0 ≤ (z_aff v)⁻¹ ∧ (z_aff v)⁻¹ ≤ 1 := ⟨inv_nonneg.mpr (le_of_lt hz_pos), inv_le_one_of_one_le₀ hzv⟩
                  have hconv := hP_poly.convex h0P ⟨v, hv.1, rfl⟩ (sub_nonneg.mpr h01.2) h01.1 (by ring)
                  exact ⟨by simpa using hconv, by rw [map_smul, ← hz_eval, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hz_pos)]⟩
                rw [← heR_img] at hmemR; rcases hmemR with ⟨u, hu, huEq⟩
                have hπv : π v = z_aff v • eR u := by rw [huEq, smul_smul, mul_inv_cancel₀ (ne_of_gt hz_pos), one_smul]
                change 0 ≤ coordQ i (π v) ∧ coordQ i (π v) ≤ z_aff v; rw [hπv, hx_of_eR]
                exact ⟨mul_nonneg (le_of_lt hz_pos) (hu i).1, by nlinarith [(hu i).2, hz_pos]⟩
              · have hzv : z_aff v = 1 := by change (1 - b)⁻¹ * (1 - t v) = 1; rw [hb']; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)
                have hmemR : π v ∈ R := ⟨⟨v, hv.1, rfl⟩, by rw [← hz_eval, hzv]⟩
                rw [← heR_img] at hmemR; rcases hmemR with ⟨u, hu, huEq⟩
                change 0 ≤ coordQ i (π v) ∧ coordQ i (π v) ≤ z_aff v
                rw [← huEq, show eR u = (1 : ℝ) • eR u by simp, hx_of_eR, hzv, one_mul]
                exact ⟨(hu i).1, (hu i).2⟩
              · have hπ0 : π v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ ⟨hv.1, h1⟩ ⟨hp₀K, hp₀t⟩)
                have hzv : z_aff v = 0 := by rw [hz_eval, hπ0, map_zero]
                change 0 ≤ coordQ i (π v) ∧ coordQ i (π v) ≤ z_aff v; rw [hπ0, map_zero, hzv]; exact ⟨le_rfl, le_rfl⟩
            intro x hxK
            have hKeq : K = convexHull ℝ (V : Set E) := by rw [hV_eq]; exact hPoly.eq_convexHull_extremePoints
            rw [hKeq, convexHull_eq] at hxK; rcases hxK with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
            have hxcm : x_aff i (s.centerMass w u) = ∑ j ∈ s, w j * x_aff i (u j) := by
              have hf : ∀ y : E, x_aff i y = x_aff i 0 + (x_aff i).linear y := fun y => by
                have := (x_aff i).map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
              rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf, map_sum]
              have h1 : ∑ j ∈ s, (x_aff i).linear (w j • u j) = ∑ j ∈ s, w j * (x_aff i).linear (u j) :=
                Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
              rw [h1, show x_aff i 0 = (∑ j ∈ s, w j) * x_aff i 0 by rw [hw1, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by rw [hf (u j), mul_add]
            have hzcm : z_aff (s.centerMass w u) = ∑ j ∈ s, w j * z_aff (u j) := by
              have hf : ∀ y : E, z_aff y = z_aff 0 + z_aff.linear y := fun y => by
                have := z_aff.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
              rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf, map_sum]
              have h1 : ∑ j ∈ s, z_aff.linear (w j • u j) = ∑ j ∈ s, w j * z_aff.linear (u j) :=
                Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
              rw [h1, show z_aff 0 = (∑ j ∈ s, w j) * z_aff 0 by rw [hw1, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by rw [hf (u j), mul_add]
            rw [hxcm, hzcm]
            exact ⟨Finset.sum_nonneg fun j hj => mul_nonneg (hw0 j hj) (hver (u j) (show u j ∈ {v | IsVertex K v} from hV_eq ▸ huV j hj)).1,
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hver (u j) (show u j ∈ {v | IsVertex K v} from hV_eq ▸ huV j hj)).2 (hw0 j hj)⟩
          -- For every i : Fin q, both {x_aff i = 0} and {z_aff - x_aff i = 0} are FACETS of K!
          have hside_facets : ∀ i : Fin q, IsFacet K {x ∈ K | x_aff i x = 0} ∧ IsFacet K {x ∈ K | z_aff x - x_aff i x = 0} := by
            intro i
            have hmk_facet : ∀ (φ : E →ᵃ[ℝ] ℝ) (hnn : ∀ x ∈ K, 0 ≤ φ x)
                (hC0 : ∀ x ∈ C, φ x = 0) (s_out : Fin q → Bool) (hout : 0 < φ (Classical.choose (hcorners_excl eR heR_inj heR_img s_out).1))
                (hdim_proj : q ≤ affineDim (π '' {x ∈ K | φ x = 0})),
                IsFacet K {x ∈ K | φ x = 0} := fun φ hnn hC0 s_out hout hdim_proj => by
              let F : Set E := {x ∈ K | φ x = 0}
              have hFsub : F ⊆ K := fun _ h => h.1
              have hFne : F.Nonempty := ⟨p₀, hp₀K, hC0 p₀ ⟨hp₀K, hp₀t⟩⟩
              have hFneK : F ≠ K := fun hEq => by
                let v := Classical.choose (hcorners_excl eR heR_inj heR_img s_out).1
                have hvK : v ∈ K := (Classical.choose_spec (hcorners_excl eR heR_inj heR_img s_out).1).1.1
                have hvF : v ∈ F := hEq.symm ▸ hvK
                linarith [hvF.2]
              have hCsubF : C ⊆ F := fun x hx => ⟨hx.1, hC0 x hx⟩
              have hW_le_F : W ≤ vectorSpan ℝ F := vectorSpan_mono ℝ hCsubF
              have hvecPF : vectorSpan ℝ (π '' F) = Submodule.map W.mkQ (vectorSpan ℝ F) := by
                let πAff : E →ᵃ[ℝ] (E ⧸ W) :=
                  { toFun := π, linear := W.mkQ, map_vadd' := fun x v => by simp only [π, vadd_eq_add]; rw [add_sub_assoc, map_add, add_comm] }
                change vectorSpan ℝ (πAff '' F) = _
                rw [vectorSpan_image_affineMap]
              let fF := W.mkQ.domRestrict (vectorSpan ℝ F)
              have hker : LinearMap.ker fF = Submodule.map (Submodule.inclusion hW_le_F) ⊤ := by
                ext ⟨v, hvF⟩; simp only [LinearMap.mem_ker, fF, LinearMap.domRestrict_apply,
                  Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map, Submodule.mem_top,
                  true_and, Submodule.coe_inclusion]
                exact ⟨fun hvW => ⟨⟨v, hvW⟩, rfl⟩, fun ⟨⟨u, huW⟩, hEq⟩ => by have : u = v := congrArg Subtype.val hEq; exact this ▸ huW⟩
              have hker_dim : Module.finrank ℝ (LinearMap.ker fF) = k := by
                rw [hker]
                have hinj : Function.Injective (Submodule.inclusion hW_le_F) := Submodule.inclusion_injective hW_le_F
                have := LinearMap.finrank_range_of_inj hinj
                rw [LinearMap.range_eq_map] at this; exact this
              have hrg : LinearMap.range fF = vectorSpan ℝ (π '' F) := by rw [hvecPF]; ext y; simp [fF]
              have hrn := LinearMap.finrank_range_add_finrank_ker fF
              rw [hrg, hker_dim] at hrn
              have hFdim_ge : p ≤ affineDim F := by dsimp only [F, affineDim, q, p, k] at hdim_proj hrn ⊢; omega
              have hFdim_lt : affineDim F < affineDim K := by
                have hle : affineDim F ≤ affineDim K := Submodule.finrank_mono (vectorSpan_mono ℝ hFsub)
                have hne : affineDim F ≠ affineDim K := fun hEq => by
                  have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hFsub) hEq
                  have hvan := affineMap_linear_eq_zero_of_const_on (F := F) (φ := φ) (c := 0) (fun _ (h : _ ∈ F) => h.2)
                  apply hFneK; apply Set.Subset.antisymm hFsub; intro z hzK
                  have h1 := φ.linearMap_vsub z p₀; simp only [vsub_eq_sub, hC0 p₀ ⟨hp₀K, hp₀t⟩, sub_zero] at h1
                  exact ⟨hzK, h1.symm.trans (hvan _ (hvec.symm ▸ vsub_mem_vectorSpan ℝ hzK hp₀K))⟩
                omega
              exact ⟨hFsub, hFne, hFneK, ⟨φ, hnn, rfl⟩, by change affineDim F + 1 = affineDim K; dsimp only [p] at hFdim_ge; omega⟩
            constructor
            · -- F_i0 = {x ∈ K | x_aff i x = 0}
              let s_out : Fin q → Bool := fun j => decide (j = i)
              refine hmk_facet (x_aff i) (fun x hx => (hx_bounds_all i x hx).1)
                (fun x hx => by
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩)
                  change coordQ i (π x) = 0; rw [hπ0, map_zero])
                s_out ?_ ?_
              · have hsp := Classical.choose_spec (hcorners_excl eR heR_inj heR_img s_out).1
                have hπv : π (Classical.choose (hcorners_excl eR heR_inj heR_img s_out).1) = eR (cornerVec s_out) := hsp.2.2
                change 0 < coordQ i (π _)
                rw [hπv, show eR (cornerVec s_out) = (1 : ℝ) • eR (cornerVec s_out) by simp, hx_of_eR]
                simp [s_out, cornerVec]
              · -- π '' {x_aff i = 0} contains 0 and all corners of R with s i = false!
                let S_in : Finset (Fin q → Bool) := Finset.univ.filter fun s => s i = false
                have hsub : Submodule.span ℝ (insert (eR 0) ((Finset.univ.erase i).image fun j : Fin q => eR.linear (Pi.single j 1) : Set (E ⧸ W))) ≤
                    vectorSpan ℝ (π '' {x ∈ K | x_aff i x = 0}) := by
                  have h0in : (0 : E ⧸ W) ∈ π '' {x ∈ K | x_aff i x = 0} :=
                    ⟨p₀, ⟨hp₀K, by change coordQ i (π p₀) = 0; simp [π]⟩, by simp [π]⟩
                  have hcor_in : ∀ s : Fin q → Bool, s i = false → eR (cornerVec s) ∈ π '' {x ∈ K | x_aff i x = 0} := fun s hs => by
                    obtain ⟨v, hvV, hvb', hvπ⟩ := (hcorners_excl eR heR_inj heR_img s).1
                    have hπv : π v = eR (cornerVec s) := hvπ
                    refine ⟨v, ⟨hvV.1, ?_⟩, hπv⟩
                    change coordQ i (π v) = 0
                    rw [hπv, show eR (cornerVec s) = (1 : ℝ) • eR (cornerVec s) by simp, hx_of_eR]
                    simp [cornerVec, hs]
                  have heR0_in : eR 0 ∈ π '' {x ∈ K | x_aff i x = 0} := by
                    have h := hcor_in (fun _ => false) rfl
                    have h0eq : cornerVec (fun _ : Fin q => false) = 0 := by ext j; simp [cornerVec]
                    rwa [h0eq] at h
                  rw [Submodule.span_le]; rintro u hu
                  rcases Set.mem_insert_iff.mp hu with rfl | hu'
                  · simpa using vsub_mem_vectorSpan ℝ heR0_in h0in
                  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu') with ⟨j, hj, rfl⟩
                    have hne : j ≠ i := Finset.ne_of_mem_erase hj
                    let sj : Fin q → Bool := fun r => decide (r = j)
                    have hsj_in : eR (cornerVec sj) ∈ π '' {x ∈ K | x_aff i x = 0} := hcor_in sj (by simp [sj, hne.symm])
                    have hcor_eq : cornerVec sj = Pi.single j (1 : ℝ) := by
                      ext r; by_cases hr : r = j <;> simp [sj, cornerVec, Pi.single_apply, hr]
                    have hdiff : eR (cornerVec sj) - eR 0 = eR.linear (Pi.single j 1) := by
                      have := eR.linearMap_vsub (cornerVec sj) 0; simp only [vsub_eq_sub, sub_zero] at this
                      exact this.symm.trans (congrArg eR.linear hcor_eq)
                    rw [← hdiff]; exact vsub_mem_vectorSpan ℝ hsj_in heR0_in
                have hind : LinearIndependent ℝ (fun p : Option {j : Fin q // j ≠ i} =>
                    match p with | none => eR 0 | some j => eR.linear (Pi.single j.1 1)) := by
                  rw [Fintype.linearIndependent_iff]; intro c hc
                  have hsum : eR.linear (∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 1) + c none • eR 0 = 0 := by
                    rw [Fintype.sum_option, add_comm] at hc
                    rw [map_sum]; convert hc using 2; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
                  have hEq : L_coord (∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 1, c none) = L_coord (0, 0) :=
                    Subtype.ext (by simpa [L_coord] using hsum)
                  have hpair := hL_inj hEq
                  have hnone : c none = 0 := congrArg Prod.snd hpair
                  have hvec0 : ∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 (1 : ℝ) = 0 := congrArg Prod.fst hpair
                  intro p; cases p with
                  | none => exact hnone
                  | some j =>
                    have hj0 := congrFun hvec0 j.1
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero] at hj0
                    rw [Finset.sum_eq_single j] at hj0
                    · simpa using hj0
                    · intro b _ hbj; simp [show j.1 ≠ b.1 from fun h => hbj (Subtype.ext h.symm)]
                    · intro h; exact absurd (Finset.mem_univ j) h
                have hrange_le : Submodule.span ℝ (Set.range fun p : Option {j : Fin q // j ≠ i} =>
                    match p with | none => eR 0 | some j => eR.linear (Pi.single j.1 1)) ≤
                    vectorSpan ℝ (π '' {x ∈ K | x_aff i x = 0}) := by
                  refine le_trans (Submodule.span_mono ?_) hsub
                  rintro _ ⟨p, rfl⟩; cases p with
                  | none => exact Set.mem_insert _ _
                  | some j => exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩))
                have hfin := Submodule.finrank_mono hrange_le
                rw [finrank_span_eq_card hind, Fintype.card_option, Fintype.card_subtype_compl,
                  Fintype.card_fin, Fintype.card_unique] at hfin
                dsimp only [affineDim]; omega
            · -- F_i1 = {x ∈ K | z_aff x - x_aff i x = 0}
              let s_out : Fin q → Bool := fun _ => false
              refine hmk_facet (z_aff - x_aff i) (fun x hx => sub_nonneg.mpr (hx_bounds_all i x hx).2)
                (fun x hx => by
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩)
                  change z_aff x - coordQ i (π x) = 0; rw [hz_eval, hπ0, map_zero, map_zero, sub_self])
                s_out ?_ ?_
              · have hsp := Classical.choose_spec (hcorners_excl eR heR_inj heR_img s_out).1
                have hπv : π (Classical.choose (hcorners_excl eR heR_inj heR_img s_out).1) = eR (cornerVec s_out) := hsp.2.2
                change 0 < z_aff _ - coordQ i (π _)
                rw [hz_eval, hπv, show eR (cornerVec s_out) = (1 : ℝ) • eR (cornerVec s_out) by simp, hx_of_eR,
                  show zQ ((1 : ℝ) • eR (cornerVec s_out)) = 1 by rw [one_smul]; exact (heR_img ▸ ⟨cornerVec s_out, cornerVec_mem_unitCube s_out, rfl⟩ : eR (cornerVec s_out) ∈ R).2]
                simp [s_out, cornerVec]
              · -- π '' {z_aff - x_aff i = 0} contains 0 and all corners of R with s i = true!
                let s1 : Fin q → Bool := fun j => decide (j = i)
                have h0in : (0 : E ⧸ W) ∈ π '' {x ∈ K | z_aff x - x_aff i x = 0} :=
                  ⟨p₀, ⟨hp₀K, by change z_aff p₀ - coordQ i (π p₀) = 0; rw [hz_eval]; simp [π]⟩, by simp [π]⟩
                have hcor_in : ∀ s : Fin q → Bool, s i = true → eR (cornerVec s) ∈ π '' {x ∈ K | z_aff x - x_aff i x = 0} := fun s hs => by
                  obtain ⟨v, hvV, hvb', hvπ⟩ := (hcorners_excl eR heR_inj heR_img s).1
                  have hπv : π v = eR (cornerVec s) := hvπ
                  refine ⟨v, ⟨hvV.1, ?_⟩, hπv⟩
                  change z_aff v - coordQ i (π v) = 0
                  rw [hz_eval, hπv, show eR (cornerVec s) = (1 : ℝ) • eR (cornerVec s) by simp, hx_of_eR,
                    show zQ ((1 : ℝ) • eR (cornerVec s)) = 1 by rw [one_smul]; exact (heR_img ▸ ⟨cornerVec s, cornerVec_mem_unitCube s, rfl⟩ : eR (cornerVec s) ∈ R).2]
                  simp [cornerVec, hs]
                have hs1_in : eR (cornerVec s1) ∈ π '' {x ∈ K | z_aff x - x_aff i x = 0} := hcor_in s1 (by simp [s1])
                have hsub : Submodule.span ℝ (Set.range fun p : Option {j : Fin q // j ≠ i} =>
                    match p with | none => eR (cornerVec s1) | some j => eR.linear (Pi.single j.1 1)) ≤
                    vectorSpan ℝ (π '' {x ∈ K | z_aff x - x_aff i x = 0}) := by
                  rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; cases p with
                  | none => simpa using vsub_mem_vectorSpan ℝ hs1_in h0in
                  | some j =>
                    let sj : Fin q → Bool := fun r => decide (r = i ∨ r = j.1)
                    have hsj_in : eR (cornerVec sj) ∈ π '' {x ∈ K | z_aff x - x_aff i x = 0} := hcor_in sj (by simp [sj])
                    have hdiff_c : cornerVec sj - cornerVec s1 = Pi.single j.1 (1 : ℝ) := by
                      ext r; by_cases hrj : r = j.1
                      · subst hrj; simp [sj, s1, cornerVec, decide_eq_false j.2]
                      · rw [Pi.single_eq_of_ne hrj]
                        by_cases hri : r = i <;> simp [sj, s1, cornerVec, hrj, hri]
                    have hdiff : eR (cornerVec sj) - eR (cornerVec s1) = eR.linear (Pi.single j.1 1) := by
                      have := eR.linearMap_vsub (cornerVec sj) (cornerVec s1)
                      simp only [vsub_eq_sub, hdiff_c] at this; exact this.symm
                    dsimp only; rw [← hdiff]; exact vsub_mem_vectorSpan ℝ hsj_in hs1_in
                have hind : LinearIndependent ℝ (fun p : Option {j : Fin q // j ≠ i} =>
                    match p with | none => eR (cornerVec s1) | some j => eR.linear (Pi.single j.1 1)) := by
                  rw [Fintype.linearIndependent_iff]; intro c hc
                  have heRs1 : eR (cornerVec s1) = eR.linear (cornerVec s1) + eR 0 := by
                    have := eR.map_vadd 0 (cornerVec s1); simp only [vadd_eq_add, add_zero] at this; exact this
                  rw [Fintype.sum_option, heRs1, smul_add, add_comm] at hc
                  have hsum : eR.linear (c none • cornerVec s1 + ∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 1) + c none • eR 0 = 0 := by
                    rw [map_add, map_smul, map_sum]
                    calc c none • eR.linear (cornerVec s1) + ∑ j, eR.linear (c (some j) • Pi.single j.1 1) + c none • eR 0
                        = ∑ j, c (some j) • eR.linear (Pi.single j.1 1) + (c none • eR.linear (cornerVec s1) + c none • eR 0) := by
                            rw [Finset.sum_congr rfl fun j _ => map_smul _ _ _]; abel
                      _ = 0 := hc
                  have hEqL : L_coord (c none • cornerVec s1 + ∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 1, c none) = L_coord (0, 0) :=
                    Subtype.ext (by simpa [L_coord] using hsum)
                  have hpair := hL_inj hEqL
                  have hnone : c none = 0 := congrArg Prod.snd hpair
                  have hvec0 : ∑ j : {j : Fin q // j ≠ i}, c (some j) • Pi.single j.1 (1 : ℝ) = 0 := by
                    have := congrArg Prod.fst hpair; rwa [hnone, zero_smul, zero_add] at this
                  intro p; cases p with
                  | none => exact hnone
                  | some j =>
                    have hj0 := congrFun hvec0 j.1
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero] at hj0
                    rw [Finset.sum_eq_single j] at hj0
                    · simpa using hj0
                    · intro b _ hbj; simp [show j.1 ≠ b.1 from fun h => hbj (Subtype.ext h.symm)]
                    · intro h; exact absurd (Finset.mem_univ j) h
                have hfin := Submodule.finrank_mono hsub
                rw [finrank_span_eq_card hind, Fintype.card_option, Fintype.card_subtype_compl,
                  Fintype.card_fin, Fintype.card_unique] at hfin
                have hsetEq : {x ∈ K | (z_aff - x_aff i) x = 0} = {x ∈ K | z_aff x - x_aff i x = 0} := rfl
                rw [hsetEq]; dsimp only [affineDim] at hfin ⊢; omega
          -- Now split on q = 2 vs q = 1!
          rcases hq_12 with hq1 | hq2
          · -- CASE q = 1 (The segment)!
            have hq_eq1 : q = 1 := hq1
            let i0 : Fin q := ⟨0, by omega⟩
            let f : E →ᵃ[ℝ] ℝ := x_aff i0
            let g : E →ᵃ[ℝ] ℝ := z_aff - f
            have hFf : IsFacet K {x ∈ K | f x = 0} := (hside_facets i0).1
            have hFg : IsFacet K {x ∈ K | g x = 0} := (hside_facets i0).2
            -- Using hcorners_excl, show f x ≤ 1 and g x ≤ 1 for EVERY x ∈ K!
            have hfg_le1 : ∀ x ∈ K, f x ≤ 1 ∧ g x ≤ 1 := by
              -- It suffices to check vertices v of K, then use convexHull V!
              have hver : ∀ v, IsVertex K v → f v ≤ 1 ∧ g v ≤ 1 := fun v hv => by
                have hf_nn := (hx_bounds_all i0 v hv.1).1
                have hg_nn : 0 ≤ g v := sub_nonneg.mpr (hx_bounds_all i0 v hv.1).2
                have hfg_sum : f v + g v = z_aff v := by change f v + (z_aff v - f v) = z_aff v; ring
                by_cases hzv1 : z_aff v ≤ 1
                · exact ⟨by linarith, by linarith⟩
                · push Not at hzv1
                  let Z := z_aff v
                  have hZH : Z ≤ H := by
                    change (1 - b)⁻¹ * (1 - t v) ≤ (1 - b)⁻¹
                    have := (Set.mem_Icc.mp (ht.le ⟨v, hv.1, rfl⟩)).1
                    nlinarith [inv_pos.mpr h1b_pos]
                  let PZ : Set (E ⧸ W) := {y ∈ P | zQ y = Z}
                  -- Parameterize {zQ = Z} inside vectorSpan ℝ P by s ↦ eR.linear (fun _ => s) + Z • eR 0!
                  let lineZ : ℝ →ᵃ[ℝ] (E ⧸ W) :=
                    { toFun := fun s => eR.linear (fun _ => s) + Z • eR 0
                      linear :=
                        { toFun := fun s => eR.linear (fun _ => s)
                          map_add' := fun s₁ s₂ => by rw [← map_add]; rfl
                          map_smul' := fun r s => by rw [← map_smul]; rfl }
                      map_vadd' := fun s r => by
                        change eR.linear (fun _ => r + s) + Z • eR 0 = eR.linear (fun _ => r) + (eR.linear (fun _ => s) + Z • eR 0)
                        rw [show (fun _ : Fin q => r + s) = (fun _ => r) + (fun _ => s) from rfl, map_add]; abel }
                  have hlineZ_inj : Function.Injective lineZ := fun s₁ s₂ hEq => by
                    have h1 : eR.linear (fun _ : Fin q => s₁) = eR.linear (fun _ : Fin q => s₂) := add_right_cancel hEq
                    have h2 := hL_inj (Subtype.ext (by simpa [L_coord] using h1) : L_coord (fun _ => s₁, 0) = L_coord (fun _ => s₂, 0))
                    exact congrFun (congrArg Prod.fst h2) i0
                  have hPZ_in_range : ∀ y ∈ PZ, y = lineZ (coordQ i0 y) := fun y ⟨hyP, hyZ⟩ => by
                    have hyW : y ∈ vectorSpan ℝ P := by simpa using vsub_mem_vectorSpan ℝ hyP h0P
                    obtain ⟨⟨u, s⟩, hus⟩ := eP.surjective ⟨y, hyW⟩
                    have hy_eq : y = eR.linear u + s • eR 0 := (congrArg Subtype.val hus).symm
                    have hz_eq : zQ y = s := by
                      rw [hy_eq, map_add, map_smul, heR0_R.2, smul_eq_mul, mul_one]
                      have h0 : zQ (eR.linear u) = 0 :=
                        affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ (h : _ ∈ R) => h.2) _
                          (by
                            have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                              rw [vectorSpan_image_affineMap]
                            rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top))
                      rw [h0, zero_add]
                    have hu_eq : u = fun _ => coordQ i0 y := by
                      ext j; have hj : j = i0 := Fin.ext (by have := j.2; dsimp only [i0]; omega)
                      rw [hj, hy_eq, hcoordQ i0 u s]
                    change y = eR.linear (fun _ => coordQ i0 y) + Z • eR 0
                    calc y = eR.linear u + s • eR 0 := hy_eq
                      _ = eR.linear (fun _ => coordQ i0 y) + Z • eR 0 := by rw [hu_eq, ← hz_eq, hyZ]
                  -- Pull PZ back to I_Z := lineZ⁻¹(PZ) ⊆ [0, Z]: it is a compact convex interval [α, β] with α < β!
                  let IZ : Set ℝ := lineZ ⁻¹' PZ
                  have hIZ_img : lineZ '' IZ = PZ := Set.image_preimage_eq_iff.mpr fun y hy => ⟨coordQ i0 y, (hPZ_in_range y hy).symm⟩
                  have hIZ_conv : Convex ℝ IZ := by
                    intro s₁ hs₁ s₂ hs₂ r₁ r₂ hr₁ hr₂ hr12
                    change lineZ (r₁ • s₁ + r₂ • s₂) ∈ PZ
                    have hline : lineZ (r₁ • s₁ + r₂ • s₂) = r₁ • lineZ s₁ + r₂ • lineZ s₂ := by
                      have h1 := lineZ.apply_lineMap s₁ s₂ r₂
                      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, show (1 : ℝ) - r₂ = r₁ by linarith] at h1
                      exact h1
                    rw [hline]
                    exact ⟨hP_poly.convex hs₁.1 hs₂.1 hr₁ hr₂ hr12, by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hs₁.2, hs₂.2]; nlinarith⟩
                  have hIZ_ne : IZ.Nonempty := ⟨coordQ i0 (π v), by
                    change lineZ (coordQ i0 (π v)) ∈ PZ
                    rw [← hPZ_in_range (π v) ⟨⟨v, hv.1, rfl⟩, (hz_eval v).symm⟩]
                    exact ⟨⟨v, hv.1, rfl⟩, (hz_eval v).symm⟩⟩
                  have hIZ_sub : IZ ⊆ Set.Icc 0 Z := fun s hs => by
                    rcases hs.1 with ⟨x, hxK, hxπ⟩
                    have hcs : coordQ i0 (lineZ s) = s := by
                      change coordQ i0 (eR.linear (fun _ => s) + Z • eR 0) = s; rw [hcoordQ i0]
                    have hx_eq : f x = s := by change coordQ i0 (π x) = s; rw [hxπ, hcs]
                    have hzx : z_aff x = Z := by rw [hz_eval, hxπ]; exact hs.2
                    have hbd := hx_bounds_all i0 x hxK
                    exact ⟨by linarith, by linarith⟩
                  -- Show IZ is closed (continuous preimage of compact/closed PZ), hence compact!
                  have hPZ_closed : IsClosed PZ :=
                    hP_poly.isClosed.inter (isClosed_singleton.preimage zQ.continuous_of_finiteDimensional)
                  have hIZ_comp : IsCompact IZ :=
                    isCompact_Icc.of_isClosed_subset (hPZ_closed.preimage lineZ.continuous_of_finiteDimensional) hIZ_sub
                  obtain ⟨α, hαIZ, hα_min⟩ := hIZ_comp.exists_isMinOn hIZ_ne continuousOn_id
                  obtain ⟨β, hβIZ, hβ_max⟩ := hIZ_comp.exists_isMaxOn hIZ_ne continuousOn_id
                  have hIZ_eq : IZ = Set.Icc α β := by
                    apply Set.Subset.antisymm
                    · intro s hs; exact ⟨hα_min hs, hβ_max hs⟩
                    · exact hIZ_conv.ordConnected.out hαIZ hβIZ
                  -- Show α < β (since PZ contains (Z/H) • (π '' B), which has affineDim = 1)!
                  have hα_lt_β : α < β := by
                    have hB_in_PZ : ∀ x ∈ B, (Z / H) • π x ∈ PZ := fun x hxB => by
                      have h01 : 0 ≤ Z / H ∧ Z / H ≤ 1 := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr hZH⟩
                      have hconv := hP_poly.convex h0P ⟨x, hB.1 hxB, rfl⟩ (sub_nonneg.mpr h01.2) h01.1 (by ring)
                      have hzx : zQ (π x) = H := by rw [hzQ_comp, hxB.2]; simp [H]
                      exact ⟨by simpa using hconv, by rw [map_smul, hzx, smul_eq_mul, div_mul_cancel₀ _ (by linarith)]⟩
                    by_contra hnot; push Not at hnot
                    have hsing : IZ = {α} := by
                      rw [hIZ_eq]; ext s; simp only [Set.mem_Icc, Set.mem_singleton_iff]
                      exact ⟨fun ⟨h1, h2⟩ => by linarith, fun h => by rw [h]; exact ⟨le_rfl, hα_min hβIZ⟩⟩
                    have hPZ0 : affineDim PZ = 0 := by
                      rw [← hIZ_img, affineDim_image_of_injOn lineZ hlineZ_inj.injOn, hsing, affineDim, vectorSpan_singleton, finrank_bot]
                    have hex2 : ∃ x₁ ∈ B, ∃ x₂ ∈ B, π x₁ ≠ π x₂ := by
                      by_contra hall; push Not at hall
                      obtain ⟨x₀, hx₀B⟩ := hB.2.1
                      have hleW : vectorSpan ℝ B ≤ W := by
                        rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
                        have h1 : π x₁ = π x₂ := hall x₁ hx₁ x₂ hx₂
                        have h2 : W.mkQ (x₁ - x₂) = 0 := by
                          have : W.mkQ (x₁ - p₀) = W.mkQ (x₂ - p₀) := h1
                          rw [show x₁ - x₂ = (x₁ - p₀) - (x₂ - p₀) by abel, map_sub, this, sub_self]
                        exact (Submodule.Quotient.mk_eq_zero W).mp h2
                      have hdim_le : affineDim B ≤ k := Submodule.finrank_mono hleW
                      have hBdim : affineDim B + 1 = affineDim K := hB.2.2.2.2
                      dsimp only [q, p, k] at hq_pos hdim_le hBdim ⊢; omega
                    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hex2
                    have h1 := hB_in_PZ x₁ hx₁; have h2 := hB_in_PZ x₂ hx₂
                    have hbot : vectorSpan ℝ PZ = ⊥ := Submodule.finrank_eq_zero.mp hPZ0
                    have hsub0 : (Z / H) • π x₁ - (Z / H) • π x₂ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ vsub_mem_vectorSpan ℝ h1 h2)
                    rw [← smul_sub] at hsub0
                    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left (ne_of_gt (div_pos (by linarith) (by linarith)))))
                  -- Every s ∈ (α, β) gives lineZ s ∈ intrinsicInterior ℝ PZ!
                  have hIoo_int : ∀ s ∈ Set.Ioo α β, lineZ s ∈ intrinsicInterior ℝ PZ := fun s hs => by
                    rw [← hIZ_img, intrinsicInterior_image_of_injOn lineZ hlineZ_inj.injOn]
                    refine ⟨s, ?_, rfl⟩
                    have hIZ_dim : affineDim IZ = 1 := by
                      have hne : β - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα_lt_β)
                      have hle : Submodule.span ℝ {β - α} ≤ vectorSpan ℝ IZ := by
                        rw [Submodule.span_le]; rintro _ rfl; exact vsub_mem_vectorSpan ℝ hβIZ hαIZ
                      have hge1 : 1 ≤ affineDim IZ := by
                        have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
                      have hle1 : affineDim IZ ≤ 1 := le_trans (Submodule.finrank_le _) (by rw [Module.finrank_self])
                      omega
                    have htop : affineSpan ℝ IZ = ⊤ := by
                      have hvec : vectorSpan ℝ IZ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; exact hIZ_dim)
                      rw [eq_top_iff]; intro y _
                      have : y - α ∈ vectorSpan ℝ IZ := hvec.symm ▸ Submodule.mem_top
                      have := add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ IZ hαIZ) this
                      simpa [add_sub_cancel] using this
                    rw [intrinsicInterior_eq_interior_of_top htop, hIZ_eq, interior_Icc]; exact hs
                  -- Exclusion at corner s = false (eR 0) forces Z - 1 ≤ α!
                  have hZ1_le_α : Z - 1 ≤ α := by
                    by_contra hlt; push Not at hlt
                    have hα0 : 0 ≤ α := (hIZ_sub hαIZ).1
                    let sMid := (α + min β (Z - 1)) / 2
                    have hsMid_Ioo : sMid ∈ Set.Ioo α β := ⟨by dsimp only [sMid]; linarith [lt_min hα_lt_β hlt],
                      by dsimp only [sMid]; linarith [min_le_left β (Z - 1), lt_min hα_lt_β hlt]⟩
                    have hsMid_0 : 0 < sMid := by dsimp only [sMid]; linarith [lt_min hα_lt_β hlt]
                    have hsMid_lt : sMid < Z - 1 := by dsimp only [sMid]; linarith [min_le_right β (Z - 1), lt_min hα_lt_β hlt]
                    let w_u : Fin q → ℝ := fun _ => sMid / (Z - 1)
                    have hw_int : w_u ∈ intrinsicInterior ℝ (unitCube q) := by
                      rw [intrinsicInterior_unitCube]; intro j; dsimp only [w_u]
                      exact ⟨div_pos hsMid_0 (sub_pos.mpr hzv1), (div_lt_one (sub_pos.mpr hzv1)).mpr hsMid_lt⟩
                    have hcomb : eR (cornerVec (fun _ : Fin q => false)) + (Z - 1) • eR w_u = lineZ sMid := by
                      have h0c : cornerVec (fun _ : Fin q => false) = 0 := by ext j; simp [cornerVec]
                      rw [h0c]
                      have h1 := eR.map_vadd 0 w_u; simp only [vadd_eq_add, add_zero] at h1
                      change eR 0 + (Z - 1) • eR w_u = eR.linear (fun _ => sMid) + Z • eR 0
                      rw [h1, smul_add, ← map_smul]
                      have hsc : (Z - 1) • w_u = fun _ => sMid := by
                        ext j; simp only [Pi.smul_apply, smul_eq_mul, w_u]
                        rw [← mul_div_assoc, mul_comm (Z - 1) sMid, mul_div_cancel_right₀ sMid (sub_ne_zero.mpr (ne_of_gt hzv1))]
                      rw [hsc]
                      calc eR 0 + (eR.linear (fun _ => sMid) + (Z - 1) • eR 0)
                          = eR.linear (fun _ => sMid) + (1 + (Z - 1)) • eR 0 := by rw [add_smul, one_smul]; abel
                        _ = eR.linear (fun _ => sMid) + Z • eR 0 := by rw [add_sub_cancel]
                    exact Set.disjoint_left.mp ((hcorners_excl eR heR_inj heR_img (fun _ => false)).2 Z hzv1 hZH)
                      (hIoo_int sMid hsMid_Ioo) ⟨eR w_u, by change eR w_u ∈ intrinsicInterior ℝ R; rw [← heR_img, intrinsicInterior_image_of_injOn eR heR_inj.injOn]; exact ⟨w_u, hw_int, rfl⟩, hcomb⟩
                  -- Exclusion at corner s = true (eR 1) forces β ≤ 1!
                  have hβ_le_1 : β ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    have hβZ : β ≤ Z := (hIZ_sub hβIZ).2
                    let sMid := (max α 1 + β) / 2
                    have hsMid_Ioo : sMid ∈ Set.Ioo α β := ⟨by dsimp only [sMid]; linarith [le_max_left α 1, max_lt hα_lt_β hgt],
                      by dsimp only [sMid]; linarith [max_lt hα_lt_β hgt]⟩
                    have hsMid_gt1 : 1 < sMid := by dsimp only [sMid]; linarith [le_max_right α 1, max_lt hα_lt_β hgt]
                    have hsMid_ltZ : sMid < Z := by linarith [hsMid_Ioo.2]
                    let w_u : Fin q → ℝ := fun _ => (sMid - 1) / (Z - 1)
                    have hw_int : w_u ∈ intrinsicInterior ℝ (unitCube q) := by
                      rw [intrinsicInterior_unitCube]; intro j; dsimp only [w_u]
                      exact ⟨div_pos (sub_pos.mpr hsMid_gt1) (sub_pos.mpr hzv1), (div_lt_one (sub_pos.mpr hzv1)).mpr (by linarith)⟩
                    have hcomb : eR (cornerVec (fun _ : Fin q => true)) + (Z - 1) • eR w_u = lineZ sMid := by
                      have h1c : cornerVec (fun _ : Fin q => true) = fun _ => 1 := by ext j; simp [cornerVec]
                      rw [h1c]
                      have h1 := eR.map_vadd 0 (fun _ : Fin q => (1 : ℝ))
                      have h2 := eR.map_vadd 0 w_u; simp only [vadd_eq_add, add_zero] at h1 h2
                      change eR (fun _ => 1) + (Z - 1) • eR w_u = eR.linear (fun _ => sMid) + Z • eR 0
                      rw [h1, h2, smul_add, ← map_smul]
                      have hsc : (fun _ : Fin q => (1 : ℝ)) + (Z - 1) • w_u = fun _ => sMid := by
                        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w_u]
                        rw [← mul_div_assoc, mul_comm (Z - 1) (sMid - 1), mul_div_cancel_right₀ (sMid - 1) (sub_ne_zero.mpr (ne_of_gt hzv1))]; ring
                      calc (eR.linear (fun _ => 1) + eR 0) + (eR.linear ((Z - 1) • w_u) + (Z - 1) • eR 0)
                          = eR.linear ((fun _ => 1) + (Z - 1) • w_u) + (1 + (Z - 1)) • eR 0 := by rw [map_add, add_smul, one_smul]; abel
                        _ = eR.linear (fun _ => sMid) + Z • eR 0 := by rw [hsc, add_sub_cancel]
                    exact Set.disjoint_left.mp ((hcorners_excl eR heR_inj heR_img (fun _ => true)).2 Z hzv1 hZH)
                      (hIoo_int sMid hsMid_Ioo) ⟨eR w_u, by change eR w_u ∈ intrinsicInterior ℝ R; rw [← heR_img, intrinsicInterior_image_of_injOn eR heR_inj.injOn]; exact ⟨w_u, hw_int, rfl⟩, hcomb⟩
                  have hfv_in : f v ∈ IZ := by
                    change lineZ (coordQ i0 (π v)) ∈ PZ
                    rw [← hPZ_in_range (π v) ⟨⟨v, hv.1, rfl⟩, (hz_eval v).symm⟩]
                    exact ⟨⟨v, hv.1, rfl⟩, (hz_eval v).symm⟩
                  have hfv_bd := hIZ_eq ▸ hfv_in
                  exact ⟨by linarith [hfv_bd.2], by linarith [hfv_bd.1]⟩
              intro x hxK
              have hKeq : K = convexHull ℝ (V : Set E) := by rw [hV_eq]; exact hPoly.eq_convexHull_extremePoints
              rw [hKeq, convexHull_eq] at hxK; rcases hxK with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
              have hfcm : f (s.centerMass w u) = ∑ j ∈ s, w j * f (u j) := by
                have hf : ∀ y : E, f y = f 0 + f.linear y := fun y => by
                  have := f.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
                rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf, map_sum]
                have h1 : ∑ j ∈ s, f.linear (w j • u j) = ∑ j ∈ s, w j * f.linear (u j) :=
                  Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
                rw [h1, show f 0 = (∑ j ∈ s, w j) * f 0 by rw [hw1, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [hf (u j), mul_add]
              have hgcm : g (s.centerMass w u) = ∑ j ∈ s, w j * g (u j) := by
                have hg : ∀ y : E, g y = g 0 + g.linear y := fun y => by
                  have := g.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
                rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hg, map_sum]
                have h1 : ∑ j ∈ s, g.linear (w j • u j) = ∑ j ∈ s, w j * g.linear (u j) :=
                  Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
                rw [h1, show g 0 = (∑ j ∈ s, w j) * g 0 by rw [hw1, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [hg (u j), mul_add]
              rw [hfcm, hgcm]
              exact ⟨calc ∑ j ∈ s, w j * f (u j) ≤ ∑ j ∈ s, w j * 1 := Finset.sum_le_sum fun j hj =>
                    mul_le_mul_of_nonneg_left (hver (u j) (show u j ∈ {v | IsVertex K v} from hV_eq ▸ huV j hj)).1 (hw0 j hj)
                  _ = 1 := by simp [hw1],
                calc ∑ j ∈ s, w j * g (u j) ≤ ∑ j ∈ s, w j * 1 := Finset.sum_le_sum fun j hj =>
                    mul_le_mul_of_nonneg_left (hver (u j) (show u j ∈ {v | IsVertex K v} from hV_eq ▸ huV j hj)).2 (hw0 j hj)
                  _ = 1 := by simp [hw1]⟩
            -- Both f '' K = [0, 1] and g '' K = [0, 1]!
            obtain ⟨vf1, hvf1V, hvf1b, hvf1π⟩ := (hcorners_excl eR heR_inj heR_img (fun _ => true)).1
            obtain ⟨vg1, hvg1V, hvg1b, hvg1π⟩ := (hcorners_excl eR heR_inj heR_img (fun _ => false)).1
            have hvf1_f : f vf1 = 1 := by
              have hπ1 : π vf1 = eR (cornerVec (fun _ => true)) := hvf1π
              change coordQ i0 (π vf1) = 1
              rw [hπ1, show eR (cornerVec (fun _ => true)) = (1 : ℝ) • eR (cornerVec (fun _ => true)) by simp, hx_of_eR]; simp [cornerVec]
            have hvf1_g : g vf1 = 0 := by
              change z_aff vf1 - f vf1 = 0; rw [hvf1_f, hz_eval, hzQ_comp, hvf1b, inv_mul_cancel₀ (ne_of_gt h1b_pos), sub_self]
            have hvg1_f : f vg1 = 0 := by
              have hπ2 : π vg1 = eR (cornerVec (fun _ => false)) := hvg1π
              change coordQ i0 (π vg1) = 0
              rw [hπ2, show eR (cornerVec (fun _ => false)) = (1 : ℝ) • eR (cornerVec (fun _ => false)) by simp, hx_of_eR]; simp [cornerVec]
            have hvg1_g : g vg1 = 1 := by
              change z_aff vg1 - f vg1 = 1; rw [hvg1_f, hz_eval, hzQ_comp, hvg1b, inv_mul_cancel₀ (ne_of_gt h1b_pos), sub_zero]
            have hf_img : f '' K = Set.Icc (0 : ℝ) 1 := by
              apply Set.Subset.antisymm
              · rintro _ ⟨x, hxK, rfl⟩; exact ⟨(hx_bounds_all i0 x hxK).1, (hfg_le1 x hxK).1⟩
              · intro r ⟨hr0, hr1⟩
                refine ⟨(1 - r) • p₀ + r • vf1, hbody.1 hp₀K hvf1V.1 (sub_nonneg.mpr hr1) hr0 (by ring), ?_⟩
                have hline : (1 - r) • p₀ + r • vf1 = AffineMap.lineMap p₀ vf1 r := by rw [AffineMap.lineMap_apply_module]
                rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hvf1_f,
                  show f p₀ = 0 by change coordQ i0 (π p₀) = 0; simp [π]]; simp
            have hg_img : g '' K = Set.Icc (0 : ℝ) 1 := by
              apply Set.Subset.antisymm
              · rintro _ ⟨x, hxK, rfl⟩; exact ⟨sub_nonneg.mpr (hx_bounds_all i0 x hxK).2, (hfg_le1 x hxK).2⟩
              · intro r ⟨hr0, hr1⟩
                refine ⟨(1 - r) • p₀ + r • vg1, hbody.1 hp₀K hvg1V.1 (sub_nonneg.mpr hr1) hr0 (by ring), ?_⟩
                have hline : (1 - r) • p₀ + r • vg1 = AffineMap.lineMap p₀ vg1 r := by rw [AffineMap.lineMap_apply_module]
                rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hvg1_g,
                  show g p₀ = 0 by change z_aff p₀ - coordQ i0 (π p₀) = 0; rw [hz_eval]; simp [π]]; simp
            -- P is NOT a parallelotope (central symmetry would force (1, 1) ∈ P ⇒ 2 ≤ H)!
            have hP_notPar : ¬ IsParallelotope P := fun hPpar => by
              rcases hPpar with ⟨eP0, _, heP0_img⟩
              let cP := eP0 (fun _ => (1 : ℝ) / 2)
              have hsym : ∀ y ∈ P, (2 : ℝ) • cP - y ∈ P := fun y hy => by
                rw [← heP0_img] at hy ⊢; rcases hy with ⟨u, hu, rfl⟩
                refine ⟨fun j => 1 - u j, fun j => ⟨by linarith [(hu j).2], by linarith [(hu j).1]⟩, ?_⟩
                have h1 := eP0.map_vadd 0 u; have h2 := eP0.map_vadd 0 (fun _ => (1 : ℝ) / 2)
                have h3 := eP0.map_vadd 0 (fun j => 1 - u j)
                simp only [vadd_eq_add, add_zero] at h1 h2 h3
                dsimp only [cP]; rw [h1, h2, h3]
                have hlin : (2 : ℝ) • eP0.linear (fun _ => (1 : ℝ) / 2) - eP0.linear u = eP0.linear (fun j => 1 - u j) := by
                  rw [← map_smul, ← map_sub]; congr 1; ext j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
                calc eP0.linear (fun j => 1 - u j) + eP0 0
                    = ((2 : ℝ) • eP0.linear (fun _ => (1 : ℝ) / 2) - eP0.linear u) + eP0 0 := by rw [hlin]
                  _ = (2 : ℝ) • (eP0.linear (fun _ => (1 : ℝ) / 2) + eP0 0) - (eP0.linear u + eP0 0) := by module
              have h2cP : (2 : ℝ) • cP ∈ P := by simpa using hsym 0 h0P
              -- Since 0 ∈ P, π vf1 ∈ P, π vg1 ∈ P, and 0 ≤ coordQ i0 ≤ 1 and 0 ≤ zQ - coordQ i0 ≤ 1 on P:
              have hcf_ge : 1 ≤ (2 : ℝ) • coordQ i0 cP := by
                have hmem := hsym (π vf1) ⟨vf1, hvf1V.1, rfl⟩
                rcases hmem with ⟨x, hxK, hxπ⟩
                have hnn := (hx_bounds_all i0 x hxK).1
                change 0 ≤ coordQ i0 (π x) at hnn
                rw [hxπ, map_sub, map_smul, show coordQ i0 (π vf1) = 1 from hvf1_f] at hnn
                linarith
              have hcg_ge : 1 ≤ (2 : ℝ) • (zQ cP - coordQ i0 cP) := by
                have hmem := hsym (π vg1) ⟨vg1, hvg1V.1, rfl⟩
                rcases hmem with ⟨x, hxK, hxπ⟩
                have hnn : 0 ≤ g x := sub_nonneg.mpr (hx_bounds_all i0 x hxK).2
                change 0 ≤ z_aff x - coordQ i0 (π x) at hnn
                rw [hz_eval, hxπ, map_sub, map_sub, map_smul, map_smul] at hnn
                have hvg1_eq : zQ (π vg1) - coordQ i0 (π vg1) = 1 := by rw [← hz_eval]; exact hvg1_g
                simp only [smul_eq_mul] at hnn ⊢
                linarith
              rcases h2cP with ⟨x, hxK, hxπ⟩
              have hzx_le : z_aff x ≤ H := by
                change (1 - b)⁻¹ * (1 - t x) ≤ (1 - b)⁻¹
                have := (Set.mem_Icc.mp (ht.le ⟨x, hxK, rfl⟩)).1; nlinarith [inv_pos.mpr h1b_pos]
              rw [hz_eval, hxπ, map_smul] at hzx_le
              simp only [smul_eq_mul] at hcf_ge hcg_ge hzx_le
              linarith
            -- At least one of {f = 0} or {g = 0} is PAIRED!
            have hex_paired_fg : IsFacet K {x ∈ K | f x = 1} ∨ IsFacet K {x ∈ K | g x = 1} := by
              by_contra hneither; push Not at hneither
              obtain ⟨af, bf, haf0, habf, hbf1, hvalsf, hvaf, hvbf⟩ := hfour_vals f hf_img hFf
              obtain ⟨ag, bg, hag0, habg, hbg1, hvalsg, hvag, hvbg⟩ := hfour_vals g hg_img hFg
              have hbf_lt : bf < 1 / 2 := by
                by_contra hge; push Not at hge
                exact absurd (half_width_gap_unpaired hPoly hd3 h4 hNoTri hIH f hf_img hFf hneither.1
                  haf0 habf hbf1 hvalsf hvaf hvbf hge) (by omega)
              have hbg_lt : bg < 1 / 2 := by
                by_contra hge; push Not at hge
                exact absurd (half_width_gap_unpaired hPoly hd3 h4 hNoTri hIH g hg_img hFg hneither.2
                  hag0 habg hbg1 hvalsg hvag hvbg hge) (by omega)
              -- Every vertex v of B has f v + g v = H > 1, so f v = 1 ∨ g v = 1 (i.e. f v = H - 1)!
              have hBexp : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
              have hBpoly : IsPolytope B := hBexp.isPolytope hPoly
              have hBf_vals : ∀ v, IsVertex B v → f v = H - 1 ∨ f v = 1 := fun v hvB => by
                have hvK : IsVertex K v := hBexp.isVertex_of_isVertex hvB
                have hsum : f v + g v = H := by
                  have : f v + g v = z_aff v := by change f v + (z_aff v - f v) = z_aff v; ring
                  rw [this]; change (1 - b)⁻¹ * (1 - t v) = (1 - b)⁻¹; rw [hvB.1.2]; simp
                rcases hvalsf v hvK with hf0 | hfa | hfb | hf1
                · exfalso; rcases hvalsg v hvK with hg0 | hga | hgb | hg1 <;> linarith
                · rcases hvalsg v hvK with hg0 | hga | hgb | hg1
                  · linarith
                  · linarith
                  · linarith
                  · exact Or.inl (by linarith)
                · rcases hvalsg v hvK with hg0 | hga | hgb | hg1
                  · linarith
                  · linarith
                  · linarith
                  · exact Or.inl (by linarith)
                · exact Or.inr hf1
              -- Both values H - 1 and 1 occur on V(B) (else f is constant on B ⇒ π '' B is a single point)!
              have hB_f_ncard : (f '' {v | IsVertex B v}).ncard = 2 := by
                have hnonconst : ∃ v₁, IsVertex B v₁ ∧ ∃ v₂, IsVertex B v₂ ∧ f v₁ ≠ f v₂ := by
                  by_contra hall; push Not at hall
                  have hBne' : (convexHull ℝ (Set.extremePoints ℝ B)).Nonempty := by
                    rw [← hBpoly.eq_convexHull_extremePoints]; exact hB.2.1
                  obtain ⟨v₀, hv₀B⟩ := convexHull_nonempty_iff.mp hBne'
                  have hconstB : ∀ x ∈ B, f x = f v₀ := fun x hxB => by
                    rw [hBpoly.eq_convexHull_extremePoints, convexHull_eq] at hxB
                    rcases hxB with ⟨ι, s, w, u, _, hw1, huV, rfl⟩
                    have hf : ∀ y : E, f y = f 0 + f.linear y := fun y => by
                      have := f.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
                    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, hf, map_sum]
                    have h1 : ∑ j ∈ s, f.linear (w j • u j) = ∑ j ∈ s, w j * f.linear (u j) :=
                      Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
                    rw [h1, show f 0 = (∑ j ∈ s, w j) * f 0 by rw [hw1, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
                    calc ∑ j ∈ s, (w j * f 0 + w j * f.linear (u j))
                        = ∑ j ∈ s, w j * f (u j) := Finset.sum_congr rfl fun j _ => by rw [hf (u j), mul_add]
                      _ = ∑ j ∈ s, w j * f v₀ := Finset.sum_congr rfl fun j hj => by rw [hall (u j) (huV j hj) v₀ hv₀B]
                      _ = f v₀ := by rw [← Finset.sum_mul, hw1, one_mul]
                  have hleW : vectorSpan ℝ B ≤ W := by
                    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
                    have hπ1 : π x₁ ∈ vectorSpan ℝ P := by have := vsub_mem_vectorSpan ℝ (⟨x₁, hB.1 hx₁, rfl⟩ : π x₁ ∈ P) h0P; simpa using this
                    have hπ2 : π x₂ ∈ vectorSpan ℝ P := by have := vsub_mem_vectorSpan ℝ (⟨x₂, hB.1 hx₂, rfl⟩ : π x₂ ∈ P) h0P; simpa using this
                    obtain ⟨⟨u₁, s₁⟩, h1⟩ := eP.surjective ⟨π x₁, hπ1⟩
                    obtain ⟨⟨u₂, s₂⟩, h2⟩ := eP.surjective ⟨π x₂, hπ2⟩
                    have hπ1_eq : π x₁ = eR.linear u₁ + s₁ • eR 0 := (congrArg Subtype.val h1).symm
                    have hπ2_eq : π x₂ = eR.linear u₂ + s₂ • eR 0 := (congrArg Subtype.val h2).symm
                    have hzlin0 : ∀ u : Fin q → ℝ, zQ (eR.linear u) = 0 := fun u =>
                      affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ (h : _ ∈ R) => h.2) _ (by
                        have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                          rw [vectorSpan_image_affineMap]
                        rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top))
                    have hs1 : s₁ = H := by
                      have := congrArg zQ hπ1_eq
                      rw [map_add, map_smul, hzlin0, zero_add, heR0_R.2, smul_eq_mul, mul_one, hzQ_comp, hx₁.2] at this
                      simpa [H] using this.symm
                    have hs2 : s₂ = H := by
                      have := congrArg zQ hπ2_eq
                      rw [map_add, map_smul, hzlin0, zero_add, heR0_R.2, smul_eq_mul, mul_one, hzQ_comp, hx₂.2] at this
                      simpa [H] using this.symm
                    have hu_eq : u₁ = u₂ := by
                      ext j; have hj : j = i0 := Fin.ext (by have := j.2; dsimp only [i0]; omega); rw [hj]
                      have hc1 : coordQ i0 (π x₁) = u₁ i0 := by rw [hπ1_eq, hcoordQ i0]
                      have hc2 : coordQ i0 (π x₂) = u₂ i0 := by rw [hπ2_eq, hcoordQ i0]
                      have hfx : f x₁ = f x₂ := (hconstB x₁ hx₁).trans (hconstB x₂ hx₂).symm
                      exact hc1.symm.trans (hfx.trans hc2)
                    have hπeq : π x₁ = π x₂ := by rw [hπ1_eq, hπ2_eq, hu_eq, hs1, hs2]
                    have : W.mkQ (x₁ - x₂) = 0 := by
                      rw [show x₁ - x₂ = (x₁ - p₀) - (x₂ - p₀) by abel, map_sub]; exact sub_eq_zero.mpr hπeq
                    exact (Submodule.Quotient.mk_eq_zero W).mp this
                  have hdim_le : affineDim B ≤ k := Submodule.finrank_mono hleW
                  have hBdim : affineDim B + 1 = affineDim K := hB.2.2.2.2
                  dsimp only [q, p, k] at hq_pos hdim_le hBdim ⊢; omega
                obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := hnonconst
                have hEq : f '' {v | IsVertex B v} = {H - 1, 1} := by
                  ext r; constructor
                  · rintro ⟨v, hv, rfl⟩; exact hBf_vals v hv
                  · rintro (rfl | rfl)
                    · rcases hBf_vals v₁ hv₁ with h1 | h1
                      · exact ⟨v₁, hv₁, h1⟩
                      · rcases hBf_vals v₂ hv₂ with h2 | h2
                        · exact ⟨v₂, hv₂, h2⟩
                        · exact absurd (h1.trans h2.symm) hne
                    · rcases hBf_vals v₁ hv₁ with h1 | h1
                      · rcases hBf_vals v₂ hv₂ with h2 | h2
                        · exact absurd (h1.trans h2.symm) hne
                        · exact ⟨v₂, hv₂, h2⟩
                      · exact ⟨v₁, hv₁, h1⟩
                rw [hEq, Set.ncard_pair (by linarith : H - 1 ≠ 1)]
              -- Apply theorem_1_2_proof to B and f: dim(B ∩ {f = 1}) ≥ p - 1 = k!
              have hthmB := (theorem_1_2_proof hBpoly hB.2.1 (hBexp.hasNoTriangularTwoFace hPoly hNoTri) f hB_f_ncard).2.1
              have hmaxBf : maxFace B f = {x ∈ B | f x = 1} := by
                have hex1 : ∃ v, IsVertex B v ∧ f v = 1 := by
                  by_contra hall; push Not at hall
                  have hsub : f '' {v | IsVertex B v} ⊆ {H - 1} := by
                    rintro _ ⟨v, hv, rfl⟩; exact (hBf_vals v hv).resolve_right (hall v hv)
                  have := Set.ncard_le_ncard hsub (Set.finite_singleton _); rw [Set.ncard_singleton, hB_f_ncard] at this; omega
                obtain ⟨v1, hv1, hfv1⟩ := hex1
                ext x; simp only [maxFace, Set.mem_setOf_eq]
                constructor
                · rintro ⟨hxB, hmax⟩; exact ⟨hxB, le_antisymm (hfg_le1 x (hB.1 hxB)).1 (by simpa [hfv1] using hmax v1 hv1.1)⟩
                · rintro ⟨hxB, hfx1⟩; exact ⟨hxB, fun y hy => hfx1.symm ▸ (hfg_le1 y (hB.1 hy)).1⟩
              rw [hmaxBf] at hthmB
              have hBdim : affineDim B = p := by have h := hB.2.2.2.2; change affineDim B + 1 = affineDim K at h; dsimp only [p]; omega
              have hBf_dim : k ≤ affineDim {x ∈ B | f x = 1} := by dsimp only [q, p, k] at hq_eq1 hBdim hthmB ⊢; omega
              -- Now {f = 1} contains {x ∈ B | f x = 1} (at t = 0) AND vf1 (at t = b > 0) ⇒ affineDim {f = 1} ≥ k + 1 = p!
              let F1 : Set E := {x ∈ K | f x = 1}
              have hBf_sub : {x ∈ B | f x = 1} ⊆ F1 := fun x hx => ⟨hB.1 hx.1, hx.2⟩
              have hvf1_F1 : vf1 ∈ F1 := ⟨hvf1V.1, hvf1_f⟩
              have hBf_ne : ({x ∈ B | f x = 1} : Set E).Nonempty := by
                have hex1 : ∃ v, IsVertex B v ∧ f v = 1 := by
                  by_contra hall; push Not at hall
                  have hsub : f '' {v | IsVertex B v} ⊆ {H - 1} := by
                    rintro _ ⟨v, hv, rfl⟩; exact (hBf_vals v hv).resolve_right (hall v hv)
                  have := Set.ncard_le_ncard hsub (Set.finite_singleton _); rw [Set.ncard_singleton, hB_f_ncard] at this; omega
                obtain ⟨v1, hv1, hfv1⟩ := hex1; exact ⟨v1, hv1.1, hfv1⟩
              obtain ⟨xBf, hxBf⟩ := hBf_ne
              have hstrict : vectorSpan ℝ {x ∈ B | f x = 1} < vectorSpan ℝ F1 := by
                refine lt_of_le_of_ne (vectorSpan_mono ℝ hBf_sub) fun hEq => ?_
                have hmem : vf1 - xBf ∈ vectorSpan ℝ {x ∈ B | f x = 1} := hEq ▸ vsub_mem_vectorSpan ℝ hvf1_F1 (hBf_sub hxBf)
                have h0 : t.linear (vf1 - xBf) = 0 :=
                  affineMap_linear_eq_zero_of_const_on (F := {x ∈ B | f x = 1}) (φ := t) (c := 0) (fun _ (h : _ ∈ {x ∈ B | f x = 1}) => h.1.2) _ hmem
                have h1 := t.linearMap_vsub vf1 xBf; simp only [vsub_eq_sub, hvf1b, hxBf.1.2] at h1; linarith
              have hF1_ge : p ≤ affineDim F1 := by
                have hlt : affineDim {x ∈ B | f x = 1} < affineDim F1 := Submodule.finrank_lt_finrank_of_lt hstrict
                dsimp only [q, p, k] at hq_eq1 hBf_dim hlt ⊢; omega
              have hF1_neK : F1 ≠ K := fun hEq => by
                have : p₀ ∈ F1 := hEq.symm ▸ hp₀K
                have : f p₀ = 0 := by change coordQ i0 (π p₀) = 0; simp [π]
                linarith [this, ‹p₀ ∈ F1›.2]
              have hF1_lt : affineDim F1 < affineDim K := by
                have hle : affineDim F1 ≤ affineDim K := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ (h : _ ∈ F1) => h.1)
                have hne : affineDim F1 ≠ affineDim K := fun hEq => by
                  have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ (h : _ ∈ F1) => h.1) hEq
                  have hvan := affineMap_linear_eq_zero_of_const_on (F := F1) (φ := f) (c := 1) (fun _ (h : _ ∈ F1) => h.2)
                  apply hF1_neK; apply Set.Subset.antisymm (fun _ (h : _ ∈ F1) => h.1); intro z hzK
                  have h1 := f.linearMap_vsub z vf1; simp only [vsub_eq_sub, hvf1_f] at h1
                  have h0 : f.linear (z - vf1) = 0 := hvan _ (hvec.symm ▸ vsub_mem_vectorSpan ℝ hzK hvf1V.1)
                  exact ⟨hzK, by linarith⟩
                omega
              exact hneither.1 ⟨fun _ h => h.1, ⟨vf1, hvf1_F1⟩, hF1_neK,
                ⟨AffineMap.const ℝ E 1 - f, fun x hx => sub_nonneg.mpr (hfg_le1 x hx).1,
                  by ext x; change (x ∈ K ∧ f x = 1) ↔ (x ∈ K ∧ 1 - f x = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩,
                by change affineDim F1 + 1 = affineDim K; dsimp only [p] at hF1_ge; omega⟩
            -- WLOG F₀ = {f_sel = 0} and F₁ = {f_sel = 1} are opposite parallelotope facets, and g_sel = z_aff - f_sel!
            have hfinish_paired : ∀ (fS gS : E →ᵃ[ℝ] ℝ) (vfS : E),
                fS '' K = Set.Icc (0 : ℝ) 1 → gS '' K = Set.Icc (0 : ℝ) 1 →
                (∀ x, fS x + gS x = z_aff x) →
                (∀ x ∈ C, fS x = 0 ∧ gS x = 0) →
                (∀ x ∈ K, fS x = 1 → gS x = 0 → f x = f vfS) →
                IsFacet K {x ∈ K | fS x = 0} → IsFacet K {x ∈ K | fS x = 1} →
                IsFacet K {x ∈ K | gS x = 0} →
                IsVertex K vfS → t vfS = b → fS vfS = 1 → gS vfS = 0 →
                False := by
              intro fS gS vfS hfS_img hgS_img hsum_fg hfgC0 hXf_const hF0 hF1 hGg hvfS_V hvfS_b hvfS_f hvfS_g
              let F0 : Set E := {x ∈ K | fS x = 0}
              let F1 : Set E := {x ∈ K | fS x = 1}
              let Gg : Set E := {x ∈ K | gS x = 0}
              let X : Set E := {x ∈ K | fS x = 1 ∧ gS x = 0}
              obtain ⟨hF0_par, hF1_par⟩ := hpaired_par fS hfS_img hF0 hF1
              obtain ⟨aS, bS, haS0, habS, hbS1, hvalsS, _, _⟩ := hfour_vals fS hfS_img hF0
              -- On Gg = {gS = 0}, z_aff = fS takes ONLY values {0, 1} on V(Gg), so X = maxFace Gg z_aff has affineDim X = k and vectorSpan X = W!
              have hGg_exp : IsExposedFace K Gg := ⟨hGg.1, hGg.2.1, hGg.2.2.2.1⟩
              have hGg_poly : IsPolytope Gg := hGg_exp.isPolytope hPoly
              have hGg_z_vals : ∀ v, IsVertex Gg v → z_aff v = 0 ∨ z_aff v = 1 := fun v hvG => by
                have hvK : IsVertex K v := hGg_exp.isVertex_of_isVertex hvG
                have hz_le1 : z_aff v ≤ 1 := by
                  have h1 := hsum_fg v; rw [hvG.1.2, add_zero] at h1
                  rw [← h1]; exact (Set.mem_Icc.mp (hfS_img.le ⟨v, hvK.1, rfl⟩)).2
                rcases hvals v hvK with h0 | ha' | hb' | h1
                · exfalso; have : z_aff v = H := by change (1 - b)⁻¹ * (1 - t v) = (1 - b)⁻¹; rw [h0]; simp
                  linarith
                · exfalso
                  have hgt1 : 1 < z_aff v := by
                    change 1 < (1 - b)⁻¹ * (1 - t v); rw [ha']; exact (lt_inv_mul_iff₀ h1b_pos).mpr (by linarith)
                  linarith
                · exact Or.inr (by change (1 - b)⁻¹ * (1 - t v) = 1; rw [hb']; exact inv_mul_cancel₀ (ne_of_gt h1b_pos))
                · exact Or.inl (by change (1 - b)⁻¹ * (1 - t v) = 0; rw [h1]; simp)
              have hGg_z_ncard : (z_aff '' {v | IsVertex Gg v}).ncard = 2 := by
                have hEq : z_aff '' {v | IsVertex Gg v} = {0, 1} := by
                  ext r; constructor
                  · rintro ⟨v, hv, rfl⟩; exact hGg_z_vals v hv
                  · rintro (rfl | rfl)
                    · have hCexp0 : IsExposedFace K C := ⟨fun _ h => h.1, ⟨p₀, hp₀K, hp₀t⟩, AffineMap.const ℝ E 1 - t,
                        fun x hx => sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hx, rfl⟩)).2,
                        by ext x; change (x ∈ K ∧ t x = 1) ↔ (x ∈ K ∧ 1 - t x = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩
                      have hCpoly := hCexp0.isPolytope hPoly
                      have hCne' : (convexHull ℝ (Set.extremePoints ℝ C)).Nonempty := by
                        rw [← hCpoly.eq_convexHull_extremePoints]; exact ⟨p₀, hp₀K, hp₀t⟩
                      obtain ⟨v, hvC⟩ := convexHull_nonempty_iff.mp hCne'
                      have hvK : IsVertex K v := hCexp0.isVertex_of_isVertex hvC
                      refine ⟨v, ⟨⟨hvK.1, (hfgC0 v hvC.1).2⟩, fun _ h1 _ h2 hseg => hvK.2 h1.1 h2.1 hseg⟩, ?_⟩
                      change (1 - b)⁻¹ * (1 - t v) = 0; rw [hvC.1.2]; simp
                    · refine ⟨vfS, ⟨⟨hvfS_V.1, hvfS_g⟩, fun _ h1 _ h2 hseg => hvfS_V.2 h1.1 h2.1 hseg⟩, ?_⟩
                      change (1 - b)⁻¹ * (1 - t vfS) = 1; rw [hvfS_b]; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)
                rw [hEq, Set.ncard_pair (by norm_num)]
              have hmaxGg : maxFace Gg z_aff = X := by
                ext x; simp only [maxFace, Gg, X, Set.mem_setOf_eq]
                constructor
                · rintro ⟨⟨hxK, hxg0⟩, hmax⟩
                  have hge := hmax vfS ⟨hvfS_V.1, hvfS_g⟩
                  have hzv : z_aff vfS = 1 := by rw [← hsum_fg, hvfS_f, hvfS_g, add_zero]
                  have hfx_le : fS x ≤ 1 := (Set.mem_Icc.mp (hfS_img.le ⟨x, hxK, rfl⟩)).2
                  have hfx_eq : z_aff x = fS x := by rw [← hsum_fg, hxg0, add_zero]
                  exact ⟨hxK, le_antisymm hfx_le (by linarith), hxg0⟩
                · rintro ⟨hxK, hxf1, hxg0⟩
                  refine ⟨⟨hxK, hxg0⟩, fun y ⟨hyK, hyg0⟩ => ?_⟩
                  have h1 : z_aff y = fS y := by rw [← hsum_fg, hyg0, add_zero]
                  have h2 : z_aff x = 1 := by rw [← hsum_fg, hxf1, hxg0, add_zero]
                  rw [h1, h2]; exact (Set.mem_Icc.mp (hfS_img.le ⟨y, hyK, rfl⟩)).2
              have hthmGg := (theorem_1_2_proof hGg_poly hGg.2.1 (hGg_exp.hasNoTriangularTwoFace hPoly hNoTri) z_aff hGg_z_ncard).2.1
              rw [hmaxGg] at hthmGg
              have hX_vec_le : vectorSpan ℝ X ≤ W := by
                have hX_π : ∀ x ∈ X, π x = π vfS := fun x hx => by
                  have h1 : π x ∈ vectorSpan ℝ P := by have := vsub_mem_vectorSpan ℝ (⟨x, hx.1, rfl⟩ : π x ∈ P) h0P; simpa using this
                  have h2 : π vfS ∈ vectorSpan ℝ P := by have := vsub_mem_vectorSpan ℝ (⟨vfS, hvfS_V.1, rfl⟩ : π vfS ∈ P) h0P; simpa using this
                  obtain ⟨⟨u₁, s₁⟩, hu1⟩ := eP.surjective ⟨π x, h1⟩
                  obtain ⟨⟨u₂, s₂⟩, hu2⟩ := eP.surjective ⟨π vfS, h2⟩
                  have hπ1_eq : π x = eR.linear u₁ + s₁ • eR 0 := (congrArg Subtype.val hu1).symm
                  have hπ2_eq : π vfS = eR.linear u₂ + s₂ • eR 0 := (congrArg Subtype.val hu2).symm
                  have hz1 : zQ (π x) = 1 := by rw [← hz_eval, ← hsum_fg, hx.2.1, hx.2.2, add_zero]
                  have hz2 : zQ (π vfS) = 1 := by rw [← hz_eval, ← hsum_fg, hvfS_f, hvfS_g, add_zero]
                  have hzlin0 : ∀ u : Fin q → ℝ, zQ (eR.linear u) = 0 := fun u =>
                    affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ (h : _ ∈ R) => h.2) _ (by
                      have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                        rw [vectorSpan_image_affineMap]
                      rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top))
                  have hs1 : s₁ = 1 := by
                    have := congrArg zQ hπ1_eq
                    rw [map_add, map_smul, hzlin0, zero_add, heR0_R.2, smul_eq_mul, mul_one, hz1] at this; exact this.symm
                  have hs2 : s₂ = 1 := by
                    have := congrArg zQ hπ2_eq
                    rw [map_add, map_smul, hzlin0, zero_add, heR0_R.2, smul_eq_mul, mul_one, hz2] at this; exact this.symm
                  have hff : f x = f vfS := hXf_const x hx.1 hx.2.1 hx.2.2
                  have hu_eq : u₁ = u₂ := by
                    ext j; have hj : j = i0 := Fin.ext (by have := j.2; dsimp only [i0]; omega); rw [hj]
                    have hc1 : coordQ i0 (π x) = u₁ i0 := by rw [hπ1_eq, hcoordQ i0]
                    have hc2 : coordQ i0 (π vfS) = u₂ i0 := by rw [hπ2_eq, hcoordQ i0]
                    exact hc1.symm.trans (hff.trans hc2)
                  rw [hπ1_eq, hπ2_eq, hu_eq, hs1, hs2]
                rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
                have : W.mkQ (x₁ - x₂) = 0 := by
                  rw [show x₁ - x₂ = (x₁ - p₀) - (x₂ - p₀) by abel, map_sub]; exact sub_eq_zero.mpr ((hX_π x₁ hx₁).trans (hX_π x₂ hx₂).symm)
                exact (Submodule.Quotient.mk_eq_zero W).mp this
              have hX_dim : affineDim X = k := by
                have hle : affineDim X ≤ k := Submodule.finrank_mono hX_vec_le
                have hGdim : affineDim Gg = p := by have h := hGg.2.2.2.2; change affineDim Gg + 1 = affineDim K at h; dsimp only [p]; omega
                dsimp only [q, p, k] at hq_eq1 hGdim hthmGg hle ⊢; omega
              have hX_vec : vectorSpan ℝ X = W := Submodule.eq_of_le_of_finrank_eq hX_vec_le hX_dim
              -- Now C is a facet of F0 and X is a facet of F1!
              have hF0_dim_eq : affineDim F0 = p := by have h := hF0.2.2.2.2; change affineDim F0 + 1 = affineDim K at h; dsimp only [p]; omega
              have hF1_dim_eq : affineDim F1 = p := by have h := hF1.2.2.2.2; change affineDim F1 + 1 = affineDim K at h; dsimp only [p]; omega
              have hC_facet_F0 : IsFacet F0 C := ⟨fun x hx => ⟨hx.1, (hfgC0 x hx).1⟩, ⟨p₀, hp₀K, hp₀t⟩,
                fun hEq => by
                  have h0 : affineDim F0 = p := hF0_dim_eq; rw [← hEq] at h0; dsimp only [q, p, k] at hq_eq1 h0; omega,
                ⟨z_aff, fun x hx => by rw [← hsum_fg, hx.2, zero_add]; exact (Set.mem_Icc.mp (hgS_img.le ⟨x, hx.1, rfl⟩)).1,
                  by ext x; simp only [C, F0, Set.mem_setOf_eq]; constructor
                     · rintro ⟨hxK, hxt1⟩; exact ⟨⟨hxK, (hfgC0 x ⟨hxK, hxt1⟩).1⟩, by change (1 - b)⁻¹ * (1 - t x) = 0; rw [hxt1]; simp⟩
                     · rintro ⟨⟨hxK, _⟩, hz0⟩
                       have : 1 - t x = 0 := (mul_eq_zero.mp hz0).resolve_left (inv_ne_zero (ne_of_gt h1b_pos))
                       exact ⟨hxK, by linarith⟩⟩,
                by dsimp only [q, p, k] at hq_eq1 hF0_dim_eq ⊢; omega⟩
              have hX_facet_F1 : IsFacet F1 X := ⟨fun x hx => ⟨hx.1, hx.2.1⟩, ⟨vfS, hvfS_V.1, hvfS_f, hvfS_g⟩,
                fun hEq => by
                  have h0 : affineDim F1 = p := hF1_dim_eq; rw [← hEq] at h0; dsimp only [q, p, k] at hq_eq1 h0 hX_dim; omega,
                ⟨gS, fun x hx => (Set.mem_Icc.mp (hgS_img.le ⟨x, hx.1, rfl⟩)).1,
                  by ext x; simp only [X, F1, Set.mem_setOf_eq]; tauto⟩,
                by dsimp only [q, p, k] at hq_eq1 hF1_dim_eq hX_dim ⊢; omega⟩
              obtain ⟨hC_par_fn, w₀, hw₀_mem, hw₀_verts⟩ := parallelotope_facet_is_parallelotope_and_translate hF0_par hC_facet_F0
              obtain ⟨hX_par_fn, w₁, hw₁_mem, hw₁_verts⟩ := parallelotope_facet_is_parallelotope_and_translate hF1_par hX_facet_F1
              -- Obtain V_W ⊆ W of cardinality ≤ 2^k illuminating BOTH C and X (via theorem_1_10_proof if k ≥ 1, or {0} if k = 0)!
              have hVW_ex : ∃ V_W : Finset E, V_W.card ≤ 2 ^ k ∧ (∀ v ∈ V_W, v ∈ W) ∧
                  ((1 ≤ k ∧ Illuminates C (V_W : Set E) ∧ Illuminates X (V_W : Set E)) ∨ (k = 0 ∧ (0 : E) ∈ V_W)) := by
                by_cases hk0 : k = 0
                · exact ⟨{0}, by simp [hk0], fun v hv => by rw [Finset.mem_singleton.mp hv]; exact W.zero_mem,
                    Or.inr ⟨hk0, Finset.mem_singleton_self 0⟩⟩
                · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
                  have hF0_dim2 : 2 ≤ affineDim F0 := by dsimp only [q, p, k] at hq_eq1 hF0_dim_eq ⊢; omega
                  have hF1_dim2 : 2 ≤ affineDim F1 := by dsimp only [q, p, k] at hq_eq1 hF1_dim_eq ⊢; omega
                  have hCpar : IsParallelotope C := hC_par_fn hF0_dim2
                  have hXpar : IsParallelotope X := hX_par_fn hF1_dim2
                  -- Transport C (shifted by p₀) and X (shifted by vfS) into Fin k → ℝ via a basis of W!
                  let BW : Module.Basis (Fin k) ℝ W := Module.finBasisOfFinrankEq ℝ W rfl
                  let T_C : (Fin k → ℝ) →ᵃ[ℝ] E :=
                    { toFun := fun u => p₀ + (BW.equivFun.symm u).1
                      linear := W.subtype.comp BW.equivFun.symm.toLinearMap
                      map_vadd' := fun u v => by simp [map_add]; abel }
                  let T_X : (Fin k → ℝ) →ᵃ[ℝ] E :=
                    { toFun := fun u => vfS + (BW.equivFun.symm u).1
                      linear := W.subtype.comp BW.equivFun.symm.toLinearMap
                      map_vadd' := fun u v => by simp [map_add]; abel }
                  have hTC_inj : Function.Injective T_C := fun u₁ u₂ h =>
                    BW.equivFun.symm.injective (Subtype.ext (add_left_cancel h))
                  have hTX_inj : Function.Injective T_X := fun u₁ u₂ h =>
                    BW.equivFun.symm.injective (Subtype.ext (add_left_cancel h))
                  let K₁ : Set (Fin k → ℝ) := T_C ⁻¹' C
                  let K₂ : Set (Fin k → ℝ) := T_X ⁻¹' X
                  have hK₁_img : T_C '' K₁ = C := Set.image_preimage_eq_iff.mpr fun x hx =>
                    ⟨BW.equivFun ⟨x - p₀, vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩⟩, by
                      change p₀ + (BW.equivFun.symm (BW.equivFun ⟨x - p₀, _⟩)).1 = x
                      rw [LinearEquiv.symm_apply_apply]; exact add_sub_cancel _ _⟩
                  have hK₂_img : T_X '' K₂ = X := Set.image_preimage_eq_iff.mpr fun x hx =>
                    ⟨BW.equivFun ⟨x - vfS, hX_vec ▸ vsub_mem_vectorSpan ℝ hx ⟨hvfS_V.1, hvfS_f, hvfS_g⟩⟩, by
                      change vfS + (BW.equivFun.symm (BW.equivFun ⟨x - vfS, _⟩)).1 = x
                      rw [LinearEquiv.symm_apply_apply]; exact add_sub_cancel _ _⟩
                  have hK₁_dim : affineDim K₁ = k := by
                    have := affineDim_image_of_injOn T_C hTC_inj.injOn (K := K₁); rw [hK₁_img] at this; exact this.symm
                  have hK₂_dim : affineDim K₂ = k := by
                    have := affineDim_image_of_injOn T_X hTX_inj.injOn (K := K₂); rw [hK₂_img, hX_dim] at this; exact this.symm
                  have hpre_par : ∀ (A : Set E) (q₀ : E) (hq₀ : q₀ ∈ A) (hAvec : vectorSpan ℝ A = W)
                      (hApar : IsParallelotope A),
                      let TA : (Fin k → ℝ) →ᵃ[ℝ] E :=
                        { toFun := fun u => q₀ + (BW.equivFun.symm u).1
                          linear := W.subtype.comp BW.equivFun.symm.toLinearMap
                          map_vadd' := fun u v => by simp [map_add]; abel }
                      IsParallelotope (TA ⁻¹' A) := by
                    intro A q₀ hq₀ hAvec hApar TA
                    have hTA_inj : Function.Injective TA := fun u₁ u₂ h =>
                      BW.equivFun.symm.injective (Subtype.ext (add_left_cancel h))
                    have hTA_img : TA '' (TA ⁻¹' A) = A := Set.image_preimage_eq_iff.mpr fun x hx =>
                      ⟨BW.equivFun ⟨x - q₀, hAvec ▸ vsub_mem_vectorSpan ℝ hx hq₀⟩, by
                        change q₀ + (BW.equivFun.symm (BW.equivFun ⟨x - q₀, _⟩)).1 = x
                        rw [LinearEquiv.symm_apply_apply]; exact add_sub_cancel _ _⟩
                    have hAdim : affineDim A = k := by rw [affineDim, hAvec]; exact Module.finrank_eq_card_basis BW |>.trans (Fintype.card_fin k)
                    have hpre_dim : affineDim (TA ⁻¹' A) = k := by
                      have := affineDim_image_of_injOn TA hTA_inj.injOn (K := TA ⁻¹' A); rw [hTA_img, hAdim] at this; exact this.symm
                    rcases hApar with ⟨eA, heA_inj, heA_img⟩
                    have heA0_A : eA 0 ∈ A := heA_img.le ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
                    have heA_lin_W : ∀ v : Fin (affineDim A) → ℝ, eA.linear v ∈ W := fun v => by
                      have hmap : vectorSpan ℝ (eA '' unitCube (affineDim A)) =
                          Submodule.map eA.linear (vectorSpan ℝ (unitCube (affineDim A))) := by
                        rw [vectorSpan_image_affineMap]
                      have h1 : eA.linear v ∈ vectorSpan ℝ (eA '' unitCube (affineDim A)) := by
                        rw [hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube (affineDim A) ▸ Submodule.mem_top)
                      rw [heA_img, hAvec] at h1; exact h1
                    let castA : (Fin (affineDim (TA ⁻¹' A)) → ℝ) ≃ₗ[ℝ] (Fin (affineDim A) → ℝ) :=
                      LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hpre_dim, hAdim])).symm
                    let linA : (Fin (affineDim (TA ⁻¹' A)) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
                      { toFun := fun v => BW.equivFun ⟨eA.linear (castA v), heA_lin_W (castA v)⟩
                        map_add' := fun v₁ v₂ => by rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add]
                        map_smul' := fun r v => by rw [← map_smul]; congr 1; apply Subtype.ext; simp [map_smul] }
                    let ePre : (Fin (affineDim (TA ⁻¹' A)) → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
                      linA.toAffineMap + AffineMap.const ℝ _ (BW.equivFun ⟨eA 0 - q₀, hAvec ▸ vsub_mem_vectorSpan ℝ heA0_A hq₀⟩)
                    have hTA_ePre : ∀ v, TA (ePre v) = eA (castA v) := fun v => by
                      change q₀ + (BW.equivFun.symm (BW.equivFun ⟨eA.linear (castA v), _⟩ + BW.equivFun ⟨eA 0 - q₀, _⟩)).1 = eA (castA v)
                      rw [← map_add, LinearEquiv.symm_apply_apply]
                      change q₀ + (eA.linear (castA v) + (eA 0 - q₀)) = eA (castA v)
                      have h1 := eA.map_vadd 0 (castA v); simp only [vadd_eq_add, add_zero] at h1
                      rw [h1]; abel
                    refine ⟨ePre, fun v₁ v₂ h => castA.injective (heA_inj (by rw [← hTA_ePre, ← hTA_ePre, h])), ?_⟩
                    apply Set.image_injective.mpr hTA_inj
                    have hcube_eq : castA '' unitCube (affineDim (TA ⁻¹' A)) = unitCube (affineDim A) := by
                      ext u; constructor
                      · rintro ⟨x, hx, rfl⟩ i; exact hx _
                      · intro hu; refine ⟨castA.symm u, fun i => hu _, castA.apply_symm_apply u⟩
                    rw [hTA_img, ← Set.image_comp, show TA ∘ ePre = eA ∘ castA from funext hTA_ePre, Set.image_comp, hcube_eq, heA_img]
                  have hK₁_par : IsParallelotope K₁ := hpre_par C p₀ ⟨hp₀K, hp₀t⟩ rfl hCpar
                  have hK₂_par : IsParallelotope K₂ := hpre_par X vfS ⟨hvfS_V.1, hvfS_f, hvfS_g⟩ hX_vec hXpar
                  obtain ⟨V0, hV0_card, _, hV0_1, hV0_2⟩ := (theorem_1_10_proof hk1).2 K₁ K₂ hK₁_par hK₁_dim hK₂_par hK₂_dim
                  refine ⟨V0.image fun u => (BW.equivFun.symm u).1, le_trans Finset.card_image_le (le_of_eq hV0_card),
                    fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact (BW.equivFun.symm u).2,
                    Or.inl ⟨hk1, ?_, ?_⟩⟩
                  · intro x hx
                    rw [← hK₁_img, intrinsicFrontier_image_of_injOn T_C hTC_inj.injOn] at hx
                    rcases hx with ⟨u, hu, rfl⟩
                    obtain ⟨d0, hd0, hd0_ill⟩ := hV0_1 u hu
                    refine ⟨(BW.equivFun.symm d0).1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d0, Finset.mem_coe.mp hd0, rfl⟩), ?_⟩
                    have hfwd := illuminatesBy_image_of_injOn_forward T_C hTC_inj.injOn hd0_ill
                    rw [hK₁_img] at hfwd; exact hfwd
                  · intro x hx
                    rw [← hK₂_img, intrinsicFrontier_image_of_injOn T_X hTX_inj.injOn] at hx
                    rcases hx with ⟨u, hu, rfl⟩
                    obtain ⟨d0, hd0, hd0_ill⟩ := hV0_2 u hu
                    refine ⟨(BW.equivFun.symm d0).1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d0, Finset.mem_coe.mp hd0, rfl⟩), ?_⟩
                    have hfwd := illuminatesBy_image_of_injOn_forward T_X hTX_inj.injOn hd0_ill
                    rw [hK₂_img] at hfwd; exact hfwd
              obtain ⟨V_W, hVW_card, hVW_W, hVW_ill⟩ := hVW_ex
              -- Take ≤ 3 lights illuminating the non-parallelogram 2D polytope P via lemma_2_1!
              have hP_dim2 : affineDim P = 2 := by
                have hPd : affineDim P = q + 1 := hP_dim
                omega
              have hP_le3 : illuminationNumber P ≤ 3 := lemma_2_1 hP_poly hP_dim2 hP_notPar
              have hPbody := hP_poly.isConvexBody ⟨0, h0P⟩
              obtain ⟨WP0, hWP0_card, hWP0_ill⟩ := exists_finset_illuminates_of_illuminationNumber hPbody (by omega)
              let WP := WP0.filter fun w => w ∈ vectorSpan ℝ P
              have hWP_card : WP.card ≤ 3 := le_trans (Finset.card_filter_le _ _) (le_trans (le_of_eq hWP0_card) hP_le3)
              have hWP_ill : ∀ q_pt ∈ P, ∃ w ∈ WP, IlluminatesBy P w q_pt := fun q_pt hqP => by
                by_cases hq_int : q_pt ∈ intrinsicInterior ℝ P
                · obtain ⟨x, hx⟩ := hPbody.intrinsicFrontier_nonempty (by omega)
                  obtain ⟨w, hw, ⟨s, hs, hmem⟩⟩ := hWP0_ill x hx
                  have hxP : x ∈ P := (intrinsicFrontier_eq_sdiff hPbody.isClosed ▸ hx).1
                  have hwP : w ∈ vectorSpan ℝ P := by
                    have hsw : s • w ∈ vectorSpan ℝ P := by
                      have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem) hxP; simpa [vsub_eq_sub] using this
                    have := (vectorSpan ℝ P).smul_mem s⁻¹ hsw; rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at this
                  obtain ⟨δ, hδ, hδm⟩ := fl_exists_pos_add_smul_int hPbody.1 hq_int hwP
                  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw, hwP⟩, δ, hδ, hδm δ hδ le_rfl⟩
                · have hq_fr : q_pt ∈ intrinsicFrontier ℝ P := (intrinsicFrontier_eq_sdiff hPbody.isClosed).symm ▸ ⟨hqP, hq_int⟩
                  obtain ⟨w, hw, ⟨s, hs, hmem⟩⟩ := hWP0_ill q_pt hq_fr
                  have hwP : w ∈ vectorSpan ℝ P := by
                    have hsw : s • w ∈ vectorSpan ℝ P := by
                      have := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmem) hqP; simpa [vsub_eq_sub] using this
                    have := (vectorSpan ℝ P).smul_mem s⁻¹ hsw; rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at this
                  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw, hwP⟩, ⟨s, hs, hmem⟩⟩
              -- Lift WP to W_Q ⊆ vectorSpan ℝ K!
              have hlift_ex : ∀ w ∈ WP, ∃ u ∈ vectorSpan ℝ K, W.mkQ u = w := fun w hw => by
                have hwP := (Finset.mem_filter.mp hw).2; rw [hvecP] at hwP
                rcases Submodule.mem_map.mp hwP with ⟨u, huK, huEq⟩; exact ⟨u, huK, huEq⟩
              choose liftOf hliftK hliftQ using hlift_ex
              let W_Q : Finset E := WP.attach.image fun w => liftOf w.1 w.2
              have hWQ_card : W_Q.card ≤ 3 := le_trans Finset.card_image_le (by simpa using hWP_card)
              have hWQ_K : ∀ u ∈ W_Q, u ∈ vectorSpan ℝ K := fun u hu => by
                rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩; exact hliftK w.1 w.2
              -- Partition V into YC := {v ∈ V | fS v = 0 ∨ fS v = aS} and YX := {v ∈ V | fS v = bS ∨ fS v = 1}!
              let YC : Finset E := V.filter fun v => fS v = 0 ∨ fS v = aS
              let YX : Finset E := V.filter fun v => fS v = bS ∨ fS v = 1
              -- Every y ∈ YC transfers maximizing functionals to C, and every y ∈ YX transfers to X!
              have hYC_trans : ∀ y ∈ YC, ∃ u ∈ C, ∀ φ : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, φ z ≤ φ y) → ∀ z ∈ C, φ z ≤ φ u := by
                intro y hy
                have hyV : IsVertex K y := show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1
                have hF0_vert_to_C : ∀ v, IsVertex F0 v → ∃ u ∈ C, ∀ φ : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, φ z ≤ φ v) → ∀ z ∈ C, φ z ≤ φ u := fun v hvF0 => by
                  rcases hw₀_verts v hvF0 with hvC | ⟨u, huC, rfl⟩
                  · exact ⟨v, hvC, fun φ hφ z hz => hφ z hz.1⟩
                  · refine ⟨u, huC, fun φ hφ z hz => ?_⟩
                    have h1 := hφ (z + w₀) (hF0.1 (hw₀_mem z hz))
                    have h2 := φ.linearMap_vsub (z + w₀) (u + w₀)
                    have h3 := φ.linearMap_vsub z u
                    simp only [vsub_eq_sub, add_sub_add_right_eq_sub] at h2 h3
                    linarith
                rcases (Finset.mem_filter.mp hy).2 with h0 | ha'
                · exact hF0_vert_to_C y ⟨⟨hyV.1, h0⟩, fun _ h1 _ h2 hseg => hyV.2 h1.1 h2.1 hseg⟩
                · have hminF0 : minFace K fS = F0 := by
                    ext x; simp only [minFace, F0, Set.mem_setOf_eq]
                    constructor
                    · rintro ⟨hxK, hmin⟩; exact ⟨hxK, le_antisymm (by simpa [hfgC0 p₀ ⟨hp₀K, hp₀t⟩] using hmin p₀ hp₀K) (Set.mem_Icc.mp (hfS_img.le ⟨x, hxK, rfl⟩)).1⟩
                    · rintro ⟨hxK, hx0⟩; exact ⟨hxK, fun z hz => hx0.symm ▸ (Set.mem_Icc.mp (hfS_img.le ⟨z, hz, rfl⟩)).1⟩
                  obtain ⟨v, hvF0, hv_tr, _⟩ := first_layer_transfer_of_no_triangle hPoly (by omega) hNoTri fS
                    (fun z hz => (Set.mem_Icc.mp (hfS_img.le ⟨z, hz, rfl⟩)).1) (fun z hz => (hminF0 ▸ hz).2)
                    (hminF0.symm ▸ hF0) hyV (by linarith) ⟨vfS, hvfS_V.1, by linarith⟩
                    (fun w hw hfw => by rcases hvalsS w hw with h | h | h | h <;> rw [h] at hfw ⊢ <;> linarith)
                  rw [hminF0] at hvF0 hv_tr
                  obtain ⟨u, huC, hu_tr⟩ := hF0_vert_to_C v hvF0
                  -- Wait: hu_tr expects `∀ z ∈ K, φ z ≤ φ v`, whereas hv_tr gives `∀ z ∈ F0, φ z ≤ φ v`!
                  -- Check: for `v = u + w₀` and `z ∈ C`, `z + w₀ ∈ F0` (NOT just `K`)!! So `∀ z ∈ F0, φ z ≤ φ v` IS ENOUGH!
                  rcases hw₀_verts v hvF0 with hvC | ⟨u', hu'C, rfl⟩
                  · exact ⟨v, hvC, fun φ hφ z hz => hv_tr φ hφ z ⟨hz.1, (hfgC0 z hz).1⟩⟩
                  · refine ⟨u', hu'C, fun φ hφ z hz => ?_⟩
                    have h1 := hv_tr φ hφ (z + w₀) (hw₀_mem z hz)
                    have h2 := φ.linearMap_vsub (z + w₀) (u' + w₀)
                    have h3 := φ.linearMap_vsub z u'
                    simp only [vsub_eq_sub, add_sub_add_right_eq_sub] at h2 h3
                    linarith
              have hYX_trans : ∀ y ∈ YX, ∃ u ∈ X, ∀ φ : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, φ z ≤ φ y) → ∀ z ∈ X, φ z ≤ φ u := by
                intro y hy
                have hyV : IsVertex K y := show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1
                rcases (Finset.mem_filter.mp hy).2 with hb' | h1
                · let s' : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - fS
                  have hminF1 : minFace K s' = F1 := by
                    ext x; simp only [minFace, F1, Set.mem_setOf_eq, s', AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply]
                    constructor
                    · rintro ⟨hxK, hmin⟩
                      have hle := hmin vfS hvfS_V.1; rw [hvfS_f] at hle
                      exact ⟨hxK, le_antisymm (Set.mem_Icc.mp (hfS_img.le ⟨x, hxK, rfl⟩)).2 (by linarith)⟩
                    · rintro ⟨hxK, hx1⟩; exact ⟨hxK, fun z hz => by rw [hx1]; linarith [(Set.mem_Icc.mp (hfS_img.le ⟨z, hz, rfl⟩)).2]⟩
                  obtain ⟨v, hvF1, hv_tr, _⟩ := first_layer_transfer_of_no_triangle hPoly (by omega) hNoTri s'
                    (fun z hz => sub_nonneg.mpr (Set.mem_Icc.mp (hfS_img.le ⟨z, hz, rfl⟩)).2)
                    (fun z hz => by have hzF : z ∈ F1 := hminF1 ▸ hz; change 1 - fS z = 0; rw [hzF.2, sub_self])
                    (hminF1.symm ▸ hF1) hyV (by change 0 < 1 - fS y; linarith)
                    ⟨p₀, hp₀K, by change 1 - fS y < 1 - fS p₀; rw [(hfgC0 p₀ ⟨hp₀K, hp₀t⟩).1]; linarith⟩
                    (fun w hw hsw => by
                      change 0 < 1 - fS w at hsw; change 1 - fS y ≤ 1 - fS w
                      rcases hvalsS w hw with h | h | h | h <;> rw [h] at hsw ⊢ <;> linarith)
                  rw [hminF1] at hvF1 hv_tr
                  rcases hw₁_verts v hvF1 with hvX | ⟨u', hu'X, rfl⟩
                  · exact ⟨v, hvX, fun φ hφ z hz => hv_tr φ hφ z ⟨hz.1, hz.2.1⟩⟩
                  · refine ⟨u', hu'X, fun φ hφ z hz => ?_⟩
                    have h1' := hv_tr φ hφ (z + w₁) (hw₁_mem z hz)
                    have h2 := φ.linearMap_vsub (z + w₁) (u' + w₁)
                    have h3 := φ.linearMap_vsub z u'
                    simp only [vsub_eq_sub, add_sub_add_right_eq_sub] at h2 h3
                    linarith
                · have hvF1 : IsVertex F1 y := ⟨⟨hyV.1, h1⟩, fun _ h2 _ h3 hseg => hyV.2 h2.1 h3.1 hseg⟩
                  rcases hw₁_verts y hvF1 with hyX | ⟨u', hu'X, rfl⟩
                  · exact ⟨y, hyX, fun φ hφ z hz => hφ z hz.1⟩
                  · refine ⟨u', hu'X, fun φ hφ z hz => ?_⟩
                    have h1' := hφ (z + w₁) (hF1.1 (hw₁_mem z hz))
                    have h2 := φ.linearMap_vsub (z + w₁) (u' + w₁)
                    have h3 := φ.linearMap_vsub z u'
                    simp only [vsub_eq_sub, add_sub_add_right_eq_sub] at h2 h3
                    linarith
              -- Apply lift_quotient_lights to YC (with C) and to YX (with X, shifting quotient origin to vfS)!
              have hCexp' : IsExposedFace K C := ⟨fun _ h => h.1, ⟨p₀, hp₀K, hp₀t⟩, AffineMap.const ℝ E 1 - t,
                fun x hx => sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hx, rfl⟩)).2,
                by ext x; change (x ∈ K ∧ t x = 1) ↔ (x ∈ K ∧ 1 - t x = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩
              have hXexp' : IsExposedFace K X := hGg_exp.trans hPoly ⟨fun _ h => ⟨h.1, h.2.2⟩, ⟨vfS, hvfS_V.1, hvfS_f, hvfS_g⟩,
                AffineMap.const ℝ E 1 - fS, fun x hx => sub_nonneg.mpr (Set.mem_Icc.mp (hfS_img.le ⟨x, hx.1, rfl⟩)).2,
                by ext x; change (x ∈ K ∧ fS x = 1 ∧ gS x = 0) ↔ ((x ∈ K ∧ gS x = 0) ∧ 1 - fS x = 0); constructor
                   · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, by linarith⟩
                   · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, by linarith, h3⟩⟩
              obtain ⟨ε₁, hε₁_pos, hε₁_ok⟩ := lift_quotient_lights hPoly (by omega) hCexp' ⟨hp₀K, hp₀t⟩ hVW_W
                (by rcases hVW_ill with ⟨hk1, h1, _⟩ | ⟨hk0, h0⟩; exact Or.inl ⟨hk1, h1⟩; exact Or.inr ⟨hk0, h0⟩)
                hWQ_K (fun y hy => (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1)
                hYC_trans (fun y hy => by
                  have hyK : y ∈ K := (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1).1
                  obtain ⟨w, hw, hw_ill⟩ := hWP_ill (π y) ⟨y, hyK, rfl⟩
                  exact ⟨liftOf w hw, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩, (hliftQ w hw).symm ▸ hw_ill⟩)
              -- For X, note vectorSpan ℝ X = W, so quotient projection πX x = W.mkQ (x - vfS) is just π x - π vfS (a translate of P)!
              have hVW_X : ∀ v ∈ V_W, v ∈ vectorSpan ℝ X := fun v hv => hX_vec.symm ▸ hVW_W v hv
              obtain ⟨ε₂, hε₂_pos, hε₂_ok⟩ := lift_quotient_lights hPoly (by omega) hXexp' ⟨hvfS_V.1, hvfS_f, hvfS_g⟩ hVW_X
                (by rw [hX_dim]; rcases hVW_ill with ⟨hk1, _, h2⟩ | ⟨hk0, h0⟩; exact Or.inl ⟨hk1, h2⟩; exact Or.inr ⟨hk0, h0⟩)
                hWQ_K (fun y hy => (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1)
                hYX_trans (fun y hy => by
                  have hyK : y ∈ K := (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1).1
                  obtain ⟨w, hw, hw_ill⟩ := hWP_ill (π y) ⟨y, hyK, rfl⟩
                  refine ⟨liftOf w hw, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
                  -- Transport illumination from P = π '' K to πX '' K via the affine translation (· - π vfS)!
                  letI : IsClosed (vectorSpan ℝ X : Set E) := Submodule.isClosed_of_finiteDimensional _
                  let eSub : (E ⧸ W) ≃ₗ[ℝ] (E ⧸ vectorSpan ℝ X) :=
                    Submodule.quotEquivOfEq W (vectorSpan ℝ X) hX_vec.symm
                  let T : (E ⧸ W) →ᵃ[ℝ] (E ⧸ vectorSpan ℝ X) :=
                    eSub.toAffineMap - AffineMap.const ℝ (E ⧸ W) (eSub (π vfS))
                  have hT_inj : Function.Injective T := fun q₁ q₂ hEq =>
                    eSub.injective (sub_left_inj.mp hEq)
                  have hT_comp : ∀ x : E, T (π x) = (vectorSpan ℝ X).mkQ (x - vfS) := fun x => by
                    change eSub (W.mkQ (x - p₀)) - eSub (W.mkQ (vfS - p₀)) = (vectorSpan ℝ X).mkQ (x - vfS)
                    rw [← map_sub, ← map_sub, show (x - p₀) - (vfS - p₀) = x - vfS by abel]; rfl
                  have hT_img : T '' P = (fun x => (vectorSpan ℝ X).mkQ (x - vfS)) '' K := by
                    ext q; simp only [P, Set.mem_image]; constructor
                    · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩; exact ⟨x, hxK, (hT_comp x).symm⟩
                    · rintro ⟨x, hxK, rfl⟩; exact ⟨π x, ⟨x, hxK, rfl⟩, hT_comp x⟩
                  have hT_lin : T.linear (W.mkQ (liftOf w hw)) = (vectorSpan ℝ X).mkQ (liftOf w hw) := by
                    change eSub (W.mkQ (liftOf w hw)) - 0 = (vectorSpan ℝ X).mkQ (liftOf w hw)
                    rw [sub_zero]; rfl
                  have hfwd := illuminatesBy_image_of_injOn_forward T hT_inj.injOn ((hliftQ w hw).symm ▸ hw_ill)
                  rw [hT_img, hT_lin, hT_comp] at hfwd; exact hfwd)
              let ε := min ε₁ ε₂
              have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
              let W_tot : Finset E := (V_W ×ˢ W_Q).image fun vw => vw.1 + ε • vw.2
              have hcov : Illuminates K (W_tot : Set E) := illuminates_of_vertices hPoly fun x hxV => by
                have hxF : x ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hxV)
                rcases hvalsS x hxV with h0 | ha' | hb' | h1
                · obtain ⟨v, hv, w, hw, hill⟩ := hε₁_ok ε hε_pos (min_le_left _ _) x (Finset.mem_filter.mpr ⟨hxF, Or.inl h0⟩)
                  exact ⟨v + ε • w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩), hill⟩
                · obtain ⟨v, hv, w, hw, hill⟩ := hε₁_ok ε hε_pos (min_le_left _ _) x (Finset.mem_filter.mpr ⟨hxF, Or.inr ha'⟩)
                  exact ⟨v + ε • w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩), hill⟩
                · obtain ⟨v, hv, w, hw, hill⟩ := hε₂_ok ε hε_pos (min_le_right _ _) x (Finset.mem_filter.mpr ⟨hxF, Or.inl hb'⟩)
                  exact ⟨v + ε • w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩), hill⟩
                · obtain ⟨v, hv, w, hw, hill⟩ := hε₂_ok ε hε_pos (min_le_right _ _) x (Finset.mem_filter.mpr ⟨hxF, Or.inr h1⟩)
                  exact ⟨v + ε • w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩), hill⟩
              have hI_le := fl_illuminationNumber_le hbody (by omega) hcov
              have hcard_lt : W_tot.card < 2 ^ (affineDim K) := by
                have hdk : affineDim K = k + 2 := by dsimp only [q, p, k] at hq_eq1; omega
                have h1 : W_tot.card ≤ (V_W ×ˢ W_Q).card := Finset.card_image_le
                have h2 : (V_W ×ˢ W_Q).card = V_W.card * W_Q.card := Finset.card_product _ _
                have h3 : V_W.card * W_Q.card ≤ 2 ^ k * 3 := Nat.mul_le_mul hVW_card hWQ_card
                have h4 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
                have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
                rw [hdk, h4]; omega
              omega
            rcases hex_paired_fg with hf1_facet | hg1_facet
            · exact hfinish_paired f g vf1 hf_img hg_img (fun x => by change f x + (z_aff x - f x) = z_aff x; ring)
                (fun x hx => by
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩)
                  exact ⟨by change coordQ i0 (π x) = 0; rw [hπ0, map_zero], by change z_aff x - coordQ i0 (π x) = 0; rw [hz_eval, hπ0, map_zero, map_zero, sub_self]⟩)
                (fun x _ hfx1 _ => hfx1.trans hvf1_f.symm)
                hFf hf1_facet hFg hvf1V hvf1b hvf1_f hvf1_g
            · exact hfinish_paired g f vg1 hg_img hf_img (fun x => by change (z_aff x - f x) + f x = z_aff x; ring)
                (fun x hx => by
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩)
                  exact ⟨by change z_aff x - coordQ i0 (π x) = 0; rw [hz_eval, hπ0, map_zero, map_zero, sub_self], by change coordQ i0 (π x) = 0; rw [hπ0, map_zero]⟩)
                (fun x _ _ hfx0 => hfx0.trans hvg1_f.symm)
                hFg hg1_facet hFf hvg1V hvg1b hvg1_g hvg1_f
          · -- CASE q = 2 (The square)!
            have hq_eq2 : q = 2 := hq2
            let i0 : Fin q := ⟨0, by omega⟩
            let F0 : Set E := {x ∈ K | x_aff i0 x = 0}
            let F1 : Set E := {x ∈ K | z_aff x - x_aff i0 x = 0}
            have hF0_facet : IsFacet K F0 := (hside_facets i0).1
            have hF1_facet : IsFacet K F1 := (hside_facets i0).2
            -- Step 1: F0 is NOT a parallelotope (its minFace for z_aff is C of codim 2 in F0, so a parallelotope would reach z_aff ≥ 2 > H)!
            have hF0_notPar : ¬ IsParallelotope F0 := fun hF0par => by
              rcases hF0par with ⟨eF, heF_inj, heF_img⟩
              have hF0dim : affineDim F0 = p := by have := hF0_facet.2.2.2.2; dsimp only [p]; omega
              -- Pull z_aff back to z' = z_aff ∘ eF on unitCube (affineDim F0)!
              let z' : (Fin (affineDim F0) → ℝ) →ᵃ[ℝ] ℝ := z_aff.comp eF
              let c : Fin (affineDim F0) → ℝ := fun j => z'.linear (Pi.single j 1)
              have hz'_lin : ∀ u : Fin (affineDim F0) → ℝ, z'.linear u = ∑ j, c j * u j := fun u => by
                have hu : u = ∑ j, u j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
                conv_lhs => rw [hu]; rw [map_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
              let uMin : Fin (affineDim F0) → ℝ := fun j => if 0 ≤ c j then 0 else 1
              have huMin_cube : uMin ∈ unitCube (affineDim F0) := fun j => by dsimp only [uMin]; split_ifs <;> simp
              have hz'_diff : ∀ u ∈ unitCube (affineDim F0), z' u - z' uMin = ∑ j, |c j| * (if 0 ≤ c j then u j else 1 - u j) := fun u hu => by
                have h1 := z'.linearMap_vsub u uMin; simp only [vsub_eq_sub] at h1
                rw [← h1, hz'_lin]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [Pi.sub_apply, uMin]
                by_cases hcj : 0 ≤ c j
                · simp only [hcj, ↓reduceIte, sub_zero, abs_of_nonneg hcj]
                · simp only [hcj, ↓reduceIte, abs_of_neg (not_le.mp hcj)]; ring
              have hp₀_F0 : p₀ ∈ F0 := ⟨hp₀K, by change coordQ i0 (π p₀) = 0; simp [π]⟩
              have hz'_min0 : z' uMin = 0 := by
                have hmem := hp₀_F0; rw [← heF_img] at hmem; rcases hmem with ⟨u0, hu0, hu0Eq⟩
                have hz0 : z' u0 = 0 := by change z_aff (eF u0) = 0; rw [hu0Eq, hz_eval]; simp [π]
                have hnn : 0 ≤ z' u0 - z' uMin := by
                  rw [hz'_diff u0 hu0]
                  exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by have := hu0 j; split_ifs <;> linarith [this.1, this.2])
                have hmin_nn : 0 ≤ z' uMin := by
                  have hF0K : eF uMin ∈ K := hF0_facet.1 (heF_img.le ⟨uMin, huMin_cube, rfl⟩)
                  exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1b_pos)) (sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨eF uMin, hF0K, rfl⟩)).2)
                linarith
              -- Count S_nz := {j | c j ≠ 0}; since eF⁻¹(C) = {u ∈ unitCube | ∀ j ∈ S_nz, u j = uMin j} has dim k = p - 2, S_nz.card ≥ 2!
              let S_nz : Finset (Fin (affineDim F0)) := Finset.univ.filter fun j => c j ≠ 0
              have hS_ge2 : 2 ≤ S_nz.card := by
                have hC_sub_F0 : C ⊆ F0 := fun x hx => ⟨hx.1, by
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hx ⟨hp₀K, hp₀t⟩)
                  change coordQ i0 (π x) = 0; rw [hπ0, map_zero]⟩
                have hC_pre : eF ⁻¹' C = {u ∈ unitCube (affineDim F0) | ∀ j ∈ S_nz, u j = uMin j} := by
                  ext u; simp only [Set.mem_preimage, Set.mem_setOf_eq, S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro huC
                    have huF : eF u ∈ eF '' unitCube (affineDim F0) := heF_img.symm.le (hC_sub_F0 huC)
                    rcases huF with ⟨u', hu', hEq⟩
                    have hu_cube : u ∈ unitCube (affineDim F0) := (heF_inj hEq) ▸ hu'
                    have hzu0 : z' u = 0 := by change (1 - b)⁻¹ * (1 - t (eF u)) = 0; rw [huC.2]; simp
                    have hsum0 : ∑ j, |c j| * (if 0 ≤ c j then u j else 1 - u j) = 0 := by
                      rw [← hz'_diff u hu_cube, hzu0, hz'_min0, sub_zero]
                    refine ⟨hu_cube, fun j hcj => ?_⟩
                    have hterm0 : |c j| * (if 0 ≤ c j then u j else 1 - u j) = 0 := by
                      have hle := Finset.single_le_sum (f := fun m => |c m| * (if 0 ≤ c m then u m else 1 - u m))
                        (fun m _ => mul_nonneg (abs_nonneg (c m))
                          (show 0 ≤ (if 0 ≤ c m then u m else 1 - u m) by have := hu_cube m; split_ifs <;> linarith [this.1, this.2])) (Finset.mem_univ j)
                      have hnn := mul_nonneg (abs_nonneg (c j))
                        (show 0 ≤ (if 0 ≤ c j then u j else 1 - u j) by have := hu_cube j; split_ifs <;> linarith [this.1, this.2])
                      linarith
                    have hfac := (mul_eq_zero.mp hterm0).resolve_left (abs_ne_zero.mpr hcj)
                    dsimp only [uMin]; split_ifs at hfac ⊢ <;> linarith
                  · rintro ⟨hu_cube, hall⟩
                    have huK : eF u ∈ K := hF0_facet.1 (heF_img.le ⟨u, hu_cube, rfl⟩)
                    have hzu0 : z' u = 0 := by
                      have hsub0 : z' u - z' uMin = 0 := by
                        rw [hz'_diff u hu_cube]
                        exact Finset.sum_eq_zero fun j _ => by
                          by_cases hcj : c j = 0
                          · simp [hcj]
                          · rw [hall j hcj]; dsimp only [uMin]; split_ifs <;> simp
                      linarith
                    have ht1 : t (eF u) = 1 := by
                      have : (1 - b)⁻¹ * (1 - t (eF u)) = 0 := hzu0
                      linarith [(mul_eq_zero.mp this).resolve_left (inv_ne_zero (ne_of_gt h1b_pos))]
                    exact ⟨huK, ht1⟩
                have hC_img : eF '' (eF ⁻¹' C) = C := Set.image_preimage_eq_iff.mpr
                  (Set.Subset.trans hC_sub_F0 (heF_img.symm.le.trans (Set.image_subset_range _ _)))
                have hC_pre_dim : affineDim (eF ⁻¹' C) = k := by
                  have := affineDim_image_of_injOn eF heF_inj.injOn (K := eF ⁻¹' C); rw [hC_img] at this; exact this.symm
                -- Dimension of eF⁻¹(C) = affineDim F0 - S_nz.card (since coordinates outside S_nz are free in [0, 1])!
                let S_img : Finset (Fin (affineDim F0) → ℝ) := (Finset.univ \ S_nz).image fun j : Fin (affineDim F0) => Pi.single j (1 : ℝ)
                have hfree_le : Submodule.span ℝ (S_img : Set (Fin (affineDim F0) → ℝ)) ≤
                    vectorSpan ℝ (eF ⁻¹' C) := by
                  rw [Submodule.span_le]; rintro _ h
                  rcases Finset.mem_image.mp (Finset.mem_coe.mp h) with ⟨j, hj, rfl⟩
                  have hj_c0 : c j = 0 := by
                    have := (Finset.mem_sdiff.mp hj).2; simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
                  let u1 : Fin (affineDim F0) → ℝ := uMin + (if uMin j = 0 then (1 : ℝ) else -1) • Pi.single j 1
                  have hu1_C : u1 ∈ eF ⁻¹' C := hC_pre.symm ▸ ⟨fun m => by
                    by_cases hm : m = j
                    · subst hm; simp only [u1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
                      by_cases hcm : 0 ≤ c m <;> simp [uMin, hcm]
                    · simp only [u1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hm, smul_zero, add_zero]; exact huMin_cube m,
                    fun m hm => by
                      have hmj : m ≠ j := fun h => by rw [h] at hm; exact (Finset.mem_sdiff.mp hj).2 hm
                      simp only [u1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hmj, smul_zero, add_zero]⟩
                  have hu0_C : uMin ∈ eF ⁻¹' C := hC_pre.symm ▸ ⟨huMin_cube, fun _ _ => rfl⟩
                  have hmem := vsub_mem_vectorSpan ℝ hu1_C hu0_C
                  have hsub : u1 - uMin = (if uMin j = 0 then (1 : ℝ) else -1) • Pi.single j (1 : ℝ) := by simp [u1]
                  rw [vsub_eq_sub, hsub] at hmem
                  by_cases h0 : uMin j = 0
                  · simpa [h0] using hmem
                  · simpa [h0] using (vectorSpan ℝ (eF ⁻¹' C)).neg_mem hmem
                have hfin_free : Module.finrank ℝ (Submodule.span ℝ (S_img : Set (Fin (affineDim F0) → ℝ))) =
                    affineDim F0 - S_nz.card := by
                  have hind : LinearIndependent ℝ (fun j : {j : Fin (affineDim F0) // j ∈ Finset.univ \ S_nz} =>
                      Pi.single (M := fun _ => ℝ) j.1 (1 : ℝ)) := by
                    rw [Fintype.linearIndependent_iff]; intro w hw j
                    have h0 := congrFun hw j.1
                    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero] at h0
                    rw [Finset.sum_eq_single j] at h0
                    · simpa using h0
                    · intro b _ hbj; simp [show j.1 ≠ b.1 from fun h => hbj (Subtype.ext h.symm)]
                    · intro h; exact absurd (Finset.mem_univ j) h
                  have hEq_set : (S_img : Set (Fin (affineDim F0) → ℝ)) =
                      Set.range (fun j : {j : Fin (affineDim F0) // j ∈ Finset.univ \ S_nz} =>
                        Pi.single (M := fun _ => ℝ) j.1 (1 : ℝ)) := by
                    ext v; simp [S_img, Finset.mem_image]
                  rw [hEq_set, finrank_span_eq_card hind, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                    Finset.card_univ, Fintype.card_fin]
                have hSle : S_nz.card ≤ affineDim F0 := by
                  have := Finset.card_le_univ S_nz; rwa [Fintype.card_fin] at this
                have hle : affineDim F0 - S_nz.card ≤ affineDim (eF ⁻¹' C) := by
                  rw [← hfin_free]; exact Submodule.finrank_mono hfree_le
                rw [hC_pre_dim] at hle
                have hF0p : affineDim F0 = p := by
                  have := hF0_facet.2.2.2.2; dsimp only [p]; omega
                have hpk : p - k = 2 := hq_eq2
                omega
              obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_nz.card)
              have hc1 : c j₁ ≠ 0 := (Finset.mem_filter.mp hj₁).2
              have hc2 : c j₂ ≠ 0 := (Finset.mem_filter.mp hj₂).2
              -- For each j ∈ {j₁, j₂}, flipping coordinate j of uMin gives a vertex of F0 (hence of K!) with z' = |c j| > 0 ⇒ |c j| ≥ 1!
              have hcj_ge1 : ∀ j, c j ≠ 0 → 1 ≤ |c j| := fun j hcj => by
                let uj : Fin (affineDim F0) → ℝ := uMin + (if 0 ≤ c j then (1 : ℝ) else -1) • Pi.single j 1
                have huj_cube : uj ∈ unitCube (affineDim F0) := fun m => by
                  by_cases hm : m = j
                  · subst hm; simp only [uj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, uMin]
                    split_ifs <;> simp
                  · simp only [uj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hm, smul_zero, add_zero]; exact huMin_cube m
                have huj_vertF0 : IsVertex F0 (eF uj) := by
                  refine ⟨heF_img.le ⟨uj, huj_cube, rfl⟩, fun x hx y hy hseg => ?_⟩
                  rw [← heF_img] at hx hy; rcases hx with ⟨ux, hux, rfl⟩; rcases hy with ⟨uy, huy, rfl⟩
                  rcases hseg with ⟨r, s, hr, hs, hrs, hEq⟩
                  have hline : r • eF ux + s • eF uy = eF (r • ux + s • uy) := by
                    have h1 := eF.apply_lineMap ux uy s
                    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, show (1 : ℝ) - s = r by linarith] at h1; exact h1.symm
                  have hu_eq := heF_inj (hline.symm.trans hEq)
                  have hux_eq : ux = uj := by
                    ext m; have hm := congrFun hu_eq m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
                    have huj01 : uj m = 0 ∨ uj m = 1 := by
                      by_cases hmj : m = j
                      · subst hmj; simp only [uj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, uMin]
                        split_ifs <;> simp
                      · simp only [uj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hmj, smul_zero, add_zero, uMin]
                        split_ifs <;> simp
                    rcases huj01 with hu0 | hu1
                    · rw [hu0] at hm; nlinarith [(hux m).1, (hux m).2, (huy m).1, (huy m).2, hr, hs, hrs]
                    · rw [hu1] at hm; nlinarith [(hux m).1, (hux m).2, (huy m).1, (huy m).2, hr, hs, hrs]
                  exact congrArg eF hux_eq
                have hF0_exp : IsExposedFace K F0 := ⟨hF0_facet.1, hF0_facet.2.1, hF0_facet.2.2.2.1⟩
                have huj_vertK : IsVertex K (eF uj) := hF0_exp.isVertex_of_isVertex huj_vertF0
                have hzj_eq : z_aff (eF uj) = |c j| := by
                  change z' uj = |c j|
                  rw [← sub_zero (z' uj), ← hz'_min0, hz'_diff uj huj_cube, Finset.sum_eq_single j]
                  · simp only [uj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, uMin]
                    split_ifs <;> simp
                  · intro m _ hmj
                    simp only [uj, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hmj, smul_zero, add_zero, uMin]
                    split_ifs <;> simp
                  · intro h; exact absurd (Finset.mem_univ j) h
                have hpos : 0 < z_aff (eF uj) := hzj_eq.symm ▸ abs_pos.mpr hcj
                rw [← hzj_eq]
                rcases hvals (eF uj) huj_vertK with h0 | ha' | hb' | h1
                · change 1 ≤ (1 - b)⁻¹ * (1 - t (eF uj)); rw [h0]; simp only [sub_zero, mul_one]; exact le_of_lt hH_gt1
                · change 1 ≤ (1 - b)⁻¹ * (1 - t (eF uj)); rw [ha']; exact (le_inv_mul_iff₀ h1b_pos).mpr (by linarith)
                · change 1 ≤ (1 - b)⁻¹ * (1 - t (eF uj)); rw [hb']; rw [inv_mul_cancel₀ (ne_of_gt h1b_pos)]
                · exfalso; change 0 < (1 - b)⁻¹ * (1 - t (eF uj)) at hpos; rw [h1, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos
              -- Flip BOTH j₁ and j₂ of uMin: gives a point u12 ∈ unitCube with z_aff (eF u12) = |c j₁| + |c j₂| ≥ 2 > H!
              let u12 : Fin (affineDim F0) → ℝ := uMin + (if 0 ≤ c j₁ then (1 : ℝ) else -1) • Pi.single j₁ 1 +
                (if 0 ≤ c j₂ then (1 : ℝ) else -1) • Pi.single j₂ 1
              have hu12_cube : u12 ∈ unitCube (affineDim F0) := fun m => by
                by_cases hm1 : m = j₁
                · subst hm1; simp only [u12, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                    Pi.single_eq_of_ne hj12, mul_one, mul_zero, add_zero, uMin]; split_ifs <;> simp
                · by_cases hm2 : m = j₂
                  · subst hm2; simp only [u12, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                      Pi.single_eq_of_ne (Ne.symm hj12), mul_one, mul_zero, add_zero, uMin]; split_ifs <;> simp
                  · simp only [u12, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hm2,
                      smul_zero, add_zero]; exact huMin_cube m
              have hz12 : z_aff (eF u12) = |c j₁| + |c j₂| := by
                change z' u12 = |c j₁| + |c j₂|
                rw [← sub_zero (z' u12), ← hz'_min0, hz'_diff u12 hu12_cube]
                rw [← Finset.sum_subset (show ({j₁, j₂} : Finset _) ⊆ Finset.univ from Finset.subset_univ _)]
                · rw [Finset.sum_pair hj12]
                  congr 1
                  · simp only [u12, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                      Pi.single_eq_of_ne hj12, mul_one, mul_zero, add_zero, uMin]; split_ifs <;> simp
                  · simp only [u12, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                      Pi.single_eq_of_ne (Ne.symm hj12), mul_one, mul_zero, add_zero, uMin]; split_ifs <;> simp
                · intro m _ hm
                  have hm1 : m ≠ j₁ := fun h => hm (Finset.mem_insert.mpr (Or.inl h))
                  have hm2 : m ≠ j₂ := fun h => hm (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
                  simp only [u12, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hm2,
                    smul_zero, add_zero, uMin]; split_ifs <;> simp
              have hz12_leH : z_aff (eF u12) ≤ H := by
                have hKmem : eF u12 ∈ K := hF0_facet.1 (heF_img.le ⟨u12, hu12_cube, rfl⟩)
                change (1 - b)⁻¹ * (1 - t (eF u12)) ≤ (1 - b)⁻¹
                have := (Set.mem_Icc.mp (ht.le ⟨eF u12, hKmem, rfl⟩)).1; nlinarith [inv_pos.mpr h1b_pos]
              linarith [hcj_ge1 j₁ hc1, hcj_ge1 j₂ hc2]
            -- Step 2: Therefore F0 is UNPAIRED, and max_K (x_aff i0) must equal 1 by half_width_gap_unpaired!
            obtain ⟨t1, ht1_img, hF0_t1⟩ := hnorm_facet F0 hF0_facet
            have hF0_unpaired : ¬ IsFacet K {x ∈ K | t1 x = 1} := fun hpair =>
              hF0_notPar (hF0_t1.symm ▸ (hpaired_par t1 ht1_img (hF0_t1 ▸ hF0_facet) hpair).1)
            obtain ⟨a1, b1, ha10, hab1, hb11, hvals1, hva1, hvb1⟩ := hfour_vals t1 ht1_img (hF0_t1 ▸ hF0_facet)
            have hb1_lt : b1 < 1 / 2 := by
              by_contra hge; push Not at hge
              exact absurd (half_width_gap_unpaired hPoly hd3 h4 hNoTri hIH t1 ht1_img (hF0_t1 ▸ hF0_facet)
                hF0_unpaired ha10 hab1 hb11 hvals1 hva1 hvb1 hge) (by omega)
            -- Compare t1 and x_aff i0: since both are nonnegative facet slacks of F0, x_aff i0 = M • t1 on K!
            obtain ⟨xMax, hxMaxK, hxMax⟩ := hbody.2.1.exists_isMaxOn hKne (x_aff i0).continuous_of_finiteDimensional.continuousOn
            let M := x_aff i0 xMax
            obtain ⟨v1, hv1V, hv1b, hv1π⟩ := (hcorners_excl eR heR_inj heR_img (fun j => decide (j = i0))).1
            have hv1_x : x_aff i0 v1 = 1 := by
              have hπ1 : π v1 = eR (cornerVec (fun j => decide (j = i0))) := hv1π
              change coordQ i0 (π v1) = 1
              rw [hπ1, show eR (cornerVec (fun j => decide (j = i0))) = (1 : ℝ) • eR (cornerVec (fun j => decide (j = i0))) by simp, hx_of_eR]
              simp [cornerVec]
            have hM_ge1 : 1 ≤ M := by have hle : x_aff i0 v1 ≤ M := hxMax hv1V.1; linarith
            have hM_leH : M ≤ H := by
              have h1 := (hx_bounds_all i0 xMax hxMaxK).2
              have h2 : z_aff xMax ≤ H := by
                change (1 - b)⁻¹ * (1 - t xMax) ≤ (1 - b)⁻¹
                have := (Set.mem_Icc.mp (ht.le ⟨xMax, hxMaxK, rfl⟩)).1; nlinarith [inv_pos.mpr h1b_pos]
              linarith
            have hx_eq_Mt1 : ∀ x ∈ K, x_aff i0 x = M * t1 x := by
              have hvan1 : ∀ v ∈ vectorSpan ℝ F0, (x_aff i0).linear v = 0 :=
                affineMap_linear_eq_zero_of_const_on (F := F0) (φ := x_aff i0) (c := 0) (fun _ (h : _ ∈ F0) => h.2)
              have hvan2 : ∀ v ∈ vectorSpan ℝ F0, t1.linear v = 0 :=
                affineMap_linear_eq_zero_of_const_on (F := F0) (φ := t1) (c := 0) (fun _ (h : _ ∈ F0) => (hF0_t1 ▸ h).2)
              obtain ⟨x1, hx1K, hx1t⟩ : (1 : ℝ) ∈ t1 '' K := ht1_img.symm.le ⟨zero_le_one, le_rfl⟩
              have hp0_F0 : p₀ ∈ F0 := ⟨hp₀K, by change coordQ i0 (π p₀) = 0; simp [π]⟩
              have hp0t : t1 p₀ = 0 := (hF0_t1 ▸ hp0_F0).2
              have ht1_ne : ∃ v ∈ vectorSpan ℝ K, t1.linear v ≠ 0 :=
                ⟨x1 - p₀, vsub_mem_vectorSpan ℝ hx1K hp₀K, by
                  have h1 := t1.linearMap_vsub x1 p₀
                  simp only [vsub_eq_sub, hx1t, hp0t, sub_zero] at h1; rw [h1]; norm_num⟩
              obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hF0_facet.1) hF0_facet.2.2.2.2 hvan2 hvan1 ht1_ne
              have hx_ct1 : ∀ x ∈ K, x_aff i0 x = c * t1 x := fun x hxK => by
                have h1 := (x_aff i0).linearMap_vsub x p₀
                have h2 := t1.linearMap_vsub x p₀
                have hp0x : x_aff i0 p₀ = 0 := by change coordQ i0 (π p₀) = 0; simp [π]
                simp only [vsub_eq_sub, hp0x, hp0t, sub_zero] at h1 h2
                rw [← h1, ← h2]; exact hc (x - p₀) (vsub_mem_vectorSpan ℝ hxK hp₀K)
              have hc_eq_M : c = M := by
                have h1 : c ≤ M := by have hle : x_aff i0 x1 ≤ M := hxMax hx1K; rw [hx_ct1 x1 hx1K, hx1t, mul_one] at hle; exact hle
                have h2 : M ≤ c := by
                  have ht_le1 : t1 xMax ≤ 1 := (Set.mem_Icc.mp (ht1_img.le ⟨xMax, hxMaxK, rfl⟩)).2
                  have hM_eq : M = c * t1 xMax := hx_ct1 xMax hxMaxK
                  have hc_nn : 0 ≤ c := by have := (hx_bounds_all i0 x1 hx1K).1; rwa [hx_ct1 x1 hx1K, hx1t, mul_one] at this
                  nlinarith
                linarith
              exact fun x hxK => hc_eq_M ▸ hx_ct1 x hxK
            have hM_eq1 : M = 1 := by
              by_contra hMne
              have hM_gt1 : 1 < M := lt_of_le_of_ne hM_ge1 (Ne.symm hMne)
              have hv1_t1 : t1 v1 = 1 / M := by
                have := hx_eq_Mt1 v1 hv1V.1; rw [hv1_x] at this
                exact eq_div_of_mul_eq (by linarith) (by linarith)
              have h1M_gt : 1 / 2 < 1 / M := one_div_lt_one_div_of_lt (by linarith) (by linarith)
              have h1M_lt : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM_gt1
              rcases hvals1 v1 hv1V with h0 | ha' | hb' | h1 <;> linarith
            -- Step 3: Apply corollary_5_1_proof to the edge L1 = {eR u | u i0 = 1} of R!
            let L1 : Set (E ⧸ W) := {y ∈ R | coordQ i0 y = 1}
            have hL1_exp : IsExposedFace R L1 := by
              refine ⟨fun _ h => h.1, ⟨eR (cornerVec (fun j => decide (j = i0))),
                heR_img.le ⟨_, cornerVec_mem_unitCube _, rfl⟩,
                by rw [show eR (cornerVec (fun j => decide (j = i0))) = (1 : ℝ) • eR (cornerVec (fun j => decide (j = i0))) by simp, hx_of_eR]; simp [cornerVec]⟩,
                AffineMap.const ℝ (E ⧸ W) 1 - (coordQ i0).toAffineMap,
                fun y hyR => by
                  rw [← heR_img] at hyR; rcases hyR with ⟨u, hu, rfl⟩
                  change 0 ≤ 1 - coordQ i0 (eR u)
                  rw [show eR u = (1 : ℝ) • eR u by simp, hx_of_eR]; linarith [(hu i0).2],
                by ext y; change (y ∈ R ∧ coordQ i0 y = 1) ↔ (y ∈ R ∧ 1 - coordQ i0 y = 0); constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩⟩
            have hL1_dim : 1 ≤ affineDim L1 := by
              let s1 : Fin q → Bool := fun j => decide (j = i0)
              let s2 : Fin q → Bool := fun _ => true
              have hs1_L1 : eR (cornerVec s1) ∈ L1 := ⟨heR_img.le ⟨_, cornerVec_mem_unitCube _, rfl⟩,
                by rw [show eR (cornerVec s1) = (1 : ℝ) • eR (cornerVec s1) by simp, hx_of_eR]; simp [s1, cornerVec]⟩
              have hs2_L1 : eR (cornerVec s2) ∈ L1 := ⟨heR_img.le ⟨_, cornerVec_mem_unitCube _, rfl⟩,
                by rw [show eR (cornerVec s2) = (1 : ℝ) • eR (cornerVec s2) by simp, hx_of_eR]; simp [s2, cornerVec]⟩
              have hne : eR (cornerVec s2) - eR (cornerVec s1) ≠ 0 := fun h0 => by
                have := congrFun (heR_inj (sub_eq_zero.mp h0)) ⟨1, by omega⟩
                simp [s1, s2, i0, cornerVec] at this
              have hle : Submodule.span ℝ {eR (cornerVec s2) - eR (cornerVec s1)} ≤ vectorSpan ℝ L1 := by
                rw [Submodule.span_le]; rintro _ rfl; exact vsub_mem_vectorSpan ℝ hs2_L1 hs1_L1
              have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
            have hminZ : minFace K z_aff = C := by
              ext x; simp only [minFace, C, Set.mem_setOf_eq]
              constructor
              · rintro ⟨hxK, hmin⟩
                have hle := hmin p₀ hp₀K; rw [show z_aff p₀ = 0 by rw [hz_eval]; simp [π]] at hle
                have hge : 0 ≤ z_aff x := mul_nonneg (inv_nonneg.mpr (le_of_lt h1b_pos)) (sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hxK, rfl⟩)).2)
                have h0 : (1 - b)⁻¹ * (1 - t x) = 0 := le_antisymm hle hge
                exact ⟨hxK, by linarith [(mul_eq_zero.mp h0).resolve_left (inv_ne_zero (ne_of_gt h1b_pos))]⟩
              · rintro ⟨hxK, hx1⟩; exact ⟨hxK, fun y hy => by
                  rw [show z_aff x = 0 by change (1 - b)⁻¹ * (1 - t x) = 0; rw [hx1]; simp]
                  exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1b_pos)) (sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨y, hy, rfl⟩)).2)⟩
            have hp0C : p₀ ∈ C := ⟨hp₀K, hp₀t⟩
            have hcor := corollary_5_1_proof hPoly hKne hNoTri z_aff
              (fun x hx => mul_nonneg (inv_nonneg.mpr (le_of_lt h1b_pos)) (sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hx, rfl⟩)).2))
              (hminZ.symm ▸ hp0C)
              (fun x hx => by have hxC : x ∈ C := hminZ ▸ hx; change (1 - b)⁻¹ * (1 - t x) = 0; rw [hxC.2]; simp)
              ⟨⟨v1, hv1V, by change (1 - b)⁻¹ * (1 - t v1) = 1; rw [hv1b]; exact inv_mul_cancel₀ (ne_of_gt h1b_pos)⟩,
               fun w hw hzw => by
                rcases hvals w hw with h0 | ha' | hb' | h1
                · change 1 ≤ (1 - b)⁻¹ * (1 - t w); rw [h0]; simp only [sub_zero, mul_one]; exact le_of_lt hH_gt1
                · change 1 ≤ (1 - b)⁻¹ * (1 - t w); rw [ha']; exact (le_inv_mul_iff₀ h1b_pos).mpr (by linarith)
                · change 1 ≤ (1 - b)⁻¹ * (1 - t w); rw [hb']; rw [inv_mul_cancel₀ (ne_of_gt h1b_pos)]
                · exfalso; change 0 < (1 - b)⁻¹ * (1 - t w) at hzw; rw [h1, sub_self, mul_zero] at hzw; exact lt_irrefl 0 hzw⟩
            -- Notice the slice R' in hcor is definitionally R (with W' = vectorSpan (minFace K z_aff) = W)!
            -- Transport L1 along hminZ and get 3 ≤ (z_aff '' {v | IsVertex F1 v}).ncard!
            have hF1_eq_cor : F1 = {x ∈ K | (z_aff x = 0 ∧ x ∈ C) ∨ (0 < z_aff x ∧ ∃ r ∈ L1, π x = z_aff x • r)} := by
              ext x; simp only [F1, Set.mem_setOf_eq]
              constructor
              · rintro ⟨hxK, hsub0⟩
                refine ⟨hxK, ?_⟩
                have hzx_nn : 0 ≤ z_aff x := mul_nonneg (inv_nonneg.mpr (le_of_lt h1b_pos)) (sub_nonneg.mpr (Set.mem_Icc.mp (ht.le ⟨x, hxK, rfl⟩)).2)
                by_cases hzx0 : z_aff x = 0
                · left; refine ⟨hzx0, hxK, ?_⟩
                  have : (1 - b)⁻¹ * (1 - t x) = 0 := hzx0
                  linarith [(mul_eq_zero.mp this).resolve_left (inv_ne_zero (ne_of_gt h1b_pos))]
                · right; have hz_pos : 0 < z_aff x := lt_of_le_of_ne hzx_nn (Ne.symm hzx0)
                  refine ⟨hz_pos, (z_aff x)⁻¹ • π x, ⟨?_, ?_⟩, by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hz_pos), one_smul]⟩
                  · -- Show (z_aff x)⁻¹ • π x ∈ R!
                    have hπxW : π x ∈ vectorSpan ℝ P := by have := vsub_mem_vectorSpan ℝ (⟨x, hxK, rfl⟩ : π x ∈ P) h0P; simpa using this
                    obtain ⟨⟨u, s⟩, hus⟩ := eP.surjective ⟨π x, hπxW⟩
                    have hπ_eq : π x = eR.linear u + s • eR 0 := (congrArg Subtype.val hus).symm
                    have hs_eq : s = z_aff x := by
                      have hzlin0 : zQ (eR.linear u) = 0 :=
                        affineMap_linear_eq_zero_of_const_on (F := R) (φ := zQ.toAffineMap) (c := 1) (fun _ (h : _ ∈ R) => h.2) _ (by
                          have hmap : vectorSpan ℝ (eR '' unitCube q) = Submodule.map eR.linear (vectorSpan ℝ (unitCube q)) := by
                            rw [vectorSpan_image_affineMap]
                          rw [← heR_img, hmap]; exact Submodule.mem_map_of_mem (vectorSpan_unitCube q ▸ Submodule.mem_top))
                      have := congrArg zQ hπ_eq
                      rw [map_add, map_smul, heR0_R.2, smul_eq_mul, mul_one, hzlin0, zero_add, ← hz_eval] at this
                      exact this.symm
                    have hu_cube : (z_aff x)⁻¹ • u ∈ unitCube q := fun j => by
                      have hbd := hx_bounds_all j x hxK
                      have hxj : x_aff j x = u j := by change coordQ j (π x) = u j; rw [hπ_eq, hcoordQ j]
                      rw [hxj] at hbd
                      exact ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hz_pos)) hbd.1, (inv_mul_le_one₀ hz_pos).mpr hbd.2⟩
                    rw [← heR_img]; refine ⟨(z_aff x)⁻¹ • u, hu_cube, ?_⟩
                    have h1 := eR.map_vadd 0 ((z_aff x)⁻¹ • u); simp only [vadd_eq_add, add_zero] at h1
                    rw [h1, hπ_eq, hs_eq, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hz_pos), one_smul, map_smul]
                  · rw [map_smul, smul_eq_mul]; change (z_aff x)⁻¹ * x_aff i0 x = 1
                    have : x_aff i0 x = z_aff x := sub_eq_zero.mp hsub0 |>.symm
                    rw [this, inv_mul_cancel₀ (ne_of_gt hz_pos)]
              · rintro ⟨hxK, ⟨hz0, hxC⟩ | ⟨_, r, ⟨_, hr1⟩, hπeq⟩⟩
                · refine ⟨hxK, ?_⟩
                  have hπ0 : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (vsub_mem_vectorSpan ℝ hxC ⟨hp₀K, hp₀t⟩)
                  change z_aff x - coordQ i0 (π x) = 0; rw [hz0, hπ0, map_zero, sub_self]
                · refine ⟨hxK, ?_⟩
                  change z_aff x - coordQ i0 (π x) = 0; rw [hπeq, map_smul, smul_eq_mul, hr1, mul_one, sub_self]
            have hF1_3 : 3 ≤ (z_aff '' {v | IsVertex F1 v}).ncard := by
              -- Transport hcor from minFace K z_aff to C via generalize + subst!
              have hcor' : ∀ (G : Set (E ⧸ W)),
                  IsExposedFace {q_pt | ∃ x ∈ K, z_aff x = 1 ∧ π x = q_pt} G →
                  IsExposedFace K {x ∈ K | (z_aff x = 0 ∧ x ∈ C) ∨ (0 < z_aff x ∧ ∃ r ∈ G, π x = z_aff x • r)} ∧
                    (1 ≤ affineDim G → 3 ≤ (z_aff '' {v | IsVertex {x ∈ K | (z_aff x = 0 ∧ x ∈ C) ∨ (0 < z_aff x ∧ ∃ r ∈ G, π x = z_aff x • r)} v}).ncard) := by
                have hc := hcor
                generalize hM_eq : minFace K z_aff = M at hc hminZ
                subst hminZ
                intro G hG
                obtain ⟨h1, h2⟩ := hc G hG
                exact ⟨h1, fun hdim => le_trans (by omega : 3 ≤ affineDim G + 2) h2⟩
              have hR_eq_cor : {q_pt | ∃ x ∈ K, z_aff x = 1 ∧ π x = q_pt} = R := by
                ext q_pt; simp only [R, P, Set.mem_setOf_eq, Set.mem_image]
                constructor
                · rintro ⟨x, hxK, hzx1, rfl⟩; exact ⟨⟨x, hxK, rfl⟩, by rw [← hz_eval, hzx1]⟩
                · rintro ⟨⟨x, hxK, rfl⟩, hz1⟩; exact ⟨x, hxK, by rw [hz_eval, hz1], rfl⟩
              have hres := (hcor' L1 (hR_eq_cor.symm ▸ hL1_exp)).2 hL1_dim
              rw [← hF1_eq_cor] at hres; exact hres
            -- Since z_aff '' {v | IsVertex F1 v} has ≥ 3 elements and only 0, 1 are ≤ 1, some vertex v of F1 has z_aff v > 1!
            have hex_gt1 : ∃ v, IsVertex F1 v ∧ 1 < z_aff v := by
              by_contra hall; push Not at hall
              have hF1_exp : IsExposedFace K F1 := ⟨hF1_facet.1, hF1_facet.2.1, hF1_facet.2.2.2.1⟩
              have hsub : z_aff '' {v | IsVertex F1 v} ⊆ {0, 1} := by
                rintro _ ⟨v, hvF1, rfl⟩
                have hvK : IsVertex K v := hF1_exp.isVertex_of_isVertex hvF1
                have hle1 := hall v hvF1
                rcases hvals v hvK with h0 | ha' | hb' | h1
                · exfalso; have : z_aff v = H := by change (1 - b)⁻¹ * (1 - t v) = (1 - b)⁻¹; rw [h0]; simp
                  linarith
                · exfalso
                  have hgt1 : 1 < z_aff v := by
                    change 1 < (1 - b)⁻¹ * (1 - t v); rw [ha']; exact (lt_inv_mul_iff₀ h1b_pos).mpr (by linarith)
                  linarith
                · exact Or.inr (by change (1 - b)⁻¹ * (1 - t v) = 1; rw [hb']; exact inv_mul_cancel₀ (ne_of_gt h1b_pos))
                · exact Or.inl (by change (1 - b)⁻¹ * (1 - t v) = 0; rw [h1]; simp)
              have hle2 := Set.ncard_le_ncard hsub (by simp : ({(0 : ℝ), 1} : Set ℝ).Finite)
              have h2 : ({(0 : ℝ), 1} : Set ℝ).ncard ≤ 2 := by rw [Set.ncard_pair (by norm_num)]
              omega
            obtain ⟨v, hvF1, hzv_gt1⟩ := hex_gt1
            have hvx : x_aff i0 v = z_aff v := sub_eq_zero.mp hvF1.1.2 |>.symm
            have hleM : x_aff i0 v ≤ M := hxMax (hF1_facet.1 hvF1.1)
            linarith

end FourLevelMainHelpers

end FewLevelIllumination
