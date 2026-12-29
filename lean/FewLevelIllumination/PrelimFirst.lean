-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PrelimBasic
public import FewLevelIllumination.FourLevelHeight

/-!
# Section 2 Preliminary Lemma 2.5: First-Layer Transfer

Intermediate geometric lemmas proving Lemma 2.5 (`\label{lem:first}`) and its first-layer
transfer corollary (helper lemmas only; no top-level compared paper theorems):
1. If every strictly descending edge path from a vertex `x` (`0 < t(x) < max_K t`) to the
   minimizing face `A = minFace K t` ends at the same vertex `u ∈ A`, then every affine
   functional maximized on `K` at `x` restricts on `A` to a functional maximized at `u`; in
   particular, when `A` is a facet, every relative light serving `u` in `A` illuminates `x` in `K`.
2. If `K` has dimension `≥ 2` and no triangular two-face, and `x` is a vertex at the first
   positive vertex height above `A` that is strictly below the maximum height on `K`
   (`∃ y ∈ K, t x < t y`, `hxtmax`), then there is a unique descending edge from `x`, ending at
   some `u ∈ A`, so (1) applies when `A` is a facet.
-/

@[expose] public section

namespace FewLevelIllumination

section LemmaFirst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strictly descending edge path in `K` with respect to affine height `t` from `x` to `u`. -/
inductive DescendingEdgePath (K : Set E) (t : E →ᵃ[ℝ] ℝ) : E → E → Prop
  | refl (x : E) : DescendingEdgePath K t x x
  | step {x y z : E} :
      IsEdgeNeighbor K x y → t y < t x → DescendingEdgePath K t y z →
      DescendingEdgePath K t x z

/-! ### Auxiliary polytope facet-system, Minkowski hull, and vertex-figure lemmas -/

/-- General-space facet H-representation and relative-interior / illumination characterization
for any positive-dimensional polytope `K ⊆ E`. -/
private lemma exists_facet_system_polytope {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) :
    ∃ (k : ℕ) (F : Fin k → Set E) (φ : Fin k → (E →ᵃ[ℝ] ℝ)),
      (∀ j, IsFacet K (F j) ∧ (∀ z ∈ K, 0 ≤ φ j z) ∧ F j = {z ∈ K | φ j z = 0}) ∧
      K = {z ∈ affineSpan ℝ K | ∀ j : Fin k, 0 ≤ φ j z} ∧
      intrinsicInterior ℝ K = {z ∈ affineSpan ℝ K | ∀ j : Fin k, 0 < φ j z} ∧
      (∀ x ∈ K, ∀ v : E,
        IlluminatesBy K v x ↔ v ∈ vectorSpan ℝ K ∧ ∀ j : Fin k, φ j x = 0 → 0 < (φ j).linear v) := by
  classical
  have hHfin : {H : Set E | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let F : Fin Hfin.card → Set E := fun j => (eH.symm j).1
  have hF_isFacet : ∀ j, IsFacet K (F j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hF_all : {H : Set E | IsFacet K H} ⊆ Set.range F := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [F]⟩
  choose φ hφ using fun j => (hF_isFacet j).2.2.2.1
  have hKeq := polytope_eq_inter_facets hPoly hd F hF_all φ
    (fun j => ⟨hF_isFacet j, (hφ j).1, (hφ j).2⟩)
  have hint_char : intrinsicInterior ℝ K = {z ∈ affineSpan ℝ K | ∀ j : Fin Hfin.card, 0 < φ j z} := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzK : z ∈ K := intrinsicInterior_subset hz
      refine ⟨subset_affineSpan ℝ K hzK, fun j => ?_⟩
      rcases eq_or_lt_of_le ((hφ j).1 z hzK) with h0 | hpos
      · exfalso
        have hex_q : ∃ q ∈ K, q ∉ F j := by
          by_contra hall; push Not at hall
          exact (hF_isFacet j).2.2.1 (Set.Subset.antisymm (hF_isFacet j).1 hall)
        obtain ⟨q, hqK, hqF⟩ := hex_q
        have hφq_pos : 0 < φ j q :=
          lt_of_le_of_ne ((hφ j).1 q hqK) (Ne.symm fun h => hqF ((hφ j).2 ▸ ⟨hqK, h⟩))
        obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz
          (vsub_mem_vectorSpan ℝ hqK hzK)
        have hmemK : z + (-(δ / 2)) • (q - z) ∈ K :=
          intrinsicInterior_subset (hδmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))
        have h1 := (φ j).map_vadd z ((-(δ / 2)) • (q - z))
        have h2 := (φ j).map_vadd z (q - z)
        simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, ← h0, add_zero] at h1 h2
        rw [add_comm ((-(δ / 2)) • (q - z)) z] at h1
        nlinarith [(hφ j).1 _ hmemK]
      · exact hpos
    · rintro z ⟨hz_span, hz_pos⟩
      rw [mem_intrinsicInterior]
      refine ⟨⟨z, hz_span⟩, ?_, rfl⟩
      let U : Set (affineSpan ℝ K) := {a | ∀ j : Fin Hfin.card, 0 < φ j a.1}
      have hU_open : IsOpen U := by
        have hEq : U = ⋂ j : Fin Hfin.card, (fun a : affineSpan ℝ K => φ j a.1) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext a; simp [U]
        rw [hEq]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_Ioi.preimage ((φ j).continuous_of_finiteDimensional.comp continuous_subtype_val)
      have hU_sub : U ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := fun a ha =>
        (Set.ext_iff.mp hKeq a.1).mpr ⟨a.2, fun j => le_of_lt (ha j)⟩
      exact interior_maximal hU_sub hU_open hz_pos
  have hillum_char : ∀ x ∈ K, ∀ v : E,
      IlluminatesBy K v x ↔ v ∈ vectorSpan ℝ K ∧ ∀ j : Fin Hfin.card, φ j x = 0 → 0 < (φ j).linear v := by
    intro x hxK v
    constructor
    · rintro ⟨s, hs, hmem⟩
      rw [hint_char] at hmem
      have hv_mem : v ∈ vectorSpan ℝ K := by
        have h1 : (x + s • v) - x ∈ vectorSpan ℝ K :=
          sub_mem_vectorSpan_of_mem_affineSpan hmem.1 (subset_affineSpan ℝ K hxK)
        rw [add_sub_cancel_left] at h1
        have h2 := (vectorSpan ℝ K).smul_mem s⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h2
      refine ⟨hv_mem, fun j h0 => ?_⟩
      have hpos : 0 < φ j (x + s • v) := hmem.2 j
      have h1 := (φ j).map_vadd x (s • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, h0, add_zero] at h1
      rw [add_comm (s • v) x] at h1; rw [h1] at hpos
      nlinarith
    · rintro ⟨hv_mem, hall⟩
      let step : Fin Hfin.card → ℝ := fun j =>
        if 0 < φ j x then φ j x / (|(φ j).linear v| + 1) else 1
      have hstep_pos : ∀ j, 0 < step j := fun j => by
        dsimp only [step]; split_ifs with h
        · exact div_pos h (by positivity)
        · exact zero_lt_one
      let s : ℝ := if hne : (Finset.univ : Finset (Fin Hfin.card)).Nonempty then
        (Finset.univ.image step : Finset ℝ).min' (hne.image _) / 2 else 1
      have hs_pos : 0 < s := by
        dsimp only [s]; split_ifs with hne
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image step : Finset ℝ) _)
          rw [← hj]; exact half_pos (hstep_pos j)
        · exact zero_lt_one
      refine ⟨s, hs_pos, ?_⟩
      rw [hint_char]
      refine ⟨add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hxK)
        ((vectorSpan ℝ K).smul_mem s hv_mem), fun j => ?_⟩
      have h1 := (φ j).map_vadd x (s • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
      rw [add_comm (s • v) x] at h1; rw [h1]
      rcases eq_or_lt_of_le ((hφ j).1 x hxK) with h0 | hpos
      · have hlin := hall j h0.symm
        rw [← h0, add_zero]; exact mul_pos hs_pos hlin
      · have hne : (Finset.univ : Finset (Fin Hfin.card)).Nonempty := ⟨j, Finset.mem_univ j⟩
        have hs_lt : s < step j := by
          have hle := Finset.min'_le (Finset.univ.image step : Finset ℝ) (step j)
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          have hsp := hstep_pos j
          dsimp only [s]; rw [dif_pos hne]; linarith
        simp only [step, if_pos hpos] at hs_lt
        have hd_pos : (0 : ℝ) < |(φ j).linear v| + 1 := by positivity
        have hmul : s * (|(φ j).linear v| + 1) < φ j x := (lt_div_iff₀ hd_pos).mp hs_lt
        have habs : -((φ j).linear v) ≤ |(φ j).linear v| := neg_le_abs _
        nlinarith
  exact ⟨Hfin.card, F, φ, fun j => ⟨hF_isFacet j, (hφ j).1, (hφ j).2⟩, hKeq, hint_char, hillum_char⟩

/-- Every compact convex set in a finite-dimensional real normed space equals the convex hull of
its extreme points. -/
private lemma isConvexBody_eq_convexHull_extremePoints' {K : Set E} (hK : IsConvexBody K) :
    K = convexHull ℝ (Set.extremePoints ℝ K) := by
  suffices ∀ n : ℕ, ∀ K : Set E, IsConvexBody K → affineDim K ≤ n →
      K = convexHull ℝ (Set.extremePoints ℝ K) from this (affineDim K) K hK le_rfl
  intro n
  induction n with
  | zero =>
    intro K hK hdim0
    have hbot : vectorSpan ℝ K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim0)
    obtain ⟨p₀, hp₀⟩ := hK.2.2
    have hKsing : K = {p₀} := by
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hp₀)
      intro x hx
      have hxp : x - p₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx hp₀
      rw [hbot, Submodule.mem_bot] at hxp
      exact sub_eq_zero.mp hxp
    have hext_sing : Set.extremePoints ℝ ({p₀} : Set E) = {p₀} := by
      ext x
      simp only [Set.extremePoints, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ ha _ _ _ => ha.trans h.symm⟩⟩
    rw [hKsing, hext_sing, convexHull_singleton]
  | succ m ih =>
    intro K hK hdim
    apply Set.Subset.antisymm _ (convexHull_min (fun _ (h : _ ∈ Set.extremePoints ℝ K) => h.1) hK.1)
    by_cases hdim0 : affineDim K = 0
    · exact (ih K hK (by omega)).subset
    have hfront_sub : intrinsicFrontier ℝ K ⊆ convexHull ℝ (Set.extremePoints ℝ K) := by
      intro x hx
      have hxK : x ∈ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hx).1
      have hx_not_int : x ∉ intrinsicInterior ℝ K := (intrinsicFrontier_eq_sdiff hK.isClosed ▸ hx).2
      let W := vectorSpan ℝ K
      obtain ⟨p₀, hp₀_int⟩ := hK.intrinsicInterior_nonempty
      have hp₀K : p₀ ∈ K := intrinsicInterior_subset hp₀_int
      have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp₀K
      let U₀ : Set W := {w | p₀ + (w : E) ∈ intrinsicInterior ℝ K}
      have hU₀_open : IsOpen U₀ := by
        let f : W → affineSpan ℝ K := fun w =>
          ⟨p₀ + (w : E), add_mem_affineSpan_of_mem_vectorSpan hp₀_span w.2⟩
        have hEq : U₀ = f ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
          ext w
          simp only [U₀, Set.mem_setOf_eq, Set.mem_preimage, mem_intrinsicInterior]
          exact ⟨fun ⟨a, ha_int, ha_eq⟩ => by rwa [show f w = a from Subtype.ext ha_eq.symm],
            fun hw => ⟨f w, hw, rfl⟩⟩
        rw [hEq]; exact isOpen_interior.preimage (Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) _)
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
          rw [zero_smul, zero_add, hb1, one_smul]; exact hw₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            rw [zero_smul, add_zero, ha1, one_smul]; exact hw₁
          · exact hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
              hw₁ (subset_intrinsicClosure (intrinsicInterior_subset hw₂)) ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
      let wx : W := ⟨x - p₀, vsub_mem_vectorSpan ℝ hxK hp₀K⟩
      have hwx_not : wx ∉ U₀ := fun hmem => hx_not_int (by
        have hEq : p₀ + (wx : E) = x := by simp [wx]
        rw [← hEq]; exact hmem)
      obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_point_open hU₀_conv hU₀_open hwx_not
      obtain ⟨ℓ, hℓ_ext⟩ := f.toLinearMap.exists_extend
      have hℓ_W : ∀ w : W, ℓ (w : E) = f w := fun w => LinearMap.congr_fun hℓ_ext w
      let φ : E →ᵃ[ℝ] ℝ :=
        { toFun := fun z => ℓ (z - x)
          linear := ℓ
          map_vadd' := fun z v => by simp only [vadd_eq_add, map_sub, map_add]; ring }
      have hφ_int_pos : ∀ z ∈ intrinsicInterior ℝ K, 0 < φ z := by
        intro z hz
        let wz : W := ⟨z - p₀, vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hz) hp₀K⟩
        have hlt := hf_lt wz (by simpa [U₀, wz] using hz)
        rw [← hℓ_W, ← hℓ_W] at hlt
        have hsub : z - x = (wz : E) - (wx : E) := by dsimp only [wz, wx]; abel
        change 0 < ℓ (z - x); rw [hsub, map_sub]; linarith
      have hφ_nn : ∀ z ∈ K, 0 ≤ φ z := by
        intro z hz; by_contra hneg; push Not at hneg
        have hopen_s : IsOpen {s : ℝ | φ ((1 - s) • z + s • p₀) < 0} :=
          isOpen_Iio.preimage (φ.continuous_of_finiteDimensional.comp (by fun_prop))
        rw [Metric.isOpen_iff] at hopen_s
        obtain ⟨δ, hδpos, hball⟩ := hopen_s 0 (by simpa using hneg)
        let s := min (δ / 2) (1 / 2)
        have hs0 : 0 < s := lt_min (half_pos hδpos) (by norm_num)
        have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hpos := hφ_int_pos _ (hK.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hp₀_int (subset_intrinsicClosure hz) ⟨s, 1 - s, hs0, sub_pos.mpr hs1, by ring, add_comm _ _⟩)
        have hlt0 : φ ((1 - s) • z + s • p₀) < 0 := hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))
        linarith
      let F := {z ∈ K | φ z = 0}
      have hF_exp : IsExposedFace K F := ⟨fun _ hz => hz.1, ⟨x, hxK, by simp [φ]⟩, φ, hφ_nn, rfl⟩
      have hF_body : IsConvexBody F :=
        ⟨fun a ha b hb s t hs ht hst => ⟨hK.1 ha.1 hb.1 hs ht hst, by
            have hs' : s = 1 - t := by linarith
            have hline : s • a + t • b = AffineMap.lineMap a b t := by rw [AffineMap.lineMap_apply_module, hs']
            rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs', ha.2, hb.2]; simp⟩,
          hK.2.1.inter_right (isClosed_singleton.preimage φ.continuous_of_finiteDimensional), hF_exp.2.1⟩
      have hF_dim_lt : affineDim F < affineDim K := by
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ hF_exp.1) fun hEq => ?_)
        have hp₀_vec : p₀ - x ∈ vectorSpan ℝ F := hEq ▸ vsub_mem_vectorSpan ℝ hp₀K hxK
        exact ne_of_gt (hφ_int_pos p₀ hp₀_int)
          (affineMap_linear_eq_zero_of_const_on (F := F) (c := 0) (fun z hz => hz.2) (p₀ - x) hp₀_vec)
      have hxF : x ∈ F := ⟨hxK, by simp [φ]⟩
      rw [ih F hF_body (by omega)] at hxF
      exact convexHull_mono (fun v hv => hF_exp.isVertex_of_isVertex hv) hxF
    intro x hxK
    by_cases hx_front : x ∈ intrinsicFrontier ℝ K
    · exact hfront_sub hx_front
    · have hx_int : x ∈ intrinsicInterior ℝ K := by
        by_contra hnot; exact hx_front ((intrinsicFrontier_eq_sdiff hK.isClosed).symm ▸ ⟨hxK, hnot⟩)
      have hne_bot : vectorSpan ℝ K ≠ ⊥ := fun hbot => by
        have : affineDim K = 0 := by rw [affineDim, hbot, finrank_bot]
        exact hdim0 this
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall x
      have hR' : ∀ z ∈ K, ‖z - x‖ ≤ R := fun z hz => by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR hz
      let Ipos : Set ℝ := {s : ℝ | 0 ≤ s ∧ x + s • v ∈ K}
      have hIpos_bdd : BddAbove Ipos := ⟨R / ‖v‖, fun s hs => by
        have h1 := hR' (x + s • v) hs.2
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
        exact (le_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr h1⟩
      have hs₁_mem : sSup Ipos ∈ Ipos :=
        (isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop))).csSup_mem ⟨0, le_rfl, by simpa using hxK⟩ hIpos_bdd
      obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hx_int hv_mem
      have hs₁_pos : 0 < sSup Ipos := lt_of_lt_of_le (half_pos hδpos) (le_csSup hIpos_bdd
        ⟨le_of_lt (half_pos hδpos), intrinsicInterior_subset (hδmem (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))⟩)
      have hy₁_front : x + sSup Ipos • v ∈ intrinsicFrontier ℝ K := by
        rw [intrinsicFrontier_eq_sdiff hK.isClosed]
        refine ⟨hs₁_mem.2, fun hint => ?_⟩
        obtain ⟨η, hηpos, hηmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hint hv_mem
        have hmem : sSup Ipos + η / 2 ∈ Ipos := ⟨by linarith, by
          rw [add_smul, ← add_assoc]
          exact intrinsicInterior_subset (hηmem (η / 2) (by rw [abs_of_pos (half_pos hηpos)]; linarith))⟩
        linarith [le_csSup hIpos_bdd hmem]
      let Ineg : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + (-t) • v ∈ K}
      have hIneg_bdd : BddAbove Ineg := ⟨R / ‖v‖, fun t ht => by
        have h1 := hR' (x + (-t) • v) ht.2
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at h1
        exact (le_div_iff₀ (norm_pos_iff.mpr hv_ne)).mpr h1⟩
      have ht₁_mem : sSup Ineg ∈ Ineg :=
        (isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop))).csSup_mem ⟨0, le_rfl, by simpa using hxK⟩ hIneg_bdd
      have ht₁_pos : 0 < sSup Ineg := lt_of_lt_of_le (half_pos hδpos) (le_csSup hIneg_bdd
        ⟨le_of_lt (half_pos hδpos), intrinsicInterior_subset (hδmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))⟩)
      have hy₂_front : x + (-sSup Ineg) • v ∈ intrinsicFrontier ℝ K := by
        rw [intrinsicFrontier_eq_sdiff hK.isClosed]
        refine ⟨ht₁_mem.2, fun hint => ?_⟩
        obtain ⟨η, hηpos, hηmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hint hv_mem
        have hmem : sSup Ineg + η / 2 ∈ Ineg := ⟨by linarith, by
          rw [neg_add, add_smul, ← add_assoc]
          exact intrinsicInterior_subset (hηmem (-(η / 2)) (by rw [abs_neg, abs_of_pos (half_pos hηpos)]; linarith))⟩
        linarith [le_csSup hIneg_bdd hmem]
      let s₁ := sSup Ipos; let t₁ := sSup Ineg
      have hx_comb : x = (t₁ / (s₁ + t₁)) • (x + s₁ • v) + (s₁ / (s₁ + t₁)) • (x + (-t₁) • v) := by
        have hpos : s₁ + t₁ ≠ 0 := by linarith
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have hc1 : t₁ / (s₁ + t₁) + s₁ / (s₁ + t₁) = 1 := by field_simp; ring
        have hc2 : t₁ / (s₁ + t₁) * s₁ + s₁ / (s₁ + t₁) * (-t₁) = 0 := by field_simp; ring
        calc x = (t₁ / (s₁ + t₁) + s₁ / (s₁ + t₁)) • x + (t₁ / (s₁ + t₁) * s₁ + s₁ / (s₁ + t₁) * (-t₁)) • v := by
              rw [hc1, hc2, one_smul, zero_smul, add_zero]
          _ = (t₁ / (s₁ + t₁)) • x + (t₁ / (s₁ + t₁) * s₁) • v +
              ((s₁ / (s₁ + t₁)) • x + (s₁ / (s₁ + t₁) * (-t₁)) • v) := by rw [add_smul, add_smul]; abel
      rw [hx_comb]
      have hpos : s₁ + t₁ ≠ 0 := by linarith
      exact convex_convexHull ℝ _ (hfront_sub hy₁_front) (hfront_sub hy₂_front)
        (div_nonneg (le_of_lt ht₁_pos) (by linarith)) (div_nonneg (le_of_lt hs₁_pos) (by linarith))
        (by field_simp [hpos]; ring)

/-- **Vertex-figure construction:** At any vertex `x` of a positive-dimensional polytope `K`,
there exist a cutting affine functional `ψ ≥ 0` on `K` (`ψ z = 0 ↔ z = x`) and `ε > 0` such that
the vertex figure `Q := {z ∈ K | ψ z = ε}` is a polytope whose vertices correspond bijectively
to edge neighbors `u` of `x` in `K` via `w = x + (ε / ψ u) • (u - x)`, and every edge of `Q`
lifts to a two-face of `K` containing `x` and the two corresponding neighbors `u₁, u₂` inside the
cone `x + ℝ≥0(u₁ - x) + ℝ≥0(u₂ - x)`. -/
private lemma exists_vertex_figure {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {x : E} (hx : IsVertex K x) :
    ∃ (ψ : E →ᵃ[ℝ] ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ z ∈ K, 0 ≤ ψ z) ∧
      (∀ z ∈ K, ψ z = 0 ↔ z = x) ∧
      (∀ v, IsVertex K v → v ≠ x → ε < ψ v) ∧
      let Q := {z ∈ K | ψ z = ε}
      IsPolytope Q ∧ Q.Nonempty ∧
      (∀ w, IsVertex Q w → ∃ u, IsEdgeNeighbor K x u ∧ w = x + (ε / ψ u) • (u - x)) ∧
      (∀ u, IsEdgeNeighbor K x u → IsVertex Q (x + (ε / ψ u) • (u - x))) ∧
      (∀ eQ, IsEdge Q eQ →
        ∃ F u₁ u₂, IsTwoFace K F ∧ IsEdgeNeighbor K x u₁ ∧ IsEdgeNeighbor K x u₂ ∧ u₁ ≠ u₂ ∧
          x ∈ F ∧ u₁ ∈ F ∧ u₂ ∈ F ∧
          x + (ε / ψ u₁) • (u₁ - x) ∈ eQ ∧ x + (ε / ψ u₂) • (u₂ - x) ∈ eQ ∧
          (∀ z ∈ F, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = x + a • (u₁ - x) + b • (u₂ - x))) := by
  classical
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim hd
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  obtain ⟨k, F, φ, hFφ, hKeq, hint_char, _⟩ := exists_facet_system_polytope hPoly hd
  let Ix : Finset (Fin k) := Finset.univ.filter (fun j => φ j x = 0)
  let Jx : Finset (Fin k) := Finset.univ.filter (fun j => 0 < φ j x)
  have hpart : ∀ j : Fin k, j ∈ Ix ∨ j ∈ Jx := fun j => by
    rcases eq_or_lt_of_le ((hFφ j).2.1 x hx.1) with h0 | hpos
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
  -- ψ(z) = ∑_{j ∈ Ix} φ j z
  let ψ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z => ∑ j ∈ Ix, φ j z
      linear := ∑ j ∈ Ix, (φ j).linear
      map_vadd' := fun z u => by
        simp only [vadd_eq_add, LinearMap.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          have := (φ j).map_vadd z u; simp only [vadd_eq_add] at this; exact this }
  have hψ_nn : ∀ z ∈ K, 0 ≤ ψ z := fun z hz => by
    change 0 ≤ ∑ j ∈ Ix, φ j z
    exact Finset.sum_nonneg fun j _ => (hFφ j).2.1 z hz
  have hψ_zero : ∀ z ∈ K, ψ z = 0 ↔ z = x := by
    intro z hz
    constructor
    · intro h0
      by_contra hzx
      obtain ⟨H, hH, hxH, hzH⟩ := exists_facet_mem_not_mem hPoly hd hx hz hzx
      -- Find j with F j = H? Use exists_facet_system: actually F enumerates ALL facets!
      -- Wait: from hFφ, H is cut out by some φ j? We know hKeq cuts out K, wait:
      -- Check directly using hKeq: if ∀ j ∈ Ix, φ j z = 0, then x + δ(x - z) ∈ K for small δ > 0!
      have hall0 : ∀ j ∈ Ix, φ j z = 0 := fun j hj => by
        have hle := Finset.single_le_sum (fun i _ => (hFφ i).2.1 z hz) hj
        have h0' : ∑ i ∈ Ix, φ i z = 0 := h0
        exact le_antisymm (by linarith) ((hFφ j).2.1 z hz)
      let sb : Fin k → ℝ := fun j => if 0 < φ j x then φ j x / (|φ j x - φ j z| + 1) else 1
      have hsb_pos : ∀ j, 0 < sb j := fun j => by
        dsimp only [sb]; split_ifs with h
        · exact div_pos h (by positivity)
        · exact zero_lt_one
      have hkne : (Finset.univ : Finset (Fin k)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hKspan : K = (affineSpan ℝ K : Set E) := by
          ext y
          constructor
          · exact fun hy => subset_affineSpan ℝ K hy
          · intro hy
            rw [hKeq]
            exact ⟨hy, fun j => False.elim ((Finset.eq_empty_iff_forall_notMem.mp hempty j) (Finset.mem_univ j))⟩
        -- K = affineSpan ℝ K is unbounded since dim ≥ 1, contradicting compactness!
        have hne_bot : vectorSpan ℝ K ≠ ⊥ := fun hbot => by
          have : affineDim K = 0 := by rw [affineDim, hbot, finrank_bot]
          omega
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨R, hR⟩ := hbody.2.1.isBounded.subset_closedBall x
        have hmem : x + ((R + 1) / ‖v‖) • v ∈ K := by
          rw [hKspan]; exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx.1)
            ((vectorSpan ℝ K).smul_mem _ hvK)
        have hR0 : 0 ≤ R := by
          have := hR hx.1; simp only [Metric.mem_closedBall, dist_self] at this; exact this
        have hle := hR hmem
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul] at hle
        rw [Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)] at hle
        linarith
      let δ := (Finset.univ.image sb : Finset ℝ).min' (hkne.image _) / 2
      have hδ_pos : 0 < δ := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image sb : Finset ℝ) _)
        dsimp only [δ]; rw [← hj]; exact half_pos (hsb_pos j)
      let y := x + δ • (x - z)
      have hyK : y ∈ K := by
        rw [hKeq]
        refine ⟨add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx.1)
          ((vectorSpan ℝ K).smul_mem δ (vsub_mem_vectorSpan ℝ hx.1 hz)), fun j => ?_⟩
        have h1 := (φ j).map_vadd x (δ • (x - z))
        have h2 := (φ j).map_vadd z (x - z)
        simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
        rw [add_comm (δ • (x - z)) x] at h1
        have hval : φ j y = φ j x + δ * (φ j x - φ j z) := by dsimp only [y]; nlinarith
        rw [hval]
        rcases hpart j with hjI | hjJ
        · have hx0 : φ j x = 0 := (Finset.mem_filter.mp hjI).2
          have hz0 : φ j z = 0 := hall0 j hjI
          rw [hx0, hz0]; norm_num
        · have hxpos : 0 < φ j x := (Finset.mem_filter.mp hjJ).2
          have hδlt : δ < sb j := by
            have hle := Finset.min'_le (Finset.univ.image sb : Finset ℝ) (sb j)
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            dsimp only [δ]; linarith [hsb_pos j]
          simp only [sb, if_pos hxpos] at hδlt
          have hmul : δ * (|φ j x - φ j z| + 1) < φ j x := (lt_div_iff₀ (by positivity)).mp hδlt
          have habs : -(φ j x - φ j z) ≤ |φ j x - φ j z| := neg_le_abs _
          nlinarith
      have hseg : x ∈ openSegment ℝ z y := by
        refine ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ_pos (by linarith), div_pos zero_lt_one (by linarith),
          by field_simp; ring, ?_⟩
        dsimp only [y]
        have hc1 : δ / (1 + δ) - 1 / (1 + δ) * δ = 0 := by field_simp; ring
        have hc2 : 1 / (1 + δ) + 1 / (1 + δ) * δ = 1 := by field_simp
        calc (δ / (1 + δ)) • z + (1 / (1 + δ)) • (x + δ • (x - z))
            = (δ / (1 + δ) - 1 / (1 + δ) * δ) • z + (1 / (1 + δ) + 1 / (1 + δ) * δ) • x := by
              rw [smul_add, smul_smul, smul_sub, sub_smul, add_smul]; abel
          _ = x := by rw [hc1, hc2, zero_smul, zero_add, one_smul]
      exact hzx (hx.2 hz hyK hseg)
    · intro hzx; rw [hzx]
      change ∑ j ∈ Ix, φ j x = 0
      exact Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
  -- Choose ε > 0 strictly smaller than ψ on all other vertices AND strictly smaller than ψ on
  -- the compact set B_far = {z ∈ K | ∃ j ∈ Jx, φ j z = 0}!
  have ⟨S, hKS⟩ := hPoly
  have hVfin : {v | IsVertex K v}.Finite :=
    S.finite_toSet.subset fun v hv => extremePoints_convexHull_subset (hKS ▸ hv)
  have hVother_ne : {v | IsVertex K v ∧ v ≠ x}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hVsub : {v | IsVertex K v} ⊆ {x} := fun v hv => by
      by_contra hne
      have hm : v ∈ {w | IsVertex K w ∧ w ≠ x} := ⟨hv, hne⟩
      rw [hempty] at hm; exact hm
    have hKsub : K ⊆ {x} := by
      rw [hPoly.eq_convexHull_extremePoints]
      exact convexHull_min hVsub (convex_singleton x)
    have hKeqx : K = {x} := Set.Subset.antisymm hKsub (Set.singleton_subset_iff.mpr hx.1)
    have : affineDim K = 0 := by rw [hKeqx, affineDim, vectorSpan_singleton, finrank_bot]
    omega
  have hVother_fin : {v | IsVertex K v ∧ v ≠ x}.Finite := hVfin.subset fun _ h => h.1
  let Vother := hVother_fin.toFinset
  have hVother_fin_ne : Vother.Nonempty := by
    obtain ⟨v, hv⟩ := hVother_ne
    exact ⟨v, hVother_fin.mem_toFinset.mpr hv⟩
  let δV : ℝ := (Vother.image ψ : Finset ℝ).min' (hVother_fin_ne.image _)
  have hδV_pos : 0 < δV := by
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (Vother.image ψ : Finset ℝ) _)
    have hv' : IsVertex K v ∧ v ≠ x := hVother_fin.mem_toFinset.mp hv
    have hpos : 0 < ψ v := lt_of_le_of_ne (hψ_nn v hv'.1.1) (Ne.symm fun h0 => hv'.2 ((hψ_zero v hv'.1.1).mp h0))
    dsimp only [δV]; rw [← hEq]; exact hpos
  let Bfar : Set E := ⋃ j ∈ Jx, F j
  have hBfar_comp : IsCompact Bfar := Jx.isCompact_biUnion fun j _ =>
    ((hFφ j).1.isPolytope hPoly).isCompact
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < δV ∧ ∀ z ∈ Bfar, ε < ψ z := by
    by_cases hBne : Bfar.Nonempty
    · obtain ⟨z₀, hz₀B, hz₀min⟩ := hBfar_comp.exists_isMinOn hBne ψ.continuous_of_finiteDimensional.continuousOn
      rcases Set.mem_iUnion₂.mp hz₀B with ⟨j, hjJ, hz₀F⟩
      have hz₀K : z₀ ∈ K := (hFφ j).1.1 hz₀F
      have hz₀_ne : z₀ ≠ x := fun h => by
        have h0 : φ j x = 0 := h ▸ ((hFφ j).2.2 ▸ hz₀F).2
        linarith [(Finset.mem_filter.mp hjJ).2]
      have hψz₀_pos : 0 < ψ z₀ :=
        lt_of_le_of_ne (hψ_nn z₀ hz₀K) (Ne.symm fun h0 => hz₀_ne ((hψ_zero z₀ hz₀K).mp h0))
      refine ⟨min δV (ψ z₀) / 2, half_pos (lt_min hδV_pos hψz₀_pos), ?_, fun z hz => ?_⟩
      · exact lt_of_lt_of_le (half_lt_self (lt_min hδV_pos hψz₀_pos)) (min_le_left _ _)
      · have hle := hz₀min hz
        exact lt_of_lt_of_le (lt_of_lt_of_le (half_lt_self (lt_min hδV_pos hψz₀_pos)) (min_le_right _ _)) hle
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      exact ⟨δV / 2, half_pos hδV_pos, half_lt_self hδV_pos, fun z hz => by rw [hBne] at hz; exact hz.elim⟩
  obtain ⟨ε, hε_pos, hε_lt_V, hε_lt_Bfar⟩ := hε_ex
  have hε_lt_verts : ∀ v, IsVertex K v → v ≠ x → ε < ψ v := fun v hv hne => by
    have hle : δV ≤ ψ v := Finset.min'_le (Vother.image ψ : Finset ℝ) _
      (Finset.mem_image.mpr ⟨v, hVother_fin.mem_toFinset.mpr ⟨hv, hne⟩, rfl⟩)
    linarith
  let Q : Set E := {z ∈ K | ψ z = ε}
  have hQ_pos_Jx : ∀ z ∈ Q, ∀ j ∈ Jx, 0 < φ j z := by
    intro z hzQ j hjJ
    rcases eq_or_lt_of_le ((hFφ j).2.1 z hzQ.1) with h0 | hpos
    · exfalso
      have hzB : z ∈ Bfar := Set.mem_iUnion₂.mpr ⟨j, hjJ, (hFφ j).2.2 ▸ ⟨hzQ.1, h0.symm⟩⟩
      linarith [hε_lt_Bfar z hzB, hzQ.2]
    · exact hpos
  have hQ_ne : Q.Nonempty := by
    obtain ⟨v, hv, hne⟩ := hVother_ne
    have hψv : ε < ψ v := hε_lt_verts v hv hne
    let s := ε / ψ v
    have hs0 : 0 ≤ s := div_nonneg (le_of_lt hε_pos) (by linarith)
    have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt hψv)
    refine ⟨(1 - s) • x + s • v, hbody.1 hx.1 hv.1 (sub_nonneg.mpr hs1) hs0 (by ring), ?_⟩
    have hline : (1 - s) • x + s • v = AffineMap.lineMap x v s := by rw [AffineMap.lineMap_apply_module]
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
    simp only [smul_eq_mul, mul_zero, zero_add, s, div_mul_cancel₀ _ (by linarith : ψ v ≠ 0)]
  have hQ_body : IsConvexBody Q :=
    ⟨fun a ha b hb s t hs ht hst => ⟨hbody.1 ha.1 hb.1 hs ht hst, by
        have hs' : s = 1 - t := by linarith
        have hline : s • a + t • b = AffineMap.lineMap a b t := by rw [AffineMap.lineMap_apply_module, hs']
        rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs', ha.2, hb.2]
        simp only [smul_eq_mul]; nlinarith⟩,
      hbody.2.1.inter_right (isClosed_singleton.preimage ψ.continuous_of_finiteDimensional), hQ_ne⟩
  -- Key correspondence 1: Every extreme point w of Q lies on an edge [x, u] of K!
  have hQ_vert_to_edge : ∀ w, IsVertex Q w → ∃ u, IsEdgeNeighbor K x u ∧ w = x + (ε / ψ u) • (u - x) := by
    intro w hwQ
    let Iw : Finset (Fin k) := Ix.filter (fun j => φ j w = 0)
    let χw : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z => ∑ j ∈ Iw, φ j z
        linear := ∑ j ∈ Iw, (φ j).linear
        map_vadd' := fun z u => by
          simp only [vadd_eq_add, LinearMap.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by
            have := (φ j).map_vadd z u; simp only [vadd_eq_add] at this; exact this }
    let Ew : Set E := {z ∈ K | χw z = 0}
    have hχw_nn : ∀ z ∈ K, 0 ≤ χw z := fun z hz => by
      change 0 ≤ ∑ j ∈ Iw, φ j z
      exact Finset.sum_nonneg fun j _ => (hFφ j).2.1 z hz
    have hEw_char : ∀ z ∈ K, z ∈ Ew ↔ ∀ j ∈ Iw, φ j z = 0 := fun z hz => by
      constructor
      · intro h0 j hj
        have hle := Finset.single_le_sum (fun i _ => (hFφ i).2.1 z hz) hj
        have h0' : ∑ i ∈ Iw, φ i z = 0 := h0.2
        exact le_antisymm (by linarith) ((hFφ j).2.1 z hz)
      · intro hall; exact ⟨hz, by change ∑ j ∈ Iw, φ j z = 0; exact Finset.sum_eq_zero hall⟩
    have hxEw : x ∈ Ew := (hEw_char x hx.1).mpr fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hwEw : w ∈ Ew := (hEw_char w hwQ.1.1).mpr fun j hj => (Finset.mem_filter.mp hj).2
    have hwx : w ≠ x := fun h => by linarith [(hψ_zero x hx.1).mpr rfl, h ▸ hwQ.1.2]
    have hEw_exp : IsExposedFace K Ew := ⟨fun _ hz => hz.1, ⟨x, hxEw⟩, χw, hχw_nn, rfl⟩
    have hEw_dim_ge1 : 1 ≤ affineDim Ew := by
      by_contra h0; push Not at h0
      have hbot : vectorSpan ℝ Ew = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h0)
      have hmem : w - x ∈ vectorSpan ℝ Ew := vsub_mem_vectorSpan ℝ hwEw hxEw
      rw [hbot, Submodule.mem_bot] at hmem
      exact hwx (sub_eq_zero.mp hmem)
    -- Show affineDim Ew = 1 (otherwise vectorSpan ℝ Ew ∩ ker ψ.linear ≠ ⊥, contradicting IsVertex Q w!)
    have hEw_dim1 : affineDim Ew = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ affineDim Ew := by omega
      have hker_ne : (vectorSpan ℝ Ew ⊓ LinearMap.ker ψ.linear) ≠ ⊥ := by
        intro hbot
        let ψr : vectorSpan ℝ Ew →ₗ[ℝ] ℝ := ψ.linear.domRestrict (vectorSpan ℝ Ew)
        have hker0 : LinearMap.ker ψr = ⊥ := by
          rw [eq_bot_iff]; rintro ⟨u, hu⟩ h0
          rw [LinearMap.mem_ker] at h0
          have : u ∈ (vectorSpan ℝ Ew ⊓ LinearMap.ker ψ.linear) := ⟨hu, h0⟩
          rw [hbot, Submodule.mem_bot] at this; exact Subtype.ext this
        have hrn := LinearMap.finrank_range_add_finrank_ker ψr
        rw [hker0, finrank_bot, add_zero] at hrn
        have hle1 : Module.finrank ℝ (LinearMap.range ψr) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψr)
        change 2 ≤ Module.finrank ℝ (vectorSpan ℝ Ew) at hge2
        omega
      obtain ⟨u, ⟨huEw, huψ⟩, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have huK : u ∈ vectorSpan ℝ K := vectorSpan_mono ℝ hEw_exp.1 huEw
      -- For every j ∈ Iw, (φ j).linear u = 0; for every j ∉ Iw, φ j w > 0!
      have hu_Iw : ∀ j ∈ Iw, (φ j).linear u = 0 := fun j hj =>
        affineMap_linear_eq_zero_of_const_on (F := Ew) (c := 0) (fun z hz => (hEw_char z hz.1).mp hz j hj) u huEw
      have hw_notIw : ∀ j : Fin k, j ∉ Iw → 0 < φ j w := fun j hj => by
        rcases hpart j with hjI | hjJ
        · rcases eq_or_lt_of_le ((hFφ j).2.1 w hwQ.1.1) with h0 | hpos
          · exfalso; exact hj (Finset.mem_filter.mpr ⟨hjI, h0.symm⟩)
          · exact hpos
        · exact hQ_pos_Jx w hwQ.1 j hjJ
      let sb : Fin k → ℝ := fun j => if j ∉ Iw then φ j w / (|(φ j).linear u| + 1) else 1
      have hsb_pos : ∀ j, 0 < sb j := fun j => by
        dsimp only [sb]; split_ifs with h
        · exact zero_lt_one
        · exact div_pos (hw_notIw j h) (by positivity)
      have hkne : (Finset.univ : Finset (Fin k)).Nonempty := by
        obtain ⟨H₀, hH₀⟩ := exists_facet_of_one_le_affineDim hPoly hd
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hKspan : K = (affineSpan ℝ K : Set E) := by
          ext y
          constructor
          · exact fun hy => subset_affineSpan ℝ K hy
          · intro hy
            rw [hKeq]
            exact ⟨hy, fun j => False.elim ((Finset.eq_empty_iff_forall_notMem.mp hempty j) (Finset.mem_univ j))⟩
        exact hH₀.2.2.1 (by
          rcases hH₀.2.2.2.1 with ⟨φ0, hφ0_nn, hH0_eq⟩
          obtain ⟨q, hqK, hqH⟩ : ∃ q ∈ K, q ∉ H₀ := by
            by_contra hall; push Not at hall; exact hH₀.2.2.1 (Set.Subset.antisymm hH₀.1 hall)
          obtain ⟨p0, hp0H⟩ := hH₀.2.1
          have hmem : p0 - (q - p0) ∈ K := by
            rw [hKspan, sub_eq_add_neg]
            exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K (hH₀.1 hp0H))
              ((vectorSpan ℝ K).neg_mem (vsub_mem_vectorSpan ℝ hqK (hH₀.1 hp0H)))
          have h1 := φ0.map_vadd p0 (-(q - p0)); have h2 := φ0.map_vadd p0 (q - p0)
          simp only [vadd_eq_add, map_neg, sub_add_cancel, (hH0_eq ▸ hp0H).2, add_zero] at h1 h2
          rw [add_comm (-(q - p0)) p0, ← sub_eq_add_neg] at h1
          have hqpos : 0 < φ0 q := lt_of_le_of_ne (hφ0_nn q hqK) (Ne.symm fun h0 => hqH (hH0_eq ▸ ⟨hqK, h0⟩))
          linarith [hφ0_nn _ hmem])
      let η := (Finset.univ.image sb : Finset ℝ).min' (hkne.image _) / 2
      have hη_pos : 0 < η := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image sb : Finset ℝ) _)
        dsimp only [η]; rw [← hj]; exact half_pos (hsb_pos j)
      have hmemQ : ∀ s : ℝ, |s| = η → w + s • u ∈ Q := by
        intro s hs
        have hspan : w + s • u ∈ affineSpan ℝ K :=
          add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hwQ.1.1) ((vectorSpan ℝ K).smul_mem s huK)
        refine ⟨hKeq ▸ ⟨hspan, fun j => ?_⟩, ?_⟩
        · have h1 := (φ j).map_vadd w (s • u)
          simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
          rw [add_comm (s • u) w] at h1; rw [h1]
          by_cases hj : j ∈ Iw
          · rw [hu_Iw j hj, (Finset.mem_filter.mp hj).2]; norm_num
          · have hηlt : η < sb j := by
              have hle := Finset.min'_le (Finset.univ.image sb : Finset ℝ) (sb j)
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
              dsimp only [η]; linarith [hsb_pos j]
            simp only [sb, if_pos hj] at hηlt
            have hmul : η * (|(φ j).linear u| + 1) < φ j w := (lt_div_iff₀ (by positivity)).mp hηlt
            have habs : |s * (φ j).linear u| ≤ η * |(φ j).linear u| := by rw [abs_mul, hs]
            linarith [(abs_le.mp habs).1]
        · have h1 := ψ.map_vadd w (s • u)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, LinearMap.mem_ker.mp huψ, mul_zero, zero_add] at h1
          rw [add_comm (s • u) w] at h1; rw [h1, hwQ.1.2]
      have haQ : w + η • u ∈ Q := hmemQ η (abs_of_pos hη_pos)
      have hbQ : w + (-η) • u ∈ Q := hmemQ (-η) (by rw [abs_neg, abs_of_pos hη_pos])
      have hseg : w ∈ openSegment ℝ (w + η • u) (w + (-η) • u) :=
        ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have hEq := hwQ.2 haQ hbQ hseg
      have h0 : η • u = 0 := add_left_cancel (by simpa using hEq : w + η • u = w + 0)
      exact hu0 ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hη_pos))
    -- Ew is an edge of K containing x and w!
    have hEw_edge : IsEdge K Ew := ⟨hEw_exp.1, hEw_exp.2.1, hEw_exp.2.2, hEw_dim1⟩
    obtain ⟨a, b, hab, hva, hvb, hEw_hull, hEw_verts⟩ :=
      edge_eq_convexHull_two_vertices (hEw_exp.isPolytope hPoly) hEw_dim1
    have hx_vertEw : IsVertex Ew x := ⟨hxEw, fun u₁ hu₁ u₂ hu₂ hseg => hx.2 (hEw_exp.1 hu₁) (hEw_exp.1 hu₂) hseg⟩
    have hx_ab : x ∈ ({a, b} : Set E) := hEw_verts ▸ hx_vertEw
    have hother : ∃ u, IsEdgeNeighbor K x u ∧ Ew = convexHull ℝ ({x, u} : Set E) := by
      rcases hx_ab with rfl | rfl
      · exact ⟨b, ⟨hx, hEw_exp.isVertex_of_isVertex hvb, hab, Ew, hEw_edge, hxEw, hvb.1⟩, hEw_hull⟩
      · exact ⟨a, ⟨hx, hEw_exp.isVertex_of_isVertex hva, hab.symm, Ew, hEw_edge, hxEw, hva.1⟩,
          by rw [Set.pair_comm]; exact hEw_hull⟩
    obtain ⟨u, hxu, hEw_xu⟩ := hother
    have hw_seg : w ∈ segment ℝ x u := by rw [← convexHull_pair, ← hEw_xu]; exact hwEw
    rcases hw_seg with ⟨s, r, hs, hr, hsr, hcomb⟩
    have hψu_pos : 0 < ψ u := lt_of_le_of_ne (hψ_nn u hxu.2.1.1)
      (Ne.symm fun h0 => hxu.2.2.1.symm ((hψ_zero u hxu.2.1.1).mp h0))
    have hr_eq : r = ε / ψ u := by
      have hs' : s = 1 - r := by linarith
      have hline : s • x + r • u = AffineMap.lineMap x u r := by rw [AffineMap.lineMap_apply_module, hs']
      have hψw : ψ w = r * ψ u := by
        rw [← hcomb, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
        simp only [smul_eq_mul, mul_zero, zero_add]
      rw [hwQ.1.2] at hψw
      exact (eq_div_iff (ne_of_gt hψu_pos)).mpr hψw.symm
    refine ⟨u, hxu, ?_⟩
    have hs' : s = 1 - r := by linarith
    rw [← hcomb, hs', hr_eq]; module
  -- Key correspondence 2: Every edge neighbor u of x gives an extreme point x + (ε / ψ u) • (u - x) of Q!
  have hedge_to_Q_vert : ∀ u, IsEdgeNeighbor K x u → IsVertex Q (x + (ε / ψ u) • (u - x)) := by
    intro u hxu
    obtain ⟨e, heEdge, hxe, hue⟩ := hxu.2.2.2
    rcases heEdge.2.2.1 with ⟨χ, hχ_nn, he_eq⟩
    have hψu_gt : ε < ψ u := hε_lt_verts u hxu.2.1 hxu.2.2.1.symm
    let r := ε / ψ u
    have hr0 : 0 < r := div_pos hε_pos (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hψu_gt
    let w := x + r • (u - x)
    have hw_comb : w = (1 - r) • x + r • u := by dsimp only [w]; module
    have hwK : w ∈ K := hw_comb ▸ hbody.1 hx.1 hxu.2.1.1 (le_of_lt (sub_pos.mpr hr1)) (le_of_lt hr0) (by ring)
    have hψw : ψ w = ε := by
      have hline : (1 - r) • x + r • u = AffineMap.lineMap x u r := by rw [AffineMap.lineMap_apply_module]
      rw [hw_comb, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
      simp only [smul_eq_mul, mul_zero, zero_add, r, div_mul_cancel₀ _ (by linarith : ψ u ≠ 0)]
    have hwe : w ∈ e := by
      have hχx : χ x = 0 := ((Set.ext_iff.mp he_eq x).mp hxe).2
      have hχu : χ u = 0 := ((Set.ext_iff.mp he_eq u).mp hue).2
      rw [he_eq]; refine ⟨hwK, ?_⟩
      have hline : (1 - r) • x + r • u = AffineMap.lineMap x u r := by rw [AffineMap.lineMap_apply_module]
      rw [hw_comb, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hχx, hχu]; simp
    refine ⟨⟨hwK, hψw⟩, fun a haQ b hbQ hseg => ?_⟩
    rcases hseg with ⟨p, q, hp, hq, hpq, hcomb⟩
    have hp' : p = 1 - q := by linarith
    have hline : p • a + q • b = AffineMap.lineMap a b q := by rw [AffineMap.lineMap_apply_module, hp']
    have hχw : χ w = 0 := ((Set.ext_iff.mp he_eq w).mp hwe).2
    have hχlin : χ w = p * χ a + q * χ b := by
      have hcomb' : p • a + q • b = w := hcomb
      rw [← hcomb', hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hp']; simp only [smul_eq_mul]
    have hχa : χ a = 0 := by
      have h1 : 0 ≤ p * χ a := mul_nonneg (le_of_lt hp) (hχ_nn a haQ.1)
      have h2 : 0 ≤ q * χ b := mul_nonneg (le_of_lt hq) (hχ_nn b hbQ.1)
      exact (mul_eq_zero.mp (by linarith : p * χ a = 0)).resolve_left (ne_of_gt hp)
    have hae : a ∈ e := he_eq ▸ ⟨haQ.1, hχa⟩
    -- Since e = segment ℝ x u and ψ a = ε = ψ w with ψ x = 0 < ψ u, a = w!
    have heExp : IsExposedFace K e := ⟨heEdge.1, heEdge.2.1, heEdge.2.2.1⟩
    obtain ⟨v₁, v₂, hv12, hv₁, hv₂, he_hull, he_verts⟩ :=
      edge_eq_convexHull_two_vertices (heExp.isPolytope hPoly) heEdge.2.2.2
    have hx_ve : IsVertex e x := ⟨hxe, fun y₁ hy₁ y₂ hy₂ hsg => hx.2 (heEdge.1 hy₁) (heEdge.1 hy₂) hsg⟩
    have hu_ve : IsVertex e u := ⟨hue, fun y₁ hy₁ y₂ hy₂ hsg => hxu.2.1.2 (heEdge.1 hy₁) (heEdge.1 hy₂) hsg⟩
    have hpair_eq : ({v₁, v₂} : Set E) = {x, u} := by
      have h1 : x ∈ ({v₁, v₂} : Set E) := he_verts ▸ hx_ve
      have h2 : u ∈ ({v₁, v₂} : Set E) := he_verts ▸ hu_ve
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hxu.2.2.1
      · rfl
      · exact Set.pair_comm u x
      · exact absurd rfl hxu.2.2.1
    have ha_seg : a ∈ segment ℝ x u := by rw [← convexHull_pair, ← hpair_eq, ← he_hull]; exact hae
    rcases ha_seg with ⟨s', r', _, _, hsr', ha_comb⟩
    have hs'' : s' = 1 - r' := by linarith
    have hline2 : s' • x + r' • u = AffineMap.lineMap x u r' := by rw [AffineMap.lineMap_apply_module, hs'']
    have hψa : ψ a = r' * ψ u := by
      rw [← ha_comb, hline2, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
      simp only [smul_eq_mul, mul_zero, zero_add]
    have hr'_eq : r' = r := by
      rw [haQ.2] at hψa
      exact (eq_div_iff (by linarith : ψ u ≠ 0)).mpr hψa.symm
    rw [← ha_comb, hs'', hr'_eq, ← hw_comb]
  -- Hence Q has finitely many extreme points, so Q is a polytope!
  have hQ_poly : IsPolytope Q := by
    have hV_Q_fin : (Set.extremePoints ℝ Q).Finite := by
      have hsub : Set.extremePoints ℝ Q ⊆ (fun u => x + (ε / ψ u) • (u - x)) '' {v | IsVertex K v} := by
        intro w hw
        obtain ⟨u, hxu, rfl⟩ := hQ_vert_to_edge w hw
        exact ⟨u, hxu.2.1, rfl⟩
      exact (hVfin.image _).subset hsub
    refine ⟨hV_Q_fin.toFinset, ?_⟩
    rw [hV_Q_fin.coe_toFinset]
    exact isConvexBody_eq_convexHull_extremePoints' hQ_body
  -- Key correspondence 3: Every edge eQ of Q lifts to a two-face F of K in the cone x + ℝ≥0(u₁-x) + ℝ≥0(u₂-x)!
  have hedge_lift : ∀ eQ, IsEdge Q eQ →
      ∃ F u₁ u₂, IsTwoFace K F ∧ IsEdgeNeighbor K x u₁ ∧ IsEdgeNeighbor K x u₂ ∧ u₁ ≠ u₂ ∧
        x ∈ F ∧ u₁ ∈ F ∧ u₂ ∈ F ∧
        x + (ε / ψ u₁) • (u₁ - x) ∈ eQ ∧ x + (ε / ψ u₂) • (u₂ - x) ∈ eQ ∧
        (∀ z ∈ F, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = x + a • (u₁ - x) + b • (u₂ - x)) := by
    intro eQ heQ
    have heQ_exp : IsExposedFace Q eQ := ⟨heQ.1, heQ.2.1, heQ.2.2.1⟩
    obtain ⟨w₁, w₂, hw12, hw₁_eQ, hw₂_eQ, heQ_hull, _⟩ :=
      edge_eq_convexHull_two_vertices (heQ_exp.isPolytope hQ_poly) heQ.2.2.2
    have hw₁Q : IsVertex Q w₁ := heQ_exp.isVertex_of_isVertex hw₁_eQ
    have hw₂Q : IsVertex Q w₂ := heQ_exp.isVertex_of_isVertex hw₂_eQ
    obtain ⟨u₁, hxu₁, hw₁_eq⟩ := hQ_vert_to_edge w₁ hw₁Q
    obtain ⟨u₂, hxu₂, hw₂_eq⟩ := hQ_vert_to_edge w₂ hw₂Q
    have hu12 : u₁ ≠ u₂ := fun h => hw12 (by rw [hw₁_eq, hw₂_eq, h])
    -- Pick midpoint m = (w₁ + w₂)/2 ∈ relint eQ and take all facets in Ix vanishing at m!
    let m : E := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
    have hm_eQ : m ∈ eQ := heQ_hull ▸ convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl rfl))
      (subset_convexHull ℝ _ (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
    have hmQ : m ∈ Q := heQ.1 hm_eQ
    let Im : Finset (Fin k) := Ix.filter (fun j => φ j m = 0)
    let χm : E →ᵃ[ℝ] ℝ :=
      { toFun := fun z => ∑ j ∈ Im, φ j z
        linear := ∑ j ∈ Im, (φ j).linear
        map_vadd' := fun z u => by
          simp only [vadd_eq_add, LinearMap.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by
            have := (φ j).map_vadd z u; simp only [vadd_eq_add] at this; exact this }
    let Fm : Set E := {z ∈ K | χm z = 0}
    have hχm_nn : ∀ z ∈ K, 0 ≤ χm z := fun z hz => by
      change 0 ≤ ∑ j ∈ Im, φ j z
      exact Finset.sum_nonneg fun j _ => (hFφ j).2.1 z hz
    have hFm_char : ∀ z ∈ K, z ∈ Fm ↔ ∀ j ∈ Im, φ j z = 0 := fun z hz => by
      constructor
      · intro h0 j hj
        have hle := Finset.single_le_sum (fun i _ => (hFφ i).2.1 z hz) hj
        have h0' : ∑ i ∈ Im, φ i z = 0 := h0.2
        exact le_antisymm (by linarith) ((hFφ j).2.1 z hz)
      · intro hall; exact ⟨hz, by change ∑ j ∈ Im, φ j z = 0; exact Finset.sum_eq_zero hall⟩
    have hxFm : x ∈ Fm := (hFm_char x hx.1).mpr fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hmFm : m ∈ Fm := (hFm_char m hmQ.1).mpr fun j hj => (Finset.mem_filter.mp hj).2
    have hFm_exp : IsExposedFace K Fm := ⟨fun _ hz => hz.1, ⟨x, hxFm⟩, χm, hχm_nn, rfl⟩
    -- Both w₁, w₂ (hence u₁, u₂) lie in Fm!
    have hw₁₂_Fm : w₁ ∈ Fm ∧ w₂ ∈ Fm := by
      have hboth : ∀ j ∈ Im, φ j w₁ = 0 ∧ φ j w₂ = 0 := fun j hj => by
        have hmj0 : φ j m = 0 := (Finset.mem_filter.mp hj).2
        have hline : m = AffineMap.lineMap w₁ w₂ (1 / 2 : ℝ) := by
          dsimp only [m]; rw [AffineMap.lineMap_apply_module]; norm_num
        have hlin : φ j m = (1 / 2 : ℝ) * φ j w₁ + (1 / 2 : ℝ) * φ j w₂ := by
          rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; norm_num
        have h1 := (hFφ j).2.1 w₁ hw₁Q.1.1; have h2 := (hFφ j).2.1 w₂ hw₂Q.1.1
        exact ⟨by linarith, by linarith⟩
      exact ⟨(hFm_char w₁ hw₁Q.1.1).mpr fun j hj => (hboth j hj).1,
        (hFm_char w₂ hw₂Q.1.1).mpr fun j hj => (hboth j hj).2⟩
    have hu₁_Fm : u₁ ∈ Fm := by
      refine (hFm_char u₁ hxu₁.2.1.1).mpr fun j hj => ?_
      have hx0 : φ j x = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hw0 : φ j w₁ = 0 := (hFm_char w₁ hw₁Q.1.1).mp hw₁₂_Fm.1 j hj
      have hψu₁ : 0 < ψ u₁ := lt_trans hε_pos (hε_lt_verts u₁ hxu₁.2.1 hxu₁.2.2.1.symm)
      have h1 := (φ j).map_vadd x ((ε / ψ u₁) • (u₁ - x))
      have h2 := (φ j).map_vadd x (u₁ - x)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hx0, add_zero] at h1 h2
      rw [add_comm ((ε / ψ u₁) • (u₁ - x)) x, ← hw₁_eq, hw0] at h1
      have hpos_r : 0 < ε / ψ u₁ := div_pos hε_pos hψu₁
      have : (φ j).linear (u₁ - x) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hpos_r)
      linarith
    have hu₂_Fm : u₂ ∈ Fm := by
      refine (hFm_char u₂ hxu₂.2.1.1).mpr fun j hj => ?_
      have hx0 : φ j x = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hw0 : φ j w₂ = 0 := (hFm_char w₂ hw₂Q.1.1).mp hw₁₂_Fm.2 j hj
      have hψu₂ : 0 < ψ u₂ := lt_trans hε_pos (hε_lt_verts u₂ hxu₂.2.1 hxu₂.2.2.1.symm)
      have h1 := (φ j).map_vadd x ((ε / ψ u₂) • (u₂ - x))
      have h2 := (φ j).map_vadd x (u₂ - x)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hx0, add_zero] at h1 h2
      rw [add_comm ((ε / ψ u₂) • (u₂ - x)) x, ← hw₂_eq, hw0] at h1
      have hpos_r : 0 < ε / ψ u₂ := div_pos hε_pos hψu₂
      have : (φ j).linear (u₂ - x) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hpos_r)
      linarith
    -- Crucial: Fm ∩ Q = eQ! (Otherwise some point z ∈ Fm ∩ Q \ eQ has a line from m in Fm ∩ Q
    -- staying in Q on both sides of m, contradicting that eQ is an exposed face of Q!)
    have hFm_inter_Q : Fm ∩ Q = eQ := by
      apply Set.Subset.antisymm _ (fun z hz => by
        refine ⟨?_, heQ.1 hz⟩
        rw [heQ_hull, convexHull_pair] at hz
        rcases hz with ⟨s, r, hs, hr, hsr, rfl⟩
        exact (hFm_exp.isPolytope hPoly).convex hw₁₂_Fm.1 hw₁₂_Fm.2 hs hr hsr)
      intro z ⟨hzFm, hzQ⟩
      rcases heQ.2.2.1 with ⟨γ, hγ_nn, heQ_eq⟩
      suffices γ z = 0 from heQ_eq ▸ ⟨hzQ, this⟩
      by_contra hne0
      have hγz_pos : 0 < γ z := lt_of_le_of_ne (hγ_nn z hzQ) (Ne.symm hne0)
      have hγm0 : γ m = 0 := (heQ_eq ▸ hm_eQ).2
      -- Move slightly from m in direction -(z - m): stays in Fm ∩ Q, yet γ < 0!
      have hzm_K : z - m ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hzQ.1 hmQ.1
      have hzm_ψ : ψ.linear (z - m) = 0 := by
        have h1 := ψ.map_vadd m (z - m); simp only [vadd_eq_add, sub_add_cancel, hzQ.2, hmQ.2] at h1; linarith
      have hm_notIm : ∀ j : Fin k, j ∉ Im → 0 < φ j m := fun j hj => by
        rcases hpart j with hjI | hjJ
        · rcases eq_or_lt_of_le ((hFφ j).2.1 m hmQ.1) with h0 | hpos
          · exfalso; exact hj (Finset.mem_filter.mpr ⟨hjI, h0.symm⟩)
          · exact hpos
        · exact hQ_pos_Jx m hmQ j hjJ
      let sb : Fin k → ℝ := fun j => if j ∉ Im then φ j m / (|(φ j).linear (z - m)| + 1) else 1
      have hsb_pos : ∀ j, 0 < sb j := fun j => by
        dsimp only [sb]; split_ifs with h
        · exact zero_lt_one
        · exact div_pos (hm_notIm j h) (by positivity)
      have hkne : (Finset.univ : Finset (Fin k)).Nonempty := by
        obtain ⟨H₀, hH₀⟩ := exists_facet_of_one_le_affineDim hPoly hd
        -- Nonempty since K is compact and dim ≥ 1
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hKspan : K = (affineSpan ℝ K : Set E) := by
          ext y
          constructor
          · exact fun hy => subset_affineSpan ℝ K hy
          · intro hy
            rw [hKeq]
            exact ⟨hy, fun j => False.elim ((Finset.eq_empty_iff_forall_notMem.mp hempty j) (Finset.mem_univ j))⟩
        have hne_bot : vectorSpan ℝ K ≠ ⊥ := fun hbot => by
          have : affineDim K = 0 := by rw [affineDim, hbot, finrank_bot]
          omega
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨R, hR⟩ := hbody.2.1.isBounded.subset_closedBall x
        have hmem : x + ((R + 1) / ‖v‖) • v ∈ K := by
          rw [hKspan]; exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx.1)
            ((vectorSpan ℝ K).smul_mem _ hvK)
        have hR0 : 0 ≤ R := by
          have := hR hx.1; simp only [Metric.mem_closedBall, dist_self] at this; exact this
        have hle := hR hmem
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul] at hle
        rw [Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)] at hle
        linarith
      let η := (Finset.univ.image sb : Finset ℝ).min' (hkne.image _) / 2
      have hη_pos : 0 < η := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image sb : Finset ℝ) _)
        dsimp only [η]; rw [← hj]; exact half_pos (hsb_pos j)
      let y := m + (-η) • (z - m)
      have hyQ : y ∈ Q := by
        refine ⟨hKeq ▸ ⟨add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hmQ.1)
          ((vectorSpan ℝ K).smul_mem (-η) hzm_K), fun j => ?_⟩, ?_⟩
        · have h1 := (φ j).map_vadd m ((-η) • (z - m))
          simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
          rw [add_comm ((-η) • (z - m)) m] at h1; dsimp only [y]; rw [h1]
          by_cases hj : j ∈ Im
          · have h2 := (φ j).map_vadd m (z - m)
            simp only [vadd_eq_add, sub_add_cancel, (hFm_char z hzFm.1).mp hzFm j hj,
              (Finset.mem_filter.mp hj).2, add_zero] at h2
            have h20 : (φ j).linear (z - m) = 0 := by linarith
            rw [h20, (Finset.mem_filter.mp hj).2]; norm_num
          · have hηlt : η < sb j := by
              have hle := Finset.min'_le (Finset.univ.image sb : Finset ℝ) (sb j)
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
              dsimp only [η]; linarith [hsb_pos j]
            simp only [sb, if_pos hj] at hηlt
            have hmul : η * (|(φ j).linear (z - m)| + 1) < φ j m := (lt_div_iff₀ (by positivity)).mp hηlt
            have habs : (φ j).linear (z - m) ≤ |(φ j).linear (z - m)| := le_abs_self _
            nlinarith
        · have h1 := ψ.map_vadd m ((-η) • (z - m))
          simp only [vadd_eq_add, map_smul, smul_eq_mul, hzm_ψ, mul_zero, zero_add] at h1
          rw [add_comm ((-η) • (z - m)) m] at h1; dsimp only [y]; rw [h1, hmQ.2]
      have hγy : γ y < 0 := by
        have h1 := γ.map_vadd m ((-η) • (z - m))
        have h2 := γ.map_vadd m (z - m)
        simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, hγm0, add_zero] at h1 h2
        rw [add_comm ((-η) • (z - m)) m] at h1; dsimp only [y]; nlinarith
      linarith [hγ_nn y hyQ]
    -- Every z ∈ Fm lies in the cone x + ℝ≥0(u₁ - x) + ℝ≥0(u₂ - x)!
    have hFm_cone : ∀ z ∈ Fm, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = x + a • (u₁ - x) + b • (u₂ - x) := by
      intro z hzFm
      by_cases hzx : z = x
      · exact ⟨0, 0, le_rfl, le_rfl, by simp [hzx]⟩
      · have hψz_pos : 0 < ψ z :=
          lt_of_le_of_ne (hψ_nn z hzFm.1) (Ne.symm fun h0 => hzx ((hψ_zero z hzFm.1).mp h0))
        -- Ray from x through z hits Q at z' = x + (ε / ψ z) • (z - x) ∈ Fm ∩ Q = eQ!
        -- Wait: z could have ψ z < ε! Even better: scale from z or from x using convexHull V(Fm)!
        -- Actually check: every vertex v ≠ x of Fm has ψ v > ε, so ray from x to v hits Fm ∩ Q = eQ!
        -- And every z ∈ Fm is a convex combination of vertices of Fm!
        have hFm_V_cone : ∀ v, IsVertex Fm v → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ v = x + a • (u₁ - x) + b • (u₂ - x) := by
          intro v hvFm
          by_cases hvx : v = x
          · exact ⟨0, 0, le_rfl, le_rfl, by simp [hvx]⟩
          · have hvK : IsVertex K v := hFm_exp.isVertex_of_isVertex hvFm
            have hψv_gt : ε < ψ v := hε_lt_verts v hvK hvx
            let r := ε / ψ v
            have hr0 : 0 < r := div_pos hε_pos (by linarith)
            have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hψv_gt
            let w := (1 - r) • x + r • v
            have hwFm : w ∈ Fm := (hFm_exp.isPolytope hPoly).convex hxFm hvFm.1 (le_of_lt (sub_pos.mpr hr1)) (le_of_lt hr0) (by ring)
            have hwQ : w ∈ Q := by
              refine ⟨hwFm.1, ?_⟩
              have hline : w = AffineMap.lineMap x v r := by dsimp only [w]; rw [AffineMap.lineMap_apply_module]
              rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
              simp only [smul_eq_mul, mul_zero, zero_add, r, div_mul_cancel₀ _ (by linarith : ψ v ≠ 0)]
            have hw_eQ : w ∈ eQ := hFm_inter_Q ▸ ⟨hwFm, hwQ⟩
            rw [heQ_hull, convexHull_pair] at hw_eQ
            rcases hw_eQ with ⟨α, β, hα, hβ, hαβ, hcomb⟩
            have hψu₁ : 0 < ψ u₁ := lt_trans hε_pos (hε_lt_verts u₁ hxu₁.2.1 hxu₁.2.2.1.symm)
            have hψu₂ : 0 < ψ u₂ := lt_trans hε_pos (hε_lt_verts u₂ hxu₂.2.1 hxu₂.2.2.1.symm)
            refine ⟨(α * (ε / ψ u₁)) / r, (β * (ε / ψ u₂)) / r, by positivity, by positivity, ?_⟩
            have hw_eq1 : w - x = r • (v - x) := by dsimp only [w]; module
            have hw_eq2 : w - x = (α * (ε / ψ u₁)) • (u₁ - x) + (β * (ε / ψ u₂)) • (u₂ - x) := by
              rw [← hcomb, hw₁_eq, hw₂_eq]
              calc α • (x + (ε / ψ u₁) • (u₁ - x)) + β • (x + (ε / ψ u₂) • (u₂ - x)) - x
                  = (α + β) • x - x + (α * (ε / ψ u₁)) • (u₁ - x) + (β * (ε / ψ u₂)) • (u₂ - x) := by
                    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
                _ = (α * (ε / ψ u₁)) • (u₁ - x) + (β * (ε / ψ u₂)) • (u₂ - x) := by rw [hαβ, one_smul, sub_self, zero_add]
            have hv_sub : v - x = r⁻¹ • (w - x) := by rw [hw_eq1, smul_smul, inv_mul_cancel₀ (ne_of_gt hr0), one_smul]
            calc v = x + (v - x) := by abel
              _ = x + r⁻¹ • ((α * (ε / ψ u₁)) • (u₁ - x) + (β * (ε / ψ u₂)) • (u₂ - x)) := by rw [hv_sub, hw_eq2]
              _ = x + ((α * (ε / ψ u₁)) / r) • (u₁ - x) + ((β * (ε / ψ u₂)) / r) • (u₂ - x) := by
                have hc1' : r⁻¹ * (α * (ε / ψ u₁)) = α * (ε / ψ u₁) / r := by ring
                have hc2' : r⁻¹ * (β * (ε / ψ u₂)) = β * (ε / ψ u₂) / r := by ring
                rw [smul_add, smul_smul, smul_smul, hc1', hc2', add_assoc]
        -- Convex combination of vertices of Fm!
        rw [(hFm_exp.isPolytope hPoly).eq_convexHull_extremePoints, convexHull_eq] at hzFm
        rcases hzFm with ⟨ι, s, c, v, hc0, hc1, hvV, rfl⟩
        choose aV bV haV hbV hv_rep using fun i (hi : i ∈ s) => hFm_V_cone (v i) (hvV i hi)
        refine ⟨∑ i ∈ s.attach, c i.1 * aV i.1 i.2, ∑ i ∈ s.attach, c i.1 * bV i.1 i.2,
          Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i.1 i.2) (haV i.1 i.2),
          Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i.1 i.2) (hbV i.1 i.2), ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, ← Finset.sum_attach s (fun i => c i • v i)]
        have hsum_rep : ∑ i ∈ s.attach, c i.1 • v i.1 =
            ∑ i ∈ s.attach, (c i.1 • x + (c i.1 * aV i.1 i.2) • (u₁ - x) + (c i.1 * bV i.1 i.2) • (u₂ - x)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv_rep i.1 i.2, smul_add, smul_add, smul_smul, smul_smul]
        rw [hsum_rep, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
          ← Finset.sum_smul, Finset.sum_attach s c, hc1, one_smul]
    -- Compute affineDim Fm = 2 (span of u₁ - x and u₂ - x, which are linearly independent!)
    have hFm_dim2 : affineDim Fm = 2 := by
      have hvec : vectorSpan ℝ Fm = Submodule.span ℝ ({u₁ - x, u₂ - x} : Set E) := by
        apply le_antisymm
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
          simp only [SetLike.mem_coe, vsub_eq_sub]
          obtain ⟨a₁, b₁, _, _, rfl⟩ := hFm_cone z₁ hz₁
          obtain ⟨a₂, b₂, _, _, rfl⟩ := hFm_cone z₂ hz₂
          have hsub : (x + a₁ • (u₁ - x) + b₁ • (u₂ - x)) - (x + a₂ • (u₁ - x) + b₂ • (u₂ - x)) =
              (a₁ - a₂) • (u₁ - x) + (b₁ - b₂) • (u₂ - x) := by module
          rw [hsub]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact vsub_mem_vectorSpan ℝ hu₁_Fm hxFm
          · exact vsub_mem_vectorSpan ℝ hu₂_Fm hxFm
      have hind : LinearIndependent ℝ ![u₁ - x, u₂ - x] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
        have hψu₁ : 0 < ψ u₁ := lt_trans hε_pos (hε_lt_verts u₁ hxu₁.2.1 hxu₁.2.2.1.symm)
        have hψu₂ : 0 < ψ u₂ := lt_trans hε_pos (hε_lt_verts u₂ hxu₂.2.1 hxu₂.2.2.1.symm)
        have hψg : ψ.linear (g 0 • (u₁ - x) + g 1 • (u₂ - x)) = 0 := by rw [hg, map_zero]
        have hψ1 : ψ.linear (u₁ - x) = ψ u₁ := by
          have := ψ.map_vadd x (u₁ - x); simp only [vadd_eq_add, sub_add_cancel, (hψ_zero x hx.1).mpr rfl, add_zero] at this; linarith
        have hψ2 : ψ.linear (u₂ - x) = ψ u₂ := by
          have := ψ.map_vadd x (u₂ - x); simp only [vadd_eq_add, sub_add_cancel, (hψ_zero x hx.1).mpr rfl, add_zero] at this; linarith
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ1, hψ2] at hψg
        -- If g 0 ≠ 0, then (u₁ - x) and (u₂ - x) are proportional, so w₁ = w₂!
        have hg0 : g 0 = 0 := by
          by_contra hne0
          have hrel : (ε / ψ u₁) • (u₁ - x) = (ε / ψ u₂) • (u₂ - x) := by
            have h1 : g 1 = -(g 0 * ψ u₁) / ψ u₂ := by
              rw [eq_div_iff (ne_of_gt hψu₂)]; linarith
            rw [h1] at hg
            have h2 : g 0 • (u₁ - x) = ((g 0 * ψ u₁) / ψ u₂) • (u₂ - x) := by
              have : g 0 • (u₁ - x) - ((g 0 * ψ u₁) / ψ u₂) • (u₂ - x) = 0 := by
                have hneg : -(g 0 * ψ u₁) / ψ u₂ = -((g 0 * ψ u₁) / ψ u₂) := by ring
                rw [hneg, neg_smul, ← sub_eq_add_neg] at hg; exact hg
              exact sub_eq_zero.mp this
            have h3 : (u₁ - x) = (ψ u₁ / ψ u₂) • (u₂ - x) := by
              calc u₁ - x = (g 0)⁻¹ • (g 0 • (u₁ - x)) := by rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
                _ = (g 0)⁻¹ • (((g 0 * ψ u₁) / ψ u₂) • (u₂ - x)) := by rw [h2]
                _ = (ψ u₁ / ψ u₂) • (u₂ - x) := by rw [smul_smul]; congr 1; field_simp [hne0]
            rw [h3, smul_smul]; congr 1; field_simp [ne_of_gt hψu₁]
          exact hw12 (by rw [hw₁_eq, hw₂_eq, hrel])
        have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at hψg; exact (mul_eq_zero.mp hψg).resolve_right (ne_of_gt hψu₂)
        intro i; fin_cases i
        · exact hg0
        · exact hg1
      rw [affineDim, hvec]
      have hrange : ({u₁ - x, u₂ - x} : Set E) = Set.range ![u₁ - x, u₂ - x] := by
        ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eq_comm]
      rw [hrange, finrank_span_eq_card hind, Fintype.card_fin]
    exact ⟨Fm, u₁, u₂, ⟨hFm_exp, hFm_dim2⟩, hxu₁, hxu₂, hu12, hxFm, hu₁_Fm, hu₂_Fm,
      hw₁_eq ▸ hw₁_eQ.1, hw₂_eq ▸ hw₂_eQ.1, hFm_cone⟩
  exact ⟨ψ, ε, hε_pos, hψ_nn, hψ_zero, hε_lt_verts, hQ_poly, hQ_ne, hQ_vert_to_edge, hedge_to_Q_vert, hedge_lift⟩

/-- At any vertex `x` of a polytope `K` that does NOT minimize an affine function `f` on `K`,
there exists a strictly `f`-descending edge neighbor `y` of `x` in `K`. -/
private lemma exists_descending_edge_of_not_min {K : Set E} (hPoly : IsPolytope K)
    (f : E →ᵃ[ℝ] ℝ) {x : E} (hx : IsVertex K x) (hnot : ∃ y ∈ K, f y < f x) :
    ∃ y, IsEdgeNeighbor K x y ∧ f y < f x := by
  classical
  have hd : 1 ≤ affineDim K := by
    by_contra h0; push Not at h0
    have hbot : vectorSpan ℝ K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h0)
    obtain ⟨y, hyK, hyf⟩ := hnot
    have hmem : y - x ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hyK hx.1
    rw [hbot, Submodule.mem_bot] at hmem
    rw [sub_eq_zero.mp hmem] at hyf
    exact lt_irrefl _ hyf
  -- First pick a VERTEX v of K with f v < f x
  have hex_v : ∃ v, IsVertex K v ∧ f v < f x := by
    obtain ⟨y, hyK, hyf⟩ := hnot
    rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hyK
    rcases hyK with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
    by_contra hall; push Not at hall
    have hf_eq : ∀ z : E, f z = f 0 + f.linear z := fun z => by
      have := f.map_vadd 0 z; simp only [vadd_eq_add, add_zero] at this; linarith
    have hcm : f (s.centerMass c u) = ∑ i ∈ s, c i * f (u i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, hf_eq, map_sum]
      have hlin : ∑ i ∈ s, f.linear (c i • u i) = ∑ i ∈ s, c i * f.linear (u i) :=
        Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hlin]
      calc f 0 + ∑ i ∈ s, c i * f.linear (u i)
          = (∑ i ∈ s, c i) * f 0 + ∑ i ∈ s, c i * f.linear (u i) := by rw [hc1, one_mul]
        _ = ∑ i ∈ s, (c i * f 0 + c i * f.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
        _ = ∑ i ∈ s, c i * f (u i) := Finset.sum_congr rfl fun i _ => by rw [hf_eq (u i), mul_add]
    have hge : f x ≤ ∑ i ∈ s, c i * f (u i) := by
      calc f x = ∑ i ∈ s, c i * f x := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ ∑ i ∈ s, c i * f (u i) := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hall (u i) (huV i hi)) (hc0 i hi)
    linarith
  obtain ⟨v, hvK, hfv⟩ := hex_v
  have hvx : v ≠ x := fun h => by rw [h] at hfv; exact lt_irrefl _ hfv
  obtain ⟨ψ, ε, hε_pos, hψ_nn, hψ_zero, hε_lt_V, hQ_poly, _, hQ_vert, _, _⟩ :=
    exists_vertex_figure hPoly hd hx
  have hψv : ε < ψ v := hε_lt_V v hvK hvx
  let r := ε / ψ v
  have hr0 : 0 < r := div_pos hε_pos (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr hψv
  let q := (1 - r) • x + r • v
  have hqQ : q ∈ {z ∈ K | ψ z = ε} := by
    refine ⟨hPoly.convex hx.1 hvK.1 (le_of_lt (sub_pos.mpr hr1)) (le_of_lt hr0) (by ring), ?_⟩
    have hline : q = AffineMap.lineMap x v r := by dsimp only [q]; rw [AffineMap.lineMap_apply_module]
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (hψ_zero x hx.1).mpr rfl]
    simp only [smul_eq_mul, mul_zero, zero_add, r, div_mul_cancel₀ _ (by linarith : ψ v ≠ 0)]
  have hfq : f q < f x := by
    have hline : q = AffineMap.lineMap x v r := by dsimp only [q]; rw [AffineMap.lineMap_apply_module]
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]; nlinarith
  -- Write q as a convex combination of vertices of Q; some vertex w of Q has f w < f x!
  rw [hQ_poly.eq_convexHull_extremePoints, convexHull_eq] at hqQ
  rcases hqQ with ⟨ι, s, c, u, hc0, hc1, huV, hq_eq⟩
  have hex_w : ∃ i ∈ s, f (u i) < f x := by
    by_contra hall; push Not at hall
    have hf_eq : ∀ z : E, f z = f 0 + f.linear z := fun z => by
      have := f.map_vadd 0 z; simp only [vadd_eq_add, add_zero] at this; linarith
    have hcm : f (s.centerMass c u) = ∑ i ∈ s, c i * f (u i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, hf_eq, map_sum]
      have hlin : ∑ i ∈ s, f.linear (c i • u i) = ∑ i ∈ s, c i * f.linear (u i) :=
        Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hlin]
      calc f 0 + ∑ i ∈ s, c i * f.linear (u i)
          = (∑ i ∈ s, c i) * f 0 + ∑ i ∈ s, c i * f.linear (u i) := by rw [hc1, one_mul]
        _ = ∑ i ∈ s, (c i * f 0 + c i * f.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
        _ = ∑ i ∈ s, c i * f (u i) := Finset.sum_congr rfl fun i _ => by rw [hf_eq (u i), mul_add]
    have hge : f x ≤ ∑ i ∈ s, c i * f (u i) := by
      calc f x = ∑ i ∈ s, c i * f x := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ ∑ i ∈ s, c i * f (u i) := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hall i hi) (hc0 i hi)
    rw [hq_eq] at hcm; linarith
  obtain ⟨i₀, hi₀, hfu₀⟩ := hex_w
  obtain ⟨y, hxy, hw_eq⟩ := hQ_vert (u i₀) (huV i₀ hi₀)
  have hψy : 0 < ψ y := lt_trans hε_pos (hε_lt_V y hxy.2.1 hxy.2.2.1.symm)
  have hfy : f y < f x := by
    have h1 := f.map_vadd x ((ε / ψ y) • (y - x))
    have h2 := f.map_vadd x (y - x)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
    rw [add_comm ((ε / ψ y) • (y - x)) x, ← hw_eq] at h1
    have hr_pos : 0 < ε / ψ y := div_pos hε_pos hψy
    nlinarith
  exact ⟨y, hxy, hfy⟩

/-! ### Main Theorems of Section 2.5 -/

/-- **Lemma 2.5(1) (`\label{lem:first}`):** Unique descending edge-path endpoint on `A = minFace K t`
implies every affine functional maximized on `K` at `x` is maximized on `A` at `u`, and when `A`
is a facet every relative light serving `u` in `A` illuminates `x` in `K`. -/
theorem lemma_2_5_part1 {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K)
    (t : E →ᵃ[ℝ] ℝ) (ht0 : ∀ z ∈ K, 0 ≤ t z) (hA0 : ∀ z ∈ minFace K t, t z = 0)
    {x u : E} (hx : IsVertex K x) (hxt0 : 0 < t x) (hxtmax : ∃ y ∈ K, t x < t y)
    (hu : IsVertex (minFace K t) u)
    (huniq : ∀ w, IsVertex (minFace K t) w → DescendingEdgePath K t x w → w = u) :
    (∀ g : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, g z ≤ g x) → ∀ z ∈ minFace K t, g z ≤ g u) ∧
      (IsFacet K (minFace K t) → ∀ v : E, IlluminatesBy (minFace K t) v u → IlluminatesBy K v x) := by
  classical
  have ⟨S, hKS⟩ := hPoly
  have hVfin : {v | IsVertex K v}.Finite :=
    S.finite_toSet.subset fun v hv => extremePoints_convexHull_subset (hKS ▸ hv)
  let Vfin := hVfin.toFinset
  have hA_iff : ∀ z ∈ K, z ∈ minFace K t ↔ t z = 0 := fun z hz =>
    ⟨fun h => hA0 z h, fun h0 => ⟨hz, fun y hy => h0.symm ▸ ht0 y hy⟩⟩
  have hA_exp : IsExposedFace K (minFace K t) :=
    ⟨fun _ hz => hz.1, ⟨u, hu.1⟩, t, ht0, by ext z; exact ⟨fun h => ⟨h.1, hA0 z h⟩, fun ⟨h1, h2⟩ => (hA_iff z h1).mpr h2⟩⟩
  -- Part 1: tilting g - λ t downward along descending edges to A!
  have hpart1 : ∀ g : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, g z ≤ g x) → ∀ z ∈ minFace K t, g z ≤ g u := by
    intro g hg_max
    -- Prove by induction on the number of lower vertices below y!
    suffices hwalk : ∀ n : ℕ, ∀ y : E, IsVertex K y → (Vfin.filter (fun v => t v < t y)).card ≤ n →
        ∀ lam : ℝ, 0 ≤ lam → (∀ z ∈ K, g z - lam * t z ≤ g y - lam * t y) →
        ∃ w, IsVertex (minFace K t) w ∧ DescendingEdgePath K t y w ∧ ∀ z ∈ minFace K t, g z ≤ g w by
      obtain ⟨w, hwA, hpath, hgw⟩ := hwalk Vfin.card x hx (Finset.card_filter_le _ _) 0 le_rfl (by simpa using hg_max)
      rw [← huniq w hwA hpath]
      exact hgw
    intro n
    induction n with
    | zero =>
      intro y hy hcard lam _ hmax
      have hty0 : t y = 0 := by
        rcases eq_or_lt_of_le (ht0 y hy.1) with h0 | hpos
        · exact h0.symm
        · exfalso
          have huK : IsVertex K u := hA_exp.isVertex_of_isVertex hu
          have hmem : u ∈ Vfin.filter (fun v => t v < t y) :=
            Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr huK, by rw [hA0 u hu.1]; exact hpos⟩
          have : 0 < (Vfin.filter (fun v => t v < t y)).card := Finset.card_pos.mpr ⟨u, hmem⟩
          omega
      have hyA : y ∈ minFace K t := (hA_iff y hy.1).mpr hty0
      have hyA_vert : IsVertex (minFace K t) y := ⟨hyA, fun a ha b hb hsg => hy.2 ha.1 hb.1 hsg⟩
      refine ⟨y, hyA_vert, DescendingEdgePath.refl y, fun z hzA => ?_⟩
      have h1 := hmax z hzA.1
      rw [hA0 z hzA, hty0, mul_zero, sub_zero, sub_zero] at h1
      exact h1
    | succ m ih =>
      intro y hy hcard lam hlam hmax
      rcases eq_or_lt_of_le (ht0 y hy.1) with hty0 | hty_pos
      · have hyA : y ∈ minFace K t := (hA_iff y hy.1).mpr hty0.symm
        have hyA_vert : IsVertex (minFace K t) y := ⟨hyA, fun a ha b hb hsg => hy.2 ha.1 hb.1 hsg⟩
        refine ⟨y, hyA_vert, DescendingEdgePath.refl y, fun z hzA => ?_⟩
        have h1 := hmax z hzA.1
        rw [hA0 z hzA, ← hty0, mul_zero, sub_zero, sub_zero] at h1
        exact h1
      · let Ly : Finset E := Vfin.filter (fun v => t v < t y)
        have hLy_ne : Ly.Nonempty := by
          have huK : IsVertex K u := hA_exp.isVertex_of_isVertex hu
          exact ⟨u, Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr huK, by rw [hA0 u hu.1]; exact hty_pos⟩⟩
        let slope : E → ℝ := fun v => (g y - g v) / (t y - t v)
        let lam' : ℝ := (Ly.image slope : Finset ℝ).min' (hLy_ne.image _)
        obtain ⟨v₀, hv₀Ly, hv₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (Ly.image slope : Finset ℝ) _)
        have hv₀K : IsVertex K v₀ := hVfin.mem_toFinset.mp (Finset.mem_filter.mp hv₀Ly).1
        have htv₀ : t v₀ < t y := (Finset.mem_filter.mp hv₀Ly).2
        have hlam_le : lam ≤ lam' := by
          have h1 := hmax v₀ hv₀K.1
          have hpos : 0 < t y - t v₀ := sub_pos.mpr htv₀
          dsimp only [lam']; rw [← hv₀_eq]; dsimp only [slope]
          rw [le_div_iff₀ hpos]; linarith
        have hlam'_nn : 0 ≤ lam' := le_trans hlam hlam_le
        -- Check y maximizes h' = g - lam' • t on ALL of K, and v₀ ties the maximum!
        let h' : E →ᵃ[ℝ] ℝ :=
          { toFun := fun z => g z - lam' * t z
            linear := g.linear - lam' • t.linear
            map_vadd' := fun z w => by
              have h1 := g.map_vadd z w; have h2 := t.map_vadd z w
              simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
              rw [h1, h2]; ring }
        have hh'_V : ∀ v, IsVertex K v → h' v ≤ h' y := by
          intro v hv
          by_cases hlt : t v < t y
          · have hvLy : v ∈ Ly := Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr hv, hlt⟩
            have hle : lam' ≤ slope v :=
              Finset.min'_le (Ly.image slope : Finset ℝ) _ (Finset.mem_image.mpr ⟨v, hvLy, rfl⟩)
            have hmul : lam' * (t y - t v) ≤ g y - g v := (le_div_iff₀ (sub_pos.mpr hlt)).mp hle
            change g v - lam' * t v ≤ g y - lam' * t y; linarith
          · push Not at hlt
            have h1 := hmax v hv.1
            change g v - lam' * t v ≤ g y - lam' * t y
            nlinarith
        have hh'_K : ∀ z ∈ K, h' z ≤ h' y := by
          intro z hz
          rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hz
          rcases hz with ⟨ι, s, c, w, hc0, hc1, hwV, rfl⟩
          have hh_eq : ∀ q : E, h' q = h' 0 + h'.linear q := fun q => by
            have := h'.map_vadd 0 q; simp only [vadd_eq_add, add_zero] at this; linarith
          rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, hh_eq, map_sum]
          have hlin : ∑ i ∈ s, h'.linear (c i • w i) = ∑ i ∈ s, c i * h'.linear (w i) :=
            Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
          rw [hlin]
          have hsum : h' 0 + ∑ i ∈ s, c i * h'.linear (w i) = ∑ i ∈ s, c i * h' (w i) := by
            calc h' 0 + ∑ i ∈ s, c i * h'.linear (w i)
                = (∑ i ∈ s, c i) * h' 0 + ∑ i ∈ s, c i * h'.linear (w i) := by rw [hc1, one_mul]
              _ = ∑ i ∈ s, (c i * h' 0 + c i * h'.linear (w i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
              _ = ∑ i ∈ s, c i * h' (w i) := Finset.sum_congr rfl fun i _ => by rw [hh_eq (w i), mul_add]
          rw [hsum]
          calc ∑ i ∈ s, c i * h' (w i) ≤ ∑ i ∈ s, c i * h' y :=
                Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh'_V (w i) (hwV i hi)) (hc0 i hi)
            _ = h' y := by rw [← Finset.sum_mul, hc1, one_mul]
        have hh'_tie : h' v₀ = h' y := by
          have hpos : 0 < t y - t v₀ := sub_pos.mpr htv₀
          have hEq : lam' * (t y - t v₀) = g y - g v₀ := by
            dsimp only [lam']; rw [← hv₀_eq]; dsimp only [slope]
            exact div_mul_cancel₀ _ (ne_of_gt hpos)
          change g v₀ - lam' * t v₀ = g y - lam' * t y; linarith
        -- Look at M = {z ∈ K | h' y - h' z = 0}: exposed face of K containing y and v₀!
        let ψM : E →ᵃ[ℝ] ℝ :=
          { toFun := fun z => h' y - h' z
            linear := -h'.linear
            map_vadd' := fun z w => by have := h'.map_vadd z w; simp only [vadd_eq_add, LinearMap.neg_apply] at this ⊢; linarith }
        let M : Set E := {z ∈ K | ψM z = 0}
        have hM_exp : IsExposedFace K M :=
          ⟨fun _ hz => hz.1, ⟨y, hy.1, by simp [ψM]⟩, ψM, fun z hz => sub_nonneg.mpr (hh'_K z hz), rfl⟩
        have hyM : IsVertex M y := ⟨⟨hy.1, by simp [ψM]⟩, fun a ha b hb hsg => hy.2 ha.1 hb.1 hsg⟩
        have hv₀M : v₀ ∈ M := ⟨hv₀K.1, by simp [ψM, hh'_tie]⟩
        obtain ⟨y', hyy'_M, hty'⟩ := exists_descending_edge_of_not_min (hM_exp.isPolytope hPoly) t hyM ⟨v₀, hv₀M, htv₀⟩
        have hyy'_K : IsEdgeNeighbor K y y' := by
          obtain ⟨e, heM, hye, hy'e⟩ := hyy'_M.2.2.2
          have heExp : IsExposedFace M e := ⟨heM.1, heM.2.1, heM.2.2.1⟩
          have heK := hM_exp.trans hPoly heExp
          exact ⟨hy, hM_exp.isVertex_of_isVertex hyy'_M.2.1, hyy'_M.2.2.1, e, ⟨heK.1, heK.2.1, heK.2.2, heM.2.2.2⟩, hye, hy'e⟩
        have hy'_max : ∀ z ∈ K, g z - lam' * t z ≤ g y' - lam' * t y' := fun z hz => by
          have h1 : h' y' = h' y := by
            have : h' y - h' y' = 0 := hyy'_M.2.1.1.2
            linarith
          have h2 := hh'_K z hz
          change h' z ≤ h' y'
          linarith
        have hsub_L : Vfin.filter (fun v => t v < t y') ⊂ Ly := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y', Finset.mem_filter.mpr ⟨hVfin.mem_toFinset.mpr hyy'_K.2.1, hty'⟩,
              fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro v hv
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, lt_trans (Finset.mem_filter.mp hv).2 hty'⟩
        have hcard' : (Vfin.filter (fun v => t v < t y')).card ≤ m := by
          have hcard_Ly : Ly.card ≤ m + 1 := hcard
          have := Finset.card_lt_card hsub_L; omega
        obtain ⟨w, hwA, hpath', hgw⟩ := ih y' hyy'_K.2.1 hcard' lam' hlam'_nn hy'_max
        exact ⟨w, hwA, DescendingEdgePath.step hyy'_K hty' hpath', hgw⟩
  refine ⟨hpart1, fun hAfacet v hv_ill => ?_⟩
  -- Part 2: Every relative light v illuminating u in facet A illuminates x in K!
  obtain ⟨k, F, φ, hFφ, _, _, hillum_char⟩ := exists_facet_system_polytope hPoly (by omega)
  rw [hillum_char x hx.1 v]
  rcases hv_ill with ⟨s, hs, hmemA⟩
  have hv_vecA : v ∈ vectorSpan ℝ (minFace K t) := by
    have h1 : (u + s • v) - u ∈ vectorSpan ℝ (minFace K t) :=
      vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hmemA) hu.1
    rw [add_sub_cancel_left] at h1
    have h2 := (vectorSpan ℝ (minFace K t)).smul_mem s⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul] at h2
  refine ⟨vectorSpan_mono ℝ hA_exp.1 hv_vecA, fun j hφjx0 => ?_⟩
  -- Apply hpart1 to g = -φ j (maximized at x with value 0): φ j u ≤ φ j z for all z ∈ A!
  let negφ : E →ᵃ[ℝ] ℝ :=
    { toFun := fun z => -(φ j z)
      linear := -(φ j).linear
      map_vadd' := fun z w => by have := (φ j).map_vadd z w; simp only [vadd_eq_add, LinearMap.neg_apply] at this ⊢; linarith }
  have hneg_max : ∀ z ∈ K, negφ z ≤ negφ x := fun z hz => by
    change -(φ j z) ≤ -(φ j x); rw [hφjx0]; linarith [(hFφ j).2.1 z hz]
  have hφ_minA : ∀ z ∈ minFace K t, φ j u ≤ φ j z := fun z hz => by
    have := hpart1 negφ hneg_max z hz; change -(φ j z) ≤ -(φ j u) at this; linarith
  -- Since u + s • v ∈ relint A, (φ j).linear v ≥ 0; if = 0 then φ j is constant on A, impossible!
  have hnn_lin : 0 ≤ (φ j).linear v := by
    have h1 := (φ j).map_vadd u (s • v)
    simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
    rw [add_comm (s • v) u] at h1
    have hle := hφ_minA _ (intrinsicInterior_subset hmemA)
    nlinarith
  rcases eq_or_lt_of_le hnn_lin with h0 | hpos
  · exfalso
    -- φ j attains its minimum on A at u + s • v ∈ relint A, so (φ j).linear vanishes on vectorSpan ℝ A!
    have hφ_constA : ∀ w ∈ vectorSpan ℝ (minFace K t), (φ j).linear w = 0 := by
      intro w hw
      obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hmemA hw
      have hp1 := hφ_minA _ (intrinsicInterior_subset (hδmem (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith)))
      have hp2 := hφ_minA _ (intrinsicInterior_subset (hδmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith)))
      have hmid : φ j (u + s • v) = φ j u := by
        have h1 := (φ j).map_vadd u (s • v)
        simp only [vadd_eq_add, map_smul, smul_eq_mul, ← h0, mul_zero, zero_add] at h1
        rw [add_comm (s • v) u] at h1; exact h1
      have h1 := (φ j).map_vadd (u + s • v) ((δ / 2) • w)
      have h2 := (φ j).map_vadd (u + s • v) ((-(δ / 2)) • w)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, hmid] at h1 h2
      rw [add_comm ((δ / 2) • w) (u + s • v)] at h1
      rw [add_comm ((-(δ / 2)) • w) (u + s • v)] at h2
      nlinarith
    -- Since A is a facet and t = 0 on A with t x > 0, (φ j).linear = α • t.linear on vectorSpan ℝ K!
    have ht_ne : ∃ w ∈ vectorSpan ℝ K, t.linear w ≠ 0 := by
      refine ⟨x - u, vsub_mem_vectorSpan ℝ hx.1 hu.1.1, ?_⟩
      have h1 := t.map_vadd u (x - u); simp only [vadd_eq_add, sub_add_cancel, hA0 u hu.1, add_zero] at h1
      linarith
    obtain ⟨α, hα⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hAfacet.1) hAfacet.2.2.2.2
      (affineMap_linear_eq_zero_of_const_on (F := minFace K t) (c := 0) hA0) hφ_constA ht_ne
    have hscale : ∀ z ∈ K, φ j z = φ j x + α * (t z - t x) := fun z hz => by
      have h1 := (φ j).map_vadd x (z - x); have h2 := t.map_vadd x (z - x)
      simp only [vadd_eq_add, sub_add_cancel] at h1 h2
      have h3 : t.linear (z - x) = t z - t x := by linarith
      rw [h1, hα (z - x) (vsub_mem_vectorSpan ℝ hz hx.1), h3]; ring
    rcases lt_trichotomy α 0 with hneg | hα0 | hposα
    · obtain ⟨y, hyK, hty⟩ := hxtmax
      have := hscale y hyK; rw [hφjx0, zero_add] at this
      nlinarith [(hFφ j).2.1 y hyK]
    · -- α = 0 ⇒ φ j = 0 on all of K ⇒ F j = K, contradicting IsFacet!
      apply (hFφ j).1.2.2.1
      apply Set.Subset.antisymm (hFφ j).1.1
      intro z hzK
      have := hscale z hzK; rw [hφjx0, hα0, zero_mul, add_zero] at this
      exact (hFφ j).2.2 ▸ ⟨hzK, this⟩
    · have := hscale u hu.1.1; rw [hφjx0, zero_add, hA0 u hu.1] at this
      nlinarith [(hFφ j).2.1 u hu.1.1]
  · exact hpos

/-- **Lemma 2.5(2) (`\label{lem:first}`):** If `K` has dimension `≥ 2` and no triangular
two-face, and `x` is a vertex at the first positive vertex height above `A = minFace K t`
strictly below the maximum height on `K` (`∃ y ∈ K, t x < t y`), then `x` has a unique
descending edge neighbor `u` (which lies in `A`), so part (1) applies when `A` is a facet. -/
theorem lemma_2_5_part2 {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K)
    (hNoTri : HasNoTriangularTwoFace K)
    (t : E →ᵃ[ℝ] ℝ) (ht0 : ∀ z ∈ K, 0 ≤ t z) (hA0 : ∀ z ∈ minFace K t, t z = 0)
    {x : E} (hx : IsVertex K x) (hxt0 : 0 < t x) (hxtmax : ∃ y ∈ K, t x < t y)
    (hfirst : ∀ w, IsVertex K w → 0 < t w → t x ≤ t w) :
    ∃! u : E, IsEdgeNeighbor K x u ∧ t u < t x := by
  classical
  -- First: minFace K t is nonempty (so some point of K has t = 0 < t x)
  have hKne : K.Nonempty := ⟨x, hx.1⟩
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  obtain ⟨pmin, hpminK, hpmin⟩ := hbody.2.1.exists_isMinOn hKne t.continuous_of_finiteDimensional.continuousOn
  have hpmin_A : pmin ∈ minFace K t := ⟨hpminK, hpmin⟩
  have ht_pmin : t pmin = 0 := hA0 pmin hpmin_A
  obtain ⟨u₀, hxu₀, htu₀⟩ := exists_descending_edge_of_not_min hPoly t hx ⟨pmin, hpminK, by linarith⟩
  refine ⟨u₀, ⟨hxu₀, htu₀⟩, fun u₁ ⟨hxu₁, htu₁⟩ => ?_⟩
  by_contra hne
  -- Both u₀ and u₁ are descending neighbors of x, hence t u₀ = t u₁ = 0 by hfirst!
  -- Using the vertex figure Q at x, two distinct vertices w₀, w₁ of Q with t < t x produce an edge
  -- of Q with both endpoints below t x, lifting to a triangular two-face of K!
  obtain ⟨ψ, ε, hε_pos, hψ_nn, hψ_zero, hε_lt_V, hQ_poly, _, hQ_vert, hedge_Q, hedge_lift⟩ :=
    exists_vertex_figure hPoly (by omega) hx
  let Q := {z ∈ K | ψ z = ε}
  let w₀ := x + (ε / ψ u₀) • (u₀ - x)
  let w₁ := x + (ε / ψ u₁) • (u₁ - x)
  have hw₀Q : IsVertex Q w₀ := hedge_Q u₀ hxu₀
  have hw₁Q : IsVertex Q w₁ := hedge_Q u₁ hxu₁
  have htw₀ : t w₀ < t x := by
    have hψu₀ : 0 < ψ u₀ := lt_trans hε_pos (hε_lt_V u₀ hxu₀.2.1 hxu₀.2.2.1.symm)
    have h1 := t.map_vadd x ((ε / ψ u₀) • (u₀ - x))
    have h2 := t.map_vadd x (u₀ - x)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
    rw [add_comm ((ε / ψ u₀) • (u₀ - x)) x] at h1
    have : 0 < ε / ψ u₀ := div_pos hε_pos hψu₀
    dsimp only [w₀]; nlinarith
  have htw₁ : t w₁ < t x := by
    have hψu₁ : 0 < ψ u₁ := lt_trans hε_pos (hε_lt_V u₁ hxu₁.2.1 hxu₁.2.2.1.symm)
    have h1 := t.map_vadd x ((ε / ψ u₁) • (u₁ - x))
    have h2 := t.map_vadd x (u₁ - x)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
    rw [add_comm ((ε / ψ u₁) • (u₁ - x)) x] at h1
    have : 0 < ε / ψ u₁ := div_pos hε_pos hψu₁
    dsimp only [w₁]; nlinarith
  have hw01 : w₀ ≠ w₁ := by
    intro hEq
    -- Since u₀, u₁ are both in the ray from x through w₀ = w₁ and are vertices of K with ψ > 0,
    -- wait: if w₀ = w₁, then u₁ - x = (ψ u₁ / ψ u₀) • (u₀ - x), so the two edges from x coincide!
    have hψu₀ : 0 < ψ u₀ := lt_trans hε_pos (hε_lt_V u₀ hxu₀.2.1 hxu₀.2.2.1.symm)
    have hψu₁ : 0 < ψ u₁ := lt_trans hε_pos (hε_lt_V u₁ hxu₁.2.1 hxu₁.2.2.1.symm)
    have htu₀0 : t u₀ = 0 := by
      rcases eq_or_lt_of_le (ht0 u₀ hxu₀.2.1.1) with h0 | hp
      · exact h0.symm
      · linarith [hfirst u₀ hxu₀.2.1 hp]
    have htu₁0 : t u₁ = 0 := by
      rcases eq_or_lt_of_le (ht0 u₁ hxu₁.2.1.1) with h0 | hp
      · exact h0.symm
      · linarith [hfirst u₁ hxu₁.2.1 hp]
    have hsub_eq : (ε / ψ u₀) • (u₀ - x) = (ε / ψ u₁) • (u₁ - x) := add_left_cancel hEq
    have ht_eq := congrArg t.linear hsub_eq
    simp only [map_smul, smul_eq_mul] at ht_eq
    have h1 : t.linear (u₀ - x) = -t x := by
      have := t.map_vadd x (u₀ - x); simp only [vadd_eq_add, sub_add_cancel, htu₀0] at this; linarith
    have h2 : t.linear (u₁ - x) = -t x := by
      have := t.map_vadd x (u₁ - x); simp only [vadd_eq_add, sub_add_cancel, htu₁0] at this; linarith
    rw [h1, h2] at ht_eq
    have hψeq : ε / ψ u₀ = ε / ψ u₁ := mul_right_cancel₀ (by linarith : -t x ≠ 0) ht_eq
    rw [hψeq] at hsub_eq
    have hdiff := smul_right_injective E (ne_of_gt (div_pos hε_pos hψu₁)) hsub_eq
    exact hne (sub_left_inj.mp hdiff).symm
  -- Find an edge eQ of Q whose two vertices BOTH have t < t x!
  have hex_edgeQ : ∃ eQ, IsEdge Q eQ ∧ ∀ z ∈ eQ, t z < t x := by
    let MQ := minFace Q t
    have hQbody : IsConvexBody Q := hQ_poly.isConvexBody ⟨w₀, hw₀Q.1⟩
    obtain ⟨mQ, hmQQ, hmQmin⟩ := hQbody.2.1.exists_isMinOn ⟨w₀, hw₀Q.1⟩ t.continuous_of_finiteDimensional.continuousOn
    have hmQ_lt : t mQ < t x := lt_of_le_of_lt (hmQmin hw₀Q.1) htw₀
    have hMQ_exp : IsExposedFace Q MQ := by
      let φM : E →ᵃ[ℝ] ℝ :=
        { toFun := fun z => t z - t mQ
          linear := t.linear
          map_vadd' := fun z v => by have := t.map_vadd z v; simp only [vadd_eq_add] at this ⊢; linarith }
      refine ⟨fun _ hz => hz.1, ⟨mQ, hmQQ, hmQmin⟩, φM, fun z hz => sub_nonneg.mpr (hmQmin hz), ?_⟩
      ext z; constructor
      · rintro ⟨hzQ, hzmin⟩; exact ⟨hzQ, sub_eq_zero.mpr (le_antisymm (hzmin mQ hmQQ) (hmQmin hzQ))⟩
      · rintro ⟨hzQ, h0⟩; exact ⟨hzQ, fun y hy => (sub_eq_zero.mp h0).symm ▸ hmQmin hy⟩
    by_cases hMpos : 1 ≤ affineDim MQ
    · obtain ⟨eQ, heQ_sub, heQ_edge⟩ := exists_edge_subset_of_exposedFace hQ_poly hMQ_exp hMpos
      refine ⟨eQ, heQ_edge, fun z hz => ?_⟩
      have hzMQ : z ∈ MQ := heQ_sub hz
      have htz : t z = t mQ := le_antisymm (hzMQ.2 mQ hmQQ) (hmQmin hzMQ.1)
      linarith
    · -- MQ is a single point {mQ}! At least one of w₀, w₁ is distinct from mQ, hence strictly above mQ!
      have hMbot : vectorSpan ℝ MQ = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp hMpos))
      have hM_sing : ∀ z ∈ MQ, z = mQ := fun z hz => by
        have := vsub_mem_vectorSpan ℝ hz ⟨hmQQ, hmQmin⟩
        rw [hMbot, Submodule.mem_bot] at this; exact sub_eq_zero.mp this
      have hex_above : ∃ w, IsVertex Q w ∧ t w < t x ∧ t mQ < t w := by
        by_cases h0 : w₀ = mQ
        · refine ⟨w₁, hw₁Q, htw₁, lt_of_le_of_ne (hmQmin hw₁Q.1) (fun h => hw01 (h0.trans (hM_sing w₁ ⟨hw₁Q.1, fun y hy => h ▸ hmQmin hy⟩).symm))⟩
        · refine ⟨w₀, hw₀Q, htw₀, lt_of_le_of_ne (hmQmin hw₀Q.1) (fun h => h0 (hM_sing w₀ ⟨hw₀Q.1, fun y hy => h ▸ hmQmin hy⟩))⟩
      obtain ⟨w, hwQ, htw_lt, htw_gt⟩ := hex_above
      obtain ⟨w', hww', htw'⟩ := exists_descending_edge_of_not_min hQ_poly t hwQ ⟨mQ, hmQQ, htw_gt⟩
      obtain ⟨eQ, heQ, hwe, hw'e⟩ := hww'.2.2.2
      have heQ_exp : IsExposedFace Q eQ := ⟨heQ.1, heQ.2.1, heQ.2.2.1⟩
      obtain ⟨a, b, hab, hva, hvb, heQ_hull, heQ_verts⟩ :=
        edge_eq_convexHull_two_vertices (heQ_exp.isPolytope hQ_poly) heQ.2.2.2
      have hw_ve : IsVertex eQ w := ⟨hwe, fun u₁ hu₁ u₂ hu₂ hsg => hwQ.2 (heQ.1 hu₁) (heQ.1 hu₂) hsg⟩
      have hw'_ve : IsVertex eQ w' := ⟨hw'e, fun u₁ hu₁ u₂ hu₂ hsg => hww'.2.1.2 (heQ.1 hu₁) (heQ.1 hu₂) hsg⟩
      have hpair : ({a, b} : Set E) = {w, w'} := by
        have h1 : w ∈ ({a, b} : Set E) := heQ_verts ▸ hw_ve
        have h2 : w' ∈ ({a, b} : Set E) := heQ_verts ▸ hw'_ve
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hww'.2.2.1
        · rfl
        · exact Set.pair_comm w' w
        · exact absurd rfl hww'.2.2.1
      refine ⟨eQ, heQ, fun z hz => ?_⟩
      rw [heQ_hull, hpair, convexHull_pair] at hz
      rcases hz with ⟨s, r, hs, hr, hsr, rfl⟩
      have hs' : s = 1 - r := by linarith
      have hline : s • w + r • w' = AffineMap.lineMap w w' r := by rw [AffineMap.lineMap_apply_module, hs']
      rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hs']
      simp only [smul_eq_mul]; nlinarith
  -- Lift eQ to a triangular two-face F of K!
  obtain ⟨eQ, heQ, heQ_lt⟩ := hex_edgeQ
  obtain ⟨F, v₁, v₂, hF2, hxv₁, hxv₂, hv12, hxF, hv₁F, hv₂F, hw₁eQ, hw₂eQ, hF_cone⟩ := hedge_lift eQ heQ
  have htv₁0 : t v₁ = 0 := by
    have hψv₁ : 0 < ψ v₁ := lt_trans hε_pos (hε_lt_V v₁ hxv₁.2.1 hxv₁.2.2.1.symm)
    have hlt := heQ_lt _ hw₁eQ
    have h1 := t.map_vadd x ((ε / ψ v₁) • (v₁ - x))
    have h2 := t.map_vadd x (v₁ - x)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
    rw [add_comm ((ε / ψ v₁) • (v₁ - x)) x] at h1
    have hr : 0 < ε / ψ v₁ := div_pos hε_pos hψv₁
    have htv₁_lt : t v₁ < t x := by nlinarith
    rcases eq_or_lt_of_le (ht0 v₁ hxv₁.2.1.1) with h0 | hp
    · exact h0.symm
    · linarith [hfirst v₁ hxv₁.2.1 hp]
  have htv₂0 : t v₂ = 0 := by
    have hψv₂ : 0 < ψ v₂ := lt_trans hε_pos (hε_lt_V v₂ hxv₂.2.1 hxv₂.2.2.1.symm)
    have hlt := heQ_lt _ hw₂eQ
    have h1 := t.map_vadd x ((ε / ψ v₂) • (v₂ - x))
    have h2 := t.map_vadd x (v₂ - x)
    simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
    rw [add_comm ((ε / ψ v₂) • (v₂ - x)) x] at h1
    have hr : 0 < ε / ψ v₂ := div_pos hε_pos hψv₂
    have htv₂_lt : t v₂ < t x := by nlinarith
    rcases eq_or_lt_of_le (ht0 v₂ hxv₂.2.1.1) with h0 | hp
    · exact h0.symm
    · linarith [hfirst v₂ hxv₂.2.1 hp]
  -- Every z ∈ F has z = x + a(v₁ - x) + b(v₂ - x) with a, b ≥ 0, and t z ≥ 0 forces a + b ≤ 1,
  -- hence F = convexHull {x, v₁, v₂} is a triangular two-face!
  have hF_hull : F = convexHull ℝ ({x, v₁, v₂} : Set E) := by
    apply Set.Subset.antisymm
    · intro z hzF
      obtain ⟨a, b, ha, hb, rfl⟩ := hF_cone z hzF
      have htz_nn : 0 ≤ t (x + a • (v₁ - x) + b • (v₂ - x)) := ht0 _ (hF2.1.1 hzF)
      have htz_eq : t (x + a • (v₁ - x) + b • (v₂ - x)) = (1 - a - b) * t x := by
        have h1 := t.map_vadd x (a • (v₁ - x) + b • (v₂ - x))
        have h2 := t.map_vadd x (v₁ - x)
        have h3 := t.map_vadd x (v₂ - x)
        simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul, sub_add_cancel, htv₁0, htv₂0] at h1 h2 h3
        rw [add_comm (a • (v₁ - x) + b • (v₂ - x)) x, ← add_assoc] at h1
        nlinarith
      have hab1 : a + b ≤ 1 := by nlinarith
      rw [convexHull_eq]
      let w3 : Fin 3 → ℝ := fun i => if i = 0 then 1 - a - b else if i = 1 then a else b
      let p3 : Fin 3 → E := fun i => if i = 0 then x else if i = 1 then v₁ else v₂
      have hw3_sum : ∑ i : Fin 3, w3 i = 1 := by
        rw [Fin.sum_univ_three]; simp only [w3]; norm_num; ring
      refine ⟨Fin 3, Finset.univ, w3, p3, ?_, hw3_sum, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [w3, ha, hb]; linarith
      · intro i _; fin_cases i <;> simp [p3]
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hw3_sum, Fin.sum_univ_three]
        simp only [w3, p3, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Fin.reduceEq,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        module
    · refine convexHull_min ?_ (hF2.1.isPolytope hPoly).convex
      rintro z (rfl | rfl | rfl)
      · exact hxF
      · exact hv₁F
      · exact hv₂F
  have hF_verts : {v | IsVertex F v} = {x, v₁, v₂} := by
    apply Set.Subset.antisymm
    · intro v hvF; exact extremePoints_convexHull_subset (hF_hull ▸ hvF)
    · rintro v (rfl | rfl | rfl)
      · exact ⟨hxF, fun a ha b hb hsg => hx.2 (hF2.1.1 ha) (hF2.1.1 hb) hsg⟩
      · exact ⟨hv₁F, fun a ha b hb hsg => hxv₁.2.1.2 (hF2.1.1 ha) (hF2.1.1 hb) hsg⟩
      · exact ⟨hv₂F, fun a ha b hb hsg => hxv₂.2.1.2 (hF2.1.1 ha) (hF2.1.1 hb) hsg⟩
  have hF_card : {v | IsVertex F v}.ncard = 3 := by
    rw [hF_verts, Set.ncard_insert_of_notMem (by simp [hxv₁.2.2.1, hxv₂.2.2.1]), Set.ncard_pair hv12]
  exact hNoTri F hF2 ⟨hF2.1.isPolytope hPoly, hF2.2, hF_card⟩

/-- Direct consequence of Lemma 2.5(1)+(2): on a polytope of dimension `≥ 2` without triangular
two-faces, every vertex `x` at the first positive vertex height above a facet `A = minFace K t`
that is strictly below the maximum height on `K` (`∃ y ∈ K, t x < t y`) has a unique descending
neighbor `u ∈ A` such that every relative light illuminating `u` in `A` illuminates `x` in `K`. -/
theorem first_layer_transfer_of_no_triangle {K : Set E} (hPoly : IsPolytope K)
    (hd : 2 ≤ affineDim K) (hNoTri : HasNoTriangularTwoFace K)
    (t : E →ᵃ[ℝ] ℝ) (ht0 : ∀ z ∈ K, 0 ≤ t z) (hA0 : ∀ z ∈ minFace K t, t z = 0)
    (hAfacet : IsFacet K (minFace K t))
    {x : E} (hx : IsVertex K x) (hxt0 : 0 < t x) (hxtmax : ∃ y ∈ K, t x < t y)
    (hfirst : ∀ w, IsVertex K w → 0 < t w → t x ≤ t w) :
    ∃ u : E, IsVertex (minFace K t) u ∧
      (∀ g : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, g z ≤ g x) → ∀ z ∈ minFace K t, g z ≤ g u) ∧
      (∀ v : E, IlluminatesBy (minFace K t) v u → IlluminatesBy K v x) := by
  obtain ⟨u, ⟨hxu, htu⟩, huniq_edge⟩ := lemma_2_5_part2 hPoly hd hNoTri t ht0 hA0 hx hxt0 hxtmax hfirst
  have htu0 : t u = 0 := by
    rcases eq_or_lt_of_le (ht0 u hxu.2.1.1) with h0 | hp
    · exact h0.symm
    · linarith [hfirst u hxu.2.1 hp]
  have huA : u ∈ minFace K t := ⟨hxu.2.1.1, fun y hy => htu0.symm ▸ ht0 y hy⟩
  have huA_vert : IsVertex (minFace K t) u := ⟨huA, fun a ha b hb hsg => hxu.2.1.2 ha.1 hb.1 hsg⟩
  have huniq_path : ∀ w, IsVertex (minFace K t) w → DescendingEdgePath K t x w → w = u := by
    intro w hwA hpath
    cases hpath with
    | refl => linarith [hA0 x hwA.1]
    | @step _ y _ hxy hty hrest =>
      have hyu : y = u := huniq_edge y ⟨hxy, hty⟩
      subst hyu
      cases hrest with
      | refl => rfl
      | @step _ z _ hzu htz _ =>
        linarith [ht0 z hzu.2.1.1, htu0]
  have hp1 := lemma_2_5_part1 hPoly hd t ht0 hA0 hx hxt0 hxtmax huA_vert huniq_path
  exact ⟨u, huA_vert, hp1.1, hp1.2 hAfacet⟩

end LemmaFirst

end FewLevelIllumination
