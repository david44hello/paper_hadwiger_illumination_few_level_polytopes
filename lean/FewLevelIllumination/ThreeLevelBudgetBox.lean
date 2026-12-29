-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.ThreeLevelBudgetBase

/-!
# Section 6.2–6.3: Box-Case and Geometry Helpers for the Triangle-Budget Induction

Intermediate structural and geometric lemmas supporting the inductive step of Theorem 1.3
(helper lemmas only; the complete proof of `theorem_1_3_proof` is in `ThreeLevelBudget.lean`).
-/

@[expose] public section

namespace FewLevelIllumination

section ThreeLevelBudgetBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem budget_range_bounds {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : t '' K = Set.Icc (0 : ℝ) 1) (z : E) (hz : z ∈ K) :
    0 ≤ t z ∧ t z ≤ 1 := by
  have hm : t z ∈ t '' K := ⟨z, hz, rfl⟩
  rwa [ht] at hm

private theorem budget_restrict_face {K A F : Set E}
    (hA : IsExposedFace K A) (hF : F ⊆ K) (hAF : A ⊆ F) :
    IsExposedFace F A := by
  obtain ⟨_, hAne, p, hp, hAp⟩ := hA
  refine ⟨hAF, hAne, p, fun z hz => hp z (hF hz), ?_⟩
  ext z
  constructor
  · intro hz
    have hm : z ∈ {u ∈ K | p u = 0} := by rwa [← hAp]
    exact ⟨hAF hz, hm.2⟩
  · rintro ⟨hzF, hz0⟩
    rw [hAp]
    exact ⟨hF hzF, hz0⟩

private theorem budget_parallelotope_symmetry {P : Set E} (hP : IsParallelotope P) :
    ∃ m ∈ P, ∀ x ∈ P, 2 • m - x ∈ P := by
  obtain ⟨e, _, he⟩ := hP
  let mid : Fin (affineDim P) → ℝ := fun _ => 1 / 2
  have hmid_cube : mid ∈ unitCube (affineDim P) := fun _ => by norm_num [mid]
  refine ⟨e mid, (Set.ext_iff.mp he (e mid)).mp ⟨mid, hmid_cube, rfl⟩, ?_⟩
  intro x hx
  have hx' : x ∈ e '' unitCube (affineDim P) := (Set.ext_iff.mp he x).mpr hx
  obtain ⟨u, hu, rfl⟩ := hx'
  let u' : Fin (affineDim P) → ℝ := fun i => 1 - u i
  have hu'_cube : u' ∈ unitCube (affineDim P) := fun i =>
    ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩
  have hline : AffineMap.lineMap u u' (1 / 2 : ℝ) = mid := by
    ext i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u', mid]
    ring
  have hmap := congrArg e hline
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at hmap
  have heq : 2 • e mid - e u = e u' := by
    have h2 : (2 : ℝ) • e mid = (2 : ℝ) • ((1 - (1 / 2 : ℝ)) • e u + (1 / 2 : ℝ) • e u') := by
      rw [hmap]
    rw [smul_add, smul_smul, smul_smul] at h2
    norm_num at h2
    have h2' : (2 : ℕ) • e mid = e u + e u' := by
      simpa [two_smul] using h2
    rw [h2', add_sub_cancel_left]
  rw [heq]
  exact (Set.ext_iff.mp he (e u')).mp ⟨u', hu'_cube, rfl⟩

set_option maxHeartbeats 1600000 in
theorem budget_nonexpanding_box {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hC : IsFacet K {z ∈ K | budgetReverse t z = 0})
    (hbox : IsParallelotope {z ∈ K | t z = 0})
    (hcost : ¬ BudgetCheapEnd K t)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  set B := {z ∈ K | t z = 0}
  set C := {z ∈ K | t z = 1}
  set p := affineDim B
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : p + 1 = affineDim K := hB.2.2.2.2
  have hp2 : 2 ≤ p := by omega
  have hCfac : IsFacet K C := by
    change IsFacet K {z ∈ K | t z = 1}
    rwa [← budget_reverse_zero]
  have hCe : IsExposedFace K C := ⟨hCfac.1, hCfac.2.1, hCfac.2.2.2.1⟩
  have hCd : affineDim C = p := by
    have := hCfac.2.2.2.2; omega
  have hbody : IsConvexBody K := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  obtain ⟨e, he_inj, he_img⟩ := hbox
  have he_mem : ∀ u ∈ unitCube p, e u ∈ B := fun u hu => (Set.ext_iff.mp he_img (e u)).mp ⟨u, hu, rfl⟩
  have he0_B : e 0 ∈ B := he_mem 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  have he0_K : e 0 ∈ K := hB.1 he0_B
  have hte0 : t (e 0) = 0 := he0_B.2
  obtain ⟨c₀, hc₀⟩ := hCe.2.1
  have hc₀K : c₀ ∈ K := hc₀.1
  have htc₀ : t c₀ = 1 := hc₀.2
  let v : Fin p → E := fun i => e.linear (Pi.single i 1)
  let vt : E := c₀ - e 0
  have hv_eq : ∀ i, v i = e (Pi.single i 1) - e 0 := fun i => by
    have h := e.map_vadd 0 (Pi.single i (1 : ℝ))
    simp only [vadd_eq_add, add_zero] at h
    dsimp only [v]
    rw [h, add_sub_cancel_right]
  have hv_memB : ∀ i, v i ∈ vectorSpan ℝ B := fun i => by
    rw [hv_eq]
    have h1 : Pi.single i (1 : ℝ) ∈ unitCube p := fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    exact budget_difference_mem he0_B (he_mem _ h1)
  have hv_memK : ∀ i, v i ∈ vectorSpan ℝ K := fun i =>
    budget_span_subset hB.1 (hv_memB i)
  have hvt_memK : vt ∈ vectorSpan ℝ K := budget_difference_mem he0_K hc₀K
  have htv : ∀ i, t.linear (v i) = 0 := fun i =>
    affineMap_linear_eq_zero_of_const_on (F := B) (φ := t) (c := 0) (fun _ h => h.2) _ (hv_memB i)
  have htvt : t.linear vt = 1 := by
    rw [budget_height_difference, htc₀, hte0, sub_zero]
  have helin : ∀ u : Fin p → ℝ, e.linear u = ∑ i, u i • v i := fun u => by
    have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have he_expand : ∀ u : Fin p → ℝ, e u - e 0 = ∑ i, u i • v i := fun u => by
    have h := e.map_vadd 0 u
    simp only [vadd_eq_add, add_zero] at h
    rw [h, add_sub_cancel_right, helin]
  -- Construct linear isomorphism Φ : (Fin p → ℝ) × ℝ → vectorSpan ℝ K.
  let Φ : (Fin p → ℝ) × ℝ →ₗ[ℝ] E :=
    { toFun := fun a => e.linear a.1 + a.2 • vt
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
      map_smul' := fun r a => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hsub : e.linear (a.1 - b.1) + (a.2 - b.2) • vt = 0 := by
      have : Φ a - Φ b = 0 := sub_eq_zero.mpr hab
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_sub, sub_smul]
      rw [show e.linear a.1 - e.linear b.1 + (a.2 • vt - b.2 • vt) =
        e.linear a.1 + a.2 • vt - (e.linear b.1 + b.2 • vt) by abel]
      exact this
    have ht0 := congrArg t.linear hsub
    rw [map_add, map_smul, map_zero, helin, map_sum] at ht0
    have hsum0 : ∑ i, t.linear ((a.1 - b.1) i • v i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [map_smul, htv i, smul_zero]
    rw [hsum0, zero_add, htvt, smul_eq_mul, mul_one] at ht0
    have h2 : a.2 = b.2 := sub_eq_zero.mp ht0
    rw [h2, sub_self, zero_smul, add_zero] at hsub
    have h1 : a.1 = b.1 := by
      have he' : e a.1 = e b.1 := by
        have hA := e.map_vadd 0 a.1
        have hB' := e.map_vadd 0 b.1
        simp only [vadd_eq_add, add_zero] at hA hB'
        have hsub' : e.linear a.1 = e.linear b.1 := sub_eq_zero.mp (by rw [← map_sub]; exact hsub)
        rw [hA, hB', hsub']
      exact he_inj he'
    exact Prod.ext h1 h2
  have hΦ_range : LinearMap.range Φ = vectorSpan ℝ K := by
    have hle : LinearMap.range Φ ≤ vectorSpan ℝ K := by
      rintro _ ⟨⟨u, s⟩, rfl⟩
      change e.linear u + s • vt ∈ vectorSpan ℝ K
      rw [helin]
      exact (vectorSpan ℝ K).add_mem
        ((vectorSpan ℝ K).sum_mem fun i _ => (vectorSpan ℝ K).smul_mem _ (hv_memK i))
        ((vectorSpan ℝ K).smul_mem _ hvt_memK)
    have hdim_range : Module.finrank ℝ (LinearMap.range Φ) = affineDim K := by
      rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_self]
      exact hBd
    exact Submodule.eq_of_le_of_finrank_eq hle hdim_range
  obtain ⟨Ucomp, hUcomp⟩ := exists_isCompl (LinearMap.range Φ)
  let projΦ : E →ₗ[ℝ] LinearMap.range Φ := (LinearMap.range Φ).projectionOnto Ucomp hUcomp
  let invΦ : E →ₗ[ℝ] (Fin p → ℝ) × ℝ := (LinearEquiv.ofInjective Φ hΦ_inj).symm.toLinearMap.comp projΦ
  have hinvΦ_apply : ∀ u : Fin p → ℝ, ∀ s : ℝ, invΦ (e.linear u + s • vt) = (u, s) := fun u s => by
    have hmem : e.linear u + s • vt ∈ LinearMap.range Φ := ⟨(u, s), rfl⟩
    change (LinearEquiv.ofInjective Φ hΦ_inj).symm (projΦ (Φ (u, s))) = (u, s)
    have hp : projΦ (Φ (u, s)) = ⟨Φ (u, s), hmem⟩ :=
      Submodule.projectionOnto_apply_left hUcomp ⟨Φ (u, s), hmem⟩
    rw [hp]
    exact (LinearEquiv.ofInjective Φ hΦ_inj).symm_apply_apply (u, s)
  let xLin : Fin p → (E →ₗ[ℝ] ℝ) := fun i =>
    (LinearMap.proj i).comp ((LinearMap.fst ℝ (Fin p → ℝ) ℝ).comp invΦ)
  let xCoord : Fin p → (E →ᵃ[ℝ] ℝ) := fun i =>
    (xLin i).toAffineMap - AffineMap.const ℝ E (xLin i (e 0))
  have hxCoord_val : ∀ i z, xCoord i z = xLin i (z - e 0) := fun i z => by
    change xLin i z - xLin i (e 0) = xLin i (z - e 0)
    rw [map_sub]
  have hxLin_v : ∀ i j, xLin i (v j) = if j = i then 1 else 0 := fun i j => by
    have h := hinvΦ_apply (Pi.single j 1) 0
    rw [zero_smul, add_zero] at h
    change ((invΦ (v j)).1) i = _
    dsimp only [v]
    rw [h]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hji), hji]
  have hxLin_vt : ∀ i, xLin i vt = 0 := fun i => by
    have h := hinvΦ_apply 0 1
    rw [map_zero, zero_add, one_smul] at h
    change ((invΦ vt).1) i = 0
    rw [h]
    rfl
  have hxCoord_e : ∀ i u, xCoord i (e u) = u i := fun i u => by
    rw [hxCoord_val, he_expand, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, hxLin_v, if_pos rfl, smul_eq_mul, mul_one]
    · intro j _ hji; rw [map_smul, hxLin_v, if_neg hji, smul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hspan_expand : ∀ z ∈ affineSpan ℝ K,
      z - e 0 = ∑ i, xCoord i z • v i + t z • vt := by
    intro z hz
    have hmem : z - e 0 ∈ LinearMap.range Φ := by
      rw [hΦ_range]
      exact sub_mem_vectorSpan_of_mem_affineSpan hz (subset_affineSpan ℝ K he0_K)
    obtain ⟨⟨u, s⟩, hus⟩ := hmem
    have hus' : e.linear u + s • vt = z - e 0 := hus
    have hinv := congrArg invΦ hus'.symm
    rw [hinvΦ_apply] at hinv
    have hxi : ∀ i, xCoord i z = u i := fun i => by
      rw [hxCoord_val]
      change ((invΦ (z - e 0)).1) i = u i
      rw [hinv]
    have hts : t z = s := by
      have h1 := congrArg t.linear hus'.symm
      rw [budget_height_difference, hte0, sub_zero, map_add, map_smul, helin, map_sum] at h1
      have hsum0 : ∑ i, t.linear (u i • v i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [map_smul, htv i, smul_zero]
      rw [hsum0, zero_add, htvt, smul_eq_mul, mul_one] at h1
      exact h1
    rw [← hus', helin, hts]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hxi i]
  -- Shear horizontal coordinates by the ridge facets along each axis.
  let Spos := {y | IsVertex K y ∧ 0 < t y}
  have hSpos_fin : Spos.Finite := (budget_finite_vertices hK).subset fun _ h => h.1
  have hSpos_ne : hSpos_fin.toFinset.Nonempty := by
    have hex : ∃ y, IsVertex K y ∧ 0 < t y := by
      by_contra! hall
      have hle : ∀ z ∈ K, t z ∈ Set.Iic (0 : ℝ) := budget_vertex_range hK t (convex_Iic _) hall
      have hc0_le : t c₀ ≤ 0 := hle c₀ hc₀K
      linarith [htc₀]
    obtain ⟨y, hy, hty⟩ := hex
    exact ⟨y, hSpos_fin.mem_toFinset.mpr ⟨hy, hty⟩⟩
  have hmin0 : ∀ i : Fin p, ∃ y0 ∈ Spos,
      ∀ y ∈ Spos, xCoord i y0 / t y0 ≤ xCoord i y / t y := fun i => by
    obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image hSpos_fin.toFinset (fun y => xCoord i y / t y) hSpos_ne
    exact ⟨y0, hSpos_fin.mem_toFinset.mp hy0, fun y hy => hmin y (hSpos_fin.mem_toFinset.mpr hy)⟩
  have hmin1 : ∀ i : Fin p, ∃ y1 ∈ Spos,
      ∀ y ∈ Spos, (1 - xCoord i y1) / t y1 ≤ (1 - xCoord i y) / t y := fun i => by
    obtain ⟨y1, hy1, hmin⟩ := Finset.exists_min_image hSpos_fin.toFinset (fun y => (1 - xCoord i y) / t y) hSpos_ne
    exact ⟨y1, hSpos_fin.mem_toFinset.mp hy1, fun y hy => hmin y (hSpos_fin.mem_toFinset.mpr hy)⟩
  choose y0 hy0 hmin0_le using hmin0
  choose y1 hy1 hmin1_le using hmin1
  let lam0 : Fin p → ℝ := fun i => xCoord i (y0 i) / t (y0 i)
  let lam1 : Fin p → ℝ := fun i => (1 - xCoord i (y1 i)) / t (y1 i)
  let X : Fin p → (E →ᵃ[ℝ] ℝ) := fun i => xCoord i - (lam0 i) • t
  let w : Fin p → ℝ := fun i => -(lam0 i + lam1 i)
  let vt' : E := vt + ∑ i, lam0 i • v i
  have hvt'_memK : vt' ∈ vectorSpan ℝ K :=
    (vectorSpan ℝ K).add_mem hvt_memK
      ((vectorSpan ℝ K).sum_mem fun i _ => (vectorSpan ℝ K).smul_mem _ (hv_memK i))
  have hX_apply : ∀ i z, X i z = xCoord i z - lam0 i * t z := fun _ _ => rfl
  have hX_e : ∀ i u, X i (e u) = u i := fun i u => by
    rw [hX_apply, hxCoord_e]
    have hteu : t (e u) = 0 := by
      have h := budget_height_difference t (e u) (e 0)
      rw [he_expand, map_sum] at h
      have hsum0 : ∑ j, t.linear (u j • v j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [map_smul, htv j, smul_zero]
      rw [hsum0, hte0, sub_zero] at h
      exact h.symm
    rw [hteu, mul_zero, sub_zero]
  have hX_lin : ∀ i u, (X i).linear u = xLin i u - lam0 i * t.linear u := fun i u => by
    have h := budget_height_difference (X i) (e 0 + u) (e 0)
    have ht' := budget_height_difference t (e 0 + u) (e 0)
    rw [add_sub_cancel_left] at h ht'
    rw [h, hX_apply, hX_apply, hxCoord_val, hxCoord_val, add_sub_cancel_left, sub_self, (xLin i).map_zero, ht']
    ring
  have hX_lin_v : ∀ i j, (X i).linear (v j) = if j = i then 1 else 0 := fun i j => by
    rw [hX_lin, hxLin_v, htv, mul_zero, sub_zero]
  have hX_lin_vt' : ∀ i, (X i).linear vt' = 0 := fun i => by
    rw [hX_lin]
    dsimp only [vt']
    rw [map_add, map_add, map_sum, map_sum, hxLin_vt, htvt]
    have h1 : ∑ j, xLin i (lam0 j • v j) = lam0 i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, hxLin_v, if_pos rfl, smul_eq_mul, mul_one]
      · intro j _ hji; rw [map_smul, hxLin_v, if_neg hji, smul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h2 : ∑ j, t.linear (lam0 j • v j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_smul, htv j, smul_zero]
    rw [h1, h2, zero_add, add_zero, mul_one, sub_self]
  have ht_lin_vt' : t.linear vt' = 1 := by
    dsimp only [vt']
    rw [map_add, map_sum, htvt]
    have h2 : ∑ j, t.linear (lam0 j • v j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_smul, htv j, smul_zero]
    rw [h2, add_zero]
  have hspan_expand' : ∀ z ∈ affineSpan ℝ K,
      z - e 0 = ∑ i, X i z • v i + t z • vt' := fun z hz => by
    rw [hspan_expand z hz]
    dsimp only [vt']
    rw [smul_add, Finset.smul_sum]
    have hsum : ∑ i, X i z • v i + ∑ i, t z • (lam0 i • v i) = ∑ i, xCoord i z • v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hX_apply, smul_smul, ← add_smul]
      congr 1; ring
    calc ∑ i, xCoord i z • v i + t z • vt
        = (∑ i, X i z • v i + ∑ i, t z • (lam0 i • v i)) + t z • vt := by rw [hsum]
      _ = ∑ i, X i z • v i + (t z • vt + ∑ i, t z • (lam0 i • v i)) := by abel
  have haff_expand : ∀ (φ : E →ᵃ[ℝ] ℝ) (z : E), z ∈ affineSpan ℝ K →
      φ z = φ (e 0) + ∑ i, φ.linear (v i) * X i z + φ.linear vt' * t z := fun φ z hz => by
    have h1 := budget_height_difference φ z (e 0)
    rw [hspan_expand' z hz, map_add, map_sum, map_smul, smul_eq_mul] at h1
    have h2 : ∑ i, φ.linear (X i z • v i) = ∑ i, φ.linear (v i) * X i z :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [h2] at h1
    linarith
  have hX_nn : ∀ i, ∀ z ∈ K, 0 ≤ X i z := fun i => by
    apply budget_vertex_range hK (X i) (convex_Ici 0)
    intro y hy
    change 0 ≤ X i y
    rcases (budget_range_bounds ht y hy.1).1.eq_or_lt with h0 | hpos
    · have hyB : y ∈ B := ⟨hy.1, h0.symm⟩
      rw [← he_img] at hyB
      obtain ⟨u, hu, rfl⟩ := hyB
      rw [hX_e]; exact (hu i).1
    · have hle := hmin0_le i y ⟨hy, hpos⟩
      have hmul := (le_div_iff₀ hpos).mp hle
      rw [hX_apply]; linarith
  have hX_upper : ∀ i, ∀ z ∈ K, X i z ≤ 1 + w i * t z := fun i => by
    let q : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 + (w i) • t - X i
    have hq_nn : ∀ z ∈ K, 0 ≤ q z := by
      apply budget_vertex_range hK q (convex_Ici 0)
      intro y hy
      change 0 ≤ 1 + w i * t y - X i y
      rcases (budget_range_bounds ht y hy.1).1.eq_or_lt with h0 | hpos
      · have hyB : y ∈ B := ⟨hy.1, h0.symm⟩
        rw [← he_img] at hyB
        obtain ⟨u, hu, rfl⟩ := hyB
        rw [hX_e, ← h0]; linarith [(hu i).2]
      · have hle := hmin1_le i y ⟨hy, hpos⟩
        have hmul := (le_div_iff₀ hpos).mp hle
        rw [hX_apply]; dsimp only [w, lam1] at *; linarith
    intro z hz
    have := hq_nn z hz
    change 0 ≤ 1 + w i * t z - X i z at this
    linarith
  have hX_y0 : ∀ i, X i (y0 i) = 0 := fun i => by
    rw [hX_apply]; dsimp only [lam0]
    rw [div_mul_cancel₀ _ (hy0 i).2.ne', sub_self]
  have hX_y1 : ∀ i, X i (y1 i) = 1 + w i * t (y1 i) := fun i => by
    rw [hX_apply]; dsimp only [w, lam1]
    have hmul : (1 - xCoord i (y1 i)) / t (y1 i) * t (y1 i) = 1 - xCoord i (y1 i) :=
      div_mul_cancel₀ _ (hy1 i).2.ne'
    linarith
  -- Step 1: Rule out expanding box (∃ i₀, 0 < w i₀) using ¬ BudgetCheapEnd K t.
  have hw_nonpos : ∀ i : Fin p, w i ≤ 0 := by
    by_contra! hex
    obtain ⟨i₀, hwi₀⟩ := hex
    obtain ⟨P, hP, hPrange, hPrep⟩ := budget_finite_tests hK (by omega)
    let score : (E →ᵃ[ℝ] ℝ) → ℝ := fun φ =>
      let s := ∑ j ∈ Finset.univ.erase i₀, |φ.linear (v j)|
      if s = 0 then 0 else (|φ.linear (v i₀)| * (w i₀ / 2) + |φ.linear vt'|) / s
    obtain ⟨M0, hM0⟩ := (hP.image score).bddAbove
    let M : ℝ := max M0 0 + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right M0 (0 : ℝ)]
    have hM_gt : ∀ φ ∈ P, score φ < M := fun φ hφ => by
      have hle : score φ ≤ M0 := hM0 ⟨φ, hφ, rfl⟩
      dsimp only [M]; linarith [le_max_left M0 (0 : ℝ)]
    let dir : ({j : Fin p // j ≠ i₀} → Bool) → E := fun τ =>
      vt' + (w i₀ / 2) • v i₀ + ∑ j : {j : Fin p // j ≠ i₀}, (if τ j then -M else M) • v j.1
    let W : Finset E := Finset.univ.image dir
    have hWcard : W.card ≤ 2 ^ (affineDim K - 2) := by
      have h1 : W.card ≤ Fintype.card ({j : Fin p // j ≠ i₀} → Bool) := by
        calc W.card ≤ (Finset.univ : Finset ({j : Fin p // j ≠ i₀} → Bool)).card := Finset.card_image_le
          _ = Fintype.card ({j : Fin p // j ≠ i₀} → Bool) := rfl
      have hcard_neq : Fintype.card {j : Fin p // j ≠ i₀} = p - 1 := by
        rw [Fintype.card_subtype_compl]; simp
      rw [Fintype.card_fun, Fintype.card_bool, hcard_neq] at h1
      have hpow : affineDim K - 2 = p - 1 := by omega
      rwa [hpow]
    apply hcost
    refine ⟨W, hWcard, ?_⟩
    intro z hz htz
    have hzB : z ∈ B := ⟨hz.1, htz⟩
    rw [← he_img] at hzB
    obtain ⟨u, hu, rfl⟩ := hzB
    -- Since e u is a vertex of B, each coordinate u j ∈ {0, 1}.
    have hu01 : ∀ j : Fin p, u j = 0 ∨ u j = 1 := by
      intro j
      by_contra! hne
      have h0 : 0 < u j := lt_of_le_of_ne (hu j).1 (Ne.symm hne.1)
      have h1 : u j < 1 := lt_of_le_of_ne (hu j).2 hne.2
      let δ := min (u j) (1 - u j)
      have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
      let u1 : Fin p → ℝ := Function.update u j (u j - δ)
      let u2 : Fin p → ℝ := Function.update u j (u j + δ)
      have hu1 : u1 ∈ unitCube p := fun k => by
        by_cases hk : k = j
        · subst hk; simp only [u1, Function.update_self, Set.mem_Icc]
          exact ⟨by linarith [min_le_left (u k) (1 - u k)], by linarith⟩
        · simp only [u1, Function.update_of_ne hk]; exact hu k
      have hu2 : u2 ∈ unitCube p := fun k => by
        by_cases hk : k = j
        · subst hk; simp only [u2, Function.update_self, Set.mem_Icc]
          exact ⟨by linarith, by linarith [min_le_right (u k) (1 - u k)]⟩
        · simp only [u2, Function.update_of_ne hk]; exact hu k
      have hmid : (1 / 2 : ℝ) • u1 + (1 / 2 : ℝ) • u2 = u := by
        ext k; by_cases hk : k = j
        · subst hk; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, u2, Function.update_self]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, u2, Function.update_of_ne hk]; ring
      have hseg : e u ∈ openSegment ℝ (e u1) (e u2) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        have hline : AffineMap.lineMap u1 u2 (1 / 2 : ℝ) = u := by
          rw [AffineMap.lineMap_apply_module]; norm_num; exact hmid
        have hm := congrArg e hline
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at hm
        norm_num at hm; exact hm
      have heq := hz.2 (hB.1 (he_mem u1 hu1)) (hB.1 (he_mem u2 hu2)) hseg
      have hu_eq : u1 = u := he_inj heq
      have hkj := congrFun hu_eq j
      simp only [u1, Function.update_self] at hkj
      linarith
    let τ : {j : Fin p // j ≠ i₀} → Bool := fun j => decide (u j.1 = 1)
    refine ⟨dir τ, Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩, ?_⟩
    have hdir_span : dir τ ∈ vectorSpan ℝ K := by
      dsimp only [dir]
      exact (vectorSpan ℝ K).add_mem
        ((vectorSpan ℝ K).add_mem hvt'_memK ((vectorSpan ℝ K).smul_mem _ (hv_memK i₀)))
        ((vectorSpan ℝ K).sum_mem fun j _ => (vectorSpan ℝ K).smul_mem _ (hv_memK j.1))
    apply budget_inward_of_tests hP hPrange hPrep hz.1 hdir_span
    intro φ hφ hφz
    have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
      have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩
      rw [hPrange φ hφ] at hm; exact hm.1
    -- For every coordinate j, moving inward from u along axis j increases φ.
    have hsign : ∀ j : Fin p, (if u j = 1 then -1 else (1 : ℝ)) * φ.linear (v j) = |φ.linear (v j)| := by
      intro j
      let u' : Fin p → ℝ := Function.update u j (if u j = 1 then 0 else 1)
      have hu' : u' ∈ unitCube p := fun k => by
        by_cases hk : k = j
        · subst hk; simp only [u', Function.update_self]; split_ifs <;> simp
        · simp only [u', Function.update_of_ne hk]; exact hu k
      have hdiff : e u' - e u = (if u j = 1 then -1 else (1 : ℝ)) • v j := by
        have h1 := he_expand u'
        have h2 := he_expand u
        have hsub : e u' - e u = ∑ k, (u' k - u k) • v k := by
          calc e u' - e u = (e u' - e 0) - (e u - e 0) := by abel
            _ = ∑ k, u' k • v k - ∑ k, u k • v k := by rw [h1, h2]
            _ = ∑ k, (u' k - u k) • v k := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
        rw [hsub, Finset.sum_eq_single j]
        · rcases hu01 j with h0 | h1'
          · simp [u', h0]
          · simp [u', h1']
        · intro k _ hkj; simp [u', Function.update_of_ne hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hnn := hφ_nn (e u') (hB.1 (he_mem u' hu'))
      have hval := budget_height_difference φ (e u') (e u)
      rw [hφz, sub_zero, hdiff, map_smul, smul_eq_mul] at hval
      have hge : 0 ≤ (if u j = 1 then -1 else (1 : ℝ)) * φ.linear (v j) := by linarith
      split_ifs at hge ⊢
      · rw [neg_one_mul] at hge ⊢; rw [abs_of_nonpos (by linarith)]
      · rw [one_mul] at hge ⊢; rw [abs_of_nonneg hge]
    have hdir_eval : φ.linear (dir τ) =
        φ.linear vt' + φ.linear (v i₀) * (w i₀ / 2) +
          M * ∑ j ∈ Finset.univ.erase i₀, |φ.linear (v j)| := by
      dsimp only [dir]
      rw [map_add, map_add, map_smul, smul_eq_mul, map_sum, Finset.mul_sum]
      rw [mul_comm (w i₀ / 2)]
      congr 1
      have hsum_eq : ∑ j : {j : Fin p // j ≠ i₀}, φ.linear ((if τ j then -M else M) • v j.1) =
          ∑ j ∈ Finset.univ.erase i₀, M * |φ.linear (v j)| := by
        refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
        have hs := hsign j.1
        dsimp only [τ]
        by_cases hj : u j.1 = 1
        · simp only [hj, decide_true, ↓reduceIte] at hs ⊢
          have : -M * φ.linear (v j.1) = M * (-1 * φ.linear (v j.1)) := by ring
          rw [this, hs]
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          have : M * φ.linear (v j.1) = M * (1 * φ.linear (v j.1)) := by ring
          rw [this, hs]
      exact hsum_eq
    rw [hdir_eval]
    set s := ∑ j ∈ Finset.univ.erase i₀, |φ.linear (v j)|
    by_cases hs0 : s = 0
    · -- Only coordinate i₀ and t can appear in φ.
      have hzero_other : ∀ j ≠ i₀, φ.linear (v j) = 0 := fun j hji => by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (φ.linear (v k)))).mp hs0
        exact abs_eq_zero.mp (hall j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      have hφ_form : ∀ y ∈ K, φ y = φ (e 0) + φ.linear (v i₀) * X i₀ y + φ.linear vt' * t y := fun y hy => by
        rw [haff_expand φ y (subset_affineSpan ℝ K hy)]
        have hsum_single : ∑ j, φ.linear (v j) * X j y = φ.linear (v i₀) * X i₀ y := by
          rw [Finset.sum_eq_single i₀]
          · intro j _ hji; rw [hzero_other j hji, zero_mul]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hsum_single]
      have hφz_eq := hφ_form (e u) hz.1
      rw [hφz, hX_e, htz, mul_zero, add_zero] at hφz_eq
      rw [hs0, mul_zero, add_zero]
      rcases lt_trichotomy (φ.linear (v i₀)) 0 with hneg | h0 | hpos
      · have hu1 : u i₀ = 1 := by
          have hs := hsign i₀
          by_contra hne
          rw [if_neg hne, one_mul] at hs
          linarith [abs_nonneg (φ.linear (v i₀))]
        rw [hu1, mul_one] at hφz_eq
        have h1 := hφ_nn (y1 i₀) (hy1 i₀).1.1
        rw [hφ_form (y1 i₀) (hy1 i₀).1.1, hX_y1] at h1
        have h2 : 0 ≤ (φ.linear (v i₀) * w i₀ + φ.linear vt') * t (y1 i₀) := by linarith
        have h3 : 0 ≤ φ.linear (v i₀) * w i₀ + φ.linear vt' :=
          nonneg_of_mul_nonneg_left h2 (hy1 i₀).2
        nlinarith
      · rw [h0, zero_mul, add_zero] at hφz_eq ⊢
        have h1mem : (1 : ℝ) ∈ φ '' K := by rw [hPrange φ hφ]; exact ⟨zero_le_one, le_rfl⟩
        obtain ⟨y, hy, hφy⟩ := h1mem
        have := hφ_form y hy
        rw [h0, zero_mul, add_zero, ← hφz_eq, zero_add] at this
        have hty_le := (budget_range_bounds ht y hy).2
        have hty_nn := (budget_range_bounds ht y hy).1
        nlinarith
      · have hu0 : u i₀ = 0 := by
          have hs := hsign i₀
          rcases hu01 i₀ with h | h
          · exact h
          · rw [if_pos h, neg_one_mul] at hs
            linarith [abs_nonneg (φ.linear (v i₀))]
        rw [hu0, mul_zero, add_zero] at hφz_eq
        have h0' := hφ_nn (y0 i₀) (hy0 i₀).1.1
        rw [hφ_form (y0 i₀) (hy0 i₀).1.1, hX_y0, mul_zero, add_zero, ← hφz_eq, zero_add] at h0'
        have hvt_nn : 0 ≤ φ.linear vt' := nonneg_of_mul_nonneg_left h0' (hy0 i₀).2
        nlinarith
    · have hs_pos : 0 < s := lt_of_le_of_ne
        (Finset.sum_nonneg fun j _ => abs_nonneg _) (Ne.symm hs0)
      have hlt := hM_gt φ hφ
      dsimp only [score] at hlt
      rw [if_neg hs0] at hlt
      have hmul := (div_lt_iff₀ hs_pos).mp hlt
      have habs1 : -|φ.linear (v i₀)| ≤ φ.linear (v i₀) := neg_abs_le _
      have habs2 : -|φ.linear vt'| ≤ φ.linear vt' := neg_abs_le _
      nlinarith
  -- Now K ⊆ [0, 1]^p × [0, 1]: every X i lies in [0, 1] on K.
  have hX_le1 : ∀ i, ∀ z ∈ K, X i z ≤ 1 := fun i z hz => by
    have h1 := hX_upper i z hz
    have ht0 := (budget_range_bounds ht z hz).1
    have hwi := hw_nonpos i
    nlinarith
  -- Every X i = 0 defines a facet of K!
  have hX_facet : ∀ i : Fin p, IsFacet K {z ∈ K | X i z = 0} := fun i => by
    set Fi := {z ∈ K | X i z = 0}
    have hFe : IsExposedFace K Fi := ⟨fun _ h => h.1, ⟨e 0, he0_K, by rw [hX_e]; rfl⟩, X i, hX_nn i, rfl⟩
    have hne : Fi ≠ K := by
      intro he
      have h1 : Pi.single i (1 : ℝ) ∈ unitCube p := fun j => by
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have hm : e (Pi.single i 1) ∈ Fi := by rw [he]; exact hB.1 (he_mem _ h1)
      have := hm.2
      rw [hX_e, Pi.single_eq_same] at this
      norm_num at this
    have hlt := budget_face_dim_lt hFe hne
    -- Fi contains v j for all j ≠ i and y0 i - e 0 (which has t > 0), spanning p dimensions!
    let S : Finset E := (Finset.univ.erase i).image v ∪ {y0 i - e 0}
    have hS_le : Submodule.span ℝ (S : Set E) ≤ vectorSpan ℝ Fi := by
      rw [Submodule.span_le]
      intro z hz
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
        Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
        and_true, Set.mem_singleton_iff] at hz
      rcases hz with ⟨j, hji, rfl⟩ | rfl
      · rw [hv_eq]
        have h1 : Pi.single j (1 : ℝ) ∈ unitCube p := fun k => by
          by_cases h : k = j
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        refine budget_difference_mem (show e 0 ∈ Fi from ⟨he0_K, by rw [hX_e]; rfl⟩)
          ⟨hB.1 (he_mem _ h1), by rw [hX_e, Pi.single_eq_of_ne hji.symm]⟩
      · exact budget_difference_mem (show e 0 ∈ Fi from ⟨he0_K, by rw [hX_e]; rfl⟩)
          ⟨(hy0 i).1.1, hX_y0 i⟩
    -- Prove finrank (span S) = p via linear independence of {v j | j ≠ i} ∪ {y0 i - e 0}.
    let fvec : Option {j : Fin p // j ≠ i} → E := fun o =>
      match o with
      | none => y0 i - e 0
      | some j => v j.1
    have hfind : LinearIndependent ℝ fvec := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ht0 := congrArg t.linear ha
      rw [map_sum, map_zero, Fintype.sum_option] at ht0
      have hsum0 : ∑ j : {j : Fin p // j ≠ i}, t.linear (a (some j) • v j.1) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [map_smul, htv j.1, smul_zero]
      rw [hsum0, add_zero, map_smul, smul_eq_mul, budget_height_difference, hte0, sub_zero] at ht0
      have ha0 : a none = 0 := (mul_eq_zero.mp ht0).resolve_right (hy0 i).2.ne'
      intro o
      cases o with
      | none => exact ha0
      | some k =>
        have hxk := congrArg (X k.1).linear ha
        rw [map_sum, map_zero, Fintype.sum_option, ha0, zero_smul, map_zero, zero_add] at hxk
        rw [Finset.sum_eq_single k] at hxk
        · rw [map_smul, hX_lin_v, if_pos rfl, smul_eq_mul, mul_one] at hxk
          exact hxk
        · intro j _ hjk
          rw [map_smul, hX_lin_v, if_neg (fun h => hjk (Subtype.ext h)), smul_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
    have hrange_sub : Set.range fvec ⊆ (S : Set E) := by
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [S, fvec]
      | some j =>
        simp only [S, fvec, Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
          Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact Or.inl ⟨j.1, j.2, rfl⟩
    have hdim_ge : p ≤ affineDim Fi := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fvec)) ≤ affineDim Fi :=
        Submodule.finrank_mono ((Submodule.span_mono hrange_sub).trans hS_le)
      have hcard_neq : Fintype.card {j : Fin p // j ≠ i} = p - 1 := by
        rw [Fintype.card_subtype_compl]; simp
      rw [finrank_span_eq_card hfind, Fintype.card_option, hcard_neq] at h1
      omega
    exact ⟨hFe.1, hFe.2.1, hne, hFe.2.2, by omega⟩
  -- Step 2: Note vectorSpan ℝ C = vectorSpan ℝ B (both codim 1 in K with t constant).
  have hVC_span : vectorSpan ℝ C = vectorSpan ℝ B := by
    have hle : vectorSpan ℝ C ≤ vectorSpan ℝ B := by
      have htC := affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ h => h.2)
      intro u hu
      have huK : u ∈ LinearMap.range Φ := hΦ_range ▸ budget_span_subset hCfac.1 hu
      obtain ⟨⟨a, s⟩, has⟩ := huK
      have ht0 := htC u hu
      rw [← has] at ht0
      change t.linear (e.linear a + s • vt) = 0 at ht0
      rw [map_add, map_smul, helin, map_sum, htvt, smul_eq_mul, mul_one] at ht0
      have hsum0 : ∑ k, t.linear (a k • v k) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [map_smul, htv k, smul_zero]
      rw [hsum0, zero_add] at ht0
      rw [← has]
      change e.linear a + s • vt ∈ vectorSpan ℝ B
      rw [ht0, zero_smul, add_zero, helin]
      exact (vectorSpan ℝ B).sum_mem fun k _ => (vectorSpan ℝ B).smul_mem _ (hv_memB k)
    exact Submodule.eq_of_le_of_finrank_eq hle hCd
  -- Split on whether every facet slack of K involves at most one horizontal coordinate.
  by_cases hmulti : ∃ (A : Set E) (φ : E →ᵃ[ℝ] ℝ),
      IsFacet K A ∧ (∀ z ∈ K, 0 ≤ φ z) ∧ A = {z ∈ K | φ z = 0} ∧
      2 ≤ (Finset.univ.filter fun i : Fin p => φ.linear (v i) ≠ 0).card
  · -- Subcase 2: Some facet slack involves ≥ 2 horizontal coordinates.
    obtain ⟨A, φ, hAfac, hφ_nn, hAeq, hcard_ge2⟩ := hmulti
    set Supp := Finset.univ.filter fun i : Fin p => φ.linear (v i) ≠ 0
    have hSupp_le2 : Supp.card ≤ 2 := by
      -- On B = e '' [0, 1]^p, toggling coordinates in Supp one by one produces Supp.card + 1 values!
      by_contra! hgt
      have h3φ : (φ '' {y | IsVertex K y}).ncard ≤ 3 := h3 A hAfac φ hφ_nn hAeq
      let uMin : Fin p → ℝ := fun i => if 0 ≤ φ.linear (v i) then 0 else 1
      have hstep_pos : ∀ i ∈ Supp, 0 < |φ.linear (v i)| := fun i hi =>
        abs_pos.mpr (Finset.mem_filter.mp hi).2
      obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ :
          ∃ i1 ∈ Supp, ∃ i2 ∈ Supp, ∃ i3 ∈ Supp, i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
        obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < Supp.card)
        have h1 : 1 < (Supp.erase i1).card := by rw [Finset.card_erase_of_mem hi1]; omega
        obtain ⟨i2, hi2, i3, hi3, h23⟩ := Finset.one_lt_card.mp h1
        exact ⟨i1, hi1, i2, Finset.mem_of_mem_erase hi2, i3, Finset.mem_of_mem_erase hi3,
          (Finset.ne_of_mem_erase hi2).symm, (Finset.ne_of_mem_erase hi3).symm, h23⟩
      let u0 := uMin
      let u1 := Function.update u0 i1 (1 - u0 i1)
      let u2 := Function.update u1 i2 (1 - u1 i2)
      let u3 := Function.update u2 i3 (1 - u2 i3)
      have hcube_vert : ∀ u : Fin p → ℝ, (∀ k, u k = 0 ∨ u k = 1) → IsVertex K (e u) := fun u hu => by
        have huc : u ∈ unitCube p := fun k => by rcases hu k with h | h <;> rw [h] <;> norm_num
        have hBvert : IsVertex B (e u) := by
          refine ⟨he_mem u huc, fun y hy z hz hseg => ?_⟩
          rw [← he_img] at hy hz
          obtain ⟨uy, huy, rfl⟩ := hy
          obtain ⟨uz, huz, rfl⟩ := hz
          obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
          have hline : e (a • uy + b • uz) = e u := by
            have h1 : a • uy + b • uz = AffineMap.lineMap uy uz b := by
              rw [AffineMap.lineMap_apply_module]; congr 2; linarith
            rw [h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
            have h2 : 1 - b = a := by linarith
            rw [h2]; exact hcomb
          have hu_eq : a • uy + b • uz = u := he_inj hline
          have huy_eq : uy = u := by
            ext k
            have hk := congrFun hu_eq k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
            rcases hu k with h | h <;> nlinarith [(huy k).1, (huy k).2, (huz k).1, (huz k).2]
          exact by rw [huy_eq]
        exact IsExposedFace.isVertex_of_isVertex hBe hBvert
      have hu0_01 : ∀ k, u0 k = 0 ∨ u0 k = 1 := fun k => by dsimp only [u0, uMin]; split_ifs <;> simp
      have hu1_01 : ∀ k, u1 k = 0 ∨ u1 k = 1 := fun k => by
        by_cases hk : k = i1
        · subst hk; simp only [u1, Function.update_self]; rcases hu0_01 k with h | h <;> simp [h]
        · simp only [u1, Function.update_of_ne hk]; exact hu0_01 k
      have hu2_01 : ∀ k, u2 k = 0 ∨ u2 k = 1 := fun k => by
        by_cases hk : k = i2
        · subst hk; simp only [u2, Function.update_self]; rcases hu1_01 k with h | h <;> simp [h]
        · simp only [u2, Function.update_of_ne hk]; exact hu1_01 k
      have hu3_01 : ∀ k, u3 k = 0 ∨ u3 k = 1 := fun k => by
        by_cases hk : k = i3
        · subst hk; simp only [u3, Function.update_self]; rcases hu2_01 k with h | h <;> simp [h]
        · simp only [u3, Function.update_of_ne hk]; exact hu2_01 k
      have hstep : ∀ (u : Fin p → ℝ) (k : Fin p), u k = uMin k →
          φ (e (Function.update u k (1 - u k))) - φ (e u) = |φ.linear (v k)| := fun u k huk => by
        have hdiff : e (Function.update u k (1 - u k)) - e u = (1 - 2 * u k) • v k := by
          calc e (Function.update u k (1 - u k)) - e u
              = (e (Function.update u k (1 - u k)) - e 0) - (e u - e 0) := by abel
            _ = ∑ j, (Function.update u k (1 - u k) j - u j) • v j := by
                rw [he_expand, he_expand, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
            _ = (1 - 2 * u k) • v k := by
                rw [Finset.sum_eq_single k]
                · simp only [Function.update_self]; congr 1; ring
                · intro j _ hjk; simp [Function.update_of_ne hjk]
                · intro h; exact (h (Finset.mem_univ k)).elim
        rw [← budget_height_difference, hdiff, map_smul, smul_eq_mul, huk]
        dsimp only [uMin]
        by_cases h : 0 ≤ φ.linear (v k)
        · rw [if_pos h, abs_of_nonneg h]; ring
        · rw [if_neg h, abs_of_neg (not_le.mp h)]; ring
      have hd1 : φ (e u1) - φ (e u0) = |φ.linear (v i1)| := hstep u0 i1 rfl
      have hd2 : φ (e u2) - φ (e u1) = |φ.linear (v i2)| :=
        hstep u1 i2 (by simp [u1, u0, Function.update_of_ne h12.symm])
      have hd3 : φ (e u3) - φ (e u2) = |φ.linear (v i3)| :=
        hstep u2 i3 (by simp [u2, u1, u0, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm])
      have hp1 := hstep_pos i1 hi1
      have hp2 := hstep_pos i2 hi2
      have hp3 := hstep_pos i3 hi3
      let Vals : Finset ℝ := {φ (e u0), φ (e u1), φ (e u2), φ (e u3)}
      have hsub : (Vals : Set ℝ) ⊆ φ '' {y | IsVertex K y} := by
        intro r hr
        simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨e u0, hcube_vert u0 hu0_01, rfl⟩
        · exact ⟨e u1, hcube_vert u1 hu1_01, rfl⟩
        · exact ⟨e u2, hcube_vert u2 hu2_01, rfl⟩
        · exact ⟨e u3, hcube_vert u3 hu3_01, rfl⟩
      have hcard4 : Vals.card = 4 := by
        have h01 : φ (e u0) ≠ φ (e u1) := by linarith
        have h02 : φ (e u0) ≠ φ (e u2) := by linarith
        have h03 : φ (e u0) ≠ φ (e u3) := by linarith
        have h12 : φ (e u1) ≠ φ (e u2) := by linarith
        have h13 : φ (e u1) ≠ φ (e u3) := by linarith
        have h23 : φ (e u2) ≠ φ (e u3) := by linarith
        simp [Vals, h01, h02, h03, h12, h13, h23]
      have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image φ)
      rw [Set.ncard_coe_finset, hcard4] at hle
      omega
    have hSupp_eq2 : Supp.card = 2 := by omega
    obtain ⟨i, j, hij, hSupp_pair⟩ := Finset.card_eq_two.mp hSupp_eq2
    have hi_ne : φ.linear (v i) ≠ 0 := by
      have hi_in : i ∈ Supp := by rw [hSupp_pair]; exact Finset.mem_insert_self i _
      exact (Finset.mem_filter.mp hi_in).2
    have hj_ne : φ.linear (v j) ≠ 0 := by
      have hj_in : j ∈ Supp := by rw [hSupp_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact (Finset.mem_filter.mp hj_in).2
    have hother_zero : ∀ k, k ≠ i → k ≠ j → φ.linear (v k) = 0 := fun k hki hkj => by
      by_contra hne
      have hm : k ∈ Supp := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hSupp_pair] at hm
      simp [hki, hkj] at hm
    -- Helper: corner vertices of B are vertices of K.
    have hBvertK : ∀ u : Fin p → ℝ, (∀ k, u k = 0 ∨ u k = 1) → IsVertex K (e u) := fun u hu => by
      have huc : u ∈ unitCube p := fun k => by rcases hu k with h | h <;> rw [h] <;> norm_num
      have hBvert : IsVertex B (e u) := by
        refine ⟨he_mem u huc, fun y hy z hz hseg => ?_⟩
        rw [← he_img] at hy hz
        obtain ⟨uy, huy, rfl⟩ := hy
        obtain ⟨uz, huz, rfl⟩ := hz
        obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
        have hline : e (a • uy + b • uz) = e u := by
          have h1 : a • uy + b • uz = AffineMap.lineMap uy uz b := by
            rw [AffineMap.lineMap_apply_module]; congr 2; linarith
          rw [h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
          have h2 : 1 - b = a := by linarith
          rw [h2]; exact hcomb
        have hu_eq : a • uy + b • uz = u := he_inj hline
        have huy_eq : uy = u := by
          ext k
          have hk := congrFun hu_eq k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          rcases hu k with h | h <;> nlinarith [(huy k).1, (huy k).2, (huz k).1, (huz k).2]
        exact by rw [huy_eq]
      exact IsExposedFace.isVertex_of_isVertex hBe hBvert
    let u00 : Fin p → ℝ := fun k => if 0 ≤ φ.linear (v k) then 0 else 1
    let u10 := Function.update u00 i (1 - u00 i)
    let u01 := Function.update u00 j (1 - u00 j)
    let u11 := Function.update u10 j (1 - u10 j)
    have h00_01 : ∀ k, u00 k = 0 ∨ u00 k = 1 := fun k => by dsimp only [u00]; split_ifs <;> simp
    have h10_01 : ∀ k, u10 k = 0 ∨ u10 k = 1 := fun k => by
      by_cases hk : k = i
      · subst hk; simp only [u10, Function.update_self]; rcases h00_01 k with h | h <;> simp [h]
      · simp only [u10, Function.update_of_ne hk]; exact h00_01 k
    have h01_01 : ∀ k, u01 k = 0 ∨ u01 k = 1 := fun k => by
      by_cases hk : k = j
      · subst hk; simp only [u01, Function.update_self]; rcases h00_01 k with h | h <;> simp [h]
      · simp only [u01, Function.update_of_ne hk]; exact h00_01 k
    have h11_01 : ∀ k, u11 k = 0 ∨ u11 k = 1 := fun k => by
      by_cases hk : k = j
      · subst hk; simp only [u11, Function.update_self]; rcases h10_01 k with h | h <;> simp [h]
      · simp only [u11, Function.update_of_ne hk]; exact h10_01 k
    have hφ_B : ∀ u : Fin p → ℝ,
        φ (e u) - φ (e u00) =
          |φ.linear (v i)| * (if 0 ≤ φ.linear (v i) then u i else 1 - u i) +
          |φ.linear (v j)| * (if 0 ≤ φ.linear (v j) then u j else 1 - u j) := fun u => by
      have h1 := budget_height_difference φ (e u) (e u00)
      have hdiff : e u - e u00 = ∑ k, (u k - u00 k) • v k := by
        calc e u - e u00 = (e u - e 0) - (e u00 - e 0) := by abel
          _ = ∑ k, (u k - u00 k) • v k := by
              rw [he_expand, he_expand, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
      rw [hdiff, map_sum] at h1
      have hsum : ∑ k, φ.linear ((u k - u00 k) • v k) =
          φ.linear ((u i - u00 i) • v i) + φ.linear ((u j - u00 j) • v j) := by
        rw [← Finset.sum_subset (show ({i, j} : Finset (Fin p)) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [map_smul, hother_zero k hk.1 hk.2, smul_zero]
      rw [hsum, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have hterm : ∀ k, (u k - u00 k) * φ.linear (v k) =
          |φ.linear (v k)| * (if 0 ≤ φ.linear (v k) then u k else 1 - u k) := fun k => by
        dsimp only [u00]
        by_cases h : 0 ≤ φ.linear (v k)
        · rw [if_pos h, if_pos h, abs_of_nonneg h]; ring
        · rw [if_neg h, if_neg h, abs_of_neg (not_le.mp h)]; ring
      rw [hterm i, hterm j] at h1
      exact h1.symm
    have hval10 : φ (e u10) = φ (e u00) + |φ.linear (v i)| := by
      have h := hφ_B u10
      have hi' : (if 0 ≤ φ.linear (v i) then u10 i else 1 - u10 i) = 1 := by
        dsimp only [u10, u00]; simp only [Function.update_self]; split_ifs <;> norm_num
      have hj' : (if 0 ≤ φ.linear (v j) then u10 j else 1 - u10 j) = 0 := by
        dsimp only [u10, u00]; rw [Function.update_of_ne hij.symm]; split_ifs <;> norm_num
      rw [hi', hj'] at h; linarith
    have hval01 : φ (e u01) = φ (e u00) + |φ.linear (v j)| := by
      have h := hφ_B u01
      have hi' : (if 0 ≤ φ.linear (v i) then u01 i else 1 - u01 i) = 0 := by
        dsimp only [u01, u00]; rw [Function.update_of_ne hij]; split_ifs <;> norm_num
      have hj' : (if 0 ≤ φ.linear (v j) then u01 j else 1 - u01 j) = 1 := by
        dsimp only [u01, u00]; simp only [Function.update_self]; split_ifs <;> norm_num
      rw [hi', hj'] at h; linarith
    have hval11 : φ (e u11) = φ (e u00) + |φ.linear (v i)| + |φ.linear (v j)| := by
      have h := hφ_B u11
      have hi' : (if 0 ≤ φ.linear (v i) then u11 i else 1 - u11 i) = 1 := by
        dsimp only [u11, u10, u00]; rw [Function.update_of_ne hij]; simp only [Function.update_self]; split_ifs <;> norm_num
      have hj' : (if 0 ≤ φ.linear (v j) then u11 j else 1 - u11 j) = 1 := by
        dsimp only [u11, u10, u00]; simp only [Function.update_self]; rw [Function.update_of_ne hij.symm]; split_ifs <;> norm_num
      rw [hi', hj'] at h; linarith
    have h3φ : (φ '' {y | IsVertex K y}).ncard ≤ 3 := h3 A hAfac φ hφ_nn hAeq
    have habs_eq : |φ.linear (v i)| = |φ.linear (v j)| := by
      by_contra hne
      have hpi : 0 < |φ.linear (v i)| := abs_pos.mpr hi_ne
      have hpj : 0 < |φ.linear (v j)| := abs_pos.mpr hj_ne
      let Vals : Finset ℝ := {φ (e u00), φ (e u10), φ (e u01), φ (e u11)}
      have hsub : (Vals : Set ℝ) ⊆ φ '' {y | IsVertex K y} := by
        intro r hr
        simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨e u00, hBvertK u00 h00_01, rfl⟩
        · exact ⟨e u10, hBvertK u10 h10_01, rfl⟩
        · exact ⟨e u01, hBvertK u01 h01_01, rfl⟩
        · exact ⟨e u11, hBvertK u11 h11_01, rfl⟩
      have hcard4 : Vals.card = 4 := by
        simp only [Vals]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; linarith
        · simp; exact ⟨by intro h; apply hne; linarith, by linarith⟩
        · simp; refine ⟨by linarith, by linarith, by linarith⟩
      have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image φ)
      rw [Set.ncard_coe_finset, hcard4] at hle
      omega
    have hmin_zero : φ (e u00) = 0 := by
      have hnn := hφ_nn (e u00) (hB.1 (he_mem u00 (fun k => by rcases h00_01 k with h | h <;> rw [h] <;> norm_num)))
      by_contra hne
      have hpos0 : 0 < φ (e u00) := lt_of_le_of_ne hnn (Ne.symm hne)
      have hpi : 0 < |φ.linear (v i)| := abs_pos.mpr hi_ne
      have hA_vert : ∃ a, IsVertex K a ∧ φ a = 0 := by
        have hAe : IsExposedFace K A := ⟨hAfac.1, hAfac.2.1, hAfac.2.2.2.1⟩
        have hAp := IsExposedFace.isPolytope hK hAe
        have hneV : (Set.extremePoints ℝ A).Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          have := hAp.eq_convexHull_extremePoints
          rw [hem, convexHull_empty] at this
          obtain ⟨a, ha⟩ := hAe.2.1
          rw [this] at ha; exact ha
        obtain ⟨a, ha⟩ := hneV
        exact ⟨a, IsExposedFace.isVertex_of_isVertex hAe ha, (hAeq ▸ ha.1).2⟩
      obtain ⟨a0, ha0, hφa0⟩ := hA_vert
      let Vals : Finset ℝ := {0, φ (e u00), φ (e u10), φ (e u11)}
      have hsub : (Vals : Set ℝ) ⊆ φ '' {y | IsVertex K y} := by
        intro r hr
        simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨a0, ha0, hφa0⟩
        · exact ⟨e u00, hBvertK u00 h00_01, rfl⟩
        · exact ⟨e u10, hBvertK u10 h10_01, rfl⟩
        · exact ⟨e u11, hBvertK u11 h11_01, rfl⟩
      have hcard4 : Vals.card = 4 := by
        simp only [Vals]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; linarith
        · simp; exact ⟨by linarith, by linarith⟩
        · simp; refine ⟨by linarith, by linarith, by linarith⟩
      have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image φ)
      rw [Set.ncard_coe_finset, hcard4] at hle
      omega
    -- Normalize L := |a_i|⁻¹ • φ = di + dj - lam * t!
    let α0 := |φ.linear (v i)|
    have hα0_pos : 0 < α0 := abs_pos.mpr hi_ne
    let L : E →ᵃ[ℝ] ℝ := α0⁻¹ • φ
    let di : E →ᵃ[ℝ] ℝ := if 0 ≤ φ.linear (v i) then X i else AffineMap.const ℝ E 1 - X i
    let dj : E →ᵃ[ℝ] ℝ := if 0 ≤ φ.linear (v j) then X j else AffineMap.const ℝ E 1 - X j
    let lam : ℝ := -α0⁻¹ * φ.linear vt'
    have hdi_range : ∀ z ∈ K, 0 ≤ di z ∧ di z ≤ 1 := fun z hz => by
      dsimp only [di]; split_ifs
      · exact ⟨hX_nn i z hz, hX_le1 i z hz⟩
      · exact ⟨by change 0 ≤ 1 - X i z; linarith [hX_le1 i z hz],
               by change 1 - X i z ≤ 1; linarith [hX_nn i z hz]⟩
    have hdj_range : ∀ z ∈ K, 0 ≤ dj z ∧ dj z ≤ 1 := fun z hz => by
      dsimp only [dj]; split_ifs
      · exact ⟨hX_nn j z hz, hX_le1 j z hz⟩
      · exact ⟨by change 0 ≤ 1 - X j z; linarith [hX_le1 j z hz],
               by change 1 - X j z ≤ 1; linarith [hX_nn j z hz]⟩
    have hL_formula : ∀ z ∈ affineSpan ℝ K, L z = di z + dj z - lam * t z := fun z hz => by
      change α0⁻¹ * φ z = _
      have h1 := haff_expand φ z hz
      have hsum : ∑ k, φ.linear (v k) * X k z = φ.linear (v i) * X i z + φ.linear (v j) * X j z := by
        rw [← Finset.sum_subset (show ({i, j} : Finset (Fin p)) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hother_zero k hk.1 hk.2, zero_mul]
      rw [hsum] at h1
      have h00 := haff_expand φ (e u00) (subset_affineSpan ℝ K (hB.1 (he_mem u00 (fun k => by rcases h00_01 k with h | h <;> rw [h] <;> norm_num))))
      have hsum00 : ∑ k, φ.linear (v k) * X k (e u00) = φ.linear (v i) * u00 i + φ.linear (v j) * u00 j := by
        rw [← Finset.sum_subset (show ({i, j} : Finset (Fin p)) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hij, hX_e, hX_e]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hother_zero k hk.1 hk.2, zero_mul]
      have htu00 : t (e u00) = 0 := (he_mem u00 (fun k => by rcases h00_01 k with h | h <;> rw [h] <;> norm_num)).2
      rw [hmin_zero, hsum00, htu00, mul_zero, add_zero] at h00
      have hterm : ∀ k, |φ.linear (v k)| = α0 →
          α0⁻¹ * (φ.linear (v k) * (X k z - u00 k)) =
            (if 0 ≤ φ.linear (v k) then X k else AffineMap.const ℝ E 1 - X k) z := fun k hk => by
        dsimp only [u00]
        by_cases h : 0 ≤ φ.linear (v k)
        · rw [if_pos h, if_pos h, sub_zero]
          have heq : φ.linear (v k) = α0 := by rw [← hk, abs_of_nonneg h]
          rw [heq, ← mul_assoc, inv_mul_cancel₀ hα0_pos.ne', one_mul]
        · rw [if_neg h, if_neg h]
          have heq : φ.linear (v k) = -α0 := by
            have := abs_of_neg (not_le.mp h); rw [← hk]; linarith
          change α0⁻¹ * (φ.linear (v k) * (X k z - 1)) = 1 - X k z
          rw [heq]; field_simp [hα0_pos.ne']; ring
      have hti := hterm i rfl
      have htj := hterm j habs_eq.symm
      change α0⁻¹ * φ z = di z + dj z - lam * t z
      have hφz : φ z = φ.linear (v i) * (X i z - u00 i) + φ.linear (v j) * (X j z - u00 j) + φ.linear vt' * t z := by linarith
      rw [hφz, mul_add, mul_add, hti, htj]
      dsimp only [di, dj, lam]; ring
    have hL_nn : ∀ z ∈ K, 0 ≤ L z := fun z hz => mul_nonneg (inv_pos.mpr hα0_pos).le (hφ_nn z hz)
    have hL_A : A = {z ∈ K | L z = 0} := by
      rw [hAeq]; ext z; simp only [Set.mem_setOf_eq]
      change (z ∈ K ∧ φ z = 0) ↔ (z ∈ K ∧ α0⁻¹ * φ z = 0)
      simp [hα0_pos.ne']
    have hlam_pos : 0 < lam := by
      by_contra! hle
      have hA_sub : A ⊆ {z ∈ K | X i z = u00 i ∧ X j z = u00 j} := by
        intro z hz
        rw [hL_A] at hz
        have hLz := hL_formula z (subset_affineSpan ℝ K hz.1)
        have h1 := (hdi_range z hz.1).1
        have h2 := (hdj_range z hz.1).1
        have ht0 := (budget_range_bounds ht z hz.1).1
        have hdi0 : di z = 0 := by nlinarith [hz.2, hLz, h1, h2, ht0, hle]
        have hdj0 : dj z = 0 := by nlinarith [hz.2, hLz, h1, h2, ht0, hle]
        refine ⟨hz.1, ?_, ?_⟩
        · dsimp only [di, u00] at hdi0 ⊢; split_ifs at hdi0 ⊢
          · exact hdi0
          · change 1 - X i z = 0 at hdi0; linarith
        · dsimp only [dj, u00] at hdj0 ⊢; split_ifs at hdj0 ⊢
          · exact hdj0
          · change 1 - X j z = 0 at hdj0; linarith
      have hdi_van : ∀ u ∈ vectorSpan ℝ A, (X i).linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := A) (φ := X i) (c := u00 i) (fun z hz => (hA_sub hz).2.1)
      have hdj_van : ∀ u ∈ vectorSpan ℝ A, (X j).linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := A) (φ := X j) (c := u00 j) (fun z hz => (hA_sub hz).2.2)
      have hxi_ne : ∃ u ∈ vectorSpan ℝ K, (X i).linear u ≠ 0 :=
        ⟨v i, hv_memK i, by rw [hX_lin_v, if_pos rfl]; exact one_ne_zero⟩
      obtain ⟨r, hr⟩ := linear_eq_smul_of_codim_one (budget_span_subset hAfac.1) hAfac.2.2.2.2 hdi_van hdj_van hxi_ne
      have h1 := hr (v j) (hv_memK j)
      rw [hX_lin_v, if_pos rfl, hX_lin_v, if_neg hij.symm, mul_zero] at h1
      norm_num at h1
    have hL_le2 : ∀ z ∈ K, L z ≤ 2 := fun z hz => by
      rw [hL_formula z (subset_affineSpan ℝ K hz)]
      have ht0 := (budget_range_bounds ht z hz).1
      linarith [(hdi_range z hz).2, (hdj_range z hz).2, mul_nonneg hlam_pos.le ht0]
    -- On V(K), L takes ONLY {0, 1, 2}.
    have hL_vals : ∀ y, IsVertex K y → L y = 0 ∨ L y = 1 ∨ L y = 2 := by
      intro y hy
      by_contra! hne
      have h3L : (L '' {z | IsVertex K z}).ncard ≤ 3 := h3 A hAfac L hL_nn hL_A
      have hL00 : L (e u00) = 0 := by change α0⁻¹ * φ (e u00) = 0; rw [hmin_zero, mul_zero]
      have hL10 : L (e u10) = 1 := by
        change α0⁻¹ * φ (e u10) = 1; rw [hval10, hmin_zero, zero_add]
        exact inv_mul_cancel₀ hα0_pos.ne'
      have hL11 : L (e u11) = 2 := by
        change α0⁻¹ * φ (e u11) = 2; rw [hval11, hmin_zero, zero_add, habs_eq]
        dsimp only [α0]; rw [habs_eq]; field_simp [abs_pos.mpr hj_ne |>.ne']; ring
      let Vals : Finset ℝ := {0, 1, 2, L y}
      have hsub : (Vals : Set ℝ) ⊆ L '' {z | IsVertex K z} := by
        intro r hr
        simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨e u00, hBvertK u00 h00_01, hL00⟩
        · exact ⟨e u10, hBvertK u10 h10_01, hL10⟩
        · exact ⟨e u11, hBvertK u11 h11_01, hL11⟩
        · exact ⟨y, hy, rfl⟩
      have hcard4 : Vals.card = 4 := by
        simp [Vals, Finset.card_insert_of_notMem, hne.1.symm, hne.2.1.symm, hne.2.2.symm]
      have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image L)
      rw [Set.ncard_coe_finset, hcard4] at hle
      omega
    -- On C, L < 2 and L is nonconstant (vectorSpan C = vectorSpan B), so L attains 0 and 1 on V(C)!
    have hL_C_lt2 : ∀ z ∈ C, L z < 2 := fun z hz => by
      rw [hL_formula z (subset_affineSpan ℝ K hz.1), hz.2, mul_one]
      linarith [(hdi_range z hz.1).2, (hdj_range z hz.1).2]
    have hL_C_0_1 : (∃ y, IsVertex C y ∧ L y = 0) ∧ (∃ y, IsVertex C y ∧ L y = 1) := by
      have hCp := IsExposedFace.isPolytope hK hCe
      have hnotconst : ∃ y1 y2, IsVertex C y1 ∧ IsVertex C y2 ∧ L y1 ≠ L y2 := by
        by_contra! hconst
        have hneV : (Set.extremePoints ℝ C).Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          have := hCp.eq_convexHull_extremePoints
          rw [hem, convexHull_empty] at this
          rw [this] at hc₀; exact hc₀
        obtain ⟨y0', hy0'⟩ := hneV
        have hCconst : ∀ z ∈ C, L z = L y0' := fun z hz =>
          budget_vertex_range hCp L (convex_singleton (L y0')) (fun w hw => hconst w y0' hw hy0') z hz
        have hlin := affineMap_linear_eq_zero_of_const_on hCconst
        rw [hVC_span] at hlin
        have hvi := hlin (v i) (hv_memB i)
        change α0⁻¹ * φ.linear (v i) = 0 at hvi
        exact hi_ne ((mul_eq_zero.mp hvi).resolve_left (inv_ne_zero hα0_pos.ne'))
      obtain ⟨y1', y2', hy1', hy2', hne⟩ := hnotconst
      have h1_01 : L y1' = 0 ∨ L y1' = 1 := by
        rcases hL_vals y1' (IsExposedFace.isVertex_of_isVertex hCe hy1') with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · linarith [hL_C_lt2 y1' hy1'.1]
      have h2_01 : L y2' = 0 ∨ L y2' = 1 := by
        rcases hL_vals y2' (IsExposedFace.isVertex_of_isVertex hCe hy2') with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · linarith [hL_C_lt2 y2' hy2'.1]
      rcases h1_01 with h1 | h1 <;> rcases h2_01 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · exact ⟨⟨y1', hy1', h1⟩, ⟨y2', hy2', h2⟩⟩
      · exact ⟨⟨y2', hy2', h2⟩, ⟨y1', hy1', h1⟩⟩
      · exact (hne (h1.trans h2.symm)).elim
    obtain ⟨⟨yc0, hyc0, hLyc0⟩, ⟨yc1, hyc1, hLyc1⟩⟩ := hL_C_0_1
    have hlam_le1 : lam ≤ 1 := by
      have h1 := hL_formula yc1 (subset_affineSpan ℝ K hyc1.1.1)
      rw [hLyc1, hyc1.1.2, mul_one] at h1
      linarith [(hdi_range yc1 hyc1.1.1).2, (hdj_range yc1 hyc1.1.1).2]
    -- Prove ¬ IsParallelotope A!
    have hA_not_box : ¬ IsParallelotope A := by
      intro hAbox
      obtain ⟨mA, hmA, hsymA⟩ := budget_parallelotope_symmetry hAbox
      have htmA : t mA = 1 / 2 := by
        have h0_A : e u00 ∈ A := by
          rw [hL_A]; exact ⟨hB.1 (he_mem u00 (fun k => by rcases h00_01 k with h | h <;> rw [h] <;> norm_num)),
            by change α0⁻¹ * φ (e u00) = 0; rw [hmin_zero, mul_zero]⟩
        have h1_A : yc0 ∈ A := by rw [hL_A]; exact ⟨hyc0.1.1, hLyc0⟩
        have h0' := hsymA (e u00) h0_A
        have h1' := hsymA yc0 h1_A
        have ht_refl : ∀ z, t (2 • mA - z) = 2 * t mA - t z := fun z => by
          have h := t.map_vadd mA (mA - z)
          simp only [vadd_eq_add] at h
          have heq : mA - z + mA = 2 • mA - z := by rw [two_smul]; abel
          rw [heq, budget_height_difference] at h
          linarith
        have htu00 : t (e u00) = 0 := (he_mem u00 (fun k => by rcases h00_01 k with h | h <;> rw [h] <;> norm_num)).2
        have hle1 := (budget_range_bounds ht _ (hAfac.1 h0')).2
        have hge0 := (budget_range_bounds ht _ (hAfac.1 h1')).1
        rw [ht_refl, htu00, sub_zero] at hle1
        rw [ht_refl, hyc0.1.2] at hge0
        linarith
      let α := 2 * di mA
      let β := 2 * dj mA
      have hA1_const : ∀ z ∈ A, t z = 1 → di z = α ∧ dj z = β := fun z hz htz => by
        have hz' := hsymA z hz
        have ht_refl : t (2 • mA - z) = 2 * t mA - t z := by
          have h := t.map_vadd mA (mA - z)
          simp only [vadd_eq_add] at h
          have heq : mA - z + mA = 2 • mA - z := by rw [two_smul]; abel
          rw [heq, budget_height_difference] at h; linarith
        have htz' : t (2 • mA - z) = 0 := by rw [ht_refl, htmA, htz]; ring
        have hLz' : L (2 • mA - z) = 0 := (hL_A ▸ hz').2
        have hform' := hL_formula (2 • mA - z) (subset_affineSpan ℝ K (hAfac.1 hz'))
        rw [hLz', htz', mul_zero, sub_zero] at hform'
        have hdi0 : di (2 • mA - z) = 0 := by
          linarith [(hdi_range _ (hAfac.1 hz')).1, (hdj_range _ (hAfac.1 hz')).1]
        have hdj0 : dj (2 • mA - z) = 0 := by
          linarith [(hdi_range _ (hAfac.1 hz')).1, (hdj_range _ (hAfac.1 hz')).1]
        have haff_refl : ∀ f : E →ᵃ[ℝ] ℝ, f (2 • mA - z) = 2 * f mA - f z := fun f => by
          have h := f.map_vadd mA (mA - z)
          simp only [vadd_eq_add] at h
          have heq : mA - z + mA = 2 • mA - z := by rw [two_smul]; abel
          rw [heq, budget_height_difference] at h; linarith
        rw [haff_refl di] at hdi0
        rw [haff_refl dj] at hdj0
        exact ⟨by dsimp only [α]; linarith, by dsimp only [β]; linarith⟩
      have hαβ_sum : α + β = lam := by
        have h1_A : yc0 ∈ A := by rw [hL_A]; exact ⟨hyc0.1.1, hLyc0⟩
        obtain ⟨hdi_c, hdj_c⟩ := hA1_const yc0 h1_A hyc0.1.2
        have hform := hL_formula yc0 (subset_affineSpan ℝ K hyc0.1.1)
        rw [hLyc0, hdi_c, hdj_c, hyc0.1.2, mul_one] at hform
        linarith
      have hα_pos : 0 < α := by
        have hnn : 0 ≤ α := by dsimp only [α]; linarith [(hdi_range mA (hAfac.1 hmA)).1]
        by_contra hle
        have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hnn
        have hdi_A0 : ∀ z ∈ A, di z = 0 := fun z hz => by
          have hz' := hsymA z hz
          have haff_refl : di (2 • mA - z) = 2 * di mA - di z := by
            have h := di.map_vadd mA (mA - z)
            simp only [vadd_eq_add] at h
            have heq : mA - z + mA = 2 • mA - z := by rw [two_smul]; abel
            rw [heq, budget_height_difference] at h; linarith
          linarith [(hdi_range z (hAfac.1 hz)).1, (hdi_range _ (hAfac.1 hz')).1, haff_refl]
        set Fdi := {z ∈ K | di z = 0}
        have hF_di : IsExposedFace K Fdi :=
          ⟨fun _ h => h.1, ⟨mA, hAfac.1 hmA, hdi_A0 mA hmA⟩, di, fun z hz => (hdi_range z hz).1, rfl⟩
        have hne_K : Fdi ≠ K := by
          intro he
          have hm : e u10 ∈ Fdi := by
            rw [he]; exact (hBvertK u10 h10_01).1
          have hdi1 : di (e u10) = 1 := by
            dsimp only [di]
            by_cases h : 0 ≤ φ.linear (v i)
            · rw [if_pos h, hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X i (e u10) = 1; rw [hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_neg h]; norm_num
          linarith [hm.2]
        have hlt_K := budget_face_dim_lt hF_di hne_K
        have hA_sub : A ⊆ Fdi := fun z hz => ⟨hAfac.1 hz, hdi_A0 z hz⟩
        have hdim_eq : affineDim A = affineDim Fdi := by
          have h1 : affineDim A ≤ affineDim Fdi := Submodule.finrank_mono (budget_span_subset hA_sub)
          have h2 := hAfac.2.2.2.2
          omega
        -- e u01 ∈ {di = 0} \ A, contradicting affineDim A = affineDim {di = 0}!
        have hA_eq_di : A = Fdi := by
          by_contra hne
          have hlt := budget_face_dim_lt (budget_restrict_face ⟨hAfac.1, hAfac.2.1, hAfac.2.2.2.1⟩ hF_di.1 hA_sub) hne
          omega
        have hu01_di : e u01 ∈ Fdi := by
          refine ⟨(hBvertK u01 h01_01).1, ?_⟩
          dsimp only [di]
          by_cases h : 0 ≤ φ.linear (v i)
          · rw [if_pos h, hX_e]; dsimp only [u01, u00]; rw [Function.update_of_ne hij, if_pos h]
          · rw [if_neg h]; change 1 - X i (e u01) = 0; rw [hX_e]; dsimp only [u01, u00]
            rw [Function.update_of_ne hij, if_neg h]; norm_num
        rw [← hA_eq_di, hL_A] at hu01_di
        have hL01 : L (e u01) = 1 := by
          change α0⁻¹ * φ (e u01) = 1; rw [hval01, hmin_zero, zero_add, ← habs_eq]
          exact inv_mul_cancel₀ hα0_pos.ne'
        linarith [hu01_di.2]
      have hβ_pos : 0 < β := by
        have hnn : 0 ≤ β := by dsimp only [β]; linarith [(hdj_range mA (hAfac.1 hmA)).1]
        by_contra hle
        have hβ0 : β = 0 := le_antisymm (not_lt.mp hle) hnn
        have hdj_A0 : ∀ z ∈ A, dj z = 0 := fun z hz => by
          have hz' := hsymA z hz
          have haff_refl : dj (2 • mA - z) = 2 * dj mA - dj z := by
            have h := dj.map_vadd mA (mA - z)
            simp only [vadd_eq_add] at h
            have heq : mA - z + mA = 2 • mA - z := by rw [two_smul]; abel
            rw [heq, budget_height_difference] at h; linarith
          linarith [(hdj_range z (hAfac.1 hz)).1, (hdj_range _ (hAfac.1 hz')).1, haff_refl]
        set Fdj := {z ∈ K | dj z = 0}
        have hF_dj : IsExposedFace K Fdj :=
          ⟨fun _ h => h.1, ⟨mA, hAfac.1 hmA, hdj_A0 mA hmA⟩, dj, fun z hz => (hdj_range z hz).1, rfl⟩
        have hne_K : Fdj ≠ K := by
          intro he
          have hm : e u01 ∈ Fdj := by
            rw [he]; exact (hBvertK u01 h01_01).1
          have hdj1 : dj (e u01) = 1 := by
            dsimp only [dj]
            by_cases h : 0 ≤ φ.linear (v j)
            · rw [if_pos h, hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X j (e u01) = 1; rw [hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_neg h]; norm_num
          linarith [hm.2]
        have hlt_K := budget_face_dim_lt hF_dj hne_K
        have hA_sub : A ⊆ Fdj := fun z hz => ⟨hAfac.1 hz, hdj_A0 z hz⟩
        have hdim_eq : affineDim A = affineDim Fdj := by
          have h1 : affineDim A ≤ affineDim Fdj := Submodule.finrank_mono (budget_span_subset hA_sub)
          have h2 := hAfac.2.2.2.2
          omega
        have hA_eq_dj : A = Fdj := by
          by_contra hne
          have hlt := budget_face_dim_lt (budget_restrict_face ⟨hAfac.1, hAfac.2.1, hAfac.2.2.2.1⟩ hF_dj.1 hA_sub) hne
          omega
        have hu10_dj : e u10 ∈ Fdj := by
          refine ⟨(hBvertK u10 h10_01).1, ?_⟩
          dsimp only [dj]
          by_cases h : 0 ≤ φ.linear (v j)
          · rw [if_pos h, hX_e]; dsimp only [u10, u00]; rw [Function.update_of_ne hij.symm, if_pos h]
          · rw [if_neg h]; change 1 - X j (e u10) = 0; rw [hX_e]; dsimp only [u10, u00]
            rw [Function.update_of_ne hij.symm, if_neg h]; norm_num
        rw [← hA_eq_dj, hL_A] at hu10_dj
        have hL10 : L (e u10) = 1 := by
          change α0⁻¹ * φ (e u10) = 1; rw [hval10, hmin_zero, zero_add]
          exact inv_mul_cancel₀ hα0_pos.ne'
        linarith [hu10_dj.2]
      have hα_lt1 : α < 1 := by linarith
      have hβ_lt1 : β < 1 := by linarith
      -- Since X i and X j are facet slacks, di takes values {0, α, 1} and dj takes {0, β, 1} on V(K).
      have hdi_vals : ∀ y, IsVertex K y → di y = 0 ∨ di y = α ∨ di y = 1 := by
        intro y hy
        by_contra! hne
        have h3Xi : (X i '' {z | IsVertex K z}).ncard ≤ 3 := h3 _ (hX_facet i) (X i) (hX_nn i) rfl
        have h1_A : yc0 ∈ A := by rw [hL_A]; exact ⟨hyc0.1.1, hLyc0⟩
        have hdi_yc0 : di yc0 = α := (hA1_const yc0 h1_A hyc0.1.2).1
        have hcard_di : (di '' {z | IsVertex K z}).ncard ≤ 3 := by
          dsimp only [di]; split_ifs
          · exact h3Xi
          · have heq : (AffineMap.const ℝ E (1 : ℝ) - X i) '' {z | IsVertex K z} =
                (fun r : ℝ => 1 - r) '' (X i '' {z | IsVertex K z}) := by
              ext r; simp only [Set.mem_image]; constructor
              · rintro ⟨z, hz, rfl⟩; exact ⟨X i z, ⟨z, hz, rfl⟩, rfl⟩
              · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
            rw [heq]
            exact (Set.ncard_image_le ((budget_finite_vertices hK).image (X i))).trans h3Xi
        let Vals : Finset ℝ := {0, α, 1, di y}
        have hsub : (Vals : Set ℝ) ⊆ di '' {z | IsVertex K z} := by
          intro r hr
          simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · refine ⟨e u00, hBvertK u00 h00_01, ?_⟩
            dsimp only [di]
            by_cases h : 0 ≤ φ.linear (v i)
            · rw [if_pos h, hX_e]; dsimp only [u00]; rw [if_pos h]
            · rw [if_neg h]; change 1 - X i (e u00) = 0; rw [hX_e]; dsimp only [u00]; rw [if_neg h]; norm_num
          · exact ⟨yc0, IsExposedFace.isVertex_of_isVertex hCe hyc0, hdi_yc0⟩
          · refine ⟨e u10, hBvertK u10 h10_01, ?_⟩
            dsimp only [di]
            by_cases h : 0 ≤ φ.linear (v i)
            · rw [if_pos h, hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X i (e u10) = 1; rw [hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_neg h]; norm_num
          · exact ⟨y, hy, rfl⟩
        have hcard4 : Vals.card = 4 := by
          simp [Vals, Finset.card_insert_of_notMem, hα_pos.ne, hα_lt1.ne,
            hne.1.symm, hne.2.1.symm, hne.2.2.symm]
        have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image di)
        rw [Set.ncard_coe_finset, hcard4] at hle; omega
      have hdj_vals : ∀ y, IsVertex K y → dj y = 0 ∨ dj y = β ∨ dj y = 1 := by
        intro y hy
        by_contra! hne
        have h3Xj : (X j '' {z | IsVertex K z}).ncard ≤ 3 := h3 _ (hX_facet j) (X j) (hX_nn j) rfl
        have h1_A : yc0 ∈ A := by rw [hL_A]; exact ⟨hyc0.1.1, hLyc0⟩
        have hdj_yc0 : dj yc0 = β := (hA1_const yc0 h1_A hyc0.1.2).2
        have hcard_dj : (dj '' {z | IsVertex K z}).ncard ≤ 3 := by
          dsimp only [dj]; split_ifs
          · exact h3Xj
          · have heq : (AffineMap.const ℝ E (1 : ℝ) - X j) '' {z | IsVertex K z} =
                (fun r : ℝ => 1 - r) '' (X j '' {z | IsVertex K z}) := by
              ext r; simp only [Set.mem_image]; constructor
              · rintro ⟨z, hz, rfl⟩; exact ⟨X j z, ⟨z, hz, rfl⟩, rfl⟩
              · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
            rw [heq]
            exact (Set.ncard_image_le ((budget_finite_vertices hK).image (X j))).trans h3Xj
        let Vals : Finset ℝ := {0, β, 1, dj y}
        have hsub : (Vals : Set ℝ) ⊆ dj '' {z | IsVertex K z} := by
          intro r hr
          simp only [Vals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · refine ⟨e u00, hBvertK u00 h00_01, ?_⟩
            dsimp only [dj]
            by_cases h : 0 ≤ φ.linear (v j)
            · rw [if_pos h, hX_e]; dsimp only [u00]; rw [if_pos h]
            · rw [if_neg h]; change 1 - X j (e u00) = 0; rw [hX_e]; dsimp only [u00]; rw [if_neg h]; norm_num
          · exact ⟨yc0, IsExposedFace.isVertex_of_isVertex hCe hyc0, hdj_yc0⟩
          · refine ⟨e u01, hBvertK u01 h01_01, ?_⟩
            dsimp only [dj]
            by_cases h : 0 ≤ φ.linear (v j)
            · rw [if_pos h, hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X j (e u01) = 1; rw [hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_neg h]; norm_num
          · exact ⟨y, hy, rfl⟩
        have hcard4 : Vals.card = 4 := by
          simp [Vals, Finset.card_insert_of_notMem, hβ_pos.ne, hβ_lt1.ne,
            hne.1.symm, hne.2.1.symm, hne.2.2.symm]
        have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image dj)
        rw [Set.ncard_coe_finset, hcard4] at hle; omega
      -- Every vertex of C has (di, dj) ∈ {(α, β), (1, 1)}, confining C to a hyperplane!
      let ψ : E →ᵃ[ℝ] ℝ := (1 - β) • (di - AffineMap.const ℝ E α) - (1 - α) • (dj - AffineMap.const ℝ E β)
      have hψ_vert : ∀ y, IsVertex C y → ψ y = 0 := fun y hy => by
        have hyK := IsExposedFace.isVertex_of_isVertex hCe hy
        rcases hL_vals y hyK with h0 | h1 | h2
        · have hyA : y ∈ A := by rw [hL_A]; exact ⟨hy.1.1, h0⟩
          obtain ⟨h1', h2'⟩ := hA1_const y hyA hy.1.2
          change (1 - β) * (di y - α) - (1 - α) * (dj y - β) = 0
          rw [h1', h2']; ring
        · have hform := hL_formula y (subset_affineSpan ℝ K hy.1.1)
          rw [h1, hy.1.2, mul_one, ← hαβ_sum] at hform
          have hdi1 : di y = 1 := by
            rcases hdi_vals y hyK with h | h | h
            · linarith [(hdj_range y hy.1.1).2]
            · linarith [(hdj_range y hy.1.1).2]
            · exact h
          have hdj1 : dj y = 1 := by
            rcases hdj_vals y hyK with h | h | h
            · linarith [(hdi_range y hy.1.1).2]
            · linarith [(hdi_range y hy.1.1).2]
            · exact h
          change (1 - β) * (di y - α) - (1 - α) * (dj y - β) = 0
          rw [hdi1, hdj1]; ring
        · linarith [hL_C_lt2 y hy.1]
      have hCp := IsExposedFace.isPolytope hK hCe
      have hψ_C0 : ∀ z ∈ C, ψ z = 0 :=
        budget_vertex_range hCp ψ (convex_singleton 0) hψ_vert
      have hψ_lin := affineMap_linear_eq_zero_of_const_on hψ_C0
      rw [hVC_span] at hψ_lin
      have hvi := hψ_lin (v i) (hv_memB i)
      have hψ_vi : ψ.linear (v i) = (1 - β) * di.linear (v i) - (1 - α) * dj.linear (v i) := by
        have h1 := budget_height_difference ψ (e 0 + v i) (e 0)
        have h2 := budget_height_difference di (e 0 + v i) (e 0)
        have h3 := budget_height_difference dj (e 0 + v i) (e 0)
        rw [add_sub_cancel_left] at h1 h2 h3
        have hψ_val : ∀ z, ψ z = (1 - β) * (di z - α) - (1 - α) * (dj z - β) := fun _ => rfl
        rw [h1, hψ_val, hψ_val, h2, h3]; ring
      rw [hψ_vi] at hvi
      have hdi_vi : di.linear (v i) = if 0 ≤ φ.linear (v i) then 1 else -1 := by
        dsimp only [di]; split_ifs
        · rw [hX_lin_v, if_pos rfl]
        · change (0 : ℝ) - (X i).linear (v i) = -1; rw [hX_lin_v, if_pos rfl]; ring
      have hdj_vi : dj.linear (v i) = 0 := by
        dsimp only [dj]; split_ifs
        · rw [hX_lin_v, if_neg hij]
        · change (0 : ℝ) - (X j).linear (v i) = 0; rw [hX_lin_v, if_neg hij]; ring
      rw [hdi_vi, hdj_vi, mul_zero, sub_zero] at hvi
      split_ifs at hvi <;> linarith
    -- Now apply the q = 2 polygon transfer from A to C_A = {L = 2} with a 3-light cover of R!
    let s : E →ᵃ[ℝ] ℝ := (1 / 2 : ℝ) • L
    have hs_apply : ∀ z, s z = L z / 2 := fun z => by change (1 / 2 : ℝ) * L z = L z / 2; ring
    have hs_range : s '' K = Set.Icc (0 : ℝ) 1 := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        rw [hs_apply]; exact ⟨by linarith [hL_nn z hz], by linarith [hL_le2 z hz]⟩
      · have hconv : Convex ℝ (s '' K) := by
          rw [hK.eq_convexHull_extremePoints, AffineMap.image_convexHull]
          exact convex_convexHull ℝ _
        have h0 : (0 : ℝ) ∈ s '' K := ⟨e u00, (hBvertK u00 h00_01).1, by
          rw [hs_apply]; change α0⁻¹ * φ (e u00) / 2 = 0; rw [hmin_zero]; ring⟩
        have h1 : (1 : ℝ) ∈ s '' K := ⟨e u11, (hBvertK u11 h11_01).1, by
          rw [hs_apply]; change α0⁻¹ * φ (e u11) / 2 = 1
          rw [hval11, hmin_zero, zero_add, habs_eq]
          dsimp only [α0]; rw [habs_eq]; field_simp [abs_pos.mpr hj_ne |>.ne']; ring⟩
        intro r hr
        have h := hconv h0 h1 (sub_nonneg.mpr hr.2) hr.1 (by ring : 1 - r + r = 1)
        simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h
    have hs_zero : {z ∈ K | s z = 0} = A := by
      rw [hL_A]; ext z; simp only [Set.mem_setOf_eq, hs_apply]; constructor <;> (rintro ⟨hz, h⟩; exact ⟨hz, by linarith⟩)
    have hAs_fac : IsFacet K {z ∈ K | s z = 0} := by rw [hs_zero]; exact hAfac
    let CA := {z ∈ K | s z = 1}
    have hCA_eq : CA = {z ∈ B | di z = 1 ∧ dj z = 1} := by
      ext z; simp only [CA, B, Set.mem_setOf_eq, hs_apply]
      constructor
      · rintro ⟨hz, h1⟩
        have hLz : L z = 2 := by linarith
        have hform := hL_formula z (subset_affineSpan ℝ K hz)
        have hdi1 := (hdi_range z hz).2
        have hdj1 := (hdj_range z hz).2
        have ht0 := (budget_range_bounds ht z hz).1
        have htz0 : t z = 0 := by nlinarith
        exact ⟨⟨hz, htz0⟩, by nlinarith, by nlinarith⟩
      · rintro ⟨⟨hz, htz0⟩, hdi1, hdj1⟩
        refine ⟨hz, ?_⟩
        rw [hL_formula z (subset_affineSpan ℝ K hz), hdi1, hdj1, htz0]; ring
    -- CA is affinely equivalent to unitCube (p - 2), hence a (p - 2)-parallelotope!
    have hCA_box : IsParallelotope CA ∧ affineDim CA = p - 2 := by
      let Sij : Finset (Fin p) := (Finset.univ.erase i).erase j
      have hSij_card : Sij.card = p - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      let eqv : Fin (p - 2) ≃ {k : Fin p // k ∈ Sij} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSij_card])).symm
      let emb : (Fin (p - 2) → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
        { toFun := fun u k =>
            if hk : k ∈ Sij then u (eqv.symm ⟨k, hk⟩) else u11 k
          linear :=
            { toFun := fun u k =>
                if hk : k ∈ Sij then u (eqv.symm ⟨k, hk⟩) else 0
              map_add' := fun a b => by ext k; by_cases hk : k ∈ Sij <;> simp [hk]
              map_smul' := fun r a => by ext k; by_cases hk : k ∈ Sij <;> simp [hk] }
          map_vadd' := fun a b => by
            ext k; simp only [vadd_eq_add, Pi.add_apply]
            by_cases hk : k ∈ Sij <;> simp [hk] }
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        ext m
        have hk := congrFun hab (eqv m).1
        dsimp only [emb, AffineMap.coe_mk] at hk
        rw [dif_pos (eqv m).2, dif_pos (eqv m).2, Equiv.symm_apply_apply] at hk
        exact hk
      let fCA : (Fin (p - 2) → ℝ) →ᵃ[ℝ] E := e.comp emb
      have hfCA_inj : Function.Injective fCA := he_inj.comp hemb_inj
      have hfCA_img : fCA '' unitCube (p - 2) = CA := by
        rw [hCA_eq]
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩
          have huc : emb u ∈ unitCube p := fun k => by
            dsimp only [emb, AffineMap.coe_mk]
            by_cases hk : k ∈ Sij
            · rw [dif_pos hk]; exact hu _
            · rw [dif_neg hk]; rcases h11_01 k with h | h <;> rw [h] <;> norm_num
          refine ⟨he_mem _ huc, ?_, ?_⟩
          · have hni : i ∉ Sij := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
            dsimp only [di, fCA, AffineMap.comp_apply]
            split_ifs with h
            · rw [hX_e]; dsimp only [emb, AffineMap.coe_mk]; rw [dif_neg hni]
              dsimp only [u11, u10, u00]; rw [Function.update_of_ne hij]; simp [Function.update_self, h]
            · change 1 - X i (e (emb u)) = 1
              rw [hX_e]; dsimp only [emb, AffineMap.coe_mk]; rw [dif_neg hni]
              dsimp only [u11, u10, u00]; rw [Function.update_of_ne hij]; simp [Function.update_self, h]
          · have hnj : j ∉ Sij := fun h => (Finset.mem_erase.mp h).1 rfl
            dsimp only [dj, fCA, AffineMap.comp_apply]
            split_ifs with h
            · rw [hX_e]; dsimp only [emb, AffineMap.coe_mk]; rw [dif_neg hnj]
              dsimp only [u11, u10, u00]; simp [Function.update_self, Function.update_of_ne hij.symm, h]
            · change 1 - X j (e (emb u)) = 1
              rw [hX_e]; dsimp only [emb, AffineMap.coe_mk]; rw [dif_neg hnj]
              dsimp only [u11, u10, u00]; simp [Function.update_self, Function.update_of_ne hij.symm, h]
        · rintro ⟨hzB, hdi1, hdj1⟩
          rw [← he_img] at hzB
          obtain ⟨u, hu, rfl⟩ := hzB
          refine ⟨fun m => u (eqv m).1, fun m => hu (eqv m).1, ?_⟩
          change e (emb (fun m => u (eqv m).1)) = e u
          congr 1; ext k
          dsimp only [emb, AffineMap.coe_mk]
          by_cases hk : k ∈ Sij
          · rw [dif_pos hk]; simp
          · rw [dif_neg hk]
            have hcases : k = i ∨ k = j := by
              simp only [Sij, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hk
              tauto
            rcases hcases with hki | hkj
            · subst k
              dsimp only [di] at hdi1
              by_cases h : 0 ≤ φ.linear (v i)
              · rw [if_pos h, hX_e] at hdi1; dsimp only [u11, u10, u00]; rw [Function.update_of_ne hij, Function.update_self, if_pos h]; linarith
              · rw [if_neg h] at hdi1; change 1 - X i (e u) = 1 at hdi1; rw [hX_e] at hdi1
                dsimp only [u11, u10, u00]; rw [Function.update_of_ne hij, Function.update_self, if_neg h]; linarith
            · subst k
              dsimp only [dj] at hdj1
              by_cases h : 0 ≤ φ.linear (v j)
              · rw [if_pos h, hX_e] at hdj1; dsimp only [u11, u10, u00]; rw [Function.update_self, Function.update_of_ne hij.symm, if_pos h]; linarith
              · rw [if_neg h] at hdj1; change 1 - X j (e u) = 1 at hdj1; rw [hX_e] at hdj1
                dsimp only [u11, u10, u00]; rw [Function.update_self, Function.update_of_ne hij.symm, if_neg h]; linarith
      have hdim_CA : affineDim CA = p - 2 := by
        rw [← hfCA_img, affineDim_image_of_injOn fCA hfCA_inj.injOn, affineDim_unitCube]
      have hpar_CA : IsParallelotope CA := by
        have hcast : Fin (affineDim CA) ≃ Fin (p - 2) := finCongr hdim_CA
        let fCA' : (Fin (affineDim CA) → ℝ) →ᵃ[ℝ] E :=
          fCA.comp (LinearEquiv.funCongrLeft ℝ ℝ hcast.symm).toAffineMap
        refine ⟨fCA', hfCA_inj.comp (LinearEquiv.injective _), ?_⟩
        refine Eq.trans ?_ hfCA_img
        ext z; simp only [Set.mem_image, fCA', AffineMap.comp_apply]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨fun m => u (hcast.symm m), fun m => hu _, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨fun m => u (hcast m), fun m => hu _, by congr 1; ext m; simp⟩
      exact ⟨hpar_CA, hdim_CA⟩
    have hAe : IsExposedFace K A := ⟨hAfac.1, hAfac.2.1, hAfac.2.2.2.1⟩
    have hAdim : affineDim A + 1 = affineDim K := hAfac.2.2.2.2
    have hCAe : IsExposedFace K CA := (budget_opposite_face s hs_range).1
    have hCAp : IsPolytope CA := IsExposedFace.isPolytope hK hCAe
    have hCA_illum : illuminationNumber CA = 2 ^ (p - 2) := by
      rw [illuminationNumber_of_isParallelotope hCA_box.1, hCA_box.2]
    have hAi := ((budget_nat_iff A).mp (ih A hAe (by omega) (by omega) hA_not_box)).1
    have hpowA : (2 : ℕ) ^ (affineDim A - 2) = 2 ^ (p - 2) := by congr 1; omega
    rw [hpowA] at hAi
    have hpowK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ (p - 2) * 2 := by
      have he : affineDim K - 2 = p - 2 + 1 := by omega
      rw [he, pow_succ]
    -- Cover CA in K with 2^(p - 2) lights.
    obtain ⟨WCA, hwCA, hWCA⟩ := budget_general_face_cover hK (by omega) hCAe
      (budget_end_frontiers hK s hs_range).2 (by omega) ih
    have hCA_T0 : triangularTwoFaceCount CA = 0 := by
      by_cases hd0 : affineDim CA = 0
      · have hem : budgetTriangles CA = ∅ := by
          ext G; simp only [budgetTriangles, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hG; have hle : affineDim G ≤ affineDim CA := Submodule.finrank_mono (budget_span_subset hG.1.1.1); have := hG.1.2; omega
        change (budgetTriangles CA).ncard = 0; rw [hem, Set.ncard_empty]
      · exact budget_box_triangle_free hCAp (by omega) (IsExposedFace.isKLevel hK h3 hCAe) hCA_box.1
    rw [hCA_box.2, hCA_T0, add_zero] at hwCA
    have hi1 := budget_transfer_cost hK hd h3 s hs_range hAs_fac WCA
      (fun z hz he => hWCA z hz ⟨hz.1, he⟩)
    rw [hs_zero] at hi1
    have hcount := budget_external_count hK s hs_range hAs_fac
    rw [hs_zero] at hcount
    change triangularTwoFaceCount A + triangularTwoFaceCount CA +
      (budgetExternal K s).ncard ≤ triangularTwoFaceCount K at hcount
    have hs_cnt := budget_sparse_count hK s
    by_cases hsp_ne : (budgetSparseSet K s).Nonempty
    · -- Nonempty sparse set: build normalized polygon R at s = 1/2, prove ¬ IsParallelotope R, get ≤ 3 lights!
      let Wsub := vectorSpan ℝ CA
      have hWK : Wsub ≤ vectorSpan ℝ K := budget_span_subset (fun _ h => h.1)
      have hsW : ∀ u ∈ Wsub, s.linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := CA) (φ := s) (c := 1) (fun _ h => h.2)
      have hdiW : ∀ u ∈ Wsub, di.linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := CA) (φ := di) (c := 1) (fun z hz => (hCA_eq ▸ hz).2.1)
      have hdjW : ∀ u ∈ Wsub, dj.linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := CA) (φ := dj) (c := 1) (fun z hz => (hCA_eq ▸ hz).2.2)
      have htW : ∀ u ∈ Wsub, t.linear u = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := CA) (φ := t) (c := 0) (fun z hz => (hCA_eq ▸ hz).1.2)
      obtain ⟨xsp, hxsp⟩ := hsp_ne
      obtain ⟨Fx, hFx⟩ := hxsp.1
      have hxsp_v : IsVertex K xsp := IsExposedFace.isVertex_of_isVertex hFx.1.1 hFx.2.2.1
      have hsxsp : s xsp = 1 / 2 := by
        rcases hL_vals xsp hxsp_v with h0 | h1 | h2
        · exfalso; have := hFx.2.2.2.1; rw [hs_apply, h0] at this; linarith
        · rw [hs_apply, h1]
        · exfalso; have := hFx.2.2.2.2.1; rw [hs_apply, h2] at this; linarith
      have hmid_s : ∀ y ∈ budgetSparseSet K s, IsVertex K y ∧ s y = 1 / 2 := fun y hy => by
        obtain ⟨G, hG⟩ := hy.1
        have hyv := IsExposedFace.isVertex_of_isVertex hG.1.1 hG.2.2.1
        refine ⟨hyv, ?_⟩
        rcases hL_vals y hyv with h0 | h1 | h2
        · exfalso; have := hG.2.2.2.1; rw [hs_apply, h0] at this; linarith
        · rw [hs_apply, h1]
        · exfalso; have := hG.2.2.2.2.1; rw [hs_apply, h2] at this; linarith
      obtain ⟨U, r, hdis, hr⟩ := budget_complement_representatives Wsub
      let cA : E := e u11
      have hcA_K : cA ∈ K := (hBvertK u11 h11_01).1
      have hs_cA : s cA = 1 := by
        rw [hs_apply]; change α0⁻¹ * φ (e u11) / 2 = 1
        rw [hval11, hmin_zero, zero_add, habs_eq]
        dsimp only [α0]; rw [habs_eq]; field_simp [abs_pos.mpr hj_ne |>.ne']; ring
      have hcA_CA : cA ∈ CA := ⟨hcA_K, hs_cA⟩
      have hdi_cA : di cA = 1 := (hCA_eq ▸ hcA_CA).2.1
      have hdj_cA : dj cA = 1 := (hCA_eq ▸ hcA_CA).2.2
      have ht_cA : t cA = 0 := (hCA_eq ▸ hcA_CA).1.2
      let a : E → ℝ := fun z => ((1 / 2 : ℝ) - 1) / (s z - 1)
      let Astr : E → E := fun z => if s z = 1 then xsp else cA + a z • (z - cA)
      let N : E → E := fun z => xsp + r (Astr z - xsp)
      have hNA : ∀ z, N z - Astr z ∈ Wsub := fun z => by
        have hm := Wsub.neg_mem (hr (Astr z - xsp)).2
        have heq : N z - Astr z = -(Astr z - xsp - r (Astr z - xsp)) := by dsimp only [N]; abel
        rwa [heq]
      have hNU : ∀ z, N z - xsp ∈ U := fun z => by dsimp only [N]; rw [add_sub_cancel_left]; exact (hr _).1
      have hAK : ∀ z ∈ K, Astr z - xsp ∈ vectorSpan ℝ K := fun z hz => by
        dsimp only [Astr]; split_ifs
        · simp
        · have heq : cA + a z • (z - cA) - xsp = (cA - xsp) + a z • (z - cA) := by abel
          rw [heq]; exact (vectorSpan ℝ K).add_mem (budget_difference_mem hxsp_v.1 hcA_K)
            ((vectorSpan ℝ K).smul_mem _ (budget_difference_mem hcA_K hz))
      have hNK : ∀ z ∈ K, N z - xsp ∈ vectorSpan ℝ K := fun z hz => by
        have hm := (vectorSpan ℝ K).add_mem (hWK (hNA z)) (hAK z hz)
        simpa only [sub_add_sub_cancel] using hm
      have hsA : ∀ z, s (Astr z) = 1 / 2 := fun z => by
        dsimp only [Astr]; split_ifs with hn
        · exact hsxsp
        · rw [budget_affine_step, budget_height_difference, hs_cA]
          have heq : a z * (s z - 1) = (1 / 2 : ℝ) - 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
          rw [heq]; ring
      have hsN : ∀ z, s (N z) = 1 / 2 := fun z => by
        have he := hsW _ (hNA z); rw [budget_height_difference, hsA] at he; exact sub_eq_zero.mp he
      let J := {z | IsVertex K z}
      have hJ : J.Finite := budget_finite_vertices hK
      let R := convexHull ℝ (N '' J)
      have hR : IsPolytope R := ⟨(hJ.image N).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      have hNR : ∀ z, IsVertex K z → N z ∈ R := fun z hz => subset_convexHull ℝ _ ⟨z, hz, rfl⟩
      have hRV : ∀ z, IsVertex R z → ∃ y, IsVertex K y ∧ N y = z := fun _ hz => extremePoints_convexHull_subset hz
      have hRU : vectorSpan ℝ R ≤ U := budget_span_of_vertices hR xsp U fun z hz => by
        obtain ⟨y, _, rfl⟩ := hRV z hz; exact hNU y
      have hRK : vectorSpan ℝ R ≤ vectorSpan ℝ K := budget_span_of_vertices hR xsp _ fun z hz => by
        obtain ⟨y, hy, rfl⟩ := hRV z hz; exact hNK y hy.1
      have hsR : ∀ z ∈ R, s z = 1 / 2 := fun z hz =>
        budget_vertex_range hR s (convex_singleton (1 / 2 : ℝ))
          (fun w hw => by obtain ⟨y, _, rfl⟩ := hRV w hw; exact hsN y) z hz
      have hrank := budget_section_rank s hs_range U hdis hRU hRK
        (affineMap_linear_eq_zero_of_const_on hsR)
      change affineDim R + affineDim CA < affineDim K at hrank
      have hR_le2 : affineDim R ≤ 2 := by omega
      -- Show ¬ IsParallelotope R when affineDim R = 2!
      have hR_not_par : affineDim R = 2 → ¬ IsParallelotope R := fun _ hRpar => by
        obtain ⟨mR, hmR, hsymR⟩ := budget_parallelotope_symmetry hRpar
        -- On R: 1 - di ≥ 0, 1 - dj ≥ 0, lam * t ≥ 0, and (1 - di) + (1 - dj) + lam * t = 1!
        have hN_coords : ∀ z ∈ K, 0 ≤ 1 - di (N z) ∧ 0 ≤ 1 - dj (N z) ∧ 0 ≤ t (N z) ∧
            (1 - di (N z)) + (1 - dj (N z)) + lam * t (N z) = 1 := fun z hz => by
          have hdiN : di (N z) = di (Astr z) := by
            have := hdiW _ (hNA z); rw [budget_height_difference] at this; exact sub_eq_zero.mp this
          have hdjN : dj (N z) = dj (Astr z) := by
            have := hdjW _ (hNA z); rw [budget_height_difference] at this; exact sub_eq_zero.mp this
          have htN : t (N z) = t (Astr z) := by
            have := htW _ (hNA z); rw [budget_height_difference] at this; exact sub_eq_zero.mp this
          rw [hdiN, hdjN, htN]
          dsimp only [Astr]
          split_ifs with h1
          · have hxform := hL_formula xsp (subset_affineSpan ℝ K hxsp_v.1)
            have hLx : L xsp = 1 := by linarith [hs_apply xsp, hsxsp]
            exact ⟨by linarith [(hdi_range xsp hxsp_v.1).2],
                   by linarith [(hdj_range xsp hxsp_v.1).2],
                   (budget_range_bounds ht xsp hxsp_v.1).1, by linarith⟩
          · have hsz_lt1 : s z < 1 := lt_of_le_of_ne (budget_range_bounds hs_range z hz).2 h1
            have ha_pos : 0 < a z := div_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr hsz_lt1)
            have hdiA : 1 - di (cA + a z • (z - cA)) = a z * (1 - di z) := by
              rw [budget_affine_step, budget_height_difference, hdi_cA]; ring
            have hdjA : 1 - dj (cA + a z • (z - cA)) = a z * (1 - dj z) := by
              rw [budget_affine_step, budget_height_difference, hdj_cA]; ring
            have htA : t (cA + a z • (z - cA)) = a z * t z := by
              rw [budget_affine_step, budget_height_difference, ht_cA]; ring
            rw [hdiA, hdjA, htA]
            have hform := hL_formula z (subset_affineSpan ℝ K hz)
            have hsz := hs_apply z
            have hsum_a : a z * (2 - L z) = 1 := by
              dsimp only [a]; rw [hsz]
              have hne : L z / 2 - 1 ≠ 0 := by linarith [hsz, hsz_lt1]
              rw [div_mul_eq_mul_div, div_eq_one_iff_eq hne]
              ring
            refine ⟨mul_nonneg ha_pos.le (by linarith [(hdi_range z hz).2]),
                    mul_nonneg ha_pos.le (by linarith [(hdj_range z hz).2]),
                    mul_nonneg ha_pos.le (budget_range_bounds ht z hz).1, ?_⟩
            have : a z * (1 - di z) + a z * (1 - dj z) + lam * (a z * t z) = a z * (2 - L z) := by
              rw [hform]; ring
            rw [this, hsum_a]
        have hR_di : ∀ q ∈ R, di q ≤ 1 := budget_vertex_range hR di (convex_Iic 1) fun w hw => by
          obtain ⟨y, hy, rfl⟩ := hRV w hw; change di (N y) ≤ 1; linarith [(hN_coords y hy.1).1]
        have hR_dj : ∀ q ∈ R, dj q ≤ 1 := budget_vertex_range hR dj (convex_Iic 1) fun w hw => by
          obtain ⟨y, hy, rfl⟩ := hRV w hw; change dj (N y) ≤ 1; linarith [(hN_coords y hy.1).2.1]
        have hR_t : ∀ q ∈ R, 0 ≤ t q := budget_vertex_range hR t (convex_Ici 0) fun w hw => by
          obtain ⟨y, hy, rfl⟩ := hRV w hw; exact (hN_coords y hy.1).2.2.1
        let sumF : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 2 - di - dj + lam • t
        have hR_sum : ∀ q ∈ R, sumF q = 1 := budget_vertex_range hR sumF (convex_singleton 1) fun w hw => by
          obtain ⟨y, hy, rfl⟩ := hRV w hw
          change 2 - di (N y) - dj (N y) + lam * t (N y) = 1
          linarith [(hN_coords y hy.1).2.2.2]
        -- Endpoints q1 = N (e u10) and q2 = N (e u01) have t = 0 and dj - di = ± 1; q3 = N yc0 has t > 0!
        have hq1_R : N (e u10) ∈ R := hNR (e u10) (hBvertK u10 h10_01)
        have hq2_R : N (e u01) ∈ R := hNR (e u01) (hBvertK u01 h01_01)
        have hq3_R : N yc0 ∈ R := hNR yc0 (IsExposedFace.isVertex_of_isVertex hCe hyc0)
        have hs10 : s (e u10) = 1 / 2 := by
          rw [hs_apply]; change α0⁻¹ * φ (e u10) / 2 = 1 / 2
          rw [hval10, hmin_zero, zero_add, inv_mul_cancel₀ hα0_pos.ne']
        have hs01 : s (e u01) = 1 / 2 := by
          rw [hs_apply]; change α0⁻¹ * φ (e u01) / 2 = 1 / 2
          rw [hval01, hmin_zero, zero_add, ← habs_eq, inv_mul_cancel₀ hα0_pos.ne']
        have hA_fix : ∀ z, s z = 1 / 2 → Astr z = z := fun z hz => by
          dsimp only [Astr]; rw [if_neg (by linarith)]
          have : a z = 1 := by dsimp only [a]; rw [hz]; norm_num
          rw [this, one_smul, add_sub_cancel]
        have htq1 : t (N (e u10)) = 0 := by
          have := htW _ (hNA (e u10)); rw [budget_height_difference, hA_fix _ hs10] at this
          have ht10 : t (e u10) = 0 := (he_mem u10 (fun k => by rcases h10_01 k with h | h <;> rw [h] <;> norm_num)).2
          linarith
        have htq2 : t (N (e u01)) = 0 := by
          have := htW _ (hNA (e u01)); rw [budget_height_difference, hA_fix _ hs01] at this
          have ht01 : t (e u01) = 0 := (he_mem u01 (fun k => by rcases h01_01 k with h | h <;> rw [h] <;> norm_num)).2
          linarith
        have htq3 : 0 < t (N yc0) := by
          have := htW _ (hNA yc0); rw [budget_height_difference] at this
          have hsyc0 : s yc0 = 0 := by rw [hs_apply, hLyc0]; norm_num
          have hAyc0 : Astr yc0 = cA + (1 / 2 : ℝ) • (yc0 - cA) := by
            dsimp only [Astr]; rw [if_neg (by linarith)]; congr 1
            dsimp only [a]; rw [hsyc0]; norm_num
          rw [hAyc0, budget_affine_step, budget_height_difference, ht_cA, hyc0.1.2] at this
          linarith
        have htmR_pos : 0 < t mR := by
          have hq3' := hsymR _ hq3_R
          have hrefl : t (2 • mR - N yc0) = 2 * t mR - t (N yc0) := by
            have h := t.map_vadd mR (mR - N yc0); simp only [vadd_eq_add] at h
            have heq : mR - N yc0 + mR = 2 • mR - N yc0 := by rw [two_smul]; abel
            rw [heq, budget_height_difference] at h; linarith
          linarith [hR_t _ hq3']
        have hq1'_R := hsymR _ hq1_R
        have hq2'_R := hsymR _ hq2_R
        have haff_refl : ∀ (f : E →ᵃ[ℝ] ℝ) (q : E), f (2 • mR - q) = 2 * f mR - f q := fun f q => by
          have h := f.map_vadd mR (mR - q); simp only [vadd_eq_add] at h
          have heq : mR - q + mR = 2 • mR - q := by rw [two_smul]; abel
          rw [heq, budget_height_difference] at h; linarith
        have htq1' : t (2 • mR - N (e u10)) = 2 * t mR := by rw [haff_refl, htq1, sub_zero]
        have htq2' : t (2 • mR - N (e u01)) = 2 * t mR := by rw [haff_refl, htq2, sub_zero]
        -- Compute (dj - di) at q1 and q2: -1 and +1!
        have hdi_q1 : di (N (e u10)) = 1 := by
          have := hdiW _ (hNA (e u10)); rw [budget_height_difference, hA_fix _ hs10] at this
          have h1 : di (e u10) = 1 := by
            dsimp only [di]
            by_cases h : 0 ≤ φ.linear (v i)
            · rw [if_pos h, hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X i (e u10) = 1; rw [hX_e]; dsimp only [u10, u00]; rw [Function.update_self, if_neg h]; norm_num
          linarith
        have hdj_q1 : dj (N (e u10)) = 0 := by
          have := hdjW _ (hNA (e u10)); rw [budget_height_difference, hA_fix _ hs10] at this
          have h1 : dj (e u10) = 0 := by
            dsimp only [dj]
            by_cases h : 0 ≤ φ.linear (v j)
            · rw [if_pos h, hX_e]; dsimp only [u10, u00]; rw [Function.update_of_ne hij.symm, if_pos h]
            · rw [if_neg h]; change 1 - X j (e u10) = 0; rw [hX_e]; dsimp only [u10, u00]; rw [Function.update_of_ne hij.symm, if_neg h]; norm_num
          linarith
        have hdi_q2 : di (N (e u01)) = 0 := by
          have := hdiW _ (hNA (e u01)); rw [budget_height_difference, hA_fix _ hs01] at this
          have h1 : di (e u01) = 0 := by
            dsimp only [di]
            by_cases h : 0 ≤ φ.linear (v i)
            · rw [if_pos h, hX_e]; dsimp only [u01, u00]; rw [Function.update_of_ne hij, if_pos h]
            · rw [if_neg h]; change 1 - X i (e u01) = 0; rw [hX_e]; dsimp only [u01, u00]; rw [Function.update_of_ne hij, if_neg h]; norm_num
          linarith
        have hdj_q2 : dj (N (e u01)) = 1 := by
          have := hdjW _ (hNA (e u01)); rw [budget_height_difference, hA_fix _ hs01] at this
          have h1 : dj (e u01) = 1 := by
            dsimp only [dj]
            by_cases h : 0 ≤ φ.linear (v j)
            · rw [if_pos h, hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_pos h]; norm_num
            · rw [if_neg h]; change 1 - X j (e u01) = 1; rw [hX_e]; dsimp only [u01, u00]; rw [Function.update_self, if_neg h]; norm_num
          linarith
        have hdiff_refl : (dj (2 • mR - N (e u10)) - di (2 • mR - N (e u10))) -
            (dj (2 • mR - N (e u01)) - di (2 • mR - N (e u01))) = 2 := by
          rw [haff_refl dj, haff_refl di, haff_refl dj, haff_refl di, hdi_q1, hdj_q1, hdi_q2, hdj_q2]
          ring
        have hsum1' := hR_sum _ hq1'_R
        have hsum2' := hR_sum _ hq2'_R
        change 2 - di (2 • mR - N (e u10)) - dj (2 • mR - N (e u10)) + lam * t (2 • mR - N (e u10)) = 1 at hsum1'
        change 2 - di (2 • mR - N (e u01)) - dj (2 • mR - N (e u01)) + lam * t (2 • mR - N (e u01)) = 1 at hsum2'
        rw [htq1'] at hsum1'
        rw [htq2'] at hsum2'
        have h1d1 := hR_di _ hq1'_R; have h1d2 := hR_dj _ hq1'_R
        have h2d1 := hR_di _ hq2'_R; have h2d2 := hR_dj _ hq2'_R
        nlinarith
      -- Obtain ≤ 3 relative directions for R!
      have hD_ex : ∃ D : Finset E, D.card ≤ 3 ∧ BudgetRelative R D := by
        by_cases hR2 : affineDim R = 2
        · have hiR := lemma_2_1 hR hR2 (hR_not_par hR2)
          obtain ⟨D, hDcard, hD⟩ := exists_finset_illuminates_of_illuminationNumber
            (hR.isConvexBody ⟨N xsp, hNR xsp hxsp_v⟩) (by omega)
          exact budget_relative_of_illuminates hR hD (by decide) (by omega)
        · have hRle1 : affineDim R ≤ 1 := by omega
          obtain ⟨D, hDcard, hD⟩ := budget_small_face_cover (hR.isConvexBody ⟨N xsp, hNR xsp hxsp_v⟩) hRle1
          have hcov : Illuminates R (D : Set E) := illuminates_of_vertices hR fun z hz => hD z hz hz.1
          exact budget_relative_of_illuminates hR hcov (by decide) (by omega)
      obtain ⟨D, hDcard, hD⟩ := hD_ex
      have hDin : ∀ y ∈ budgetSparseSet K s, ∃ w ∈ D, BudgetQuotientInward K Wsub y w := by
        intro y hy
        obtain ⟨hyv, hsy⟩ := hmid_s y hy
        obtain ⟨wd, hwd, hwR, hwy⟩ := hD (N y) (hNR y hyv)
        refine ⟨wd, hwd, hRK hwR, ?_⟩
        intro q hnn hqy hpos hqW
        have hqNA : ∀ z, q (N z) = q (Astr z) := fun z => by
          have := hqW _ (hNA z); rw [budget_height_difference] at this; exact sub_eq_zero.mp this
        have hAy : Astr y = y := by
          dsimp only [Astr]; rw [if_neg (by linarith)]
          have : a y = 1 := by dsimp only [a]; rw [hsy]; norm_num
          rw [this, one_smul, add_sub_cancel]
        have hqNy : q (N y) = 0 := by rw [hqNA, hAy, hqy]
        have hqA : ∀ z, s z ≠ 1 → q (Astr z) = q cA + a z * (q z - q cA) := fun z hn => by
          dsimp only [Astr]; rw [if_neg hn, budget_affine_step, budget_height_difference]
        have hqN : ∀ z, IsVertex K z → 0 ≤ q (N z) := fun z hz => by
          rw [hqNA]
          rcases hL_vals z hz with h0 | h1 | h2
          · have hsz : s z = 0 := by rw [hs_apply, h0]; norm_num
            rw [hqA z (by linarith)]
            have ha0 : a z = 1 / 2 := by dsimp only [a]; rw [hsz]; norm_num
            rw [ha0]; linarith [hnn cA hcA_K, hnn z hz.1]
          · have hsz : s z = 1 / 2 := by rw [hs_apply, h1]
            rw [hqA z (by linarith)]
            have ha1 : a z = 1 := by dsimp only [a]; rw [hsz]; norm_num
            rw [ha1]; linarith [hnn z hz.1]
          · have hsz : s z = 1 := by rw [hs_apply, h2]; norm_num
            dsimp only [Astr]; rw [if_pos hsz]; exact hnn xsp hxsp_v.1
        have hqR : ∀ z ∈ R, q (N y) ≤ q z := by
          rw [hqNy]
          exact budget_vertex_range hR q (convex_Ici 0) fun w hw => by
            obtain ⟨z, hz, rfl⟩ := hRV w hw; exact hqN z hz
        have hex : ∃ z ∈ R, q (N y) < q z := by
          rw [hqNy]
          by_cases hcpos : 0 < q cA
          · refine ⟨N (e u00), hNR (e u00) (hBvertK u00 h00_01), ?_⟩
            have hs00 : s (e u00) = 0 := by
              rw [hs_apply]; change α0⁻¹ * φ (e u00) / 2 = 0; rw [hmin_zero]; ring
            rw [hqNA, hqA (e u00) (by linarith [hs00])]
            have ha0 : a (e u00) = 1 / 2 := by dsimp only [a]; rw [hs00]; norm_num
            rw [ha0]; linarith [hcpos, hnn (e u00) (hBvertK u00 h00_01).1]
          · have hqc0 : q cA = 0 := le_antisymm (le_of_not_gt hcpos) (hnn cA hcA_K)
            have hexv : ∃ z, IsVertex K z ∧ 0 < q z := by
              by_contra! hn
              have hle := budget_vertex_range hK q (convex_Iic 0) hn
              obtain ⟨z, hz, hqz⟩ := hpos; have hlez : q z ≤ 0 := hle z hz; linarith
            obtain ⟨z, hz, hqz⟩ := hexv
            have hsz1 : s z ≠ 1 := fun he => by
              have hm : z - cA ∈ Wsub := budget_difference_mem (F := CA) hcA_CA ⟨hz.1, he⟩
              have h := hqW _ hm; rw [budget_height_difference, hqc0, sub_zero] at h; linarith
            have haz : 0 < a z := div_pos_of_neg_of_neg (by norm_num)
              (sub_neg.mpr (lt_of_le_of_ne (budget_range_bounds hs_range z hz.1).2 hsz1))
            refine ⟨N z, hNR z hz, ?_⟩
            rw [hqNA, hqA z hsz1, hqc0, sub_zero, zero_add]
            exact mul_pos haz hqz
        exact budget_positive_slope hwy q hqR hex
      obtain ⟨VCA, hVCA_card, hVCA⟩ := budget_relative_cover hCAp hCAe.2.1 (fun _ => hCA_illum.le.trans (by rw [hCA_box.2]))
      rw [hCA_box.2] at hVCA_card
      obtain ⟨Lcov, hLcard, hLcov⟩ := budget_sparse_lift hK (by omega) h3 s hs_range hAs_fac VCA D hVCA hDin
      have hLcard' : Lcov.card ≤ 2 ^ (p - 2) * 3 := hLcard.trans (Nat.mul_le_mul hVCA_card hDcard)
      have hi2 := budget_transfer_with_sparse_cover hK hd h3 s hs_range hAs_fac WCA Lcov
        (fun z hz he => hWCA z hz ⟨hz.1, he⟩) hLcov
      rw [hs_zero] at hi2
      have hpos2 : 0 < 2 ^ (p - 2) := Nat.pos_of_ne_zero (by positivity)
      have hstrict : 2 * illuminationNumber K < 6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        omega
      exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩
    · -- Empty sparse set: direct transfer already beats 3 * 2^(d - 2) strictly!
      have hsp0 : (budgetSparseSet K s).ncard = 0 := by
        rw [Set.not_nonempty_iff_eq_empty.mp hsp_ne, Set.ncard_empty]
      have hpos2 : 0 < 2 ^ (p - 2) := Nat.pos_of_ne_zero (by positivity)
      have hstrict : 2 * illuminationNumber K < 6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        omega
      exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩
  · -- Subcase 1: Every facet slack of K involves at most one horizontal coordinate!
    push Not at hmulti
    -- Build finite facet-parallel test family P0 from facetDirections K.
    let Ddir := facetDirections K
    have hDdir : Ddir.Finite := finite_facetDirections hK
    letI : Fintype ↥Ddir := hDdir.fintype
    let kdir := Fintype.card ↥Ddir
    let edir : Fin kdir ≃ ↥Ddir := (Fintype.equivFin ↥Ddir).symm
    let Wdir : Fin kdir → Submodule ℝ E := fun m => (edir m).1
    have hWdir : facetDirections K ⊆ Set.range Wdir := fun U hU =>
      ⟨edir.symm ⟨U, hU⟩, by simp [Wdir]⟩
    have hex_dir : ∀ m, ∃ φ : E →ᵃ[ℝ] ℝ, IsDirectionHeight K (Wdir m) φ :=
      fun m => exists_directionHeight hK (edir m).2
    choose pdir hpdir using hex_dir
    let P0 : Set (E →ᵃ[ℝ] ℝ) := Set.range pdir ∪ Set.range (fun m => budgetReverse (pdir m))
    have hP0_fin : P0.Finite := (Set.finite_range pdir).union (Set.finite_range _)
    have hP0_range : ∀ φ ∈ P0, φ '' K = Set.Icc (0 : ℝ) 1 := by
      rintro φ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact (hpdir m).1
      · exact budget_reverse_range _ (hpdir m).1
    have hP0_rep : ∀ z ∈ affineSpan ℝ K, (∀ φ ∈ P0, 0 ≤ φ z) → z ∈ K := by
      intro z hz hnn
      have he := polytope_eq_inter_directionHeights hK (by omega) Wdir hWdir pdir hpdir
      rw [he]; refine ⟨hz, fun m => ?_⟩
      have h0 := hnn (pdir m) (Or.inl ⟨m, rfl⟩)
      have h1 := hnn (budgetReverse (pdir m)) (Or.inr ⟨m, rfl⟩)
      rw [budget_reverse_apply] at h1
      exact ⟨h0, by linarith⟩
    have hP0_one : ∀ φ ∈ P0, (Finset.univ.filter fun i : Fin p => φ.linear (v i) ≠ 0).card ≤ 1 := by
      have hdir_one : ∀ m, (Finset.univ.filter fun i : Fin p => (pdir m).linear (v i) ≠ 0).card ≤ 1 := fun m => by
        obtain ⟨F, hF, hFdir⟩ := (edir m).2
        obtain ⟨ψ, hψ_nn, hFψ⟩ := hF.2.2.2.1
        obtain ⟨cF, hcF⟩ := (hpdir m).2 F hF hFdir
        have hpW := affineMap_linear_eq_zero_of_const_on hcF
        have hψW := affineMap_linear_eq_zero_of_const_on (F := F) (φ := ψ) (c := 0) (fun z hz => (hFψ ▸ hz).2)
        have hψne : ∃ u ∈ vectorSpan ℝ K, ψ.linear u ≠ 0 := by
          obtain ⟨a, ha⟩ := hF.2.1
          have hex : ∃ b ∈ K, b ∉ F := by
            by_contra! hall; exact hF.2.2.1 (Set.Subset.antisymm hF.1 hall)
          obtain ⟨b, hb, hbn⟩ := hex
          refine ⟨b - a, budget_difference_mem (hF.1 ha) hb, ?_⟩
          have ha0 : ψ a = 0 := by rw [hFψ] at ha; exact ha.2
          rw [budget_height_difference, ha0, sub_zero]
          intro h0; apply hbn; rw [hFψ]; exact ⟨hb, h0⟩
        obtain ⟨r, hr⟩ := linear_eq_smul_of_codim_one (budget_span_subset hF.1) hF.2.2.2.2 hψW hpW hψne
        have hsub : (Finset.univ.filter fun i : Fin p => (pdir m).linear (v i) ≠ 0) ⊆
            (Finset.univ.filter fun i : Fin p => ψ.linear (v i) ≠ 0) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, fun h0 => hi.2 ?_⟩
          rw [hr (v i) (hv_memK i), h0, mul_zero]
        have hle := Finset.card_le_card hsub
        have hmul := hmulti F ψ hF hψ_nn hFψ
        omega
      rintro φ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact hdir_one m
      · have heq : (Finset.univ.filter fun i : Fin p => (budgetReverse (pdir m)).linear (v i) ≠ 0) =
            (Finset.univ.filter fun i : Fin p => (pdir m).linear (v i) ≠ 0) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (0 : ℝ) - (pdir m).linear (v i) ≠ 0 ↔ (pdir m).linear (v i) ≠ 0
          simp
        rw [heq]; exact hdir_one m
    -- Bounds α i < β i for X i on C = {t = 1}.
    have hCp : IsPolytope C := IsExposedFace.isPolytope hK hCe
    have hCfin : {y | IsVertex C y}.Finite := budget_finite_vertices hCp
    have hCne : hCfin.toFinset.Nonempty := by
      have hneV : (Set.extremePoints ℝ C).Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty] at hem
        have := hCp.eq_convexHull_extremePoints
        rw [hem, convexHull_empty] at this
        rw [this] at hc₀; exact hc₀
      obtain ⟨y, hy⟩ := hneV
      exact ⟨y, hCfin.mem_toFinset.mpr hy⟩
    have hminC : ∀ i : Fin p, ∃ y, IsVertex C y ∧ ∀ z, IsVertex C z → X i y ≤ X i z := fun i => by
      obtain ⟨y, hy, hm⟩ := Finset.exists_min_image hCfin.toFinset (X i) hCne
      exact ⟨y, hCfin.mem_toFinset.mp hy, fun z hz => hm z (hCfin.mem_toFinset.mpr hz)⟩
    have hmaxC : ∀ i : Fin p, ∃ y, IsVertex C y ∧ ∀ z, IsVertex C z → X i z ≤ X i y := fun i => by
      obtain ⟨y, hy, hm⟩ := Finset.exists_max_image hCfin.toFinset (X i) hCne
      exact ⟨y, hCfin.mem_toFinset.mp hy, fun z hz => hm z (hCfin.mem_toFinset.mpr hz)⟩
    choose cMin hcMin hcMin_le using hminC
    choose cMax hcMax hcMax_le using hmaxC
    let αC : Fin p → ℝ := fun i => X i (cMin i)
    let βC : Fin p → ℝ := fun i => X i (cMax i)
    have hC_bounds : ∀ i, ∀ z ∈ C, αC i ≤ X i z ∧ X i z ≤ βC i := fun i z hz =>
      ⟨budget_vertex_range hCp (X i) (convex_Ici (αC i)) (hcMin_le i) z hz,
       budget_vertex_range hCp (X i) (convex_Iic (βC i)) (hcMax_le i) z hz⟩
    have hαβ_lt : ∀ i : Fin p, αC i < βC i := fun i => by
      have hle : αC i ≤ βC i := (hC_bounds i (cMax i) (hcMax i).1).1
      refine lt_of_le_of_ne hle fun heq => ?_
      have hconst : ∀ z ∈ C, X i z = αC i := fun z hz =>
        le_antisymm (heq ▸ (hC_bounds i z hz).2) (hC_bounds i z hz).1
      have hlin := affineMap_linear_eq_zero_of_const_on hconst
      rw [hVC_span] at hlin
      have h1 := hlin (v i) (hv_memB i)
      rw [hX_lin_v, if_pos rfl] at h1
      norm_num at h1
    -- Helper: if φ ∈ P0 has at most one nonzero φ.linear (v j), expand φ z cleanly.
    have hP0_expand : ∀ φ ∈ P0,
        (∀ j, φ.linear (v j) = 0) ∨
        ∃ i : Fin p, (∀ j ≠ i, φ.linear (v j) = 0) ∧ φ.linear (v i) ≠ 0 := fun φ hφ => by
      by_cases hall : ∀ j, φ.linear (v j) = 0
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        right; refine ⟨i, fun j hji => ?_, hi⟩
        by_contra hj
        have hsub : ({i, j} : Finset (Fin p)) ⊆ Finset.univ.filter fun k => φ.linear (v k) ≠ 0 := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hji.symm] at hle
        have := hP0_one φ hφ; omega
    -- C = {z ∈ affineSpan ℝ K | t z = 1 ∧ ∀ i, αC i ≤ X i z ∧ X i z ≤ βC i}!
    have hC_box_char : ∀ z ∈ affineSpan ℝ K, t z = 1 →
        (∀ i, αC i ≤ X i z ∧ X i z ≤ βC i) → z ∈ C := by
      intro z hz htz hboxz
      refine ⟨hP0_rep z hz fun φ hφ => ?_, htz⟩
      have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
        have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩; rw [hP0_range φ hφ] at hm; exact hm.1
      rcases hP0_expand φ hφ with hall | ⟨i, hother, _⟩
      · have h1 := haff_expand φ z hz
        have h2 := haff_expand φ c₀ (subset_affineSpan ℝ K hc₀K)
        have hs1 : ∑ k, φ.linear (v k) * X k z = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        have hs2 : ∑ k, φ.linear (v k) * X k c₀ = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        rw [hs1, htz] at h1; rw [hs2, htc₀] at h2
        linarith [hφ_nn c₀ hc₀K]
      · have hform : ∀ y ∈ affineSpan ℝ K, φ y = φ (e 0) + φ.linear (v i) * X i y + φ.linear vt' * t y := fun y hy => by
          rw [haff_expand φ y hy]
          have hsum : ∑ k, φ.linear (v k) * X k y = φ.linear (v i) * X i y := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki; rw [hother k hki, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hsum]
        have hz_eq := hform z hz
        have hmin_eq := hform (cMin i) (subset_affineSpan ℝ K (hcMin i).1.1)
        have hmax_eq := hform (cMax i) (subset_affineSpan ℝ K (hcMax i).1.1)
        rw [htz] at hz_eq; rw [(hcMin i).1.2] at hmin_eq; rw [(hcMax i).1.2] at hmax_eq
        rcases le_total 0 (φ.linear (v i)) with hpos | hneg
        · nlinarith [hφ_nn (cMin i) (hcMin i).1.1, (hboxz i).1]
        · nlinarith [hφ_nn (cMax i) (hcMax i).1.1, (hboxz i).2]
    -- Cover {y ∈ V(K) | t y < 1} with 2^p orthant directions!
    let ratio : (E →ᵃ[ℝ] ℝ) × Fin p → ℝ := fun a =>
      if a.1.linear (v a.2) = 0 then 0 else |a.1.linear vt'| / |a.1.linear (v a.2)|
    obtain ⟨R0, hR0⟩ := ((hP0_fin.prod (Set.toFinite (Set.univ : Set (Fin p)))).image ratio).bddAbove
    let ε : ℝ := (max R0 0 + 1)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith [le_max_right R0 (0 : ℝ)])
    have hε_small : ∀ φ ∈ P0, ∀ i : Fin p, φ.linear (v i) ≠ 0 →
        ε * |φ.linear vt'| < |φ.linear (v i)| := fun φ hφ i hi => by
      have hle : ratio (φ, i) ≤ R0 := hR0 ⟨(φ, i), ⟨hφ, Set.mem_univ _⟩, rfl⟩
      dsimp only [ratio] at hle; rw [if_neg hi] at hle
      have hpos : 0 < |φ.linear (v i)| := abs_pos.mpr hi
      have hmul := (div_le_iff₀ hpos).mp hle
      have hden : 0 < max R0 0 + 1 := by linarith [le_max_right R0 (0 : ℝ)]
      have h1 : |φ.linear vt'| < (max R0 0 + 1) * |φ.linear (v i)| := by
        have := le_max_left R0 (0 : ℝ); nlinarith
      dsimp only [ε]
      rw [inv_mul_lt_iff₀ hden]; exact h1
    let dir1 : (Fin p → Bool) → E := fun σ =>
      ε • vt' + ∑ i, (if σ i then (-1 : ℝ) else 1) • v i
    let W1 : Finset E := Finset.univ.image dir1
    have hW1_card : W1.card ≤ 2 ^ p := by
      calc W1.card ≤ (Finset.univ : Finset (Fin p → Bool)).card := Finset.card_image_le
        _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hW1_cov : ∀ z, IsVertex K z → t z < 1 → ∃ d ∈ W1, IlluminatesBy K d z := by
      intro z hz htz
      -- No coordinate i can have both an active positive and active negative φ ∈ P0 at z!
      have hno_both : ∀ i : Fin p, ¬ ((∃ φ ∈ P0, φ z = 0 ∧ 0 < φ.linear (v i)) ∧
          (∃ φ ∈ P0, φ z = 0 ∧ φ.linear (v i) < 0)) := by
        rintro i ⟨⟨φ1, hφ1, hφ1z, h1pos⟩, ⟨φ2, hφ2, hφ2z, h2neg⟩⟩
        have h1_other : ∀ j ≠ i, φ1.linear (v j) = 0 := by
          rcases hP0_expand φ1 hφ1 with hall | ⟨i', hoth, _⟩
          · exact (h1pos.ne' (hall i)).elim
          · by_cases heq : i' = i
            · subst heq; exact hoth
            · exact (h1pos.ne' (hoth i (Ne.symm heq))).elim
        have h2_other : ∀ j ≠ i, φ2.linear (v j) = 0 := by
          rcases hP0_expand φ2 hφ2 with hall | ⟨i', hoth, _⟩
          · exact (h2neg.ne (hall i)).elim
          · by_cases heq : i' = i
            · subst heq; exact hoth
            · exact (h2neg.ne (hoth i (Ne.symm heq))).elim
        let s := t z
        have hs0 : 0 ≤ s := (budget_range_bounds ht z hz.1).1
        have hs1 : s < 1 := htz
        have h1_cube : Pi.single i (1 : ℝ) ∈ unitCube p := fun k => by
          by_cases hk : k = i
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        let q1 : E := (1 - s) • e 0 + s • cMin i
        let q2 : E := (1 - s) • e (Pi.single i 1) + s • cMax i
        have hq1_K : q1 ∈ K := hK.convex he0_K (hcMin i).1.1 (by linarith) hs0 (by ring)
        have hq2_K : q2 ∈ K := hK.convex (hB.1 (he_mem _ h1_cube)) (hcMax i).1.1 (by linarith) hs0 (by ring)
        have haff_line : ∀ (f : E →ᵃ[ℝ] ℝ) (a b : E),
            f ((1 - s) • a + s • b) = (1 - s) * f a + s * f b := fun f a b => by
          have h : (1 - s) • a + s • b = AffineMap.lineMap a b s := by rw [AffineMap.lineMap_apply_module]
          rw [h, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; ring
        have htq1 : t q1 = s := by rw [haff_line, hte0, (hcMin i).1.2]; ring
        have htq2 : t q2 = s := by
          have hte1 : t (e (Pi.single i 1)) = 0 := (he_mem _ h1_cube).2
          rw [haff_line, hte1, (hcMax i).1.2]; ring
        have hXq1 : X i q1 = s * αC i := by rw [haff_line, hX_e]; simp [αC]
        have hXq2 : X i q2 = (1 - s) + s * βC i := by
          rw [haff_line, hX_e, Pi.single_eq_same]; dsimp only [βC]; ring
        have hφ1_q1 : 0 ≤ φ1 q1 := by
          have hm : φ1 q1 ∈ φ1 '' K := ⟨q1, hq1_K, rfl⟩; rw [hP0_range φ1 hφ1] at hm; exact hm.1
        have hφ2_q2 : 0 ≤ φ2 q2 := by
          have hm : φ2 q2 ∈ φ2 '' K := ⟨q2, hq2_K, rfl⟩; rw [hP0_range φ2 hφ2] at hm; exact hm.1
        have hdiff1 : φ1 q1 - φ1 z = φ1.linear (v i) * (X i q1 - X i z) := by
          rw [haff_expand φ1 q1 (subset_affineSpan ℝ K hq1_K), haff_expand φ1 z (subset_affineSpan ℝ K hz.1)]
          have hs_q : ∑ k, φ1.linear (v k) * X k q1 = φ1.linear (v i) * X i q1 := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki; rw [h1_other k hki, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          have hs_z : ∑ k, φ1.linear (v k) * X k z = φ1.linear (v i) * X i z := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki; rw [h1_other k hki, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hs_q, hs_z, htq1]; dsimp only [s]; ring
        have hdiff2 : φ2 q2 - φ2 z = φ2.linear (v i) * (X i q2 - X i z) := by
          rw [haff_expand φ2 q2 (subset_affineSpan ℝ K hq2_K), haff_expand φ2 z (subset_affineSpan ℝ K hz.1)]
          have hs_q : ∑ k, φ2.linear (v k) * X k q2 = φ2.linear (v i) * X i q2 := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki; rw [h2_other k hki, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          have hs_z : ∑ k, φ2.linear (v k) * X k z = φ2.linear (v i) * X i z := by
            rw [Finset.sum_eq_single i]
            · intro k _ hki; rw [h2_other k hki, zero_mul]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hs_q, hs_z, htq2]; dsimp only [s]; ring
        have hlt_q : X i q1 < X i q2 := by
          rw [hXq1, hXq2]; nlinarith [hαβ_lt i, hs0, hs1]
        have h1le : X i z ≤ X i q1 := by nlinarith [hφ1z, hφ1_q1, hdiff1, h1pos]
        have h2le : X i q2 ≤ X i z := by nlinarith [hφ2z, hφ2_q2, hdiff2, h2neg]
        linarith
      let σ : Fin p → Bool := fun i => decide (∃ φ ∈ P0, φ z = 0 ∧ φ.linear (v i) < 0)
      refine ⟨dir1 σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, ?_⟩
      have hd1_span : dir1 σ ∈ vectorSpan ℝ K :=
        (vectorSpan ℝ K).add_mem ((vectorSpan ℝ K).smul_mem _ hvt'_memK)
          ((vectorSpan ℝ K).sum_mem fun i _ => (vectorSpan ℝ K).smul_mem _ (hv_memK i))
      apply budget_inward_of_tests hP0_fin hP0_range hP0_rep hz.1 hd1_span
      intro φ hφ hφz
      have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
        have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩; rw [hP0_range φ hφ] at hm; exact hm.1
      dsimp only [dir1]
      rw [map_add, map_smul, smul_eq_mul, map_sum]
      rcases hP0_expand φ hφ with hall | ⟨i, hother, hi_ne⟩
      · have hsum0 : ∑ k, φ.linear ((if σ k then (-1 : ℝ) else 1) • v k) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [map_smul, hall k, smul_zero]
        rw [hsum0, add_zero]
        have hdiff := haff_expand φ c₀ (subset_affineSpan ℝ K hc₀K)
        have hdiffz := haff_expand φ z (subset_affineSpan ℝ K hz.1)
        have hs1 : ∑ k, φ.linear (v k) * X k c₀ = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        have hs2 : ∑ k, φ.linear (v k) * X k z = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        rw [hs1, add_zero, htc₀, mul_one] at hdiff
        rw [hs2, add_zero, hφz] at hdiffz
        have hvt_ne : φ.linear vt' ≠ 0 := by
          intro h0
          have h1mem : (1 : ℝ) ∈ φ '' K := by rw [hP0_range φ hφ]; exact ⟨zero_le_one, le_rfl⟩
          obtain ⟨y, hy, hφy⟩ := h1mem
          have hy_eq := haff_expand φ y (subset_affineSpan ℝ K hy)
          have hsy : ∑ k, φ.linear (v k) * X k y = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
          rw [hsy, add_zero, h0, zero_mul, add_zero] at hy_eq
          rw [h0, zero_mul, add_zero] at hdiffz
          linarith
        have hvt_pos : 0 < φ.linear vt' := by
          have hge : 0 ≤ φ.linear vt' * (1 - t z) := by linarith [hφ_nn c₀ hc₀K]
          exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hge (sub_pos.mpr htz)) (Ne.symm hvt_ne)
        exact mul_pos hε_pos hvt_pos
      · have hsum_single : ∑ k, φ.linear ((if σ k then (-1 : ℝ) else 1) • v k) =
            (if σ i then (-1 : ℝ) else 1) * φ.linear (v i) := by
          rw [Finset.sum_eq_single i]
          · rw [map_smul, smul_eq_mul]
          · intro k _ hki; rw [map_smul, hother k hki, smul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum_single]
        have hlt := hε_small φ hφ i hi_ne
        have habs_vt : -|φ.linear vt'| ≤ φ.linear vt' := neg_abs_le _
        rcases lt_or_gt_of_ne hi_ne with hneg | hpos
        · have hσ : σ i = true := decide_eq_true ⟨φ, hφ, hφz, hneg⟩
          rw [hσ, if_pos rfl, abs_of_neg hneg] at *
          nlinarith
        · have hσ : σ i = false := decide_eq_false fun hex => hno_both i ⟨⟨φ, hφ, hφz, hpos⟩, hex⟩
          rw [hσ, if_neg Bool.false_ne_true, abs_of_pos hpos] at *
          nlinarith
    -- Since ¬ IsParallelotope K, some coordinate i₀ has βC i₀ - αC i₀ < 1!
    have hnarrow : ∃ i₀ : Fin p, βC i₀ - αC i₀ < 1 := by
      by_contra! hall
      have hα0 : ∀ i, αC i = 0 := fun i =>
        le_antisymm (by linarith [hall i, hX_le1 i (cMax i) (hcMax i).1.1]) (hX_nn i (cMin i) (hcMin i).1.1)
      have hβ1 : ∀ i, βC i = 1 := fun i =>
        le_antisymm (hX_le1 i (cMax i) (hcMax i).1.1) (by linarith [hall i, hα0 i])
      -- Then K = eK '' unitCube (p + 1), contradicting ¬ IsParallelotope K!
      let eK : (Fin (p + 1) → ℝ) →ᵃ[ℝ] E :=
        { toFun := fun u => e 0 + ∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt'
          linear :=
            { toFun := fun u => ∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt'
              map_add' := fun a b => by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
              map_smul' := fun r a => by
                simp only [Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul, RingHom.id_apply] }
          map_vadd' := fun a b => by
            simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            abel }
      have heK_inj : Function.Injective eK := by
        intro a b hab
        have hsub : ∑ i : Fin p, (a i.castSucc - b i.castSucc) • v i +
            (a (Fin.last p) - b (Fin.last p)) • vt' = 0 := by
          have h1 : eK a - eK b = 0 := sub_eq_zero.mpr hab
          change (e 0 + ∑ i : Fin p, a i.castSucc • v i + a (Fin.last p) • vt') -
              (e 0 + ∑ i : Fin p, b i.castSucc • v i + b (Fin.last p) • vt') = 0 at h1
          have h2 : (e 0 + ∑ i : Fin p, a i.castSucc • v i + a (Fin.last p) • vt') -
              (e 0 + ∑ i : Fin p, b i.castSucc • v i + b (Fin.last p) • vt') =
              ∑ i : Fin p, (a i.castSucc - b i.castSucc) • v i +
              (a (Fin.last p) - b (Fin.last p)) • vt' := by
            rw [show ∑ i : Fin p, (a i.castSucc - b i.castSucc) • v i =
              ∑ i : Fin p, a i.castSucc • v i - ∑ i : Fin p, b i.castSucc • v i from by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _]
            rw [sub_smul]; abel
          rw [← h2]; exact h1
        have ht0 := congrArg t.linear hsub
        rw [map_add, map_sum, map_smul, map_zero, ht_lin_vt', smul_eq_mul, mul_one] at ht0
        have hs0 : ∑ i : Fin p, t.linear ((a i.castSucc - b i.castSucc) • v i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [map_smul, htv i, smul_zero]
        rw [hs0, zero_add] at ht0
        have hlast : a (Fin.last p) = b (Fin.last p) := sub_eq_zero.mp ht0
        ext k
        refine Fin.lastCases hlast (fun i => ?_) k
        have hxi := congrArg (X i).linear hsub
        rw [map_add, map_sum, map_smul, map_zero, hX_lin_vt', smul_zero, add_zero] at hxi
        rw [Finset.sum_eq_single i] at hxi
        · rw [map_smul, hX_lin_v, if_pos rfl, smul_eq_mul, mul_one] at hxi
          exact sub_eq_zero.mp hxi
        · intro j _ hji; rw [map_smul, hX_lin_v, if_neg hji, smul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have heK_img : eK '' unitCube (p + 1) = K := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩
          have hz_span : eK u ∈ affineSpan ℝ K := by
            dsimp only [eK, AffineMap.coe_mk]
            have hmem : ∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt' ∈ vectorSpan ℝ K :=
              (vectorSpan ℝ K).add_mem
                ((vectorSpan ℝ K).sum_mem fun i _ => (vectorSpan ℝ K).smul_mem _ (hv_memK i))
                ((vectorSpan ℝ K).smul_mem _ hvt'_memK)
            have heq : e 0 + ∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt' =
                e 0 + (∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt') := by abel
            rw [heq]
            exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K he0_K) hmem
          have htz : t (eK u) = u (Fin.last p) := by
            have h1 := budget_height_difference t (eK u) (e 0)
            have hd' : eK u - e 0 = ∑ i : Fin p, u i.castSucc • v i + u (Fin.last p) • vt' := by
              dsimp only [eK, AffineMap.coe_mk]; abel
            rw [hd', map_add, map_sum, map_smul, ht_lin_vt', smul_eq_mul, mul_one, hte0, sub_zero] at h1
            have hs0 : ∑ i : Fin p, t.linear (u i.castSucc • v i) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [map_smul, htv i, smul_zero]
            rw [hs0, zero_add] at h1; exact h1.symm
          have hXz : ∀ i : Fin p, X i (eK u) = u i.castSucc := fun i => by
            have h1 := budget_height_difference (X i) (eK u) (e 0)
            have hd' : eK u - e 0 = ∑ j : Fin p, u j.castSucc • v j + u (Fin.last p) • vt' := by
              dsimp only [eK, AffineMap.coe_mk]; abel
            rw [hd', map_add, map_sum, map_smul, hX_lin_vt', smul_zero, add_zero, hX_e] at h1
            rw [Finset.sum_eq_single i] at h1
            · rw [map_smul, hX_lin_v, if_pos rfl, smul_eq_mul, mul_one] at h1
              simpa using h1.symm
            · intro j _ hji; rw [map_smul, hX_lin_v, if_neg hji, smul_zero]
            · intro h; exact (h (Finset.mem_univ i)).elim
          -- Check φ (eK u) ≥ 0 for every φ ∈ P0!
          refine hP0_rep (eK u) hz_span fun φ hφ => ?_
          have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
            have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩; rw [hP0_range φ hφ] at hm; exact hm.1
          have hs_mem := hu (Fin.last p)
          rcases hP0_expand φ hφ with hall | ⟨i, hother, _⟩
          · have h1 := haff_expand φ (eK u) hz_span
            have h2 := haff_expand φ c₀ (subset_affineSpan ℝ K hc₀K)
            have hs1 : ∑ k, φ.linear (v k) * X k (eK u) = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
            have hs2 : ∑ k, φ.linear (v k) * X k c₀ = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
            rw [hs1, add_zero, htz] at h1; rw [hs2, add_zero, htc₀, mul_one] at h2
            nlinarith [hφ_nn (e 0) he0_K, hφ_nn c₀ hc₀K, hs_mem.1, hs_mem.2]
          · have hform : ∀ y ∈ affineSpan ℝ K, φ y = φ (e 0) + φ.linear (v i) * X i y + φ.linear vt' * t y := fun y hy => by
              rw [haff_expand φ y hy]
              have hsum : ∑ k, φ.linear (v k) * X k y = φ.linear (v i) * X i y := by
                rw [Finset.sum_eq_single i]
                · intro k _ hki; rw [hother k hki, zero_mul]
                · intro h; exact (h (Finset.mem_univ i)).elim
              rw [hsum]
            have h1_cube : Pi.single i (1 : ℝ) ∈ unitCube p := fun k => by
              by_cases hk : k = i
              · subst hk; simp
              · simp [Pi.single_eq_of_ne hk]
            have h00 := hφ_nn (e 0) he0_K
            have h10 := hφ_nn (e (Pi.single i 1)) (hB.1 (he_mem _ h1_cube))
            have h01 := hφ_nn (cMin i) (hcMin i).1.1
            have h11 := hφ_nn (cMax i) (hcMax i).1.1
            rw [hform (e (Pi.single i 1)) (subset_affineSpan ℝ K (hB.1 (he_mem _ h1_cube))),
              hX_e, Pi.single_eq_same, (he_mem _ h1_cube).2, mul_one, mul_zero, add_zero] at h10
            rw [hform (cMin i) (subset_affineSpan ℝ K (hcMin i).1.1),
              show X i (cMin i) = 0 from hα0 i, (hcMin i).1.2, mul_zero, add_zero, mul_one] at h01
            rw [hform (cMax i) (subset_affineSpan ℝ K (hcMax i).1.1),
              show X i (cMax i) = 1 from hβ1 i, (hcMax i).1.2, mul_one, mul_one] at h11
            rw [hform (eK u) hz_span, hXz i, htz]
            have hui := hu i.castSucc
            have hcomb : (1 - u (Fin.last p)) * ((1 - u i.castSucc) * φ (e 0) + u i.castSucc * (φ (e 0) + φ.linear (v i))) +
                u (Fin.last p) * ((1 - u i.castSucc) * (φ (e 0) + φ.linear vt') + u i.castSucc * (φ (e 0) + φ.linear (v i) + φ.linear vt')) =
                φ (e 0) + φ.linear (v i) * u i.castSucc + φ.linear vt' * u (Fin.last p) := by ring
            rw [← hcomb]
            exact add_nonneg
              (mul_nonneg (by linarith [hs_mem.2]) (add_nonneg (mul_nonneg (by linarith [hui.2]) h00) (mul_nonneg hui.1 h10)))
              (mul_nonneg hs_mem.1 (add_nonneg (mul_nonneg (by linarith [hui.2]) h01) (mul_nonneg hui.1 h11)))
        · intro hz
          let u : Fin (p + 1) → ℝ := Fin.snoc (fun i : Fin p => X i z) (t z)
          refine ⟨u, fun k => Fin.lastCases (by simp [u, budget_range_bounds ht z hz])
            (fun i => by simp [u, hX_nn i z hz, hX_le1 i z hz]) k, ?_⟩
          have hexp := hspan_expand' z (subset_affineSpan ℝ K hz)
          dsimp only [eK, AffineMap.coe_mk, u]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have h1 : e 0 + ∑ i : Fin p, X i z • v i + t z • vt' =
              e 0 + (∑ i : Fin p, X i z • v i + t z • vt') := by abel
          rw [h1, ← hexp, add_sub_cancel]
      apply hnot
      have hcast : Fin (affineDim K) ≃ Fin (p + 1) := finCongr hBd.symm
      let eK' : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E :=
        eK.comp (LinearEquiv.funCongrLeft ℝ ℝ hcast.symm).toAffineMap
      refine ⟨eK', heK_inj.comp (LinearEquiv.injective _), ?_⟩
      refine Eq.trans ?_ heK_img
      ext z; simp only [Set.mem_image, eK', AffineMap.comp_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨fun m => u (hcast.symm m), fun m => hu _, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨fun m => u (hcast m), fun m => hu _, by congr 1; ext m; simp⟩
    obtain ⟨i₀, hi₀_nar⟩ := hnarrow
    -- Cover V(C) with 2^(p - 1) directions pairing along i₀!
    let dir2 : ({j : Fin p // j ≠ i₀} → Bool) → E := fun τ =>
      -vt' + ((1 - αC i₀ - βC i₀) / 2) • v i₀ +
        ∑ j : {j : Fin p // j ≠ i₀}, (1 / 2 - if τ j then βC j.1 else αC j.1) • v j.1
    let W2 : Finset E := Finset.univ.image dir2
    have hW2_card : W2.card ≤ 2 ^ (p - 1) := by
      have hcard_neq : Fintype.card {j : Fin p // j ≠ i₀} = p - 1 := by
        rw [Fintype.card_subtype_compl]; simp
      calc W2.card ≤ (Finset.univ : Finset ({j : Fin p // j ≠ i₀} → Bool)).card := Finset.card_image_le
        _ = 2 ^ (p - 1) := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_neq]
    have hW2_cov : ∀ z, IsVertex K z → t z = 1 → ∃ d ∈ W2, IlluminatesBy K d z := by
      intro z hz htz
      have hzC : z ∈ C := ⟨hz.1, htz⟩
      -- Every vertex of C has X j z ∈ {αC j, βC j}!
      have hX_ext : ∀ j : Fin p, X j z = αC j ∨ X j z = βC j := by
        intro j
        by_contra! hne
        have hlo : αC j < X j z := lt_of_le_of_ne (hC_bounds j z hzC).1 (Ne.symm hne.1)
        have hhi : X j z < βC j := lt_of_le_of_ne (hC_bounds j z hzC).2 hne.2
        let δ := min (X j z - αC j) (βC j - X j z)
        have hδ : 0 < δ := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
        let z1 := z - δ • v j
        let z2 := z + δ • v j
        have hz1_span : z1 ∈ affineSpan ℝ K := by
          rw [show z1 = z + -(δ • v j) from sub_eq_add_neg _ _]
          exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hz.1) ((vectorSpan ℝ K).neg_mem ((vectorSpan ℝ K).smul_mem δ (hv_memK j)))
        have hz2_span : z2 ∈ affineSpan ℝ K :=
          add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hz.1) ((vectorSpan ℝ K).smul_mem δ (hv_memK j))
        have htz1 : t z1 = 1 := by
          have h := budget_affine_step t z (v j) (-δ); rw [htv j, mul_zero, add_zero, htz] at h
          simpa [z1, sub_eq_add_neg, neg_smul] using h
        have htz2 : t z2 = 1 := by
          have h := budget_affine_step t z (v j) δ; rw [htv j, mul_zero, add_zero, htz] at h; exact h
        have hz1_C : z1 ∈ C := hC_box_char z1 hz1_span htz1 fun k => by
          have h := budget_affine_step (X k) z (v j) (-δ)
          have heq : X k z1 = X k z - δ * (X k).linear (v j) := by
            simpa [z1, sub_eq_add_neg, neg_smul] using h
          rw [heq, hX_lin_v]
          by_cases hjk : j = k
          · subst hjk; rw [if_pos rfl, mul_one]
            exact ⟨by linarith [min_le_left (X j z - αC j) (βC j - X j z)], by linarith⟩
          · rw [if_neg hjk, mul_zero, sub_zero]; exact hC_bounds k z hzC
        have hz2_C : z2 ∈ C := hC_box_char z2 hz2_span htz2 fun k => by
          have h := budget_affine_step (X k) z (v j) δ
          rw [h, hX_lin_v]
          by_cases hjk : j = k
          · subst hjk; rw [if_pos rfl, mul_one]
            exact ⟨by linarith, by linarith [min_le_right (X j z - αC j) (βC j - X j z)]⟩
          · rw [if_neg hjk, mul_zero, add_zero]; exact hC_bounds k z hzC
        have hseg : z ∈ openSegment ℝ z1 z2 := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          dsimp only [z1, z2]; module⟩
        have heq := hz.2 hz1_C.1 hz2_C.1 hseg
        have hdiff : δ • v j = 0 := sub_eq_self.mp heq
        have h1 := congrArg (X j).linear hdiff
        rw [map_smul, map_zero, hX_lin_v, if_pos rfl, smul_eq_mul, mul_one] at h1
        linarith
      let τ : {j : Fin p // j ≠ i₀} → Bool := fun j => decide (X j.1 z = βC j.1)
      refine ⟨dir2 τ, Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩, 1 / 2, by norm_num, ?_⟩
      have hd2_span : dir2 τ ∈ vectorSpan ℝ K :=
        (vectorSpan ℝ K).add_mem
          ((vectorSpan ℝ K).add_mem ((vectorSpan ℝ K).neg_mem hvt'_memK)
            ((vectorSpan ℝ K).smul_mem _ (hv_memK i₀)))
          ((vectorSpan ℝ K).sum_mem fun j _ => (vectorSpan ℝ K).smul_mem _ (hv_memK j.1))
      let q := z + dir2 τ
      have hq_span : q ∈ affineSpan ℝ K :=
        add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hz.1) hd2_span
      have htq : t q = 0 := by
        have h := budget_affine_step t z (dir2 τ) 1
        rw [one_smul, one_mul, htz] at h
        dsimp only [q]; rw [h]; dsimp only [dir2]
        rw [map_add, map_add, map_neg, ht_lin_vt', map_smul, htv i₀, smul_zero, map_sum]
        have hs0 : ∑ j : {j : Fin p // j ≠ i₀}, t.linear ((1 / 2 - if τ j then βC j.1 else αC j.1) • v j.1) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [map_smul, htv j.1, smul_zero]
        rw [hs0]; linarith
      have hXq_int : ∀ j : Fin p, 0 < X j q ∧ X j q < 1 := fun j => by
        have h := budget_affine_step (X j) z (dir2 τ) 1
        rw [one_smul, one_mul] at h
        dsimp only [q]; rw [h]; dsimp only [dir2]
        rw [map_add, map_add, map_neg, hX_lin_vt', neg_zero, zero_add, map_smul, smul_eq_mul, hX_lin_v, map_sum]
        by_cases hj : j = i₀
        · subst hj; rw [if_pos rfl, mul_one]
          have hs0 : ∑ k : {k : Fin p // k ≠ j}, (X j).linear ((1 / 2 - if τ k then βC k.1 else αC k.1) • v k.1) = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [map_smul, hX_lin_v, if_neg k.2, smul_zero]
          rw [hs0, add_zero]
          rcases hX_ext j with hα | hβ
          · rw [hα]; have := hαβ_lt j; constructor <;> linarith
          · rw [hβ]; have := hαβ_lt j; constructor <;> linarith
        · rw [if_neg (Ne.symm hj), mul_zero, zero_add]
          let jsub : {k : Fin p // k ≠ i₀} := ⟨j, hj⟩
          rw [Finset.sum_eq_single jsub]
          · rw [map_smul, hX_lin_v, if_pos rfl, smul_eq_mul, mul_one]
            dsimp only [τ, jsub]
            rcases hX_ext j with hα | hβ
            · have hne' : αC j ≠ βC j := (hαβ_lt j).ne
              simp only [τ, jsub, hα, hne', decide_false, Bool.false_eq_true, ↓reduceIte]
              constructor <;> linarith
            · simp only [τ, jsub, hβ, decide_true, ↓reduceIte]
              constructor <;> linarith
          · intro k _ hkj; rw [map_smul, hX_lin_v, if_neg (fun heq => hkj (Subtype.ext heq)), smul_zero]
          · intro hm; exact (hm (Finset.mem_univ jsub)).elim
      have hq_B : q ∈ B := by
        have huq : (fun j : Fin p => X j q) ∈ unitCube p := fun j => ⟨(hXq_int j).1.le, (hXq_int j).2.le⟩
        have hq_eq : q = e (fun j : Fin p => X j q) := by
          have h1 := hspan_expand' q hq_span
          rw [htq, zero_smul, add_zero] at h1
          have h2 := he_expand (fun j : Fin p => X j q)
          have : q - e 0 = e (fun j : Fin p => X j q) - e 0 := h1.trans h2.symm
          exact sub_left_inj.mp this
        rw [hq_eq]; exact he_mem _ huq
      have hy_span : z + (1 / 2 : ℝ) • dir2 τ ∈ affineSpan ℝ K :=
        add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hz.1) ((vectorSpan ℝ K).smul_mem _ hd2_span)
      apply budget_strict_tests_interior hP0_fin hP0_rep hy_span
      intro φ hφ
      have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
        have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩; rw [hP0_range φ hφ] at hm; exact hm.1
      have hmid_val : φ (z + (1 / 2 : ℝ) • dir2 τ) = (φ z + φ q) / 2 := by
        have h1 := budget_affine_step φ z (dir2 τ) (1 / 2)
        have h2 := budget_affine_step φ z (dir2 τ) 1
        rw [one_smul, one_mul] at h2
        dsimp only [q]; linarith
      rw [hmid_val]
      rcases hP0_expand φ hφ with hall | ⟨i, hother, hi_ne⟩
      · have hdiff := haff_expand φ z (subset_affineSpan ℝ K hz.1)
        have hdiffq := haff_expand φ q hq_span
        have hs1 : ∑ k, φ.linear (v k) * X k z = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        have hs2 : ∑ k, φ.linear (v k) * X k q = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        rw [hs1, add_zero, htz, mul_one] at hdiff
        rw [hs2, add_zero, htq, mul_zero, add_zero] at hdiffq
        have hvt_ne : φ.linear vt' ≠ 0 := by
          intro h0
          have h0m : (0 : ℝ) ∈ φ '' K := by rw [hP0_range φ hφ]; exact ⟨le_rfl, zero_le_one⟩
          have h1m : (1 : ℝ) ∈ φ '' K := by rw [hP0_range φ hφ]; exact ⟨zero_le_one, le_rfl⟩
          obtain ⟨y0', hy0', hφ0⟩ := h0m; obtain ⟨y1', hy1', hφ1⟩ := h1m
          have e0' := haff_expand φ y0' (subset_affineSpan ℝ K hy0')
          have e1' := haff_expand φ y1' (subset_affineSpan ℝ K hy1')
          have s0 : ∑ k, φ.linear (v k) * X k y0' = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
          have s1 : ∑ k, φ.linear (v k) * X k y1' = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
          rw [s0, add_zero, h0, zero_mul, add_zero] at e0'
          rw [s1, add_zero, h0, zero_mul, add_zero] at e1'
          linarith
        have hsum_pos : 0 < φ z + φ q := by
          have hz0 := hφ_nn z hz.1; have hq0 := hφ_nn q (hB.1 hq_B)
          have hneq : φ z ≠ φ q := fun heq => hvt_ne (by linarith)
          rcases hz0.eq_or_lt with h | h
          · rcases hq0.eq_or_lt with h' | h'
            · exact (hneq (h.symm.trans h')).elim
            · linarith
          · linarith
        linarith
      · -- φ q > 0 since q ∈ relint B and φ depends nontrivially on X i!
        let δ := min (X i q) (1 - X i q)
        have hδ : 0 < δ := lt_min (hXq_int i).1 (sub_pos.mpr (hXq_int i).2)
        let sgn : ℝ := if 0 < φ.linear (v i) then -δ else δ
        let uq' : Fin p → ℝ := Function.update (fun j => X j q) i (X i q + sgn)
        have huq' : uq' ∈ unitCube p := fun k => by
          by_cases hk : k = i
          · subst hk; simp only [uq', Function.update_self, Set.mem_Icc, sgn]
            split_ifs
            · exact ⟨by linarith [min_le_left (X k q) (1 - X k q)], by linarith [(hXq_int k).2]⟩
            · exact ⟨by linarith [(hXq_int k).1], by linarith [min_le_right (X k q) (1 - X k q)]⟩
          · simp only [uq', Function.update_of_ne hk]; exact ⟨(hXq_int k).1.le, (hXq_int k).2.le⟩
        have hq'_eq : e uq' = q + sgn • v i := by
          have hq_eq : q = e (fun j : Fin p => X j q) := by
            have h1 := hspan_expand' q hq_span; rw [htq, zero_smul, add_zero] at h1
            exact sub_left_inj.mp (h1.trans (he_expand _).symm)
          have hdiff : e uq' - q = sgn • v i := by
            rw [hq_eq]
            calc e uq' - e (fun j => X j q)
                = (e uq' - e 0) - (e (fun j => X j q) - e 0) := by abel
              _ = ∑ k, (uq' k - X k q) • v k := by
                  rw [he_expand, he_expand, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
              _ = sgn • v i := by
                  rw [Finset.sum_eq_single i]
                  · simp [uq']
                  · intro k _ hki; simp [uq', Function.update_of_ne hki]
                  · intro h; exact (h (Finset.mem_univ i)).elim
          rw [← hdiff]; abel
        have hφq' := hφ_nn (e uq') (hB.1 (he_mem uq' huq'))
        rw [hq'_eq, budget_affine_step] at hφq'
        have hφq_pos : 0 < φ q := by
          dsimp only [sgn] at hφq'
          rcases lt_or_gt_of_ne hi_ne with hneg | hpos
          · rw [if_neg (not_lt.mpr hneg.le)] at hφq'; nlinarith
          · rw [if_pos hpos] at hφq'; nlinarith
        linarith [hφ_nn z hz.1]
    -- Combine W1 ∪ W2: card ≤ 2^p + 2^(p - 1) = 3 * 2^(d - 2)!
    have hcover : Illuminates K ((W1 ∪ W2 : Finset E) : Set E) := by
      apply illuminates_of_vertices hK
      intro z hz
      rcases (budget_range_bounds ht z hz.1).2.eq_or_lt with h1 | hlt
      · obtain ⟨d, hd2, hdz⟩ := hW2_cov z hz h1
        exact ⟨d, Finset.mem_union.mpr (Or.inr hd2), hdz⟩
      · obtain ⟨d, hd1, hdz⟩ := hW1_cov z hz hlt
        exact ⟨d, Finset.mem_union.mpr (Or.inl hd1), hdz⟩
    have hi := illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty (by omega)) hcover
    have hpowp : (2 : ℕ) ^ p = 2 * 2 ^ (p - 1) := by
      have he : p = p - 1 + 1 := by omega
      conv_lhs => rw [he, pow_succ, Nat.mul_comm]
    have hpowd : affineDim K - 2 = p - 1 := by omega
    apply budget_of_strong_bound
    have hcard := Finset.card_union_le W1 W2
    have hbound : (W1 ∪ W2).card ≤ 3 * 2 ^ (affineDim K - 2) := by
      rw [hpowd]
      omega
    exact hi.trans hbound


end ThreeLevelBudgetBox

end FewLevelIllumination
