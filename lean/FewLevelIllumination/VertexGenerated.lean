-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.FactorSplitting

/-!
# Section 4.3: Vertex-Generated Three-Level Polytopes, Exact Illumination Counts, and Theorem 1.8

Intermediate lemma and complete compared theorem proofs:
- Intermediate lemma `lemma_4_4` (`\label{lem:list}`): A vertex-generated three-level polygon
  is affinely equivalent to a square, `H`, or `Z_3`,
- Complete theorem `theorem_1_6_proof` (`\label{thm:classification}`): Four-way equivalence
  characterizing vertex-generated three-level polytopes, plus three-levelness of every `vgProduct`,
- Complete theorem `theorem_1_7_proof` (`\label{thm:count}`): Exact maximum antipodal cardinality
  and illumination number `2^a 3^b ∏ C(k_ℓ, ⌊k_ℓ/2⌋)` (via self-contained de Bruijn–van Ebbenhorst
  Tengbergen–Kruyswijk symmetric-chain induction) plus `3 · 2^{d-2}` bound and equality cases,
- Complete theorem `theorem_1_8_proof` (`\label{thm:strong}`): Full proof of Theorem 1.8
  assembling `theorem_1_8_structural` from `FactorSplitting` with planar illumination
  (`lemma_2_1`) and the quotient illumination and binomial lemmas proved in this module.
-/

@[expose] public section

namespace FewLevelIllumination

section VertexGenerated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Part 1: Concrete Geometry of `pentagonH` -/

private abbrev pH_A : Fin 2 → ℝ := ![0, 0]
private abbrev pH_B : Fin 2 → ℝ := ![1, 0]
private abbrev pH_C : Fin 2 → ℝ := ![1, 1]
private abbrev pH_D : Fin 2 → ℝ := ![0, 1]
private noncomputable abbrev pH_E : Fin 2 → ℝ := ![(-1 / 2 : ℝ), (1 / 2 : ℝ)]

private noncomputable def pentagonH_verts : Finset (Fin 2 → ℝ) := {pH_A, pH_B, pH_C, pH_D, pH_E}

private lemma mem_pentagonH_iff (x : Fin 2 → ℝ) :
    x ∈ pentagonH ↔
      0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ≤ 1 ∧ 0 ≤ x 0 + x 1 ∧ 0 ≤ 1 + x 0 - x 1 := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : Fin 2 → ℝ |
        0 ≤ y 1 ∧ y 1 ≤ 1 ∧ y 0 ≤ 1 ∧ 0 ≤ y 0 + y 1 ∧ 0 ≤ 1 + y 0 - y 1} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : unitCube 2 ∪ {pH_E} ⊆
        {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ y 0 ≤ 1 ∧ 0 ≤ y 0 + y 1 ∧ 0 ≤ 1 + y 0 - y 1} := by
      rintro y (hy | rfl)
      · have h0 := hy 0; have h1 := hy 1
        refine ⟨h1.1, h1.2, h0.2, by linarith [h0.1, h1.1], by linarith [h0.1, h1.2]⟩
      · simp [pH_E]; norm_num
    exact convexHull_min hsub hconv hx
  · rintro ⟨hy0, hy1, hx1, hxy, h1xy⟩
    by_cases hx0 : 0 ≤ x 0
    · apply subset_convexHull ℝ _
      left
      intro i; fin_cases i <;> [exact ⟨hx0, hx1⟩; exact ⟨hy0, hy1⟩]
    · push Not at hx0
      have hA : pH_A ∈ pentagonH := subset_convexHull ℝ _ (Set.mem_union_left _ fun i => by fin_cases i <;> norm_num)
      have hD : pH_D ∈ pentagonH := subset_convexHull ℝ _ (Set.mem_union_left _ fun i => by fin_cases i <;> norm_num)
      have hE : pH_E ∈ pentagonH := subset_convexHull ℝ _ (Set.mem_union_right _ rfl)
      let wE : ℝ := -2 * x 0
      let wD : ℝ := x 1 + x 0
      let wA : ℝ := 1 + x 0 - x 1
      have hwE : 0 ≤ wE := by dsimp [wE]; linarith
      have hwD : 0 ≤ wD := by dsimp [wD]; linarith
      have hwA : 0 ≤ wA := by dsimp [wA]; linarith
      have hw_sum : wE + wD + wA = 1 := by dsimp [wE, wD, wA]; ring
      have hx_eq : x = wE • pH_E + wD • pH_D + wA • pH_A := by
        ext i; fin_cases i <;> simp [wE, wD, wA, pH_E, pH_D, pH_A] <;> ring
      have hconv := convex_convexHull ℝ (unitCube 2 ∪ {pH_E})
      rw [hx_eq]
      by_cases hDA : wD + wA = 0
      · have hwD0 : wD = 0 := by linarith
        have hwA0 : wA = 0 := by linarith
        have hwE1 : wE = 1 := by linarith
        simp [hwD0, hwA0, hwE1, hE]
      · have hDA_pos : 0 < wD + wA := lt_of_le_of_ne (by linarith) (Ne.symm hDA)
        have hDA_mem : (wD / (wD + wA)) • pH_D + (wA / (wD + wA)) • pH_A ∈ pentagonH :=
          hconv hD hA (div_nonneg hwD (le_of_lt hDA_pos)) (div_nonneg hwA (le_of_lt hDA_pos))
            (by field_simp)
        have hcomb : wE • pH_E + wD • pH_D + wA • pH_A =
            wE • pH_E + (wD + wA) • ((wD / (wD + wA)) • pH_D + (wA / (wD + wA)) • pH_A) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hDA, mul_div_cancel₀ _ hDA, add_assoc]
        rw [hcomb]
        exact hconv hE hDA_mem hwE (le_of_lt hDA_pos) (by linarith)

private lemma pentagonH_eq_convexHull_verts :
    pentagonH = convexHull ℝ (pentagonH_verts : Set (Fin 2 → ℝ)) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x (hx | rfl)
    · have hcube : unitCube 2 = convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) := by
        apply Set.Subset.antisymm
        · intro y hy
          have h0 := hy 0; have h1 := hy 1
          have hAB : ![y 0, (0 : ℝ)] ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) := by
            have hA : pH_A ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) :=
              subset_convexHull ℝ _ (by simp)
            have hB : pH_B ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) :=
              subset_convexHull ℝ _ (by simp)
            have heq : ![y 0, (0 : ℝ)] = (1 - y 0) • pH_A + y 0 • pH_B := by
              ext i; fin_cases i <;> simp [pH_A, pH_B]
            rw [heq]; exact convex_convexHull ℝ _ hA hB (by linarith [h0.2]) h0.1 (by ring)
          have hDC : ![y 0, (1 : ℝ)] ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) := by
            have hD : pH_D ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) :=
              subset_convexHull ℝ _ (by simp)
            have hC : pH_C ∈ convexHull ℝ ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) :=
              subset_convexHull ℝ _ (by simp)
            have heq : ![y 0, (1 : ℝ)] = (1 - y 0) • pH_D + y 0 • pH_C := by
              ext i; fin_cases i <;> simp [pH_D, pH_C]
            rw [heq]; exact convex_convexHull ℝ _ hD hC (by linarith [h0.2]) h0.1 (by ring)
          have hy_eq : y = (1 - y 1) • ![y 0, (0 : ℝ)] + y 1 • ![y 0, (1 : ℝ)] := by
            ext i; fin_cases i <;> simp <;> ring
          rw [hy_eq]; exact convex_convexHull ℝ _ hAB hDC (by linarith [h1.2]) h1.1 (by ring)
        · refine convexHull_min ?_ (isConvexBody_unitCube 2).1
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> constructor <;> norm_num [pH_A, pH_B, pH_C, pH_D]
      have hsub : ({pH_A, pH_B, pH_C, pH_D} : Set (Fin 2 → ℝ)) ⊆ (pentagonH_verts : Set (Fin 2 → ℝ)) := by
        intro y hy; simp only [pentagonH_verts, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto
      exact convexHull_mono hsub (hcube ▸ hx)
    · exact subset_convexHull ℝ _ (by simp [pentagonH_verts])
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro y hy
    simp only [pentagonH_verts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rw [mem_pentagonH_iff]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> norm_num [pH_A, pH_B, pH_C, pH_D, pH_E]

private lemma isPolytope_pentagonH : IsPolytope pentagonH :=
  ⟨pentagonH_verts, pentagonH_eq_convexHull_verts⟩

private lemma affineDim_pentagonH : affineDim pentagonH = 2 := by
  have hle : vectorSpan ℝ (unitCube 2) ≤ vectorSpan ℝ pentagonH :=
    vectorSpan_mono ℝ (Set.subset_union_left.trans (subset_convexHull ℝ _))
  have htop : vectorSpan ℝ pentagonH = ⊤ :=
    eq_top_iff.mpr (by rw [← vectorSpan_unitCube 2]; exact hle)
  change Module.finrank ℝ (vectorSpan ℝ pentagonH) = 2
  rw [htop]; simp

private lemma mem_intrinsicInterior_pentagonH_iff (x : Fin 2 → ℝ) :
    x ∈ intrinsicInterior ℝ pentagonH ↔
      0 < x 1 ∧ x 1 < 1 ∧ x 0 < 1 ∧ 0 < x 0 + x 1 ∧ 0 < 1 + x 0 - x 1 := by
  have hne : pentagonH.Nonempty := ⟨pH_A, (mem_pentagonH_iff _).mpr (by norm_num [pH_A])⟩
  rw [intrinsicInterior_eq_interior_of_affineDim_eq hne affineDim_pentagonH]
  let U : Set (Fin 2 → ℝ) := {y | 0 < y 1 ∧ y 1 < 1 ∧ y 0 < 1 ∧ 0 < y 0 + y 1 ∧ 0 < 1 + y 0 - y 1}
  have hU_open' : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).inter
          ((isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1))).inter
            (isOpen_lt continuous_const ((continuous_const.add (continuous_apply 0)).sub (continuous_apply 1))))))
  have hU_sub : U ⊆ pentagonH := fun y hy => by
    rw [mem_pentagonH_iff]; exact ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2.1, le_of_lt hy.2.2.2.2⟩
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hmem : ∀ v : Fin 2 → ℝ, (∀ i, |v i| < r) → x + v ∈ pentagonH := fun v hv =>
      interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr]
        intro i; exact hv i))
    have hpos_half : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
    have hneg_half : |-r / 2| < r := by rw [abs_div, abs_neg, abs_of_pos hr]; norm_num; linarith
    have h1 := (mem_pentagonH_iff _).mp (hmem ![0, -r / 2] (fun i => by fin_cases i <;> simp [hr, hneg_half]))
    have h2 := (mem_pentagonH_iff _).mp (hmem ![0, r / 2] (fun i => by fin_cases i <;> simp [hr, hpos_half]))
    have h3 := (mem_pentagonH_iff _).mp (hmem ![r / 2, 0] (fun i => by fin_cases i <;> simp [hr, hpos_half]))
    have h4 := (mem_pentagonH_iff _).mp (hmem ![-r / 2, 0] (fun i => by fin_cases i <;> simp [hr, hneg_half]))
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3 h4
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2.1],
      by linarith [h4.2.2.2.1], by linarith [h4.2.2.2.2]⟩
  · intro hx
    exact interior_maximal hU_sub hU_open' hx

private lemma isVertex_pentagonH_iff (v : Fin 2 → ℝ) :
    IsVertex pentagonH v ↔ v ∈ pentagonH_verts := by
  have hv_of_strict : ∀ (w : Fin 2 → ℝ) (a b : ℝ), w ∈ pentagonH →
      (∀ y ∈ pentagonH, a * y 0 + b * y 1 ≤ a * w 0 + b * w 1 ∧
        (a * y 0 + b * y 1 = a * w 0 + b * w 1 → y = w)) → IsVertex pentagonH w := by
    intro w a b hw huniq
    refine ⟨hw, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have h1 := (huniq y₁ hy₁).1
    have h2 := (huniq y₂ hy₂).1
    have hEq : r₁ * (a * y₁ 0 + b * y₁ 1) + r₂ * (a * y₂ 0 + b * y₂ 1) = a * w 0 + b * w 1 := by
      have h0 := congrFun hcomb 0; have h1' := congrFun hcomb 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1'
      rw [← h0, ← h1']; ring
    have hsum : (r₁ + r₂) * (a * w 0 + b * w 1) = a * w 0 + b * w 1 := by rw [hr12, one_mul]
    have hdiff : r₁ * ((a * w 0 + b * w 1) - (a * y₁ 0 + b * y₁ 1)) +
        r₂ * ((a * w 0 + b * w 1) - (a * y₂ 0 + b * y₂ 1)) = 0 := by linarith
    have hnn2 : 0 ≤ r₂ * ((a * w 0 + b * w 1) - (a * y₂ 0 + b * y₂ 1)) :=
      mul_nonneg (le_of_lt hr₂) (sub_nonneg.mpr h2)
    have hnn1 : 0 ≤ r₁ * ((a * w 0 + b * w 1) - (a * y₁ 0 + b * y₁ 1)) :=
      mul_nonneg (le_of_lt hr₁) (sub_nonneg.mpr h1)
    have hzero1 : r₁ * ((a * w 0 + b * w 1) - (a * y₁ 0 + b * y₁ 1)) = 0 := by linarith
    have hsub0 : (a * w 0 + b * w 1) - (a * y₁ 0 + b * y₁ 1) = 0 :=
      (mul_eq_zero.mp hzero1).resolve_left (ne_of_gt hr₁)
    exact (huniq y₁ hy₁).2 (by linarith)
  constructor
  · intro hv
    exact Finset.mem_coe.mp (extremePoints_convexHull_subset (pentagonH_eq_convexHull_verts ▸ hv))
  · intro hv
    simp only [pentagonH_verts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine hv_of_strict pH_A (-1) (-2) ((mem_pentagonH_iff _).mpr (by norm_num [pH_A])) fun y hy => ?_
      rcases (mem_pentagonH_iff y).mp hy with ⟨hy0, hy1, hx1, hxy, h1xy⟩
      refine ⟨by simp [pH_A]; linarith, fun hEq => ?_⟩
      simp [pH_A] at hEq
      ext i; fin_cases i <;> simp [pH_A] <;> linarith
    · refine hv_of_strict pH_B 2 (-1) ((mem_pentagonH_iff _).mpr (by norm_num [pH_B])) fun y hy => ?_
      rcases (mem_pentagonH_iff y).mp hy with ⟨hy0, hy1, hx1, hxy, h1xy⟩
      refine ⟨by simp [pH_B]; linarith, fun hEq => ?_⟩
      simp [pH_B] at hEq
      ext i; fin_cases i <;> simp [pH_B] <;> linarith
    · refine hv_of_strict pH_C 2 1 ((mem_pentagonH_iff _).mpr (by norm_num [pH_C])) fun y hy => ?_
      rcases (mem_pentagonH_iff y).mp hy with ⟨hy0, hy1, hx1, hxy, h1xy⟩
      refine ⟨by simp [pH_C]; linarith, fun hEq => ?_⟩
      simp [pH_C] at hEq
      ext i; fin_cases i <;> simp [pH_C] <;> linarith
    · refine hv_of_strict pH_D (-1) 2 ((mem_pentagonH_iff _).mpr (by norm_num [pH_D])) fun y hy => ?_
      rcases (mem_pentagonH_iff y).mp hy with ⟨hy0, hy1, hx1, hxy, h1xy⟩
      refine ⟨by simp [pH_D]; linarith, fun hEq => ?_⟩
      simp [pH_D] at hEq
      ext i; fin_cases i <;> simp [pH_D] <;> linarith
    · refine hv_of_strict pH_E (-1) 0 ((mem_pentagonH_iff _).mpr (by norm_num [pH_E])) fun y hy => ?_
      rcases (mem_pentagonH_iff y).mp hy with ⟨hy0, hy1, hx1, hxy, h1xy⟩
      refine ⟨by simp [pH_E]; linarith, fun hEq => ?_⟩
      simp [pH_E] at hEq
      ext i; fin_cases i <;> simp [pH_E] <;> linarith

private lemma isThreeLevel_pentagonH : IsThreeLevel pentagonH := by
  intro F hF φ hφnn hF_eq
  -- Every facet of pentagonH is an edge containing 2 vertices, so φ vanishes at 2 of the 5 vertices
  have hF_poly : IsPolytope F := hF.isPolytope isPolytope_pentagonH
  have hF_dim : affineDim F = 1 := by have := hF.2.2.2.2; rw [affineDim_pentagonH] at this; omega
  have hF_verts_sub : {v | IsVertex F v} ⊆ (pentagonH_verts : Set (Fin 2 → ℝ)) := fun v hv => by
    have hExp : IsExposedFace pentagonH F := ⟨hF.1, hF.2.1, hF.2.2.2.1⟩
    exact (isVertex_pentagonH_iff v).mp (hExp.isVertex_of_isVertex hv)
  -- At least 2 distinct vertices of pentagonH lie in F (hence φ v = 0 on them)
  obtain ⟨u₁, u₂, hu12, hu1F, hu2F, h1mem, h2mem⟩ : ∃ u₁ u₂ : Fin 2 → ℝ, u₁ ≠ u₂ ∧ u₁ ∈ F ∧ u₂ ∈ F ∧
      u₁ ∈ pentagonH_verts ∧ u₂ ∈ pentagonH_verts := by
    have hF_hull := hF_poly.eq_convexHull_extremePoints
    have hcard_ge2 : ∃ u₁ ∈ {v | IsVertex F v}, ∃ u₂ ∈ {v | IsVertex F v}, u₁ ≠ u₂ := by
      by_contra hno
      push Not at hno
      have hsub : vectorSpan ℝ F = ⊥ := by
        rw [← direction_affineSpan, hF_hull, affineSpan_convexHull, direction_affineSpan,
          vectorSpan_def, Submodule.span_eq_bot]
        rintro w ⟨a, ha, b, hb, rfl⟩
        change a -ᵥ b = 0
        rw [hno a ha b hb, vsub_self]
      have : affineDim F = 0 := by simp [affineDim, hsub]
      omega
    rcases hcard_ge2 with ⟨u₁, hu₁, u₂, hu₂, hne⟩
    exact ⟨u₁, u₂, hne, hu₁.1, hu₂.1, hF_verts_sub hu₁, hF_verts_sub hu₂⟩
  -- For any affine φ : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, φ x = c + a * x 0 + b * x 1
  let c : ℝ := φ 0
  let a : ℝ := φ.linear ![1, 0]
  let b : ℝ := φ.linear ![0, 1]
  have hφ_eval : ∀ x : Fin 2 → ℝ, φ x = c + a * x 0 + b * x 1 := fun x => by
    have hx : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    have hlin := φ.linearMap_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at hlin
    have h1 : φ x - c = φ.linear x := hlin.symm
    have h2 : φ.linear x = a * x 0 + b * x 1 := by
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    linarith
  have hφA : 0 ≤ c := by simpa [hφ_eval, pH_A] using hφnn pH_A ((mem_pentagonH_iff _).mpr (by norm_num [pH_A]))
  have hφB : 0 ≤ c + a := by simpa [hφ_eval, pH_B] using hφnn pH_B ((mem_pentagonH_iff _).mpr (by norm_num [pH_B]))
  have hφC : 0 ≤ c + a + b := by simpa [hφ_eval, pH_C] using hφnn pH_C ((mem_pentagonH_iff _).mpr (by norm_num [pH_C]))
  have hφD : 0 ≤ c + b := by simpa [hφ_eval, pH_D] using hφnn pH_D ((mem_pentagonH_iff _).mpr (by norm_num [pH_D]))
  have hφE : 0 ≤ c - a / 2 + b / 2 := by
    have := hφnn pH_E ((mem_pentagonH_iff _).mpr (by norm_num [pH_E]))
    rw [hφ_eval] at this; simp only [pH_E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    linarith
  have hu10 : φ u₁ = 0 := (hF_eq ▸ hu1F).2
  have hu20 : φ u₂ = 0 := (hF_eq ▸ hu2F).2
  -- Show φ '' pentagonH_verts has ≤ 3 distinct values!
  have himg_eq : φ '' {v | IsVertex pentagonH v} =
      ({c, c + a, c + a + b, c + b, c - a / 2 + b / 2} : Finset ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_setOf_eq, isVertex_pentagonH_iff, pentagonH_verts,
      Finset.mem_insert, Finset.mem_singleton, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · left; rw [hφ_eval]; simp [pH_A]
      · right; left; rw [hφ_eval]; simp [pH_B]
      · right; right; left; rw [hφ_eval]; simp [pH_C]
      · right; right; right; left; rw [hφ_eval]; simp [pH_D]
      · right; right; right; right; rw [hφ_eval]; simp [pH_E]; ring
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨pH_A, Or.inl rfl, by rw [hφ_eval]; simp [pH_A]⟩
      · exact ⟨pH_B, Or.inr (Or.inl rfl), by rw [hφ_eval]; simp [pH_B]⟩
      · exact ⟨pH_C, Or.inr (Or.inr (Or.inl rfl)), by rw [hφ_eval]; simp [pH_C]⟩
      · exact ⟨pH_D, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hφ_eval]; simp [pH_D]⟩
      · exact ⟨pH_E, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hφ_eval]; simp [pH_E]; ring⟩
  rw [himg_eq, Set.ncard_coe_finset]
  -- Check all pairs u₁ ≠ u₂ in pentagonH_verts: either φ ≡ 0 or φ is one of the 5 edge slacks!
  have hcard_le3_of : ∀ (s₁ s₂ s₃ : ℝ),
      ({c, c + a, c + a + b, c + b, c - a / 2 + b / 2} : Finset ℝ) ⊆ {s₁, s₂, s₃} →
      ({c, c + a, c + a + b, c + b, c - a / 2 + b / 2} : Finset ℝ).card ≤ 3 := fun s₁ s₂ s₃ hsub =>
    (Finset.card_le_card hsub).trans (by
      calc ({s₁, s₂, s₃} : Finset ℝ).card ≤ ({s₂, s₃} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({s₃} : Finset ℝ).card + 1 + 1 := by linarith [Finset.card_insert_le s₂ {s₃}]
        _ = 3 := by simp)
  have hzero_cases : (c = 0 ∧ a = 0) ∨ (c + a = 0 ∧ b = 0) ∨ (c + b = 0 ∧ a = 0) ∨
      (c = 0 ∧ a = b) ∨ (c + b = 0 ∧ a = -b) := by
    simp only [pentagonH_verts, Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    rw [hφ_eval] at hu10 hu20
    rcases h1mem with rfl | rfl | rfl | rfl | rfl <;>
      rcases h2mem with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pH_A, pH_B, pH_C, pH_D, pH_E, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, mul_zero, mul_one, add_zero] at hu10 hu20 <;>
      first
      | exact absurd rfl hu12
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
  rcases hzero_cases with ⟨hc0, ha0⟩ | ⟨hca0, hb0⟩ | ⟨hcb0, ha0⟩ | ⟨hc0, hab⟩ | ⟨hcb0, hab⟩
  · refine hcard_le3_of 0 b (b / 2) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [left; left; right; right; right] <;>
      [linarith; linarith; (left; linarith); (left; linarith); (right; linarith)]
  · refine hcard_le3_of 0 (-a) (-3 * a / 2) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [right; left; left; right; right] <;>
      [(left; linarith); linarith; linarith; (left; linarith); (right; linarith)]
  · refine hcard_le3_of 0 (-b) (-b / 2) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [right; right; left; left; right] <;>
      [(left; linarith); (left; linarith); linarith; linarith; (right; linarith)]
  · refine hcard_le3_of 0 a (2 * a) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [left; right; right; right; left] <;>
      [linarith; (left; linarith); (right; linarith); (left; linarith); linarith]
  · refine hcard_le3_of 0 (-b) (-2 * b) fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [right; right; right; left; left] <;>
      [(left; linarith); (right; linarith); (left; linarith); linarith; linarith]

private lemma isVertexGenerated_pentagonH : IsVertexGenerated pentagonH := by
  ext y
  simp only [Set.mem_iUnion, exists_prop, Set.mem_image, Set.mem_setOf_eq, isVertex_pentagonH_iff]
  constructor
  · rintro ⟨v, hv, x, hx, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x + v), ?_, by module⟩
    have hvH : v ∈ pentagonH := ((isVertex_pentagonH_iff v).mpr hv).1
    have hconv := isPolytope_pentagonH.convex
    have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v ∈ pentagonH :=
      hconv hx hvH (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_add] using h1
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_pentagonH_iff x).mp hx with ⟨hy0, hy1, hx1, hxy, h1xy⟩
    have hpick : ∀ v ∈ pentagonH_verts, (2 : ℝ) • x - v ∈ pentagonH →
        ∃ v ∈ pentagonH_verts, ∃ z ∈ pentagonH, z + v = (2 : ℝ) • x :=
      fun v hv hz => ⟨v, hv, (2 : ℝ) • x - v, hz, sub_add_cancel _ _⟩
    by_cases hx0 : 0 ≤ x 0
    · by_cases hx_half : x 0 ≤ 1 / 2
      · by_cases hy_half : x 1 ≤ 1 / 2
        · exact hpick pH_A (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_A]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
        · exact hpick pH_D (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_D]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
      · by_cases hy_half : x 1 ≤ 1 / 2
        · exact hpick pH_B (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_B]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
        · exact hpick pH_C (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_C]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
    · by_cases hy_lo : x 1 ≤ 1 / 4
      · exact hpick pH_A (by simp [pentagonH_verts])
          ((mem_pentagonH_iff _).mpr (by simp [pH_A]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
      · by_cases hy_hi : 3 / 4 ≤ x 1
        · exact hpick pH_D (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_D]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))
        · exact hpick pH_E (by simp [pentagonH_verts])
            ((mem_pentagonH_iff _).mpr (by simp [pH_E]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩))

private lemma pentagonH_antipodal_triple :
    ∃ A : Finset (Fin 2 → ℝ), A.card = 3 ∧ (A : Set (Fin 2 → ℝ)) ⊆ pentagonH ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal pentagonH x y := by
  refine ⟨{pH_B, pH_C, pH_E}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro h; rw [Finset.mem_singleton] at h; have := congrFun h 0; simp [pH_C, pH_E] at this; linarith
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · have := congrFun h 1; simp [pH_B, pH_C] at this
      · have := congrFun h 0; simp [pH_B, pH_E] at this; linarith
  · intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact (mem_pentagonH_iff _).mpr (by norm_num [pH_B, pH_C, pH_E])
  · intro x hx y hy hne
    have hBC : AreAntipodal pentagonH pH_B pH_C :=
      ⟨(mem_pentagonH_iff _).mpr (by norm_num [pH_B]), (mem_pentagonH_iff _).mpr (by norm_num [pH_C]),
        LinearMap.proj 1, fun z hz => by
          rcases (mem_pentagonH_iff z).mp hz with ⟨h1, h2, _⟩; simp [pH_B, pH_C, h1, h2],
        by simp [pH_B, pH_C]⟩
    have hEB : AreAntipodal pentagonH pH_E pH_B :=
      ⟨(mem_pentagonH_iff _).mpr (by norm_num [pH_E]), (mem_pentagonH_iff _).mpr (by norm_num [pH_B]),
        LinearMap.proj 0, fun z hz => by
          rcases (mem_pentagonH_iff z).mp hz with ⟨_, _, hx1, hxy, h1xy⟩
          simp [pH_E, pH_B]; exact ⟨by linarith, hx1⟩,
        by simp [pH_E, pH_B]; norm_num⟩
    have hEC : AreAntipodal pentagonH pH_E pH_C :=
      ⟨(mem_pentagonH_iff _).mpr (by norm_num [pH_E]), (mem_pentagonH_iff _).mpr (by norm_num [pH_C]),
        LinearMap.proj 0, fun z hz => by
          rcases (mem_pentagonH_iff z).mp hz with ⟨_, _, hx1, hxy, h1xy⟩
          simp [pH_E, pH_C]; exact ⟨by linarith, hx1⟩,
        by simp [pH_E, pH_C]; norm_num⟩
    have hsym : ∀ {a b}, AreAntipodal pentagonH a b → AreAntipodal pentagonH b a := fun {a b} ⟨ha, hb, ℓ, hℓ, hlt⟩ =>
      ⟨hb, ha, -ℓ, fun z hz => ⟨by simp [(hℓ z hz).2], by simp [(hℓ z hz).1]⟩, by simp [hlt]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hBC
    · exact hsym hEB
    · exact hsym hBC
    · exact absurd rfl hne
    · exact hsym hEC
    · exact hEB
    · exact hEC
    · exact absurd rfl hne

private lemma pentagonH_three_lights :
    ∃ V : Finset (Fin 2 → ℝ), V.card ≤ 3 ∧ Illuminates pentagonH (V : Set (Fin 2 → ℝ)) := by
  let v₁ : Fin 2 → ℝ := ![-1, 2]
  let v₂ : Fin 2 → ℝ := ![-1, -2]
  let v₃ : Fin 2 → ℝ := ![1, 0]
  refine ⟨{v₁, v₂, v₃}, ?_, ?_⟩
  · calc ({v₁, v₂, v₃} : Finset _).card ≤ ({v₂, v₃} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({v₃} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le v₂ {v₃}]
      _ = 3 := by simp
  · refine illuminates_of_vertices isPolytope_pentagonH ?_
    intro x hx
    rw [isVertex_pentagonH_iff] at hx
    simp only [pentagonH_verts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨v₁, by simp, 1 / 4, by norm_num, (mem_intrinsicInterior_pentagonH_iff _).mpr ?_⟩
      simp [pH_A, v₁]; norm_num
    · refine ⟨v₁, by simp, 1 / 4, by norm_num, (mem_intrinsicInterior_pentagonH_iff _).mpr ?_⟩
      simp [pH_B, v₁]; norm_num
    · refine ⟨v₂, by simp, 1 / 4, by norm_num, (mem_intrinsicInterior_pentagonH_iff _).mpr ?_⟩
      simp [pH_C, v₂]; norm_num
    · refine ⟨v₂, by simp, 1 / 4, by norm_num, (mem_intrinsicInterior_pentagonH_iff _).mpr ?_⟩
      simp [pH_D, v₂]; norm_num
    · refine ⟨v₃, by simp, 1 / 4, by norm_num, (mem_intrinsicInterior_pentagonH_iff _).mpr ?_⟩
      simp [pH_E, v₃]; norm_num

/-! ### Part 2: Concrete Geometry and Symmetric Chains for `diagCubeQuotient k` -/

private lemma mem_diagCubeQuotient_iff {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    (diagLine k).mkQ x ∈ diagCubeQuotient k ↔ ∀ i j : Fin k, x i - x j ≤ 1 := by
  constructor
  · rintro ⟨y, hy, hEq⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      diagLine, Submodule.mem_span_singleton] at hEq
    rcases hEq with ⟨c, hc⟩
    intro i j
    have hi := congrFun hc i; have hj := congrFun hc j
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi hj
    linarith [(hy i).1, (hy i).2, (hy j).1, (hy j).2]
  · intro hdiff
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ x hne
    refine ⟨fun i => x i - x j₀, fun i => ⟨sub_nonneg.mpr (hj₀_min i (Finset.mem_univ i)), hdiff i j₀⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      diagLine, Submodule.mem_span_singleton]
    refine ⟨-x j₀, ?_⟩
    ext i; simp

private lemma vg_exists_pos_add_smul_int {K : Set E} (_hbody : IsConvexBody K) {z v : E}
    (_hzK : z ∈ K) (hz : z ∈ intrinsicInterior ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    ∃ s : ℝ, 0 < s ∧ z + s • v ∈ intrinsicInterior ℝ K := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv
  exact ⟨δ / 2, half_pos hδ, hmem (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)⟩

private lemma unitCube_eq_convexHull_corners (d : ℕ) :
    unitCube d = convexHull ℝ ((Finset.univ.image (cornerVec (d := d)) : Finset _) : Set _) := by
  classical
  induction d with
  | zero =>
    ext x
    have hrange : ((Finset.univ.image (cornerVec (d := 0)) : Finset _) : Set _) = {x} := by
      ext y; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩⟩
    rw [hrange, convexHull_singleton]
    exact ⟨fun _ => rfl, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    apply Set.Subset.antisymm
    · intro x hx
      let x0 : Fin (n + 1) → ℝ := Fin.cases 0 (fun i => x i.succ)
      let x1 : Fin (n + 1) → ℝ := Fin.cases 1 (fun i => x i.succ)
      have hx_comb : x = (1 - x 0) • x0 + x 0 • x1 := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [x0, x1] <;> ring
      have hlift : ∀ (c : Bool), (Fin.cases (if c then (1 : ℝ) else 0) (fun i => x i.succ) : Fin (n + 1) → ℝ) ∈
          convexHull ℝ ((Finset.univ.image (cornerVec (d := n + 1)) : Finset _) : Set _) := fun c => by
        let emb : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
          { toFun := fun y => Fin.cases (if c then (1 : ℝ) else 0) y
            linear :=
              { toFun := fun y => Fin.cases 0 y
                map_add' := fun u v => by ext i; refine Fin.cases (by simp) (fun _ => rfl) i
                map_smul' := fun r u => by ext i; refine Fin.cases (by simp) (fun _ => rfl) i }
            map_vadd' := fun u v => by ext i; refine Fin.cases (by simp) (fun _ => rfl) i }
        have htail : (fun i : Fin n => x i.succ) ∈ unitCube n := fun i => hx i.succ
        rw [ih] at htail
        have himg : emb (fun i : Fin n => x i.succ) ∈ convexHull ℝ (emb '' ((Finset.univ.image (cornerVec (d := n)) : Finset _) : Set _)) := by
          rw [← AffineMap.image_convexHull]; exact ⟨_, htail, rfl⟩
        refine convexHull_mono (fun y hy => ?_) himg
        rcases hy with ⟨_, hmem, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨b, _, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Fin.cases c b, Finset.mem_univ _, ?_⟩)
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      have hx0 : x0 ∈ convexHull ℝ ((Finset.univ.image (cornerVec (d := n + 1)) : Finset _) : Set _) := by
        simpa [x0] using hlift false
      have hx1 : x1 ∈ convexHull ℝ ((Finset.univ.image (cornerVec (d := n + 1)) : Finset _) : Set _) := by
        simpa [x1] using hlift true
      rw [hx_comb]
      exact convex_convexHull ℝ _ hx0 hx1 (sub_nonneg.mpr (hx 0).2) (hx 0).1 (by ring)
    · refine convexHull_min (fun y hy => ?_) (isConvexBody_unitCube (n + 1)).1
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact cornerVec_mem_unitCube b

private lemma isPolytope_diagCubeQuotient (k : ℕ) : IsPolytope (diagCubeQuotient k) :=
  isPolytope_image_of_affineMap ⟨_, unitCube_eq_convexHull_corners k⟩ (diagLine k).mkQ.toAffineMap

private lemma affineDim_diagCubeQuotient {k : ℕ} (hk : 1 ≤ k) :
    affineDim (diagCubeQuotient k) = k - 1 := by
  let e := (diagCubeQuotientEquiv k hk).symm
  have himg := diagCubeQuotientEquiv_symm_image k hk
  have hsub : unitCube (k - 1) ⊆ e '' diagCubeQuotient k := by
    rw [himg]; intro w hw
    exact ⟨w, 0, hw, ⟨le_rfl, zero_le_one⟩, by ext p; simp⟩
  have htop : vectorSpan ℝ (e '' diagCubeQuotient k) = ⊤ :=
    eq_top_iff.mpr (by rw [← vectorSpan_unitCube (k - 1)]; exact vectorSpan_mono ℝ hsub)
  have h1 := affineDim_image_of_injOn (K := diagCubeQuotient k) e.toAffineMap (fun _ _ _ _ h => e.injective h)
  change affineDim (e '' diagCubeQuotient k) = affineDim (diagCubeQuotient k) at h1
  rw [← h1, affineDim, htop]; simp

private lemma mem_intrinsicInterior_diagCubeQuotient_iff {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    (diagLine k).mkQ x ∈ intrinsicInterior ℝ (diagCubeQuotient k) ↔
      ∀ i j : Fin k, x i - x j < 1 := by
  let e := (diagCubeQuotientEquiv k hk).symm
  have hne : (e '' diagCubeQuotient k).Nonempty :=
    ⟨0, 0, ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩, map_zero _⟩
  have hdim : affineDim (e '' diagCubeQuotient k) = k - 1 := by
    have h1 := affineDim_image_of_injOn (K := diagCubeQuotient k) e.toAffineMap (fun _ _ _ _ h => e.injective h)
    change affineDim (e '' diagCubeQuotient k) = affineDim (diagCubeQuotient k) at h1
    rw [h1, affineDim_diagCubeQuotient hk]
  have hiff_int : (diagLine k).mkQ x ∈ intrinsicInterior ℝ (diagCubeQuotient k) ↔
      e ((diagLine k).mkQ x) ∈ interior (e '' diagCubeQuotient k) := by
    have h2 := intrinsicInterior_image_of_injOn (K := diagCubeQuotient k) e.toAffineMap (fun _ _ _ _ h => e.injective h)
    change intrinsicInterior ℝ (e '' diagCubeQuotient k) = e '' intrinsicInterior ℝ (diagCubeQuotient k) at h2
    rw [← intrinsicInterior_eq_interior_of_affineDim_eq hne (by simpa using hdim), h2]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨z, hz, hEq⟩; rwa [← e.injective hEq]
  rw [hiff_int]
  have he_mem_iff : ∀ w : Fin (k - 1) → ℝ, w ∈ e '' diagCubeQuotient k ↔
      (∀ p : Fin (k - 1), w p ≤ 1 ∧ -1 ≤ w p) ∧ ∀ p q : Fin (k - 1), w p - w q ≤ 1 := by
    intro w
    have h1 : w ∈ e '' diagCubeQuotient k ↔ (diagCubeQuotientEquiv k hk) w ∈ diagCubeQuotient k := by
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa [e] using hz
      · intro h; exact ⟨_, h, by simp [e]⟩
    rw [h1]
    change (diagLine k).mkQ (fun q : Fin k => if h : q.val < k - 1 then w ⟨q.val, h⟩ else 0) ∈ diagCubeQuotient k ↔ _
    rw [mem_diagCubeQuotient_iff hk]
    constructor
    · intro h
      refine ⟨fun p => ⟨?_, ?_⟩, fun p q => ?_⟩
      · have := h ⟨p.val, by omega⟩ ⟨k - 1, by omega⟩; simpa [p.isLt] using this
      · have := h ⟨k - 1, by omega⟩ ⟨p.val, by omega⟩; simp [p.isLt] at this; linarith
      · have := h ⟨p.val, by omega⟩ ⟨q.val, by omega⟩; simpa [p.isLt, q.isLt] using this
    · rintro ⟨h1, h2⟩ i j
      by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
      · simp only [hi, hj, ↓reduceDIte]; exact h2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · simp only [hi, hj, ↓reduceDIte, sub_zero]; exact (h1 ⟨i.val, hi⟩).1
      · simp only [hi, hj, ↓reduceDIte, zero_sub]; linarith [(h1 ⟨j.val, hj⟩).2]
      · simp only [hi, hj, ↓reduceDIte, sub_self]; norm_num
  let U : Set (Fin (k - 1) → ℝ) :=
    {w | (∀ p : Fin (k - 1), w p < 1 ∧ -1 < w p) ∧ ∀ p q : Fin (k - 1), w p - w q < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {w : Fin (k - 1) → ℝ | ∀ p : Fin (k - 1), w p < 1 ∧ -1 < w p} := by
      have : {w : Fin (k - 1) → ℝ | ∀ p : Fin (k - 1), w p < 1 ∧ -1 < w p} =
          ⋂ p : Fin (k - 1), ({w | w p < 1} ∩ {w | -1 < w p}) := by ext w; simp
      rw [this]
      exact isOpen_iInter_of_finite fun p =>
        (isOpen_lt (continuous_apply p) continuous_const).inter (isOpen_lt continuous_const (continuous_apply p))
    have h2 : IsOpen {w : Fin (k - 1) → ℝ | ∀ p q : Fin (k - 1), w p - w q < 1} := by
      have : {w : Fin (k - 1) → ℝ | ∀ p q : Fin (k - 1), w p - w q < 1} =
          ⋂ p : Fin (k - 1), ⋂ q : Fin (k - 1), {w | w p - w q < 1} := by ext w; simp
      rw [this]
      exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q =>
        isOpen_lt ((continuous_apply p).sub (continuous_apply q)) continuous_const
    exact h1.inter h2
  have hU_sub : U ⊆ e '' diagCubeQuotient k := fun w hw =>
    (he_mem_iff w).mpr ⟨fun p => ⟨le_of_lt (hw.1 p).1, le_of_lt (hw.1 p).2⟩, fun p q => le_of_lt (hw.2 p q)⟩
  have he_eval : ∀ p : Fin (k - 1), e ((diagLine k).mkQ x) p = x ⟨p.val, by omega⟩ - x ⟨k - 1, by omega⟩ :=
    fun _ => rfl
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hx
    have hmem : ∀ v : Fin (k - 1) → ℝ, (∀ p, |v p| < r) → e ((diagLine k).mkQ x) + v ∈ e '' diagCubeQuotient k :=
      fun v hv => interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr]
        exact hv))
    intro i j
    by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
    · by_cases hij : i = j
      · subst hij; simp
      · let v : Fin (k - 1) → ℝ := Pi.single ⟨i.val, hi⟩ (r / 2)
        have hv : ∀ p, |v p| < r := fun p => by
          simp only [v, Pi.single_apply]; split_ifs <;> [rw [abs_of_pos (half_pos hr)]; simp] <;> linarith
        have h := ((he_mem_iff _).mp (hmem v hv)).2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        have hne_ij : (⟨j.val, hj⟩ : Fin (k - 1)) ≠ ⟨i.val, hi⟩ := fun hEq =>
          hij (Fin.ext (congrArg Fin.val hEq).symm)
        simp only [Pi.add_apply, v, Pi.single_eq_same, Pi.single_eq_of_ne hne_ij, add_zero, he_eval] at h
        have hi_eq : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
        have hj_eq : (⟨j.val, by omega⟩ : Fin k) = j := Fin.ext rfl
        rw [hi_eq, hj_eq] at h; linarith
    · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by change j.val = k - 1; have := j.isLt; omega)
      rw [hj_eq]
      let v : Fin (k - 1) → ℝ := Pi.single ⟨i.val, hi⟩ (r / 2)
      have hv : ∀ p, |v p| < r := fun p => by
        simp only [v, Pi.single_apply]; split_ifs <;> [rw [abs_of_pos (half_pos hr)]; simp] <;> linarith
      have h := (((he_mem_iff _).mp (hmem v hv)).1 ⟨i.val, hi⟩).1
      simp only [Pi.add_apply, v, Pi.single_eq_same, he_eval] at h
      have hi_eq : (⟨i.val, by omega⟩ : Fin k) = i := Fin.ext rfl
      rw [hi_eq] at h; linarith
    · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by change i.val = k - 1; have := i.isLt; omega)
      rw [hi_eq]
      let v : Fin (k - 1) → ℝ := Pi.single ⟨j.val, hj⟩ (-r / 2)
      have hv : ∀ p, |v p| < r := fun p => by
        simp only [v, Pi.single_apply]; split_ifs
        · rw [abs_div, abs_neg, abs_of_pos hr]; norm_num; linarith
        · simp; linarith
      have h := (((he_mem_iff _).mp (hmem v hv)).1 ⟨j.val, hj⟩).2
      simp only [Pi.add_apply, v, Pi.single_eq_same, he_eval] at h
      have hj_eq : (⟨j.val, by omega⟩ : Fin k) = j := Fin.ext rfl
      rw [hj_eq] at h; linarith
    · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by change i.val = k - 1; have := i.isLt; omega)
      have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by change j.val = k - 1; have := j.isLt; omega)
      rw [hi_eq, hj_eq]; simp
  · intro hlt
    refine interior_maximal hU_sub hU_open ⟨fun p => ⟨?_, ?_⟩, fun p q => ?_⟩
    · rw [he_eval]; exact hlt ⟨p.val, by omega⟩ ⟨k - 1, by omega⟩
    · rw [he_eval]; linarith [hlt ⟨k - 1, by omega⟩ ⟨p.val, by omega⟩]
    · rw [he_eval, he_eval]; linarith [hlt ⟨p.val, by omega⟩ ⟨q.val, by omega⟩]

/-- Indicator vector of a subset `J ⊆ Fin k`, projected to `diagCubeQuotientSpace k`. -/
private def diagVert {k : ℕ} (J : Finset (Fin k)) : diagCubeQuotientSpace k :=
  (diagLine k).mkQ (fun i => if i ∈ J then (1 : ℝ) else 0)

private lemma isVertex_diagCubeQuotient_iff {k : ℕ} (hk : 2 ≤ k) (z : diagCubeQuotientSpace k) :
    IsVertex (diagCubeQuotient k) z ↔
      ∃ J : Finset (Fin k), J.Nonempty ∧ J ≠ Finset.univ ∧ z = diagVert J := by
  classical
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro hz
    have hcube_hull := unitCube_eq_convexHull_corners k
    have hZ_hull : diagCubeQuotient k = convexHull ℝ (((Finset.univ.image (fun b : Fin k → Bool =>
        (diagLine k).mkQ (cornerVec b))) : Finset _) : Set _) := by
      simp only [diagCubeQuotient, hcube_hull, ← LinearMap.coe_toAffineMap, AffineMap.image_convexHull]
      congr 1; ext w; simp
    have hz_in := extremePoints_convexHull_subset (hZ_hull ▸ hz)
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz_in) with ⟨b, _, rfl⟩
    let J : Finset (Fin k) := Finset.univ.filter fun i => b i = true
    have hEq : (diagLine k).mkQ (cornerVec b) = diagVert J := by
      dsimp only [diagVert]; congr 1; ext i; simp only [cornerVec, J, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨J, ?_, ?_, hEq⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (diagLine k).mkQ (cornerVec b) = (diagLine k).mkQ 0 := by
        rw [hEq, hemp]; apply congrArg (diagLine k).mkQ; funext i; simp
      have hint : (diagLine k).mkQ (cornerVec b) ∈ intrinsicInterior ℝ (diagCubeQuotient k) := by
        rw [h0, mem_intrinsicInterior_diagCubeQuotient_iff hk1]; intro _ _; simp
      -- A vertex of a positive-dim polytope cannot lie in the intrinsic interior!
      have hne_z : ∃ w ∈ diagCubeQuotient k, w ≠ (diagLine k).mkQ 0 := by
        refine ⟨diagVert {⟨0, by omega⟩}, ⟨fun i => if i ∈ ({⟨0, by omega⟩} : Finset (Fin k)) then 1 else 0,
          fun i => by dsimp; split_ifs <;> exact ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
        intro hEq0
        rw [diagVert, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          diagLine, Submodule.mem_span_singleton] at hEq0
        rcases hEq0 with ⟨c, hc⟩
        have h0' := congrFun hc ⟨0, by omega⟩
        have h1' := congrFun hc ⟨1, by omega⟩
        have hne10 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne10] at h0' h1'
        linarith
      rcases hne_z with ⟨w, hw, hne⟩
      have hopen := (mem_intrinsicInterior_diagCubeQuotient_iff hk1 0).mpr (fun _ _ => by simp)
      -- Use opposite point -w ∈ diagCubeQuotient k!
      have hneg_w : -w ∈ diagCubeQuotient k := by
        rcases hw with ⟨x, hx, rfl⟩
        refine ⟨fun i => 1 - x i, fun i => ⟨sub_nonneg.mpr (hx i).2, by linarith [(hx i).1]⟩, ?_⟩
        rw [← map_neg, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          diagLine, Submodule.mem_span_singleton]
        refine ⟨1, ?_⟩; ext i; simp
      have hseg : (diagLine k).mkQ 0 ∈ openSegment ℝ w (-w) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [map_zero]; module⟩
      rw [h0] at hz
      have hweq := hz.2 hw hneg_w hseg
      exact hne hweq
    · intro huniv
      have h0 : (diagLine k).mkQ (cornerVec b) = (diagLine k).mkQ 0 := by
        rw [hEq, huniv, diagVert, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          diagLine, Submodule.mem_span_singleton]
        exact ⟨1, by ext i; simp⟩
      have hne_z : ∃ w ∈ diagCubeQuotient k, w ≠ (diagLine k).mkQ 0 := by
        refine ⟨diagVert {⟨0, by omega⟩}, ⟨fun i => if i ∈ ({⟨0, by omega⟩} : Finset (Fin k)) then 1 else 0,
          fun i => by dsimp; split_ifs <;> exact ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
        intro hEq0
        rw [diagVert, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          diagLine, Submodule.mem_span_singleton] at hEq0
        rcases hEq0 with ⟨c, hc⟩
        have h0' := congrFun hc ⟨0, by omega⟩
        have h1' := congrFun hc ⟨1, by omega⟩
        have hne10 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne10] at h0' h1'
        linarith
      rcases hne_z with ⟨w, hw, hne⟩
      have hneg_w : -w ∈ diagCubeQuotient k := by
        rcases hw with ⟨x, hx, rfl⟩
        refine ⟨fun i => 1 - x i, fun i => ⟨sub_nonneg.mpr (hx i).2, by linarith [(hx i).1]⟩, ?_⟩
        rw [← map_neg, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          diagLine, Submodule.mem_span_singleton]
        refine ⟨1, ?_⟩; ext i; simp
      have hseg : (diagLine k).mkQ 0 ∈ openSegment ℝ w (-w) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [map_zero]; module⟩
      rw [h0] at hz
      exact hne (hz.2 hw hneg_w hseg)
  · rintro ⟨J, hJne, hJproper, rfl⟩
    let Jc : Finset (Fin k) := Finset.univ \ J
    have hJc_ne : Jc.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hJproper; ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hnot; have : i ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    let ξ₀ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ∑ i ∈ J, ∑ j ∈ Jc, (x i - x j)
        map_add' := fun x y => by simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    have hξ₀_ker : diagLine k ≤ LinearMap.ker ξ₀ := by
      intro x hx
      rw [diagLine, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [LinearMap.mem_ker]; change ∑ i ∈ J, ∑ j ∈ Jc, ((c • (fun _ => (1 : ℝ))) i - (c • (fun _ => (1 : ℝ))) j) = 0; simp
    let ξ : diagCubeQuotientSpace k →ₗ[ℝ] ℝ := (diagLine k).liftQ ξ₀ hξ₀_ker
    have hξ_bound : ∀ w ∈ diagCubeQuotient k,
        ξ w ≤ (J.card : ℝ) * (Jc.card : ℝ) ∧
        (ξ w = (J.card : ℝ) * (Jc.card : ℝ) → w = diagVert J) := by
      intro w hw
      refine Submodule.Quotient.induction_on _ w (fun x hx => ?_) hw
      have hdiff := (mem_diagCubeQuotient_iff hk1 x).mp hx
      have hle : ξ ((diagLine k).mkQ x) ≤ (J.card : ℝ) * (Jc.card : ℝ) := by
        change ∑ i ∈ J, ∑ j ∈ Jc, (x i - x j) ≤ (J.card : ℝ) * (Jc.card : ℝ)
        calc ∑ i ∈ J, ∑ j ∈ Jc, (x i - x j)
            ≤ ∑ _i ∈ J, ∑ _j ∈ Jc, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdiff i j
          _ = (J.card : ℝ) * (Jc.card : ℝ) := by simp
      refine ⟨hle, fun hEq => ?_⟩
      change ∑ i ∈ J, ∑ j ∈ Jc, (x i - x j) = (J.card : ℝ) * (Jc.card : ℝ) at hEq
      have hsum1 : ∑ i ∈ J, ∑ j ∈ Jc, (x i - x j) = ∑ _i ∈ J, ∑ _j ∈ Jc, (1 : ℝ) := by
        simpa using hEq
      have hrow := (Finset.sum_eq_sum_iff_of_le fun i _ =>
        Finset.sum_le_sum fun j _ => hdiff i j).mp hsum1
      have hall : ∀ i ∈ J, ∀ j ∈ Jc, x i - x j = 1 := fun i hi j hj =>
        (Finset.sum_eq_sum_iff_of_le fun j' _ => hdiff i j').mp (hrow i hi) j hj
      obtain ⟨j₀, hj₀⟩ := hJc_ne
      obtain ⟨i₀, hi₀⟩ := hJne
      rw [diagVert, Submodule.mkQ_apply, Submodule.Quotient.eq,
        diagLine, Submodule.mem_span_singleton]
      refine ⟨x j₀, ?_⟩
      ext m
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply]
      by_cases hm : m ∈ J
      · simp only [hm, ↓reduceIte]; linarith [hall m hm j₀ hj₀]
      · have hmJc : m ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩
        simp only [hm, ↓reduceIte, sub_zero]
        linarith [hall i₀ hi₀ m hmJc, hall i₀ hi₀ j₀ hj₀]
    have hdiag_mem : diagVert J ∈ diagCubeQuotient k :=
      ⟨fun i => if i ∈ J then 1 else 0, fun i => by by_cases h : i ∈ J <;> simp [h], rfl⟩
    have hdiag_val : ξ (diagVert J) = (J.card : ℝ) * (Jc.card : ℝ) := by
      change ∑ i ∈ J, ∑ j ∈ Jc, ((if i ∈ J then (1 : ℝ) else 0) - (if j ∈ J then 1 else 0)) = _
      have h1 : ∀ i ∈ J, ∀ j ∈ Jc, ((if i ∈ J then (1 : ℝ) else 0) - (if j ∈ J then 1 else 0)) = 1 :=
        fun i hi j hj => by simp [hi, (Finset.mem_sdiff.mp hj).2]
      calc ∑ i ∈ J, ∑ j ∈ Jc, _ = ∑ _i ∈ J, ∑ _j ∈ Jc, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj
        _ = (J.card : ℝ) * (Jc.card : ℝ) := by simp
    refine ⟨hdiag_mem, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have h1 := (hξ_bound y₁ hy₁).1
    have h2 := (hξ_bound y₂ hy₂).1
    have hEq : r₁ * ξ y₁ + r₂ * ξ y₂ = (J.card : ℝ) * (Jc.card : ℝ) := by
      have := congrArg ξ hcomb
      simpa [map_add, map_smul, smul_eq_mul, hdiag_val] using this
    have hdiff : r₁ * ((J.card : ℝ) * (Jc.card : ℝ) - ξ y₁) +
        r₂ * ((J.card : ℝ) * (Jc.card : ℝ) - ξ y₂) = 0 := by
      have : r₁ * ((J.card : ℝ) * (Jc.card : ℝ)) + r₂ * ((J.card : ℝ) * (Jc.card : ℝ)) =
          (J.card : ℝ) * (Jc.card : ℝ) := by rw [← add_mul, hr12, one_mul]
      linarith
    have hnn1 : 0 ≤ r₁ * ((J.card : ℝ) * (Jc.card : ℝ) - ξ y₁) := mul_nonneg (le_of_lt hr₁) (sub_nonneg.mpr h1)
    have hnn2 : 0 ≤ r₂ * ((J.card : ℝ) * (Jc.card : ℝ) - ξ y₂) := mul_nonneg (le_of_lt hr₂) (sub_nonneg.mpr h2)
    have hmul0 : r₁ * ((J.card : ℝ) * (Jc.card : ℝ) - ξ y₁) = 0 := by linarith
    have hsub0 : (J.card : ℝ) * (Jc.card : ℝ) - ξ y₁ = 0 := (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hr₁)
    exact (hξ_bound y₁ hy₁).2 (by linarith)

private lemma isThreeLevel_diagCubeQuotient {k : ℕ} (hk : 2 ≤ k) :
    IsThreeLevel (diagCubeQuotient k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  intro F hF φ hφnn hF_eq
  -- Pick a point z₀ ∈ intrinsicInterior F ⊆ ∂Z_k; some x_i - x_j = 1 holds on z₀ hence on F!
  have hF_poly : IsPolytope F := hF.isPolytope (isPolytope_diagCubeQuotient k)
  have hF_body : IsConvexBody F := hF_poly.isConvexBody hF.2.1
  obtain ⟨z₀, hz₀_int⟩ := hF_body.intrinsicInterior_nonempty
  have hz₀F : z₀ ∈ F := intrinsicInterior_subset hz₀_int
  have hz₀_not_int : z₀ ∉ intrinsicInterior ℝ (diagCubeQuotient k) := by
    intro hint
    have hF_eq_Z : F = diagCubeQuotient k := by
      apply Set.Subset.antisymm hF.1
      intro w hw
      by_contra hwF
      have hφw : 0 < φ w := lt_of_le_of_ne (hφnn w hw) (fun h0 => hwF (hF_eq ▸ ⟨hw, h0.symm⟩))
      -- Line through z₀ in direction z₀ - w stays in Z_k for small s > 0 since z₀ ∈ relint Z_k!
      have hdir : z₀ - w ∈ vectorSpan ℝ (diagCubeQuotient k) := vsub_mem_vectorSpan ℝ (hF.1 hz₀F) hw
      obtain ⟨s, hs_pos, hmem⟩ := vg_exists_pos_add_smul_int
        ((isPolytope_diagCubeQuotient k).isConvexBody ⟨z₀, hF.1 hz₀F⟩) (hF.1 hz₀F) hint hdir
      -- Wait: let's check φ (z₀ + s • (z₀ - w)) < 0!
      have hφ_neg : φ (z₀ + s • (z₀ - w)) < 0 := by
        have hφ0 : φ z₀ = 0 := (hF_eq ▸ hz₀F).2
        have hlin : φ (z₀ + s • (z₀ - w)) = φ z₀ + s * (φ z₀ - φ w) := by
          have h1 := φ.map_vadd z₀ (s • (z₀ - w))
          simp only [vadd_eq_add] at h1
          rw [add_comm z₀ (s • (z₀ - w)), h1, map_smul, smul_eq_mul]
          have h2 := φ.linearMap_vsub z₀ w
          simp only [vsub_eq_sub] at h2
          rw [h2]; ring
        rw [hlin, hφ0]; nlinarith
      linarith [hφnn _ (intrinsicInterior_subset hmem)]
    exact hF.2.2.1 hF_eq_Z
  -- Represent z₀ = mkQ x₀
  obtain ⟨x₀, rfl⟩ := (diagLine k).mkQ_surjective z₀
  have hnot_all : ¬ ∀ i j : Fin k, x₀ i - x₀ j < 1 := fun h =>
    hz₀_not_int ((mem_intrinsicInterior_diagCubeQuotient_iff hk1 x₀).mpr h)
  push Not at hnot_all
  rcases hnot_all with ⟨i₀, j₀, hij_ge⟩
  have hij_le : x₀ i₀ - x₀ j₀ ≤ 1 := (mem_diagCubeQuotient_iff hk1 x₀).mp (hF.1 hz₀F) i₀ j₀
  have hij_eq : x₀ i₀ - x₀ j₀ = 1 := le_antisymm hij_le hij_ge
  -- Define ψ : diagCubeQuotientSpace k →ᵃ[ℝ] ℝ sending [x] ↦ 1 - (x i₀ - x j₀) ≥ 0 on Z_k
  let ψ_lin₀ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j₀ - x i₀, map_add' := fun x y => by simp; ring, map_smul' := fun r x => by simp; ring }
  have hψ_ker : diagLine k ≤ LinearMap.ker ψ_lin₀ := by
    intro x hx; rw [diagLine, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩; rw [LinearMap.mem_ker]; change c * 1 - c * 1 = 0; ring
  let ψ_lin : diagCubeQuotientSpace k →ₗ[ℝ] ℝ := (diagLine k).liftQ ψ_lin₀ hψ_ker
  let ψ : diagCubeQuotientSpace k →ᵃ[ℝ] ℝ := ψ_lin.toAffineMap + AffineMap.const ℝ _ (1 : ℝ)
  have hψ_eval : ∀ x : Fin k → ℝ, ψ ((diagLine k).mkQ x) = 1 - (x i₀ - x j₀) := fun x => by
    change (x j₀ - x i₀) + 1 = 1 - (x i₀ - x j₀); ring
  have hψ_nn : ∀ z ∈ diagCubeQuotient k, 0 ≤ ψ z := fun z hz => by
    obtain ⟨x, rfl⟩ := (diagLine k).mkQ_surjective z
    rw [hψ_eval]; linarith [(mem_diagCubeQuotient_iff hk1 x).mp hz i₀ j₀]
  have hψ_zero_F : ∀ z ∈ F, ψ z = 0 := by
    intro z hz
    have hψ0 : ψ ((diagLine k).mkQ x₀) = 0 := by rw [hψ_eval, hij_eq, sub_self]
    by_contra hne
    have hpos : 0 < ψ z := lt_of_le_of_ne (hψ_nn z (hF.1 hz)) (Ne.symm hne)
    have hdir : (diagLine k).mkQ x₀ - z ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hz₀F hz
    obtain ⟨s, hs_pos, hmem⟩ := vg_exists_pos_add_smul_int
      hF_body hz₀F hz₀_int hdir
    have hneg : ψ ((diagLine k).mkQ x₀ + s • ((diagLine k).mkQ x₀ - z)) < 0 := by
      have hlin : ψ ((diagLine k).mkQ x₀ + s • ((diagLine k).mkQ x₀ - z)) =
          ψ ((diagLine k).mkQ x₀) + s * (ψ ((diagLine k).mkQ x₀) - ψ z) := by
        have h1 := ψ.map_vadd ((diagLine k).mkQ x₀) (s • ((diagLine k).mkQ x₀ - z))
        simp only [vadd_eq_add] at h1
        rw [add_comm ((diagLine k).mkQ x₀) (s • ((diagLine k).mkQ x₀ - z)), h1, map_smul, smul_eq_mul]
        have h2 := ψ.linearMap_vsub ((diagLine k).mkQ x₀) z
        simp only [vsub_eq_sub] at h2
        rw [h2]; ring
      rw [hlin, hψ0]; nlinarith
    linarith [hψ_nn _ (hF.1 (intrinsicInterior_subset hmem))]
  -- Since vectorSpan F has codimension 1 in vectorSpan Z_k and both φ.linear, ψ.linear vanish on vectorSpan F,
  -- φ = c • ψ on Z_k!
  have hφ_ker : ∀ v ∈ vectorSpan ℝ F, φ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) fun z hz => (hF_eq ▸ hz).2
  have hψ_kerF : ∀ v ∈ vectorSpan ℝ F, ψ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) hψ_zero_F
  have hψ_lin_ne : ∃ v ∈ vectorSpan ℝ (diagCubeQuotient k), ψ.linear v ≠ 0 := by
    have h0_mem : (0 : diagCubeQuotientSpace k) ∈ diagCubeQuotient k :=
      ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩
    refine ⟨0 - (diagLine k).mkQ x₀, vsub_mem_vectorSpan ℝ h0_mem (hF.1 hz₀F), fun h1 => ?_⟩
    have h2 := ψ.linearMap_vsub 0 ((diagLine k).mkQ x₀)
    simp only [vsub_eq_sub] at h2
    have hψ0 : ψ ((diagLine k).mkQ x₀) = 0 := hψ_zero_F _ hz₀F
    have hψ_zero : ψ 0 = 1 := by change ψ ((diagLine k).mkQ 0) = 1; rw [hψ_eval]; simp
    linarith
  obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hF.1) hF.2.2.2.2 hψ_kerF hφ_ker hψ_lin_ne
  have hφ_eq_cψ : ∀ z ∈ diagCubeQuotient k, φ z = c * ψ z := fun z hz => by
    have hsub : z - (diagLine k).mkQ x₀ ∈ vectorSpan ℝ (diagCubeQuotient k) :=
      vsub_mem_vectorSpan ℝ hz (hF.1 hz₀F)
    have h1 := hc _ hsub
    have h2 := φ.linearMap_vsub z ((diagLine k).mkQ x₀)
    have h3 := ψ.linearMap_vsub z ((diagLine k).mkQ x₀)
    simp only [vsub_eq_sub] at h2 h3
    rw [h2, h3] at h1
    have hφ0 : φ ((diagLine k).mkQ x₀) = 0 := (hF_eq ▸ hz₀F).2
    have hψ0 : ψ ((diagLine k).mkQ x₀) = 0 := hψ_zero_F _ hz₀F
    rw [hφ0, hψ0, sub_zero, sub_zero] at h1; exact h1
  have himg_sub : φ '' {v | IsVertex (diagCubeQuotient k) v} ⊆ ({0, c, 2 * c} : Finset ℝ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hφ_eq_cψ v hv.1]
    rcases (isVertex_diagCubeQuotient_iff hk v).mp hv with ⟨J, _, _, rfl⟩
    rw [diagVert, hψ_eval]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hi : i₀ ∈ J <;> by_cases hj : j₀ ∈ J <;> simp [hi, hj]
    · right; right; ring
  calc (φ '' {v | IsVertex (diagCubeQuotient k) v}).ncard
      ≤ (({0, c, 2 * c} : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)
    _ = ({0, c, 2 * c} : Finset ℝ).card := Set.ncard_coe_finset _
    _ ≤ 3 := by
        calc ({0, c, 2 * c} : Finset ℝ).card ≤ ({c, 2 * c} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({2 * c} : Finset ℝ).card + 1 + 1 := by linarith [Finset.card_insert_le c {2 * c}]
          _ = 3 := by simp

private lemma isVertexGenerated_diagCubeQuotient {k : ℕ} (hk : 2 ≤ k) :
    IsVertexGenerated (diagCubeQuotient k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, isVertex_diagCubeQuotient_iff hk]
  constructor
  · rintro ⟨v, ⟨J, hJne, hJp, rfl⟩, x, hx, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x + diagVert J), ?_, by module⟩
    have hvZ : diagVert J ∈ diagCubeQuotient k :=
      ⟨fun i => if i ∈ J then 1 else 0, fun i => by by_cases h : i ∈ J <;> simp [h], rfl⟩
    have hconv := (isPolytope_diagCubeQuotient k).convex
    simpa [smul_add] using hconv hx hvZ (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨x, hx, rfl⟩
    -- Shift 2x so min and max are centered around 1, i.e., every entry is in [0, 2] and min ≤ 1 ≤ max
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ x hne
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ x hne
    let shift : ℝ := 1 - (x imin + x imax)
    let w : Fin k → ℝ := fun i => 2 * x i + shift
    have hw_bounds : ∀ i : Fin k, 0 ≤ w i ∧ w i ≤ 2 := fun i => by
      have h1 := himin i (Finset.mem_univ i)
      have h2 := himax i (Finset.mem_univ i)
      have h3 := hx imin; have h4 := hx imax
      dsimp only [w, shift]; exact ⟨by linarith [h3.1, h4.2], by linarith [h3.1, h4.2]⟩
    have hw_min_le1 : w imin ≤ 1 := by
      dsimp only [w, shift]; linarith [himin imax (Finset.mem_univ imax)]
    have hw_max_ge1 : 1 ≤ w imax := by
      dsimp only [w, shift]; linarith [himax imin (Finset.mem_univ imin)]
    let Jpos : Finset (Fin k) := Finset.univ.filter fun i => 1 < w i
    let J : Finset (Fin k) :=
      if Jpos.Nonempty then
        if Jpos = Finset.univ then Finset.univ.erase imin else Jpos
      else {imax}
    have hJne : J.Nonempty := by
      dsimp only [J]; split_ifs with h1 h2
      · have : (Finset.univ.erase imin : Finset (Fin k)).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.mp (by omega)
      · exact h1
      · exact Finset.singleton_nonempty imax
    have hJp : J ≠ Finset.univ := by
      dsimp only [J]; split_ifs with h1 h2
      · intro hEq; have hmem : imin ∈ Finset.univ.erase imin := hEq.symm ▸ Finset.mem_univ imin
        exact Finset.notMem_erase imin _ hmem
      · exact h2
      · intro hEq
        have : (({imax} : Finset (Fin k))).card = k := by rw [hEq, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_singleton] at this; omega
    have hw_sub_mem : ∀ i : Fin k, w i - (if i ∈ J then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      by_cases h1 : Jpos.Nonempty
      · by_cases h2 : Jpos = Finset.univ
        · exfalso
          have hmem : imin ∈ Jpos := h2.symm ▸ Finset.mem_univ imin
          linarith [(Finset.mem_filter.mp hmem).2]
        · have hJeq : J = Jpos := by simp [J, h1, h2]
          rw [hJeq]
          by_cases hi : i ∈ Jpos
          · have hgt : 1 < w i := (Finset.mem_filter.mp hi).2
            simp only [hi, ↓reduceIte]; exact ⟨by linarith, by linarith [(hw_bounds i).2]⟩
          · have hle : w i ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
            simp only [hi, ↓reduceIte, sub_zero]; exact ⟨(hw_bounds i).1, hle⟩
      · have hJeq : J = {imax} := by simp [J, h1]
        rw [hJeq]
        have hall_le1 : ∀ m : Fin k, w m ≤ 1 := fun m => by
          by_contra hgt; push Not at hgt
          exact h1 ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩⟩
        by_cases hi : i = imax
        · rw [hi]
          have heq1 : w imax = 1 := le_antisymm (hall_le1 imax) hw_max_ge1
          simp [heq1]
        · simp only [Finset.mem_singleton, hi, ↓reduceIte, sub_zero]
          exact ⟨(hw_bounds i).1, hall_le1 i⟩
    refine ⟨diagVert J, ⟨J, hJne, hJp, rfl⟩,
      (diagLine k).mkQ (fun i => w i - (if i ∈ J then (1 : ℝ) else 0)),
      ⟨fun i => w i - (if i ∈ J then (1 : ℝ) else 0), hw_sub_mem, rfl⟩, ?_⟩
    rw [diagVert, ← map_add, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, diagLine, Submodule.mem_span_singleton]
    refine ⟨shift, ?_⟩
    ext i; simp [w]

/-- Symmetric chain decomposition of the Boolean lattice `Finset (Fin k)`
(de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk). -/
private lemma exists_symmetric_chain_decomp (k : ℕ) :
    ∃ chains : List (List (Finset (Fin k))),
      chains.length = Nat.choose k (k / 2) ∧
      (∀ C ∈ chains, C ≠ [] ∧ C.Pairwise (· ⊂ ·)) ∧
      (∀ J : Finset (Fin k), ∃ C ∈ chains, J ∈ C) := by
  classical
  -- Stronger inductive invariant: every chain is nonempty, saturated (step size 1),
  -- symmetric (`head.card + last.card = k`), and every `J : Finset (Fin k)` lies in a UNIQUE chain!
  suffices ∀ n : ℕ, ∃ chains : List (List (Finset (Fin n))),
      (∀ C ∈ chains, ∃ (hne : C ≠ []),
        C.Pairwise (· ⊂ ·) ∧
        (∀ (p : ℕ) (hp : p + 1 < C.length), (C[p + 1]'hp).card = (C[p]'(by omega)).card + 1) ∧
        (C.head hne).card + (C.getLast hne).card = n) ∧
      (∀ J : Finset (Fin n), (chains.filter (fun C => J ∈ C)).length = 1) by
    obtain ⟨chains, hprops, huniq⟩ := this k
    -- Count chains via bijection with middle layer `{J : Finset (Fin k) | J.card = k / 2}`!
    have hmid_mem : ∀ C ∈ chains, ∃! J : Finset (Fin k), J ∈ C ∧ J.card = k / 2 := by
      intro C hC
      rcases hprops C hC with ⟨hne, hpair, hstep, hsym⟩
      have hcard_eq : ∀ (p : ℕ) (hp : p < C.length),
          (C[p]'hp).card = (C.head hne).card + p := by
        intro p
        induction p with
        | zero => intro hp; simp [List.head_eq_getElem]
        | succ p ih => intro hp; rw [hstep p hp, ih (by omega)]; omega
      have hlast_eq : (C.getLast hne).card = (C.head hne).card + (C.length - 1) := by
        rw [List.getLast_eq_getElem]; exact hcard_eq (C.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
      have hhead_le : (C.head hne).card ≤ k / 2 := by omega
      have hlast_ge : k / 2 ≤ (C.getLast hne).card := by omega
      let p₀ : ℕ := k / 2 - (C.head hne).card
      have hp₀ : p₀ < C.length := by have := List.length_pos_of_ne_nil hne; omega
      refine ⟨C[p₀]'hp₀, ⟨List.getElem_mem hp₀, by rw [hcard_eq p₀ hp₀]; omega⟩, ?_⟩
      rintro J ⟨hJC, hJcard⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hJC
      have hqp : q = p₀ := by have := hcard_eq q hq; omega
      subst hqp; rfl
    -- Map each chain to its unique middle-layer set, prove bijection with `{J | J.card = k / 2}`
    let mid : Finset (Finset (Fin k)) := Finset.univ.filter fun J => J.card = k / 2
    have hmid_card : mid.card = Nat.choose k (k / 2) := by
      have := Finset.card_powersetCard (k / 2) (Finset.univ : Finset (Fin k))
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [← this]; congr 1; ext J; simp [mid, Finset.mem_powersetCard]
    have hlen_eq : chains.length = mid.card := by
      -- Every element of `chains` is distinct (since nonempty and disjoint via huniq)
      have hnd : chains.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i₁ i₂ hEq
        by_contra hne
        have hC := hprops (chains.get i₁) (List.get_mem chains i₁)
        rcases hC with ⟨hneC, _⟩
        let J := (chains.get i₁).head hneC
        have hJ_in : J ∈ chains.get i₁ := List.head_mem hneC
        have hlen1 := huniq J
        -- Both i₁ and i₂ appear in chains.filter (J ∈ ·), contradicting length = 1!
        have hcount : 2 ≤ (chains.filter (fun C => J ∈ C)).length := by
          have hfilter_len : ∀ (L : List (List (Finset (Fin k)))) (p : List (Finset (Fin k)) → Bool)
              (a b : Fin L.length), a ≠ b → p (L.get a) = true → p (L.get b) = true →
              2 ≤ (L.filter p).length := by
            intro L
            induction L with
            | nil => intro _ a; exact Fin.elim0 a
            | cons hd tl ih =>
              intro p a b hab ha hb
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact absurd rfl hab
                | succ b' =>
                  have ha' : p hd = true := ha
                  have hb' : p (tl.get b') = true := hb
                  simp only [List.filter_cons, ha', ↓reduceIte, List.length_cons]
                  have h1 : 1 ≤ (tl.filter p).length :=
                    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem tl b', hb'⟩)
                  omega
              | succ a' =>
                cases b using Fin.cases with
                | zero =>
                  have hb' : p hd = true := hb
                  have ha' : p (tl.get a') = true := ha
                  simp only [List.filter_cons, hb', ↓reduceIte, List.length_cons]
                  have h1 : 1 ≤ (tl.filter p).length :=
                    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem tl a', ha'⟩)
                  omega
                | succ b' =>
                  have hab' : a' ≠ b' := fun h => hab (by rw [h])
                  have hrec := ih p a' b' hab' ha hb
                  simp only [List.filter_cons]
                  split_ifs <;> simp <;> omega
          exact hfilter_len chains (fun C => decide (J ∈ C)) i₁ i₂ hne
            (by simpa using hJ_in) (by rw [← hEq]; simpa using hJ_in)
        omega
      let f : Fin chains.length → {J : Finset (Fin k) // J ∈ mid} := fun i =>
        let h := hmid_mem (chains.get i) (List.get_mem chains i)
        ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.1.2⟩⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · intro i₁ i₂ hEq
          have hJ_eq : (f i₁).val = (f i₂).val := congrArg Subtype.val hEq
          let J := (f i₁).val
          have h1 : J ∈ chains.get i₁ := (hmid_mem _ (List.get_mem chains i₁)).choose_spec.1.1
          have h2 : J ∈ chains.get i₂ := by rw [show J = (f i₂).val from hJ_eq]; exact (hmid_mem _ (List.get_mem chains i₂)).choose_spec.1.1
          by_contra hne
          have hlen1 := huniq J
          have hfilter_len : ∀ (L : List (List (Finset (Fin k)))) (p : List (Finset (Fin k)) → Bool)
              (a b : Fin L.length), a ≠ b → p (L.get a) = true → p (L.get b) = true →
              2 ≤ (L.filter p).length := by
            intro L
            induction L with
            | nil => intro _ a; exact Fin.elim0 a
            | cons hd tl ih =>
              intro p a b hab ha hb
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact absurd rfl hab
                | succ b' =>
                  have ha' : p hd = true := ha
                  have hb' : p (tl.get b') = true := hb
                  simp only [List.filter_cons, ha', ↓reduceIte, List.length_cons]
                  have h1' : 1 ≤ (tl.filter p).length :=
                    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem tl b', hb'⟩)
                  omega
              | succ a' =>
                cases b using Fin.cases with
                | zero =>
                  have hb' : p hd = true := hb
                  have ha' : p (tl.get a') = true := ha
                  simp only [List.filter_cons, hb', ↓reduceIte, List.length_cons]
                  have h1' : 1 ≤ (tl.filter p).length :=
                    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.get_mem tl a', ha'⟩)
                  omega
                | succ b' =>
                  have hrec := ih p a' b' (fun h => hab (by rw [h])) ha hb
                  simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          have := hfilter_len chains (fun C => decide (J ∈ C)) i₁ i₂ hne (by simpa using h1) (by simpa using h2)
          omega
        · rintro ⟨J, hJ⟩
          have hJ_card : J.card = k / 2 := (Finset.mem_filter.mp hJ).2
          have hpos : 0 < (chains.filter (fun C => J ∈ C)).length := by rw [huniq J]; omega
          obtain ⟨C, hC_fil⟩ := List.exists_mem_of_length_pos hpos
          rcases List.mem_filter.mp hC_fil with ⟨hC_mem, hJC⟩
          obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hC_mem
          refine ⟨i, Subtype.ext ?_⟩
          have hJC' : J ∈ chains.get i := by rw [hi_eq]; simpa using hJC
          exact ((hmid_mem (chains.get i) (List.get_mem chains i)).choose_spec.2 J ⟨hJC', hJ_card⟩).symm
      have hcard_eq := Fintype.card_of_bijective hf_bij
      simpa using hcard_eq
    refine ⟨chains, hlen_eq.trans hmid_card, fun C hC => ⟨(hprops C hC).1, (hprops C hC).2.1⟩, fun J => ?_⟩
    have hpos : 0 < (chains.filter (fun C => J ∈ C)).length := by rw [huniq J]; omega
    obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hpos
    exact ⟨C, (List.mem_filter.mp hC).1, by simpa using (List.mem_filter.mp hC).2⟩
  -- Inductive construction of symmetric chains on Fin n!
  intro n
  induction n with
  | zero =>
    refine ⟨[[∅]], ?_, ?_⟩
    · intro C hC; simp only [List.mem_singleton] at hC; subst hC
      refine ⟨by simp, by simp, fun p hp => by simp at hp, by simp⟩
    · intro J
      have hJ : J = ∅ := by ext i; exact Fin.elim0 i
      subst hJ; simp
  | succ n ih =>
    obtain ⟨chains, hprops, huniq⟩ := ih
    let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun J => J.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    let liftTop : Finset (Fin n) → Finset (Fin (n + 1)) := fun J => insert (Fin.last n) (lift J)
    have hlift_card : ∀ J, (lift J).card = J.card := fun J => Finset.card_map _
    have hlast_not_lift : ∀ J, Fin.last n ∉ lift J := fun J h => by
      rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hliftTop_card : ∀ J, (liftTop J).card = J.card + 1 := fun J => by
      rw [Finset.card_insert_of_notMem (hlast_not_lift J), hlift_card]
    have hlift_ssub : ∀ {A B : Finset (Fin n)}, A ⊂ B → lift A ⊂ lift B := fun {A B} h => by
      rw [Finset.ssubset_iff_subset_ne] at h ⊢
      refine ⟨Finset.map_subset_map.mpr h.1, fun hEq => h.2 ?_⟩
      ext i
      have := Finset.ext_iff.mp hEq (Fin.castSucc i)
      simpa [lift] using this
    have hliftTop_ssub : ∀ {A B : Finset (Fin n)}, A ⊂ B → liftTop A ⊂ liftTop B := fun {A B} h => by
      rw [Finset.ssubset_iff_subset_ne] at h ⊢
      refine ⟨Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h.1), fun hEq => h.2 ?_⟩
      ext i
      have hne : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
      have := Finset.ext_iff.mp hEq (Fin.castSucc i)
      simpa [liftTop, lift, hne] using this
    have hlift_lt_top : ∀ {A B : Finset (Fin n)}, A ⊆ B → lift A ⊂ liftTop B := fun {A B} h => by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(Finset.map_subset_map.mpr h).trans (Finset.subset_insert _ _), fun hEq => ?_⟩
      exact hlast_not_lift A (hEq ▸ Finset.mem_insert_self _ _)
    -- From each chain C = [A₀, ..., A_r], produce:
    -- C₁ = C.map lift ++ [liftTop (C.getLast)]
    -- C₂ = (C.dropLast).map liftTop  (included iff C.length ≥ 2, i.e., C.dropLast ≠ [])
    let mkChains : List (Finset (Fin n)) → List (List (Finset (Fin (n + 1)))) := fun C =>
      if h : C = [] then []
      else
        let C₁ := C.map lift ++ [liftTop (C.getLast h)]
        let C₂ := C.dropLast.map liftTop
        if C₂ = [] then [C₁] else [C₁, C₂]
    let chains' := chains.flatMap mkChains
    refine ⟨chains', ?_, ?_⟩
    · intro D hD
      rcases List.mem_flatMap.mp hD with ⟨C, hC, hDC⟩
      rcases hprops C hC with ⟨hneC, hpairC, hstepC, hsymC⟩
      simp only [mkChains, hneC, ↓reduceDIte] at hDC
      set C₁ := C.map lift ++ [liftTop (C.getLast hneC)]
      set C₂ := C.dropLast.map liftTop
      have hDC' : D = C₁ ∨ (C₂ ≠ [] ∧ D = C₂) := by
        split_ifs at hDC with h2
        · simp only [List.mem_singleton] at hDC; exact Or.inl hDC
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hDC
          rcases hDC with h | h; exacts [Or.inl h, Or.inr ⟨h2, h⟩]
      rcases hDC' with rfl | ⟨hne₂, rfl⟩
      · have hne₁ : C₁ ≠ [] := by simp [C₁]
        refine ⟨hne₁, ?_, ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨List.Pairwise.map _ (fun _ _ h => hlift_ssub h) hpairC, List.pairwise_singleton _ _, ?_⟩
          intro X hX Y hY
          rw [List.mem_singleton] at hY; subst hY
          rcases List.mem_map.mp hX with ⟨A, hAC, rfl⟩
          have hsub : A ⊆ C.getLast hneC := by
            obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hAC
            rw [List.getLast_eq_getElem]
            by_cases hlast : p = C.length - 1
            · subst hlast; exact subset_rfl
            · exact (List.pairwise_iff_getElem.mp hpairC p (C.length - 1) hp (by omega) (by omega)).subset
          exact hlift_lt_top hsub
        · intro p hp
          have hlen1 : C₁.length = C.length + 1 := by simp [C₁]
          by_cases hplast : p + 1 < C.length
          · have h1 : C₁[p + 1]'hp = lift (C[p + 1]'hplast) := by
              simp [C₁, List.getElem_append_left, hplast]
            have h0 : C₁[p]'(by omega) = lift (C[p]'(by omega)) := by
              simp [C₁, List.getElem_append_left, show p < C.length by omega]
            rw [h1, h0, hlift_card, hlift_card, hstepC p hplast]
          · have hp_eq : p = C.length - 1 := by omega
            have h1 : C₁[p + 1]'hp = liftTop (C.getLast hneC) := by
              have hlen_l : (C.map lift).length = C.length := List.length_map _
              have hge : (C.map lift).length ≤ p + 1 := by omega
              rw [show C₁[p + 1]'hp = ([liftTop (C.getLast hneC)][p + 1 - (C.map lift).length]'(by simp [hlen_l]; omega)) from List.getElem_append_right hge]
              have h0 : p + 1 - (C.map lift).length = 0 := by omega
              simp only [h0, List.getElem_singleton]
            have h0 : C₁[p]'(by omega) = lift (C.getLast hneC) := by
              rw [List.getLast_eq_getElem]
              have hlt_l : p < (C.map lift).length := by simp; omega
              rw [show C₁[p]'(by omega) = (C.map lift)[p]'hlt_l from List.getElem_append_left hlt_l, List.getElem_map]
              congr 1; simp [hp_eq]
            rw [h1, h0, hliftTop_card, hlift_card]
        · have hhead : C₁.head hne₁ = lift (C.head hneC) := by
            cases C with
            | nil => exact absurd rfl hneC
            | cons a tl => simp [C₁]
          have hlast : C₁.getLast hne₁ = liftTop (C.getLast hneC) := by simp [C₁]
          rw [hhead, hlast, hlift_card, hliftTop_card]; omega
      · refine ⟨hne₂, ?_, ?_, ?_⟩
        · have hpair_dl : C.dropLast.Pairwise (· ⊂ ·) := hpairC.sublist (List.dropLast_sublist C)
          exact List.Pairwise.map _ (fun _ _ h => hliftTop_ssub h) hpair_dl
        · intro p hp
          have hlen2 : C₂.length = C.length - 1 := by simp [C₂]
          have hp1 : p + 1 < C.length - 1 := by omega
          have h1 : C₂[p + 1]'hp = liftTop (C[p + 1]'(by omega)) := by
            simp [C₂, List.getElem_dropLast]
          have h0 : C₂[p]'(by omega) = liftTop (C[p]'(by omega)) := by
            simp [C₂, List.getElem_dropLast]
          rw [h1, h0, hliftTop_card, hliftTop_card, hstepC p (by omega)]
        · have hlen_ge2 : 2 ≤ C.length := by
            by_contra hlt2
            have hdl : C.dropLast = [] := by
              have : C.dropLast.length = 0 := by simp; omega
              exact List.eq_nil_of_length_eq_zero this
            exact hne₂ (by dsimp only [C₂]; rw [hdl]; rfl)
          have hhead : C₂.head hne₂ = liftTop (C.head hneC) := by
            cases C with
            | nil => exact absurd rfl hneC
            | cons a tl =>
              cases tl with
              | nil => simp at hlen_ge2
              | cons b tl' => simp [C₂]
          have hlast : (C₂.getLast hne₂).card = (C.getLast hneC).card := by
            rw [List.getLast_eq_getElem]
            have hlen2 : C₂.length = C.length - 1 := by simp [C₂]
            have hget : C₂[C₂.length - 1]'(by have := List.length_pos_of_ne_nil hne₂; omega) =
                liftTop (C[C.length - 2]'(by omega)) := by
              have hidx : C₂.length - 1 = C.length - 2 := by omega
              simp only [C₂, List.getElem_map, List.getElem_dropLast]
              congr 1
              have hfin : (⟨C₂.length - 1, by omega⟩ : Fin C.length) = ⟨C.length - 2, by omega⟩ := Fin.ext (show C₂.length - 1 = C.length - 2 by omega)
              exact congrArg (fun i : Fin C.length => C[i.val]) hfin
            rw [hget, hliftTop_card]
            have hst := hstepC (C.length - 2) (by omega)
            rw [List.getLast_eq_getElem]
            have hfin2 : (⟨C.length - 2 + 1, by omega⟩ : Fin C.length) = ⟨C.length - 1, by omega⟩ := Fin.ext (show C.length - 2 + 1 = C.length - 1 by omega)
            have hidx2 : C[C.length - 2 + 1]'(by omega) = C[C.length - 1]'(by omega) :=
              congrArg (fun i : Fin C.length => C[i.val]) hfin2
            rw [hidx2] at hst
            omega
          rw [hhead, hliftTop_card, hlast]; omega
    · -- Uniqueness: every J : Finset (Fin (n + 1)) lies in a unique chain of chains'
      intro J
      let J₀ : Finset (Fin n) := Finset.univ.filter fun i => Fin.castSucc i ∈ J
      have hJ_split : (Fin.last n ∉ J ∧ J = lift J₀) ∨ (Fin.last n ∈ J ∧ J = liftTop J₀) := by
        by_cases hlast : Fin.last n ∈ J
        · right; refine ⟨hlast, ?_⟩
          ext x; refine Fin.lastCases ?_ ?_ x
          · simp [liftTop, hlast]
          · intro i; simp [liftTop, lift, J₀, Fin.castSucc_ne_last i]
        · left; refine ⟨hlast, ?_⟩
          ext x; refine Fin.lastCases ?_ ?_ x
          · simp [hlast, hlast_not_lift]
          · intro i; simp [lift, J₀]
      have hlift_inj : Function.Injective lift := fun A B h => by
        ext i; have := Finset.ext_iff.mp h (Fin.castSucc i); simpa [lift] using this
      have hliftTop_inj : Function.Injective liftTop := fun A B h => by
        ext i; have hne := Fin.castSucc_ne_last i
        have := Finset.ext_iff.mp h (Fin.castSucc i); simpa [liftTop, lift, hne] using this
      have hlift_ne_top : ∀ A B, lift A ≠ liftTop B := fun A B h =>
        hlast_not_lift A (h ▸ Finset.mem_insert_self _ _)
      have hfilter_flatMap : ∀ (L : List (List (Finset (Fin n))))
          (hL : ∀ C ∈ L, ∃ hne : C ≠ [], C.Pairwise (· ⊂ ·)),
          (L.flatMap mkChains |>.filter (fun D => J ∈ D)).length =
            (L.filter (fun C => J₀ ∈ C)).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons C tl ih =>
          intro hL
          obtain ⟨hneC, hpairC⟩ := hL C (List.mem_cons_self)
          have htl := ih fun C' hC' => hL C' (List.mem_cons_of_mem _ hC')
          simp only [List.flatMap_cons, List.filter_append, List.length_append, htl, List.filter_cons]
          have hone : ((mkChains C).filter (fun D => J ∈ D)).length = if J₀ ∈ C then 1 else 0 := by
            simp only [mkChains, hneC, ↓reduceDIte]
            set C₁ := C.map lift ++ [liftTop (C.getLast hneC)]
            set C₂ := C.dropLast.map liftTop
            have hC_split : ∀ A, A ∈ C ↔ A = C.getLast hneC ∨ A ∈ C.dropLast := fun A => by
              have hEq : C = C.dropLast ++ [C.getLast hneC] := (List.dropLast_append_getLast hneC).symm
              conv_lhs => rw [hEq]
              simp [or_comm]
            have hJ_in_C₁ : J ∈ C₁ ↔ (Fin.last n ∉ J ∧ J₀ ∈ C) ∨ (Fin.last n ∈ J ∧ J₀ = C.getLast hneC) := by
              rcases hJ_split with ⟨hnot, hJeq⟩ | ⟨hin, hJeq⟩
              · constructor
                · intro hmem; rw [hJeq] at hmem
                  simp only [C₁, List.mem_append, List.mem_map, List.mem_singleton] at hmem
                  rcases hmem with ⟨A, hAC, hA⟩ | htop
                  · left; exact ⟨hnot, by rwa [hlift_inj hA] at hAC⟩
                  · exact absurd htop (hlift_ne_top J₀ (C.getLast hneC))
                · rintro (⟨_, h⟩ | ⟨hin, _⟩)
                  · rw [hJeq]; exact List.mem_append_left _ (List.mem_map_of_mem h)
                  · exact absurd hin hnot
              · constructor
                · intro hmem; rw [hJeq] at hmem
                  simp only [C₁, List.mem_append, List.mem_map, List.mem_singleton] at hmem
                  rcases hmem with ⟨A, _, hA⟩ | htop
                  · exact absurd hA (hlift_ne_top A J₀)
                  · right; exact ⟨hin, hliftTop_inj htop⟩
                · rintro (⟨hnot, _⟩ | ⟨_, h⟩)
                  · exact absurd hin hnot
                  · rw [hJeq, h]; exact List.mem_append_right _ (List.mem_singleton_self _)
            have hJ_in_C₂ : J ∈ C₂ ↔ Fin.last n ∈ J ∧ J₀ ∈ C.dropLast := by
              rcases hJ_split with ⟨hnot, hJeq⟩ | ⟨hin, hJeq⟩
              · constructor
                · intro hmem; rw [hJeq] at hmem
                  rcases List.mem_map.mp hmem with ⟨A, _, h⟩
                  exact absurd h.symm (hlift_ne_top J₀ A)
                · rintro ⟨hin, _⟩; exact absurd hin hnot
              · constructor
                · intro hmem; rw [hJeq] at hmem
                  rcases List.mem_map.mp hmem with ⟨A, hA, hEq⟩
                  exact ⟨hin, by rwa [hliftTop_inj hEq] at hA⟩
                · rintro ⟨_, h⟩; rw [hJeq]; exact List.mem_map_of_mem h
            have hlast_not_dl : C.getLast hneC ∉ C.dropLast := by
              have hnd : C.Nodup := hpairC.imp fun h => ne_of_lt h
              have hEq : C = C.dropLast ++ [C.getLast hneC] := (List.dropLast_append_getLast hneC).symm
              rw [hEq, List.nodup_append] at hnd
              intro hmem; exact hnd.2.2 _ hmem _ (List.mem_singleton_self _) rfl
            by_cases hC₂nil : C₂ = []
            · have hdl_nil : C.dropLast = [] := by
                cases h : C.dropLast with
                | nil => rfl
                | cons a as =>
                  have hne' : C₂ = liftTop a :: as.map liftTop := by dsimp only [C₂]; rw [h]; rfl
                  rw [hne'] at hC₂nil; cases hC₂nil
              simp only [hC₂nil, ↓reduceIte, List.filter_cons, List.filter_nil]
              by_cases hJ₀ : J₀ ∈ C
              · have hJ₀_last : J₀ = C.getLast hneC := by
                  rcases (hC_split J₀).mp hJ₀ with h | h
                  · exact h
                  · rw [hdl_nil] at h; exact False.elim (List.not_mem_nil h)
                have h1 : J ∈ C₁ := hJ_in_C₁.mpr (by
                  by_cases hl : Fin.last n ∈ J
                  · exact Or.inr ⟨hl, hJ₀_last⟩
                  · exact Or.inl ⟨hl, hJ₀⟩)
                simp [hJ₀, h1]
              · have h1 : J ∉ C₁ := fun h => by
                  rcases hJ_in_C₁.mp h with ⟨_, hc⟩ | ⟨_, heq⟩
                  · exact hJ₀ hc
                  · exact hJ₀ (heq ▸ List.getLast_mem hneC)
                simp [hJ₀, h1]
            · simp only [hC₂nil, ↓reduceIte, List.filter_cons, List.filter_nil]
              by_cases hJ₀ : J₀ ∈ C
              · by_cases hl : Fin.last n ∈ J
                · rcases (hC_split J₀).mp hJ₀ with hlast_eq | hdl_mem
                  · have h1 : J ∈ C₁ := hJ_in_C₁.mpr (Or.inr ⟨hl, hlast_eq⟩)
                    have h2 : J ∉ C₂ := fun h => hlast_not_dl (hlast_eq ▸ (hJ_in_C₂.mp h).2)
                    simp [hJ₀, h1, h2]
                  · have h1 : J ∉ C₁ := fun h => by
                      rcases hJ_in_C₁.mp h with ⟨hn, _⟩ | ⟨_, heq⟩
                      · exact hn hl
                      · exact hlast_not_dl (heq ▸ hdl_mem)
                    have h2 : J ∈ C₂ := hJ_in_C₂.mpr ⟨hl, hdl_mem⟩
                    simp [hJ₀, h1, h2]
                · have h1 : J ∈ C₁ := hJ_in_C₁.mpr (Or.inl ⟨hl, hJ₀⟩)
                  have h2 : J ∉ C₂ := fun h => hl (hJ_in_C₂.mp h).1
                  simp [hJ₀, h1, h2]
              · have h1 : J ∉ C₁ := fun h => by
                  rcases hJ_in_C₁.mp h with ⟨_, hc⟩ | ⟨_, heq⟩
                  · exact hJ₀ hc
                  · exact hJ₀ (heq ▸ List.getLast_mem hneC)
                have h2 : J ∉ C₂ := fun h => hJ₀ ((hC_split J₀).mpr (Or.inr (hJ_in_C₂.mp h).2))
                simp [hJ₀, h1, h2]
          rw [hone]
          by_cases hJ₀ : J₀ ∈ C <;> simp [hJ₀] <;> omega
      rw [hfilter_flatMap chains (fun C hC => ⟨(hprops C hC).1, (hprops C hC).2.1⟩)]
      exact huniq J₀

/-! ### Part 3: Product, Affine-Invariance, and Exact Illumination Helpers -/

private lemma isPolytope_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : IsPolytope A) (hB : IsPolytope B) :
    IsPolytope (A ×ˢ B) := by
  classical
  rcases hA with ⟨SA, rfl⟩
  rcases hB with ⟨SB, rfl⟩
  refine ⟨SA ×ˢ SB, ?_⟩
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [convexHull_eq] at hx hy
    rcases hx with ⟨ι₁, s₁, w₁, u₁, hw₁0, hw₁1, hu₁, rfl⟩
    rcases hy with ⟨ι₂, s₂, w₂, u₂, hw₂0, hw₂1, hu₂, rfl⟩
    rw [convexHull_eq]
    refine ⟨ι₁ × ι₂, s₁ ×ˢ s₂, fun p => w₁ p.1 * w₂ p.2, fun p => (u₁ p.1, u₂ p.2), ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact mul_nonneg (hw₁0 p.1 h1) (hw₂0 p.2 h2)
    · rw [Finset.sum_product, ← Finset.sum_mul_sum, hw₁1, hw₂1, mul_one]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_coe.mp (hu₁ p.1 h1), Finset.mem_coe.mp (hu₂ p.2 h2)⟩)
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1, Finset.centerMass_eq_of_sum_1 _ _ hw₂1,
        Finset.centerMass_eq_of_sum_1 _ _ (by rw [Finset.sum_product, ← Finset.sum_mul_sum, hw₁1, hw₂1, mul_one])]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∑ j ∈ s₂, (w₁ i * w₂ j) • u₁ i = (∑ j ∈ s₂, w₁ i * w₂ j) • u₁ i := (Finset.sum_smul).symm
        rw [h1, ← Finset.mul_sum, hw₂1, mul_one]
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ∑ i ∈ s₁, (w₁ i * w₂ j) • u₂ j = (∑ i ∈ s₁, w₁ i * w₂ j) • u₂ j := (Finset.sum_smul).symm
        rw [h1, ← Finset.sum_mul, hw₁1, one_mul]
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).prod (convex_convexHull ℝ _))
    rintro ⟨a, b⟩ hab
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hab) with ⟨ha, hb⟩
    exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr ha), subset_convexHull ℝ _ (Finset.mem_coe.mpr hb)⟩

private lemma isPolytope_pi : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)] [∀ i, FiniteDimensional ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)), (∀ i, IsPolytope (A i)) → IsPolytope (Set.pi Set.univ A) := by
  intro n
  induction n with
  | zero =>
    intro F_sp _ _ _ A _
    refine ⟨{fun i => Fin.elim0 i}, ?_⟩
    have h1 : Set.pi Set.univ A = ({fun i => Fin.elim0 i} : Set (∀ i, F_sp i)) := by
      ext f; simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_singleton_iff]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [h1, Finset.coe_singleton, convexHull_singleton]
  | succ n ih =>
    intro F_sp _ _ _ A hA
    have hrest := ih (fun i : Fin n => F_sp i.succ) (fun i => A i.succ) (fun i => hA i.succ)
    have hprod := isPolytope_prod (hA 0) hrest
    let e : (F_sp 0 × ((i : Fin n) → F_sp i.succ)) →ₗ[ℝ] ((i : Fin (n + 1)) → F_sp i) :=
      { toFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
        map_add' := fun ⟨x0, xr⟩ ⟨y0, yr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r ⟨x0, xr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have himg : e.toAffineMap '' (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ)) = Set.pi Set.univ A := by
      ext f; constructor
      · rintro ⟨⟨x0, xr⟩, ⟨hx0, hxr⟩, rfl⟩ i _
        refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
      · intro hf
        refine ⟨(f 0, fun j => f j.succ), ⟨hf 0 (Set.mem_univ 0), fun j _ => hf j.succ (Set.mem_univ _)⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [← himg]
    exact isPolytope_image_of_affineMap hprod e.toAffineMap

private lemma affineDim_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : A.Nonempty) (hB : B.Nonempty) :
    affineDim (A ×ˢ B) = affineDim A + affineDim B := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hvec : vectorSpan ℝ (A ×ˢ B) = (vectorSpan ℝ A).prod (vectorSpan ℝ B) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro ⟨u, v⟩ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hEq⟩
      have hu : x₁ - x₂ = u := congrArg Prod.fst hEq
      have hv : y₁ - y₂ = v := congrArg Prod.snd hEq
      exact ⟨hu ▸ vsub_mem_vectorSpan ℝ hx₁ hx₂, hv ▸ vsub_mem_vectorSpan ℝ hy₁ hy₂⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hu' : (u, (0 : E₂)) ∈ vectorSpan ℝ (A ×ˢ B) := by
        have hsub : vectorSpan ℝ A ≤ (vectorSpan ℝ (A ×ˢ B)).comap (LinearMap.inl ℝ E₁ E₂) := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨x₁, hx₁, x₂, hx₂, rfl⟩
          change (x₁ - x₂, (0 : E₂)) ∈ vectorSpan ℝ (A ×ˢ B)
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mk_mem_prod hx₁ hb₀) (Set.mk_mem_prod hx₂ hb₀)
        exact hsub hu
      have hv' : ((0 : E₁), v) ∈ vectorSpan ℝ (A ×ˢ B) := by
        have hsub : vectorSpan ℝ B ≤ (vectorSpan ℝ (A ×ˢ B)).comap (LinearMap.inr ℝ E₁ E₂) := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨y₁, hy₁, y₂, hy₂, rfl⟩
          change ((0 : E₁), y₁ - y₂) ∈ vectorSpan ℝ (A ×ˢ B)
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (Set.mk_mem_prod ha₀ hy₁) (Set.mk_mem_prod ha₀ hy₂)
        exact hsub hv
      simpa using Submodule.add_mem _ hu' hv'
  let eProdVec : ((vectorSpan ℝ A).prod (vectorSpan ℝ B)) ≃ₗ[ℝ] (vectorSpan ℝ A × vectorSpan ℝ B) :=
    { toFun := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Module.finrank ℝ (vectorSpan ℝ (A ×ˢ B)) =
    Module.finrank ℝ (vectorSpan ℝ A) + Module.finrank ℝ (vectorSpan ℝ B)
  rw [hvec, eProdVec.finrank_eq, Module.finrank_prod]

private lemma affineDim_pi : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)] [∀ i, FiniteDimensional ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)), (∀ i, (A i).Nonempty) →
    affineDim (Set.pi Set.univ A) = ∑ i : Fin n, affineDim (A i) := by
  intro n
  induction n with
  | zero =>
    intro F_sp _ _ _ A _
    have hbot : vectorSpan ℝ (Set.pi Set.univ A) = ⊥ := by
      rw [vectorSpan_def, Submodule.span_eq_bot]
      rintro w ⟨a, _, b, _, rfl⟩
      ext i; exact Fin.elim0 i
    simp [affineDim, hbot]
  | succ n ih =>
    intro F_sp _ _ _ A hAne
    let e : (F_sp 0 × ((i : Fin n) → F_sp i.succ)) →ₗ[ℝ] ((i : Fin (n + 1)) → F_sp i) :=
      { toFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
        map_add' := fun ⟨x0, xr⟩ ⟨y0, yr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r ⟨x0, xr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have he_inj : Function.Injective e := fun ⟨x0, xr⟩ ⟨y0, yr⟩ hEq => by
      refine Prod.ext ?_ (funext fun j => ?_)
      · exact congrFun hEq 0
      · exact congrFun hEq j.succ
    have himg : e.toAffineMap '' (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ)) = Set.pi Set.univ A := by
      ext f; constructor
      · rintro ⟨⟨x0, xr⟩, ⟨hx0, hxr⟩, rfl⟩ i _
        refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
      · intro hf
        refine ⟨(f 0, fun j => f j.succ), ⟨hf 0 (Set.mem_univ 0), fun j _ => hf j.succ (Set.mem_univ _)⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hrest_ne : (Set.pi Set.univ (fun i : Fin n => A i.succ)).Nonempty :=
      ⟨fun j => (hAne j.succ).choose, fun j _ => (hAne j.succ).choose_spec⟩
    rw [← himg, affineDim_image_of_injOn e.toAffineMap (fun _ _ _ _ h => he_inj h),
      affineDim_prod (hAne 0) hrest_ne, ih (fun i : Fin n => F_sp i.succ) (fun i => A i.succ) (fun i => hAne i.succ),
      Fin.sum_univ_succ]

private lemma isPolytope_unitCube (d : ℕ) : IsPolytope (unitCube d) :=
  ⟨_, unitCube_eq_convexHull_corners d⟩

private lemma isThreeLevel_unitCube (d : ℕ) : IsThreeLevel (unitCube d) := by
  intro F hF φ hφnn hF_eq
  -- Every facet of [0,1]^d fixes one coordinate x_i = 0 or x_i = 1, so φ takes ≤ 2 ≤ 3 values on corners!
  have hF_poly : IsPolytope F := hF.isPolytope (isPolytope_unitCube d)
  have hF_body : IsConvexBody F := hF_poly.isConvexBody hF.2.1
  obtain ⟨x₀, hx₀_int⟩ := hF_body.intrinsicInterior_nonempty
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀_int
  have hx₀_not_int : x₀ ∉ intrinsicInterior ℝ (unitCube d) := by
    intro hint
    apply hF.2.2.1
    apply Set.Subset.antisymm hF.1
    intro y hy
    by_contra hyF
    have hφy : 0 < φ y := lt_of_le_of_ne (hφnn y hy) (fun h0 => hyF (hF_eq ▸ ⟨hy, h0.symm⟩))
    have hdir : x₀ - y ∈ vectorSpan ℝ (unitCube d) := vsub_mem_vectorSpan ℝ (hF.1 hx₀F) hy
    obtain ⟨s, hs_pos, hmem⟩ := vg_exists_pos_add_smul_int
      (isConvexBody_unitCube d) (hF.1 hx₀F) hint hdir
    have hφ0 : φ x₀ = 0 := (hF_eq ▸ hx₀F).2
    have hneg : φ (x₀ + s • (x₀ - y)) < 0 := by
      have h1 := φ.map_vadd x₀ (s • (x₀ - y))
      simp only [vadd_eq_add] at h1
      have h2 := φ.linearMap_vsub x₀ y
      simp only [vsub_eq_sub] at h2
      have hlin : φ (x₀ + s • (x₀ - y)) = φ x₀ + s * (φ x₀ - φ y) := by
        rw [add_comm x₀ (s • (x₀ - y)), h1, map_smul, smul_eq_mul, h2]; ring
      rw [hlin, hφ0]; nlinarith
    linarith [hφnn _ (intrinsicInterior_subset hmem)]
  rw [intrinsicInterior_unitCube d] at hx₀_not_int
  have hnot_all : ¬ ∀ i : Fin d, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := hx₀_not_int
  push Not at hnot_all
  rcases hnot_all with ⟨i₀, hi₀⟩
  have hx₀_b := hF.1 hx₀F i₀
  have h01 : x₀ i₀ = 0 ∨ x₀ i₀ = 1 := by
    by_cases h0 : x₀ i₀ = 0
    · exact Or.inl h0
    · by_cases h1 : x₀ i₀ = 1
      · exact Or.inr h1
      · exfalso; exact hi₀ ⟨lt_of_le_of_ne hx₀_b.1 (Ne.symm h0), lt_of_le_of_ne hx₀_b.2 h1⟩
  let ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    if x₀ i₀ = 0 then (LinearMap.proj i₀).toAffineMap
    else AffineMap.const ℝ (Fin d → ℝ) 1 - (LinearMap.proj i₀).toAffineMap
  have hψ_nn : ∀ y ∈ unitCube d, 0 ≤ ψ y := fun y hy => by
    dsimp only [ψ]; split_ifs
    · exact (hy i₀).1
    · exact sub_nonneg.mpr (hy i₀).2
  have hψ_x0 : ψ x₀ = 0 := by
    dsimp only [ψ]; split_ifs with h0
    · exact h0
    · rcases h01 with h | h
      · exact absurd h h0
      · change 1 - x₀ i₀ = 0; linarith
  have hψ_zero_F : ∀ y ∈ F, ψ y = 0 := fun y hy => by
    by_contra hne
    have hpos : 0 < ψ y := lt_of_le_of_ne (hψ_nn y (hF.1 hy)) (Ne.symm hne)
    have hdir : x₀ - y ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx₀F hy
    obtain ⟨s, hs_pos, hmem⟩ := vg_exists_pos_add_smul_int hF_body hx₀F hx₀_int hdir
    have hneg : ψ (x₀ + s • (x₀ - y)) < 0 := by
      have h1 := ψ.map_vadd x₀ (s • (x₀ - y))
      simp only [vadd_eq_add] at h1
      have h2 := ψ.linearMap_vsub x₀ y
      simp only [vsub_eq_sub] at h2
      have hlin : ψ (x₀ + s • (x₀ - y)) = ψ x₀ + s * (ψ x₀ - ψ y) := by
        rw [add_comm x₀ (s • (x₀ - y)), h1, map_smul, smul_eq_mul, h2]; ring
      rw [hlin, hψ_x0]; nlinarith
    linarith [hψ_nn _ (hF.1 (intrinsicInterior_subset hmem))]
  have hφ_ker : ∀ v ∈ vectorSpan ℝ F, φ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) fun y hy => (hF_eq ▸ hy).2
  have hψ_ker : ∀ v ∈ vectorSpan ℝ F, ψ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) hψ_zero_F
  have hψ_ne : ∃ v ∈ vectorSpan ℝ (unitCube d), ψ.linear v ≠ 0 := by
    refine ⟨Pi.single i₀ (1 : ℝ), by rw [vectorSpan_unitCube]; exact Submodule.mem_top, fun h1 => ?_⟩
    dsimp only [ψ] at h1
    split_ifs at h1 <;> simp at h1
  obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hF.1) hF.2.2.2.2 hψ_ker hφ_ker hψ_ne
  have hφ_eq : ∀ y ∈ unitCube d, φ y = c * ψ y := fun y hy => by
    have h1 := hc _ (vsub_mem_vectorSpan ℝ hy (hF.1 hx₀F)); rw [vsub_eq_sub] at h1
    have h2 := φ.linearMap_vsub y x₀
    have h3 := ψ.linearMap_vsub y x₀
    simp only [vsub_eq_sub] at h2 h3
    rw [h2, h3] at h1
    have hφ0 : φ x₀ = 0 := (hF_eq ▸ hx₀F).2
    rw [hφ0, hψ_x0, sub_zero, sub_zero] at h1; exact h1
  have himg_sub : φ '' {v | IsVertex (unitCube d) v} ⊆ ({0, c} : Finset ℝ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hφ_eq v hv.1]
    have hv01 : v i₀ = 0 ∨ v i₀ = 1 := by
      by_contra hnot
      push Not at hnot
      have hlt0 : 0 < v i₀ := lt_of_le_of_ne (hv.1 i₀).1 (Ne.symm hnot.1)
      have hlt1 : v i₀ < 1 := lt_of_le_of_ne (hv.1 i₀).2 hnot.2
      let ε : ℝ := min (v i₀) (1 - v i₀) / 2
      have hε : 0 < ε := by positivity
      let v₁ : Fin d → ℝ := v + Pi.single i₀ ε
      let v₂ : Fin d → ℝ := v - Pi.single i₀ ε
      have hv1 : v₁ ∈ unitCube d := fun j => by
        by_cases hj : j = i₀
        · subst hj; simp only [v₁, Pi.add_apply, Pi.single_eq_same, Set.mem_Icc]
          have : ε ≤ (1 - v j) / 2 := by dsimp [ε]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          exact ⟨by linarith, by linarith⟩
        · simp only [v₁, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; exact hv.1 j
      have hv2 : v₂ ∈ unitCube d := fun j => by
        by_cases hj : j = i₀
        · subst hj; simp only [v₂, Pi.sub_apply, Pi.single_eq_same, Set.mem_Icc]
          have : ε ≤ v j / 2 := by dsimp [ε]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          exact ⟨by linarith, by linarith⟩
        · simp only [v₂, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]; exact hv.1 j
      have hseg : v ∈ openSegment ℝ v₁ v₂ :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [v₁, v₂]; module⟩
      have hEq := hv.2 hv1 hv2 hseg
      have h0 : v i₀ + ε = v i₀ := by simpa [v₁] using congrFun hEq i₀
      have : ε = 0 := by linarith
      exact ne_of_gt hε this
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    dsimp only [ψ]; split_ifs <;> rcases hv01 with h | h <;> simp [h]
  calc (φ '' {v | IsVertex (unitCube d) v}).ncard
      ≤ (({0, c} : Finset ℝ) : Set ℝ).ncard := Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)
    _ = ({0, c} : Finset ℝ).card := Set.ncard_coe_finset _
    _ ≤ 3 := by
        calc ({0, c} : Finset ℝ).card ≤ ({c} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by simp

private lemma isThreeLevel_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : IsPolytope A) (hB : IsPolytope B)
    (hA3 : IsThreeLevel A) (hB3 : IsThreeLevel B) :
    IsThreeLevel (A ×ˢ B) := by
  intro F hF φ hφnn hF_eq
  obtain ⟨⟨a₀, b₀⟩, habF⟩ := hF.2.1
  have habAB : a₀ ∈ A ∧ b₀ ∈ B := hF.1 habF
  have hφ0 : φ (a₀, b₀) = 0 := (hF_eq ▸ habF).2
  let φ₁ : E₁ →ᵃ[ℝ] ℝ := φ.comp (AffineMap.prod (AffineMap.id ℝ E₁) (AffineMap.const ℝ E₁ b₀))
  let φ₂ : E₂ →ᵃ[ℝ] ℝ := φ.comp (AffineMap.prod (AffineMap.const ℝ E₂ a₀) (AffineMap.id ℝ E₂))
  have hφ_split : ∀ x y, φ (x, y) = φ₁ x + φ₂ y := fun x y => by
    have h1 := φ.linearMap_vsub (x, y) (a₀, b₀)
    have h2 := φ.linearMap_vsub (x, b₀) (a₀, b₀)
    have h3 := φ.linearMap_vsub (a₀, y) (a₀, b₀)
    simp only [vsub_eq_sub, hφ0, sub_zero] at h1 h2 h3
    have hsum : (x, y) - (a₀, b₀) = ((x, b₀) - (a₀, b₀)) + ((a₀, y) - (a₀, b₀)) := by
      ext <;> simp
    have h4 : φ.linear ((x, y) - (a₀, b₀)) = φ.linear ((x, b₀) - (a₀, b₀)) + φ.linear ((a₀, y) - (a₀, b₀)) := by
      rw [hsum, map_add]
    change φ (x, y) = φ (x, b₀) + φ (a₀, y)
    linarith
  have hφ₁_nn : ∀ x ∈ A, 0 ≤ φ₁ x := fun x hx => hφnn (x, b₀) ⟨hx, habAB.2⟩
  have hφ₂_nn : ∀ y ∈ B, 0 ≤ φ₂ y := fun y hy => hφnn (a₀, y) ⟨habAB.1, hy⟩
  let FA : Set E₁ := {x ∈ A | φ₁ x = 0}
  let FB : Set E₂ := {y ∈ B | φ₂ y = 0}
  have hFA_ne : FA.Nonempty := ⟨a₀, habAB.1, hφ0⟩
  have hFB_ne : FB.Nonempty := ⟨b₀, habAB.2, hφ0⟩
  have hF_prod : F = FA ×ˢ FB := by
    ext ⟨x, y⟩
    rw [hF_eq]
    change ((x ∈ A ∧ y ∈ B) ∧ φ (x, y) = 0) ↔ (x ∈ A ∧ φ₁ x = 0) ∧ (y ∈ B ∧ φ₂ y = 0)
    rw [hφ_split x y]
    constructor
    · rintro ⟨⟨hx, hy⟩, h0⟩
      have h1 := hφ₁_nn x hx; have h2 := hφ₂_nn y hy
      exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
    · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩
      exact ⟨⟨hx, hy⟩, by linarith⟩
  have hdim_F : affineDim F = affineDim FA + affineDim FB := by
    rw [hF_prod]; exact affineDim_prod hFA_ne hFB_ne
  have hdim_AB : affineDim (A ×ˢ B) = affineDim A + affineDim B :=
    affineDim_prod ⟨a₀, habAB.1⟩ ⟨b₀, habAB.2⟩
  have hleA : affineDim FA ≤ affineDim A := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
  have hleB : affineDim FB ≤ affineDim B := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
  have hdim_eq : affineDim FA + affineDim FB + 1 = affineDim A + affineDim B := by
    have := hF.2.2.2.2; omega
  have hcase : (affineDim FA + 1 = affineDim A ∧ affineDim FB = affineDim B) ∨
      (affineDim FA = affineDim A ∧ affineDim FB + 1 = affineDim B) := by omega
  rcases hcase with ⟨hFA_dim, hFB_dim⟩ | ⟨hFA_dim, hFB_dim⟩
  · -- FB = B (φ₂ ≡ 0 on B), FA is a facet of A
    have hFB_vec : vectorSpan ℝ FB = vectorSpan ℝ B :=
      Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ h => h.1) hFB_dim
    have hφ₂_zero : ∀ y ∈ B, φ₂ y = 0 := fun y hy => by
      have hmem : y - b₀ ∈ vectorSpan ℝ FB := hFB_vec ▸ vsub_mem_vectorSpan ℝ hy habAB.2
      have h0 : φ₂.linear (y - b₀) = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := FB) (c := 0) (fun z hz => hz.2) _ hmem
      have hlin := φ₂.linearMap_vsub y b₀
      simp only [vsub_eq_sub] at hlin
      have hb0 : φ₂ b₀ = 0 := hφ0
      linarith
    have hFA_neA : FA ≠ A := fun hEq => by
      have hFB_eqB : FB = B := Set.Subset.antisymm (fun _ h => h.1) fun y hy => ⟨hy, hφ₂_zero y hy⟩
      exact hF.2.2.1 (by rw [hF_prod, hEq, hFB_eqB])
    have hFA_facet : IsFacet A FA := ⟨fun _ h => h.1, hFA_ne, hFA_neA, ⟨φ₁, hφ₁_nn, rfl⟩, hFA_dim⟩
    have himg_sub : φ '' {v | IsVertex (A ×ˢ B) v} ⊆ φ₁ '' {v | IsVertex A v} := by
      rintro _ ⟨⟨x, y⟩, hv, rfl⟩
      have hxv : IsVertex A x := ⟨hv.1.1, fun x₁ hx₁ x₂ hx₂ hseg => by
        rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
        have hseg' : (x, y) ∈ openSegment ℝ (x₁, y) (x₂, y) :=
          ⟨r₁, r₂, hr₁, hr₂, hr12, Prod.ext hcomb (by simp only [Prod.smul_snd, Prod.snd_add]; rw [← add_smul, hr12, one_smul])⟩
        have hEq := hv.2 (show (x₁, y) ∈ A ×ˢ B from ⟨hx₁, hv.1.2⟩) (show (x₂, y) ∈ A ×ˢ B from ⟨hx₂, hv.1.2⟩) hseg'; exact congrArg Prod.fst hEq⟩
      refine ⟨x, hxv, ?_⟩
      rw [hφ_split x y, hφ₂_zero y hv.1.2, add_zero]
    have hfin : (φ₁ '' {v | IsVertex A v}).Finite := by
      rcases hA with ⟨SA, rfl⟩
      exact (SA.finite_toSet.subset extremePoints_convexHull_subset).image _
    exact (Set.ncard_le_ncard himg_sub hfin).trans (hA3 FA hFA_facet φ₁ hφ₁_nn rfl)
  · -- FA = A (φ₁ ≡ 0 on A), FB is a facet of B
    have hFA_vec : vectorSpan ℝ FA = vectorSpan ℝ A :=
      Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ h => h.1) hFA_dim
    have hφ₁_zero : ∀ x ∈ A, φ₁ x = 0 := fun x hx => by
      have hmem : x - a₀ ∈ vectorSpan ℝ FA := hFA_vec ▸ vsub_mem_vectorSpan ℝ hx habAB.1
      have h0 : φ₁.linear (x - a₀) = 0 :=
        affineMap_linear_eq_zero_of_const_on (F := FA) (c := 0) (fun z hz => hz.2) _ hmem
      have hlin := φ₁.linearMap_vsub x a₀
      simp only [vsub_eq_sub] at hlin
      have ha0 : φ₁ a₀ = 0 := hφ0
      linarith
    have hFB_neB : FB ≠ B := fun hEq => by
      have hFA_eqA : FA = A := Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, hφ₁_zero x hx⟩
      exact hF.2.2.1 (by rw [hF_prod, hFA_eqA, hEq])
    have hFB_facet : IsFacet B FB := ⟨fun _ h => h.1, hFB_ne, hFB_neB, ⟨φ₂, hφ₂_nn, rfl⟩, hFB_dim⟩
    have himg_sub : φ '' {v | IsVertex (A ×ˢ B) v} ⊆ φ₂ '' {v | IsVertex B v} := by
      rintro _ ⟨⟨x, y⟩, hv, rfl⟩
      have hyv : IsVertex B y := ⟨hv.1.2, fun y₁ hy₁ y₂ hy₂ hseg => by
        rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
        have hseg' : (x, y) ∈ openSegment ℝ (x, y₁) (x, y₂) :=
          ⟨r₁, r₂, hr₁, hr₂, hr12, Prod.ext (by simp only [Prod.smul_fst, Prod.fst_add]; rw [← add_smul, hr12, one_smul]) hcomb⟩
        have hEq := hv.2 (show (x, y₁) ∈ A ×ˢ B from ⟨hv.1.1, hy₁⟩) (show (x, y₂) ∈ A ×ˢ B from ⟨hv.1.1, hy₂⟩) hseg'; exact congrArg Prod.snd hEq⟩
      refine ⟨y, hyv, ?_⟩
      rw [hφ_split x y, hφ₁_zero x hv.1.1, zero_add]
    have hfin : (φ₂ '' {v | IsVertex B v}).Finite := by
      rcases hB with ⟨SB, rfl⟩
      exact (SB.finite_toSet.subset extremePoints_convexHull_subset).image _
    exact (Set.ncard_le_ncard himg_sub hfin).trans (hB3 FB hFB_facet φ₂ hφ₂_nn rfl)

private lemma isThreeLevel_pi : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)] [∀ i, FiniteDimensional ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)), (∀ i, IsPolytope (A i)) → (∀ i, IsThreeLevel (A i)) →
    IsThreeLevel (Set.pi Set.univ A) := by
  intro n
  induction n with
  | zero =>
    intro F_sp _ _ _ A _ _ F hF
    exfalso
    have hdim0 : affineDim (Set.pi Set.univ A) = 0 := by
      have hbot : vectorSpan ℝ (Set.pi Set.univ A) = ⊥ := by
        rw [vectorSpan_def, Submodule.span_eq_bot]; rintro w ⟨a, _, b, _, rfl⟩; ext i; exact Fin.elim0 i
      simp [affineDim, hbot]
    have := hF.2.2.2.2; omega
  | succ n ih =>
    intro F_sp _ _ _ A hPoly h3
    let e : (F_sp 0 × ((i : Fin n) → F_sp i.succ)) →ₗ[ℝ] ((i : Fin (n + 1)) → F_sp i) :=
      { toFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
        map_add' := fun ⟨x0, xr⟩ ⟨y0, yr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r ⟨x0, xr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have he_inj : Function.Injective e := fun ⟨x0, xr⟩ ⟨y0, yr⟩ hEq =>
      Prod.ext (congrFun hEq 0) (funext fun j => congrFun hEq j.succ)
    have himg : e.toAffineMap '' (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ)) = Set.pi Set.univ A := by
      ext f; constructor
      · rintro ⟨⟨x0, xr⟩, ⟨hx0, hxr⟩, rfl⟩ i _
        refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
      · intro hf
        refine ⟨(f 0, fun j => f j.succ), ⟨hf 0 (Set.mem_univ 0), fun j _ => hf j.succ (Set.mem_univ _)⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hrest_poly := isPolytope_pi n (fun i => F_sp i.succ) (fun i => A i.succ) (fun i => hPoly i.succ)
    have hrest_3 := ih (fun i => F_sp i.succ) (fun i => A i.succ) (fun i => hPoly i.succ) (fun i => h3 i.succ)
    exact isKLevel_of_isAffineEquivSet ⟨e.toAffineMap, fun _ _ _ _ h => he_inj h, himg⟩
      (isThreeLevel_prod (hPoly 0) hrest_poly (h3 0) hrest_3)

private lemma isVertexGenerated_iff_mid {K : Set E} (hconv : Convex ℝ K) :
    IsVertexGenerated K ↔ ∀ z ∈ K, ∃ v, IsVertex K v ∧ ∃ x ∈ K, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v = z := by
  constructor
  · intro hVG z hz
    have h2z : (2 : ℝ) • z ∈ ⋃ v ∈ {v : E | IsVertex K v}, (fun x => x + v) '' K := by
      rw [hVG]; exact ⟨z, hz, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq] at h2z
    rcases h2z with ⟨v, hv, x, hx, hEq⟩
    refine ⟨v, hv, x, hx, ?_⟩
    have h1 : (1 / 2 : ℝ) • (x + v) = (1 / 2 : ℝ) • ((2 : ℝ) • z) := congrArg ((1 / 2 : ℝ) • ·) hEq
    simpa [smul_add, smul_smul] using h1
  · intro hmid
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, x, hx, rfl⟩
      refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v, hconv hx hv.1 (by norm_num) (by norm_num) (by norm_num), by module⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hmid z hz with ⟨v, hv, x, hx, hEq⟩
      refine ⟨v, hv, x, hx, ?_⟩
      have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v) = (2 : ℝ) • z := congrArg ((2 : ℝ) • ·) hEq
      simpa [smul_add, smul_smul] using h1

private lemma isVertexGenerated_of_isAffineEquivSet {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : Convex ℝ A) (hEq : IsAffineEquivSet A B)
    (hVG : IsVertexGenerated A) : IsVertexGenerated B := by
  rcases hEq with ⟨e, hinj, rfl⟩
  have hB : Convex ℝ (e '' A) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    refine ⟨a • x₁ + b • x₂, hA hx₁ hx₂ ha hb hab, ?_⟩
    have h1 := e.apply_lineMap x₁ x₂ b
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h1
    have ha' : a = 1 - b := by linarith
    rw [ha']; exact h1
  rw [isVertexGenerated_iff_mid hB]
  rw [isVertexGenerated_iff_mid hA] at hVG
  rintro _ ⟨z, hz, rfl⟩
  rcases hVG z hz with ⟨v, hv, x, hx, hmid⟩
  refine ⟨e v, (isVertex_image_iff_of_injOn e hinj hv.1).mpr hv, e x, ⟨x, hx, rfl⟩, ?_⟩
  have hlin := e.apply_lineMap x v (1 / 2 : ℝ)
  simp only [AffineMap.lineMap_apply_module] at hlin
  norm_num at hlin
  rw [← hlin, hmid]

private lemma isVertexGenerated_of_isExposedFace {K F : Set E} (hK : Convex ℝ K)
    (hF : IsExposedFace K F) (hVG : IsVertexGenerated K) : IsVertexGenerated F := by
  rcases hF with ⟨hFK, _, φ, hφnn, hF_eq⟩
  have hF_conv : Convex ℝ F := by
    rw [hF_eq]; intro x hx y hy a b ha hb hab
    refine ⟨hK hx.1 hy.1 ha hb hab, ?_⟩
    have hlin := φ.apply_lineMap x y b
    simp only [AffineMap.lineMap_apply_module] at hlin
    have ha' : a = 1 - b := by linarith
    rw [ha', hlin, hx.2, hy.2]; ring
  rw [isVertexGenerated_iff_mid hF_conv]
  rw [isVertexGenerated_iff_mid hK] at hVG
  intro z hz
  rcases hVG z (hFK hz) with ⟨v, hv, x, hx, hmid⟩
  have hφz : φ z = 0 := (hF_eq ▸ hz).2
  have hlin := φ.apply_lineMap x v (1 / 2 : ℝ)
  simp only [AffineMap.lineMap_apply_module] at hlin
  norm_num at hlin
  rw [hmid, hφz] at hlin
  have hφx : φ x = 0 := by linarith [hφnn x hx, hφnn v hv.1]
  have hφv : φ v = 0 := by linarith [hφnn x hx, hφnn v hv.1]
  have hvF : v ∈ F := hF_eq ▸ ⟨hv.1, hφv⟩
  have hxF : x ∈ F := hF_eq ▸ ⟨hx, hφx⟩
  exact ⟨v, ⟨hvF, fun y₁ hy₁ y₂ hy₂ hseg => hv.2 (hFK hy₁) (hFK hy₂) hseg⟩, x, hxF, hmid⟩

private lemma isVertexGenerated_unitCube (d : ℕ) : IsVertexGenerated (unitCube d) := by
  rw [isVertexGenerated_iff_mid (isConvexBody_unitCube d).1]
  intro z hz
  let b : Fin d → Bool := fun i => decide (1 / 2 < z i)
  let v : Fin d → ℝ := cornerVec b
  let x : Fin d → ℝ := fun i => 2 * z i - v i
  have hv_vert : IsVertex (unitCube d) v := by
    refine ⟨cornerVec_mem_unitCube b, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    ext i
    have hi := congrFun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, cornerVec] at hi ⊢
    cases hb : b i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · have h1 := (hy₁ i).1; have h2 := (hy₂ i).1; nlinarith
    · have h1 := (hy₁ i).2; have h2 := (hy₂ i).2; nlinarith
  have hx_mem : x ∈ unitCube d := fun i => by
    simp only [x, v, cornerVec, b, Set.mem_Icc]
    by_cases h : 1 / 2 < z i
    · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]; exact ⟨by linarith, by linarith [(hz i).2]⟩
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact ⟨by linarith [(hz i).1], by linarith⟩
  refine ⟨v, hv_vert, x, hx_mem, ?_⟩
  ext i; simp [x]; ring

private lemma isVertexGenerated_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hVGA : IsVertexGenerated A) (hVGB : IsVertexGenerated B) :
    IsVertexGenerated (A ×ˢ B) := by
  rw [isVertexGenerated_iff_mid (hA.prod hB)]
  rw [isVertexGenerated_iff_mid hA] at hVGA
  rw [isVertexGenerated_iff_mid hB] at hVGB
  rintro ⟨za, zb⟩ ⟨hza, hzb⟩
  rcases hVGA za hza with ⟨va, hva, xa, hxa, hmida⟩
  rcases hVGB zb hzb with ⟨vb, hvb, xb, hxb, hmidb⟩
  have hvab : IsVertex (A ×ˢ B) (va, vb) := ⟨⟨hva.1, hvb.1⟩, fun y₁ hy₁ y₂ hy₂ hseg => by
    rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    exact Prod.ext (hva.2 hy₁.1 hy₂.1 ⟨r₁, r₂, hr₁, hr₂, hr12, congrArg Prod.fst hcomb⟩)
      (hvb.2 hy₁.2 hy₂.2 ⟨r₁, r₂, hr₁, hr₂, hr12, congrArg Prod.snd hcomb⟩)⟩
  exact ⟨(va, vb), hvab, (xa, xb), ⟨hxa, hxb⟩, Prod.ext hmida hmidb⟩

private lemma isVertexGenerated_pi : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)] [∀ i, FiniteDimensional ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)), (∀ i, Convex ℝ (A i)) → (∀ i, IsVertexGenerated (A i)) →
    IsVertexGenerated (Set.pi Set.univ A) := by
  intro n
  induction n with
  | zero =>
    intro F_sp _ _ _ A _ _
    have hconv : Convex ℝ (Set.pi Set.univ A) := fun _ _ _ _ _ _ _ _ _ i _ => Fin.elim0 i
    rw [isVertexGenerated_iff_mid hconv]
    intro z hz
    refine ⟨z, ⟨hz, fun y₁ _ _ _ _ => funext fun i => Fin.elim0 i⟩, z, hz, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro F_sp _ _ _ A hConv hVG
    let e : (F_sp 0 × ((i : Fin n) → F_sp i.succ)) →ₗ[ℝ] ((i : Fin (n + 1)) → F_sp i) :=
      { toFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
        map_add' := fun ⟨x0, xr⟩ ⟨y0, yr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r ⟨x0, xr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have he_inj : Function.Injective e := fun ⟨x0, xr⟩ ⟨y0, yr⟩ hEq =>
      Prod.ext (congrFun hEq 0) (funext fun j => congrFun hEq j.succ)
    have himg : e.toAffineMap '' (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ)) = Set.pi Set.univ A := by
      ext f; constructor
      · rintro ⟨⟨x0, xr⟩, ⟨hx0, hxr⟩, rfl⟩ i _
        refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
      · intro hf
        refine ⟨(f 0, fun j => f j.succ), ⟨hf 0 (Set.mem_univ 0), fun j _ => hf j.succ (Set.mem_univ _)⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hrest_conv : Convex ℝ (Set.pi Set.univ (fun i : Fin n => A i.succ)) :=
      convex_pi fun i _ => hConv i.succ
    have hrest_vg := ih (fun i => F_sp i.succ) (fun i => A i.succ) (fun i => hConv i.succ) (fun i => hVG i.succ)
    exact isVertexGenerated_of_isAffineEquivSet ((hConv 0).prod hrest_conv)
      ⟨e.toAffineMap, fun _ _ _ _ h => he_inj h, himg⟩
      (isVertexGenerated_prod (hConv 0) hrest_conv (hVG 0) hrest_vg)

private lemma intrinsicInterior_prod_subset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} {x : E₁} {y : E₂}
    (hx : x ∈ intrinsicInterior ℝ A) (hy : y ∈ intrinsicInterior ℝ B) :
    (x, y) ∈ intrinsicInterior ℝ (A ×ˢ B) := by
  rcases hx with ⟨⟨x', hx'_span⟩, hx'_int, rfl⟩
  rcases hy with ⟨⟨y', hy'_span⟩, hy'_int, rfl⟩
  rw [mem_interior] at hx'_int hy'_int
  rcases hx'_int with ⟨U₁, hU₁_sub, hU₁_open, hx'_U₁⟩
  rcases hy'_int with ⟨U₂, hU₂_sub, hU₂_open, hy'_U₂⟩
  rw [isOpen_induced_iff] at hU₁_open hU₂_open
  rcases hU₁_open with ⟨V₁, hV₁_open, hV₁_eq⟩
  rcases hU₂_open with ⟨V₂, hV₂_open, hV₂_eq⟩
  have hspan_sub : affineSpan ℝ (A ×ˢ B) ≤ (affineSpan ℝ A).prod (affineSpan ℝ B) := by
    rw [affineSpan_le]; rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨subset_affineSpan ℝ A ha, subset_affineSpan ℝ B hb⟩
  have hxy_A : x' ∈ A := hU₁_sub hx'_U₁
  have hxy_B : y' ∈ B := hU₂_sub hy'_U₂
  refine ⟨⟨(x', y'), subset_affineSpan ℝ _ ⟨hxy_A, hxy_B⟩⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨((↑) : affineSpan ℝ (A ×ˢ B) → E₁ × E₂) ⁻¹' (V₁ ×ˢ V₂), ?_,
    (hV₁_open.prod hV₂_open).preimage continuous_subtype_val, ?_⟩
  · rintro ⟨⟨a, b⟩, hab_span⟩ ⟨haV, hbV⟩
    have hab' := hspan_sub hab_span
    have haA : a ∈ A := hU₁_sub (by rw [← hV₁_eq]; exact haV : (⟨a, hab'.1⟩ : affineSpan ℝ A) ∈ U₁)
    have hbB : b ∈ B := hU₂_sub (by rw [← hV₂_eq]; exact hbV : (⟨b, hab'.2⟩ : affineSpan ℝ B) ∈ U₂)
    exact ⟨haA, hbB⟩
  · exact ⟨by rw [← hV₁_eq] at hx'_U₁; exact hx'_U₁, by rw [← hV₂_eq] at hy'_U₂; exact hy'_U₂⟩

private lemma illuminatesBy_mono_step {K : Set E} (hconv : Convex ℝ K) {x v : E} {s t : ℝ}
    (hx : x ∈ K) (hs : 0 < s) (hst : s ≤ t) (ht : x + t • v ∈ intrinsicInterior ℝ K) :
    x + s • v ∈ intrinsicInterior ℝ K := by
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  rcases ht with ⟨⟨y, hy_span⟩, hy_int, hy_eq⟩
  rw [mem_interior] at hy_int
  rcases hy_int with ⟨U, hU_sub, hU_open, hy_U⟩
  rw [isOpen_induced_iff] at hU_open
  rcases hU_open with ⟨V, hV_open, hV_eq⟩
  let r : ℝ := s / t
  have hr_pos : 0 < r := div_pos hs ht_pos
  have hr_le1 : r ≤ 1 := (div_le_one ht_pos).mpr hst
  have hxs_K : x + s • v ∈ K := by
    have h1 : x + s • v = (1 - r) • x + r • (x + t • v) := by
      have hrt : r * t = s := div_mul_cancel₀ s (ne_of_gt ht_pos)
      rw [smul_add, smul_smul, hrt]; module
    rw [h1]
    exact hconv hx (hy_eq ▸ hU_sub hy_U) (sub_nonneg.mpr hr_le1) (le_of_lt hr_pos) (by ring)
  let f : E → E := fun w => r⁻¹ • (w - (1 - r) • x)
  have hf_cont : Continuous f :=
    continuous_const.smul (continuous_id.sub continuous_const)
  refine ⟨⟨x + s • v, subset_affineSpan ℝ K hxs_K⟩, ?_, rfl⟩
  rw [mem_interior]
  refine ⟨((↑) : affineSpan ℝ K → E) ⁻¹' (f ⁻¹' V), ?_,
    (hV_open.preimage hf_cont).preimage continuous_subtype_val, ?_⟩
  · rintro ⟨w, hw_span⟩ hwV
    have hfw_span : f w ∈ affineSpan ℝ K := by
      have h1 : f w = r⁻¹ • (w - x) + x := by
        simp only [f, smul_sub, sub_smul, one_smul]
        have : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)
        rw [smul_smul, this, one_smul]; abel
      rw [h1, add_comm]
      exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx)
        (Submodule.smul_mem _ _ (sub_mem_vectorSpan_of_mem_affineSpan hw_span (subset_affineSpan ℝ K hx)))
    have hfw_K : f w ∈ K :=
      hU_sub (by rw [← hV_eq]; exact hwV : (⟨f w, hfw_span⟩ : affineSpan ℝ K) ∈ U)
    have hw_eq : w = (1 - r) • x + r • f w := by
      simp only [f, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]; abel
    change w ∈ K
    have hwK : (1 - r) • x + r • f w ∈ K :=
      hconv hx hfw_K (sub_nonneg.mpr hr_le1) (le_of_lt hr_pos) (by ring)
    exact hw_eq.symm ▸ hwK
  · change f (x + s • v) ∈ V
    have hfeq : f (x + s • v) = y := by
      have hy' : y = x + t • v := hy_eq
      rw [hy']; simp only [f]
      have h1 : x + s • v - (1 - r) • x = r • (x + t • v) := by
        have hrt : r * t = s := div_mul_cancel₀ s (ne_of_gt ht_pos)
        rw [smul_add, smul_smul, hrt]; module
      rw [h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos), one_smul]
    rw [hfeq]
    have hyU' : (⟨y, hy_span⟩ : affineSpan ℝ K) ∈ ((↑) : affineSpan ℝ K → E) ⁻¹' V := hV_eq ▸ hy_U
    exact hyU'

private lemma isVertex_of_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : Set E₁} {B : Set E₂} {p : E₁ × E₂} (hp : IsVertex (A ×ˢ B) p) :
    IsVertex A p.1 ∧ IsVertex B p.2 := by
  refine ⟨⟨hp.1.1, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩, ⟨hp.1.2, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩⟩
  · rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have hseg' : p ∈ openSegment ℝ (x₁, p.2) (x₂, p.2) :=
      ⟨r₁, r₂, hr₁, hr₂, hr12, Prod.ext hcomb (by simp only [Prod.smul_snd, Prod.snd_add]; rw [← add_smul, hr12, one_smul])⟩
    have hEq := hp.2 (show (x₁, p.2) ∈ A ×ˢ B from ⟨hx₁, hp.1.2⟩) (show (x₂, p.2) ∈ A ×ˢ B from ⟨hx₂, hp.1.2⟩) hseg'; exact congrArg Prod.fst hEq
  · rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have hseg' : p ∈ openSegment ℝ (p.1, y₁) (p.1, y₂) :=
      ⟨r₁, r₂, hr₁, hr₂, hr12, Prod.ext (by simp only [Prod.smul_fst, Prod.fst_add]; rw [← add_smul, hr12, one_smul]) hcomb⟩
    have hEq := hp.2 (show (p.1, y₁) ∈ A ×ˢ B from ⟨hp.1.1, hy₁⟩) (show (p.1, y₂) ∈ A ×ˢ B from ⟨hp.1.1, hy₂⟩) hseg'; exact congrArg Prod.snd hEq

private lemma illuminates_vertices_of_illuminates_pos {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) {V : Finset E} (hV : Illuminates K (V : Set E)) :
    ∀ x, IsVertex K x → ∃ v ∈ V, IlluminatesBy K v x := by
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim hd
  intro x hx
  have hnot_int : x ∉ intrinsicInterior ℝ K := by
    intro hint
    have hK_eq : K = {x} := by
      ext y; constructor
      · intro hy
        by_contra hne
        have hdir : x - y ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx.1 hy
        obtain ⟨s, hs, hmem⟩ := vg_exists_pos_add_smul_int
          (hPoly.isConvexBody hKne) hx.1 hint hdir
        have hseg : x ∈ openSegment ℝ y (x + s • (x - y)) :=
          ⟨s / (1 + s), 1 / (1 + s), by positivity, by positivity, by field_simp; ring, by
            have ha : s / (1 + s) = (1 / (1 + s)) * s := by ring
            have hb : (1 / (1 + s)) + (1 / (1 + s)) * s = 1 := by field_simp
            calc (s / (1 + s)) • y + (1 / (1 + s)) • (x + s • (x - y))
                = ((1 / (1 + s)) + (1 / (1 + s)) * s) • x + ((s / (1 + s)) - (1 / (1 + s)) * s) • y := by module
              _ = (1 : ℝ) • x + (0 : ℝ) • y := by rw [hb, ha, sub_self]
              _ = x := by simp⟩
        exact hne (hx.2 hy (intrinsicInterior_subset hmem) hseg)
      · rintro rfl; exact hx.1
    have hdim0 : affineDim K = 0 := by
      rw [hK_eq]; simp [affineDim, vectorSpan_singleton]
    omega
  have hx_fr : x ∈ intrinsicFrontier ℝ K := (intrinsicFrontier_eq_sdiff (hPoly.isConvexBody hKne).isClosed).symm ▸ ⟨hx.1, hnot_int⟩
  rcases hV x hx_fr with ⟨v, hv, hil⟩
  exact ⟨v, Finset.mem_coe.mp hv, hil⟩

private lemma illuminates_vertices_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : IsPolytope A) (hB : IsPolytope B)
    {VA : Finset E₁} {VB : Finset E₂}
    (hVA : ∀ x, IsVertex A x → ∃ v ∈ VA, IlluminatesBy A v x)
    (hVB : ∀ y, IsVertex B y → ∃ w ∈ VB, IlluminatesBy B w y) :
    ∀ p, IsVertex (A ×ˢ B) p → ∃ u ∈ VA ×ˢ VB, IlluminatesBy (A ×ˢ B) u p := by
  rintro ⟨x, y⟩ hp
  have ⟨hx, hy⟩ := isVertex_of_prod hp
  rcases hVA x hx with ⟨v, hv, s₁, hs₁, hmem₁⟩
  rcases hVB y hy with ⟨w, hw, s₂, hs₂, hmem₂⟩
  let s : ℝ := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have h1 := illuminatesBy_mono_step hA.convex hx.1 hs (min_le_left s₁ s₂) hmem₁
  have h2 := illuminatesBy_mono_step hB.convex hy.1 hs (min_le_right s₁ s₂) hmem₂
  exact ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, s, hs, intrinsicInterior_prod_subset h1 h2⟩

private lemma exists_finset_illuminates_vertices {K : Set E} (hPoly : IsPolytope K)
    (hKne : K.Nonempty) :
    ∃ V : Finset E, V.card ≤ illuminationNumber K ∧ ∀ x, IsVertex K x → ∃ v ∈ V, IlluminatesBy K v x := by
  by_cases hd : 1 ≤ affineDim K
  · obtain ⟨V, hcard, hV⟩ := exists_finset_illuminates_of_illuminationNumber (hPoly.isConvexBody hKne) hd
    exact ⟨V, le_of_eq hcard, illuminates_vertices_of_illuminates_pos hPoly hd hV⟩
  · have hdim0 : affineDim K = 0 := by omega
    obtain ⟨x₀, hx₀⟩ := hKne
    have hK_eq : K = {x₀} := by
      ext y; constructor
      · intro hy
        have hbot : vectorSpan ℝ K = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        have hsub : y - x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hx₀
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub; exact hsub
      · rintro rfl; exact hx₀
    have hI1 : 1 ≤ illuminationNumber K := by
      simp only [illuminationNumber]
      split_ifs with hfr
      · exfalso
        rcases hfr with ⟨z, hz⟩
        have h1 : intrinsicInterior ℝ K = K := by
          rw [hK_eq]; ext w; simp [intrinsicInterior_singleton]
        have hz' : z ∈ K \ intrinsicInterior ℝ K := (intrinsicFrontier_eq_sdiff (hPoly.isConvexBody ⟨x₀, hx₀⟩).isClosed) ▸ hz
        exact hz'.2 (by rw [h1]; exact hz'.1)
      · exact le_rfl
    refine ⟨{0}, by simpa using hI1, fun x hx => ?_⟩
    refine ⟨0, Finset.mem_singleton_self 0, 1, zero_lt_one, ?_⟩
    have hx_eq : x = x₀ := by rw [hK_eq] at hx; exact hx.1
    subst hx_eq
    rw [smul_zero, add_zero, hK_eq, intrinsicInterior_singleton]; rfl

private lemma one_le_illuminationNumber {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty) :
    1 ≤ illuminationNumber K := by
  simp only [illuminationNumber]
  split_ifs with hfr
  · rcases hfr with ⟨z, hz⟩
    have hne : {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}.Nonempty := by
      have hpos : 1 ≤ affineDim K := by
        by_contra hlt
        have hdim0 : affineDim K = 0 := by omega
        obtain ⟨x₀, hx₀⟩ := hKne
        have hK_eq : K = {x₀} := by
          ext y; constructor
          · intro hy
            have hbot : vectorSpan ℝ K = ⊥ := Submodule.finrank_eq_zero.mp hdim0
            have hsub : y - x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hx₀
            rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub; exact hsub
          · rintro rfl; exact hx₀
        have h1 : intrinsicInterior ℝ K = K := by rw [hK_eq, intrinsicInterior_singleton]
        have hz' : z ∈ K \ intrinsicInterior ℝ K := (intrinsicFrontier_eq_sdiff (hPoly.isConvexBody ⟨x₀, hx₀⟩).isClosed) ▸ hz
        exact hz'.2 (by rw [h1]; exact hz'.1)
      obtain ⟨V, _, hV⟩ := exists_finset_illuminates_of_illuminationNumber (hPoly.isConvexBody hKne) hpos
      exact ⟨V.card, V, le_rfl, hV⟩
    exact Nat.le_of_not_lt fun hlt => by
      have h0 : sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)} = 0 := by omega
      have hmem := Nat.sInf_mem hne
      rw [h0] at hmem
      rcases hmem with ⟨V, hVc, hVi⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at hVc; subst hVc
      rcases hVi z hz with ⟨v, hv, _⟩; exact False.elim (by simpa using hv)
  · exact le_rfl

private lemma illuminationNumber_prod_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : IsPolytope A) (hB : IsPolytope B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    illuminationNumber (A ×ˢ B) ≤ illuminationNumber A * illuminationNumber B := by
  obtain ⟨VA, hVA_card, hVA⟩ := exists_finset_illuminates_vertices hA hAne
  obtain ⟨VB, hVB_card, hVB⟩ := exists_finset_illuminates_vertices hB hBne
  have hAB_poly := isPolytope_prod hA hB
  have hAB_illum : Illuminates (A ×ˢ B) (((VA ×ˢ VB : Finset (E₁ × E₂)) : Set (E₁ × E₂))) :=
    illuminates_of_vertices hAB_poly (fun x hx => by
      rcases illuminates_vertices_prod hA hB hVA hVB x hx with ⟨u, hu, hil⟩
      exact ⟨u, Finset.mem_coe.mpr hu, hil⟩)
  by_cases hfr : (intrinsicFrontier ℝ (A ×ˢ B)).Nonempty
  · calc illuminationNumber (A ×ˢ B) ≤ (VA ×ˢ VB).card := illuminationNumber_le_of_illuminates hfr hAB_illum
      _ = VA.card * VB.card := Finset.card_product _ _
      _ ≤ illuminationNumber A * illuminationNumber B := Nat.mul_le_mul hVA_card hVB_card
  · have hEq1 : illuminationNumber (A ×ˢ B) = 1 := by simp [illuminationNumber, hfr]
    rw [hEq1]
    have h1 := one_le_illuminationNumber hA hAne
    have h2 := one_le_illuminationNumber hB hBne
    nlinarith

private lemma antipodal_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : Set E₁} {B : Set E₂} {SA : Finset E₁} {SB : Finset E₂}
    (hSA_sub : (SA : Set E₁) ⊆ A) (hSB_sub : (SB : Set E₂) ⊆ B)
    (hSA_anti : ∀ x ∈ SA, ∀ y ∈ SA, x ≠ y → AreAntipodal A x y)
    (hSB_anti : ∀ x ∈ SB, ∀ y ∈ SB, x ≠ y → AreAntipodal B x y) :
    ((SA ×ˢ SB : Finset (E₁ × E₂)) : Set (E₁ × E₂)) ⊆ A ×ˢ B ∧
    (∀ p ∈ SA ×ˢ SB, ∀ q ∈ SA ×ˢ SB, p ≠ q → AreAntipodal (A ×ˢ B) p q) := by
  refine ⟨fun ⟨x, y⟩ hxy => ?_, fun ⟨x₁, y₁⟩ hp ⟨x₂, y₂⟩ hq hne => ?_⟩
  · rcases Finset.mem_product.mp (Finset.mem_coe.mp hxy) with ⟨hx, hy⟩
    exact ⟨hSA_sub hx, hSB_sub hy⟩
  · rcases Finset.mem_product.mp hp with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hq with ⟨hx₂, hy₂⟩
    by_cases hx : x₁ ≠ x₂
    · rcases hSA_anti x₁ hx₁ x₂ hx₂ hx with ⟨hx₁A, hx₂A, ℓ, hℓ, hlt⟩
      exact ⟨⟨hx₁A, hSB_sub hy₁⟩, ⟨hx₂A, hSB_sub hy₂⟩, ℓ.comp (LinearMap.fst ℝ E₁ E₂),
        fun ⟨u, _⟩ ⟨hu, _⟩ => hℓ u hu, hlt⟩
    · push Not at hx
      have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
      rcases hSB_anti y₁ hy₁ y₂ hy₂ hy with ⟨hy₁B, hy₂B, ℓ, hℓ, hlt⟩
      exact ⟨⟨hSA_sub hx₁, hy₁B⟩, ⟨hSA_sub hx₂, hy₂B⟩, ℓ.comp (LinearMap.snd ℝ E₁ E₂),
        fun ⟨_, v⟩ ⟨_, hv⟩ => hℓ v hv, hlt⟩

private lemma antipodal_pi : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)) (S : ∀ i, Finset (F_sp i)),
    (∀ i, (S i : Set (F_sp i)) ⊆ A i) →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → AreAntipodal (A i) x y) →
    ∃ T : Finset (∀ i, F_sp i), T.card = ∏ i : Fin n, (S i).card ∧
      (T : Set (∀ i, F_sp i)) ⊆ Set.pi Set.univ A ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → AreAntipodal (Set.pi Set.univ A) p q := by
  intro n F_sp _ _ A S hsub hanti
  classical
  refine ⟨Fintype.piFinset S, Fintype.card_piFinset S, ?_, ?_⟩
  · intro f hf i _
    exact hsub i (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hf) i)
  · intro f hf g hg hne
    have hex : ∃ i : Fin n, f i ≠ g i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    rcases hanti i (f i) (Fintype.mem_piFinset.mp hf i) (g i) (Fintype.mem_piFinset.mp hg i) hi with
      ⟨_, _, ℓ, hℓ, hlt⟩
    refine ⟨fun j _ => hsub j (Fintype.mem_piFinset.mp hf j),
      fun j _ => hsub j (Fintype.mem_piFinset.mp hg j),
      ℓ.comp (LinearMap.proj i), fun h hh => hℓ (h i) (hh i (Set.mem_univ i)), hlt⟩

private lemma diagCubeQuotient_antipodal {k : ℕ} (hk : 3 ≤ k) :
    ∃ A : Finset (diagCubeQuotientSpace k), A.card = Nat.choose k (k / 2) ∧
      (A : Set (diagCubeQuotientSpace k)) ⊆ diagCubeQuotient k ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (diagCubeQuotient k) x y := by
  classical
  have hk1 : 1 ≤ k := by omega
  let mid : Finset (Finset (Fin k)) := Finset.powersetCard (k / 2) Finset.univ
  have hmid_card : mid.card = Nat.choose k (k / 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn (diagVert (k := k)) (mid : Set (Finset (Fin k))) := by
    intro J₁ hJ₁ J₂ hJ₂ hEq
    have hc1 : J₁.card = k / 2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hJ₁)).2
    have hc2 : J₂.card = k / 2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hJ₂)).2
    rw [diagVert, diagVert, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      diagLine, Submodule.mem_span_singleton] at hEq
    rcases hEq with ⟨c, hc⟩
    have hc0 : c = 0 := by
      by_contra hc_ne
      by_cases hc_pos : 0 < c
      · -- c > 0 forces ∀ i, i ∈ J₁ ∧ i ∉ J₂, impossible since J₂.card = k/2 ≥ 1
        have hJ₂_ne : J₂.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hJ₂_ne
        have hci := congrFun hc i
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, hi, ↓reduceIte] at hci
        by_cases h1 : i ∈ J₁ <;> simp [h1] at hci <;> linarith
      · have hc_neg : c < 0 := lt_of_le_of_ne (le_of_not_gt hc_pos) hc_ne
        have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hJ₁_ne
        have hci := congrFun hc i
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, hi, ↓reduceIte] at hci
        by_cases h2 : i ∈ J₂ <;> simp [h2] at hci <;> linarith
    subst hc0
    ext i
    have hci := congrFun hc i
    simp only [zero_smul, Pi.zero_apply, Pi.sub_apply] at hci
    by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp [h1, h2] at hci ⊢
  refine ⟨mid.image diagVert, by rw [Finset.card_image_of_injOn hinj, hmid_card], ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨J, _, rfl⟩
    exact ⟨fun i => if i ∈ J then 1 else 0, fun i => by by_cases h : i ∈ J <;> simp [h], rfl⟩
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨J₁, hJ₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨J₂, hJ₂, rfl⟩
    have hc1 : J₁.card = k / 2 := (Finset.mem_powersetCard.mp hJ₁).2
    have hc2 : J₂.card = k / 2 := (Finset.mem_powersetCard.mp hJ₂).2
    have hJne : J₁ ≠ J₂ := fun h => hne (by rw [h])
    have hex1 : ∃ j₀ ∈ J₁, j₀ ∉ J₂ := by
      by_contra hnot; push Not at hnot
      exact hJne (Finset.eq_of_subset_of_card_le hnot (by omega))
    have hex2 : ∃ i₀ ∈ J₂, i₀ ∉ J₁ := by
      by_contra hnot; push Not at hnot
      exact hJne (Finset.eq_of_subset_of_card_le hnot (by omega)).symm
    rcases hex1 with ⟨j₀, hj₀1, hj₀2⟩
    rcases hex2 with ⟨i₀, hi₀2, hi₀1⟩
    let ℓ₀ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x i₀ - x j₀, map_add' := fun x y => by change (x i₀ + y i₀) - (x j₀ + y j₀) = (x i₀ - x j₀) + (y i₀ - y j₀); ring, map_smul' := fun r x => by change (r * x i₀) - (r * x j₀) = r * (x i₀ - x j₀); ring }
    have hker : diagLine k ≤ LinearMap.ker ℓ₀ := by
      intro w hw; rw [diagLine, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩; rw [LinearMap.mem_ker]; change c * 1 - c * 1 = 0; ring
    let ℓ : diagCubeQuotientSpace k →ₗ[ℝ] ℝ := (diagLine k).liftQ ℓ₀ hker
    have hℓ_eval : ∀ w : Fin k → ℝ, ℓ ((diagLine k).mkQ w) = w i₀ - w j₀ := fun _ => rfl
    have h1 : ℓ (diagVert J₁) = -1 := by rw [diagVert, hℓ_eval]; simp [hi₀1, hj₀1]
    have h2 : ℓ (diagVert J₂) = 1 := by rw [diagVert, hℓ_eval]; simp [hi₀2, hj₀2]
    refine ⟨⟨fun i => if i ∈ J₁ then 1 else 0, fun i => by by_cases h : i ∈ J₁ <;> simp [h], rfl⟩,
      ⟨fun i => if i ∈ J₂ then 1 else 0, fun i => by by_cases h : i ∈ J₂ <;> simp [h], rfl⟩,
      ℓ, fun z hz => ?_, by linarith⟩
    obtain ⟨w, rfl⟩ := (diagLine k).mkQ_surjective z
    have hdiff := (mem_diagCubeQuotient_iff hk1 w).mp hz
    rw [hℓ_eval, h1, h2]
    exact ⟨by linarith [hdiff j₀ i₀], hdiff i₀ j₀⟩

private lemma diagCubeQuotient_illumination {k : ℕ} (hk : 3 ≤ k) :
    ∃ V : Finset (diagCubeQuotientSpace k), V.card ≤ Nat.choose k (k / 2) ∧
      Illuminates (diagCubeQuotient k) (V : Set (diagCubeQuotientSpace k)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨chains, hlen, hchains, hcov⟩ := exists_symmetric_chain_decomp k
  let dirOf : List (Finset (Fin k)) → diagCubeQuotientSpace k := fun C =>
    (diagLine k).mkQ (fun i : Fin k => -((C.filter (fun J => i ∈ J)).length : ℝ))
  let V : Finset (diagCubeQuotientSpace k) := (chains.map dirOf).toFinset
  refine ⟨V, ?_, ?_⟩
  · calc V.card ≤ (chains.map dirOf).length := List.toFinset_card_le _
      _ = chains.length := List.length_map _
      _ = Nat.choose k (k / 2) := hlen
  · refine illuminates_of_vertices (isPolytope_diagCubeQuotient k) ?_
    intro z hz
    rcases (isVertex_diagCubeQuotient_iff hk2 z).mp hz with ⟨J, _, _, rfl⟩
    obtain ⟨C, hC_mem, hJC⟩ := hcov J
    rcases hchains C hC_mem with ⟨hneC, hpairC⟩
    refine ⟨dirOf C, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hC_mem)), ?_⟩
    let t : ℝ := 1 / (2 * ((C.length : ℝ) + 1))
    have ht_pos : 0 < t := by positivity
    refine ⟨t, ht_pos, ?_⟩
    dsimp only [dirOf]; rw [diagVert, ← map_smul, ← map_add, mem_intrinsicInterior_diagCubeQuotient_iff hk1]
    intro i j
    set ci : ℕ := (C.filter (fun A => i ∈ A)).length
    set cj : ℕ := (C.filter (fun A => j ∈ A)).length
    have hci_le : (ci : ℝ) ≤ (C.length : ℝ) := Nat.cast_le.mpr (List.length_filter_le _ _)
    have hcj_le : (cj : ℝ) ≤ (C.length : ℝ) := Nat.cast_le.mpr (List.length_filter_le _ _)
    have htC : t * (C.length : ℝ) < 1 / 2 := by
      dsimp only [t]
      have hpos : (0 : ℝ) < 2 * ((C.length : ℝ) + 1) := by positivity
      rw [one_div, inv_mul_lt_iff₀ hpos]; linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · simp only [hi, hj, ↓reduceIte]
      have hdiff : (cj : ℝ) - (ci : ℝ) ≤ (C.length : ℝ) := by linarith
      nlinarith
    · -- i ∈ J, j ∉ J: every A ∈ C containing j satisfies J ⊂ A hence i ∈ A, AND J ∈ filter i \ filter j!
      simp only [hi, hj, ↓reduceIte]
      have hlt_nat : cj < ci := by
        have hchain_sub : ∀ A ∈ C, j ∈ A → i ∈ A := fun A hAC hjA => by
          by_cases hAJ : A = J
          · subst hAJ; exact absurd hjA hj
          · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hAC
            obtain ⟨q, hq, hqJ⟩ := List.mem_iff_getElem.mp hJC
            have hpq : p ≠ q := fun h => hAJ (by subst h; exact hqJ)
            rcases lt_or_gt_of_ne hpq with hlt | hgt
            · have hsub := (List.pairwise_iff_getElem.mp hpairC p q hp hq hlt).subset
              exact absurd (hsub hjA) (hqJ.symm ▸ hj)
            · have hsub := (List.pairwise_iff_getElem.mp hpairC q p hq hp hgt).subset
              exact hsub (hqJ ▸ hi)
        have hlen_lt : ∀ (L : List (Finset (Fin k))),
            (∀ A ∈ L, j ∈ A → i ∈ A) → (∃ A ∈ L, i ∈ A ∧ j ∉ A) →
            (L.filter (fun A => j ∈ A)).length < (L.filter (fun A => i ∈ A)).length := by
          intro L
          induction L with
          | nil => rintro _ ⟨_, h, _⟩; exact False.elim (List.not_mem_nil h)
          | cons hd tl ih =>
            intro himp hex
            have himp_tl : ∀ A ∈ tl, j ∈ A → i ∈ A := fun A hA => himp A (List.mem_cons_of_mem _ hA)
            have hle_tl : (tl.filter (fun A => j ∈ A)).length ≤ (tl.filter (fun A => i ∈ A)).length := by
              have hgen : ∀ M : List (Finset (Fin k)), (∀ A ∈ M, j ∈ A → i ∈ A) →
                  (M.filter (fun A => j ∈ A)).length ≤ (M.filter (fun A => i ∈ A)).length := by
                intro M; induction M with
                | nil => intro _; simp
                | cons a as ihas =>
                  intro hM; simp only [List.filter_cons]
                  have hrec := ihas fun A hA => hM A (List.mem_cons_of_mem a hA)
                  by_cases hja : j ∈ a
                  · have hia : i ∈ a := hM a List.mem_cons_self hja
                    simp only [hja, hia, decide_true, ↓reduceIte, List.length_cons]; omega
                  · by_cases hia : i ∈ a
                    · simp only [hja, hia, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                    · simp only [hja, hia, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hrec
              exact hgen tl himp_tl
            simp only [List.filter_cons]
            by_cases hjhd : j ∈ hd
            · have hihd : i ∈ hd := himp hd (List.mem_cons_self) hjhd
              have hex_tl : ∃ A ∈ tl, i ∈ A ∧ j ∉ A := by
                rcases hex with ⟨A, hA, hiA, hjA⟩
                rcases List.mem_cons.mp hA with rfl | hAtl
                · exact absurd hjhd hjA
                · exact ⟨A, hAtl, hiA, hjA⟩
              simp [hjhd, hihd]; exact ih himp_tl hex_tl
            · by_cases hihd : i ∈ hd
              · simp only [hjhd, decide_false, Bool.false_eq_true, ↓reduceIte, hihd, decide_true, List.length_cons]; exact Nat.lt_succ_of_le hle_tl
              · have hex_tl : ∃ A ∈ tl, i ∈ A ∧ j ∉ A := by
                  rcases hex with ⟨A, hA, hiA, hjA⟩
                  rcases List.mem_cons.mp hA with rfl | hAtl
                  · exact absurd hiA hihd
                  · exact ⟨A, hAtl, hiA, hjA⟩
                simp [hjhd, hihd]; exact ih himp_tl hex_tl
        exact hlen_lt C hchain_sub ⟨J, hJC, hi, hj⟩
      have hlt_real : (cj : ℝ) < (ci : ℝ) := Nat.cast_lt.mpr hlt_nat
      nlinarith
    · simp only [hi, hj, ↓reduceIte]
      have hdiff : (cj : ℝ) - (ci : ℝ) ≤ (C.length : ℝ) := by linarith
      nlinarith
    · simp only [hi, hj, ↓reduceIte]
      have hdiff : (cj : ℝ) - (ci : ℝ) ≤ (C.length : ℝ) := by linarith
      nlinarith

/-! ### Part 5b: Classification of Vertex-Generated Three-Level Polygons (`lemma_4_4`) -/

private lemma isAffineEquivSet_hexagon_Z3 :
    IsAffineEquivSet
      (convexHull ℝ ({(![0, 0] : Fin 2 → ℝ), ![1, 0], ![2, 1], ![2, 2], ![1, 2], ![0, 1]} : Set (Fin 2 → ℝ)))
      (diagCubeQuotient 3) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 - x 2, x 1 - x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hker : diagLine 3 ≤ LinearMap.ker L := by
    rw [diagLine, Submodule.span_le]; rintro _ rfl
    change L (fun _ => 1) = 0; ext i; fin_cases i <;> simp [L]
  let Lq : diagCubeQuotientSpace 3 →ₗ[ℝ] (Fin 2 → ℝ) := (diagLine 3).liftQ L hker
  have hLq_inj : Function.Injective Lq := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : L x = 0 := hq
    have h00 := congrFun h0 0; have h01 := congrFun h0 1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h00 h01
    rw [Submodule.Quotient.mk_eq_zero, diagLine, Submodule.mem_span_singleton]
    refine ⟨x 2, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  let eZ : diagCubeQuotientSpace 3 →ᵃ[ℝ] (Fin 2 → ℝ) :=
    Lq.toAffineMap + AffineMap.const ℝ _ ![1, 1]
  have heZ_inj : Function.Injective eZ := fun q₁ q₂ h => hLq_inj (add_right_cancel h)
  have heZ_img : eZ '' diagCubeQuotient 3 =
      convexHull ℝ ({(![0, 0] : Fin 2 → ℝ), ![1, 0], ![2, 1], ![2, 2], ![1, 2], ![0, 1]} : Set (Fin 2 → ℝ)) := by
    let S : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ y 0 ≤ 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2 ∧ -1 ≤ y 0 - y 1 ∧ y 0 - y 1 ≤ 1}
    have himg_eq_S : eZ '' diagCubeQuotient 3 = S := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        have he0 : eZ ((diagLine 3).mkQ x) 0 = x 0 - x 2 + 1 := rfl
        have he1 : eZ ((diagLine 3).mkQ x) 1 = x 1 - x 2 + 1 := rfl
        refine ⟨by linarith [h0.1, h2.2], by linarith [h0.2, h2.1], by linarith [h1.1, h2.2],
          by linarith [h1.2, h2.1], by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
      · rintro ⟨hy0, hy02, hy1, hy12, hd1, hd2⟩
        let t : ℝ := max (max 0 (1 - y 0)) (1 - y 1)
        have ht0 : 0 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
        have ht1 : t ≤ 1 := max_le (max_le zero_le_one (by linarith)) (by linarith)
        let x : Fin 3 → ℝ := ![y 0 - 1 + t, y 1 - 1 + t, t]
        have hx : x ∈ unitCube 3 := fun i => by
          fin_cases i
          · refine ⟨?_, ?_⟩
            · have : 1 - y 0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
              change 0 ≤ y 0 - 1 + t; linarith
            · have : t ≤ 2 - y 0 := max_le (max_le (by linarith) (by linarith)) (by linarith)
              change y 0 - 1 + t ≤ 1; linarith
          · refine ⟨?_, ?_⟩
            · have : 1 - y 1 ≤ t := le_max_right _ _
              change 0 ≤ y 1 - 1 + t; linarith
            · have : t ≤ 2 - y 1 := max_le (max_le (by linarith) (by linarith)) (by linarith)
              change y 1 - 1 + t ≤ 1; linarith
          · exact ⟨ht0, ht1⟩
        refine ⟨(diagLine 3).mkQ x, ⟨x, hx, rfl⟩, ?_⟩
        ext i; fin_cases i <;>
          simp [eZ, Lq, L, x]
    rw [himg_eq_S]
    apply Set.Subset.antisymm
    · intro y ⟨hy0, hy02, hy1, hy12, hd1, hd2⟩
      let V6 : Set (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![2, 1], ![2, 2], ![1, 2], ![0, 1]}
      have hconv := convex_convexHull ℝ V6
      have h00 : (![0, 0] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h10 : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h21 : (![2, 1] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h22 : (![2, 2] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h12 : (![1, 2] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h01 : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := subset_convexHull ℝ V6 (by simp [V6])
      have h11 : (![1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ V6 := by
        have hEq : (![1, 1] : Fin 2 → ℝ) = (1 / 2 : ℝ) • ![0, 0] + (1 / 2 : ℝ) • ![2, 2] := by
          ext i; fin_cases i <;> norm_num
        rw [hEq]; exact hconv h00 h22 (by norm_num) (by norm_num) (by norm_num)
      -- Decompose S into 6 triangles around center (1, 1)!
      have htri : ∀ (a b c : Fin 2 → ℝ) (wa wb wc : ℝ),
          a ∈ convexHull ℝ V6 → b ∈ convexHull ℝ V6 → c ∈ convexHull ℝ V6 →
          0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = 1 →
          wa • a + wb • b + wc • c = y → y ∈ convexHull ℝ V6 := fun a b c wa wb wc ha hb hc hwa hwb hwc hsum hEq => by
        rw [← hEq]
        by_cases hbc : wb + wc = 0
        · have hwb0 : wb = 0 := by linarith
          have hwc0 : wc = 0 := by linarith
          have hwa1 : wa = 1 := by linarith
          simpa [hwa1, hwb0, hwc0] using ha
        · have hpos : 0 < wb + wc := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
          have hbc_mem : (wb / (wb + wc)) • b + (wc / (wb + wc)) • c ∈ convexHull ℝ V6 :=
            hconv hb hc (div_nonneg hwb (le_of_lt hpos)) (div_nonneg hwc (le_of_lt hpos)) (by field_simp)
          have hcomb : wa • a + wb • b + wc • c = wa • a + (wb + wc) • ((wb / (wb + wc)) • b + (wc / (wb + wc)) • c) := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
          rw [hcomb]; exact hconv ha hbc_mem hwa (le_of_lt hpos) (by linarith)
      by_cases hxy : y 1 ≤ y 0
      · by_cases hy1_1 : y 1 ≤ 1
        · by_cases hy0_1 : y 0 ≤ 1
          · exact htri ![0, 0] ![1, 0] ![1, 1] (1 - y 0) (y 0 - y 1) (y 1) h00 h10 h11
              (by linarith) (by linarith) hy1 (by ring) (by ext i; fin_cases i <;> simp <;> ring)
          · exact htri ![1, 0] ![2, 1] ![1, 1] (1 - y 1) (y 0 - 1) (1 + y 1 - y 0) h10 h21 h11
              (by linarith) (by linarith) (by linarith) (by ring) (by ext i; fin_cases i <;> simp <;> ring)
        · exact htri ![2, 1] ![2, 2] ![1, 1] (y 0 - y 1) (y 1 - 1) (2 - y 0) h21 h22 h11
            (by linarith) (by linarith) (by linarith) (by ring) (by ext i; fin_cases i <;> simp <;> ring)
      · push Not at hxy
        by_cases hy0_1 : y 0 ≤ 1
        · by_cases hy1_1 : y 1 ≤ 1
          · exact htri ![0, 0] ![0, 1] ![1, 1] (1 - y 1) (y 1 - y 0) (y 0) h00 h01 h11
              (by linarith) (by linarith) hy0 (by ring) (by ext i; fin_cases i <;> simp <;> ring)
          · exact htri ![0, 1] ![1, 2] ![1, 1] (1 - y 0) (y 1 - 1) (1 + y 0 - y 1) h01 h12 h11
              (by linarith) (by linarith) (by linarith) (by ring) (by ext i; fin_cases i <;> simp <;> ring)
        · exact htri ![1, 2] ![2, 2] ![1, 1] (y 1 - y 0) (y 0 - 1) (2 - y 1) h12 h22 h11
            (by linarith) (by linarith) (by linarith) (by ring) (by ext i; fin_cases i <;> simp <;> ring)
    · refine convexHull_min ?_ ?_
      · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
      · intro a ha b hb r s hr hs hrs
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
          nlinarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
            hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
  exact isAffineEquivSet_symm ⟨eZ, heZ_inj.injOn, heZ_img⟩

private lemma polygon_vertices_on_line_le_two {Q : Set (Fin 2 → ℝ)} (hPoly : IsPolytope Q)
    (φ : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (hφ_nz : φ.linear ≠ 0) (c : ℝ) :
    ({v | IsVertex Q v ∧ φ v = c}).ncard ≤ 2 := by
  classical
  have hfin : {v | IsVertex Q v ∧ φ v = c}.Finite := by
    rcases hPoly with ⟨S, rfl⟩
    exact S.finite_toSet.subset (fun _ h => extremePoints_convexHull_subset h.1)
  by_contra hgt; push Not at hgt
  let T := hfin.toFinset
  have hT_card : 3 ≤ T.card := by
    have := Set.ncard_coe_finset T
    have hEq : (T : Set (Fin 2 → ℝ)) = {v | IsVertex Q v ∧ φ v = c} := hfin.coe_toFinset
    rw [hEq] at this; omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have h3ne : (T.erase v₁ |>.erase v₂).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv₂⟩), Finset.card_erase_of_mem hv₁]; omega)
  obtain ⟨v₃, hv₃⟩ := h3ne
  have hv32 : v₃ ≠ v₂ := (Finset.mem_erase.mp hv₃).1
  have hv31 : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).1
  have hv₃T : v₃ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃).2).2
  have h1 := hfin.mem_toFinset.mp hv₁
  have h2 := hfin.mem_toFinset.mp hv₂
  have h3 := hfin.mem_toFinset.mp hv₃T
  -- Construct linear functional ψ : (Fin 2 → ℝ) → ℝ injective on {φ = c}!
  let α : ℝ := φ.linear ![1, 0]
  let β : ℝ := φ.linear ![0, 1]
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h0; push Not at h0; apply hφ_nz; apply LinearMap.ext; intro u
    have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hu, map_add, map_smul, map_smul]; change u 0 • α + u 1 • β = 0; rw [h0.1, h0.2]; simp
  let ψ : (Fin 2 → ℝ) → ℝ := fun u => -β * u 0 + α * u 1
  have hφ_eval : ∀ u : Fin 2 → ℝ, φ.linear u = α * u 0 + β * u 1 := fun u => by
    have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hψ_inj : ∀ u w : Fin 2 → ℝ, φ u = c → φ w = c → ψ u = ψ w → u = w := fun u w hu hw hψ => by
    have hdiff : φ.linear (u - w) = 0 := by
      have := φ.linear_apply_vsub u w; simp only [vsub_eq_sub, hu, hw, sub_self] at this; exact this
    rw [hφ_eval] at hdiff; simp only [Pi.sub_apply] at hdiff
    have hdψ : -β * (u 0 - w 0) + α * (u 1 - w 1) = 0 := by dsimp only [ψ] at hψ; linarith
    have hsq : α * α + β * β ≠ 0 := by
      rcases hαβ with h | h
      · have : 0 < α * α := mul_self_pos.mpr h; nlinarith [mul_self_nonneg β]
      · have : 0 < β * β := mul_self_pos.mpr h; nlinarith [mul_self_nonneg α]
    have hx0 : (α * α + β * β) * (u 0 - w 0) = 0 := by linear_combination α * hdiff - β * hdψ
    have hy0 : (α * α + β * β) * (u 1 - w 1) = 0 := by linear_combination β * hdiff + α * hdψ
    have hu0 : u 0 - w 0 = 0 := (mul_eq_zero.mp hx0).resolve_left hsq
    have hu1 : u 1 - w 1 = 0 := (mul_eq_zero.mp hy0).resolve_left hsq
    ext i; fin_cases i <;> [exact sub_eq_zero.mp hu0; exact sub_eq_zero.mp hu1]
  have hmid_contra : ∀ a b d : Fin 2 → ℝ,
      (IsVertex Q a ∧ φ a = c) → (IsVertex Q b ∧ φ b = c) → (IsVertex Q d ∧ φ d = c) →
      ψ a < ψ b → ψ b < ψ d → False := fun a b d ha hb hd hab hbd => by
    let lam : ℝ := (ψ b - ψ a) / (ψ d - ψ a)
    have hpos : 0 < ψ d - ψ a := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hpos
    have hlam1 : lam < 1 := (div_lt_one hpos).mpr (by linarith)
    let m : Fin 2 → ℝ := (1 - lam) • a + lam • d
    have hφm : φ m = c := by
      have hm_line : m = AffineMap.lineMap a d lam := by rw [AffineMap.lineMap_apply_module]
      rw [hm_line, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ha.2, hd.2]; ring
    have hψm : ψ m = ψ b := by
      have hlin : ψ m = (1 - lam) * ψ a + lam * ψ d := by
        dsimp only [ψ, m]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]; dsimp only [lam]; field_simp [ne_of_gt hpos]; ring
    have hmb : m = b := hψ_inj m b hφm hb.2 hψm
    have hseg : b ∈ openSegment ℝ a d := ⟨1 - lam, lam, sub_pos.mpr hlam1, hlam0, by ring, hmb⟩
    have ha_eq_b := hb.1.2 ha.1.1 hd.1.1 hseg
    rw [ha_eq_b] at hab; exact lt_irrefl _ hab
  have h12 : ψ v₁ ≠ ψ v₂ := fun h => hv12 (hψ_inj v₁ v₂ h1.2 h2.2 h)
  have h13 : ψ v₁ ≠ ψ v₃ := fun h => hv31 (hψ_inj v₃ v₁ h3.2 h1.2 h.symm)
  have h23 : ψ v₂ ≠ ψ v₃ := fun h => hv32 (hψ_inj v₃ v₂ h3.2 h2.2 h.symm)
  rcases lt_or_gt_of_ne h12 with h12' | h21'
  · rcases lt_or_gt_of_ne h13 with h13' | h31'
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact hmid_contra v₁ v₂ v₃ h1 h2 h3 h12' h23'
      · exact hmid_contra v₁ v₃ v₂ h1 h3 h2 h13' h32'
    · exact hmid_contra v₃ v₁ v₂ h3 h1 h2 h31' h12'
  · rcases lt_or_gt_of_ne h23 with h23' | h32'
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · exact hmid_contra v₂ v₁ v₃ h2 h1 h3 h21' h13'
      · exact hmid_contra v₂ v₃ v₁ h2 h3 h1 h23' h31'
    · exact hmid_contra v₃ v₂ v₁ h3 h2 h1 h32' h21'

private lemma polygon_middle_layer_le_one {Q : Set (Fin 2 → ℝ)} (hPoly : IsPolytope Q)
    (h00 : (![0, 0] : Fin 2 → ℝ) ∈ Q) (h01 : (![0, 1] : Fin 2 → ℝ) ∈ Q)
    (hx_nn : ∀ x ∈ Q, 0 ≤ x 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ({v | IsVertex Q v ∧ v 1 = c}).ncard ≤ 1 := by
  classical
  have hfin : {v | IsVertex Q v ∧ v 1 = c}.Finite := by
    rcases hPoly with ⟨S, rfl⟩
    exact S.finite_toSet.subset (fun _ h => extremePoints_convexHull_subset h.1)
  by_contra hgt; push Not at hgt
  let T := hfin.toFinset
  have hT2 : 1 < T.card := by
    have := Set.ncard_coe_finset T
    rw [hfin.coe_toFinset] at this; omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hT2
  have h1 := hfin.mem_toFinset.mp hv₁
  have h2 := hfin.mem_toFinset.mp hv₂
  have h0c_mem : (![0, c] : Fin 2 → ℝ) ∈ Q := by
    have hEq : (![0, c] : Fin 2 → ℝ) = (1 - c) • ![0, 0] + c • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hEq]; exact hPoly.convex h00 h01 (by linarith) (le_of_lt hc0) (by ring)
  have h0c_notV : ¬ IsVertex Q ![0, c] := fun hv => by
    have hseg : (![0, c] : Fin 2 → ℝ) ∈ openSegment ℝ ![0, 0] ![0, 1] :=
      ⟨1 - c, c, sub_pos.mpr hc1, hc0, by ring, by ext i; fin_cases i <;> simp⟩
    have hEq := hv.2 h00 h01 hseg
    have := congrFun hEq 1; simp at this; linarith
  have hx1_pos : 0 < v₁ 0 := lt_of_le_of_ne (hx_nn v₁ h1.1.1) fun h0 => h0c_notV (by
    have : v₁ = ![0, c] := by ext i; fin_cases i <;> [exact h0.symm; exact h1.2]
    rw [← this]; exact h1.1)
  have hx2_pos : 0 < v₂ 0 := lt_of_le_of_ne (hx_nn v₂ h2.1.1) fun h0 => h0c_notV (by
    have : v₂ = ![0, c] := by ext i; fin_cases i <;> [exact h0.symm; exact h2.2]
    rw [← this]; exact h2.1)
  have hne_x : v₁ 0 ≠ v₂ 0 := fun h0 => hv12 (by ext i; fin_cases i; exact h0; change v₁ 1 = v₂ 1; rw [h1.2, h2.2])
  have hkill : ∀ u w : Fin 2 → ℝ, IsVertex Q u → u 1 = c → w ∈ Q → w 1 = c → 0 < u 0 → u 0 < w 0 → False :=
    fun u w hu hu1 hw hw1 hu0 huw => by
      let lam := u 0 / w 0
      have hlam0 : 0 < lam := div_pos hu0 (by linarith)
      have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr huw
      have hseg : u ∈ openSegment ℝ ![0, c] w :=
        ⟨1 - lam, lam, sub_pos.mpr hlam1, hlam0, by ring, by
          ext i; fin_cases i
          · simp [lam, div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < w 0))]
          · simp [hu1, hw1]; ring⟩
      have hEq := hu.2 h0c_mem hw hseg
      have := congrFun hEq 0; simp at this; linarith
  rcases lt_or_gt_of_ne hne_x with hlt | hgt'
  · exact hkill v₁ v₂ h1.1 h1.2 h2.1.1 h2.2 hx1_pos hlt
  · exact hkill v₂ v₁ h2.1 h2.2 h1.1.1 h1.2 hx2_pos hgt'

/-- Every 2D polytope `P ⊆ Fin 2 → ℝ` has a vertex `v₀` incident to two distinct facets, so an
affine equivalence maps `P` to a 2D polytope `Q ⊆ Fin 2 → ℝ` in the first quadrant with facets
on `y = 0` (`[(0,0),(1,0)]`) and `x = 0` (`[(0,0),(0,1)]`). -/
private lemma polygon_normalize_first_quadrant {P : Set (Fin 2 → ℝ)} (hPoly : IsPolytope P)
    (hdim : affineDim P = 2) :
    ∃ Q : Set (Fin 2 → ℝ), IsAffineEquivSet P Q ∧
      IsPolytope Q ∧ affineDim Q = 2 ∧
      IsVertex Q ![0, 0] ∧ IsVertex Q ![1, 0] ∧ IsVertex Q ![0, 1] ∧
      (∀ x ∈ Q, 0 ≤ x 0 ∧ 0 ≤ x 1) ∧
      IsFacet Q {x ∈ Q | x 1 = 0} ∧ IsFacet Q {x ∈ Q | x 0 = 0} := by
  classical
  have hPne : P.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hHfin : {H : Set (Fin 2 → ℝ) | IsFacet P H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let Hlist : Fin Hfin.card → Set (Fin 2 → ℝ) := fun j => (eH.symm j).1
  have hH_isFacet : ∀ j, IsFacet P (Hlist j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hH_all : {H : Set (Fin 2 → ℝ) | IsFacet P H} ⊆ Set.range Hlist := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [Hlist]⟩
  choose φ hφ using fun j => (hH_isFacet j).2.2.2.1
  have hPeq : P = {x ∈ affineSpan ℝ P | ∀ j : Fin Hfin.card, 0 ≤ φ j x} := by
    ext x; constructor
    · intro hx; exact ⟨subset_affineSpan ℝ P hx, fun j => (hφ j).1 x hx⟩
    · rintro ⟨_, hx_nn⟩; by_contra hxP
      rcases hPoly with ⟨S, hS⟩
      obtain ⟨F, ψ, hFfac, hψ_nn, hFeq, hψx_neg⟩ :=
        exists_facet_separating_fullDim (d := 2) (by omega) (hS ▸ hdim) (hS ▸ hxP)
      rw [← hS] at hFfac hψ_nn hFeq
      obtain ⟨j, hj⟩ := hH_all hFfac
      have hFj : Hlist j = F := hj
      have hvan1 := affineMap_linear_eq_zero_of_const_on (F := F) (φ := φ j) (c := 0)
        (fun _ h => ((hφ j).2 ▸ (hFj.symm ▸ h)).2)
      have hvan2 := affineMap_linear_eq_zero_of_const_on (F := F) (φ := ψ) (c := 0)
        (fun _ h => (hFeq ▸ h).2)
      obtain ⟨z₀, hz₀F⟩ := hFfac.2.1
      obtain ⟨z₁, hz₁P, hz₁F⟩ : ∃ z ∈ P, z ∉ F := by
        by_contra h; push Not at h; exact hFfac.2.2.1 (Set.Subset.antisymm hFfac.1 h)
      have hψ1_pos : 0 < ψ z₁ := lt_of_le_of_ne (hψ_nn z₁ hz₁P) (fun h0 => hz₁F (hFeq.symm ▸ ⟨hz₁P, h0.symm⟩))
      have hφ1_pos : 0 < φ j z₁ := lt_of_le_of_ne ((hφ j).1 z₁ hz₁P) (fun h0 => hz₁F (hFj ▸ ((hφ j).2.symm ▸ ⟨hz₁P, h0.symm⟩)))
      have hψ_ne : ∃ v ∈ vectorSpan ℝ P, ψ.linear v ≠ 0 :=
        ⟨z₁ - z₀, vsub_mem_vectorSpan ℝ hz₁P (hFfac.1 hz₀F), by
          have h1 := ψ.linear_apply_vsub z₁ z₀; simp only [vsub_eq_sub, (hFeq ▸ hz₀F).2, sub_zero] at h1; linarith⟩
      obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hFfac.1) hFfac.2.2.2.2 hvan2 hvan1 hψ_ne
      have hvec_top : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
      have hrel : ∀ y : Fin 2 → ℝ, φ j y = c * ψ y := fun y => by
        have h1 := (φ j).linear_apply_vsub y z₀; have h2 := ψ.linear_apply_vsub y z₀
        simp only [vsub_eq_sub, ((hφ j).2 ▸ (hFj.symm ▸ hz₀F)).2, (hFeq ▸ hz₀F).2, sub_zero] at h1 h2
        rw [← h1, ← h2]; exact hc (y - z₀) (hvec_top.symm ▸ Submodule.mem_top)
      have hc_pos : 0 < c := by have := hrel z₁; nlinarith
      have := hrel x; have := hx_nn j; nlinarith
  -- Pick a facet j₁ (exists since P is compact and 2D; otherwise affineSpan ℝ P ⊆ P contradicting compactness)!
  have hex_j1 : Nonempty (Fin Hfin.card) := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have hPtop : affineSpan ℝ P = ⊤ := by
      have hvec : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
      obtain ⟨p₀, hp₀⟩ := hPne
      rw [eq_top_iff]; intro y _
      have := add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ P hp₀) (hvec.symm ▸ Submodule.mem_top : y - p₀ ∈ vectorSpan ℝ P)
      simpa [add_sub_cancel] using this
    have hPunb : P = Set.univ := by
      rw [hPeq]; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨hPtop.symm ▸ AffineSubspace.mem_top ℝ _ x, fun j => isEmptyElim j⟩
    have hcomp := hPoly.isCompact; rw [hPunb] at hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
    have hmem : (fun _ : Fin 2 => max R 0 + 1) ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := hR (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle := norm_le_pi_norm (fun _ : Fin 2 => max R 0 + 1) 0
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < max R 0 + 1)] at hle
    linarith [le_max_left R 0]
  obtain ⟨j₁⟩ := hex_j1
  have hF1_exp : IsExposedFace P (Hlist j₁) := ⟨(hH_isFacet j₁).1, (hH_isFacet j₁).2.1, (hH_isFacet j₁).2.2.2.1⟩
  have hF1_poly : IsPolytope (Hlist j₁) := hF1_exp.isPolytope hPoly
  have hF1_dim : affineDim (Hlist j₁) = 1 := by have := (hH_isFacet j₁).2.2.2.2; omega
  -- Pick two distinct vertices v₀, v₁ of facet Hlist j₁!
  have hF1_vne : (Set.extremePoints ℝ (Hlist j₁)).Nonempty := by
    have : (convexHull ℝ (Set.extremePoints ℝ (Hlist j₁))).Nonempty := by
      rw [← hF1_poly.eq_convexHull_extremePoints]; exact (hH_isFacet j₁).2.1
    exact convexHull_nonempty_iff.mp this
  obtain ⟨v₀, hv₀F1⟩ := hF1_vne
  have hex_v1 : ∃ v₁, IsVertex (Hlist j₁) v₁ ∧ v₁ ≠ v₀ := by
    by_contra hall; push Not at hall
    have hsub : Set.extremePoints ℝ (Hlist j₁) ⊆ {v₀} := fun v hv => hall v hv
    have hEq : Hlist j₁ = {v₀} := by
      apply Set.Subset.antisymm
      · rw [hF1_poly.eq_convexHull_extremePoints]; exact (convexHull_mono hsub).trans (by rw [convexHull_singleton])
      · exact Set.singleton_subset_iff.mpr hv₀F1.1
    rw [hEq, affineDim, vectorSpan_singleton, finrank_bot] at hF1_dim; omega
  obtain ⟨v₁, hv₁F1, hv10⟩ := hex_v1
  have hv₀P : IsVertex P v₀ := hF1_exp.isVertex_of_isVertex hv₀F1
  have hv₁P : IsVertex P v₁ := hF1_exp.isVertex_of_isVertex hv₁F1
  -- Find a second facet j₂ ≠ j₁ containing v₀!
  have hex_j2 : ∃ j₂ : Fin Hfin.card, j₂ ≠ j₁ ∧ φ j₂ v₀ = 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ j : Fin Hfin.card, j ≠ j₁ → 0 < φ j v₀ := fun j hj =>
      lt_of_le_of_ne ((hφ j).1 v₀ hv₀P.1) (Ne.symm (hall j hj))
    let d_dir : Fin 2 → ℝ := v₀ - v₁
    -- For small δ > 0, v₀ + δ • d_dir ∈ P AND v₀ - δ • d_dir ∈ P? Note v₁ = v₀ - d_dir ∈ P!
    -- Just show v₀ + δ • d_dir ∈ P for small δ > 0; then v₀ ∈ openSegment ℝ v₁ (v₀ + δ • d_dir)!
    have hφ1_d : (φ j₁).linear d_dir = 0 := by
      have h0 : φ j₁ v₀ = 0 := ((hφ j₁).2 ▸ hv₀F1.1).2
      have h1 : φ j₁ v₁ = 0 := ((hφ j₁).2 ▸ hv₁F1.1).2
      have := (φ j₁).linear_apply_vsub v₀ v₁; simp only [vsub_eq_sub, h0, h1, sub_self] at this; exact this
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin Hfin.card, 0 ≤ φ j (v₀ + δ • d_dir) := by
      let S_neg := Finset.univ.filter fun j : Fin Hfin.card => (φ j).linear d_dir < 0
      by_cases hE : S_neg = ∅
      · refine ⟨1, zero_lt_one, fun j => ?_⟩
        have hnn : 0 ≤ (φ j).linear d_dir := by
          by_contra hlt; push Not at hlt
          have : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [hE] at this; exact Finset.notMem_empty _ this
        have h1 := (φ j).map_vadd v₀ ((1 : ℝ) • d_dir); simp only [vadd_eq_add, one_smul] at h1
        rw [one_smul, add_comm v₀ d_dir, h1]; linarith [(hφ j).1 v₀ hv₀P.1]
      · obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image S_neg (fun j => φ j v₀ / (-(φ j).linear d_dir))
          (Finset.nonempty_iff_ne_empty.mpr hE)
        have hj₀_neg : (φ j₀).linear d_dir < 0 := (Finset.mem_filter.mp hj₀).2
        have hj₀_ne : j₀ ≠ j₁ := fun h => by rw [h] at hj₀_neg; linarith
        let δ := φ j₀ v₀ / (-(φ j₀).linear d_dir)
        have hδ : 0 < δ := div_pos (hpos j₀ hj₀_ne) (neg_pos.mpr hj₀_neg)
        refine ⟨δ, hδ, fun j => ?_⟩
        have h1 := (φ j).map_vadd v₀ (δ • d_dir); simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
        rw [add_comm v₀ (δ • d_dir), h1]
        by_cases hj : (φ j).linear d_dir < 0
        · have hjS : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hle : δ ≤ φ j v₀ / (-(φ j).linear d_dir) := hj₀_min j hjS
          have hmul := (le_div_iff₀ (neg_pos.mpr hj)).mp hle
          linarith
        · push Not at hj; nlinarith [(hφ j).1 v₀ hv₀P.1]
    obtain ⟨δ, hδ, hδ_nn⟩ := hex_δ
    have hPtop : affineSpan ℝ P = ⊤ := by
      have hvec : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
      rw [eq_top_iff]; intro y _
      have := add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ P hv₀P.1) (hvec.symm ▸ Submodule.mem_top : y - v₀ ∈ vectorSpan ℝ P)
      simpa [add_sub_cancel] using this
    have hmem : v₀ + δ • d_dir ∈ P := by
      rw [hPeq]; exact ⟨hPtop.symm ▸ AffineSubspace.mem_top ℝ _ _, hδ_nn⟩
    have hseg : v₀ ∈ openSegment ℝ v₁ (v₀ + δ • d_dir) :=
      ⟨δ / (1 + δ), 1 / (1 + δ), div_pos hδ (by linarith), div_pos zero_lt_one (by linarith),
        by field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring, by
          have hne : (1 : ℝ) + δ ≠ 0 := by linarith
          dsimp only [d_dir]
          calc (δ / (1 + δ)) • v₁ + (1 / (1 + δ)) • (v₀ + δ • (v₀ - v₁))
              = (1 / (1 + δ) + δ / (1 + δ)) • v₀ + (δ / (1 + δ) - δ / (1 + δ)) • v₁ := by
                  rw [smul_add, smul_smul, smul_sub]; module
            _ = v₀ := by rw [sub_self, zero_smul, add_zero, ← add_div, div_self hne, one_smul]⟩
    exact hv10 (hv₀P.2 hv₁P.1 hmem hseg)
  obtain ⟨j₂, hj21, hj20⟩ := hex_j2
  have hF2_exp : IsExposedFace P (Hlist j₂) := ⟨(hH_isFacet j₂).1, (hH_isFacet j₂).2.1, (hH_isFacet j₂).2.2.2.1⟩
  have hF2_poly : IsPolytope (Hlist j₂) := hF2_exp.isPolytope hPoly
  have hF2_dim : affineDim (Hlist j₂) = 1 := by have := (hH_isFacet j₂).2.2.2.2; omega
  have hv₀F2 : v₀ ∈ Hlist j₂ := (hφ j₂).2.symm ▸ ⟨hv₀P.1, hj20⟩
  have hex_v2 : ∃ v₂, IsVertex (Hlist j₂) v₂ ∧ v₂ ≠ v₀ := by
    by_contra hall; push Not at hall
    have hsub : Set.extremePoints ℝ (Hlist j₂) ⊆ {v₀} := fun v hv => hall v hv
    have hEq : Hlist j₂ = {v₀} := by
      apply Set.Subset.antisymm
      · rw [hF2_poly.eq_convexHull_extremePoints]; exact (convexHull_mono hsub).trans (by rw [convexHull_singleton])
      · exact Set.singleton_subset_iff.mpr hv₀F2
    rw [hEq, affineDim, vectorSpan_singleton, finrank_bot] at hF2_dim; omega
  obtain ⟨v₂, hv₂F2, hv20⟩ := hex_v2
  have hv₂P : IsVertex P v₂ := hF2_exp.isVertex_of_isVertex hv₂F2
  -- Show v₁ - v₀ and v₂ - v₀ are linearly independent!
  have hφ1_v2 : 0 < φ j₁ v₂ := lt_of_le_of_ne ((hφ j₁).1 v₂ hv₂P.1) fun h0 => by
    have hv₂F1 : v₂ ∈ Hlist j₁ := (hφ j₁).2.symm ▸ ⟨hv₂P.1, h0.symm⟩
    -- Then both Hlist j₁ and Hlist j₂ are 1D exposed faces containing v₀ and v₂, hence equal!
    have hvec1 : vectorSpan ℝ (Hlist j₁) = Submodule.span ℝ {v₂ - v₀} := by
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub v₂ v₀ ▸ vsub_mem_vectorSpan ℝ hv₂F1 hv₀F1.1))) ?_).symm
      rw [finrank_span_singleton (sub_ne_zero.mpr hv20)]; exact hF1_dim.symm
    have hvec2 : vectorSpan ℝ (Hlist j₂) = Submodule.span ℝ {v₂ - v₀} := by
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub v₂ v₀ ▸ vsub_mem_vectorSpan ℝ hv₂F2.1 hv₀F2))) ?_).symm
      rw [finrank_span_singleton (sub_ne_zero.mpr hv20)]; exact hF2_dim.symm
    have hφ2_v1 : φ j₂ v₁ = 0 := by
      have hmem : v₁ - v₀ ∈ vectorSpan ℝ (Hlist j₂) := by rw [hvec2, ← hvec1]; exact vsub_mem_vectorSpan ℝ hv₁F1.1 hv₀F1.1
      have h0' := affineMap_linear_eq_zero_of_const_on (F := Hlist j₂) (φ := φ j₂) (c := 0) (fun _ h => ((hφ j₂).2 ▸ h).2) _ hmem
      have h1' := (φ j₂).linear_apply_vsub v₁ v₀; simp only [vsub_eq_sub, hj20, sub_zero] at h1'; exact h1'.symm.trans h0'
    have hEqH : Hlist j₁ = Hlist j₂ := by
      -- Both are facets with the same 1D span through v₀, so φ j₁ and φ j₂ are proportional with positive ratio!
      have hvan1 := affineMap_linear_eq_zero_of_const_on (F := Hlist j₁) (φ := φ j₁) (c := 0) (fun _ h => ((hφ j₁).2 ▸ h).2)
      have hvan2 := affineMap_linear_eq_zero_of_const_on (F := Hlist j₂) (φ := φ j₂) (c := 0) (fun _ h => ((hφ j₂).2 ▸ h).2)
      have hne2 : ∃ w ∈ vectorSpan ℝ P, (φ j₂).linear w ≠ 0 := by
        obtain ⟨z, hzP, hz2⟩ : ∃ z ∈ P, z ∉ Hlist j₂ := by
          by_contra h; push Not at h; exact (hH_isFacet j₂).2.2.1 (Set.Subset.antisymm (hH_isFacet j₂).1 h)
        refine ⟨z - v₀, vsub_mem_vectorSpan ℝ hzP hv₀P.1, fun h0' => hz2 ((hφ j₂).2.symm ▸ ⟨hzP, ?_⟩)⟩
        have h1' := (φ j₂).linear_apply_vsub z v₀; simp only [vsub_eq_sub, hj20, sub_zero] at h1'; exact h1'.symm.trans h0'
      obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ (hH_isFacet j₁).1) (hH_isFacet j₁).2.2.2.2
        (fun v hv => hvan2 v (by rw [hvec2, ← hvec1]; exact hv)) hvan1 hne2
      have hrel : ∀ z ∈ P, φ j₁ z = c * φ j₂ z := fun z hzP => by
        have h1' := (φ j₁).linear_apply_vsub z v₀; have h2' := (φ j₂).linear_apply_vsub z v₀
        simp only [vsub_eq_sub, ((hφ j₁).2 ▸ hv₀F1.1).2, hj20, sub_zero] at h1' h2'
        rw [← h1', ← h2']; exact hc (z - v₀) (vsub_mem_vectorSpan ℝ hzP hv₀P.1)
      have hc_ne : c ≠ 0 := fun hc0 => (hH_isFacet j₁).2.2.1 (Set.Subset.antisymm (hH_isFacet j₁).1 fun z hz =>
        (hφ j₁).2.symm ▸ ⟨hz, by rw [hrel z hz, hc0, zero_mul]⟩)
      rw [(hφ j₁).2, (hφ j₂).2]; ext z; simp only [Set.mem_setOf_eq, and_congr_right_iff]
      intro hz; rw [hrel z hz, mul_eq_zero]; tauto
    exact hj21 (eH.symm.injective (Subtype.ext hEqH.symm))
  have hφ2_v1 : 0 < φ j₂ v₁ := lt_of_le_of_ne ((hφ j₂).1 v₁ hv₁P.1) fun h0 => by
    have hv₁F2 : v₁ ∈ Hlist j₂ := (hφ j₂).2.symm ▸ ⟨hv₁P.1, h0.symm⟩
    have hvec1 : vectorSpan ℝ (Hlist j₁) = Submodule.span ℝ {v₁ - v₀} := by
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub v₁ v₀ ▸ vsub_mem_vectorSpan ℝ hv₁F1.1 hv₀F1.1))) ?_).symm
      rw [finrank_span_singleton (sub_ne_zero.mpr hv10)]; exact hF1_dim.symm
    have hvec2 : vectorSpan ℝ (Hlist j₂) = Submodule.span ℝ {v₁ - v₀} := by
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub v₁ v₀ ▸ vsub_mem_vectorSpan ℝ hv₁F2 hv₀F2))) ?_).symm
      rw [finrank_span_singleton (sub_ne_zero.mpr hv10)]; exact hF2_dim.symm
    have hmem : v₂ - v₀ ∈ vectorSpan ℝ (Hlist j₁) := by rw [hvec1, ← hvec2]; exact vsub_mem_vectorSpan ℝ hv₂F2.1 hv₀F2
    have h0' := affineMap_linear_eq_zero_of_const_on (F := Hlist j₁) (φ := φ j₁) (c := 0) (fun _ h => ((hφ j₁).2 ▸ h).2) _ hmem
    have h1' := (φ j₁).linear_apply_vsub v₂ v₀; simp only [vsub_eq_sub, ((hφ j₁).2 ▸ hv₀F1.1).2, sub_zero] at h1'; linarith
  -- Build affine map ψ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) sending x ↦ ![φ j₂ x / φ j₂ v₁, φ j₁ x / φ j₁ v₂]!
  let c1 : ℝ := (φ j₂ v₁)⁻¹
  let c2 : ℝ := (φ j₁ v₂)⁻¹
  let ψ : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![c1 * φ j₂ x, c2 * φ j₁ x]
      linear :=
        { toFun := fun v => ![c1 * (φ j₂).linear v, c2 * (φ j₁).linear v]
          map_add' := fun u w => by ext i; fin_cases i <;> simp [map_add, mul_add]
          map_smul' := fun r u => by ext i; fin_cases i <;> simp [map_smul] <;> ring }
      map_vadd' := fun x v => by
        ext i; fin_cases i
        · change c1 * φ j₂ (v +ᵥ x) = c1 * (φ j₂).linear v + c1 * φ j₂ x
          rw [(φ j₂).map_vadd, vadd_eq_add, mul_add]
        · change c2 * φ j₁ (v +ᵥ x) = c2 * (φ j₁).linear v + c2 * φ j₁ x
          rw [(φ j₁).map_vadd, vadd_eq_add, mul_add] }
  have hψ_inj : Function.Injective ψ := by
    -- Suffices to show ψ.linear is surjective (hence injective on Fin 2 → ℝ)!
    have hsurj : Function.Surjective ψ.linear := fun y => by
      refine ⟨y 0 • (v₁ - v₀) + y 1 • (v₂ - v₀), ?_⟩
      have h21 : (φ j₂).linear (v₁ - v₀) = φ j₂ v₁ := by
        have := (φ j₂).linear_apply_vsub v₁ v₀; simp only [vsub_eq_sub, hj20, sub_zero] at this; exact this
      have h22 : (φ j₂).linear (v₂ - v₀) = 0 := by
        have := (φ j₂).linear_apply_vsub v₂ v₀; simp only [vsub_eq_sub, ((hφ j₂).2 ▸ hv₂F2.1).2, hj20, sub_self] at this; exact this
      have h11 : (φ j₁).linear (v₁ - v₀) = 0 := by
        have := (φ j₁).linear_apply_vsub v₁ v₀; simp only [vsub_eq_sub, ((hφ j₁).2 ▸ hv₁F1.1).2, ((hφ j₁).2 ▸ hv₀F1.1).2, sub_self] at this; exact this
      have h12 : (φ j₁).linear (v₂ - v₀) = φ j₁ v₂ := by
        have := (φ j₁).linear_apply_vsub v₂ v₀; simp only [vsub_eq_sub, ((hφ j₁).2 ▸ hv₀F1.1).2, sub_zero] at this; exact this
      ext i; fin_cases i
      · change c1 * (φ j₂).linear (y 0 • (v₁ - v₀) + y 1 • (v₂ - v₀)) = y 0
        rw [map_add, map_smul, map_smul, h21, h22, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        dsimp only [c1]; field_simp [ne_of_gt hφ2_v1]
      · change c2 * (φ j₁).linear (y 0 • (v₁ - v₀) + y 1 • (v₂ - v₀)) = y 1
        rw [map_add, map_smul, map_smul, h11, h12, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
        dsimp only [c2]; field_simp [ne_of_gt hφ1_v2]
    have hlin_inj : Function.Injective ψ.linear :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
    intro x₁ x₂ hEq
    have hsub : ψ.linear (x₁ - x₂) = 0 := by
      have := ψ.linear_apply_vsub x₁ x₂; simp only [vsub_eq_sub, hEq, sub_self] at this; exact this
    exact sub_eq_zero.mp (hlin_inj (hsub.trans (map_zero _).symm))
  have hψv0 : ψ v₀ = ![0, 0] := by ext i; fin_cases i <;> simp [ψ, hj20, ((hφ j₁).2 ▸ hv₀F1.1).2]
  have hψv1 : ψ v₁ = ![1, 0] := by
    ext i; fin_cases i
    · change c1 * φ j₂ v₁ = 1; exact inv_mul_cancel₀ (ne_of_gt hφ2_v1)
    · have h0 : φ j₁ v₁ = 0 := ((hφ j₁).2 ▸ hv₁F1.1).2
      change c2 * φ j₁ v₁ = 0; rw [h0, mul_zero]
  have hψv2 : ψ v₂ = ![0, 1] := by
    ext i; fin_cases i
    · have h0 : φ j₂ v₂ = 0 := ((hφ j₂).2 ▸ hv₂F2.1).2
      change c1 * φ j₂ v₂ = 0; rw [h0, mul_zero]
    · change c2 * φ j₁ v₂ = 1; exact inv_mul_cancel₀ (ne_of_gt hφ1_v2)
  let Q : Set (Fin 2 → ℝ) := ψ '' P
  have hQ_dim : affineDim Q = 2 := (affineDim_image_of_injOn ψ hψ_inj.injOn).trans hdim
  refine ⟨Q, ⟨ψ, hψ_inj.injOn, rfl⟩, isPolytope_image_of_affineMap hPoly ψ, hQ_dim,
    hψv0 ▸ (isVertex_image_iff_of_injOn ψ hψ_inj.injOn hv₀P.1).mpr hv₀P,
    hψv1 ▸ (isVertex_image_iff_of_injOn ψ hψ_inj.injOn hv₁P.1).mpr hv₁P,
    hψv2 ▸ (isVertex_image_iff_of_injOn ψ hψ_inj.injOn hv₂P.1).mpr hv₂P,
    fun y ⟨x, hxP, hy⟩ => by rw [← hy]; exact ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hφ2_v1)) ((hφ j₂).1 x hxP),
      mul_nonneg (inv_nonneg.mpr (le_of_lt hφ1_v2)) ((hφ j₁).1 x hxP)⟩, ?_, ?_⟩
  · have himg1 : ψ '' Hlist j₁ = {x ∈ Q | x 1 = 0} := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        have h0 : φ j₁ x = 0 := ((hφ j₁).2 ▸ hx).2
        exact ⟨⟨x, (hH_isFacet j₁).1 hx, rfl⟩, by change c2 * φ j₁ x = 0; rw [h0, mul_zero]⟩
      · rintro ⟨⟨x, hxP, rfl⟩, hy0⟩
        have hx0 : φ j₁ x = 0 := (mul_eq_zero.mp hy0).resolve_left (inv_ne_zero (ne_of_gt hφ1_v2))
        exact ⟨x, (hφ j₁).2.symm ▸ ⟨hxP, hx0⟩, rfl⟩
    refine ⟨fun _ h => h.1, ⟨![0, 0], ⟨v₀, hv₀P.1, hψv0⟩, rfl⟩, fun hEq => by
      have : ![0, 1] ∈ {x ∈ Q | x 1 = 0} := hEq.symm ▸ ⟨v₂, hv₂P.1, hψv2⟩
      norm_num at this, ⟨(LinearMap.proj (1 : Fin 2)).toAffineMap,
      fun y ⟨x, hxP, hy⟩ => by rw [← hy]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hφ1_v2)) ((hφ j₁).1 x hxP), rfl⟩,
      by rw [← himg1, affineDim_image_of_injOn ψ (hψ_inj.injOn.mono (affineSpan_mono ℝ (hH_isFacet j₁).1)), hQ_dim, hF1_dim]⟩
  · have himg2 : ψ '' Hlist j₂ = {x ∈ Q | x 0 = 0} := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        have h0 : φ j₂ x = 0 := ((hφ j₂).2 ▸ hx).2
        exact ⟨⟨x, (hH_isFacet j₂).1 hx, rfl⟩, by change c1 * φ j₂ x = 0; rw [h0, mul_zero]⟩
      · rintro ⟨⟨x, hxP, rfl⟩, hx0⟩
        have hx0' : φ j₂ x = 0 := (mul_eq_zero.mp hx0).resolve_left (inv_ne_zero (ne_of_gt hφ2_v1))
        exact ⟨x, (hφ j₂).2.symm ▸ ⟨hxP, hx0'⟩, rfl⟩
    refine ⟨fun _ h => h.1, ⟨![0, 0], ⟨v₀, hv₀P.1, hψv0⟩, rfl⟩, fun hEq => by
      have : ![1, 0] ∈ {x ∈ Q | x 0 = 0} := hEq.symm ▸ ⟨v₁, hv₁P.1, hψv1⟩
      norm_num at this, ⟨(LinearMap.proj (0 : Fin 2)).toAffineMap,
      fun y ⟨x, hxP, hy⟩ => by rw [← hy]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hφ2_v1)) ((hφ j₂).1 x hxP), rfl⟩,
      by rw [← himg2, affineDim_image_of_injOn ψ (hψ_inj.injOn.mono (affineSpan_mono ℝ (hH_isFacet j₂).1)), hQ_dim, hF2_dim]⟩

/-- Helper: If `Q = convexHull ℝ V` is vertex-generated and `z ∈ Q`, then `∃ v ∈ V, 2 • z - v ∈ Q`. -/
private lemma vg_exists_reflect {Q : Set (Fin 2 → ℝ)} (hPoly : IsPolytope Q)
    (hVG : IsVertexGenerated Q) {z : Fin 2 → ℝ} (hz : z ∈ Q) :
    ∃ v, IsVertex Q v ∧ (2 : ℝ) • z - v ∈ Q := by
  rw [isVertexGenerated_iff_mid hPoly.convex] at hVG
  obtain ⟨v, hv, x, hx, hmid⟩ := hVG z hz
  refine ⟨v, hv, ?_⟩
  have h1 : (2 : ℝ) • z = x + v := by
    have := congrArg ((2 : ℝ) • ·) hmid
    simpa [smul_add, smul_smul] using this.symm
  rwa [h1, add_sub_cancel_right]

/-- Helper: If `Q` is contained in a linear half-space `l x ≤ c` on all vertices, it holds on all of `Q`. -/
private lemma polygon_halfspace_of_vertices {Q : Set (Fin 2 → ℝ)} (hPoly : IsPolytope Q)
    (a b c : ℝ) (hV : ∀ v, IsVertex Q v → a * v 0 + b * v 1 ≤ c) :
    ∀ x ∈ Q, a * x 0 + b * x 1 ≤ c := by
  have hconv : Convex ℝ {x : Fin 2 → ℝ | a * x 0 + b * x 1 ≤ c} := fun x hx y hy r s hr hs hrs => by
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx hr
    have h2 := mul_le_mul_of_nonneg_left hy hs
    calc a * (r * x 0 + s * y 0) + b * (r * x 1 + s * y 1)
        = r * (a * x 0 + b * x 1) + s * (a * y 0 + b * y 1) := by ring
      _ ≤ r * c + s * c := add_le_add h1 h2
      _ = c := by rw [← add_mul, hrs, one_mul]
  intro x hx
  rw [hPoly.eq_convexHull_extremePoints] at hx
  exact convexHull_min (fun v hv => hV v hv) hconv hx

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.4 (`\label{lem:list}`):** Every vertex-generated three-level polygon is affinely
equivalent to `[0, 1]^2`, `H`, or `Z_3`. -/
theorem lemma_4_4 {F : Set E} (hPoly : IsPolytope F) (hdim : affineDim F = 2)
    (h3 : IsThreeLevel F) (hVG : IsVertexGenerated F) :
    IsAffineEquivSet F (unitCube 2) ∨
      IsAffineEquivSet F pentagonH ∨
      IsAffineEquivSet F (diagCubeQuotient 3) := by
  classical
  -- Step 1: Transport F into Fin 2 → ℝ, then normalize to Q in the first quadrant!
  have hFne : F.Nonempty := nonempty_of_one_le_affineDim (by omega)
  obtain ⟨P0, hEq0⟩ := exists_affineEquiv_fin hFne
  let cast2 : (Fin (affineDim F) → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hdim])).symm
  let P : Set (Fin 2 → ℝ) := cast2 '' P0
  have hEqFP : IsAffineEquivSet F P :=
    isAffineEquivSet_trans hEq0 ⟨cast2.toAffineMap, cast2.injective.injOn, rfl⟩
  have hP_poly : IsPolytope P := by
    rcases hEqFP with ⟨e, _, hImg⟩; rw [← hImg]; exact isPolytope_image_of_affineMap hPoly e
  have hP_dim : affineDim P = 2 := by
    rcases hEqFP with ⟨e, hinj, hImg⟩; rw [← hImg]; exact (affineDim_image_of_injOn e hinj).trans hdim
  obtain ⟨Q, hEqPQ, hQ_poly, hQ_dim, hV00, hV10, hV01, hQ_nn, hFacY, hFacX⟩ :=
    polygon_normalize_first_quadrant hP_poly hP_dim
  have hEqFQ : IsAffineEquivSet F Q := isAffineEquivSet_trans hEqFP hEqPQ
  have hQ3 : IsThreeLevel Q := isKLevel_of_isAffineEquivSet hEqFQ h3
  have hQVG : IsVertexGenerated Q := isVertexGenerated_of_isAffineEquivSet hPoly.convex hEqFQ hVG
  suffices hQ_class : IsAffineEquivSet Q (unitCube 2) ∨
      IsAffineEquivSet Q pentagonH ∨ IsAffineEquivSet Q (diagCubeQuotient 3) by
    rcases hQ_class with h | h | h
    · exact Or.inl (isAffineEquivSet_trans hEqFQ h)
    · exact Or.inr (Or.inl (isAffineEquivSet_trans hEqFQ h))
    · exact Or.inr (Or.inr (isAffineEquivSet_trans hEqFQ h))
  -- Step 2: Count vertices V of Q: 3 ≤ V.card ≤ 6!
  have hV_fin : {v | IsVertex Q v}.Finite := by
    rcases hQ_poly with ⟨S, rfl⟩; exact S.finite_toSet.subset extremePoints_convexHull_subset
  let V : Finset (Fin 2 → ℝ) := hV_fin.toFinset
  have hV_mem : ∀ v, v ∈ V ↔ IsVertex Q v := fun v => hV_fin.mem_toFinset
  have h00_V : (![0, 0] : Fin 2 → ℝ) ∈ V := (hV_mem _).mpr hV00
  have h10_V : (![1, 0] : Fin 2 → ℝ) ∈ V := (hV_mem _).mpr hV10
  have h01_V : (![0, 1] : Fin 2 → ℝ) ∈ V := (hV_mem _).mpr hV01
  have hQ_hull : Q = convexHull ℝ (V : Set (Fin 2 → ℝ)) := by
    rw [hQ_poly.eq_convexHull_extremePoints]; congr 1; exact hV_fin.coe_toFinset.symm
  have hV_ge3 : 3 ≤ V.card := by
    have hsub : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)) ⊆ V := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hcard : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)).card = 3 := by
      have h1 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
      have h2 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
      have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
      simp [Finset.card_insert_of_notMem, h1, h2, h3]
    linarith [Finset.card_le_card hsub]
  let φY : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (1 : Fin 2)).toAffineMap
  let φX : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2)).toAffineMap
  have hprojY_ne : φY.linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h ![0, 1]; simp [φY] at this
  have hprojX_ne : φX.linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h ![1, 0]; simp [φX] at this
  have hY_vals_le3 : (V.image fun v => v 1).card ≤ 3 := by
    have h := hQ3 {x ∈ Q | x 1 = 0} hFacY φY (fun x hx => (hQ_nn x hx).2) rfl
    have hEq : φY '' {v | IsVertex Q v} = ((V.image fun v => v 1 : Finset ℝ) : Set ℝ) := by
      rw [← hV_fin.coe_toFinset, Finset.coe_image]; rfl
    rw [hEq, Set.ncard_coe_finset] at h; exact h
  have hX_vals_le3 : (V.image fun v => v 0).card ≤ 3 := by
    have h := hQ3 {x ∈ Q | x 0 = 0} hFacX φX (fun x hx => (hQ_nn x hx).1) rfl
    have hEq : φX '' {v | IsVertex Q v} = ((V.image fun v => v 0 : Finset ℝ) : Set ℝ) := by
      rw [← hV_fin.coe_toFinset, Finset.coe_image]; rfl
    rw [hEq, Set.ncard_coe_finset] at h; exact h
  have hY_layer_le2 : ∀ c : ℝ, (V.filter fun v => v 1 = c).card ≤ 2 := fun c => by
    have h : ({v | IsVertex Q v ∧ v 1 = c}).ncard ≤ 2 :=
      polygon_vertices_on_line_le_two hQ_poly φY hprojY_ne c
    have hEq : ((V.filter fun v => v 1 = c : Finset _) : Set (Fin 2 → ℝ)) = {v | IsVertex Q v ∧ v 1 = c} := by
      ext v; simp [hV_mem]
    rw [← hEq, Set.ncard_coe_finset] at h; exact h
  have hX_layer_le2 : ∀ c : ℝ, (V.filter fun v => v 0 = c).card ≤ 2 := fun c => by
    have h : ({v | IsVertex Q v ∧ v 0 = c}).ncard ≤ 2 :=
      polygon_vertices_on_line_le_two hQ_poly φX hprojX_ne c
    have hEq : ((V.filter fun v => v 0 = c : Finset _) : Set (Fin 2 → ℝ)) = {v | IsVertex Q v ∧ v 0 = c} := by
      ext v; simp [hV_mem]
    rw [← hEq, Set.ncard_coe_finset] at h; exact h
  have hV_le6 : V.card ≤ 6 := by
    have hcard_sum : V.card = ∑ c ∈ V.image (fun v => v 1), (V.filter fun v => v 1 = c).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 1) (t := V.image (fun v => v 1))
        (fun v hv => Finset.mem_image_of_mem _ hv)]
    have hsum_le : ∑ c ∈ V.image (fun v => v 1), (V.filter fun v => v 1 = c).card ≤
        ∑ _ ∈ V.image (fun v => v 1), 2 := Finset.sum_le_sum fun c _ => hY_layer_le2 c
    rw [Finset.sum_const, smul_eq_mul] at hsum_le; omega
  -- Helper: any vertex v ∉ {(0,0),(1,0),(0,1)} has v 0 > 0, v 1 > 0, and v 0 + v 1 > 1!
  have hother_pos : ∀ v ∈ V, v ≠ ![0, 0] → v ≠ ![1, 0] → v ≠ ![0, 1] →
      0 < v 0 ∧ 0 < v 1 ∧ 1 < v 0 + v 1 := fun v hv h0 h1 h2 => by
    have hvV := (hV_mem v).mp hv
    have hnn := hQ_nn v hvV.1
    have hx_pos : 0 < v 0 := lt_of_le_of_ne hnn.1 fun hx0 => by
      have hsub : ({![0, 0], ![0, 1], v} : Finset (Fin 2 → ℝ)) ⊆ V.filter fun w => w 0 = 0 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h00_V, rfl⟩
        · exact Finset.mem_filter.mpr ⟨h01_V, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hv, hx0.symm⟩
      have h01ne : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
      have hcard : ({![0, 0], ![0, 1], v} : Finset (Fin 2 → ℝ)).card = 3 := by
        simp [Finset.card_insert_of_notMem, h01ne, h0.symm, h2.symm]
      have := Finset.card_le_card hsub; linarith [hX_layer_le2 0]
    have hy_pos : 0 < v 1 := lt_of_le_of_ne hnn.2 fun hy0 => by
      have hsub : ({![0, 0], ![1, 0], v} : Finset (Fin 2 → ℝ)) ⊆ V.filter fun w => w 1 = 0 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h00_V, rfl⟩
        · exact Finset.mem_filter.mpr ⟨h10_V, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hv, hy0.symm⟩
      have h01ne : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
      have hcard : ({![0, 0], ![1, 0], v} : Finset (Fin 2 → ℝ)).card = 3 := by
        simp [Finset.card_insert_of_notMem, h01ne, h0.symm, h1.symm]
      have := Finset.card_le_card hsub; linarith [hY_layer_le2 0]
    have hsum_gt : 1 < v 0 + v 1 := by
      by_contra hle; push Not at hle
      -- v lies in convex hull of (0,0), (1,0), (0,1), and has v 0 > 0, v 1 > 0, contradicting IsVertex Q v!
      let m : Fin 2 → ℝ := (v 0 / (v 0 + v 1)) • ![1, 0] + (v 1 / (v 0 + v 1)) • ![0, 1]
      have hm_mem : m ∈ Q := hQ_poly.convex hV10.1 hV01.1 (div_nonneg (le_of_lt hx_pos) (by linarith))
        (div_nonneg (le_of_lt hy_pos) (by linarith)) (by field_simp [show v 0 + v 1 ≠ 0 by linarith])
      by_cases h1eq : v 0 + v 1 = 1
      · have hseg : v ∈ openSegment ℝ ![1, 0] ![0, 1] :=
          ⟨v 0, v 1, hx_pos, hy_pos, h1eq, by ext i; fin_cases i <;> simp⟩
        exact h1 (hvV.2 hV10.1 hV01.1 hseg).symm
      · have hlt1 : v 0 + v 1 < 1 := lt_of_le_of_ne hle h1eq
        have hseg : v ∈ openSegment ℝ ![0, 0] m :=
          ⟨1 - (v 0 + v 1), v 0 + v 1, sub_pos.mpr hlt1, by linarith, by ring, by
            ext i; fin_cases i <;> simp [m, mul_div_cancel₀ _ (show v 0 + v 1 ≠ 0 by linarith)]⟩
        exact h0 (hvV.2 hV00.1 hm_mem hseg).symm
    exact ⟨hx_pos, hy_pos, hsum_gt⟩
  -- Split on V.card ∈ {3, 4, 5, 6}!
  have hcases : V.card = 3 ∨ V.card = 4 ∨ V.card = 5 ∨ V.card = 6 := by omega
  rcases hcases with hcard3 | hcard4 | hcard5 | hcard6
  · -- CASE |V| = 3: triangle conv{(0,0),(1,0),(0,1)} is NOT vertex-generated!
    exfalso
    have hV_eq : V = {![0, 0], ![1, 0], ![0, 1]} := by
      have hsub : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)) ⊆ V := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hcard : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)).card = 3 := by
        have h1 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
        have h2 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
        have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
        simp [Finset.card_insert_of_notMem, h1, h2, h3]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hsum1 : ∀ x ∈ Q, x 0 + x 1 ≤ 1 := fun x hx => by
      have := polygon_halfspace_of_vertices hQ_poly 1 1 1 (fun v hv => by
        have hv' := (hV_mem v).mpr hv; rw [hV_eq] at hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl <;> norm_num) x hx
      linarith
    let z : Fin 2 → ℝ := ![1 / 3, 1 / 3]
    have hzQ : z ∈ Q := by
      have hmid : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ Q := by
        have hEq : (![1 / 2, 1 / 2] : Fin 2 → ℝ) = (1 / 2 : ℝ) • ![1, 0] + (1 / 2 : ℝ) • ![0, 1] := by
          ext i; fin_cases i <;> norm_num
        rw [hEq]; exact hQ_poly.convex hV10.1 hV01.1 (by norm_num) (by norm_num) (by norm_num)
      have hz_eq : z = (1 / 3 : ℝ) • ![0, 0] + (2 / 3 : ℝ) • ![1 / 2, 1 / 2] := by ext i; fin_cases i <;> simp [z] <;> norm_num
      rw [hz_eq]; exact hQ_poly.convex hV00.1 hmid (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hQ_poly hQVG hzQ
    have hv' := (hV_mem v).mpr hv; rw [hV_eq] at hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    have hnn := hQ_nn _ h2z; have hle := hsum1 _ h2z
    rcases hv' with rfl | rfl | rfl <;> simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hnn hle <;> linarith
  · -- CASE |V| = 4: quadrilateral conv{(0,0),(1,0),(0,1),(p,q)} ⇒ must be unitCube 2!
    have hS3 : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)) ⊆ V := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hS3_card : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)).card = 3 := by
      have h1 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
      have h2 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
      have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
      simp [Finset.card_insert_of_notMem, h1, h2, h3]
    have hdiff_card : (V \ {![0, 0], ![1, 0], ![0, 1]}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS3, hS3_card, hcard4]
    obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hv₃_mem : v₃ ∈ V \ {![0, 0], ![1, 0], ![0, 1]} := hv₃_eq.symm ▸ Finset.mem_singleton_self v₃
    have hv₃_V : v₃ ∈ V := (Finset.mem_sdiff.mp hv₃_mem).1
    have hv₃_not : v₃ ∉ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)) := (Finset.mem_sdiff.mp hv₃_mem).2
    have hV_eq : V = {![0, 0], ![1, 0], ![0, 1], v₃} := by
      ext w; constructor
      · intro hw; by_cases h3 : w ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
        · have : w ∈ V \ {![0, 0], ![1, 0], ![0, 1]} := Finset.mem_sdiff.mpr ⟨hw, h3⟩
          rw [hv₃_eq, Finset.mem_singleton] at this; simp [this]
      · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨hp_pos, hq_pos, hpq_gt1⟩ := hother_pos v₃ hv₃_V
      (fun h => hv₃_not (by simp [h])) (fun h => hv₃_not (by simp [h])) (fun h => hv₃_not (by simp [h]))
    set p := v₃ 0; set q := v₃ 1
    by_cases hpq1 : p = 1 ∧ q = 1
    · left
      have hv₃_11 : v₃ = ![1, 1] := by ext i; fin_cases i <;> [exact hpq1.1; exact hpq1.2]
      have hQ_eq : Q = unitCube 2 := by
        rw [hQ_hull, hV_eq, hv₃_11]
        apply Set.Subset.antisymm
        · refine convexHull_min ?_ (isConvexBody_unitCube 2).1
          intro w hw; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;> norm_num
        · intro x hx
          have h0 := hx 0; have h1 := hx 1
          have h00' : (![0, 0] : Fin 2 → ℝ) ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ (by simp)
          have h10' : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ (by simp)
          have h01' : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ (by simp)
          have h11' : (![1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ (by simp)
          have hbot : ![x 0, (0 : ℝ)] ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := by
            have : ![x 0, (0 : ℝ)] = (1 - x 0) • ![0, 0] + x 0 • ![1, 0] := by ext i; fin_cases i <;> simp
            rw [this]; exact convex_convexHull ℝ _ h00' h10' (by linarith [h0.2]) h0.1 (by ring)
          have htop : ![x 0, (1 : ℝ)] ∈ convexHull ℝ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ)) := by
            have : ![x 0, (1 : ℝ)] = (1 - x 0) • ![0, 1] + x 0 • ![1, 1] := by ext i; fin_cases i <;> simp
            rw [this]; exact convex_convexHull ℝ _ h01' h11' (by linarith [h0.2]) h0.1 (by ring)
          have hx_eq : x = (1 - x 1) • ![x 0, (0 : ℝ)] + x 1 • ![x 0, (1 : ℝ)] := by
            ext i; fin_cases i
            · change x 0 = (1 - x 1) * x 0 + x 1 * x 0; ring
            · change x 1 = (1 - x 1) * 0 + x 1 * 1; ring
          rw [hx_eq]; simpa only [Finset.coe_insert, Finset.coe_singleton] using convex_convexHull ℝ _ hbot htop (by linarith [h1.2] : 0 ≤ 1 - x 1) h1.1 (sub_add_cancel 1 (x 1))
      rw [hQ_eq]; exact isAffineEquivSet_refl (unitCube 2)
    · exfalso
      -- Helper: any quad with vertices (0,0),(1,0),(0,1),(p',q') (p',q'>0, p'+q'>1) and (p',q')≠(1,1) is NOT vertex-generated!
      have hquad_contra : ∀ (Q' : Set (Fin 2 → ℝ)) (p' q' : ℝ),
          IsPolytope Q' → IsVertexGenerated Q' →
          {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![0, 1], ![p', q']} →
          0 < p' → 0 < q' → 1 < p' + q' → p' ≠ 1 → False := fun Q' p' q' hP' hVG' hV' hp' hq' hpq' hp'ne => by
        have hv_mem' : ∀ v, IsVertex Q' v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![p', q'] := fun v => by
          change v ∈ {w | IsVertex Q' w} ↔ _; rw [hV']; simp
        have h00' : (![0, 0] : Fin 2 → ℝ) ∈ Q' := ((hv_mem' _).mpr (Or.inl rfl)).1
        have h10' : (![1, 0] : Fin 2 → ℝ) ∈ Q' := ((hv_mem' _).mpr (Or.inr (Or.inl rfl))).1
        have h01' : (![0, 1] : Fin 2 → ℝ) ∈ Q' := ((hv_mem' _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1
        have hpq_mem' : (![p', q'] : Fin 2 → ℝ) ∈ Q' := ((hv_mem' _).mpr (Or.inr (Or.inr (Or.inr rfl)))).1
        have hx_nn' : ∀ x ∈ Q', 0 ≤ x 0 := fun x hx => by
          have := polygon_halfspace_of_vertices hP' (-1) 0 0 (fun v hv => by
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
        have hy_nn' : ∀ x ∈ Q', 0 ≤ x 1 := fun x hx => by
          have := polygon_halfspace_of_vertices hP' 0 (-1) 0 (fun v hv => by
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
        have hineq3 : ∀ x ∈ Q', q' * x 0 + (1 - p') * x 1 ≤ q' :=
          polygon_halfspace_of_vertices hP' q' (1 - p') q' fun v hv => by
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;> simp <;> nlinarith
        have hineq4 : ∀ x ∈ Q', (1 - q') * x 0 + p' * x 1 ≤ p' :=
          polygon_halfspace_of_vertices hP' (1 - q') p' p' fun v hv => by
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;> simp <;> nlinarith
        have htri_mem : ∀ (a b c : Fin 2 → ℝ) (wa wb wc : ℝ),
            a ∈ Q' → b ∈ Q' → c ∈ Q' → 0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = 1 →
            wa • a + wb • b + wc • c ∈ Q' := fun a b c wa wb wc ha hb hc hwa hwb hwc hsum => by
          by_cases hbc : wb + wc = 0
          · have hwa1 : wa = 1 := by linarith
            have hwb0 : wb = 0 := by linarith
            have hwc0 : wc = 0 := by linarith
            simpa [hwa1, hwb0, hwc0] using ha
          · have hpos : 0 < wb + wc := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
            have hbc_m := hP'.convex hb hc (div_nonneg hwb (le_of_lt hpos)) (div_nonneg hwc (le_of_lt hpos)) (by field_simp)
            have hcomb : wa • a + wb • b + wc • c = wa • a + (wb + wc) • ((wb / (wb + wc)) • b + (wc / (wb + wc)) • c) := by
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
            rw [hcomb]; exact hP'.convex ha hbc_m hwa (le_of_lt hpos) (by linarith)
        -- Helper: any point x with x 0 ≥ 0, x 1 ≥ 0, ineq3, ineq4 lies in Q'!
        have hmem_of_ineqs : ∀ x : Fin 2 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
            q' * x 0 + (1 - p') * x 1 ≤ q' → (1 - q') * x 0 + p' * x 1 ≤ p' → x ∈ Q' := fun x hx0 hy0 h3 h4 => by
          by_cases hsum : x 0 + x 1 ≤ 1
          · have hEq : (1 - x 0 - x 1) • ![0, 0] + x 0 • ![1, 0] + x 1 • ![0, 1] = x := by
              ext i; fin_cases i <;> simp
            rw [← hEq]; exact htri_mem _ _ _ _ _ _ h00' h10' h01' (by linarith) hx0 hy0 (by ring)
          · push Not at hsum
            let D := p' + q' - 1
            have hD : 0 < D := by dsimp only [D]; linarith
            let w3 := (x 0 + x 1 - 1) / D
            let w1 := (q' * x 0 + (1 - p') * x 1 - 0) -- wait: solve w1*(1,0) + w2*(0,1) + w3*(p',q') = (x0, x1)!
            let wa := (p' - (1 - q') * x 0 - p' * x 1) / D -- coeff of (1,0) is (q' - q'*x0 - (1-p')*x1)? Wait:
            -- Check: w1 + w3 * p' = x 0, w2 + w3 * q' = x 1, w1 + w2 + w3 = 1!
            -- So w3 = (x 0 + x 1 - 1) / (p' + q' - 1),
            -- w1 = x 0 - p' * w3 = (x 0 (q' - 1) + p' (1 - x 1)) / D = (p' - ((1 - q') * x 0 + p' * x 1)) / D ≥ 0!
            -- w2 = x 1 - q' * w3 = (q' - (q' * x 0 + (1 - p') * x 1)) / D ≥ 0!
            let wb := (q' - (q' * x 0 + (1 - p') * x 1)) / D
            have hEq : wa • ![1, 0] + wb • ![0, 1] + w3 • ![p', q'] = x := by
              ext i; fin_cases i
              · change wa * 1 + wb * 0 + w3 * p' = x 0; dsimp only [wa, wb, w3, D]; field_simp [ne_of_gt hD]; ring
              · change wa * 0 + wb * 1 + w3 * q' = x 1; dsimp only [wa, wb, w3, D]; field_simp [ne_of_gt hD]; ring
            rw [← hEq]
            exact htri_mem _ _ _ wa wb w3 h10' h01' hpq_mem' (div_nonneg (by linarith) (le_of_lt hD))
              (div_nonneg (by linarith) (le_of_lt hD)) (div_nonneg (by linarith) (le_of_lt hD))
              (by dsimp only [wa, wb, w3, D]; field_simp [ne_of_gt hD]; ring)
        rcases lt_or_gt_of_ne hp'ne with hp_lt1 | hp_gt1
        · by_cases hq_lt1 : q' < 1
          · -- Subcase 4a: p' < 1, q' < 1; 2z = (p' - ε, 1 - ε)!
            let ε := min (p' / 2) (p' * (1 - q') / (2 * (1 - q' + p')))
            have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (mul_pos hp' (sub_pos.mpr hq_lt1)) (by linarith))
            have hε_p : ε ≤ p' / 2 := min_le_left _ _
            have hε_ineq : ε ≤ p' * (1 - q') / (2 * (1 - q' + p')) := min_le_right _ _
            let z : Fin 2 → ℝ := ![(p' - ε) / 2, (1 - ε) / 2]
            have hzQ' : z ∈ Q' := hmem_of_ineqs z (by simp [z]; linarith) (by simp [z]; linarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
            obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
            have h1 := hx_nn' _ h2z; have h2 := hy_nn' _ h2z; have h4 := hineq4 _ h2z
            have hε_mul : ε * (1 - q' + p') ≤ p' * (1 - q') / 2 := by
              have := (le_div_iff₀ (show (0 : ℝ) < 2 * (1 - q' + p') by linarith)).mp hε_ineq; linarith
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;>
              simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h4 <;>
              nlinarith
          · -- Subcase 4b: p' < 1, q' ≥ 1; 2z = (1 - ε, 1 - ε)!
            push Not at hq_lt1
            let ε := min (1 / 2 : ℝ) ((1 - p') / (2 * (q' + 1 - p')))
            have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hp_lt1) (by linarith))
            have hε_half : ε ≤ 1 / 2 := min_le_left _ _
            have hε_ineq : ε ≤ (1 - p') / (2 * (q' + 1 - p')) := min_le_right _ _
            let z : Fin 2 → ℝ := ![(1 - ε) / 2, (1 - ε) / 2]
            have hzQ' : z ∈ Q' := hmem_of_ineqs z (by simp [z]; linarith) (by simp [z]; linarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
            obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
            have h1 := hx_nn' _ h2z; have h2 := hy_nn' _ h2z; have h3 := hineq3 _ h2z
            have hε_mul : ε * (q' + 1 - p') ≤ (1 - p') / 2 := by
              have := (le_div_iff₀ (show (0 : ℝ) < 2 * (q' + 1 - p') by linarith)).mp hε_ineq; linarith
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;>
              simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 <;>
              nlinarith
        · -- p' > 1: split on q' < 1 vs q' ≥ 1!
          by_cases hq_lt1 : q' < 1
          · -- Subcase 4b swapped: q' < 1, p' > 1; 2z = (1 - ε, 1 - ε)!
            let ε := min (1 / 2 : ℝ) ((1 - q') / (2 * (p' + 1 - q')))
            have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hq_lt1) (by linarith))
            have hε_half : ε ≤ 1 / 2 := min_le_left _ _
            have hε_ineq : ε ≤ (1 - q') / (2 * (p' + 1 - q')) := min_le_right _ _
            let z : Fin 2 → ℝ := ![(1 - ε) / 2, (1 - ε) / 2]
            have hzQ' : z ∈ Q' := hmem_of_ineqs z (by simp [z]; linarith) (by simp [z]; linarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
              (by simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
            obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
            have h1 := hx_nn' _ h2z; have h2 := hy_nn' _ h2z; have h4 := hineq4 _ h2z
            have hε_mul : ε * (p' + 1 - q') ≤ (1 - q') / 2 := by
              have := (le_div_iff₀ (show (0 : ℝ) < 2 * (p' + 1 - q') by linarith)).mp hε_ineq; linarith
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;>
              simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h4 <;>
              nlinarith
          · -- Subcase 4c: p' > 1, q' ≥ 1!
            push Not at hq_lt1
            let s := min (1 / 8 : ℝ) ((p' - 1) / (16 * q'))
            have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (sub_pos.mpr hp_gt1) (by linarith))
            have hs_8 : s ≤ 1 / 8 := min_le_left _ _
            have hs_q : s * (16 * q') ≤ p' - 1 := (le_div_iff₀ (show (0 : ℝ) < 16 * q' by linarith)).mp (min_le_right _ _)
            let z : Fin 2 → ℝ := (1 / 2 - s) • ![p', q'] + (3 / 8 : ℝ) • ![0, 1] + (s + 1 / 8) • ![0, 0]
            have hzQ' : z ∈ Q' := htri_mem _ _ _ (1 / 2 - s) (3 / 8) (s + 1 / 8) hpq_mem' h01' h00'
              (by linarith) (by norm_num) (by linarith) (by ring)
            obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
            have h1 := hx_nn' _ h2z; have h3 := hineq3 _ h2z; have h4 := hineq4 _ h2z
            rcases (hv_mem' v).mp hv with rfl | rfl | rfl | rfl <;>
              simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h3 h4 <;>
              nlinarith
      have hV_set : {v | IsVertex Q v} = {![0, 0], ![1, 0], ![0, 1], ![p, q]} := by
        have hv₃_eq2 : v₃ = ![p, q] := by ext i; fin_cases i <;> rfl
        have hV_coe : (V : Set (Fin 2 → ℝ)) = {v | IsVertex Q v} := hV_fin.coe_toFinset
        rw [← hV_coe, hV_eq, hv₃_eq2]; simp
      by_cases hp1 : p = 1
      · have hq1 : q ≠ 1 := fun h => hpq1 ⟨hp1, h⟩
        let sw : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun x => ![x 1, x 0], invFun := fun x => ![x 1, x 0],
            map_add' := fun a b => by ext i; fin_cases i <;> simp,
            map_smul' := fun r a => by ext i; fin_cases i <;> simp,
            left_inv := fun x => by ext i; fin_cases i <;> simp,
            right_inv := fun x => by ext i; fin_cases i <;> simp }
        have hQ'_poly : IsPolytope (sw '' Q) := isPolytope_image_of_affineMap hQ_poly sw.toAffineMap
        have hQ'_VG : IsVertexGenerated (sw '' Q) :=
          isVertexGenerated_of_isAffineEquivSet hQ_poly.convex ⟨sw.toAffineMap, sw.injective.injOn, rfl⟩ hQVG
        have hV'_set : {v | IsVertex (sw '' Q) v} = {![0, 0], ![1, 0], ![0, 1], ![q, p]} := by
          ext w; constructor
          · intro hw
            obtain ⟨u, huQ, rfl⟩ := hw.1
            have huV := (isVertex_image_iff_of_injOn sw.toAffineMap sw.injective.injOn huQ).mp hw
            have : u ∈ ({![0, 0], ![1, 0], ![0, 1], ![p, q]} : Set (Fin 2 → ℝ)) := hV_set ▸ huV
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; ext i; fin_cases i <;> simp [sw]
            · right; right; left; ext i; fin_cases i <;> simp [sw]
            · right; left; ext i; fin_cases i <;> simp [sw]
            · right; right; right; ext i; fin_cases i <;> simp [sw]
          · intro hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            have hmk : ∀ u : Fin 2 → ℝ, IsVertex Q u → IsVertex (sw '' Q) (sw u) := fun u hu =>
              (isVertex_image_iff_of_injOn sw.toAffineMap sw.injective.injOn hu.1).mpr hu
            rcases hw with rfl | rfl | rfl | rfl
            · have : sw ![0, 0] = ![0, 0] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![0, 0] hV00
            · have : sw ![0, 1] = ![1, 0] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![0, 1] hV01
            · have : sw ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![1, 0] hV10
            · have hv3' : IsVertex Q ![p, q] := by
                change (![p, q] : Fin 2 → ℝ) ∈ {v | IsVertex Q v}; rw [hV_set]; simp
              have : sw ![p, q] = ![q, p] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![p, q] hv3'
        exact hquad_contra (sw '' Q) q p hQ'_poly hQ'_VG hV'_set hq_pos hp_pos (by linarith) hq1
      · exact hquad_contra Q p q hQ_poly hQVG hV_set hp_pos hq_pos hpq_gt1 hp1
  · -- CASE |V| = 5: either parallel opposite edges (⇒ pentagonH or clipped square killed) or no parallel opposite edges (⇒ golden pentagon killed)!
    -- Helper: kill any clipped square V = {(0,0),(1,0),(1,1),(r,1),(0,b)} with 0 < r < 1, 0 < b < 1!
    have hkill_clip1 : ∀ (Q' : Set (Fin 2 → ℝ)) (r b : ℝ),
        IsPolytope Q' → IsVertexGenerated Q' →
        {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1, 1], ![r, 1], ![0, b]} →
        0 < r → r < 1 → 0 < b → b < 1 → False := fun Q' r b hP' hVG' hV' hr0 hr1 hb0 hb1 => by
      have hv' : ∀ v, IsVertex Q' v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![1, 1] ∨ v = ![r, 1] ∨ v = ![0, b] := fun v => by
        change v ∈ {w | IsVertex Q' w} ↔ _; rw [hV']; simp
      have h00' : (![0, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inl rfl)).1
      have h10' : (![1, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inl rfl))).1
      have h11' : (![1, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1
      have hr1' : (![r, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
      have h0b' : (![0, b] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1
      have hx1 : ∀ x ∈ Q', x 0 ≤ 1 := fun x hx => by
        have := polygon_halfspace_of_vertices hP' 1 0 1 (fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
      have hy0 : ∀ x ∈ Q', 0 ≤ x 1 := fun x hx => by
        have := polygon_halfspace_of_vertices hP' 0 (-1) 0 (fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
      have hclip : ∀ x ∈ Q', -(1 - b) * x 0 + r * x 1 ≤ r * b :=
        polygon_halfspace_of_vertices hP' (-(1 - b)) r (r * b) fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith
      -- z = ((1 + r/4)/2, (1 - (1-b)/4)/2) ∈ conv{(0,0), (1,0), (1,1)} ⊆ Q'!
      let z : Fin 2 → ℝ := ![(1 + r / 4) / 2, (1 - (1 - b) / 4) / 2]
      have hzQ' : z ∈ Q' := by
        let w11 : ℝ := (1 - (1 - b) / 4) / 2
        let w10 : ℝ := (1 + r / 4) / 2 - w11
        let w00 : ℝ := 1 - (1 + r / 4) / 2
        have hw11 : 0 ≤ w11 := by dsimp [w11]; linarith
        have hw10 : 0 ≤ w10 := by dsimp [w10, w11]; linarith
        have hw00 : 0 ≤ w00 := by dsimp [w00]; linarith
        have hbc : 0 < w10 + w00 := by dsimp [w10, w00, w11]; linarith
        have hm := hP'.convex h10' h00' (div_nonneg hw10 (le_of_lt hbc)) (div_nonneg hw00 (le_of_lt hbc)) (by field_simp [ne_of_gt hbc])
        have hEq : z = w11 • ![1, 1] + (w10 + w00) • ((w10 / (w10 + w00)) • ![1, 0] + (w00 / (w10 + w00)) • ![0, 0]) := by
          ext i; fin_cases i
          · change (1 + r / 4) / 2 = w11 * 1 + (w10 + w00) * (w10 / (w10 + w00) * 1 + w00 / (w10 + w00) * 0)
            have hne := ne_of_gt hbc; field_simp [hne]; dsimp [w11, w10, w00]; ring
          · change (1 - (1 - b) / 4) / 2 = w11 * 1 + (w10 + w00) * (w10 / (w10 + w00) * 0 + w00 / (w10 + w00) * 0)
            dsimp [w11, w10, w00]; ring
        rw [hEq]; exact hP'.convex h11' hm hw11 (le_of_lt hbc) (by dsimp [w11, w10, w00]; ring)
      obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
      have h1 := hx1 _ h2z; have h2 := hy0 _ h2z; have h3 := hclip _ h2z
      rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 <;>
        nlinarith
    -- Helper: kill any clipped square V = {(0,0),(1,0),(1,1),(1-c,1),(1-c,b)} with c > 1, 0 < b < 1!
    have hkill_clip2 : ∀ (Q' : Set (Fin 2 → ℝ)) (c b : ℝ),
        IsPolytope Q' → IsVertexGenerated Q' →
        {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1, 1], ![1 - c, 1], ![1 - c, b]} →
        1 < c → 0 < b → b < 1 → False := fun Q' c b hP' hVG' hV' hc1 hb0 hb1 => by
      have hv' : ∀ v, IsVertex Q' v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![1, 1] ∨ v = ![1 - c, 1] ∨ v = ![1 - c, b] := fun v => by
        change v ∈ {w | IsVertex Q' w} ↔ _; rw [hV']; simp
      have h00' : (![0, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inl rfl)).1
      have h10' : (![1, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inl rfl))).1
      have h11' : (![1, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1
      have hc1' : (![1 - c, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
      have hcb' : (![1 - c, b] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1
      have hx1 : ∀ x ∈ Q', x 0 ≤ 1 := fun x hx => by
        have := polygon_halfspace_of_vertices hP' 1 0 1 (fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
      have hy1 : ∀ x ∈ Q', x 1 ≤ 1 := fun x hx => by
        have := polygon_halfspace_of_vertices hP' 0 1 1 (fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
      have hclip : ∀ x ∈ Q', -b * x 0 + -(c - 1) * x 1 ≤ 0 :=
        polygon_halfspace_of_vertices hP' (-b) (-(c - 1)) 0 fun v hv => by
          rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith
      -- z = ((1 - 3(c-1)/4)/2, (1 + b/4)/2) ∈ conv{(0,0), (1,1), (1-c, 1)}!
      -- Solve w0*(0,0) + w1*(1,1) + w2*(1-c, 1) = z:
      -- w1 + w2 = (1 + b/4)/2, w1 + (1-c)*w2 = (1 - 3(c-1)/4)/2 ⇒ c * w2 = (b/4 + 3(c-1)/4)/2 > 0!
      -- Wait: w1 = (1 + b/4)/2 - w2 = (c + c*b/4 - b/4 - 3c/4 + 3/4) / (2c) = ((c + 3) + b(c - 1)) / (8c) > 0!
      let z : Fin 2 → ℝ := ![(1 - 3 * (c - 1) / 4) / 2, (1 + b / 4) / 2]
      have hzQ' : z ∈ Q' := by
        let w2 : ℝ := (b + 3 * (c - 1)) / (8 * c)
        let w1 : ℝ := (1 + b / 4) / 2 - w2
        let w0 : ℝ := 1 - (1 + b / 4) / 2
        have hw2 : 0 ≤ w2 := div_nonneg (by linarith) (by linarith)
        have hw1 : 0 ≤ w1 := by
          dsimp only [w1, w2]; rw [sub_nonneg, div_le_iff₀ (by linarith : (0 : ℝ) < 8 * c)]; nlinarith
        have hw0 : 0 ≤ w0 := by dsimp only [w0]; linarith
        have hpos : 0 < w1 + w0 := by dsimp only [w1, w0, w2]; rw [show (1 + b / 4) / 2 - (b + 3 * (c - 1)) / (8 * c) + (1 - (1 + b / 4) / 2) = 1 - (b + 3 * (c - 1)) / (8 * c) by ring, sub_pos, div_lt_one (by linarith)]; linarith
        have hm := hP'.convex h11' h00' (div_nonneg hw1 (le_of_lt hpos)) (div_nonneg hw0 (le_of_lt hpos)) (by field_simp [ne_of_gt hpos])
        have hEq : z = w2 • ![1 - c, 1] + (w1 + w0) • ((w1 / (w1 + w0)) • ![1, 1] + (w0 / (w1 + w0)) • ![0, 0]) := by
          ext i; fin_cases i
          · change (1 - 3 * (c - 1) / 4) / 2 = w2 * (1 - c) + (w1 + w0) * (w1 / (w1 + w0) * 1 + w0 / (w1 + w0) * 0)
            have hne := ne_of_gt hpos; field_simp [hne]; dsimp [w2, w1, w0]; field_simp [show c ≠ 0 by linarith]; ring
          · change (1 + b / 4) / 2 = w2 * 1 + (w1 + w0) * (w1 / (w1 + w0) * 1 + w0 / (w1 + w0) * 0)
            have hne := ne_of_gt hpos; field_simp [hne]; dsimp [w2, w1, w0]; field_simp [show c ≠ 0 by linarith]; ring
        rw [hEq]; exact hP'.convex hc1' hm hw2 (le_of_lt hpos) (by dsimp only [w2, w1, w0]; ring)
      obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
      have h1 := hx1 _ h2z; have h2 := hy1 _ h2z; have h3 := hclip _ h2z
      rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 <;>
        nlinarith
    -- Check whether SOME facet of Q has a parallel opposite edge (i.e. max layer has 2 vertices)!
    by_cases hpar_edge : ∃ (H : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ),
        IsFacet Q H ∧ (∀ x ∈ Q, 0 ≤ φ x) ∧ H = {x ∈ Q | φ x = 0} ∧
        ∃ M : ℝ, 0 < M ∧ (∀ x ∈ Q, φ x ≤ M) ∧ 2 ≤ (V.filter fun v => φ v = M).card
    · -- Subcase 5A: parallel opposite edges!
      rcases hpar_edge with ⟨H, φ, hHfac, hφ_nn, hH_eq, M, hM_pos, hφ_le, htop_ge2⟩
      have hH_exp : IsExposedFace Q H := ⟨hHfac.1, hHfac.2.1, hHfac.2.2.2.1⟩
      have hH_poly : IsPolytope H := hH_exp.isPolytope hQ_poly
      have hH_dim : affineDim H = 1 := by have := hHfac.2.2.2.2; omega
      have hbot_card : (V.filter fun v => φ v = 0).card = 2 := by
        have hφ_nz : φ.linear ≠ 0 := fun h0 => hHfac.2.2.1 (Set.Subset.antisymm hHfac.1 fun z hz => by
          obtain ⟨x0, hx0⟩ := hHfac.2.1
          have h1 := φ.linear_apply_vsub z x0; rw [h0] at h1; simp only [vsub_eq_sub, LinearMap.zero_apply, ((hH_eq ▸ hx0).2), sub_zero] at h1
          exact hH_eq.symm ▸ ⟨hz, h1.symm⟩)
        have hle2 : (V.filter fun v => φ v = 0).card ≤ 2 := by
          have h := polygon_vertices_on_line_le_two hQ_poly φ hφ_nz 0
          have hEq : ((V.filter fun v => φ v = 0 : Finset _) : Set _) = {v | IsVertex Q v ∧ φ v = 0} := by ext v; simp [hV_mem]
          rw [← hEq, Set.ncard_coe_finset] at h; exact h
        have hne_ext : (Set.extremePoints ℝ H).Nonempty := by
          have : (convexHull ℝ (Set.extremePoints ℝ H)).Nonempty := by rw [← hH_poly.eq_convexHull_extremePoints]; exact hHfac.2.1
          exact convexHull_nonempty_iff.mp this
        obtain ⟨u₀, hu₀⟩ := hne_ext
        have hex_u1 : ∃ u₁, IsVertex H u₁ ∧ u₁ ≠ u₀ := by
          by_contra hall; push Not at hall
          have hEq : H = {u₀} := Set.Subset.antisymm (by rw [hH_poly.eq_convexHull_extremePoints]; exact (convexHull_mono fun v hv => hall v hv).trans (by rw [convexHull_singleton])) (Set.singleton_subset_iff.mpr hu₀.1)
          rw [hEq, affineDim, vectorSpan_singleton, finrank_bot] at hH_dim; omega
        obtain ⟨u₁, hu₁, hu10⟩ := hex_u1
        have hsub : ({u₀, u₁} : Finset _) ⊆ V.filter fun v => φ v = 0 := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(hV_mem _).mpr (hH_exp.isVertex_of_isVertex hu₀), (hH_eq ▸ hu₀.1).2⟩
          · exact Finset.mem_filter.mpr ⟨(hV_mem _).mpr (hH_exp.isVertex_of_isVertex hu₁), (hH_eq ▸ hu₁.1).2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hu10.symm] at this; omega
      have hφ_nz : φ.linear ≠ 0 := fun h0 => hHfac.2.2.1 (Set.Subset.antisymm hHfac.1 fun z hz => by
        obtain ⟨x0, hx0⟩ := hHfac.2.1
        have h1 := φ.linear_apply_vsub z x0; rw [h0] at h1; simp only [vsub_eq_sub, LinearMap.zero_apply, ((hH_eq ▸ hx0).2), sub_zero] at h1
        exact hH_eq.symm ▸ ⟨hz, h1.symm⟩)
      have htop_card : (V.filter fun v => φ v = M).card = 2 := by
        have hle2 : (V.filter fun v => φ v = M).card ≤ 2 := by
          have h := polygon_vertices_on_line_le_two hQ_poly φ hφ_nz M
          have hEq : ((V.filter fun v => φ v = M : Finset _) : Set _) = {v | IsVertex Q v ∧ φ v = M} := by ext v; simp [hV_mem]
          rw [← hEq, Set.ncard_coe_finset] at h; exact h
        omega
      obtain ⟨w₀, w₁, hw01, hbot_eq⟩ := Finset.card_eq_two.mp hbot_card
      obtain ⟨w₂, w₃, hw23, htop_eq⟩ := Finset.card_eq_two.mp htop_card
      have hw0_f : w₀ ∈ V ∧ φ w₀ = 0 := Finset.mem_filter.mp (hbot_eq.symm ▸ Finset.mem_insert_self _ _)
      have hw1_f : w₁ ∈ V ∧ φ w₁ = 0 := Finset.mem_filter.mp (hbot_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hw2_f : w₂ ∈ V ∧ φ w₂ = M := Finset.mem_filter.mp (htop_eq.symm ▸ Finset.mem_insert_self _ _)
      have hw3_f : w₃ ∈ V ∧ φ w₃ = M := Finset.mem_filter.mp (htop_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hmid_card : (V \ {w₀, w₁, w₂, w₃}).card = 1 := by
        have hsub : ({w₀, w₁, w₂, w₃} : Finset _) ⊆ V := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hw0_f.1; exact hw1_f.1; exact hw2_f.1; exact hw3_f.1]
        have h02 : w₀ ≠ w₂ := fun h => by rw [h] at hw0_f; linarith [hw0_f.2, hw2_f.2]
        have h03 : w₀ ≠ w₃ := fun h => by rw [h] at hw0_f; linarith [hw0_f.2, hw3_f.2]
        have h12 : w₁ ≠ w₂ := fun h => by rw [h] at hw1_f; linarith [hw1_f.2, hw2_f.2]
        have h13 : w₁ ≠ w₃ := fun h => by rw [h] at hw1_f; linarith [hw1_f.2, hw3_f.2]
        have h4c : ({w₀, w₁, w₂, w₃} : Finset _).card = 4 := by
          simp [Finset.card_insert_of_notMem, hw01, h02, h03, h12, h13, hw23]
        rw [Finset.card_sdiff_of_subset hsub, h4c, hcard5]
      obtain ⟨w₄, hw4_eq⟩ := Finset.card_eq_one.mp hmid_card
      have hw4_mem := hw4_eq.symm ▸ Finset.mem_singleton_self w₄
      have hw4_V : w₄ ∈ V := (Finset.mem_sdiff.mp hw4_mem).1
      have hw4_not : w₄ ∉ ({w₀, w₁, w₂, w₃} : Finset _) := (Finset.mem_sdiff.mp hw4_mem).2
      have hw4_bd : 0 < φ w₄ ∧ φ w₄ < M := by
        have h0 := hφ_nn w₄ ((hV_mem w₄).mp hw4_V).1
        have h1 := hφ_le w₄ ((hV_mem w₄).mp hw4_V).1
        refine ⟨lt_of_le_of_ne h0 fun h => hw4_not (by
          have : w₄ ∈ V.filter fun v => φ v = 0 := Finset.mem_filter.mpr ⟨hw4_V, h.symm⟩
          rw [hbot_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto),
          lt_of_le_of_ne h1 fun h => hw4_not (by
          have : w₄ ∈ V.filter fun v => φ v = M := Finset.mem_filter.mpr ⟨hw4_V, h⟩
          rw [htop_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)⟩
      -- Map w₀ ↦ (0, 0), w₁ ↦ (1, 0), w₂ ↦ (0, 1) via an affine equiv T₀ (since φ w₀ = φ w₁ = 0 < M = φ w₂)!
      have hlin_ind : LinearIndependent ℝ ![w₁ - w₀, w₂ - w₀] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hφc := congrArg φ.linear hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, map_zero] at hφc
        have h1 : φ.linear (w₁ - w₀) = 0 := by
          have := φ.linear_apply_vsub w₁ w₀; simp only [vsub_eq_sub, hw1_f.2, hw0_f.2, sub_self] at this; exact this
        have h2 : φ.linear (w₂ - w₀) = M := by
          have := φ.linear_apply_vsub w₂ w₀; simp only [vsub_eq_sub, hw2_f.2, hw0_f.2, sub_zero] at this; exact this
        rw [h1, h2, smul_zero, zero_add, smul_eq_mul] at hφc
        have hc1 : c 1 = 0 := (mul_eq_zero.mp hφc).resolve_right (ne_of_gt hM_pos)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, zero_smul, add_zero] at hc
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hw01.symm)
        intro i; fin_cases i <;> [exact hc0; exact hc1]
      let B0 : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := basisOfLinearIndependentOfCardEqFinrank hlin_ind (by simp)
      let T0 : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
        B0.equivFun.toLinearMap.toAffineMap - AffineMap.const ℝ _ (B0.equivFun w₀)
      have hT0_inj : Function.Injective T0 := fun a b h =>
        B0.equivFun.injective (sub_left_injective h)
      have hT0_apply : ∀ x, T0 x = B0.equivFun (x - w₀) := fun x => by
        change B0.equivFun x - B0.equivFun w₀ = B0.equivFun (x - w₀); rw [map_sub]
      have hT0_w0 : T0 w₀ = ![0, 0] := by rw [hT0_apply, sub_self, map_zero]; ext i; fin_cases i <;> rfl
      have hT0_w1 : T0 w₁ = ![1, 0] := by
        rw [hT0_apply]; have : w₁ - w₀ = B0 0 := by simp [B0]
        rw [this]; ext i; fin_cases i <;> simp [B0.equivFun_self, Pi.single_apply]
      have hT0_w2 : T0 w₂ = ![0, 1] := by
        rw [hT0_apply]; have : w₂ - w₀ = B0 1 := by simp [B0]
        rw [this]; ext i; fin_cases i <;> simp [B0.equivFun_self, Pi.single_apply]
      have hT0_y : ∀ x : Fin 2 → ℝ, T0 x 1 = φ x / M := fun x => by
        have hdecomp : x - w₀ = (T0 x 0) • (w₁ - w₀) + (T0 x 1) • (w₂ - w₀) := by
          have := (B0.sum_repr (x - w₀)).symm
          rw [Fin.sum_univ_two] at this; simpa [B0, hT0_apply] using this
        have h1 := φ.linear_apply_vsub x w₀; simp only [vsub_eq_sub, hw0_f.2, sub_zero] at h1
        rw [hdecomp, map_add, map_smul, map_smul] at h1
        have hφ1 : φ.linear (w₁ - w₀) = 0 := by
          have := φ.linear_apply_vsub w₁ w₀; simp only [vsub_eq_sub, hw1_f.2, hw0_f.2, sub_self] at this; exact this
        have hφ2 : φ.linear (w₂ - w₀) = M := by
          have := φ.linear_apply_vsub w₂ w₀; simp only [vsub_eq_sub, hw2_f.2, hw0_f.2, sub_zero] at this; exact this
        rw [hφ1, hφ2, smul_zero, zero_add, smul_eq_mul] at h1
        exact (eq_div_iff (ne_of_gt hM_pos)).mpr h1
      -- In T0 '' Q, bottom edge is [(0,0),(1,0)], top edge is [(xL,1),(xR,1)] with xL < xR, middle vertex is (u0, b0) with 0 < b0 < 1!
      let x3 := T0 w₃ 0
      have hx3_ne : x3 ≠ 0 := fun h0 => hw23 (hT0_inj (by
        ext i; fin_cases i
        · rw [hT0_w2]; simp [x3] at h0 ⊢; exact h0.symm
        · change T0 w₂ 1 = T0 w₃ 1; rw [hT0_y w₂, hT0_y w₃, hw2_f.2, hw3_f.2]))
      let xL := min 0 x3; let xR := max 0 x3
      have hxLR : xL < xR := by dsimp [xL, xR]; rcases lt_or_gt_of_ne hx3_ne with h | h <;> simp [le_of_lt h, h]
      let u0 := T0 w₄ 0; let b0 := T0 w₄ 1
      have hb0_pos : 0 < b0 := by dsimp [b0]; rw [hT0_y]; exact div_pos hw4_bd.1 hM_pos
      have hb0_lt1 : b0 < 1 := by dsimp [b0]; rw [hT0_y]; exact (div_lt_one hM_pos).mpr hw4_bd.2
      -- One of the two sides (left: (0,0)-(xL,1), right: (1,0)-(xR,1)) has w₄ on its interior side!
      -- Check: (1 - b0)*0 + b0*xL = b0*xL < (1 - b0)*1 + b0*xR = 1 - b0 + b0*xR (since 1 - b0 > 0 and xL < xR)!
      -- Wait: u0 cannot be BOTH ≤ b0*xL AND ≥ 1 - b0 + b0*xR!
      -- Actually u0 CANNOT be in [b0*xL, 1 - b0 + b0*xR] either, because then (u0, b0) ∈ conv{(0,0),(1,0),(xL,1),(xR,1)}!
      have hu0_out : u0 < b0 * xL ∨ 1 - b0 + b0 * xR < u0 := by
        by_contra hmid; push Not at hmid
        -- (u0, b0) is a convex combination of (b0*xL, b0) ∈ [(0,0),(xL,1)] and (1 - b0 + b0*xR, b0) ∈ [(1,0),(xR,1)]!
        have hT0_conv : Convex ℝ (T0 '' Q) := (isPolytope_image_of_affineMap hQ_poly T0).convex
        have h00_T : (![0, 0] : Fin 2 → ℝ) ∈ T0 '' Q := hT0_w0 ▸ ⟨w₀, ((hV_mem _).mp hw0_f.1).1, rfl⟩
        have h10_T : (![1, 0] : Fin 2 → ℝ) ∈ T0 '' Q := hT0_w1 ▸ ⟨w₁, ((hV_mem _).mp hw1_f.1).1, rfl⟩
        have hxL_T : ![xL, (1 : ℝ)] ∈ T0 '' Q := by
          dsimp [xL]; rcases le_total 0 x3 with h | h
          · rw [min_eq_left h]; exact hT0_w2 ▸ ⟨w₂, ((hV_mem _).mp hw2_f.1).1, rfl⟩
          · rw [min_eq_right h]; refine ⟨w₃, ((hV_mem _).mp hw3_f.1).1, ?_⟩
            ext i; fin_cases i; rfl; change T0 w₃ 1 = 1; rw [hT0_y, hw3_f.2, div_self (ne_of_gt hM_pos)]
        have hxR_T : ![xR, (1 : ℝ)] ∈ T0 '' Q := by
          dsimp [xR]; rcases le_total 0 x3 with h | h
          · rw [max_eq_right h]; refine ⟨w₃, ((hV_mem _).mp hw3_f.1).1, ?_⟩
            ext i; fin_cases i; rfl; change T0 w₃ 1 = 1; rw [hT0_y, hw3_f.2, div_self (ne_of_gt hM_pos)]
          · rw [max_eq_left h]; exact hT0_w2 ▸ ⟨w₂, ((hV_mem _).mp hw2_f.1).1, rfl⟩
        have hL_pt : ![b0 * xL, b0] ∈ T0 '' Q := by
          have : ![b0 * xL, b0] = (1 - b0) • ![0, 0] + b0 • ![xL, 1] := by ext i; fin_cases i <;> simp
          rw [this]; exact hT0_conv h00_T hxL_T (by linarith) (le_of_lt hb0_pos) (by ring)
        have hR_pt : ![1 - b0 + b0 * xR, b0] ∈ T0 '' Q := by
          have : ![1 - b0 + b0 * xR, b0] = (1 - b0) • ![1, 0] + b0 • ![xR, 1] := by ext i; fin_cases i <;> simp
          rw [this]; exact hT0_conv h10_T hxR_T (by linarith) (le_of_lt hb0_pos) (by ring)
        have hw4_T : IsVertex (T0 '' Q) ![u0, b0] := by
          have hEq : T0 w₄ = ![u0, b0] := by ext i; fin_cases i <;> rfl
          exact hEq ▸ (isVertex_image_iff_of_injOn T0 hT0_inj.injOn ((hV_mem _).mp hw4_V).1).mpr ((hV_mem _).mp hw4_V)
        have hgap : b0 * xL < 1 - b0 + b0 * xR := by nlinarith
        by_cases hL_eq : u0 = b0 * xL
        · have hseg : (![u0, b0] : Fin 2 → ℝ) ∈ openSegment ℝ ![0, 0] ![xL, 1] :=
            ⟨1 - b0, b0, sub_pos.mpr hb0_lt1, hb0_pos, by ring, by ext i; fin_cases i <;> simp [hL_eq]⟩
          have := congrFun (hw4_T.2 h00_T hxL_T hseg) 1; simp at this; linarith
        · by_cases hR_eq : u0 = 1 - b0 + b0 * xR
          · have hseg : (![u0, b0] : Fin 2 → ℝ) ∈ openSegment ℝ ![1, 0] ![xR, 1] :=
              ⟨1 - b0, b0, sub_pos.mpr hb0_lt1, hb0_pos, by ring, by ext i; fin_cases i <;> simp [hR_eq]⟩
            have := congrFun (hw4_T.2 h10_T hxR_T hseg) 1; simp at this; linarith
          · let lam := (u0 - b0 * xL) / ((1 - b0 + b0 * xR) - b0 * xL)
            have hlam0 : 0 < lam := div_pos (sub_pos.mpr (lt_of_le_of_ne hmid.1 (Ne.symm hL_eq))) (sub_pos.mpr hgap)
            have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hgap)).mpr (by linarith [lt_of_le_of_ne hmid.2 hR_eq])
            have hseg : (![u0, b0] : Fin 2 → ℝ) ∈ openSegment ℝ ![b0 * xL, b0] ![1 - b0 + b0 * xR, b0] :=
              ⟨1 - lam, lam, sub_pos.mpr hlam1, hlam0, by ring, by
                ext i; fin_cases i
                · change (1 - lam) * (b0 * xL) + lam * (1 - b0 + b0 * xR) = u0
                  dsimp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hgap)]; ring
                · change (1 - lam) * b0 + lam * b0 = b0; ring⟩
            have := congrFun (hw4_T.2 hL_pt hR_pt hseg) 0; simp at this; exact hL_eq this.symm
      -- Normalize so that the direct vertical edge is x = 1 ([(1,0),(1,1)]), top is (1-c, 1) (c > 0), middle is (u, b) with u < (1-c)*b and u < 1!
      have h5A_norm : ∀ (Q' : Set (Fin 2 → ℝ)) (c u b : ℝ),
          IsAffineEquivSet Q Q' → IsPolytope Q' → IsThreeLevel Q' → IsVertexGenerated Q' →
          {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1, 1], ![1 - c, 1], ![u, b]} →
          0 < c → 0 < b → b < 1 → u < (1 - c) * b → u < 1 →
          IsAffineEquivSet Q pentagonH := fun Q' c u b hEqQQ' hP' h3' hVG' hV' hc0 hb0 hb1 hub hu1 => by
        have hv' : ∀ v, IsVertex Q' v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![1, 1] ∨ v = ![1 - c, 1] ∨ v = ![u, b] := fun v => by
          change v ∈ {w | IsVertex Q' w} ↔ _; rw [hV']; simp
        have hQ'_dim : affineDim Q' = 2 := by
          rcases hEqQQ' with ⟨e, hinj, rfl⟩; exact (affineDim_image_of_injOn e hinj).trans hQ_dim
        -- Apply 3-levelness to the right edge x = 1: {x ∈ Q' | 1 - x 0 = 0} is a facet of Q'!
        have hx_le1 : ∀ x ∈ Q', x 0 ≤ 1 := fun x hx => by
          have := polygon_halfspace_of_vertices hP' 1 0 1 (fun v hv => by
            rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
        let φR : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - (LinearMap.proj (0 : Fin 2)).toAffineMap
        have hFR_fac : IsFacet Q' {x ∈ Q' | φR x = 0} := by
          have h10' : (![1, 0] : Fin 2 → ℝ) ∈ {x ∈ Q' | φR x = 0} := ⟨((hv' _).mpr (Or.inr (Or.inl rfl))).1, by simp [φR]⟩
          have h11' : (![1, 1] : Fin 2 → ℝ) ∈ {x ∈ Q' | φR x = 0} := ⟨((hv' _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1, by simp [φR]⟩
          have hneQ : {x ∈ Q' | φR x = 0} ≠ Q' := fun hEq => by
            have : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q' | φR x = 0} := hEq.symm ▸ ((hv' _).mpr (Or.inl rfl)).1
            simp [φR] at this
          have hdim1 : affineDim {x ∈ Q' | φR x = 0} = 1 := by
            have hge1 : 1 ≤ affineDim {x ∈ Q' | φR x = 0} := by
              have hle : Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ) - ![1, 0]} ≤ vectorSpan ℝ {x ∈ Q' | φR x = 0} :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (![1, 1] : Fin 2 → ℝ) ![1, 0] ▸ vsub_mem_vectorSpan ℝ h11' h10'))
              have hne : (![1, 1] : Fin 2 → ℝ) - ![1, 0] ≠ 0 := fun h => by have := congrFun h 1; norm_num at this
              have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
            have hle1 : affineDim {x ∈ Q' | φR x = 0} < 2 := by
              have hle2 : affineDim {x ∈ Q' | φR x = 0} ≤ affineDim Q' := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
              have hne2 : affineDim {x ∈ Q' | φR x = 0} ≠ 2 := fun hEq => by
                have hvec : vectorSpan ℝ {x ∈ Q' | φR x = 0} = vectorSpan ℝ Q' :=
                  Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ h => h.1) (hEq.trans hQ'_dim.symm)
                have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q' | φR x = 0}) (φ := φR) (c := 0) (fun _ h => h.2)
                have h0 := hvan (![0, 0] - ![1, 0]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ ((hv' _).mpr (Or.inl rfl)).1 h10'.1)
                have h1 := φR.linear_apply_vsub ![0, 0] ![1, 0]; simp [φR] at h1 h0
              omega
            omega
          exact ⟨fun _ h => h.1, ⟨![1, 0], h10'⟩, hneQ, ⟨φR, fun x hx => sub_nonneg.mpr (hx_le1 x hx), rfl⟩, by omega⟩
        have h3R := h3' _ hFR_fac φR (fun x hx => sub_nonneg.mpr (hx_le1 x hx)) rfl
        have himgR : φR '' {v | IsVertex Q' v} = ({0, 1, c, 1 - u} : Set ℝ) := by
          rw [hV']; ext t; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, φR]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases hw with rfl | rfl | rfl | rfl | rfl
            · right; left; simp
            · left; simp
            · left; simp
            · right; right; left; change 1 - (1 - c) = c; ring
            · right; right; right; simp
          · rintro (ht | ht | ht | ht) <;> rw [ht]
            · exact ⟨![1, 0], by simp, by simp⟩
            · exact ⟨![0, 0], by simp, by simp⟩
            · exact ⟨![1 - c, 1], by simp, by change 1 - (1 - c) = c; ring⟩
            · exact ⟨![u, b], by simp, by simp⟩
        rw [himgR] at h3R
        -- Since {0, 1, c, 1 - u} has ≤ 3 elements and 0 ≠ 1, 0 < c, 0 < 1 - u, we have c = 1 ∨ u = 0 ∨ u = 1 - c!
        have h3cases : c = 1 ∨ u = 0 ∨ u = 1 - c := by
          by_contra hnot; push Not at hnot
          have hcard4 : ({(0 : ℝ), 1, c, 1 - u} : Finset ℝ).card = 4 := by
            have h01 : (0 : ℝ) ≠ 1 := by norm_num
            have h0c : (0 : ℝ) ≠ c := ne_of_lt hc0
            have h0u : (0 : ℝ) ≠ 1 - u := by linarith
            have h1c : (1 : ℝ) ≠ c := Ne.symm hnot.1
            have h1u : (1 : ℝ) ≠ 1 - u := fun h => hnot.2.1 (by linarith)
            have hcu : c ≠ 1 - u := fun h => hnot.2.2 (by linarith)
            simp [Finset.card_insert_of_notMem, h01, h0c, h0u, h1c, h1u, hcu]
          have hEq_set : ({(0 : ℝ), 1, c, 1 - u} : Set ℝ) = (({(0 : ℝ), 1, c, 1 - u} : Finset ℝ) : Set ℝ) := by simp
          rw [hEq_set, Set.ncard_coe_finset, hcard4] at h3R; omega
        rcases h3cases with rfl | rfl | rfl
        · -- c = 1, so V' = {(0,0),(1,0),(1,1),(0,1),(u,b)} with u < 0, 0 < b < 1!
          have hu_neg : u < 0 := by linarith
          let a := -u
          have ha_pos : 0 < a := by dsimp [a]; linarith
          have hu_eq : u = -a := by dsimp [a]; ring
          -- Edge 1: [(0,0), (-a, b)], functional φ1(x,y) = b*x + a*y ≥ 0!
          let φ1 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
            ((b • LinearMap.proj (0 : Fin 2) + a • LinearMap.proj (1 : Fin 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
          have hφ1_eval : ∀ x : Fin 2 → ℝ, φ1 x = b * x 0 + a * x 1 := fun x => by simp [φ1]
          have hφ1_nn : ∀ x ∈ Q', 0 ≤ φ1 x := fun x hx => by
            have := polygon_halfspace_of_vertices hP' (-b) (-a) 0 (fun v hv => by
              rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp [hu_eq] <;> nlinarith) x hx
            rw [hφ1_eval]; linarith
          have hF1_fac : IsFacet Q' {x ∈ Q' | φ1 x = 0} := by
            have h00' : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ1 x = 0} := ⟨((hv' _).mpr (Or.inl rfl)).1, by rw [hφ1_eval]; simp⟩
            have hub' : (![u, b] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ1 x = 0} := ⟨((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1, by rw [hφ1_eval]; simp [hu_eq]; ring⟩
            have hneQ : {x ∈ Q' | φ1 x = 0} ≠ Q' := fun hEq => by
              have hmem : (![1, 0] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ1 x = 0} := hEq.symm ▸ ((hv' _).mpr (Or.inr (Or.inl rfl))).1
              have h0 := hmem.2; rw [hφ1_eval] at h0; simp at h0; linarith
            have hdim1 : affineDim {x ∈ Q' | φ1 x = 0} = 1 := by
              have hge1 : 1 ≤ affineDim {x ∈ Q' | φ1 x = 0} := by
                have hle : Submodule.span ℝ {(![u, b] : Fin 2 → ℝ) - ![0, 0]} ≤ vectorSpan ℝ {x ∈ Q' | φ1 x = 0} :=
                  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (G := Fin 2 → ℝ) _ _ ▸ vsub_mem_vectorSpan ℝ hub' h00'))
                have hne : (![u, b] : Fin 2 → ℝ) - ![0, 0] ≠ 0 := fun h => by have := congrFun h 1; simp at this; linarith
                have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
              have hle2 : affineDim {x ∈ Q' | φ1 x = 0} ≤ affineDim Q' := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
              have hne2 : affineDim {x ∈ Q' | φ1 x = 0} ≠ 2 := fun hEq => by
                have hvec : vectorSpan ℝ {x ∈ Q' | φ1 x = 0} = vectorSpan ℝ Q' :=
                  Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ h => h.1) (hEq.trans hQ'_dim.symm)
                have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q' | φ1 x = 0}) (φ := φ1) (c := 0) (fun _ h => h.2)
                have h0 := hvan (![1, 0] - ![0, 0]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ ((hv' _).mpr (Or.inr (Or.inl rfl))).1 h00'.1)
                have : b * 1 + a * 0 = 0 := by simpa [φ1] using h0
                linarith
              omega
            exact ⟨fun _ h => h.1, ⟨![0, 0], h00'⟩, hneQ, ⟨φ1, hφ1_nn, rfl⟩, by omega⟩
          have h3_1 := h3' _ hF1_fac φ1 hφ1_nn rfl
          have hab : a = b := by
            by_contra hne
            have hsub : (({0, b, a, a + b} : Finset ℝ) : Set ℝ) ⊆ φ1 '' {v | IsVertex Q' v} := by
              intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact ⟨![0, 0], (hv' _).mpr (Or.inl rfl), by rw [hφ1_eval]; simp⟩
              · exact ⟨![1, 0], (hv' _).mpr (Or.inr (Or.inl rfl)), by rw [hφ1_eval]; simp⟩
              · exact ⟨![1 - 1, 1], (hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [hφ1_eval]; simp⟩
              · exact ⟨![1, 1], (hv' _).mpr (Or.inr (Or.inr (Or.inl rfl))), by rw [hφ1_eval]; simp; ring⟩
            have hcard4 : ({0, b, a, a + b} : Finset ℝ).card = 4 := by
              have hba : b ≠ a := Ne.symm hne
              simp [Finset.card_insert_of_notMem, ne_of_lt hb0, ne_of_lt ha_pos, show (0 : ℝ) ≠ a + b by linarith,
                hba, show b ≠ a + b by linarith, show a ≠ a + b by linarith]
            have hfin_img : (φ1 '' {v | IsVertex Q' v}).Finite := by rw [hV']; simp
            have hle := Set.ncard_le_ncard hsub hfin_img; rw [Set.ncard_coe_finset, hcard4] at hle; omega
          -- Edge 2: [(-a, a), (0, 1)], functional φ2(x, y) = (1 - a)*x - a*y + a ≥ 0!
          let φ2 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
            (((1 - a) • LinearMap.proj (0 : Fin 2) - a • LinearMap.proj (1 : Fin 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ a
          have hφ2_eval : ∀ x : Fin 2 → ℝ, φ2 x = (1 - a) * x 0 - a * x 1 + a := fun x => by simp [φ2]
          have hφ2_nn : ∀ x ∈ Q', 0 ≤ φ2 x := fun x hx => by
            have := polygon_halfspace_of_vertices hP' (-(1 - a)) a a (fun v hv => by
              rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp [hu_eq, ← hab] <;> nlinarith) x hx
            rw [hφ2_eval]; linarith
          have hF2_fac : IsFacet Q' {x ∈ Q' | φ2 x = 0} := by
            have h01' : (![1 - 1, 1] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ2 x = 0} := ⟨((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1, by rw [hφ2_eval]; simp⟩
            have hub' : (![u, b] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ2 x = 0} := ⟨((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1, by rw [hφ2_eval]; simp [hu_eq, ← hab]; ring⟩
            have hneQ : {x ∈ Q' | φ2 x = 0} ≠ Q' := fun hEq => by
              have hmem : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q' | φ2 x = 0} := hEq.symm ▸ ((hv' _).mpr (Or.inl rfl)).1
              have h0 := hmem.2; rw [hφ2_eval] at h0; simp at h0; linarith
            have hdim1 : affineDim {x ∈ Q' | φ2 x = 0} = 1 := by
              have hge1 : 1 ≤ affineDim {x ∈ Q' | φ2 x = 0} := by
                have hle : Submodule.span ℝ {(![u, b] : Fin 2 → ℝ) - ![1 - 1, 1]} ≤ vectorSpan ℝ {x ∈ Q' | φ2 x = 0} :=
                  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (G := Fin 2 → ℝ) _ _ ▸ vsub_mem_vectorSpan ℝ hub' h01'))
                have hne : (![u, b] : Fin 2 → ℝ) - ![1 - 1, 1] ≠ 0 := fun h => by have := congrFun h 1; simp at this; linarith
                have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
              have hle2 : affineDim {x ∈ Q' | φ2 x = 0} ≤ affineDim Q' := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
              have hne2 : affineDim {x ∈ Q' | φ2 x = 0} ≠ 2 := fun hEq => by
                have hvec : vectorSpan ℝ {x ∈ Q' | φ2 x = 0} = vectorSpan ℝ Q' :=
                  Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ fun _ h => h.1) (hEq.trans hQ'_dim.symm)
                have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q' | φ2 x = 0}) (φ := φ2) (c := 0) (fun _ h => h.2)
                have h0 := hvan (![0, 0] - ![1 - 1, 1]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ ((hv' _).mpr (Or.inl rfl)).1 h01'.1)
                have : (1 - a) * (0 - (1 - 1)) - a * (0 - 1) = 0 := by simpa [φ2] using h0
                linarith
              omega
            exact ⟨fun _ h => h.1, ⟨![1 - 1, 1], h01'⟩, hneQ, ⟨φ2, hφ2_nn, rfl⟩, by omega⟩
          have h3_2 := h3' _ hF2_fac φ2 hφ2_nn rfl
          have ha_half : a = 1 / 2 := by
            by_contra hne
            have hsub : (({0, a, 1 - a, 1} : Finset ℝ) : Set ℝ) ⊆ φ2 '' {v | IsVertex Q' v} := by
              intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · exact ⟨![1 - 1, 1], (hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [hφ2_eval]; simp⟩
              · exact ⟨![0, 0], (hv' _).mpr (Or.inl rfl), by rw [hφ2_eval]; simp⟩
              · exact ⟨![1, 1], (hv' _).mpr (Or.inr (Or.inr (Or.inl rfl))), by rw [hφ2_eval]; simp⟩
              · exact ⟨![1, 0], (hv' _).mpr (Or.inr (Or.inl rfl)), by rw [hφ2_eval]; simp⟩
            have hcard4 : ({0, a, 1 - a, 1} : Finset ℝ).card = 4 := by
              have hne1 : a ≠ 1 - a := fun h => hne (by linarith)
              have hne2 : (0 : ℝ) ≠ 1 - a := by linarith
              have hne3 : a ≠ 1 := by linarith
              have hne4 : 1 - a ≠ 1 := by linarith
              simp [Finset.card_insert_of_notMem, ne_of_lt ha_pos, hne2,
                show (0 : ℝ) ≠ 1 by norm_num, hne1, hne3, hne4]
            have hfin_img : (φ2 '' {v | IsVertex Q' v}).Finite := by rw [hV']; simp
            have hle := Set.ncard_le_ncard hsub hfin_img; rw [Set.ncard_coe_finset, hcard4] at hle; omega
          have hQ'_eq_H : Q' = pentagonH := by
            rw [hP'.eq_convexHull_extremePoints]
            change convexHull ℝ {v | IsVertex Q' v} = pentagonH
            rw [hV', pentagonH_eq_convexHull_verts]
            congr 1; ext w; simp only [pentagonH_verts, pH_A, pH_B, pH_C, pH_D, pH_E,
              Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            have h11 : (![1 - (1 : ℝ), 1] : Fin 2 → ℝ) = ![0, 1] := by ext i; fin_cases i <;> norm_num
            have hub : (![u, b] : Fin 2 → ℝ) = ![(-1 / 2 : ℝ), (1 / 2 : ℝ)] := by
              ext i; fin_cases i <;> simp [hu_eq, ← hab, ha_half] <;> norm_num
            rw [h11, hub]
          rw [← hQ'_eq_H]; exact hEqQQ'
        · -- u = 0 ⇒ 0 < 1 - c < 1, clipped square #1!
          have hc_lt1 : c < 1 := by nlinarith
          exact False.elim (hkill_clip1 Q' (1 - c) b hP' hVG' hV' (by linarith) (by linarith) hb0 hb1)
        · -- u = 1 - c ⇒ 1 - c < 0 (i.e. c > 1), clipped square #2!
          have hc_gt1 : 1 < c := by nlinarith
          exact False.elim (hkill_clip2 Q' c b hP' hVG' hV' hc_gt1 hb0 hb1)
      -- Now apply h5A_norm by shearing T0 '' Q!
      right; left
      rcases hu0_out with hleft | hright
      · -- u0 < b0 * xL: right edge [(1, 0), (xR, 1)] is direct! Shear SL(x, y) = (x + (1 - xR)*y, y)!
        let SL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun x => ![x 0 + (1 - xR) * x 1, x 1]
            map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun r a => by ext i; fin_cases i <;> simp <;> ring }
        have hSL_inj : Function.Injective SL := fun a b h => by
          have h0 := congrFun h 0; have h1 := congrFun h 1
          simp only [SL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
          ext i; fin_cases i
          · change a 0 = b 0; have h1' : a 1 = b 1 := (by linarith); rw [h1'] at h0; linarith
          · change a 1 = b 1; linarith
        let eAll : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := SL.toAffineMap.comp T0
        have heAll_inj : Function.Injective eAll := hSL_inj.comp hT0_inj
        let Q' := eAll '' Q
        have hEqQQ' : IsAffineEquivSet Q Q' := ⟨eAll, heAll_inj.injOn, rfl⟩
        have hV' : {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1, 1], ![1 - (xR - xL), 1], ![u0 + (1 - xR) * b0, b0]} := by
          have hV_5 : V = {w₀, w₁, w₂, w₃, w₄} := by
            ext w; constructor
            · intro hw; by_cases h4 : w ∈ ({w₀, w₁, w₂, w₃} : Finset _)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢; tauto
              · have : w ∈ V \ {w₀, w₁, w₂, w₃} := Finset.mem_sdiff.mpr ⟨hw, h4⟩
                rw [hw4_eq, Finset.mem_singleton] at this; simp [this]
            · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl <;> [exact hw0_f.1; exact hw1_f.1; exact hw2_f.1; exact hw3_f.1; exact hw4_V]
          have hImg_verts : {v | IsVertex Q' v} = eAll '' {v | IsVertex Q v} := by
            ext v; constructor
            · intro hv; obtain ⟨x, hx, rfl⟩ := hv.1
              exact ⟨x, (isVertex_image_iff_of_injOn eAll heAll_inj.injOn hx).mp hv, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact (isVertex_image_iff_of_injOn eAll heAll_inj.injOn hx.1).mpr hx
          have hV_coe : (V : Set (Fin 2 → ℝ)) = {v | IsVertex Q v} := hV_fin.coe_toFinset
          rw [hImg_verts, ← hV_coe, hV_5]
          have he0 : eAll w₀ = ![0, 0] := by change SL (T0 w₀) = _; rw [hT0_w0]; ext i; fin_cases i <;> simp [SL]
          have he1 : eAll w₁ = ![1, 0] := by change SL (T0 w₁) = _; rw [hT0_w1]; ext i; fin_cases i <;> simp [SL]
          have he4 : eAll w₄ = ![u0 + (1 - xR) * b0, b0] := by
            change SL (T0 w₄) = _; ext i; fin_cases i <;> simp [SL, u0, b0]
          have he23 : ({eAll w₂, eAll w₃} : Set (Fin 2 → ℝ)) = {![1, 1], ![1 - (xR - xL), 1]} := by
            have he2 : eAll w₂ = ![1 - xR, 1] := by change SL (T0 w₂) = _; rw [hT0_w2]; ext i; fin_cases i <;> simp [SL]
            have he3 : eAll w₃ = ![x3 + 1 - xR, 1] := by
              change SL (T0 w₃) = _; ext i; fin_cases i
              · simp [SL, x3, hT0_y w₃, hw3_f.2, div_self (ne_of_gt hM_pos)]; ring
              · simp [SL, hT0_y w₃, hw3_f.2, div_self (ne_of_gt hM_pos)]
            rw [he2, he3]; dsimp only [xL, xR]
            rcases le_total 0 x3 with h | h
            · rw [min_eq_left h, max_eq_right h]
              have hA : (![x3 + 1 - x3, (1 : ℝ)] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> simp
              have hB : (![1 - x3, (1 : ℝ)] : Fin 2 → ℝ) = ![1 - (x3 - 0), 1] := by ext i; fin_cases i <;> simp
              rw [hA, hB, Set.pair_comm]
            · rw [min_eq_right h, max_eq_left h]
              have hA : (![1 - (0 : ℝ), 1] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> simp
              have hB : (![x3 + 1 - 0, (1 : ℝ)] : Fin 2 → ℝ) = ![1 - (0 - x3), 1] := by ext i; fin_cases i <;> simp <;> ring
              rw [hA, hB]
          ext y; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases hw with rfl | rfl | hw2 | hw3 | rfl
            · exact Or.inl he0
            · exact Or.inr (Or.inl he1)
            · rw [hw2]
              have : eAll w₂ ∈ ({![1, 1], ![1 - (xR - xL), 1]} : Set _) := he23 ▸ Set.mem_insert _ _
              rcases this with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [hw3]
              have : eAll w₃ ∈ ({![1, 1], ![1 - (xR - xL), 1]} : Set _) := he23 ▸ Set.mem_insert_of_mem _ rfl
              rcases this with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr he4)))
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨w₀, Or.inl rfl, he0⟩
            · exact ⟨w₁, Or.inr (Or.inl rfl), he1⟩
            · have : (![1, 1] : Fin 2 → ℝ) ∈ ({eAll w₂, eAll w₃} : Set _) := he23.symm ▸ Set.mem_insert _ _
              rcases this with h | h
              · exact ⟨w₂, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩
              · exact ⟨w₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h.symm⟩
            · have : (![1 - (xR - xL), 1] : Fin 2 → ℝ) ∈ ({eAll w₂, eAll w₃} : Set _) := he23.symm ▸ Set.mem_insert_of_mem _ rfl
              rcases this with h | h
              · exact ⟨w₂, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩
              · exact ⟨w₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h.symm⟩
            · exact ⟨w₄, Or.inr (Or.inr (Or.inr (Or.inr rfl))), he4⟩
        exact h5A_norm Q' (xR - xL) (u0 + (1 - xR) * b0) b0 hEqQQ'
          (isPolytope_image_of_affineMap hQ_poly eAll) (isKLevel_of_isAffineEquivSet hEqQQ' hQ3)
          (isVertexGenerated_of_isAffineEquivSet hQ_poly.convex hEqQQ' hQVG) hV'
          (sub_pos.mpr hxLR) hb0_pos hb0_lt1 (by nlinarith) (by nlinarith)
      · -- 1 - b0 + b0 * xR < u0: left edge [(0, 0), (xL, 1)] is direct! Reflect & shear S(x, y) = (1 - x + xL*y, y)!
        let SA : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
          ({ toFun := fun x => ![-x 0 + xL * x 1, x 1]
             map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
             map_smul' := fun r a => by ext i; fin_cases i <;> simp <;> ring } : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toAffineMap +
          AffineMap.const ℝ _ ![1, 0]
        have hSA_inj : Function.Injective SA := fun a b h => by
          have h0 := congrFun h 0; have h1 := congrFun h 1
          simp only [SA, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.const_apply,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
          ext i; fin_cases i
          · change a 0 = b 0; have h1' : a 1 = b 1 := (by linarith); rw [h1'] at h0; linarith
          · change a 1 = b 1; linarith
        let eAll : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) := SA.comp T0
        have heAll_inj : Function.Injective eAll := hSA_inj.comp hT0_inj
        let Q' := eAll '' Q
        have hEqQQ' : IsAffineEquivSet Q Q' := ⟨eAll, heAll_inj.injOn, rfl⟩
        have hV' : {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1, 1], ![1 - (xR - xL), 1], ![1 - u0 + xL * b0, b0]} := by
          have hV_5 : V = {w₀, w₁, w₂, w₃, w₄} := by
            ext w; constructor
            · intro hw; by_cases h4 : w ∈ ({w₀, w₁, w₂, w₃} : Finset _)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢; tauto
              · have : w ∈ V \ {w₀, w₁, w₂, w₃} := Finset.mem_sdiff.mpr ⟨hw, h4⟩
                rw [hw4_eq, Finset.mem_singleton] at this; simp [this]
            · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl <;> [exact hw0_f.1; exact hw1_f.1; exact hw2_f.1; exact hw3_f.1; exact hw4_V]
          have hImg_verts : {v | IsVertex Q' v} = eAll '' {v | IsVertex Q v} := by
            ext v; constructor
            · intro hv; obtain ⟨x, hx, rfl⟩ := hv.1
              exact ⟨x, (isVertex_image_iff_of_injOn eAll heAll_inj.injOn hx).mp hv, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact (isVertex_image_iff_of_injOn eAll heAll_inj.injOn hx.1).mpr hx
          have hV_coe : (V : Set (Fin 2 → ℝ)) = {v | IsVertex Q v} := hV_fin.coe_toFinset
          rw [hImg_verts, ← hV_coe, hV_5]
          have he0 : eAll w₀ = ![1, 0] := by change SA (T0 w₀) = _; rw [hT0_w0]; ext i; fin_cases i <;> simp [SA]
          have he1 : eAll w₁ = ![0, 0] := by change SA (T0 w₁) = _; rw [hT0_w1]; ext i; fin_cases i <;> simp [SA]
          have he4 : eAll w₄ = ![1 - u0 + xL * b0, b0] := by
            change SA (T0 w₄) = _; ext i; fin_cases i <;> simp [SA, u0, b0]; ring
          have he23 : ({eAll w₂, eAll w₃} : Set (Fin 2 → ℝ)) = {![1, 1], ![1 - (xR - xL), 1]} := by
            have he2 : eAll w₂ = ![1 + xL, 1] := by change SA (T0 w₂) = _; rw [hT0_w2]; ext i; fin_cases i <;> simp [SA]; ring
            have he3 : eAll w₃ = ![1 - x3 + xL, 1] := by
              change SA (T0 w₃) = _; ext i; fin_cases i
              · simp [SA, x3, hT0_y w₃, hw3_f.2, div_self (ne_of_gt hM_pos)]; ring
              · simp [SA, hT0_y w₃, hw3_f.2, div_self (ne_of_gt hM_pos)]
            rw [he2, he3]; dsimp only [xL, xR]
            rcases le_total 0 x3 with h | h
            · rw [min_eq_left h, max_eq_right h]
              have hA : (![1 + (0 : ℝ), 1] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> simp
              have hB : (![1 - x3 + 0, (1 : ℝ)] : Fin 2 → ℝ) = ![1 - (x3 - 0), 1] := by ext i; fin_cases i <;> simp
              rw [hA, hB]
            · rw [min_eq_right h, max_eq_left h]
              have hA : (![1 - x3 + x3, (1 : ℝ)] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> simp
              have hB : (![1 + x3, (1 : ℝ)] : Fin 2 → ℝ) = ![1 - (0 - x3), 1] := by ext i; fin_cases i <;> simp <;> ring
              rw [hA, hB, Set.pair_comm]
          ext y; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases hw with rfl | rfl | hw2 | hw3 | rfl
            · exact Or.inr (Or.inl he0)
            · exact Or.inl he1
            · rw [hw2]
              have : eAll w₂ ∈ ({![1, 1], ![1 - (xR - xL), 1]} : Set _) := he23 ▸ Set.mem_insert _ _
              rcases this with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [hw3]
              have : eAll w₃ ∈ ({![1, 1], ![1 - (xR - xL), 1]} : Set _) := he23 ▸ Set.mem_insert_of_mem _ rfl
              rcases this with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr he4)))
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨w₁, Or.inr (Or.inl rfl), he1⟩
            · exact ⟨w₀, Or.inl rfl, he0⟩
            · have : (![1, 1] : Fin 2 → ℝ) ∈ ({eAll w₂, eAll w₃} : Set _) := he23.symm ▸ Set.mem_insert _ _
              rcases this with h | h
              · exact ⟨w₂, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩
              · exact ⟨w₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h.symm⟩
            · have : (![1 - (xR - xL), 1] : Fin 2 → ℝ) ∈ ({eAll w₂, eAll w₃} : Set _) := he23.symm ▸ Set.mem_insert_of_mem _ rfl
              rcases this with h | h
              · exact ⟨w₂, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩
              · exact ⟨w₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h.symm⟩
            · exact ⟨w₄, Or.inr (Or.inr (Or.inr (Or.inr rfl))), he4⟩
        exact h5A_norm Q' (xR - xL) (1 - u0 + xL * b0) b0 hEqQQ'
          (isPolytope_image_of_affineMap hQ_poly eAll) (isKLevel_of_isAffineEquivSet hEqQQ' hQ3)
          (isVertexGenerated_of_isAffineEquivSet hQ_poly.convex hEqQQ' hQVG) hV'
          (sub_pos.mpr hxLR) hb0_pos hb0_lt1 (by nlinarith) (by nlinarith)
    · -- Subcase 5B: NO facet has a parallel opposite edge! Forces golden pentagon ⇒ contradiction!
      exfalso
      push Not at hpar_edge
      -- Helper: for any facet H with slack φ ≥ 0, max_V φ is attained at ONLY ONE vertex, and the middle value at 2 vertices!
      have htop_eq1 : ∀ (H : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) (M : ℝ),
          IsFacet Q H → (∀ x ∈ Q, 0 ≤ φ x) → H = {x ∈ Q | φ x = 0} →
          0 < M → (∀ x ∈ Q, φ x ≤ M) → (V.filter fun v => φ v = M).card ≤ 1 := fun H φ M hH hnn hEq hM hle =>
        Nat.lt_succ_iff.mp (hpar_edge H φ hH hnn hEq M hM hle)
      -- Apply to y = x 1 and x = x 0!
      obtain ⟨vyM, hvyM_V, hvyM_max⟩ := Finset.exists_max_image V (fun v => v 1) ⟨![0, 0], h00_V⟩
      obtain ⟨vxM, hvxM_V, hvxM_max⟩ := Finset.exists_max_image V (fun v => v 0) ⟨![0, 0], h00_V⟩
      set My := vyM 1; set Mx := vxM 0
      have hMy_ge1 : 1 ≤ My := hvyM_max ![0, 1] h01_V
      have hMx_ge1 : 1 ≤ Mx := hvxM_max ![1, 0] h10_V
      have hQ_le_My : ∀ x ∈ Q, x 1 ≤ My := fun x hx => by
        have := polygon_halfspace_of_vertices hQ_poly 0 1 My (fun v hv => by simp [hvyM_max v ((hV_mem v).mpr hv)]) x hx; linarith
      have hQ_le_Mx : ∀ x ∈ Q, x 0 ≤ Mx := fun x hx => by
        have := polygon_halfspace_of_vertices hQ_poly 1 0 Mx (fun v hv => by simp [hvxM_max v ((hV_mem v).mpr hv)]) x hx; linarith
      have hY_top1 : (V.filter fun v => v 1 = My).card = 1 := by
        have hle : (V.filter fun v => v 1 = My).card ≤ 1 :=
          htop_eq1 {x ∈ Q | x 1 = 0} φY My hFacY (fun x hx => (hQ_nn x hx).2) rfl (by linarith) hQ_le_My
        have hge : 1 ≤ (V.filter fun v => v 1 = My).card := Finset.card_pos.mpr ⟨vyM, Finset.mem_filter.mpr ⟨hvyM_V, rfl⟩⟩
        omega
      have hX_top1 : (V.filter fun v => v 0 = Mx).card = 1 := by
        have hle : (V.filter fun v => v 0 = Mx).card ≤ 1 :=
          htop_eq1 {x ∈ Q | x 0 = 0} φX Mx hFacX (fun x hx => (hQ_nn x hx).1) rfl (by linarith) hQ_le_Mx
        have hge : 1 ≤ (V.filter fun v => v 0 = Mx).card := Finset.card_pos.mpr ⟨vxM, Finset.mem_filter.mpr ⟨hvxM_V, rfl⟩⟩
        omega
      -- Show My > 1 (else {0, 1} has ≤ 3 vertices, so middle layer c ∈ (0, 1) has 2 vertices, contradicting polygon_middle_layer_le_one)!
      have hMy_gt1 : 1 < My := lt_of_le_of_ne hMy_ge1 fun h1 => by
        have hY_bot2 : (V.filter fun v => v 1 = 0).card = 2 := by
          have hsub : ({![0, 0], ![1, 0]} : Finset _) ⊆ V.filter fun v => v 1 = 0 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact Finset.mem_filter.mpr ⟨h00_V, rfl⟩; exact Finset.mem_filter.mpr ⟨h10_V, rfl⟩
          have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; linarith [hY_layer_le2 0]
        -- Look at remaining 2 vertices in V with 0 < v 1 < 1: since ≤ 3 total y-values, they share ONE value c ∈ (0, 1)!
        have hmid_sub : (V.image (fun v => v 1) \ {0, 1}).card ≤ 1 := by
          have h0_in : (0 : ℝ) ∈ V.image (fun v => v 1) := Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
          have h1_in : (1 : ℝ) ∈ V.image (fun v => v 1) := Finset.mem_image.mpr ⟨![0, 1], h01_V, rfl⟩
          have hpair_sub : ({0, 1} : Finset ℝ) ⊆ V.image (fun v => v 1) := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]; omega
        have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 1) (s := V) (t := V.image (fun v => v 1))
          (fun v hv => Finset.mem_image_of_mem _ hv)
        have h0_in : (0 : ℝ) ∈ V.image (fun v => v 1) := Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
        have h1_in : (1 : ℝ) ∈ V.image (fun v => v 1) := Finset.mem_image.mpr ⟨![0, 1], h01_V, rfl⟩
        have hle_sum : ∑ c ∈ V.image (fun v => v 1), (V.filter fun v => v 1 = c).card ≤
            (V.filter fun v => v 1 = 0).card + (V.filter fun v => v 1 = 1).card +
              ∑ c ∈ V.image (fun v => v 1) \ {0, 1}, (V.filter fun v => v 1 = c).card := by
          have hdis : Disjoint ({0, 1} : Finset ℝ) (V.image (fun v => v 1) \ {0, 1}) := disjoint_sdiff_self_right
          have hunion : ({0, 1} : Finset ℝ) ∪ (V.image (fun v => v 1) \ {0, 1}) = V.image (fun v => v 1) := by
            apply Finset.union_sdiff_of_subset; intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
          conv_lhs => rw [← hunion, Finset.sum_union hdis, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
        have hmid_le1 : ∑ c ∈ V.image (fun v => v 1) \ {0, 1}, (V.filter fun v => v 1 = c).card ≤ 1 := by
          have h1' : ∀ c ∈ V.image (fun v => v 1) \ {0, 1}, (V.filter fun v => v 1 = c).card ≤ 1 := fun c hc => by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hc).1 with ⟨v, hv, rfl⟩
            have hc_not := (Finset.mem_sdiff.mp hc).2
            have hc0 : 0 < v 1 := lt_of_le_of_ne (hQ_nn v ((hV_mem v).mp hv).1).2 (fun h => hc_not (by simp [h]))
            have hc1 : v 1 < 1 := lt_of_le_of_ne (by linarith [hvyM_max v hv]) (fun h => hc_not (by simp [h]))
            have h := polygon_middle_layer_le_one hQ_poly hV00.1 hV01.1 (fun x hx => (hQ_nn x hx).1) hc0 hc1
            have hEq : ((V.filter fun w => w 1 = v 1 : Finset _) : Set _) = {w | IsVertex Q w ∧ w 1 = v 1} := by ext w; simp [hV_mem]
            rw [← hEq, Set.ncard_coe_finset] at h; exact h
          calc ∑ c ∈ V.image (fun v => v 1) \ {0, 1}, (V.filter fun v => v 1 = c).card
              ≤ ∑ _ ∈ V.image (fun v => v 1) \ {0, 1}, 1 := Finset.sum_le_sum h1'
            _ = (V.image (fun v => v 1) \ {0, 1}).card := by simp
            _ ≤ 1 := hmid_sub
        have hY_1_eq1 : (V.filter fun v => v 1 = 1).card = 1 := by rwa [h1]
        omega
      have hMx_gt1 : 1 < Mx := lt_of_le_of_ne hMx_ge1 fun h1 => by
        -- Symmetric: swap coordinates!
        let sw : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun x => ![x 1, x 0], map_add' := fun a b => by ext i; fin_cases i <;> simp,
            map_smul' := fun r a => by ext i; fin_cases i <;> simp }
        have hsw_inj : Function.Injective sw := fun a b h => by ext i; fin_cases i; exact congrFun h 1; exact congrFun h 0
        have hX_bot2 : (V.filter fun v => v 0 = 0).card = 2 := by
          have hsub : ({![0, 0], ![0, 1]} : Finset _) ⊆ V.filter fun v => v 0 = 0 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact Finset.mem_filter.mpr ⟨h00_V, rfl⟩; exact Finset.mem_filter.mpr ⟨h01_V, rfl⟩
          have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; linarith [hX_layer_le2 0]
        have hmid_sub : (V.image (fun v => v 0) \ {0, 1}).card ≤ 1 := by
          have h0_in : (0 : ℝ) ∈ V.image (fun v => v 0) := Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
          have h1_in : (1 : ℝ) ∈ V.image (fun v => v 0) := Finset.mem_image.mpr ⟨![1, 0], h10_V, rfl⟩
          have hpair_sub : ({0, 1} : Finset ℝ) ⊆ V.image (fun v => v 0) := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]; omega
        have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 0) (s := V) (t := V.image (fun v => v 0))
          (fun v hv => Finset.mem_image_of_mem _ hv)
        have h0_in : (0 : ℝ) ∈ V.image (fun v => v 0) := Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
        have h1_in : (1 : ℝ) ∈ V.image (fun v => v 0) := Finset.mem_image.mpr ⟨![1, 0], h10_V, rfl⟩
        have hle_sum : ∑ c ∈ V.image (fun v => v 0), (V.filter fun v => v 0 = c).card ≤
            (V.filter fun v => v 0 = 0).card + (V.filter fun v => v 0 = 1).card +
              ∑ c ∈ V.image (fun v => v 0) \ {0, 1}, (V.filter fun v => v 0 = c).card := by
          have hdis : Disjoint ({0, 1} : Finset ℝ) (V.image (fun v => v 0) \ {0, 1}) := disjoint_sdiff_self_right
          have hunion : ({0, 1} : Finset ℝ) ∪ (V.image (fun v => v 0) \ {0, 1}) = V.image (fun v => v 0) := by
            apply Finset.union_sdiff_of_subset; intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
          conv_lhs => rw [← hunion, Finset.sum_union hdis, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1)]
        have hmid_le1 : ∑ c ∈ V.image (fun v => v 0) \ {0, 1}, (V.filter fun v => v 0 = c).card ≤ 1 := by
          have h1' : ∀ c ∈ V.image (fun v => v 0) \ {0, 1}, (V.filter fun v => v 0 = c).card ≤ 1 := fun c hc => by
            rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hc).1 with ⟨v, hv, rfl⟩
            have hc_not := (Finset.mem_sdiff.mp hc).2
            have hc0 : 0 < v 0 := lt_of_le_of_ne (hQ_nn v ((hV_mem v).mp hv).1).1 (fun h => hc_not (by simp [h]))
            have hc1 : v 0 < 1 := lt_of_le_of_ne (by linarith [hvxM_max v hv]) (fun h => hc_not (by simp [h]))
            have h := polygon_middle_layer_le_one (isPolytope_image_of_affineMap hQ_poly sw.toAffineMap)
              (⟨![0, 0], hV00.1, by ext i; fin_cases i <;> simp [sw]⟩)
              (⟨![1, 0], hV10.1, by ext i; fin_cases i <;> simp [sw]⟩)
              (fun y ⟨x, hx, hy⟩ => by rw [← hy]; exact (hQ_nn x hx).2) hc0 hc1
            have himg_eq : sw '' {w | IsVertex Q w ∧ w 0 = v 0} ⊆ {w | IsVertex (sw '' Q) w ∧ w 1 = v 0} := by
              rintro _ ⟨w, ⟨hwV, hw0⟩, rfl⟩
              exact ⟨(isVertex_image_iff_of_injOn sw.toAffineMap hsw_inj.injOn hwV.1).mpr hwV, hw0⟩
            have hle' := le_trans (Set.ncard_le_ncard himg_eq (by
              rcases isPolytope_image_of_affineMap hQ_poly sw.toAffineMap with ⟨S, hS⟩
              exact S.finite_toSet.subset fun _ hw => extremePoints_convexHull_subset (hS ▸ hw.1))) h
            rw [Set.ncard_image_of_injective _ hsw_inj] at hle'
            have hEq : ((V.filter fun w => w 0 = v 0 : Finset _) : Set _) = {w | IsVertex Q w ∧ w 0 = v 0} := by ext w; simp [hV_mem]
            rw [← hEq, Set.ncard_coe_finset] at hle'; exact hle'
          calc ∑ c ∈ V.image (fun v => v 0) \ {0, 1}, (V.filter fun v => v 0 = c).card
              ≤ ∑ _ ∈ V.image (fun v => v 0) \ {0, 1}, 1 := Finset.sum_le_sum h1'
            _ = (V.image (fun v => v 0) \ {0, 1}).card := by simp
            _ ≤ 1 := hmid_sub
        have hX_1_eq1 : (V.filter fun v => v 0 = 1).card = 1 := by rwa [h1]
        omega
      -- Now V.image (· 1) = {0, 1, My} and V.image (· 0) = {0, 1, Mx}!
      have hY_img : V.image (fun v => v 1) = {0, 1, My} := by
        have hsub : ({0, 1, My} : Finset ℝ) ⊆ V.image (fun v => v 1) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
          · exact Finset.mem_image.mpr ⟨![0, 1], h01_V, rfl⟩
          · exact Finset.mem_image.mpr ⟨vyM, hvyM_V, rfl⟩
        have hcard3 : ({0, 1, My} : Finset ℝ).card = 3 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ 1 by norm_num, show (0 : ℝ) ≠ My by linarith, ne_of_lt hMy_gt1]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hX_img : V.image (fun v => v 0) = {0, 1, Mx} := by
        have hsub : ({0, 1, Mx} : Finset ℝ) ⊆ V.image (fun v => v 0) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
          · exact Finset.mem_image.mpr ⟨![1, 0], h10_V, rfl⟩
          · exact Finset.mem_image.mpr ⟨vxM, hvxM_V, rfl⟩
        have hcard3 : ({0, 1, Mx} : Finset ℝ).card = 3 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ 1 by norm_num, show (0 : ℝ) ≠ Mx by linarith, ne_of_lt hMx_gt1]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- The two remaining vertices (outside {(0,0),(1,0),(0,1)}) are vxM and vyM!
      -- Check: can vxM = vyM (i.e. (Mx, My))? If so, the 5th vertex must have x = 1 and y = 1 (i.e. (1, 1)), which lies in conv{(1,0),(0,1),(Mx,My)}!
      have hvxy_ne : vxM ≠ vyM := fun hEq => by
        have hvx_11 : vxM = ![Mx, My] := by ext i; fin_cases i; rfl; change vxM 1 = vyM 1; rw [hEq]
        have hS4 : ({![0, 0], ![1, 0], ![0, 1], vxM} : Finset _) ⊆ V := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have h4c : ({![0, 0], ![1, 0], ![0, 1], vxM} : Finset _).card = 4 := by
          have h1 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
          have h2 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
          have h3 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
          have h4 : (![0, 0] : Fin 2 → ℝ) ≠ vxM := fun h => by have := congrFun h 0; simp at this; linarith
          have h5 : (![1, 0] : Fin 2 → ℝ) ≠ vxM := fun h => by have := congrFun h 0; simp at this; linarith
          have h6 : (![0, 1] : Fin 2 → ℝ) ≠ vxM := fun h => by have := congrFun h 0; simp at this; linarith
          simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]
        have hdiff1 : (V \ {![0, 0], ![1, 0], ![0, 1], vxM}).card = 1 := by rw [Finset.card_sdiff_of_subset hS4, h4c, hcard5]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hw_mem := hw_eq.symm ▸ Finset.mem_singleton_self w
        have hwV := (Finset.mem_sdiff.mp hw_mem).1; have hw_not := (Finset.mem_sdiff.mp hw_mem).2
        obtain ⟨hwx0, hwy0, _⟩ := hother_pos w hwV (fun h => hw_not (by simp [h])) (fun h => hw_not (by simp [h])) (fun h => hw_not (by simp [h]))
        have hwx_in : w 0 ∈ ({0, 1, Mx} : Finset ℝ) := hX_img ▸ Finset.mem_image_of_mem _ hwV
        have hwy_in : w 1 ∈ ({0, 1, My} : Finset ℝ) := hY_img ▸ Finset.mem_image_of_mem _ hwV
        have hwx1 : w 0 = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwx_in
          rcases hwx_in with h | h | h
          · linarith
          · exact h
          · exfalso; have h2 : ({vxM, w} : Finset _) ⊆ V.filter fun u => u 0 = Mx := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hvxM_V, rfl⟩; exact Finset.mem_filter.mpr ⟨hwV, h⟩
            have hne : vxM ≠ w := fun h => hw_not (by simp [h])
            have := Finset.card_le_card h2; rw [Finset.card_pair hne] at this; omega
        have hwy1 : w 1 = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwy_in
          rcases hwy_in with h | h | h
          · linarith
          · exact h
          · exfalso; have h2 : ({vyM, w} : Finset _) ⊆ V.filter fun u => u 1 = My := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hvyM_V, rfl⟩; exact Finset.mem_filter.mpr ⟨hwV, h⟩
            have hne : vyM ≠ w := fun h => hw_not (by rw [hEq]; simp [h])
            have := Finset.card_le_card h2; rw [Finset.card_pair hne] at this; omega
        -- w = (1, 1) lies strictly inside conv{(1,0), (0,1), (Mx, My)}!
        let D : ℝ := Mx + My - 1
        have hD : 0 < D := by dsimp [D]; linarith
        let wM : ℝ := 1 / D
        let m : Fin 2 → ℝ := ((My - 1) / (Mx + My - 2)) • ![1, 0] + ((Mx - 1) / (Mx + My - 2)) • ![0, 1]
        have hm_mem : m ∈ Q := hQ_poly.convex hV10.1 hV01.1 (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith) (by linarith)) (by field_simp [show Mx + My - 2 ≠ 0 by linarith]; ring)
        have hseg : w ∈ openSegment ℝ vxM m :=
          ⟨1 / D, (Mx + My - 2) / D, div_pos zero_lt_one hD, div_pos (by linarith) hD,
            by have hD_ne : Mx + My - 1 ≠ 0 := ne_of_gt hD; dsimp [D]; field_simp [hD_ne]; ring, by
              have hD_ne : Mx + My - 1 ≠ 0 := ne_of_gt hD
              have h2_ne : Mx + My - 2 ≠ 0 := by linarith
              ext i; fin_cases i
              · change (1 / D) * vxM 0 + ((Mx + My - 2) / D) * m 0 = w 0
                rw [hwx1, hvx_11]; change (1 / D) * Mx + ((Mx + My - 2) / D) * (((My - 1) / (Mx + My - 2)) * 1 + ((Mx - 1) / (Mx + My - 2)) * 0) = 1
                dsimp [D]; field_simp [hD_ne, h2_ne]; ring
              · change (1 / D) * vxM 1 + ((Mx + My - 2) / D) * m 1 = w 1
                rw [hwy1, hvx_11]; change (1 / D) * My + ((Mx + My - 2) / D) * (((My - 1) / (Mx + My - 2)) * 0 + ((Mx - 1) / (Mx + My - 2)) * 1) = 1
                dsimp [D]; field_simp [hD_ne, h2_ne]; ring⟩
        have := ((hV_mem w).mp hwV).2 ((hV_mem vxM).mp hvxM_V).1 hm_mem hseg
        exact hw_not (by simp [this])
      -- Hence vxM = (Mx, 1) and vyM = (1, My)!
      have hvx_y : vxM 1 = 1 := by
        have hpos := hother_pos vxM hvxM_V (fun h => by have := congrFun h 0; simp at this; linarith)
          (fun h => by have := congrFun h 0; simp at this; linarith) (fun h => by have := congrFun h 0; simp at this; linarith)
        have hin : vxM 1 ∈ ({0, 1, My} : Finset ℝ) := hY_img ▸ Finset.mem_image_of_mem _ hvxM_V
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with h | h | h
        · linarith
        · exact h
        · exfalso; have h2 : ({vyM, vxM} : Finset _) ⊆ V.filter fun u => u 1 = My := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hvyM_V, rfl⟩; exact Finset.mem_filter.mpr ⟨hvxM_V, h⟩
          have := Finset.card_le_card h2; rw [Finset.card_pair hvxy_ne.symm] at this; omega
      have hvy_x : vyM 0 = 1 := by
        have hpos := hother_pos vyM hvyM_V (fun h => by have := congrFun h 1; simp at this; linarith)
          (fun h => by have := congrFun h 1; simp at this; linarith) (fun h => by have := congrFun h 1; simp at this; linarith)
        have hin : vyM 0 ∈ ({0, 1, Mx} : Finset ℝ) := hX_img ▸ Finset.mem_image_of_mem _ hvyM_V
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with h | h | h
        · linarith
        · exact h
        · exfalso; have h2 : ({vxM, vyM} : Finset _) ⊆ V.filter fun u => u 0 = Mx := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hvxM_V, rfl⟩; exact Finset.mem_filter.mpr ⟨hvyM_V, h⟩
          have := Finset.card_le_card h2; rw [Finset.card_pair hvxy_ne] at this; omega
      have hvx_eq : vxM = ![Mx, 1] := by ext i; fin_cases i; rfl; exact hvx_y
      have hvy_eq : vyM = ![1, My] := by ext i; fin_cases i; exact hvy_x; rfl
      have hV_eq : V = {![0, 0], ![1, 0], ![Mx, 1], ![1, My], ![0, 1]} := by
        have hsub : ({![0, 0], ![1, 0], ![Mx, 1], ![1, My], ![0, 1]} : Finset _) ⊆ V := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact h00_V
          · exact h10_V
          · exact hvx_eq ▸ hvxM_V
          · exact hvy_eq ▸ hvyM_V
          · exact h01_V
        have h5c : ({![0, 0], ![1, 0], ![Mx, 1], ![1, My], ![0, 1]} : Finset (Fin 2 → ℝ)).card = 5 := by
          have hne01 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by have := congrFun h 0; norm_num at this
          have hne0x : (![0, 0] : Fin 2 → ℝ) ≠ ![Mx, 1] := fun h => by have := congrFun h 1; norm_num at this
          have hne0y : (![0, 0] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 0; norm_num at this
          have hne02 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 1; norm_num at this
          have hne1x : (![1, 0] : Fin 2 → ℝ) ≠ ![Mx, 1] := fun h => by have := congrFun h 1; norm_num at this
          have hne1y : (![1, 0] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 1; simp at this; linarith
          have hne12 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
          have hnexy : (![Mx, 1] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 0; simp at this; linarith
          have hnex2 : (![Mx, 1] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; simp at this; linarith
          have hney2 : (![1, My] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by have := congrFun h 0; norm_num at this
          simp [Finset.card_insert_of_notMem, hne01, hne0x, hne0y, hne02, hne1x, hne1y, hne12, hnexy, hnex2, hney2]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Apply 3-levelness + no parallel opposite edge to edge [(1,0), (Mx, 1)] (φD1 = 1 - x + (Mx-1)*y ≥ 0)!
      have hV_iff : ∀ v, IsVertex Q v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![Mx, 1] ∨ v = ![1, My] ∨ v = ![0, 1] := fun v => by
        rw [← hV_mem, hV_eq]; simp
      let φD1 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
        AffineMap.const ℝ _ 1 - (LinearMap.proj (0 : Fin 2)).toAffineMap + (((Mx - 1) • LinearMap.proj (1 : Fin 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
      have hφD1_nn : ∀ x ∈ Q, 0 ≤ φD1 x := fun x hx => by
        have := polygon_halfspace_of_vertices hQ_poly 1 (-(Mx - 1)) 1 (fun v hv => by
          rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith) x hx
        change 0 ≤ 1 - x 0 + (Mx - 1) * x 1; linarith
      have hFD1_fac : IsFacet Q {x ∈ Q | φD1 x = 0} := by
        have h10' : (![1, 0] : Fin 2 → ℝ) ∈ {x ∈ Q | φD1 x = 0} := ⟨hV10.1, by change 1 - 1 + (Mx - 1) * 0 = 0; ring⟩
        have hMx' : (![Mx, 1] : Fin 2 → ℝ) ∈ {x ∈ Q | φD1 x = 0} := ⟨(hV_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))) |>.1, by change 1 - Mx + (Mx - 1) * 1 = 0; ring⟩
        have hneQ : {x ∈ Q | φD1 x = 0} ≠ Q := fun hEq => by
          have : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q | φD1 x = 0} := hEq.symm ▸ hV00.1
          have : (1 : ℝ) - 0 + (Mx - 1) * 0 = 0 := this.2; linarith
        have hdim1 : affineDim {x ∈ Q | φD1 x = 0} = 1 := by
          have hge1 : 1 ≤ affineDim {x ∈ Q | φD1 x = 0} := by
            have hle : Submodule.span ℝ {(![Mx, 1] : Fin 2 → ℝ) - ![1, 0]} ≤ vectorSpan ℝ {x ∈ Q | φD1 x = 0} :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (G := Fin 2 → ℝ) _ _ ▸ vsub_mem_vectorSpan ℝ hMx' h10'))
            have hne : (![Mx, 1] : Fin 2 → ℝ) - ![1, 0] ≠ 0 := fun h => by have := congrFun h 1; norm_num at this
            have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
          have hle2 : affineDim {x ∈ Q | φD1 x = 0} ≤ affineDim Q := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
          have hne2 : affineDim {x ∈ Q | φD1 x = 0} ≠ 2 := fun hEq => by
            have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (show {x ∈ Q | φD1 x = 0} ⊆ Q from fun _ h => h.1)) (hEq.trans hQ_dim.symm)
            have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q | φD1 x = 0}) (φ := φD1) (c := 0) (fun x (hx : x ∈ {y ∈ Q | φD1 y = 0}) => hx.2)
            have h0 := hvan (![0, 0] - ![1, 0]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ hV00.1 h10'.1)
            have : -(0 - 1) + (Mx - 1) * (0 - (0 : ℝ)) = 0 := by simpa [φD1] using h0
            linarith
          omega
        exact ⟨fun _ h => h.1, ⟨![1, 0], h10'⟩, hneQ, ⟨φD1, hφD1_nn, rfl⟩, by omega⟩
      have h3D1 := hQ3 _ hFD1_fac φD1 hφD1_nn rfl
      have hrel1 : (Mx - 1) * My = 1 := by
        -- Values of φD1 on V are: 0 (twice), 1 (at (0,0)), Mx (at (0,1)), (Mx-1)*My (at (1,My))!
        have hnot_eq_Mx : (Mx - 1) * My ≠ Mx := fun hEq => by
          -- Then both (0, 1) and (1, My) achieve the max value Mx, contradicting htop_eq1!
          have hleM : ∀ x ∈ Q, φD1 x ≤ Mx := fun x hx => by
            have := polygon_halfspace_of_vertices hQ_poly (-1) (Mx - 1) (Mx - 1) (fun v hv => by
              rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith) x hx
            change 1 - x 0 + (Mx - 1) * x 1 ≤ Mx; linarith
          have htop1 := htop_eq1 _ φD1 Mx hFD1_fac hφD1_nn rfl (by linarith) hleM
          have hsub : ({![0, 1], ![1, My]} : Finset _) ⊆ V.filter fun v => φD1 v = Mx := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨h01_V, by change 1 - 0 + (Mx - 1) * 1 = Mx; ring⟩
            · exact Finset.mem_filter.mpr ⟨hvy_eq ▸ hvyM_V, by change 1 - 1 + (Mx - 1) * My = Mx; linarith⟩
          have hne : (![0, 1] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 0; norm_num at this
          have hle2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle2
          exact absurd (le_trans hle2 htop1) (by norm_num)
        by_contra hne1
        have hsub : (({0, 1, Mx, (Mx - 1) * My} : Finset ℝ) : Set ℝ) ⊆ φD1 '' {v | IsVertex Q v} := by
          intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨![1, 0], hV10, by change 1 - 1 + (Mx - 1) * 0 = 0; ring⟩
          · exact ⟨![0, 0], hV00, by change 1 - 0 + (Mx - 1) * 0 = 1; ring⟩
          · exact ⟨![0, 1], hV01, by change 1 - 0 + (Mx - 1) * 1 = Mx; ring⟩
          · exact ⟨![1, My], (hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by change 1 - 1 + (Mx - 1) * My = (Mx - 1) * My; ring⟩
        have hcard4 : ({0, 1, Mx, (Mx - 1) * My} : Finset ℝ).card = 4 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ 1 by norm_num, show (0 : ℝ) ≠ Mx by linarith,
            show (0 : ℝ) ≠ (Mx - 1) * My by nlinarith, ne_of_lt hMx_gt1, Ne.symm hne1, Ne.symm hnot_eq_Mx]
        have hle := Set.ncard_le_ncard hsub (hV_fin.image φD1); rw [Set.ncard_coe_finset, hcard4] at hle; omega
      -- Symmetrically on edge [(0, 1), (1, My)] (φD2 = 1 - y + (My-1)*x ≥ 0), get (My - 1) * Mx = 1!
      let φD2 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
        AffineMap.const ℝ _ 1 - (LinearMap.proj (1 : Fin 2)).toAffineMap + (((My - 1) • LinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
      have hφD2_nn : ∀ x ∈ Q, 0 ≤ φD2 x := fun x hx => by
        have := polygon_halfspace_of_vertices hQ_poly (-(My - 1)) 1 1 (fun v hv => by
          rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith) x hx
        change 0 ≤ 1 - x 1 + (My - 1) * x 0; linarith
      have hFD2_fac : IsFacet Q {x ∈ Q | φD2 x = 0} := by
        have h01' : (![0, 1] : Fin 2 → ℝ) ∈ {x ∈ Q | φD2 x = 0} := ⟨hV01.1, by change 1 - 1 + (My - 1) * 0 = 0; ring⟩
        have hMy' : (![1, My] : Fin 2 → ℝ) ∈ {x ∈ Q | φD2 x = 0} := ⟨(hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |>.1, by change 1 - My + (My - 1) * 1 = 0; ring⟩
        have hneQ : {x ∈ Q | φD2 x = 0} ≠ Q := fun hEq => by
          have : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q | φD2 x = 0} := hEq.symm ▸ hV00.1
          have : (1 : ℝ) - 0 + (My - 1) * 0 = 0 := this.2; linarith
        have hdim1 : affineDim {x ∈ Q | φD2 x = 0} = 1 := by
          have hge1 : 1 ≤ affineDim {x ∈ Q | φD2 x = 0} := by
            have hle : Submodule.span ℝ {(![1, My] : Fin 2 → ℝ) - ![0, 1]} ≤ vectorSpan ℝ {x ∈ Q | φD2 x = 0} :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (G := Fin 2 → ℝ) _ _ ▸ vsub_mem_vectorSpan ℝ hMy' h01'))
            have hne : (![1, My] : Fin 2 → ℝ) - ![0, 1] ≠ 0 := fun h => by have := congrFun h 0; norm_num at this
            have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
          have hle2 : affineDim {x ∈ Q | φD2 x = 0} ≤ affineDim Q := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
          have hne2 : affineDim {x ∈ Q | φD2 x = 0} ≠ 2 := fun hEq => by
            have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (show {x ∈ Q | φD2 x = 0} ⊆ Q from fun _ h => h.1)) (hEq.trans hQ_dim.symm)
            have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q | φD2 x = 0}) (φ := φD2) (c := 0) (fun x (hx : x ∈ {y ∈ Q | φD2 y = 0}) => hx.2)
            have h0 := hvan (![0, 0] - ![0, 1]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ hV00.1 h01'.1)
            have : -(0 - 1) + (My - 1) * (0 - (0 : ℝ)) = 0 := by simpa [φD2] using h0
            linarith
          omega
        exact ⟨fun _ h => h.1, ⟨![0, 1], h01'⟩, hneQ, ⟨φD2, hφD2_nn, rfl⟩, by omega⟩
      have h3D2 := hQ3 _ hFD2_fac φD2 hφD2_nn rfl
      have hrel2 : (My - 1) * Mx = 1 := by
        have hnot_eq_My : (My - 1) * Mx ≠ My := fun hEq => by
          have hleM : ∀ x ∈ Q, φD2 x ≤ My := fun x hx => by
            have := polygon_halfspace_of_vertices hQ_poly (My - 1) (-1) (My - 1) (fun v hv => by
              rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith) x hx
            change 1 - x 1 + (My - 1) * x 0 ≤ My; linarith
          have htop1 := htop_eq1 _ φD2 My hFD2_fac hφD2_nn rfl (by linarith) hleM
          have hsub : ({![1, 0], ![Mx, 1]} : Finset _) ⊆ V.filter fun v => φD2 v = My := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨h10_V, by change 1 - 0 + (My - 1) * 1 = My; ring⟩
            · exact Finset.mem_filter.mpr ⟨hvx_eq ▸ hvxM_V, by change 1 - 1 + (My - 1) * Mx = My; linarith⟩
          have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![Mx, 1] := fun h => by have := congrFun h 1; norm_num at this
          have hle2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle2
          exact absurd (le_trans hle2 htop1) (by norm_num)
        by_contra hne1
        have hsub : (({0, 1, My, (My - 1) * Mx} : Finset ℝ) : Set ℝ) ⊆ φD2 '' {v | IsVertex Q v} := by
          intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨![0, 1], hV01, by change 1 - 1 + (My - 1) * 0 = 0; ring⟩
          · exact ⟨![0, 0], hV00, by change 1 - 0 + (My - 1) * 0 = 1; ring⟩
          · exact ⟨![1, 0], hV10, by change 1 - 0 + (My - 1) * 1 = My; ring⟩
          · exact ⟨![Mx, 1], (hV_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), by change 1 - 1 + (My - 1) * Mx = (My - 1) * Mx; ring⟩
        have hcard4 : ({0, 1, My, (My - 1) * Mx} : Finset ℝ).card = 4 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ 1 by norm_num, show (0 : ℝ) ≠ My by linarith,
            show (0 : ℝ) ≠ (My - 1) * Mx by nlinarith, ne_of_lt hMy_gt1, Ne.symm hne1, Ne.symm hnot_eq_My]
        have hle := Set.ncard_le_ncard hsub (hV_fin.image φD2); rw [Set.ncard_coe_finset, hcard4] at hle; omega
      have hMxy : Mx = My := by nlinarith
      have hgold : Mx * Mx = Mx + 1 := by nlinarith
      have hMx_lo : (16 : ℝ) / 10 < Mx := by nlinarith
      have hMx_hi : Mx < (17 : ℝ) / 10 := by nlinarith
      -- Kill golden pentagon with 2z = (Mx - 1/10, Mx - 1/10)!
      have hsum_le : ∀ x ∈ Q, x 0 + x 1 ≤ Mx + 1 := fun x hx => by
        have := polygon_halfspace_of_vertices hQ_poly 1 1 (Mx + 1) (fun v hv => by
          rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
      -- Show z = ((Mx - 1/10)/2, (Mx - 1/10)/2) ∈ conv{(0,0), (Mx, 1), (1, Mx)} ⊆ Q!
      let z : Fin 2 → ℝ := ![(Mx - 1 / 10) / 2, (Mx - 1 / 10) / 2]
      have hzQ : z ∈ Q := by
        have hmid_top : ![(Mx + 1) / 2, (Mx + 1) / 2] ∈ Q := by
          have hEq : ![(Mx + 1) / 2, (Mx + 1) / 2] = (1 / 2 : ℝ) • ![Mx, 1] + (1 / 2 : ℝ) • ![1, My] := by
            ext i; fin_cases i <;> simp [hMxy] <;> ring
          rw [hEq]; exact hQ_poly.convex ((hV_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1
            ((hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1 (by norm_num) (by norm_num) (by norm_num)
        let t : ℝ := (Mx - 1 / 10) / (Mx + 1)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hz_eq : z = (1 - t) • ![0, 0] + t • ![(Mx + 1) / 2, (Mx + 1) / 2] := by
          ext i; fin_cases i
          · change (Mx - 1 / 10) / 2 = (1 - t) * 0 + t * ((Mx + 1) / 2)
            dsimp only [t]; field_simp [show Mx + 1 ≠ 0 by linarith]; ring
          · change (Mx - 1 / 10) / 2 = (1 - t) * 0 + t * ((Mx + 1) / 2)
            dsimp only [t]; field_simp [show Mx + 1 ≠ 0 by linarith]; ring
        rw [hz_eq]; exact hQ_poly.convex hV00.1 hmid_top (by linarith) ht0 (by ring)
      obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hQ_poly hQVG hzQ
      have hnn := hQ_nn _ h2z; have h1 := hφD1_nn _ h2z; have h2 := hφD2_nn _ h2z; have h3 := hsum_le _ h2z
      change 0 ≤ 1 - ((2 : ℝ) • z - v) 0 + (Mx - 1) * ((2 : ℝ) • z - v) 1 at h1
      change 0 ≤ 1 - ((2 : ℝ) • z - v) 1 + (My - 1) * ((2 : ℝ) • z - v) 0 at h2
      rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hnn h1 h2 h3 <;>
        nlinarith
  · -- CASE |V| = 6: every layer of y and x has size 2 ⇒ V = H_p, p = 1 gives Z_3, p ≠ 1 killed!
    -- For every c ∈ V.image (· 1), layer has card = 2 (since ≤ 3 values, each ≤ 2, sum = 6)!
    have hY_all2 : ∀ c ∈ V.image (fun v => v 1), (V.filter fun v => v 1 = c).card = 2 := fun c hc => by
      by_contra hne
      have hlt : (V.filter fun v => v 1 = c).card ≤ 1 := by have := hY_layer_le2 c; omega
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 1) (s := V) (t := V.image (fun v => v 1))
        (fun v hv => Finset.mem_image_of_mem _ hv)
      rw [← Finset.add_sum_erase _ _ hc] at hsum
      have hrest : ∑ r ∈ (V.image (fun v => v 1)).erase c, (V.filter fun v => v 1 = r).card ≤
          ∑ _ ∈ (V.image (fun v => v 1)).erase c, 2 := Finset.sum_le_sum fun r _ => hY_layer_le2 r
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc] at hrest
      omega
    have hX_all2 : ∀ c ∈ V.image (fun v => v 0), (V.filter fun v => v 0 = c).card = 2 := fun c hc => by
      by_contra hne
      have hlt : (V.filter fun v => v 0 = c).card ≤ 1 := by have := hX_layer_le2 c; omega
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 0) (s := V) (t := V.image (fun v => v 0))
        (fun v hv => Finset.mem_image_of_mem _ hv)
      rw [← Finset.add_sum_erase _ _ hc] at hsum
      have hrest : ∑ r ∈ (V.image (fun v => v 0)).erase c, (V.filter fun v => v 0 = r).card ≤
          ∑ _ ∈ (V.image (fun v => v 0)).erase c, 2 := Finset.sum_le_sum fun r _ => hX_layer_le2 r
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc] at hrest
      omega
    have hY_card3 : (V.image (fun v => v 1)).card = 3 := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 1) (s := V) (t := V.image (fun v => v 1))
        (fun v hv => Finset.mem_image_of_mem _ hv)
      have hEq : ∑ c ∈ V.image (fun v => v 1), (V.filter fun v => v 1 = c).card = ∑ _ ∈ V.image (fun v => v 1), 2 :=
        Finset.sum_congr rfl hY_all2
      rw [hEq, Finset.sum_const, smul_eq_mul] at hsum; omega
    have hX_card3 : (V.image (fun v => v 0)).card = 3 := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → ℝ => v 0) (s := V) (t := V.image (fun v => v 0))
        (fun v hv => Finset.mem_image_of_mem _ hv)
      have hEq : ∑ c ∈ V.image (fun v => v 0), (V.filter fun v => v 0 = c).card = ∑ _ ∈ V.image (fun v => v 0), 2 :=
        Finset.sum_congr rfl hX_all2
      rw [hEq, Finset.sum_const, smul_eq_mul] at hsum; omega
    -- No y-value in (0, 1) and no x-value in (0, 1) (by polygon_middle_layer_le_one vs hY_all2 / hX_all2)!
    have hY_no_mid : ∀ c ∈ V.image (fun v => v 1), c = 0 ∨ 1 ≤ c := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      by_contra hnot; push Not at hnot
      have hc0 : 0 < v 1 := lt_of_le_of_ne (hQ_nn v ((hV_mem v).mp hv).1).2 (Ne.symm hnot.1)
      have hle1 := polygon_middle_layer_le_one hQ_poly hV00.1 hV01.1 (fun x hx => (hQ_nn x hx).1) hc0 hnot.2
      have hEq : ((V.filter fun w => w 1 = v 1 : Finset _) : Set _) = {w | IsVertex Q w ∧ w 1 = v 1} := by ext w; simp [hV_mem]
      rw [← hEq, Set.ncard_coe_finset] at hle1
      have h2 := hY_all2 (v 1) hc; omega
    have hX_no_mid : ∀ c ∈ V.image (fun v => v 0), c = 0 ∨ 1 ≤ c := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      by_contra hnot; push Not at hnot
      have hc0 : 0 < v 0 := lt_of_le_of_ne (hQ_nn v ((hV_mem v).mp hv).1).1 (Ne.symm hnot.1)
      let sw : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun x => ![x 1, x 0], map_add' := fun a b => by ext i; fin_cases i <;> simp,
          map_smul' := fun r a => by ext i; fin_cases i <;> simp }
      have hsw_inj : Function.Injective sw := fun a b h => by ext i; fin_cases i; exact congrFun h 1; exact congrFun h 0
      have h := polygon_middle_layer_le_one (isPolytope_image_of_affineMap hQ_poly sw.toAffineMap)
        ⟨![0, 0], hV00.1, by ext i; fin_cases i <;> simp [sw]⟩
        ⟨![1, 0], hV10.1, by ext i; fin_cases i <;> simp [sw]⟩
        (fun y ⟨x, hx, hy⟩ => by rw [← hy]; exact (hQ_nn x hx).2) hc0 hnot.2
      have himg_eq : sw '' {w | IsVertex Q w ∧ w 0 = v 0} ⊆ {w | IsVertex (sw '' Q) w ∧ w 1 = v 0} := by
        rintro _ ⟨w, ⟨hwV, hw0⟩, rfl⟩
        exact ⟨(isVertex_image_iff_of_injOn sw.toAffineMap hsw_inj.injOn hwV.1).mpr hwV, hw0⟩
      have hle1 := le_trans (Set.ncard_le_ncard himg_eq (by
        rcases isPolytope_image_of_affineMap hQ_poly sw.toAffineMap with ⟨S, hS⟩
        exact S.finite_toSet.subset fun _ hw => extremePoints_convexHull_subset (hS ▸ hw.1))) h
      rw [Set.ncard_image_of_injective _ hsw_inj] at hle1
      have hEq : ((V.filter fun w => w 0 = v 0 : Finset _) : Set _) = {w | IsVertex Q w ∧ w 0 = v 0} := by ext w; simp [hV_mem]
      rw [← hEq, Set.ncard_coe_finset] at hle1
      have h2 := hX_all2 (v 0) hc; omega
    -- Extract the third y-value My > 1 and third x-value Mx > 1!
    have hY_rem : (V.image (fun v => v 1) \ {0, 1}).card = 1 := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ V.image (fun v => v 1) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl; exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩; exact Finset.mem_image.mpr ⟨![0, 1], h01_V, rfl⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1), hY_card3]
    have hX_rem : (V.image (fun v => v 0) \ {0, 1}).card = 1 := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ V.image (fun v => v 0) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl; exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩; exact Finset.mem_image.mpr ⟨![1, 0], h10_V, rfl⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1), hX_card3]
    obtain ⟨My, hMy_eq⟩ := Finset.card_eq_one.mp hY_rem
    obtain ⟨Mx, hMx_eq⟩ := Finset.card_eq_one.mp hX_rem
    have hMy_mem : My ∈ V.image (fun v => v 1) ∧ My ∉ ({0, 1} : Finset ℝ) := Finset.mem_sdiff.mp (hMy_eq.symm ▸ Finset.mem_singleton_self My)
    have hMx_mem : Mx ∈ V.image (fun v => v 0) ∧ Mx ∉ ({0, 1} : Finset ℝ) := Finset.mem_sdiff.mp (hMx_eq.symm ▸ Finset.mem_singleton_self Mx)
    have hMy_gt1 : 1 < My := by
      rcases hY_no_mid My hMy_mem.1 with h0 | h1
      · exact False.elim (hMy_mem.2 (by simp [h0]))
      · exact lt_of_le_of_ne h1 (fun h => hMy_mem.2 (by simp [h.symm]))
    have hMx_gt1 : 1 < Mx := by
      rcases hX_no_mid Mx hMx_mem.1 with h0 | h1
      · exact False.elim (hMx_mem.2 (by simp [h0]))
      · exact lt_of_le_of_ne h1 (fun h => hMx_mem.2 (by simp [h.symm]))
    have hY_img : V.image (fun v => v 1) = {0, 1, My} := by
      ext r; constructor
      · intro hr; by_cases h01 : r ∈ ({0, 1} : Finset ℝ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h01 ⊢; tauto
        · have : r ∈ V.image (fun v => v 1) \ {0, 1} := Finset.mem_sdiff.mpr ⟨hr, h01⟩
          rw [hMy_eq, Finset.mem_singleton] at this; simp [this]
      · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
        · exact Finset.mem_image.mpr ⟨![0, 1], h01_V, rfl⟩
        · exact hMy_mem.1
    have hX_img : V.image (fun v => v 0) = {0, 1, Mx} := by
      ext r; constructor
      · intro hr; by_cases h01 : r ∈ ({0, 1} : Finset ℝ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h01 ⊢; tauto
        · have : r ∈ V.image (fun v => v 0) \ {0, 1} := Finset.mem_sdiff.mpr ⟨hr, h01⟩
          rw [hMx_eq, Finset.mem_singleton] at this; simp [this]
      · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨![0, 0], h00_V, rfl⟩
        · exact Finset.mem_image.mpr ⟨![1, 0], h10_V, rfl⟩
        · exact hMx_mem.1
    -- All 6 vertices lie in {0, 1, Mx} × {0, 1, My}; since x = 0 has {(0,0),(0,1)} and y = 0 has {(0,0),(1,0)},
    -- the remaining 3 vertices lie in {1, Mx} × {1, My} with 1 on x = 1, 2 on x = Mx, 1 on y = 1, 2 on y = My!
    -- Hence (1, 1) ∉ V, so the remaining 3 vertices MUST be (Mx, 1), (Mx, My), (1, My)!
    have hV_sub_grid : ∀ v ∈ V, v ∈ ({![0, 0], ![1, 0], ![0, 1], ![1, 1], ![Mx, 1], ![Mx, My], ![1, My]} : Finset (Fin 2 → ℝ)) := fun v hv => by
      by_cases h3 : v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![0, 1]
      · rcases h3 with rfl | rfl | rfl <;> simp
      · push Not at h3
        obtain ⟨hx0, hy0, _⟩ := hother_pos v hv h3.1 h3.2.1 h3.2.2
        have hxin : v 0 ∈ ({0, 1, Mx} : Finset ℝ) := hX_img ▸ Finset.mem_image_of_mem _ hv
        have hyin : v 1 ∈ ({0, 1, My} : Finset ℝ) := hY_img ▸ Finset.mem_image_of_mem _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxin hyin ⊢
        rcases hxin with h | h | h
        · linarith
        · rcases hyin with h' | h' | h'
          · linarith
          · right; right; right; left; ext i; fin_cases i <;> [exact h; exact h']
          · right; right; right; right; right; right; ext i; fin_cases i <;> [exact h; exact h']
        · rcases hyin with h' | h' | h'
          · linarith
          · right; right; right; right; left; ext i; fin_cases i <;> [exact h; exact h']
          · right; right; right; right; right; left; ext i; fin_cases i <;> [exact h; exact h']
    have h11_notV : (![1, 1] : Fin 2 → ℝ) ∉ V := fun h11 => by
      -- On x = 1, we already have (1, 0) and (1, 1), so (1, My) ∉ V; hence on y = My, only (Mx, My) can lie in V, contradicting |V ∩ {y = My}| = 2!
      have h1My_not : (![1, My] : Fin 2 → ℝ) ∉ V := fun h1My => by
        have hsub : ({![1, 0], ![1, 1], ![1, My]} : Finset _) ⊆ V.filter fun v => v 0 = 1 := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, rfl⟩
        have h1 : (![1, 0] : Fin 2 → ℝ) ≠ ![1, 1] := fun h => by have := congrFun h 1; norm_num at this
        have h2 : (![1, 0] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 1; simp at this; linarith
        have h3 : (![1, 1] : Fin 2 → ℝ) ≠ ![1, My] := fun h => by have := congrFun h 1; simp at this; linarith
        have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem, Finset.card_pair h3] at this
        · linarith [hX_layer_le2 1]
        · simp [h1, h2]
      have hMy_sub : V.filter (fun v => v 1 = My) ⊆ {![Mx, My]} := fun v hv => by
        have hvV := (Finset.mem_filter.mp hv).1; have hvy := (Finset.mem_filter.mp hv).2
        have hg := hV_sub_grid v hvV; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hvy; linarith
        · simp at hvy; linarith
        · simp at hvy; linarith
        · simp at hvy; linarith
        · simp at hvy; linarith
        · rfl
        · exact False.elim (h1My_not hvV)
      have := Finset.card_le_card hMy_sub; rw [Finset.card_singleton, hY_all2 My hMy_mem.1] at this; omega
    have hV_eq : V = {![0, 0], ![1, 0], ![Mx, 1], ![Mx, My], ![1, My], ![0, 1]} := by
      have hsub : V ⊆ {![0, 0], ![1, 0], ![Mx, 1], ![Mx, My], ![1, My], ![0, 1]} := fun v hv => by
        have hg := hV_sub_grid v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact False.elim (h11_notV hv)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hcard_le : ({![0, 0], ![1, 0], ![Mx, 1], ![Mx, My], ![1, My], ![0, 1]} : Finset (Fin 2 → ℝ)).card ≤ 6 := by
        have h1 := Finset.card_insert_le (![0, 0] : Fin 2 → ℝ) ({![1, 0], ![Mx, 1], ![Mx, My], ![1, My], ![0, 1]} : Finset (Fin 2 → ℝ))
        have h2 := Finset.card_insert_le (![1, 0] : Fin 2 → ℝ) ({![Mx, 1], ![Mx, My], ![1, My], ![0, 1]} : Finset (Fin 2 → ℝ))
        have h3 := Finset.card_insert_le (![Mx, 1] : Fin 2 → ℝ) ({![Mx, My], ![1, My], ![0, 1]} : Finset (Fin 2 → ℝ))
        have h4 := Finset.card_insert_le (![Mx, My] : Fin 2 → ℝ) ({![1, My], ![0, 1]} : Finset (Fin 2 → ℝ))
        have h5 := Finset.card_insert_le (![1, My] : Fin 2 → ℝ) ({![0, 1]} : Finset (Fin 2 → ℝ))
        have h6 : ({![0, 1]} : Finset (Fin 2 → ℝ)).card = 1 := Finset.card_singleton _
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hV_iff : ∀ v, IsVertex Q v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![Mx, 1] ∨ v = ![Mx, My] ∨ v = ![1, My] ∨ v = ![0, 1] := fun v => by
      rw [← hV_mem, hV_eq]; simp
    -- Write p = Mx - 1 > 0, q = My - 1 > 0; 3-levelness on edge [(1,0), (1+p, 1)] forces p * q = 1!
    let p : ℝ := Mx - 1; let q : ℝ := My - 1
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hMx_eq : Mx = 1 + p := by dsimp [p]; ring
    have hMy_eq : My = 1 + q := by dsimp [q]; ring
    let φD : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
      AffineMap.const ℝ _ 1 - (LinearMap.proj (0 : Fin 2)).toAffineMap + ((p • LinearMap.proj (1 : Fin 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    have hφD_nn : ∀ x ∈ Q, 0 ≤ φD x := fun x hx => by
      have := polygon_halfspace_of_vertices hQ_poly 1 (-p) 1 (fun v hv => by
        rcases (hV_iff v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hMx_eq, hMy_eq] <;> nlinarith) x hx
      change 0 ≤ 1 - x 0 + p * x 1; linarith
    have hFD_fac : IsFacet Q {x ∈ Q | φD x = 0} := by
      have h10' : (![1, 0] : Fin 2 → ℝ) ∈ {x ∈ Q | φD x = 0} := ⟨hV10.1, by change 1 - 1 + p * 0 = 0; ring⟩
      have hMx' : (![Mx, 1] : Fin 2 → ℝ) ∈ {x ∈ Q | φD x = 0} := ⟨((hV_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1, by change 1 - Mx + p * 1 = 0; rw [hMx_eq]; ring⟩
      have hneQ : {x ∈ Q | φD x = 0} ≠ Q := fun hEq => by
        have : (![0, 0] : Fin 2 → ℝ) ∈ {x ∈ Q | φD x = 0} := hEq.symm ▸ hV00.1
        have : (1 : ℝ) - 0 + p * 0 = 0 := this.2; linarith
      have hdim1 : affineDim {x ∈ Q | φD x = 0} = 1 := by
        have hge1 : 1 ≤ affineDim {x ∈ Q | φD x = 0} := by
          have hle : Submodule.span ℝ {(![Mx, 1] : Fin 2 → ℝ) - ![1, 0]} ≤ vectorSpan ℝ {x ∈ Q | φD x = 0} :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_eq_sub (G := Fin 2 → ℝ) _ _ ▸ vsub_mem_vectorSpan ℝ hMx' h10'))
          have hne : (![Mx, 1] : Fin 2 → ℝ) - ![1, 0] ≠ 0 := fun h => by have := congrFun h 1; norm_num at this
          have := Submodule.finrank_mono hle; rwa [finrank_span_singleton hne] at this
        have hle2 : affineDim {x ∈ Q | φD x = 0} ≤ affineDim Q := Submodule.finrank_mono (vectorSpan_mono ℝ fun _ h => h.1)
        have hne2 : affineDim {x ∈ Q | φD x = 0} ≠ 2 := fun hEq => by
          have hvec := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (show {x ∈ Q | φD x = 0} ⊆ Q from fun _ h => h.1)) (hEq.trans hQ_dim.symm)
          have hvan := affineMap_linear_eq_zero_of_const_on (F := {x ∈ Q | φD x = 0}) (φ := φD) (c := 0) (fun x (hx : x ∈ {y ∈ Q | φD y = 0}) => hx.2)
          have h0 := hvan (![0, 0] - ![1, 0]) (hvec.symm ▸ vsub_mem_vectorSpan ℝ hV00.1 h10'.1)
          have : -(0 - 1) + p * (0 - (0 : ℝ)) = 0 := by simpa [φD] using h0
          linarith
        omega
      exact ⟨fun _ h => h.1, ⟨![1, 0], h10'⟩, hneQ, ⟨φD, hφD_nn, rfl⟩, by omega⟩
    have h3D := hQ3 _ hFD_fac φD hφD_nn rfl
    have hpq1 : p * q = 1 := by
      -- Values of φD on V are: 0 (at (1,0), (1+p,1)), 1 (at (0,0)), 1 + p (at (0,1)), p*q (at (1+p, 1+q)), p + p*q (at (1, 1+q))!
      -- Since 0 < 1 < 1 + p and 0 < p*q < p + p*q, if p*q ≠ 1 then {0, 1, 1 + p, p*q} or {0, 1, p*q, p + p*q} has 4 elements!
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (({0, p * q, 1, 1 + p} : Finset ℝ) : Set ℝ) ⊆ φD '' {v | IsVertex Q v} := by
          intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨![1, 0], hV10, by change 1 - 1 + p * 0 = 0; ring⟩
          · exact ⟨![Mx, My], (hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by change 1 - Mx + p * My = p * q; rw [hMx_eq, hMy_eq]; ring⟩
          · exact ⟨![0, 0], hV00, by change 1 - 0 + p * 0 = 1; ring⟩
          · exact ⟨![0, 1], hV01, by change 1 - 0 + p * 1 = 1 + p; ring⟩
        have hcard4 : ({0, p * q, 1, 1 + p} : Finset ℝ).card = 4 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ p * q by nlinarith, show (0 : ℝ) ≠ 1 by norm_num,
            show (0 : ℝ) ≠ 1 + p by linarith, ne_of_lt hlt, show p * q ≠ 1 + p by linarith, show (1 : ℝ) ≠ 1 + p by linarith]
        have hle := Set.ncard_le_ncard hsub (hV_fin.image φD); rw [Set.ncard_coe_finset, hcard4] at hle; omega
      · have hsub : (({0, 1, p * q, p + p * q} : Finset ℝ) : Set ℝ) ⊆ φD '' {v | IsVertex Q v} := by
          intro t ht; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨![1, 0], hV10, by change 1 - 1 + p * 0 = 0; ring⟩
          · exact ⟨![0, 0], hV00, by change 1 - 0 + p * 0 = 1; ring⟩
          · exact ⟨![Mx, My], (hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by change 1 - Mx + p * My = p * q; rw [hMx_eq, hMy_eq]; ring⟩
          · exact ⟨![1, My], (hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by change 1 - 1 + p * My = p + p * q; rw [hMy_eq]; ring⟩
        have hcard4 : ({0, 1, p * q, p + p * q} : Finset ℝ).card = 4 := by
          simp [Finset.card_insert_of_notMem, show (0 : ℝ) ≠ 1 by norm_num, show (0 : ℝ) ≠ p * q by nlinarith,
            show (0 : ℝ) ≠ p + p * q by nlinarith, ne_of_lt hgt, show (1 : ℝ) ≠ p + p * q by linarith, show p * q ≠ p + p * q by linarith]
        have hle := Set.ncard_le_ncard hsub (hV_fin.image φD); rw [Set.ncard_coe_finset, hcard4] at hle; omega
    -- Now split on p = 1 vs p ≠ 1!
    by_cases hp1 : p = 1
    · right; right
      have hq1 : q = 1 := by nlinarith
      have hMx2 : Mx = 2 := by linarith
      have hMy2 : My = 2 := by linarith
      have hQ_eq_Z3 : Q = convexHull ℝ ({(![0, 0] : Fin 2 → ℝ), ![1, 0], ![2, 1], ![2, 2], ![1, 2], ![0, 1]} : Set (Fin 2 → ℝ)) := by
        rw [hQ_hull, hV_eq, hMx2, hMy2]; congr 1; simp
      rw [hQ_eq_Z3]; exact isAffineEquivSet_hexagon_Z3
    · exfalso
      -- Helper: kill H_r with r > 1 via 2z = ((r + 3)/2, 1 + (r + 3)/(4r))!
      have hkill_hex : ∀ (Q' : Set (Fin 2 → ℝ)) (r : ℝ),
          IsPolytope Q' → IsVertexGenerated Q' → 1 < r →
          {v | IsVertex Q' v} = {![0, 0], ![1, 0], ![1 + r, 1], ![1 + r, 1 + r⁻¹], ![1, 1 + r⁻¹], ![0, 1]} →
          False := fun Q' r hP' hVG' hr1 hV' => by
        have hv' : ∀ v, IsVertex Q' v ↔ v = ![0, 0] ∨ v = ![1, 0] ∨ v = ![1 + r, 1] ∨ v = ![1 + r, 1 + r⁻¹] ∨ v = ![1, 1 + r⁻¹] ∨ v = ![0, 1] := fun v => by
          change v ∈ {w | IsVertex Q' w} ↔ _; rw [hV']; simp
        have hr_pos : 0 < r := by linarith
        have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
        have hr_mul : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr_pos)
        have h00' : (![0, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inl rfl)).1
        have h10' : (![1, 0] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inl rfl))).1
        have h21' : (![1 + r, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inl rfl)))).1
        have h22' : (![1 + r, 1 + r⁻¹] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1
        have h12' : (![1, 1 + r⁻¹] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1
        have h01' : (![0, 1] : Fin 2 → ℝ) ∈ Q' := ((hv' _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
        have hx0 : ∀ x ∈ Q', 0 ≤ x 0 := fun x hx => by
          have := polygon_halfspace_of_vertices hP' (-1) 0 0 (fun v hv => by
            rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
        have hy_top : ∀ x ∈ Q', x 1 ≤ 1 + r⁻¹ := fun x hx => by
          have := polygon_halfspace_of_vertices hP' 0 1 (1 + r⁻¹) (fun v hv => by
            rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith) x hx; linarith
        have hdiag : ∀ x ∈ Q', x 0 - r * x 1 ≤ 1 := fun x hx => by
          have := polygon_halfspace_of_vertices hP' 1 (-r) 1 (fun v hv => by
            rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith) x hx; linarith
        -- Show z = ((r + 3)/4, 1/2 + (r + 3)/(8r)) ∈ conv{(0, 1), (1, 1 + 1/r), (1 + r, 1), (1, 0)} ⊆ Q'!
        -- Notice (1, 1) = (1 / (1 + r)) • (1 + r, 1) + (r / (1 + r)) • (0, 1) ∈ Q'!
        -- Wait: z_x = (r + 3)/4 > 1 (since r > 1) and z_y = 1/2 + (r + 3)/(8r) = (5r + 3)/(8r) < 1 (since 5r + 3 < 8r ⇔ 3 < 3r)!
        -- So z lies in the triangle conv{(1, 0), (1 + r, 1), (0, 1)}! Let's check exact weights w1*(1,0) + w2*(1+r,1) + w3*(0,1) = z!
        -- Wait: w2 + w3 = z_y, w1 + (1 + r)*w2 = z_x, w1 + w2 + w3 = 1 ⇒ w1 = 1 - z_y = (3r - 3)/(8r) > 0!
        -- Then r * w2 = z_x - w1 - w2? No: w1 + (1+r)*w2 = z_x ⇒ (1 + r)*w2 = z_x - (1 - z_y) = (r + 3)/4 - (3r - 3)/(8r) = (2r^2 + 3r + 3)/(8r)!
        -- Better: w2 = (z_x - (1 - z_y)) / (1 + r), w3 = z_y - w2:
        -- Check w3 ≥ 0 ⇔ z_y * (1 + r) ≥ z_x - 1 + z_y ⇔ r * z_y ≥ z_x - 1!
        -- Compute r * z_y - (z_x - 1) = (5r + 3)/8 - (r - 1)/4 = (3r + 5)/8 > 0!!
        let z : Fin 2 → ℝ := ![(r + 3) / 4, (5 * r + 3) / (8 * r)]
        have hzQ' : z ∈ Q' := by
          let w1 : ℝ := (3 * r - 3) / (8 * r)
          let w2 : ℝ := (2 * r * r + 3 * r + 3) / (8 * r * (1 + r))
          let w3 : ℝ := (3 * r + 5) / (8 * (1 + r))
          have hw1 : 0 ≤ w1 := div_nonneg (by linarith) (by linarith)
          have hw2 : 0 ≤ w2 := div_nonneg (by positivity) (by positivity)
          have hw3 : 0 ≤ w3 := div_nonneg (by linarith) (by linarith)
          have hpos : 0 < w2 + w3 := by dsimp [w2, w3]; positivity
          have hm := hP'.convex h21' h01' (div_nonneg hw2 (le_of_lt hpos)) (div_nonneg hw3 (le_of_lt hpos)) (by field_simp [ne_of_gt hpos])
          have hsum1 : w1 + (w2 + w3) = 1 := by
            dsimp [w1, w2, w3]; field_simp [ne_of_gt hr_pos, show 1 + r ≠ 0 by linarith]; ring
          have hz_eq : z = w1 • ![1, 0] + (w2 + w3) • ((w2 / (w2 + w3)) • ![1 + r, 1] + (w3 / (w2 + w3)) • ![0, 1]) := by
            have hne_pos := ne_of_gt hpos
            have hne_r := ne_of_gt hr_pos
            have hne_1r : 1 + r ≠ 0 := by linarith
            ext i; fin_cases i
            · change (r + 3) / 4 = w1 * 1 + (w2 + w3) * (w2 / (w2 + w3) * (1 + r) + w3 / (w2 + w3) * 0)
              field_simp [hne_pos]; dsimp only [w1, w2, w3]; field_simp [hne_r, hne_1r]; ring
            · change (5 * r + 3) / (8 * r) = w1 * 0 + (w2 + w3) * (w2 / (w2 + w3) * 1 + w3 / (w2 + w3) * 1)
              field_simp [hne_pos]; dsimp only [w1, w2, w3]; field_simp [hne_r, hne_1r]; ring
          rw [hz_eq]; exact hP'.convex h10' hm hw1 (le_of_lt hpos) hsum1
        obtain ⟨v, hv, h2z⟩ := vg_exists_reflect hP' hVG' hzQ'
        have h1 := hx0 _ h2z; have h2 := hy_top _ h2z; have h3 := hdiag _ h2z
        have hz1_eq : (5 * r + 3) / (8 * r) = 1 / 2 + (r + 3) / (8 * r) := by field_simp [ne_of_gt hr_pos]; ring
        have h2z_y : 2 * ((5 * r + 3) / (8 * r)) = 1 + (r + 3) * r⁻¹ / 4 := by
          rw [inv_eq_one_div]; field_simp [ne_of_gt hr_pos]; ring
        rcases (hv' v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 <;>
          nlinarith
      rcases lt_or_gt_of_ne hp1 with hp_lt1 | hp_gt1
      · -- p < 1 ⇒ q = p⁻¹ > 1; swap coordinates!
        have hq_gt1 : 1 < q := by nlinarith
        have hp_inv : p = q⁻¹ := eq_inv_of_mul_eq_one_left hpq1
        let sw : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun x => ![x 1, x 0], invFun := fun x => ![x 1, x 0],
            map_add' := fun a b => by ext i; fin_cases i <;> simp,
            map_smul' := fun r a => by ext i; fin_cases i <;> simp,
            left_inv := fun x => by ext i; fin_cases i <;> simp,
            right_inv := fun x => by ext i; fin_cases i <;> simp }
        have hV'_set : {v | IsVertex (sw '' Q) v} = {![0, 0], ![1, 0], ![1 + q, 1], ![1 + q, 1 + q⁻¹], ![1, 1 + q⁻¹], ![0, 1]} := by
          ext w; constructor
          · intro hw; obtain ⟨u, huQ, rfl⟩ := hw.1
            have huV := (isVertex_image_iff_of_injOn sw.toAffineMap sw.injective.injOn huQ).mp hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            rcases (hV_iff u).mp huV with rfl | rfl | rfl | rfl | rfl | rfl
            · left; ext i; fin_cases i <;> simp [sw]
            · right; right; right; right; right; ext i; fin_cases i <;> simp [sw]
            · right; right; right; right; left; ext i; fin_cases i <;> simp [sw, hMx_eq, hp_inv]
            · right; right; right; left; ext i; fin_cases i <;> simp [sw, hMx_eq, hMy_eq, hp_inv]
            · right; right; left; ext i; fin_cases i <;> simp [sw, hMy_eq]
            · right; left; ext i; fin_cases i <;> simp [sw]
          · intro hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            have hmk : ∀ u : Fin 2 → ℝ, IsVertex Q u → IsVertex (sw '' Q) (sw u) := fun u hu =>
              (isVertex_image_iff_of_injOn sw.toAffineMap sw.injective.injOn hu.1).mpr hu
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
            · have : sw ![0, 0] = ![0, 0] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![0, 0] hV00
            · have : sw ![0, 1] = ![1, 0] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![0, 1] hV01
            · have : sw ![1, My] = ![1 + q, 1] := by ext i; fin_cases i <;> simp [sw, hMy_eq]
              exact this ▸ hmk ![1, My] ((hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · have : sw ![Mx, My] = ![1 + q, 1 + q⁻¹] := by ext i; fin_cases i <;> simp [sw, hMx_eq, hMy_eq, hp_inv]
              exact this ▸ hmk ![Mx, My] ((hV_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · have : sw ![Mx, 1] = ![1, 1 + q⁻¹] := by ext i; fin_cases i <;> simp [sw, hMx_eq, hp_inv]
              exact this ▸ hmk ![Mx, 1] ((hV_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
            · have : sw ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> simp [sw]
              exact this ▸ hmk ![1, 0] hV10
        exact hkill_hex (sw '' Q) q (isPolytope_image_of_affineMap hQ_poly sw.toAffineMap)
          (isVertexGenerated_of_isAffineEquivSet hQ_poly.convex ⟨sw.toAffineMap, sw.injective.injOn, rfl⟩ hQVG)
          hq_gt1 hV'_set
      · have hq_inv : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq1
        have hV_set : {v | IsVertex Q v} = {![0, 0], ![1, 0], ![1 + p, 1], ![1 + p, 1 + p⁻¹], ![1, 1 + p⁻¹], ![0, 1]} := by
          have hV_coe : (V : Set (Fin 2 → ℝ)) = {v | IsVertex Q v} := hV_fin.coe_toFinset
          rw [← hV_coe, hV_eq, hMx_eq, hMy_eq, hq_inv]; simp
        exact hkill_hex Q p hQ_poly hQVG hp_gt1 hV_set

/-- Appending `unitCube m` to `vgProduct a b ks` gives `vgProduct (a + m) b ks`. -/
private lemma vgProduct_prepend_cube (m a b : ℕ) (ks : List ℕ) :
    IsAffineEquivSet (unitCube m ×ˢ vgProduct a b ks) (vgProduct (a + m) b ks) := by
  let eL : ((Fin m → ℝ) × VGProductSpace a b ks) ≃ₗ[ℝ] VGProductSpace (a + m) b ks :=
    { toFun := fun ⟨xm, xa, xb, xz⟩ =>
        (fun i => if h : i.val < a then xa ⟨i.val, h⟩ else xm ⟨i.val - a, by omega⟩, xb, xz)
      invFun := fun ⟨xam, xb, xz⟩ =>
        (fun j => xam ⟨a + j.val, by omega⟩, fun i => xam ⟨i.val, by omega⟩, xb, xz)
      map_add' := fun ⟨xm₁, xa₁, xb₁, xz₁⟩ ⟨xm₂, xa₂, xb₂, xz₂⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl)
        by_cases h : i.val < a <;> simp [h]
      map_smul' := fun r ⟨xm, xa, xb, xz⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl)
        by_cases h : i.val < a <;> simp [h]
      left_inv := fun ⟨xm, xa, xb, xz⟩ => by
        refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl))
        · have hnot : ¬ (a + j.val < a) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by change a + j.val - a = j.val; omega)
        · simp [i.isLt]
      right_inv := fun ⟨xam, xb, xz⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl)
        by_cases h : i.val < a
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by change a + (i.val - a) = i.val; omega) }
  refine ⟨eL.toAffineMap, fun _ _ _ _ h => eL.injective h, ?_⟩
  ext ⟨xam, xb, xz⟩; constructor
  · rintro ⟨⟨xm, xa, xb', xz'⟩, ⟨hxm, hxa, hxb, hxz⟩, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun z => z.2.1) hEq
    have h3 := congrArg (fun z => z.2.2) hEq
    refine ⟨fun i => ?_, h2 ▸ hxb, h3 ▸ hxz⟩
    have h1i : xam i = if h : i.val < a then xa ⟨i.val, h⟩ else xm ⟨i.val - a, by omega⟩ := (congrFun h1 i).symm
    change xam i ∈ Set.Icc 0 1; rw [h1i]
    by_cases h : i.val < a
    · simp only [h, ↓reduceDIte]; exact hxa ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]; exact hxm ⟨i.val - a, by omega⟩
  · rintro ⟨hxam, hxb, hxz⟩
    refine ⟨eL.symm (xam, xb, xz), ⟨fun j => hxam ⟨a + j.val, by omega⟩, fun i => hxam ⟨i.val, by omega⟩, hxb, hxz⟩,
      eL.apply_symm_apply _⟩

/-- Appending `pentagonH` to `vgProduct a b ks` gives `vgProduct a (b + 1) ks`. -/
private lemma vgProduct_prepend_pentagonH (a b : ℕ) (ks : List ℕ) :
    IsAffineEquivSet (pentagonH ×ˢ vgProduct a b ks) (vgProduct a (b + 1) ks) := by
  let eL : ((Fin 2 → ℝ) × VGProductSpace a b ks) ≃ₗ[ℝ] VGProductSpace a (b + 1) ks :=
    { toFun := fun ⟨xH, xa, xb, xz⟩ => (xa, Fin.cases xH xb, xz)
      invFun := fun ⟨xa, xb', xz⟩ => (xb' 0, xa, fun j => xb' j.succ, xz)
      map_add' := fun ⟨xH₁, xa₁, xb₁, xz₁⟩ ⟨xH₂, xa₂, xb₂, xz₂⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        refine Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun r ⟨xH, xa, xb, xz⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        refine Fin.cases rfl (fun _ => rfl) i
      left_inv := fun ⟨xH, xa, xb, xz⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => rfl) rfl))
      right_inv := fun ⟨xa, xb', xz⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        refine Fin.cases rfl (fun _ => rfl) i }
  refine ⟨eL.toAffineMap, fun _ _ _ _ h => eL.injective h, ?_⟩
  ext ⟨xa, xb', xz⟩; constructor
  · rintro ⟨⟨xH, xa', xb, xz'⟩, ⟨hxH, hxa, hxb, hxz⟩, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun z => z.2.1) hEq
    have h3 := congrArg (fun z => z.2.2) hEq
    refine ⟨h1 ▸ hxa, fun i _ => ?_, h3 ▸ hxz⟩
    rw [← h2]; refine Fin.cases hxH (fun j => hxb j (Set.mem_univ j)) i
  · rintro ⟨hxa, hxb', hxz⟩
    refine ⟨eL.symm (xa, xb', xz), ⟨hxb' 0 (Set.mem_univ 0), hxa, fun j _ => hxb' j.succ (Set.mem_univ _), hxz⟩,
      eL.apply_symm_apply _⟩

/-- Appending `diagCubeQuotient k` to `vgProduct a b ks` gives `vgProduct a b (k :: ks)`. -/
private lemma vgProduct_prepend_diagCubeQuotient (k a b : ℕ) (ks : List ℕ) :
    IsAffineEquivSet (diagCubeQuotient k ×ˢ vgProduct a b ks) (vgProduct a b (k :: ks)) := by
  let eL : (diagCubeQuotientSpace k × VGProductSpace a b ks) ≃ₗ[ℝ] VGProductSpace a b (k :: ks) :=
    { toFun := fun ⟨xZ, xa, xb, xz⟩ =>
        (xa, xb, fun i : Fin (k :: ks).length =>
          Fin.cases (motive := fun j : Fin (ks.length + 1) => diagCubeQuotientSpace ((k :: ks).get j))
            xZ xz i)
      invFun := fun ⟨xa, xb, xz'⟩ =>
        (xz' ⟨0, Nat.zero_lt_succ _⟩, xa, xb, fun j : Fin ks.length => xz' j.succ)
      map_add' := fun ⟨xZ₁, xa₁, xb₁, xz₁⟩ ⟨xZ₂, xa₂, xb₂, xz₂⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        refine Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun r ⟨xZ, xa, xb, xz⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        refine Fin.cases rfl (fun _ => rfl) i
      left_inv := fun ⟨xZ, xa, xb, xz⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => rfl)))
      right_inv := fun ⟨xa, xb, xz'⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        refine Fin.cases rfl (fun _ => rfl) i }
  refine ⟨eL.toAffineMap, fun _ _ _ _ h => eL.injective h, ?_⟩
  ext ⟨xa, xb, xz'⟩; constructor
  · rintro ⟨⟨xZ, xa', xb', xz⟩, ⟨hxZ, hxa, hxb, hxz⟩, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun z => z.2.1) hEq
    have h3 := congrArg (fun z => z.2.2) hEq
    refine ⟨h1 ▸ hxa, h2 ▸ hxb, fun i _ => ?_⟩
    rw [← h3]
    refine Fin.cases (motive := fun j : Fin (ks.length + 1) =>
      (eL (xZ, xa', xb', xz)).2.2 j ∈ diagCubeQuotient ((k :: ks).get j)) hxZ (fun j => hxz j (Set.mem_univ j)) i
  · rintro ⟨hxa, hxb, hxz'⟩
    refine ⟨eL.symm (xa, xb, xz'),
      ⟨hxz' ⟨0, Nat.zero_lt_succ _⟩ (Set.mem_univ _), hxa, hxb, fun j _ => hxz' j.succ (Set.mem_univ _)⟩,
      eL.apply_symm_apply _⟩

/-- Product of two affine equivalences. -/
private lemma isAffineEquivSet_prod {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {A₁ : Set E₁} {B₁ : Set F₁} {A₂ : Set E₂} {B₂ : Set F₂}
    (h1 : IsAffineEquivSet A₁ B₁) (h2 : IsAffineEquivSet A₂ B₂) :
    IsAffineEquivSet (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) := by
  rcases h1 with ⟨e₁, hinj₁, rfl⟩
  rcases h2 with ⟨e₂, hinj₂, rfl⟩
  let e : (E₁ × E₂) →ᵃ[ℝ] (F₁ × F₂) :=
    AffineMap.prod (e₁.comp (LinearMap.fst ℝ E₁ E₂).toAffineMap) (e₂.comp (LinearMap.snd ℝ E₁ E₂).toAffineMap)
  have hspan_sub : affineSpan ℝ (A₁ ×ˢ A₂) ≤ (affineSpan ℝ A₁).prod (affineSpan ℝ A₂) := by
    rw [affineSpan_le]; rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨subset_affineSpan ℝ A₁ ha, subset_affineSpan ℝ A₂ hb⟩
  refine ⟨e, fun ⟨a₁, a₂⟩ h₁ ⟨b₁, b₂⟩ h₂ hEq => ?_, ?_⟩
  · exact Prod.ext (hinj₁ (hspan_sub h₁).1 (hspan_sub h₂).1 (congrArg Prod.fst hEq))
      (hinj₂ (hspan_sub h₁).2 (hspan_sub h₂).2 (congrArg Prod.snd hEq))
  · ext ⟨y₁, y₂⟩; constructor
    · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hEq⟩
      exact ⟨⟨x₁, hx₁, congrArg Prod.fst hEq⟩, ⟨x₂, hx₂, congrArg Prod.snd hEq⟩⟩
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
      exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩

/-- For a 2-dimensional polytope `F` (`IsPolytope F` and `affineDim F = 2`),
`VerticesOnTwoParallelLines F` places `V(F)` on two parallel lines in `affineSpan ℝ F`,
implying at most `4` vertices (at most `2` extreme points per line). -/
private lemma card_vertices_le_four_of_two_lines {F : Set E} (hPoly : IsPolytope F)
    (hdim : affineDim F = 2) (h2L : VerticesOnTwoParallelLines F) :
    {v | IsVertex F v}.ncard ≤ 4 := by
  classical
  rcases h2L with ⟨φ, hφ_card⟩
  rcases hPoly with ⟨S, hF_eq⟩
  have hV_fin : {v | IsVertex F v}.Finite :=
    S.finite_toSet.subset (by rw [hF_eq]; exact extremePoints_convexHull_subset)
  have hIm_fin : (φ '' {v | IsVertex F v}).Finite := hV_fin.image φ
  have hfib_le2 : ∀ r ∈ φ '' {v | IsVertex F v}, {v | IsVertex F v ∧ φ v = r}.ncard ≤ 2 := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hfib_fin : {v | IsVertex F v ∧ φ v = r}.Finite := hV_fin.subset fun _ h => h.1
    have hcard_ge3 : 3 ≤ hfib_fin.toFinset.card := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
        ∃ a ∈ hfib_fin.toFinset, ∃ b ∈ hfib_fin.toFinset, ∃ c ∈ hfib_fin.toFinset,
          a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < hfib_fin.toFinset.card)
      have hc1 : 2 ≤ (hfib_fin.toFinset.erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (hfib_fin.toFinset.erase a).card)
      have hc2 : 1 ≤ ((hfib_fin.toFinset.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((hfib_fin.toFinset.erase a).erase b).card)
      exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
        (Finset.ne_of_mem_erase hb).symm, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm,
        (Finset.ne_of_mem_erase hc).symm⟩
    have ha' : IsVertex F a ∧ φ a = r := hfib_fin.mem_toFinset.mp ha
    have hb' : IsVertex F b ∧ φ b = r := hfib_fin.mem_toFinset.mp hb
    have hc' : IsVertex F c ∧ φ c = r := hfib_fin.mem_toFinset.mp hc
    have hφ_ne : ¬ vectorSpan ℝ F ≤ LinearMap.ker φ.linear := by
      intro hle
      have hconst : ∀ v ∈ {v | IsVertex F v}, φ v = r := fun v hv => by
        have h1 := hle (vsub_mem_vectorSpan ℝ hv.1 ha'.1.1)
        rw [LinearMap.mem_ker] at h1
        have h2 := φ.linearMap_vsub v a
        simp only [vsub_eq_sub] at h1 h2; rw [h1] at h2; linarith [ha'.2]
      have hsub : φ '' {v | IsVertex F v} ⊆ {r} := by
        rintro _ ⟨v, hv, rfl⟩; exact hconst v hv
      have hle1 := Set.ncard_le_ncard hsub (Set.finite_singleton r)
      rw [Set.ncard_singleton] at hle1; omega
    let W : Submodule ℝ E := vectorSpan ℝ F ⊓ LinearMap.ker φ.linear
    have hW_dim : Module.finrank ℝ W = 1 := by
      let L : vectorSpan ℝ F →ₗ[ℝ] ℝ := φ.linear.comp (vectorSpan ℝ F).subtype
      have hL_ne : L ≠ 0 := fun h0 => hφ_ne fun w hw => by
        have := congrArg (fun g => g ⟨w, hw⟩) h0
        simpa [L, LinearMap.mem_ker] using this
      have hL_surj : LinearMap.range L = ⊤ := by
        rw [LinearMap.range_eq_top]
        obtain ⟨w, hw⟩ : ∃ w : vectorSpan ℝ F, L w ≠ 0 := by
          by_contra hall; push Not at hall; exact hL_ne (LinearMap.ext hall)
        intro t; exact ⟨(t / L w) • w, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      rw [hL_surj, finrank_top, Module.finrank_self] at hrk
      have hker_eq : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ W := by
        let eW : LinearMap.ker L ≃ₗ[ℝ] W :=
          { toFun := fun ⟨⟨w, hw⟩, hLw⟩ => ⟨w, hw, hLw⟩
            invFun := fun ⟨w, hw1, hw2⟩ => ⟨⟨w, hw1⟩, hw2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eW.finrank_eq
      have hF_dim : Module.finrank ℝ (vectorSpan ℝ F) = 2 := hdim
      omega
    have hbaW : b - a ∈ W := ⟨vsub_mem_vectorSpan ℝ hb'.1.1 ha'.1.1, by
      change φ.linear (b - a) = 0; have h1 := φ.linearMap_vsub b a; simp only [vsub_eq_sub] at h1; linarith [hb'.2, ha'.2]⟩
    have hcaW : c - a ∈ W := ⟨vsub_mem_vectorSpan ℝ hc'.1.1 ha'.1.1, by
      change φ.linear (c - a) = 0; have h1 := φ.linearMap_vsub c a; simp only [vsub_eq_sub] at h1; linarith [hc'.2, ha'.2]⟩
    have hba_ne : (⟨b - a, hbaW⟩ : W) ≠ 0 := fun h0 => hab (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
    have hspanW : Submodule.span ℝ ({(⟨b - a, hbaW⟩ : W)} : Set W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hba_ne, hW_dim])
    have hmem_span : (⟨c - a, hcaW⟩ : W) ∈ Submodule.span ℝ ({(⟨b - a, hbaW⟩ : W)} : Set W) := by
      rw [hspanW]; trivial
    rcases Submodule.mem_span_singleton.mp hmem_span with ⟨t, ht⟩
    have ht_eq : c - a = t • (b - a) := (congrArg Subtype.val ht).symm
    have ht0 : t ≠ 0 := fun h0 => hac (by rw [h0, zero_smul, sub_eq_zero] at ht_eq; exact ht_eq.symm)
    have ht1 : t ≠ 1 := fun h1 => hbc (by rw [h1, one_smul] at ht_eq; exact (sub_left_inj.mp ht_eq).symm)
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have hseg : a ∈ openSegment ℝ c b :=
        ⟨1 / (1 - t), (-t) / (1 - t), div_pos zero_lt_one (by linarith), div_pos (by linarith) (by linarith), by field_simp; ring, by
          have h1t : (1 - t) ≠ 0 := by linarith
          have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht_eq
          rw [hc_eq]
          have hca : (1 / (1 - t)) * (1 - t) = 1 := by field_simp
          have hcb : (1 / (1 - t)) * t + (-t) / (1 - t) = 0 := by field_simp; ring
          calc (1 / (1 - t)) • (a + t • (b - a)) + ((-t) / (1 - t)) • b
              = ((1 / (1 - t)) * (1 - t)) • a + ((1 / (1 - t)) * t + (-t) / (1 - t)) • b := by module
            _ = (1 : ℝ) • a + (0 : ℝ) • b := by rw [hca, hcb]
            _ = a := by simp⟩
      exact hac (ha'.1.2 hc'.1.1 hb'.1.1 hseg).symm
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · have hseg : c ∈ openSegment ℝ a b :=
          ⟨1 - t, t, by linarith, ht_pos, by ring, by
            have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht_eq
            rw [hc_eq]; module⟩
        exact hac (hc'.1.2 ha'.1.1 hb'.1.1 hseg)
      · have hseg : b ∈ openSegment ℝ a c :=
          ⟨(t - 1) / t, 1 / t, div_pos (by linarith) (by linarith), div_pos zero_lt_one (by linarith), by field_simp; ring, by
            have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht_eq
            rw [hc_eq]
            have ha1 : (t - 1) / t + (1 / t) * (1 - t) = 0 := by field_simp; ring
            have hb1 : (1 / t) * t = 1 := by field_simp
            calc ((t - 1) / t) • a + (1 / t) • (a + t • (b - a))
                = ((t - 1) / t + (1 / t) * (1 - t)) • a + ((1 / t) * t) • b := by module
              _ = (0 : ℝ) • a + (1 : ℝ) • b := by rw [ha1, hb1]
              _ = b := by simp⟩
        exact hab (hb'.1.2 ha'.1.1 hc'.1.1 hseg)
  have hpart : hV_fin.toFinset = hIm_fin.toFinset.biUnion (fun r => hV_fin.toFinset.filter (fun v => φ v = r)) := by
    ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hv; exact ⟨φ v, ⟨v, hv, rfl⟩, hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  have hcardV : {v | IsVertex F v}.ncard = hV_fin.toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hcardV, hpart]
  calc (hIm_fin.toFinset.biUnion (fun r => hV_fin.toFinset.filter (fun v => φ v = r))).card
      ≤ ∑ r ∈ hIm_fin.toFinset, (hV_fin.toFinset.filter (fun v => φ v = r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ hIm_fin.toFinset, 2 := Finset.sum_le_sum fun r hr => by
        have h1 : ((hV_fin.toFinset.filter (fun v => φ v = r) : Finset E) : Set E) =
            {v | IsVertex F v ∧ φ v = r} := by ext v; simp
        have h2 := hfib_le2 r (hIm_fin.mem_toFinset.mp hr)
        rwa [← h1, Set.ncard_coe_finset] at h2
    _ = hIm_fin.toFinset.card * 2 := by simp
    _ = 4 := by
        have hIm_card : hIm_fin.toFinset.card = 2 := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hφ_card
        omega

/-- **Theorem 1.6 (`\label{thm:classification}`):** Classification of vertex-generated
three-level polytopes, plus three-levelness of every positive-dimensional product. -/
theorem theorem_1_6_proof :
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
      IsPolytope (vgProduct a b ks) ∧ IsThreeLevel (vgProduct a b ks)) := by
  have hvg_poly_3 : ∀ (a b : ℕ) (ks : List ℕ), (∀ k ∈ ks, 3 ≤ k) →
      IsPolytope (vgProduct a b ks) ∧ IsThreeLevel (vgProduct a b ks) := fun a b ks hks => by
    have hHpi_poly : IsPolytope (Set.pi Set.univ (fun _ : Fin b => pentagonH)) :=
      isPolytope_pi b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH) (fun _ => isPolytope_pentagonH)
    have hZpi_poly : IsPolytope (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
      isPolytope_pi ks.length (fun i => diagCubeQuotientSpace (ks.get i))
        (fun i => diagCubeQuotient (ks.get i)) (fun i => isPolytope_diagCubeQuotient (ks.get i))
    have hHpi_3 : IsThreeLevel (Set.pi Set.univ (fun _ : Fin b => pentagonH)) :=
      isThreeLevel_pi b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH)
        (fun _ => isPolytope_pentagonH) (fun _ => isThreeLevel_pentagonH)
    have hZpi_3 : IsThreeLevel (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
      isThreeLevel_pi ks.length (fun i => diagCubeQuotientSpace (ks.get i))
        (fun i => diagCubeQuotient (ks.get i)) (fun i => isPolytope_diagCubeQuotient (ks.get i))
        (fun i => isThreeLevel_diagCubeQuotient (by have := hks (ks.get i) (List.get_mem ks i); omega))
    exact ⟨isPolytope_prod (isPolytope_unitCube a) (isPolytope_prod hHpi_poly hZpi_poly),
      isThreeLevel_prod (isPolytope_unitCube a) (isPolytope_prod hHpi_poly hZpi_poly)
        (isThreeLevel_unitCube a) (isThreeLevel_prod hHpi_poly hZpi_poly hHpi_3 hZpi_3)⟩
  refine ⟨?_, fun a b ks _ hks => hvg_poly_3 a b ks hks⟩
  intro E _ _ _ K hPoly hd h3
  tfae_have 1 → 2 := fun hVG F hF => isVertexGenerated_of_isExposedFace hPoly.convex hF.1 hVG
  tfae_have 2 → 3 := fun h2 F hF =>
    lemma_4_4 (hF.1.isPolytope hPoly) hF.2 (hF.1.isKLevel hPoly h3) (h2 F hF)
  tfae_have 3 → 4 := by
    intro h3F
    have hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F := by
      intro F hF h2L
      have hcard4 : {v | IsVertex F v}.ncard ≤ 4 :=
        card_vertices_le_four_of_two_lines (hF.1.isPolytope hPoly) hF.2 h2L
      rcases h3F F hF with hSq | hH | hZ3
      · rcases hSq with ⟨e, hinj, himg⟩
        refine ⟨hF.2, (isParallelotope_image_of_injOn e hinj).mp ?_⟩
        rw [himg]; exact isParallelotope_unitCube 2
      · exfalso
        rcases hH with ⟨e, hinj, himg⟩
        have hV_img : e '' {v | IsVertex F v} = {v | IsVertex pentagonH v} := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact himg ▸ (isVertex_image_iff_of_injOn e hinj hx.1).mpr hx
          · intro hy
            rcases (himg ▸ hy.1) with ⟨x, hxF, rfl⟩
            exact ⟨x, (isVertex_image_iff_of_injOn e hinj hxF).mp (himg.symm ▸ hy), rfl⟩
        have hV_card : {v | IsVertex F v}.ncard = {v | IsVertex pentagonH v}.ncard := by
          classical
          have hfinF : {v | IsVertex F v}.Finite := by
            rcases hF.1.isPolytope hPoly with ⟨SF, hSF⟩
            rw [hSF]; exact SF.finite_toSet.subset extremePoints_convexHull_subset
          rw [← hV_img, ← hfinF.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact (Finset.card_image_of_injOn (fun x hx y hy h =>
            hinj (subset_affineSpan ℝ F (hfinF.mem_toFinset.mp hx).1)
                 (subset_affineSpan ℝ F (hfinF.mem_toFinset.mp hy).1) h)).symm
        have hH_card : {v | IsVertex pentagonH v}.ncard = 5 := by
          have hset : {v | IsVertex pentagonH v} = (pentagonH_verts : Set (Fin 2 → ℝ)) := by
            ext v; exact isVertex_pentagonH_iff v
          rw [hset, Set.ncard_coe_finset]
          have hne_list : pH_A ∉ ({pH_B, pH_C, pH_D, pH_E} : Finset (Fin 2 → ℝ)) ∧
              pH_B ∉ ({pH_C, pH_D, pH_E} : Finset (Fin 2 → ℝ)) ∧
              pH_C ∉ ({pH_D, pH_E} : Finset (Fin 2 → ℝ)) ∧
              pH_D ∉ ({pH_E} : Finset (Fin 2 → ℝ)) := by
            have hneq : ∀ u v : Fin 2 → ℝ, u 0 ≠ v 0 ∨ u 1 ≠ v 1 → u ≠ v := fun u v h hEq =>
              h.elim (fun h0 => h0 (congrFun hEq 0)) (fun h1 => h1 (congrFun hEq 1))
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hneq _ _ (by norm_num [pH_A, pH_B]), hneq _ _ (by norm_num [pH_A, pH_C]),
                     hneq _ _ (by norm_num [pH_A, pH_D]), hneq _ _ (by norm_num [pH_A, pH_E])⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hneq _ _ (by norm_num [pH_B, pH_C]), hneq _ _ (by norm_num [pH_B, pH_D]),
                     hneq _ _ (by norm_num [pH_B, pH_E])⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hneq _ _ (by norm_num [pH_C, pH_D]), hneq _ _ (by norm_num [pH_C, pH_E])⟩
            · simp only [Finset.mem_singleton]
              exact hneq _ _ (by norm_num [pH_D, pH_E])
          simp only [pentagonH_verts, Finset.card_insert_of_notMem hne_list.1,
            Finset.card_insert_of_notMem hne_list.2.1, Finset.card_insert_of_notMem hne_list.2.2.1,
            Finset.card_insert_of_notMem hne_list.2.2.2, Finset.card_singleton]
        omega
      · exfalso
        rcases hZ3 with ⟨e, hinj, himg⟩
        have hV_img : e '' {v | IsVertex F v} = {v | IsVertex (diagCubeQuotient 3) v} := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact himg ▸ (isVertex_image_iff_of_injOn e hinj hx.1).mpr hx
          · intro hy
            rcases (himg ▸ hy.1) with ⟨x, hxF, rfl⟩
            exact ⟨x, (isVertex_image_iff_of_injOn e hinj hxF).mp (himg.symm ▸ hy), rfl⟩
        have hV_card : {v | IsVertex F v}.ncard = {v | IsVertex (diagCubeQuotient 3) v}.ncard := by
          classical
          have hfinF : {v | IsVertex F v}.Finite := by
            rcases hF.1.isPolytope hPoly with ⟨SF, hSF⟩
            rw [hSF]; exact SF.finite_toSet.subset extremePoints_convexHull_subset
          rw [← hV_img, ← hfinF.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact (Finset.card_image_of_injOn (fun x hx y hy h =>
            hinj (subset_affineSpan ℝ F (hfinF.mem_toFinset.mp hx).1)
                 (subset_affineSpan ℝ F (hfinF.mem_toFinset.mp hy).1) h)).symm
        let P3 : Finset (Finset (Fin 3)) := Finset.univ.filter fun J => J.Nonempty ∧ J ≠ Finset.univ
        have hP3_card : P3.card = 6 := by decide
        have hinj3 : Set.InjOn (diagVert (k := 3)) (P3 : Set (Finset (Fin 3))) := by
          intro J₁ hJ₁ J₂ hJ₂ hEq
          rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₁)).2 with ⟨h1ne, h1p⟩
          rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₂)).2 with ⟨h2ne, h2p⟩
          rw [diagVert, diagVert, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
            diagLine, Submodule.mem_span_singleton] at hEq
          rcases hEq with ⟨c, hc⟩
          have hc0 : c = 0 := by
            by_contra hc_ne
            by_cases hcp : 0 < c
            · obtain ⟨i, hi⟩ := h2ne
              have hci := congrFun hc i; simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, hi, ↓reduceIte] at hci
              by_cases h1 : i ∈ J₁ <;> simp [h1] at hci <;> linarith
            · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
              obtain ⟨i, hi⟩ := h1ne
              have hci := congrFun hc i; simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, hi, ↓reduceIte] at hci
              by_cases h2 : i ∈ J₂ <;> simp [h2] at hci <;> linarith
          subst hc0; ext i
          have hci := congrFun hc i; simp only [zero_smul, Pi.zero_apply, Pi.sub_apply] at hci
          by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp [h1, h2] at hci ⊢
        classical
        have hZ3_set : {v | IsVertex (diagCubeQuotient 3) v} = ((P3.image diagVert : Finset _) : Set _) := by
          ext z; simp only [Set.mem_setOf_eq, isVertex_diagCubeQuotient_iff (by omega : 2 ≤ 3),
            Finset.mem_coe, Finset.mem_image, P3, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨J, hne, hp, rfl⟩; exact ⟨J, ⟨hne, hp⟩, rfl⟩
          · rintro ⟨J, ⟨hne, hp⟩, rfl⟩; exact ⟨J, hne, hp, rfl⟩
        have hZ3_card : {v | IsVertex (diagCubeQuotient 3) v}.ncard = 6 := by
          rw [hZ3_set, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj3, hP3_card]
        omega
    obtain ⟨r, m, F, hF_fac, e, he_inj, he_img⟩ := theorem_1_8_structural hPoly hd h3 hPara
    have hF_poly : ∀ j : Fin r, IsPolytope (F j) := fun j => by
      rcases hF_fac j with ⟨_, hEq⟩ | ⟨hP, _, _⟩ | ⟨k, _, hEq⟩
      · rw [hEq]; exact isPolytope_unitCube _
      · exact hP
      · rcases isAffineEquivSet_symm hEq with ⟨g, _, hg_img⟩
        rw [← hg_img]; exact isPolytope_image_of_affineMap (isPolytope_diagCubeQuotient k) g
    have hF_ne : ∀ j : Fin r, (F j).Nonempty := fun j => by
      rcases hF_fac j with ⟨_, hEq⟩ | ⟨_, hdim2, _⟩ | ⟨k, _, hEq⟩
      · rw [hEq]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
      · exact nonempty_of_one_le_affineDim (by omega)
      · rcases isAffineEquivSet_symm hEq with ⟨g, _, hg_img⟩
        rw [← hg_img]; exact ⟨g 0, 0, ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩, rfl⟩
    have hF_class : ∀ j : Fin r,
        IsAffineEquivSet (F j) (unitCube 1) ∨
        IsAffineEquivSet (F j) (unitCube 2) ∨
        IsAffineEquivSet (F j) pentagonH ∨
        ∃ k : ℕ, 3 ≤ k ∧ IsAffineEquivSet (F j) (diagCubeQuotient k) := fun j => by
      rcases hF_fac j with ⟨hm1, hEq⟩ | ⟨hP, hdim2, _⟩ | ⟨k, hk, hEq⟩
      · left; rw [hEq, hm1]; exact isAffineEquivSet_refl _
      · have hex_vert : ∀ i : Fin r, ∃ v : Fin (m i) → ℝ, IsVertex (F i) v ∧
            ∃ φ : (Fin (m i) → ℝ) →ᵃ[ℝ] ℝ, (∀ y ∈ F i, 0 ≤ φ y) ∧ (∀ y ∈ F i, φ y = 0 ↔ y = v) := fun i => by
          rcases hF_poly i with ⟨Si, hSi⟩
          have hSi_ne : Si.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.coe_empty, convexHull_empty] at hSi
            obtain ⟨y, hy⟩ := hF_ne i; rw [hSi] at hy; exact hy
          classical
          let S_diff : Finset (Fin (m i) → ℝ) := (Si ×ˢ Si).filter (fun p => p.1 ≠ p.2) |>.image (fun p => p.1 - p.2)
          have h0_not : (0 : Fin (m i) → ℝ) ∉ S_diff := by
            intro h0; rcases Finset.mem_image.mp h0 with ⟨p, hp, hEq⟩
            exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp hEq)
          have hex_ell : ∃ ℓ : (Fin (m i) → ℝ) →ₗ[ℝ] ℝ, ∀ d ∈ S_diff, ℓ d ≠ 0 := by
            let f : ℝ → (Fin (m i) → ℝ) →ₗ[ℝ] ℝ := fun t =>
              { toFun := fun x => ∑ k : Fin (m i), t ^ k.val * x k
                map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
                map_smul' := fun c x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
            have hfin_roots : ∀ d ∈ S_diff, ({t : ℝ | f t d = 0}).Finite := fun d hd => by
              have hd_ne : d ≠ 0 := fun h0 => h0_not (h0 ▸ hd)
              let p : Polynomial ℝ := ∑ k : Fin (m i), Polynomial.C (d k) * Polynomial.X ^ k.val
              have hp_ne : p ≠ 0 := fun h0 => hd_ne (funext fun k => by
                have hk := congrArg (fun q : Polynomial ℝ => q.coeff k.val) h0
                change (Polynomial.lcoeff ℝ k.val) p = (Polynomial.lcoeff ℝ k.val) 0 at hk
                simp only [p, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hk
                rw [Finset.sum_eq_single k] at hk
                · simpa using hk
                · intro k' _ hne
                  have he : k.val ≠ k'.val := fun h => hne (Fin.ext h.symm)
                  simp [he]
                · intro h; exact absurd (Finset.mem_univ k) h)
              refine (Polynomial.roots p).toFinset.finite_toSet.subset fun t ht => ?_
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
              have heval : p.eval t = f t d := by
                change (Polynomial.evalRingHom t) p = f t d
                simp only [p, f, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
                  Polynomial.eval_C, Polynomial.eval_X, LinearMap.coe_mk, AddHom.coe_mk]
                refine Finset.sum_congr rfl fun k _ => by ring
              rwa [heval]
            have hU_fin : (⋃ d ∈ S_diff, {t : ℝ | f t d = 0}).Finite :=
              S_diff.finite_toSet.biUnion hfin_roots
            obtain ⟨t, ht⟩ := (Set.infinite_univ.diff hU_fin).nonempty
            refine ⟨f t, fun d hd h0 => ht.2 (Set.mem_biUnion hd h0)⟩
          rcases hex_ell with ⟨ℓ, hℓ_ne⟩
          obtain ⟨v₀, hv₀S, hv₀_max⟩ := Finset.exists_max_image Si ℓ hSi_ne
          have hℓ_strict : ∀ u ∈ Si, u ≠ v₀ → ℓ u < ℓ v₀ := fun u hu hne => by
            have hle := hv₀_max u hu
            have hne_ell : ℓ (v₀ - u) ≠ 0 := hℓ_ne (v₀ - u) (Finset.mem_image.mpr
              ⟨(v₀, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₀S, hu⟩, hne.symm⟩, rfl⟩)
            rw [map_sub] at hne_ell
            exact lt_of_le_of_ne hle (fun h => hne_ell (by linarith))
          have hℓ_all : ∀ y ∈ F i, ℓ y ≤ ℓ v₀ ∧ (ℓ y = ℓ v₀ → y = v₀) := by
            intro y hy; rw [hSi, convexHull_eq] at hy
            rcases hy with ⟨ι, s, w, u, hw0, hw1, huS, rfl⟩
            have hcm : ℓ (s.centerMass w u) = ∑ k ∈ s, w k * ℓ (u k) := by
              rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
            have hle_k : ∀ k ∈ s, ℓ (u k) ≤ ℓ v₀ := fun k hk => hv₀_max (u k) (huS k hk)
            have hle : ℓ (s.centerMass w u) ≤ ℓ v₀ := by
              rw [hcm]
              calc ∑ k ∈ s, w k * ℓ (u k) ≤ ∑ k ∈ s, w k * ℓ v₀ :=
                    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hle_k k hk) (hw0 k hk)
                _ = (∑ k ∈ s, w k) * ℓ v₀ := (Finset.sum_mul _ _ _).symm
                _ = ℓ v₀ := by rw [hw1, one_mul]
            refine ⟨hle, fun hEq => ?_⟩
            rw [hcm] at hEq
            have hsum_eq : ∑ k ∈ s, w k * ℓ (u k) = ∑ k ∈ s, w k * ℓ v₀ := by
              rw [hEq, ← Finset.sum_mul, hw1, one_mul]
            have hterm := (Finset.sum_eq_sum_iff_of_le fun k hk =>
              mul_le_mul_of_nonneg_left (hle_k k hk) (hw0 k hk)).mp hsum_eq
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
            calc ∑ k ∈ s, w k • u k = ∑ k ∈ s, w k • v₀ := Finset.sum_congr rfl fun k hk => by
                  by_cases hwk : w k = 0
                  · simp [hwk]
                  · have hℓk : ℓ (u k) = ℓ v₀ := mul_left_cancel₀ hwk (hterm k hk)
                    by_contra hne
                    have := hℓ_strict (u k) (huS k hk) (fun h => hne (by rw [h]))
                    linarith
              _ = (∑ k ∈ s, w k) • v₀ := (Finset.sum_smul).symm
              _ = v₀ := by rw [hw1, one_smul]
          have hv₀_vert : IsVertex (F i) v₀ := ⟨hSi ▸ subset_convexHull ℝ _ hv₀S, fun y₁ hy₁ y₂ hy₂ hseg => by
            rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
            have h1 := (hℓ_all y₁ hy₁).1; have h2 := (hℓ_all y₂ hy₂).1
            have hEq : r₁ * ℓ y₁ + r₂ * ℓ y₂ = ℓ v₀ := by
              have := congrArg ℓ hcomb; simpa [map_add, map_smul, smul_eq_mul] using this
            have hnn1 : 0 ≤ r₁ * (ℓ v₀ - ℓ y₁) := mul_nonneg (le_of_lt hr₁) (sub_nonneg.mpr h1)
            have hnn2 : 0 ≤ r₂ * (ℓ v₀ - ℓ y₂) := mul_nonneg (le_of_lt hr₂) (sub_nonneg.mpr h2)
            have hsum0 : r₁ * (ℓ v₀ - ℓ y₁) + r₂ * (ℓ v₀ - ℓ y₂) = 0 := by
              have h12 : r₁ * ℓ v₀ + r₂ * ℓ v₀ = ℓ v₀ := by rw [← add_mul, hr12, one_mul]
              linarith
            have hmul0 : r₁ * (ℓ v₀ - ℓ y₁) = 0 := by linarith
            have hsub0 : ℓ v₀ - ℓ y₁ = 0 := (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hr₁)
            exact (hℓ_all y₁ hy₁).2 (by linarith)⟩
          refine ⟨v₀, hv₀_vert, AffineMap.const ℝ _ (ℓ v₀) - ℓ.toAffineMap,
            fun y hy => sub_nonneg.mpr (hℓ_all y hy).1,
            fun y hy => ⟨fun h0 => (hℓ_all y hy).2 (by change ℓ v₀ - ℓ y = 0 at h0; linarith),
              fun h => by change ℓ v₀ - ℓ y = 0; rw [h, sub_self]⟩⟩
        let vFix : ∀ i : Fin r, Fin (m i) → ℝ := fun i => (hex_vert i).choose
        let φFix : ∀ i : Fin r, (Fin (m i) → ℝ) →ᵃ[ℝ] ℝ := fun i => (hex_vert i).choose_spec.2.choose
        have hvFix_mem : ∀ i, vFix i ∈ F i := fun i => (hex_vert i).choose_spec.1.1
        have hφFix_nn : ∀ i y, y ∈ F i → 0 ≤ φFix i y := fun i => (hex_vert i).choose_spec.2.choose_spec.1
        have hφFix_zero : ∀ i y, y ∈ F i → (φFix i y = 0 ↔ y = vFix i) := fun i => (hex_vert i).choose_spec.2.choose_spec.2
        let emb : (Fin (m j) → ℝ) →ᵃ[ℝ] ((i : Fin r) → Fin (m i) → ℝ) :=
          { toFun := fun y i => if h : i = j then h ▸ y else vFix i
            linear :=
              { toFun := fun y i => if h : i = j then h ▸ y else 0
                map_add' := fun y₁ y₂ => by ext i q; by_cases h : i = j <;> [subst h; simp [h]] <;> simp
                map_smul' := fun c y => by ext i q; by_cases h : i = j <;> [subst h; simp [h]] <;> simp }
            map_vadd' := fun p w => by ext i q; by_cases h : i = j <;> [subst h; simp [h]] <;> simp }
        have hemb_inj : Function.Injective emb := fun y₁ y₂ hEq => by
          have := congrFun hEq j; simpa [emb] using this
        let G : Set E := (e.comp emb) '' F j
        have hG_inj : Set.InjOn (e.comp emb) (affineSpan ℝ (F j)) := by
          have hemb_span : ∀ x ∈ affineSpan ℝ (F j), emb x ∈ affineSpan ℝ (Set.pi Set.univ F) := by
            have hsub : emb '' F j ⊆ Set.pi Set.univ F := by
              rintro _ ⟨y, hy, rfl⟩ i _; change (if h : i = j then h ▸ y else vFix i) ∈ F i
              by_cases h : i = j
              · subst h; simpa using hy
              · simp [h, hvFix_mem i]
            intro x hx
            have h1 : emb x ∈ affineSpan ℝ (emb '' F j) := by
              have hle : affineSpan ℝ (F j) ≤ (affineSpan ℝ (emb '' F j)).comap emb :=
                affineSpan_le.mpr (fun y hy => subset_affineSpan ℝ _ ⟨y, hy, rfl⟩)
              exact hle hx
            exact affineSpan_mono ℝ hsub h1
          intro x₁ hx₁ x₂ hx₂ hEq
          exact hemb_inj (he_inj (hemb_span x₁ hx₁) (hemb_span x₂ hx₂) hEq)
        have hG_dim : affineDim G = 2 := by
          rw [affineDim_image_of_injOn (e.comp emb) hG_inj, hdim2]
        obtain ⟨g, _, hg_left, _⟩ := exists_affine_left_inv_of_injOn ⟨fun i => (hF_ne i).choose, fun i _ => (hF_ne i).choose_spec⟩ e he_inj
        let ψG : E →ᵃ[ℝ] ℝ :=
          ∑ i ∈ Finset.univ.erase j, (φFix i).comp ((LinearMap.proj i).toAffineMap.comp g)
        have hψG_eval : ∀ x : E, ψG x = ∑ i ∈ Finset.univ.erase j, φFix i ((g x) i) := fun x => by
          simp [ψG]
        have hψG_nn : ∀ x ∈ K, 0 ≤ ψG x := fun x hx => by
          rcases (he_img ▸ hx) with ⟨z, hz, rfl⟩
          have hgz : g (e z) = z := hg_left z (subset_affineSpan ℝ _ hz)
          rw [hψG_eval, hgz]
          exact Finset.sum_nonneg fun i _ => hφFix_nn i (z i) (hz i (Set.mem_univ i))
        have hG_eq : G = {x ∈ K | ψG x = 0} := by
          ext x; constructor
          · rintro ⟨y, hy, rfl⟩
            have hemb_mem : emb y ∈ Set.pi Set.univ F := fun i _ => by
              change (if h : i = j then h ▸ y else vFix i) ∈ F i
              by_cases h : i = j
              · subst h; simpa using hy
              · simp [h, hvFix_mem i]
            refine ⟨he_img ▸ ⟨emb y, hemb_mem, rfl⟩, ?_⟩
            rw [hψG_eval, AffineMap.coe_comp, Function.comp_apply, hg_left (emb y) (subset_affineSpan ℝ _ hemb_mem)]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i ≠ j := Finset.ne_of_mem_erase hi
            simp only [emb, AffineMap.coe_mk, hne, ↓reduceDIte]
            exact (hφFix_zero i (vFix i) (hvFix_mem i)).mpr rfl
          · rintro ⟨hxK, hψ0⟩
            rcases (he_img ▸ hxK) with ⟨z, hz, rfl⟩
            rw [hψG_eval] at hψ0
            rw [hg_left z (subset_affineSpan ℝ _ hz)] at hψ0
            have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
              hφFix_nn i (z i) (hz i (Set.mem_univ i))).mp hψ0
            refine ⟨z j, hz j (Set.mem_univ j), ?_⟩
            change e (emb (z j)) = e z
            congr 1; ext i q
            by_cases hij : i = j
            · subst hij; simp [emb]
            · simp only [emb, AffineMap.coe_mk, hij, ↓reduceDIte]
              have hzi : z i = vFix i :=
                (hφFix_zero i (z i) (hz i (Set.mem_univ i))).mp (hterm0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
              rw [hzi]
        have hG_ne : G.Nonempty := by obtain ⟨y, hy⟩ := hF_ne j; exact ⟨(e.comp emb) y, y, hy, rfl⟩
        have hG_exp : IsExposedFace K G := ⟨fun _ h => (hG_eq ▸ h).1, hG_ne, ψG, hψG_nn, hG_eq⟩
        have hFG_eq : IsAffineEquivSet (F j) G := ⟨e.comp emb, hG_inj, rfl⟩
        rcases h3F G ⟨hG_exp, hG_dim⟩ with hSq | hH | hZ3
        · right; left; exact isAffineEquivSet_trans hFG_eq hSq
        · right; right; left; exact isAffineEquivSet_trans hFG_eq hH
        · right; right; right; exact ⟨3, le_rfl, isAffineEquivSet_trans hFG_eq hZ3⟩
      · right; right; right; exact ⟨k, hk, hEq⟩
    have hassem : ∀ (n : ℕ) (m' : Fin n → ℕ) (F' : ∀ j : Fin n, Set (Fin (m' j) → ℝ)),
        (∀ j : Fin n, IsAffineEquivSet (F' j) (unitCube 1) ∨
          IsAffineEquivSet (F' j) (unitCube 2) ∨
          IsAffineEquivSet (F' j) pentagonH ∨
          ∃ k : ℕ, 3 ≤ k ∧ IsAffineEquivSet (F' j) (diagCubeQuotient k)) →
        ∃ (a b : ℕ) (ks : List ℕ), (∀ k ∈ ks, 3 ≤ k) ∧
          IsAffineEquivSet (Set.pi Set.univ F') (vgProduct a b ks) := by
      intro n
      induction n with
      | zero =>
        intro m' F' _
        let e0 : ((j : Fin 0) → Fin (m' j) → ℝ) ≃ₗ[ℝ] VGProductSpace 0 0 [] :=
          { toFun := fun _ => (Fin.elim0, Fin.elim0, fun i => Fin.elim0 i)
            invFun := fun _ j => Fin.elim0 j
            map_add' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
            map_smul' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
            left_inv := fun _ => funext fun j => Fin.elim0 j
            right_inv := fun _ => Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) }
        refine ⟨0, 0, [], fun _ h => False.elim (List.not_mem_nil h), e0.toAffineMap,
          fun _ _ _ _ h => e0.injective h, ?_⟩
        ext ⟨xa, xb, xz⟩; constructor
        · rintro ⟨_, _, _⟩; exact ⟨fun i => Fin.elim0 i, fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i⟩
        · intro _; exact ⟨fun j => Fin.elim0 j, fun j _ => Fin.elim0 j,
            Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))⟩
      | succ n ihn =>
        intro m' F' hcl
        obtain ⟨a', b', ks', hks', htail⟩ := ihn (fun j => m' j.succ) (fun j => F' j.succ) (fun j => hcl j.succ)
        let eSplit : ((j : Fin (n + 1)) → Fin (m' j) → ℝ) ≃ₗ[ℝ]
            ((Fin (m' 0) → ℝ) × ((j : Fin n) → Fin (m' j.succ) → ℝ)) :=
          { toFun := fun x => (x 0, fun j => x j.succ)
            invFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨_, _⟩ => rfl }
        have hSplit_eq : IsAffineEquivSet (Set.pi Set.univ F')
            (F' 0 ×ˢ Set.pi Set.univ (fun j : Fin n => F' j.succ)) := by
          refine ⟨eSplit.toAffineMap, fun _ _ _ _ h => eSplit.injective h, ?_⟩
          ext ⟨x0, xr⟩; constructor
          · rintro ⟨x, hx, hEq⟩
            have h0 : x 0 = x0 := congrArg Prod.fst hEq
            have hr : (fun j : Fin n => x j.succ) = xr := congrArg Prod.snd hEq
            exact ⟨h0 ▸ hx 0 (Set.mem_univ 0), fun j _ => by have hxj : xr j = x j.succ := (congrFun hr j).symm; change xr j ∈ F' j.succ; rw [hxj]; exact hx j.succ (Set.mem_univ _)⟩
          · rintro ⟨hx0, hxr⟩
            refine ⟨eSplit.symm (x0, xr), fun i _ => ?_, eSplit.apply_symm_apply _⟩
            refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
        rcases hcl 0 with h1 | h2 | hH | ⟨k, hk, hZk⟩
        · exact ⟨a' + 1, b', ks', hks',
            isAffineEquivSet_trans hSplit_eq
              (isAffineEquivSet_trans (isAffineEquivSet_prod h1 htail) (vgProduct_prepend_cube 1 a' b' ks'))⟩
        · exact ⟨a' + 2, b', ks', hks',
            isAffineEquivSet_trans hSplit_eq
              (isAffineEquivSet_trans (isAffineEquivSet_prod h2 htail) (vgProduct_prepend_cube 2 a' b' ks'))⟩
        · exact ⟨a', b' + 1, ks', hks',
            isAffineEquivSet_trans hSplit_eq
              (isAffineEquivSet_trans (isAffineEquivSet_prod hH htail) (vgProduct_prepend_pentagonH a' b' ks'))⟩
        · refine ⟨a', b', k :: ks', fun x hx => ?_,
            isAffineEquivSet_trans hSplit_eq
              (isAffineEquivSet_trans (isAffineEquivSet_prod hZk htail) (vgProduct_prepend_diagCubeQuotient k a' b' ks'))⟩
          rcases List.mem_cons.mp hx with rfl | hx'; exacts [hk, hks' x hx']
    obtain ⟨a, b, ks, hks, hPi_vg⟩ := hassem r m F hF_class
    have hK_vg : IsAffineEquivSet K (vgProduct a b ks) :=
      isAffineEquivSet_trans (isAffineEquivSet_symm ⟨e, he_inj, he_img⟩) hPi_vg
    have hne_abk : 1 ≤ a + b + ks.length := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hks0 : ks = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha0; subst hb0; subst hks0
      rcases hK_vg with ⟨f, hfinj, hfimg⟩
      have hdim0 : affineDim (vgProduct 0 0 []) = 0 := by
        have hbot : vectorSpan ℝ (vgProduct 0 0 []) = ⊥ := by
          rw [vectorSpan_def, Submodule.span_eq_bot]; rintro w ⟨x, _, y, _, rfl⟩
          exact Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
        simp [affineDim, hbot]
      have h1 := affineDim_image_of_injOn f hfinj
      rw [hfimg, hdim0] at h1; omega
    exact ⟨a, b, ks, hne_abk, hks, hK_vg⟩
  tfae_have 4 → 1 := by
    rintro ⟨a, b, ks, _, hks, hK_vg⟩
    have hHpi_conv : Convex ℝ (Set.pi Set.univ (fun _ : Fin b => pentagonH)) :=
      convex_pi fun _ _ => isPolytope_pentagonH.convex
    have hZpi_conv : Convex ℝ (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
      convex_pi fun i _ => (isPolytope_diagCubeQuotient (ks.get i)).convex
    have hHpi_vg : IsVertexGenerated (Set.pi Set.univ (fun _ : Fin b => pentagonH)) :=
      isVertexGenerated_pi b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH)
        (fun _ => isPolytope_pentagonH.convex) (fun _ => isVertexGenerated_pentagonH)
    have hZpi_vg : IsVertexGenerated (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
      isVertexGenerated_pi ks.length (fun i => diagCubeQuotientSpace (ks.get i))
        (fun i => diagCubeQuotient (ks.get i)) (fun i => (isPolytope_diagCubeQuotient (ks.get i)).convex)
        (fun i => isVertexGenerated_diagCubeQuotient (by have := hks (ks.get i) (List.get_mem ks i); omega))
    have hvg_vg : IsVertexGenerated (vgProduct a b ks) :=
      isVertexGenerated_prod (isConvexBody_unitCube a).1 (hHpi_conv.prod hZpi_conv)
        (isVertexGenerated_unitCube a)
        (isVertexGenerated_prod hHpi_conv hZpi_conv hHpi_vg hZpi_vg)
    exact isVertexGenerated_of_isAffineEquivSet ((isConvexBody_unitCube a).1.prod (hHpi_conv.prod hZpi_conv))
      (isAffineEquivSet_symm hK_vg) hvg_vg
  tfae_finish

private lemma illuminationNumber_pi_le : ∀ (n : ℕ) (F_sp : Fin n → Type*)
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, NormedSpace ℝ (F_sp i)] [∀ i, FiniteDimensional ℝ (F_sp i)]
    (A : ∀ i, Set (F_sp i)), (∀ i, IsPolytope (A i)) → (∀ i, (A i).Nonempty) →
    illuminationNumber (Set.pi Set.univ A) ≤ ∏ i : Fin n, illuminationNumber (A i) := by
  intro n
  induction n with
  | zero =>
    intro F_sp _ _ _ A hPoly _
    have hfr : ¬ (intrinsicFrontier ℝ (Set.pi Set.univ A)).Nonempty := by
      rintro ⟨x, hx⟩
      have hsub : Subsingleton (∀ i : Fin 0, F_sp i) := inferInstance
      have hEq : Set.pi Set.univ A = {x} := by
        ext y; simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_singleton_iff]
        exact ⟨fun _ => Subsingleton.elim y x, fun _ i => Fin.elim0 i⟩
      have hint : x ∈ intrinsicInterior ℝ (Set.pi Set.univ A) := by
        rw [hEq, intrinsicInterior_singleton]; rfl
      have hcl : IsClosed (Set.pi Set.univ A) := isClosed_set_pi fun i _ => (hPoly i).isClosed
      have hx' : x ∈ Set.pi Set.univ A \ intrinsicInterior ℝ (Set.pi Set.univ A) := (intrinsicFrontier_eq_sdiff hcl) ▸ hx
      exact hx'.2 hint
    simp [illuminationNumber, hfr]
  | succ n ih =>
    intro F_sp _ _ _ A hPoly hAne
    let e : (F_sp 0 × ((i : Fin n) → F_sp i.succ)) →ₗ[ℝ] ((i : Fin (n + 1)) → F_sp i) :=
      { toFun := fun ⟨x0, xr⟩ i => Fin.cases x0 xr i
        map_add' := fun ⟨x0, xr⟩ ⟨y0, yr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r ⟨x0, xr⟩ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have he_inj : Function.Injective e := fun ⟨x0, xr⟩ ⟨y0, yr⟩ hEq =>
      Prod.ext (congrFun hEq 0) (funext fun j => congrFun hEq j.succ)
    have himg : e.toAffineMap '' (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ)) = Set.pi Set.univ A := by
      ext f; constructor
      · rintro ⟨⟨x0, xr⟩, ⟨hx0, hxr⟩, rfl⟩ i _
        refine Fin.cases hx0 (fun j => hxr j (Set.mem_univ j)) i
      · intro hf
        refine ⟨(f 0, fun j => f j.succ), ⟨hf 0 (Set.mem_univ 0), fun j _ => hf j.succ (Set.mem_univ _)⟩, ?_⟩
        ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hrest_poly := isPolytope_pi n (fun i => F_sp i.succ) (fun i => A i.succ) (fun i => hPoly i.succ)
    have hrest_ne : (Set.pi Set.univ (fun i : Fin n => A i.succ)).Nonempty :=
      ⟨fun j => (hAne j.succ).choose, fun j _ => (hAne j.succ).choose_spec⟩
    rw [← himg, illuminationNumber_image_of_injOn e.toAffineMap (fun _ _ _ _ h => he_inj h)]
    calc illuminationNumber (A 0 ×ˢ Set.pi Set.univ (fun i : Fin n => A i.succ))
        ≤ illuminationNumber (A 0) * illuminationNumber (Set.pi Set.univ (fun i : Fin n => A i.succ)) :=
          illuminationNumber_prod_le (hPoly 0) hrest_poly (hAne 0) hrest_ne
      _ ≤ illuminationNumber (A 0) * ∏ i : Fin n, illuminationNumber (A i.succ) :=
          Nat.mul_le_mul_left _ (ih (fun i => F_sp i.succ) (fun i => A i.succ) (fun i => hPoly i.succ) (fun i => hAne i.succ))
      _ = ∏ i : Fin (n + 1), illuminationNumber (A i) := (Fin.prod_univ_succ (fun i : Fin (n + 1) => illuminationNumber (A i))).symm

private lemma maxAntipodalCard_set_subset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {S : Set E₁} {T : Set E₂} (hEq : IsAffineEquivSet S T) :
    {n : ℕ | ∃ U : Finset E₁, U.card = n ∧ (U : Set E₁) ⊆ S ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → AreAntipodal S x y} ⊆
    {n : ℕ | ∃ U : Finset E₂, U.card = n ∧ (U : Set E₂) ⊆ T ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → AreAntipodal T x y} := by
  classical
  rcases hEq with ⟨e, hinj, rfl⟩
  rintro n ⟨U, hcard, hUsub, hUanti⟩
  have hinjU : Set.InjOn e (U : Set E₁) :=
    hinj.mono (hUsub.trans (subset_affineSpan ℝ S))
  refine ⟨U.image e, by rw [Finset.card_image_of_injOn hinjU, hcard], ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact ⟨x, hUsub hx, rfl⟩
  · intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
    exact (areAntipodal_image_of_injOn e hinj (hUsub hx₁) (hUsub hx₂)).mpr (hUanti x₁ hx₁ x₂ hx₂ hxne)

private lemma maxAntipodalCard_of_isAffineEquivSet {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hEq : IsAffineEquivSet A B) :
    maxAntipodalCard A = maxAntipodalCard B := by
  have hset := Set.Subset.antisymm (maxAntipodalCard_set_subset hEq)
    (maxAntipodalCard_set_subset (isAffineEquivSet_symm hEq))
  simp only [maxAntipodalCard, hset]

private lemma illuminationNumber_pentagonH_le : illuminationNumber pentagonH ≤ 3 := by
  obtain ⟨V, hVc, hVi⟩ := pentagonH_three_lights
  by_cases hfr : (intrinsicFrontier ℝ pentagonH).Nonempty
  · exact (illuminationNumber_le_of_illuminates hfr hVi).trans hVc
  · simp [illuminationNumber, hfr]

private lemma illuminationNumber_diagCubeQuotient_le {k : ℕ} (hk : 3 ≤ k) :
    illuminationNumber (diagCubeQuotient k) ≤ Nat.choose k (k / 2) := by
  obtain ⟨V, hVc, hVi⟩ := diagCubeQuotient_illumination hk
  by_cases hfr : (intrinsicFrontier ℝ (diagCubeQuotient k)).Nonempty
  · exact (illuminationNumber_le_of_illuminates hfr hVi).trans hVc
  · have hpos : 1 ≤ Nat.choose k (k / 2) := Nat.choose_pos (Nat.div_le_self k 2)
    simpa [illuminationNumber, hfr] using hpos

private lemma choose_half_le_three_mul_pow : ∀ k : ℕ, 3 ≤ k →
    Nat.choose k (k / 2) ≤ 3 * 2 ^ (k - 3) ∧
    (Nat.choose k (k / 2) = 3 * 2 ^ (k - 3) ↔ k = 3 ∨ k = 4) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases h3 : k + 1 = 3
    · rw [h3]; decide
    · by_cases h4 : k + 1 = 4
      · rw [h4]; decide
      · by_cases h5 : k + 1 = 5
        · rw [h5]; decide
        · have hk3 : 3 ≤ k := by omega
          have hstep : Nat.choose (k + 1) ((k + 1) / 2) ≤ 2 * Nat.choose k (k / 2) := by
            by_cases heven : k % 2 = 0
            · have hdiv : (k + 1) / 2 = k / 2 := by omega
              rw [hdiv]
              cases hq : k / 2 with
              | zero => omega
              | succ m =>
                rw [Nat.choose_succ_succ]
                have hle : Nat.choose k m ≤ Nat.choose k (m + 1) := by
                  have hsym : k = 2 * (m + 1) := by omega
                  -- Use Pascal / monotonicity: m + 1 ≤ k / 2 ⇒ C(k, m) ≤ C(k, m+1)
                  have h1 : (m + 1) * Nat.choose k (m + 1) = (k - m) * Nat.choose k m := by
                    have h2 := Nat.choose_succ_right_eq k m
                    linarith
                  have hkm_ge : m + 1 ≤ k - m := by omega
                  nlinarith
                change Nat.choose k m + Nat.choose k (m + 1) ≤ 2 * Nat.choose k (m + 1)
                omega
            · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
              rw [hdiv, Nat.choose_succ_succ]
              have hsym : Nat.choose k (k / 2 + 1) = Nat.choose k (k / 2) := by
                have hk_eq : k - k / 2 = k / 2 + 1 := by omega
                rw [← hk_eq, Nat.choose_symm (Nat.div_le_self k 2)]
              rw [hsym]; omega
          have hlt_prev : Nat.choose k (k / 2) < 3 * 2 ^ (k - 3) := by
            have ⟨hle, heq⟩ := ih hk3
            by_cases hk5 : 5 ≤ k
            · exact lt_of_le_of_ne hle (fun h => by rcases heq.mp h with rfl | rfl <;> omega)
            · exfalso; omega
          have hpow : 3 * 2 ^ (k + 1 - 3) = 2 * (3 * 2 ^ (k - 3)) := by
            have : k + 1 - 3 = (k - 3) + 1 := by omega
            rw [this, pow_succ]; ring
          have hlt : Nat.choose (k + 1) ((k + 1) / 2) < 3 * 2 ^ (k + 1 - 3) := by linarith
          exact ⟨le_of_lt hlt, ⟨fun h => absurd h (ne_of_lt hlt), fun h => by rcases h with h | h <;> omega⟩⟩

/-- **Theorem 1.7 (`\label{thm:count}`):** Exact maximum antipodal cardinality and illumination
number for `vgProduct a b ks`, and `3 · 2^{d-2}` bound with equality cases off parallelotopes. -/
theorem theorem_1_7_proof {a b : ℕ} {ks : List ℕ}
    (hne : 1 ≤ a + b + ks.length) (hks : ∀ k ∈ ks, 3 ≤ k)
    {K : Set E} (hK : IsAffineEquivSet K (vgProduct a b ks)) :
    affineDim K = a + 2 * b + (ks.map (fun k => k - 1)).sum ∧
      maxAntipodalCard K = illuminationNumber K ∧
      illuminationNumber K =
        2 ^ a * 3 ^ b * (ks.map (fun k => Nat.choose k (k / 2))).prod ∧
      (¬ IsParallelotope K →
        illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2) ∧
          (illuminationNumber K = 3 * 2 ^ (affineDim K - 2) ↔
            (b = 1 ∧ ks = []) ∨ (b = 0 ∧ (ks = [3] ∨ ks = [4])))) := by
  classical
  -- Reduce to P = vgProduct a b ks via affine invariance
  let P := vgProduct a b ks
  have hdim_eq : affineDim K = affineDim P := by
    rcases hK with ⟨e, hinj, hEq⟩; change affineDim K = affineDim (vgProduct a b ks); rw [← hEq]; exact (affineDim_image_of_injOn e hinj).symm
  have hanti_eq : maxAntipodalCard K = maxAntipodalCard P := maxAntipodalCard_of_isAffineEquivSet hK
  have hillum_eq : illuminationNumber K = illuminationNumber P := by
    rcases hK with ⟨e, hinj, hEq⟩; change illuminationNumber K = illuminationNumber (vgProduct a b ks); rw [← hEq]; exact (illuminationNumber_image_of_injOn e hinj).symm
  have hpar_iff : IsParallelotope K ↔ IsParallelotope P := by
    rcases hK with ⟨e, hinj, hEq⟩; change IsParallelotope K ↔ IsParallelotope (vgProduct a b ks); rw [← hEq]; exact (isParallelotope_image_of_injOn e hinj).symm
  rw [hdim_eq, hanti_eq, hillum_eq, hpar_iff]
  -- Basic nonemptiness and polytopeness of factors
  have hcube_ne : (unitCube a).Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hH_ne : pentagonH.Nonempty := ⟨pH_A, (mem_pentagonH_iff _).mpr (by norm_num [pH_A])⟩
  have hZ_ne : ∀ i : Fin ks.length, (diagCubeQuotient (ks.get i)).Nonempty := fun i =>
    ⟨0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩
  have hHpi_ne : (Set.pi Set.univ (fun _ : Fin b => pentagonH)).Nonempty :=
    ⟨fun _ => pH_A, fun _ _ => (mem_pentagonH_iff _).mpr (by norm_num [pH_A])⟩
  have hZpi_ne : (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))).Nonempty :=
    ⟨fun _ => 0, fun i _ => ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩⟩
  have hHpi_poly : IsPolytope (Set.pi Set.univ (fun _ : Fin b => pentagonH)) :=
    isPolytope_pi b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH) (fun _ => isPolytope_pentagonH)
  have hZpi_poly : IsPolytope (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
    isPolytope_pi ks.length (fun i => diagCubeQuotientSpace (ks.get i))
      (fun i => diagCubeQuotient (ks.get i)) (fun i => isPolytope_diagCubeQuotient (ks.get i))
  have hP_poly : IsPolytope P := isPolytope_prod (isPolytope_unitCube a) (isPolytope_prod hHpi_poly hZpi_poly)
  have hP_ne : P.Nonempty := ⟨(0, fun _ => pH_A, fun _ => 0),
    ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => (mem_pentagonH_iff _).mpr (by norm_num [pH_A]),
      fun i _ => ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩⟩⟩
  -- 1. Dimension of P
  have hsum_ks : (∑ i : Fin ks.length, (ks.get i - 1)) = (ks.map (fun k => k - 1)).sum := by
    rw [← List.sum_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hprod_ks : (∏ i : Fin ks.length, Nat.choose (ks.get i) (ks.get i / 2)) =
      (ks.map (fun k => Nat.choose k (k / 2))).prod := by
    rw [← List.prod_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hdim_P : affineDim P = a + 2 * b + (ks.map (fun k => k - 1)).sum := by
    change affineDim (unitCube a ×ˢ (Set.pi Set.univ (fun _ : Fin b => pentagonH) ×ˢ
      Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i)))) = _
    rw [affineDim_prod hcube_ne (hHpi_ne.prod hZpi_ne),
      affineDim_prod hHpi_ne hZpi_ne, affineDim_unitCube a,
      affineDim_pi b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH) (fun _ => hH_ne),
      affineDim_pi ks.length (fun i => diagCubeQuotientSpace (ks.get i))
        (fun i => diagCubeQuotient (ks.get i)) hZ_ne]
    simp only [affineDim_pentagonH, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hZ_dim : ∑ i : Fin ks.length, affineDim (diagCubeQuotient (ks.get i)) =
        ∑ i : Fin ks.length, (ks.get i - 1) :=
      Finset.sum_congr rfl fun i _ => affineDim_diagCubeQuotient (by have := hks (ks.get i) (List.get_mem ks i); omega)
    rw [hZ_dim, hsum_ks]; ring
  have hdim_pos : 1 ≤ affineDim P := by
    rw [hdim_P]
    by_cases hks_nil : ks = []
    · subst hks_nil; simp at hne ⊢; omega
    · obtain ⟨k₀, hk₀⟩ := List.exists_mem_of_ne_nil ks hks_nil
      have hge : k₀ - 1 ≤ (ks.map (fun k => k - 1)).sum :=
        List.single_le_sum (fun x _ => Nat.zero_le x) (k₀ - 1) (List.mem_map_of_mem hk₀)
      have := hks k₀ hk₀; omega
  -- 2. Pairwise antipodal lower bound: M ≤ maxAntipodalCard P ≤ illuminationNumber P
  let M : ℕ := 2 ^ a * 3 ^ b * (ks.map (fun k => Nat.choose k (k / 2))).prod
  have hM_le_anti : M ≤ maxAntipodalCard P := by
    let Sa : Finset (Fin a → ℝ) := Finset.univ.image (cornerVec (d := a))
    have hSa_card : Sa.card = 2 ^ a := by
      rw [Finset.card_image_of_injective _ cornerVec_injective, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hSa_sub : (Sa : Set (Fin a → ℝ)) ⊆ unitCube a := fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, _, rfl⟩; exact cornerVec_mem_unitCube w
    have hSa_anti : ∀ x ∈ Sa, ∀ y ∈ Sa, x ≠ y → AreAntipodal (unitCube a) x y := fun x hx y hy hne => by
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact areAntipodal_unitCube_corners (fun h => hne (by rw [h]))
    obtain ⟨SH, hSH_card, hSH_sub, hSH_anti⟩ := pentagonH_antipodal_triple
    obtain ⟨Sb, hSb_card, hSb_sub, hSb_anti⟩ := antipodal_pi b (fun _ => Fin 2 → ℝ)
      (fun _ => pentagonH) (fun _ => SH) (fun _ => hSH_sub) (fun _ => hSH_anti)
    have hZ_ex : ∀ i : Fin ks.length, ∃ A : Finset (diagCubeQuotientSpace (ks.get i)),
        A.card = Nat.choose (ks.get i) (ks.get i / 2) ∧
        (A : Set (diagCubeQuotientSpace (ks.get i))) ⊆ diagCubeQuotient (ks.get i) ∧
        ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (diagCubeQuotient (ks.get i)) x y :=
      fun i => diagCubeQuotient_antipodal (hks (ks.get i) (List.get_mem ks i))
    let SZ : ∀ i : Fin ks.length, Finset (diagCubeQuotientSpace (ks.get i)) := fun i => (hZ_ex i).choose
    obtain ⟨Sks, hSks_card, hSks_sub, hSks_anti⟩ := antipodal_pi ks.length
      (fun i => diagCubeQuotientSpace (ks.get i))
      (fun i => diagCubeQuotient (ks.get i)) SZ
      (fun i => (hZ_ex i).choose_spec.2.1) (fun i => (hZ_ex i).choose_spec.2.2)
    have h2 := antipodal_prod hSb_sub hSks_sub hSb_anti hSks_anti
    have h1 := antipodal_prod hSa_sub h2.1 hSa_anti h2.2
    have hcard_all : (Sa ×ˢ (Sb ×ˢ Sks)).card = M := by
      rw [Finset.card_product, Finset.card_product, hSa_card, hSb_card, hSks_card]
      have hSb' : (∏ _i : Fin b, SH.card) = 3 ^ b := by simp [hSH_card]
      have hSks' : (∏ i : Fin ks.length, (SZ i).card) = (ks.map (fun k => Nat.choose k (k / 2))).prod := by
        rw [← hprod_ks]; exact Finset.prod_congr rfl fun i _ => (hZ_ex i).choose_spec.1
      rw [hSb', hSks', ← mul_assoc]
    have hbdd : BddAbove {n : ℕ | ∃ A : Finset (VGProductSpace a b ks), A.card = n ∧
        (A : Set (VGProductSpace a b ks)) ⊆ P ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal P x y} := by
      refine ⟨illuminationNumber P, ?_⟩
      rintro n ⟨A, hn, hAsub, hAanti⟩; subst hn
      exact card_le_illuminationNumber_of_pairwise_antipodal (hP_poly.isConvexBody hP_ne) hdim_pos A hAanti
    exact le_csSup hbdd ⟨Sa ×ˢ (Sb ×ˢ Sks), hcard_all, h1.1, h1.2⟩
  have hanti_le_illum : maxAntipodalCard P ≤ illuminationNumber P := by
    have hne_set : {n : ℕ | ∃ A : Finset (VGProductSpace a b ks), A.card = n ∧
        (A : Set (VGProductSpace a b ks)) ⊆ P ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal P x y}.Nonempty :=
      ⟨0, ∅, rfl, by simp, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    exact csSup_le hne_set fun n ⟨A, hn, _, hAanti⟩ => hn ▸
      card_le_illuminationNumber_of_pairwise_antipodal (hP_poly.isConvexBody hP_ne) hdim_pos A hAanti
  -- 3. Illumination upper bound: illuminationNumber P ≤ M
  have hillum_le_M : illuminationNumber P ≤ M := by
    calc illuminationNumber P
        ≤ illuminationNumber (unitCube a) *
            illuminationNumber (Set.pi Set.univ (fun _ : Fin b => pentagonH) ×ˢ
              Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i))) :=
          illuminationNumber_prod_le (isPolytope_unitCube a) (isPolytope_prod hHpi_poly hZpi_poly)
            hcube_ne (hHpi_ne.prod hZpi_ne)
      _ ≤ illuminationNumber (unitCube a) *
            (illuminationNumber (Set.pi Set.univ (fun _ : Fin b => pentagonH)) *
              illuminationNumber (Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i)))) :=
          Nat.mul_le_mul_left _ (illuminationNumber_prod_le hHpi_poly hZpi_poly hHpi_ne hZpi_ne)
      _ ≤ 2 ^ a * ((∏ _i : Fin b, illuminationNumber pentagonH) *
            (∏ i : Fin ks.length, illuminationNumber (diagCubeQuotient (ks.get i)))) := by
          rw [illuminationNumber_unitCube a]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (illuminationNumber_pi_le b (fun _ => Fin 2 → ℝ) (fun _ => pentagonH) (fun _ => isPolytope_pentagonH) (fun _ => hH_ne))
            (illuminationNumber_pi_le ks.length (fun i => diagCubeQuotientSpace (ks.get i))
              (fun i => diagCubeQuotient (ks.get i)) (fun i => isPolytope_diagCubeQuotient (ks.get i)) hZ_ne))
      _ ≤ 2 ^ a * (3 ^ b * (∏ i : Fin ks.length, Nat.choose (ks.get i) (ks.get i / 2))) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc (∏ _i : Fin b, illuminationNumber pentagonH) ≤ ∏ _i : Fin b, 3 :=
                  Finset.prod_le_prod' fun _ _ => illuminationNumber_pentagonH_le
              _ = 3 ^ b := by simp
          · exact Finset.prod_le_prod' fun i _ =>
              illuminationNumber_diagCubeQuotient_le (hks (ks.get i) (List.get_mem ks i))
      _ = M := by rw [hprod_ks, ← mul_assoc]
  have hanti_eq_M : maxAntipodalCard P = M := le_antisymm (hanti_le_illum.trans hillum_le_M) hM_le_anti
  have hillum_eq_M : illuminationNumber P = M := le_antisymm hillum_le_M (hM_le_anti.trans hanti_le_illum)
  refine ⟨hdim_P, hanti_eq_M.trans hillum_eq_M.symm, hillum_eq_M, ?_⟩
  -- 4. Non-parallelotope bound and equality cases
  intro hNotPar
  have hnot_cube : ¬ (b = 0 ∧ ks = []) := by
    rintro ⟨rfl, rfl⟩
    apply hNotPar
    have hdim_a : affineDim P = a := by simpa using hdim_P
    let eC : (Fin (affineDim P) → ℝ) →ᵃ[ℝ] VGProductSpace a 0 [] :=
      LinearMap.toAffineMap
        { toFun := fun x => (fun i => x ⟨i.val, by omega⟩, Fin.elim0, fun i => Fin.elim0 i)
          map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
          map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) }
    have heC_inj : Function.Injective eC := fun x₁ x₂ hEq => by
      have h1 := congrArg Prod.fst hEq
      ext i; exact congrFun h1 ⟨i.val, by omega⟩
    refine ⟨eC, heC_inj, ?_⟩
    ext ⟨xa, xb, xz⟩; constructor
    · rintro ⟨x, hx, hEq⟩
      have h1 : (fun i : Fin a => x ⟨i.val, by omega⟩) = xa := congrArg Prod.fst hEq
      refine ⟨fun i => h1 ▸ hx ⟨i.val, by omega⟩, fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i⟩
    · rintro ⟨hxa, _, _⟩
      refine ⟨fun i => xa ⟨i.val, by omega⟩, fun i => hxa ⟨i.val, by omega⟩, ?_⟩
      exact Prod.ext (by ext i; rfl) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
  rw [hillum_eq_M, hdim_P]
  -- Helper on list product of binomials vs powers of 2
  have hks_bound : ∀ L : List ℕ, (∀ k ∈ L, 3 ≤ k) →
      (L = [] ∧ (L.map (fun k => Nat.choose k (k / 2))).prod = 1 ∧ (L.map (fun k => k - 1)).sum = 0) ∨
      (L ≠ [] ∧ 2 ≤ (L.map (fun k => k - 1)).sum ∧
        (L.map (fun k => Nat.choose k (k / 2))).prod ≤ 3 * 2 ^ ((L.map (fun k => k - 1)).sum - 2) ∧
        ((L.map (fun k => Nat.choose k (k / 2))).prod = 3 * 2 ^ ((L.map (fun k => k - 1)).sum - 2) ↔
          L = [3] ∨ L = [4])) := by
    intro L
    induction L with
    | nil => intro _; exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons k tl ih =>
      intro hL
      have hk : 3 ≤ k := hL k (List.mem_cons_self)
      have htl := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      have ⟨hck_le, hck_eq⟩ := choose_half_le_three_mul_pow k hk
      rcases htl with ⟨rfl, _, _⟩ | ⟨htl_ne, htl_sum, htl_le, _⟩
      · right
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one, true_and]
        have hsub : k - 1 - 2 = k - 3 := by omega
        rw [hsub]
        refine ⟨by omega, hck_le, ?_⟩
        rw [hck_eq]; simp
      · right
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.map_cons, List.sum_cons, List.prod_cons, true_and]
        set S := (tl.map (fun k => k - 1)).sum
        set Q := (tl.map (fun k => Nat.choose k (k / 2))).prod
        have hpow : 2 ^ ((k - 1) + S - 2) = 2 ^ (k - 3) * 2 ^ (S - 2) * 4 := by
          have : (k - 1) + S - 2 = (k - 3) + (S - 2) + 2 := by omega
          rw [this, pow_add, pow_add]; norm_num
        have hlt : Nat.choose k (k / 2) * Q < 3 * 2 ^ ((k - 1) + S - 2) := by
          have h1 : Nat.choose k (k / 2) * Q ≤ (3 * 2 ^ (k - 3)) * (3 * 2 ^ (S - 2)) :=
            Nat.mul_le_mul hck_le htl_le
          have h2 : 0 < 2 ^ (k - 3) * 2 ^ (S - 2) := by positivity
          rw [hpow]; nlinarith
        refine ⟨by omega, le_of_lt hlt, ?_⟩
        constructor
        · intro hEq; omega
        · rintro (h | h) <;> injection h with _ htl_eq <;> exact absurd htl_eq htl_ne
  rcases hks_bound ks hks with ⟨rfl, hprod1, hsum0⟩ | ⟨hks_ne, hks_sum, hks_le, hks_eq⟩
  · -- ks = [], so b ≥ 1
    have hb1 : 1 ≤ b := by by_contra h; exact hnot_cube ⟨by omega, rfl⟩
    simp only [M, List.map_nil, List.prod_nil, mul_one, List.sum_nil, add_zero]
    have hpow_b : ∀ n : ℕ, 1 ≤ n → 3 ^ n ≤ 3 * 2 ^ (2 * n - 2) ∧ (3 ^ n = 3 * 2 ^ (2 * n - 2) ↔ n = 1) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ihn =>
        intro _
        cases n with
        | zero => simp
        | succ m =>
          have ⟨hle, _⟩ := ihn (by omega)
          have hpow : 2 ^ (2 * (m + 1 + 1) - 2) = 4 * 2 ^ (2 * (m + 1) - 2) := by
            have : 2 * (m + 1 + 1) - 2 = (2 * (m + 1) - 2) + 2 := by omega
            rw [this, pow_add]; ring
          have hlt : 3 ^ (m + 1 + 1) < 3 * 2 ^ (2 * (m + 1 + 1) - 2) := by
            rw [pow_succ, hpow]
            have hpos : 0 < 2 ^ (2 * (m + 1) - 2) := by positivity
            nlinarith
          exact ⟨le_of_lt hlt, ⟨fun h => by omega, fun h => by omega⟩⟩
    have ⟨hble, hbeq⟩ := hpow_b b hb1
    have hpow_tot : 2 ^ (a + 2 * b - 2) = 2 ^ a * 2 ^ (2 * b - 2) := by
      have : a + 2 * b - 2 = a + (2 * b - 2) := by omega
      rw [this, pow_add]
    rw [hpow_tot]
    have ha_pos : 0 < 2 ^ a := by positivity
    refine ⟨by calc 2 ^ a * 3 ^ b ≤ 2 ^ a * (3 * 2 ^ (2 * b - 2)) := Nat.mul_le_mul_left _ hble
              _ = 3 * (2 ^ a * 2 ^ (2 * b - 2)) := by ring, ?_⟩
    constructor
    · intro hEq
      have h3b : 3 ^ b = 3 * 2 ^ (2 * b - 2) := Nat.eq_of_mul_eq_mul_left ha_pos (by linarith)
      exact Or.inl ⟨hbeq.mp h3b, trivial⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, h | h⟩)
      · ring
      · exact absurd h (by simp)
      · exact absurd h (by simp)
  · -- ks ≠ []
    set S := (ks.map (fun k => k - 1)).sum
    set Q := (ks.map (fun k => Nat.choose k (k / 2))).prod
    have h3b_le : ∀ n : ℕ, 3 ^ n ≤ 2 ^ (2 * n) ∧ (3 ^ n = 2 ^ (2 * n) ↔ n = 0) := by
      intro n; induction n with
      | zero => simp
      | succ m ihm =>
        have hlt : 3 ^ (m + 1) < 2 ^ (2 * (m + 1)) := by
          rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
          have hpos : 0 < 2 ^ (2 * m) := by positivity
          nlinarith [ihm.1]
        exact ⟨le_of_lt hlt, ⟨fun h => by omega, fun h => by omega⟩⟩
    have hpow_tot : 2 ^ (a + 2 * b + S - 2) = 2 ^ a * 2 ^ (2 * b) * 2 ^ (S - 2) := by
      have : a + 2 * b + S - 2 = a + 2 * b + (S - 2) := by omega
      rw [this, pow_add, pow_add]
    change 2 ^ a * 3 ^ b * Q ≤ 3 * 2 ^ (a + 2 * b + S - 2) ∧ _
    rw [hpow_tot]
    have ha_pos : 0 < 2 ^ a := by positivity
    have hle_all : 2 ^ a * 3 ^ b * Q ≤ 3 * (2 ^ a * 2 ^ (2 * b) * 2 ^ (S - 2)) := by
      calc 2 ^ a * 3 ^ b * Q ≤ 2 ^ a * 2 ^ (2 * b) * (3 * 2 ^ (S - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (h3b_le b).1) hks_le
        _ = 3 * (2 ^ a * 2 ^ (2 * b) * 2 ^ (S - 2)) := by ring
    refine ⟨hle_all, ?_⟩
    constructor
    · intro hEq
      have hQ_pos : 0 < Q := by
        dsimp only [Q]
        have : ∀ L : List ℕ, (∀ k ∈ L, 3 ≤ k) → 0 < (L.map (fun k => Nat.choose k (k / 2))).prod := by
          intro L; induction L with
          | nil => intro _; simp
          | cons k tl ihl =>
            intro hL; simp only [List.map_cons, List.prod_cons]
            exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self k 2)) (ihl fun x hx => hL x (List.mem_cons_of_mem _ hx))
        exact this ks hks
      have hb0 : b = 0 := by
        by_contra hb_ne
        have hlt : 3 ^ b < 2 ^ (2 * b) := lt_of_le_of_ne (h3b_le b).1 (fun h => hb_ne ((h3b_le b).2.mp h))
        have hS_pos : 0 < 2 ^ (S - 2) := by positivity
        have hstrict : 2 ^ a * 3 ^ b * Q < 3 * (2 ^ a * 2 ^ (2 * b) * 2 ^ (S - 2)) := by
          calc 2 ^ a * 3 ^ b * Q ≤ 2 ^ a * 3 ^ b * (3 * 2 ^ (S - 2)) := Nat.mul_le_mul_left _ hks_le
            _ < 2 ^ a * 2 ^ (2 * b) * (3 * 2 ^ (S - 2)) := by
                have h1 : 2 ^ a * 3 ^ b < 2 ^ a * 2 ^ (2 * b) := Nat.mul_lt_mul_of_pos_left hlt ha_pos
                exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ = 3 * (2 ^ a * 2 ^ (2 * b) * 2 ^ (S - 2)) := by ring
        exact absurd hEq (ne_of_lt hstrict)
      subst hb0
      have hEq' : 2 ^ a * Q = 2 ^ a * (3 * 2 ^ (S - 2)) := by
        change 2 ^ a * 3 ^ 0 * Q = 3 * (2 ^ a * 2 ^ (2 * 0) * 2 ^ (S - 2)) at hEq
        simpa [pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc] using hEq
      have hQ_eq : Q = 3 * 2 ^ (S - 2) := Nat.eq_of_mul_eq_mul_left ha_pos hEq'
      exact Or.inr ⟨rfl, hks_eq.mp hQ_eq⟩
    · rintro (⟨_, hnil⟩ | ⟨rfl, h3 | h4⟩)
      · exact absurd hnil hks_ne
      · subst h3; change 2 ^ a * 3 ^ 0 * (Nat.choose 3 (3 / 2) * 1) = 3 * (2 ^ a * 2 ^ (2 * 0) * 2 ^ (3 - 1 + 0 - 2))
        have : Nat.choose 3 (3 / 2) = 3 := by decide
        rw [this]; ring
      · subst h4; change 2 ^ a * 3 ^ 0 * (Nat.choose 4 (4 / 2) * 1) = 3 * (2 ^ a * 2 ^ (2 * 0) * 2 ^ (4 - 1 + 0 - 2))
        have : Nat.choose 4 (4 / 2) = 6 := by decide
        rw [this]; ring

/-- **Theorem 1.8 (`\label{thm:strong}`):** Complete statement combining factorization,
noncentrally symmetric two-face splitting, and illumination bounds. -/
theorem theorem_1_8_proof {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K)
    (hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F) :
    IsAffineProductOf IsThreeLevelFactor K ∧
      (∀ F, IsTwoFace K F → ¬ IsCentrallySymmetric F →
        ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
          IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F)) ∧
      (illuminationNumber K ≤ 2 ^ (affineDim K) ∧
        (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K)) ∧
      (¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2)) := by
  have hStruct := theorem_1_8_structural hPoly hd h3 hPara
  refine ⟨hStruct, fun F hF hNotSym => lemma_4_2 hPoly hd h3 hPara hF hNotSym, ?_⟩
  rcases hStruct with ⟨r, m, F, hF_fac, e, he_inj, he_img⟩
  have hF_poly : ∀ j : Fin r, IsPolytope (F j) := fun j => by
    rcases hF_fac j with ⟨_, hEq⟩ | ⟨hP, _, _⟩ | ⟨k, _, hEq⟩
    · rw [hEq]; exact isPolytope_unitCube _
    · exact hP
    · rcases isAffineEquivSet_symm hEq with ⟨g, _, hg_img⟩
      rw [← hg_img]; exact isPolytope_image_of_affineMap (isPolytope_diagCubeQuotient k) g
  have hF_ne : ∀ j : Fin r, (F j).Nonempty := fun j => by
    rcases hF_fac j with ⟨_, hEq⟩ | ⟨_, hdim2, _⟩ | ⟨k, _, hEq⟩
    · rw [hEq]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    · exact nonempty_of_one_le_affineDim (by omega)
    · rcases isAffineEquivSet_symm hEq with ⟨g, _, hg_img⟩
      rw [← hg_img]; exact ⟨g 0, 0, ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩, rfl⟩
  have hdim_K : affineDim K = ∑ j : Fin r, affineDim (F j) := by
    rw [← he_img, affineDim_image_of_injOn e he_inj,
      affineDim_pi r (fun j => Fin (m j) → ℝ) F hF_ne]
  have hillum_K_le : illuminationNumber K ≤ ∏ j : Fin r, illuminationNumber (F j) := by
    rw [← he_img, illuminationNumber_image_of_injOn e he_inj]
    exact illuminationNumber_pi_le r (fun j => Fin (m j) → ℝ) F hF_poly hF_ne
  have hfac_le : ∀ j : Fin r, illuminationNumber (F j) ≤ 2 ^ affineDim (F j) := fun j => by
    rcases hF_fac j with ⟨_, hEq⟩ | ⟨hP, hdim2, _⟩ | ⟨k, hk, hEq⟩
    · rw [hEq, affineDim_unitCube, illuminationNumber_unitCube]
    · by_cases hpar : IsParallelotope (F j)
      · rw [illuminationNumber_of_isParallelotope hpar]
      · have hle3 := lemma_2_1 hP hdim2 hpar
        rw [hdim2]; omega
    · rcases hEq with ⟨g, hginj, hgimg⟩
      have hdimZ : affineDim (F j) = k - 1 := by
        rw [← affineDim_image_of_injOn g hginj, hgimg, affineDim_diagCubeQuotient (by omega)]
      have hIZ : illuminationNumber (F j) ≤ Nat.choose k (k / 2) := by
        rw [← illuminationNumber_image_of_injOn g hginj, hgimg]
        exact illuminationNumber_diagCubeQuotient_le hk
      have hck := (choose_half_le_three_mul_pow k hk).1
      have hpow : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
        have : k - 1 = (k - 3) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hdimZ, hpow]; omega
  have hfac_strict : ∀ j : Fin r, ¬ IsParallelotope (F j) →
      2 ≤ affineDim (F j) ∧ illuminationNumber (F j) ≤ 3 * 2 ^ (affineDim (F j) - 2) := fun j hnp => by
    rcases hF_fac j with ⟨_, hEq⟩ | ⟨hP, hdim2, _⟩ | ⟨k, hk, hEq⟩
    · exact absurd (hEq ▸ isParallelotope_unitCube _) hnp
    · rw [hdim2]; exact ⟨le_rfl, by simpa using lemma_2_1 hP hdim2 hnp⟩
    · rcases hEq with ⟨g, hginj, hgimg⟩
      have hdimZ : affineDim (F j) = k - 1 := by
        rw [← affineDim_image_of_injOn g hginj, hgimg, affineDim_diagCubeQuotient (by omega)]
      have hIZ : illuminationNumber (F j) ≤ Nat.choose k (k / 2) := by
        rw [← illuminationNumber_image_of_injOn g hginj, hgimg]
        exact illuminationNumber_diagCubeQuotient_le hk
      have hck := (choose_half_le_three_mul_pow k hk).1
      rw [hdimZ]
      have hsub : k - 1 - 2 = k - 3 := by omega
      rw [hsub]; exact ⟨by omega, hIZ.trans hck⟩
  have hall_par : (∀ j : Fin r, IsParallelotope (F j)) → IsParallelotope K := by
    intro hpar
    have hpi_par : ∀ (n : ℕ) (m' : Fin n → ℕ) (F' : ∀ j : Fin n, Set (Fin (m' j) → ℝ)),
        (∀ j, IsParallelotope (F' j)) → (∀ j, (F' j).Nonempty) →
        IsParallelotope (Set.pi Set.univ F') := by
      intro n
      induction n with
      | zero =>
        intro m' F' _ _
        have hdim0 : affineDim (Set.pi Set.univ F') = 0 := by
          have hbot : vectorSpan ℝ (Set.pi Set.univ F') = ⊥ := by
            rw [vectorSpan_def, Submodule.span_eq_bot]; rintro w ⟨a, _, b, _, rfl⟩; ext j; exact Fin.elim0 j
          simp [affineDim, hbot]
        let e0 : (Fin (affineDim (Set.pi Set.univ F')) → ℝ) →ᵃ[ℝ] ((j : Fin 0) → Fin (m' j) → ℝ) :=
          AffineMap.const ℝ _ (fun j => Fin.elim0 j)
        refine ⟨e0, fun x₁ x₂ _ => funext fun i => by have := i.isLt; omega, ?_⟩
        ext f; constructor
        · rintro ⟨_, _, rfl⟩ j _; exact Fin.elim0 j
        · intro _; exact ⟨fun _ => 0, fun i => by have := i.isLt; omega, funext fun j => Fin.elim0 j⟩
      | succ n ihn =>
        intro m' F' hp' hne'
        set d0 := affineDim (F' 0)
        set dr := affineDim (Set.pi Set.univ (fun j : Fin n => F' j.succ))
        rcases hp' 0 with ⟨e0, he0_inj, he0_img⟩
        rcases ihn (fun j => m' j.succ) (fun j => F' j.succ) (fun j => hp' j.succ) (fun j => hne' j.succ) with
          ⟨er, her_inj, her_img⟩
        have hdim_eq : affineDim (Set.pi Set.univ F') = d0 + dr := by
          rw [affineDim_pi (n + 1) _ F' hne', Fin.sum_univ_succ,
            ← affineDim_pi n _ (fun j => F' j.succ) (fun j => hne' j.succ)]
        let proj0 : (Fin (affineDim (Set.pi Set.univ F')) → ℝ) →ₗ[ℝ] (Fin d0 → ℝ) :=
          { toFun := fun x i => x ⟨i.val, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        let projr : (Fin (affineDim (Set.pi Set.univ F')) → ℝ) →ₗ[ℝ] (Fin dr → ℝ) :=
          { toFun := fun x i => x ⟨d0 + i.val, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        let eAll : (Fin (affineDim (Set.pi Set.univ F')) → ℝ) →ᵃ[ℝ] ((j : Fin (n + 1)) → Fin (m' j) → ℝ) :=
          { toFun := fun x => Fin.cases (e0 (proj0 x)) (fun k => er (projr x) k)
            linear :=
              { toFun := fun x => Fin.cases (e0.linear (proj0 x)) (fun k => er.linear (projr x) k)
                map_add' := fun x y => by
                  funext j; refine Fin.cases ?_ ?_ j
                  · change e0.linear (proj0 (x + y)) = e0.linear (proj0 x) + e0.linear (proj0 y)
                    rw [map_add, map_add]
                  · intro k
                    change er.linear (projr (x + y)) k = er.linear (projr x) k + er.linear (projr y) k
                    rw [map_add, map_add]; rfl
                map_smul' := fun c x => by
                  funext j; refine Fin.cases ?_ ?_ j
                  · change e0.linear (proj0 (c • x)) = c • e0.linear (proj0 x)
                    rw [map_smul, map_smul]
                  · intro k
                    change er.linear (projr (c • x)) k = c • er.linear (projr x) k
                    rw [map_smul, map_smul]; rfl }
            map_vadd' := fun p w => by
              funext j; refine Fin.cases ?_ ?_ j
              · change e0 (proj0 (w + p)) = e0.linear (proj0 w) + e0 (proj0 p)
                rw [map_add]; simpa [vadd_eq_add] using e0.map_vadd (proj0 p) (proj0 w)
              · intro k
                change er (projr (w + p)) k = er.linear (projr w) k + er (projr p) k
                rw [map_add]; simpa [vadd_eq_add] using congrFun (er.map_vadd (projr p) (projr w)) k }
        have heAll_inj : Function.Injective eAll := fun x₁ x₂ hEq => by
          have h0 : proj0 x₁ = proj0 x₂ := he0_inj (by simpa [eAll] using congrFun hEq 0)
          have hr : projr x₁ = projr x₂ := her_inj (funext fun k => by simpa [eAll] using congrFun hEq k.succ)
          ext i
          by_cases hi : i.val < d0
          · exact congrFun h0 ⟨i.val, hi⟩
          · have h1 := congrFun hr ⟨i.val - d0, by omega⟩
            change x₁ ⟨d0 + (i.val - d0), by omega⟩ = x₂ ⟨d0 + (i.val - d0), by omega⟩ at h1
            have hidx : (⟨d0 + (i.val - d0), by omega⟩ : Fin (affineDim (Set.pi Set.univ F'))) = i :=
              Fin.ext (by change d0 + (i.val - d0) = i.val; omega)
            rwa [hidx] at h1
        refine ⟨eAll, heAll_inj, ?_⟩
        ext f; constructor
        · rintro ⟨x, hx, rfl⟩ j _
          refine Fin.cases ?_ ?_ j
          · change e0 (fun i => x ⟨i.val, by omega⟩) ∈ F' 0
            exact he0_img.le ⟨fun i => x ⟨i.val, by omega⟩, fun i => hx _, rfl⟩
          · intro k
            have hmem : er (fun i => x ⟨d0 + i.val, by omega⟩) ∈ Set.pi Set.univ (fun j : Fin n => F' j.succ) :=
              her_img.le ⟨fun i => x ⟨d0 + i.val, by omega⟩, fun i => hx _, rfl⟩
            exact hmem k (Set.mem_univ k)
        · intro hf
          rcases he0_img.symm.le (hf 0 (Set.mem_univ 0)) with ⟨x0, hx0, hEq0⟩
          rcases her_img.symm.le (show (fun k : Fin n => f k.succ) ∈ Set.pi Set.univ (fun j : Fin n => F' j.succ) from
            fun k _ => hf k.succ (Set.mem_univ _)) with ⟨xr, hxr, hEqr⟩
          let x : Fin (affineDim (Set.pi Set.univ F')) → ℝ := fun i =>
            if h : i.val < d0 then x0 ⟨i.val, h⟩ else xr ⟨i.val - d0, by omega⟩
          refine ⟨x, fun i => by dsimp only [x]; split_ifs with h <;> [exact hx0 _; exact hxr _], ?_⟩
          funext j; refine Fin.cases ?_ ?_ j
          · have hx0' : (fun i : Fin d0 => x ⟨i.val, by omega⟩) = x0 := by ext i; simp [x, i.isLt]
            change e0 (fun i => x ⟨i.val, by omega⟩) = f 0
            rw [hx0', hEq0]
          · intro k
            have hxr' : (fun i : Fin dr => x ⟨d0 + i.val, by omega⟩) = xr := by
              ext i; have hnot : ¬ (d0 + i.val < d0) := by omega
              simp only [x, hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by change d0 + i.val - d0 = i.val; omega)
            change er (fun i => x ⟨d0 + i.val, by omega⟩) k = f k.succ
            rw [hxr', hEqr]
    rw [← he_img, isParallelotope_image_of_injOn e he_inj]
    exact hpi_par r m F hpar hF_ne
  have hle_2d : illuminationNumber K ≤ 2 ^ affineDim K := by
    calc illuminationNumber K ≤ ∏ j : Fin r, illuminationNumber (F j) := hillum_K_le
      _ ≤ ∏ j : Fin r, 2 ^ affineDim (F j) := Finset.prod_le_prod' fun j _ => hfac_le j
      _ = 2 ^ (∑ j : Fin r, affineDim (F j)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ affineDim K := by rw [hdim_K]
  have hnot_par_le : ¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2) := by
    intro hnp
    have hex_np : ∃ j₀ : Fin r, ¬ IsParallelotope (F j₀) := by
      by_contra hall; push Not at hall; exact hnp (hall_par hall)
    rcases hex_np with ⟨j₀, hj₀⟩
    obtain ⟨hd0, hI0⟩ := hfac_strict j₀ hj₀
    have hsplit_prod : (∏ j : Fin r, illuminationNumber (F j)) =
        illuminationNumber (F j₀) * ∏ j ∈ Finset.univ.erase j₀, illuminationNumber (F j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    have hsplit_sum : affineDim K = affineDim (F j₀) + ∑ j ∈ Finset.univ.erase j₀, affineDim (F j) := by
      rw [hdim_K]; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    calc illuminationNumber K ≤ ∏ j : Fin r, illuminationNumber (F j) := hillum_K_le
      _ = illuminationNumber (F j₀) * ∏ j ∈ Finset.univ.erase j₀, illuminationNumber (F j) := hsplit_prod
      _ ≤ (3 * 2 ^ (affineDim (F j₀) - 2)) * ∏ j ∈ Finset.univ.erase j₀, 2 ^ affineDim (F j) :=
          Nat.mul_le_mul hI0 (Finset.prod_le_prod' fun j _ => hfac_le j)
      _ = (3 * 2 ^ (affineDim (F j₀) - 2)) * 2 ^ (∑ j ∈ Finset.univ.erase j₀, affineDim (F j)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = 3 * 2 ^ (affineDim K - 2) := by
          have hexp : affineDim (F j₀) - 2 + ∑ j ∈ Finset.univ.erase j₀, affineDim (F j) = affineDim K - 2 := by
            omega
          rw [mul_assoc, ← pow_add, hexp]
  refine ⟨⟨hle_2d, ⟨fun hEq => ?_, fun hpar => illuminationNumber_of_isParallelotope hpar⟩⟩, hnot_par_le⟩
  by_contra hnp
  have h3le := hnot_par_le hnp
  have hex_np : ∃ j₀ : Fin r, ¬ IsParallelotope (F j₀) := by
    by_contra hall; push Not at hall; exact hnp (hall_par hall)
  rcases hex_np with ⟨j₀, hj₀⟩
  have hd0 := (hfac_strict j₀ hj₀).1
  have hd2 : 2 ≤ affineDim K := by
    rw [hdim_K]
    exact hd0.trans (Finset.single_le_sum (f := fun j => affineDim (F j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
  have hpow : 2 ^ affineDim K = 4 * 2 ^ (affineDim K - 2) := by
    have : affineDim K = (affineDim K - 2) + 2 := by omega
    rw [this, pow_add]; norm_num; ring
  have hpos : 0 < 2 ^ (affineDim K - 2) := by positivity
  omega

end VertexGenerated

end FewLevelIllumination
