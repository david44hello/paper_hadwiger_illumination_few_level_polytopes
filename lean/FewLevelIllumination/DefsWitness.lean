-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.Basic

/-!
# Concrete Non-Vacuity Witnesses for Selected Core Definitions

Provides elementary compiled witnesses on concrete objects (`unitCube d` for `d = 2, 3`,
`pentagonH`, and `diagCubeQuotient k`): dimension, polytopality, parallelotope status, and
illumination numbers of `unitCube 2` and `unitCube 3`; nonemptiness and membership of the
extra vertex `(-1/2, 1/2)` in `pentagonH`; nonemptiness of `diagCubeQuotient k`; and
nontriviality (two distinct points) of `diagCubeQuotient 3`. This file does not test all core
definitions (such as compatibility orientations, domination mass, or simultaneous illumination);
the stronger polygon, quotient, measure, and illumination properties are proved in the main
library modules (`VertexGenerated.lean`, `TransitiveOrder.lean`, `SimMaxima.lean`, etc.).
-/

@[expose] public section

namespace FewLevelIllumination.Witnesses

theorem unitCube_two_dim : affineDim (unitCube 2) = 2 := affineDim_unitCube 2
theorem unitCube_three_dim : affineDim (unitCube 3) = 3 := affineDim_unitCube 3
theorem unitCube_two_par : IsParallelotope (unitCube 2) := isParallelotope_unitCube 2
theorem unitCube_two_illum : illuminationNumber (unitCube 2) = 4 := illuminationNumber_unitCube 2
theorem unitCube_three_illum : illuminationNumber (unitCube 3) = 8 := illuminationNumber_unitCube 3

theorem unitCube_isPolytope (d : ℕ) : IsPolytope (unitCube d) := by
  classical
  refine ⟨Finset.univ.image cornerVec, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    -- Every point in [0, 1]^d is a convex combination of {0, 1}^d corners
    have hpi : x ∈ Set.pi Set.univ (fun _ : Fin d => convexHull ℝ ({(0 : ℝ), 1} : Set ℝ)) := by
      intro i _
      have hi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i
      rw [convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hi
    -- Direct multilinear weights: w(v) = ∏ i, (if v i then x i else 1 - x i)
    let w : (Fin d → Bool) → ℝ := fun v => ∏ i : Fin d, if v i then x i else 1 - x i
    have hw_nn : ∀ v ∈ (Finset.univ : Finset (Fin d → Bool)), 0 ≤ w v := fun v _ =>
      Finset.prod_nonneg fun i _ => by
        cases v i
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hx i).2]
        · simp only [↓reduceIte]; exact (hx i).1
    have hw_sum : ∑ v : Fin d → Bool, w v = 1 := by
      have hprod := Fintype.prod_sum (fun (i : Fin d) (b : Bool) => if b then x i else 1 - x i)
      rw [← hprod]
      refine Finset.prod_eq_one fun i _ => ?_
      simp
    have hcm : (Finset.univ : Finset (Fin d → Bool)).centerMass w cornerVec = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, cornerVec]
      let g : Fin d → Bool → ℝ := fun i b =>
        if i = j then (if b then x i else 0) else (if b then x i else 1 - x i)
      have h1 : ∀ v : Fin d → Bool,
          w v * (if v j then (1 : ℝ) else 0) = ∏ i : Fin d, g i (v i) := by
        intro v
        cases hv : v j
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hv])
        · simp only [↓reduceIte, mul_one, w]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hij : i = j
          · subst hij; simp [g, hv]
          · simp [g, hij]
      simp_rw [h1]
      rw [← Fintype.prod_sum g]
      have h2 : ∀ i : Fin d, (∑ b : Bool, g i b) = if i = j then x i else 1 := by
        intro i
        by_cases hij : i = j
        · subst hij; simp [g]
        · simp [g, hij]
      simp_rw [h2]
      simp
    rw [convexHull_eq]
    refine ⟨Fin d → Bool, Finset.univ, w, cornerVec, hw_nn, hw_sum, ?_, hcm⟩
    intro v _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  · refine convexHull_min ?_ (isConvexBody_unitCube d).1
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, _, rfl⟩
    exact cornerVec_mem_unitCube v

theorem pentagonH_nonempty : pentagonH.Nonempty := by
  refine ⟨0, subset_convexHull ℝ _ (Set.mem_union_left _ fun i => ⟨le_rfl, zero_le_one⟩)⟩

theorem pentagonH_extra_mem : (![(-1 / 2 : ℝ), (1 / 2 : ℝ)] : Fin 2 → ℝ) ∈ pentagonH :=
  subset_convexHull ℝ _ (Set.mem_union_right _ rfl)

theorem diagCubeQuotient_nonempty (k : ℕ) : (diagCubeQuotient k).Nonempty :=
  ⟨0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩

theorem diagCubeQuotient_three_nontrivial :
    ∃ x y : diagCubeQuotientSpace 3, x ∈ diagCubeQuotient 3 ∧ y ∈ diagCubeQuotient 3 ∧ x ≠ y := by
  refine ⟨(diagLine 3).mkQ ![1, 0, 0], (diagLine 3).mkQ 0,
    ⟨![1, 0, 0], fun i => by fin_cases i <;> norm_num, rfl⟩,
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
  intro hEq
  rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hEq
  rw [diagLine, Submodule.mem_span_singleton] at hEq
  rcases hEq with ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp at h0 h1
  linarith

end FewLevelIllumination.Witnesses
