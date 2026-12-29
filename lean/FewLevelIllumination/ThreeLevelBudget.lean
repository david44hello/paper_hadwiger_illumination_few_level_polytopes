-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.ThreeLevelBudgetBase
public import FewLevelIllumination.ThreeLevelBudgetBox
public import FewLevelIllumination.OrthantBases

/-!
# Section 6.3: Complete Inductive Proof of Theorem 1.3 (Half-Triangle Illumination Bound)

Completes the strong induction on dimension (using the triangle-charge and box-case helpers from
`ThreeLevelBudgetBase.lean` and `ThreeLevelBudgetBox.lean`) and proves the complete compared
declaration `theorem_1_3_proof` (`\label{thm:budget}`): for every three-level non-parallelotope
`d`-polytope (`d ≥ 2`), `I(K) ≤ 3 · 2^{d-2} + T_K / 2`, strict when `T_K > 0`, and sharp when
`T_K = 0` (via `budget_sharp_example`).
-/

@[expose] public section

namespace FewLevelIllumination

section ThreeLevelBudget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem budget_selected_fiber_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (t : E →ᵃ[ℝ] ℝ)
    (hdim : affineDim {z ∈ K | t z = 1} < affineDim K)
    (Z : Set E) (hZ : Z ⊆ budgetSparseSet K t)
    (hface : ∀ x ∈ Z, IsExposedFace K (budgetFiber K t x) ∧
      budgetFiber K t x ⊆ intrinsicFrontier ℝ K ∧
      affineDim (budgetFiber K t x) ≤ affineDim {z ∈ K | t z = 1})
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (S : Finset (Set E)) (hS : (S : Set (Set E)) ⊆ budgetFiber K t '' Z)
    (T : Set (Set E)) (hT : T.Finite)
    (hST : ∀ F ∈ S, budgetTriangles F ⊆ T) :
    ∃ V : Finset E,
      2 * V.card ≤ S.card * (2 * 2 ^ affineDim {z ∈ K | t z = 1}) + T.ncard ∧
      ∀ F ∈ S, ∀ z, IsVertex K z → z ∈ F → ∃ v ∈ V, IlluminatesBy K v z := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | @insert F S hFS ihS =>
    have hFR := hS (show F ∈ (↑(insert F S) : Set (Set E)) by simp)
    have hSR : (S : Set (Set E)) ⊆ budgetFiber K t '' Z := by
      intro G hG
      exact hS (Finset.mem_insert_of_mem hG)
    have hsub : budgetFiber K t '' Z ⊆ budgetSparseFibers K t := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hZ hz, rfl⟩
    obtain ⟨x, hx, hxF⟩ := hFR
    have hdata := hface x hx
    rw [hxF] at hdata
    obtain ⟨hFe, hfront, hFd⟩ := hdata
    obtain ⟨W, hw, hW⟩ :=
      budget_general_face_cover hK (by omega) hFe hfront (by omega) ih
    have hpow : (2 : ℕ) ^ affineDim F ≤ 2 ^ affineDim {z ∈ K | t z = 1} :=
      Nat.pow_le_pow_right (by decide) hFd
    let A := budgetTriangles F
    have hAT : A ⊆ T := hST F (by simp)
    have hAf : A.Finite := hT.subset hAT
    have hrest : ∀ G ∈ S, budgetTriangles G ⊆ T \ A := by
      intro G hG H hH
      refine ⟨hST G (Finset.mem_insert_of_mem hG) hH, ?_⟩
      intro hHA
      have hne : F ≠ G := by
        intro he
        exact hFS (he ▸ hG)
      have hdis := budget_sparse_fibers_disjoint t
        (show F ∈ budgetSparseFibers K t from ⟨x, hZ hx, hxF⟩)
        (hsub (hSR hG)) hne
      obtain ⟨z, hz⟩ := hH.1.1.2.1
      exact Set.disjoint_left.mp hdis (hHA.1.1.1 hz) (hH.1.1.1 hz)
    have hTf : (T \ A).Finite := hT.subset (fun _ h => h.1)
    obtain ⟨V, hv, hV⟩ := ihS hSR (T \ A) hTf hrest
    have hdis : Disjoint A (T \ A) := by
      apply Set.disjoint_left.mpr
      exact fun _ h h' => h'.2 h
    have he : A ∪ (T \ A) = T := by
      ext H
      constructor
      · rintro (h | h)
        · exact hAT h
        · exact h.1
      · intro h
        by_cases hm : H ∈ A
        · exact Or.inl hm
        · exact Or.inr ⟨h, hm⟩
    have hcount := Set.ncard_union_eq hdis hAf hTf
    rw [he] at hcount
    have htri : triangularTwoFaceCount F = A.ncard := rfl
    refine ⟨W ∪ V, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hFS, Nat.add_mul, one_mul]
      have hcard := Finset.card_union_le W V
      omega
    · intro G hG z hz hzG
      rcases Finset.mem_insert.mp hG with he' | h
      · subst G
        obtain ⟨w, hwm, hwz⟩ := hW z hz hzG
        exact ⟨w, Finset.mem_union.mpr (Or.inl hwm), hwz⟩
      · obtain ⟨v, hvm, hvz⟩ := hV G h z hz hzG
        exact ⟨v, Finset.mem_union.mpr (Or.inr hvm), hvz⟩


private theorem budget_selected_weight_count {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (X R : Set E)
    (hXE : X ⊆ budgetExceptions K t) (hRX : R ⊆ X)
    (hrest : ∀ x ∈ X, x ∉ R → ¬ BudgetSparse K t x)
    (j : ℕ) (hj : 1 ≤ j)
    (hextra : ∀ x ∈ R, (∃ F G : Set E,
      F ∈ budgetExternal K t ∧ G ∈ budgetExternal K t ∧
      F ≠ G ∧ budgetWeight t x F = 2 ∧ budgetWeight t x G = 1) ∨ j = 2) :
    4 * X.ncard + 2 * (budgetInternal K t).ncard ≤
      2 * (budgetExternal K t).ncard + R.ncard * j := by
  classical
  let T := budgetExternal K t
  let A := budgetInternal K t
  have hX : X.Finite := (budget_finite_exceptions hK t).subset hXE
  have hR : R.Finite := hX.subset hRX
  have hT : T.Finite := budget_external_finite hK t
  have hA : A.Finite := hT.subset (fun _ h => h.1)
  let S := hX.toFinset
  let U := hT.toFinset
  have hS : (S : Set E) = X := hX.coe_toFinset
  have hU : (U : Set (Set E)) = T := hT.coe_toFinset
  have hlow : ∀ x ∈ S, 4 ≤ (∑ F ∈ U, budgetWeight t x F) +
      (if x ∈ R then j else 0) := by
    intro x hx
    have hx' : x ∈ X := by rw [← hS]; exact hx
    by_cases hr : x ∈ R
    · rw [if_pos hr]
      rcases hextra x hr with hpair | hj2
      · obtain ⟨F, G, hF, hG, hne, hwF, hwG⟩ := hpair
        have hsub : ({F, G} : Finset (Set E)) ⊆ U := by
          intro H hH
          change H ∈ (U : Set (Set E))
          rw [hU]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hH
          rcases hH with rfl | rfl
          · exact hF
          · exact hG
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun H => budgetWeight t x H) hsub (fun _ _ _ => Nat.zero_le _)
        simp [hne, hwF, hwG] at hle
        omega
      · obtain ⟨F, hF⟩ := hXE hx'
        have hFT : F ∈ T := budget_external_of_middle t hF.1 hF.2.1
          hF.2.2.1.1 hF.2.2.2.1 hF.2.2.2.2.1
        have hFU : F ∈ U := by
          change F ∈ (U : Set (Set E))
          rwa [hU]
        have hle := Finset.single_le_sum
          (f := fun G => budgetWeight t x G) (fun _ _ => Nat.zero_le _) hFU
        rw [budget_weight_single t (budget_charge_middle hF)] at hle
        omega
    · have hn : ¬ BudgetSparse K t x := hrest x hx' hr
      unfold BudgetSparse at hn
      push_neg at hn
      obtain ⟨V, hV, hsum⟩ := hn
      have hVU : V ⊆ U := by
        intro F hF
        change F ∈ (U : Set (Set E))
        rw [hU]
        exact hV hF
      rw [if_neg hr, add_zero]
      exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hVU
        (fun _ _ _ => Nat.zero_le _))
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := U)] at hsum
  have hhigh : (∑ F ∈ U, ∑ x ∈ S, budgetWeight t x F) +
      (∑ F ∈ U, if F ∈ A then (2 : ℕ) else 0) ≤ ∑ _F ∈ U, 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro F hF
    by_cases ha : F ∈ A
    · rw [if_pos ha]
      have hzero : ∀ x ∈ S, budgetWeight t x F = 0 :=
        fun x _ => budget_internal_weight t ha x
      rw [Finset.sum_eq_zero hzero]
    · rw [if_neg ha, add_zero]
      have hFT : F ∈ T := by rw [← hU]; exact hF
      exact budget_weight_sum t hFT.1.2 S
  have hfilterR : S.filter (fun x => x ∈ R) = hR.toFinset := by
    ext x
    have hx : x ∈ S ↔ x ∈ X := by
      change x ∈ (S : Set E) ↔ _
      rw [hS]
    simp only [Finset.mem_filter, hx, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hRX h, h⟩⟩
  have hfilterA : U.filter (fun F => F ∈ A) = hA.toFinset := by
    ext F
    have hF : F ∈ U ↔ F ∈ T := by
      change F ∈ (U : Set (Set E)) ↔ _
      rw [hU]
    simp only [Finset.mem_filter, hF, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hrSum : (∑ x ∈ S, if x ∈ R then j else 0) =
      hR.toFinset.card * j := by
    rw [← Finset.sum_filter, hfilterR]
    simp
  have haSum : (∑ F ∈ U, if F ∈ A then (2 : ℕ) else 0) =
      hA.toFinset.card * 2 := by
    rw [← Finset.sum_filter, hfilterA]
    simp
  rw [hrSum] at hsum
  rw [haSum] at hhigh
  simp only [Finset.sum_const, smul_eq_mul] at hhigh hsum
  have hcS : S.card = X.ncard := by rw [← Set.ncard_coe_finset, hS]
  have hcU : U.card = T.ncard := by rw [← Set.ncard_coe_finset, hU]
  have hcR : hR.toFinset.card = R.ncard := by
    rw [← Set.ncard_coe_finset, hR.coe_toFinset]
  have hcA : hA.toFinset.card = A.ncard := by
    rw [← Set.ncard_coe_finset, hA.coe_toFinset]
  rw [hcR] at hsum
  change 4 * X.ncard + 2 * A.ncard ≤ 2 * T.ncard + R.ncard * j
  omega


private theorem budget_two_boxes_common_cover {W : Submodule ℝ E} {k : ℕ}
    (hk : 2 ≤ k) (hWdim : Module.finrank ℝ W = k)
    {F1 F2 : Set E} (hF1p : IsPolytope F1) (hF2p : IsPolytope F2)
    (hF1box : IsParallelotope F1) (hF2box : IsParallelotope F2)
    (hF1dim : affineDim F1 = k) (hF2dim : affineDim F2 = k)
    (hF1W : vectorSpan ℝ F1 = W) (hF2W : vectorSpan ℝ F2 = W) :
    ∃ V : Finset E, V.card ≤ 2 ^ k ∧
      BudgetRelative F1 V ∧ BudgetRelative F2 V := by
  classical
  have hF1ne : F1.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hF2ne : F2.Nonempty := nonempty_of_one_le_affineDim (by omega)
  obtain ⟨x1, hx1⟩ := hF1ne
  obtain ⟨x2, hx2⟩ := hF2ne
  let bW : Module.Basis (Fin k) ℝ W := Module.finBasisOfFinrankEq ℝ W hWdim
  let Φ : (Fin k → ℝ) ≃ₗ[ℝ] W := bW.equivFun.symm
  let emb : (Fin k → ℝ) →ₗ[ℝ] E := W.subtype.comp Φ.toLinearMap
  have hemb_inj : Function.Injective emb :=
    (Subtype.val_injective).comp Φ.injective
  let T1 : (Fin k → ℝ) →ᵃ[ℝ] E := emb.toAffineMap + AffineMap.const ℝ _ x1
  let T2 : (Fin k → ℝ) →ᵃ[ℝ] E := emb.toAffineMap + AffineMap.const ℝ _ x2
  have hT1_inj : Function.Injective T1 := fun a b h => by
    change emb a + x1 = emb b + x1 at h
    exact hemb_inj (add_right_cancel h)
  have hT2_inj : Function.Injective T2 := fun a b h => by
    change emb a + x2 = emb b + x2 at h
    exact hemb_inj (add_right_cancel h)
  let K1 : Set (Fin k → ℝ) := T1 ⁻¹' F1
  let K2 : Set (Fin k → ℝ) := T2 ⁻¹' F2
  have hT1_img : T1 '' K1 = F1 := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hz
      have hmem : z - x1 ∈ W := hF1W ▸ budget_difference_mem hx1 hz
      refine ⟨Φ.symm ⟨z - x1, hmem⟩, ?_, ?_⟩
      · change emb (Φ.symm ⟨z - x1, hmem⟩) + x1 ∈ F1
        have heq : emb (Φ.symm ⟨z - x1, hmem⟩) = z - x1 := by
          change (Φ (Φ.symm ⟨z - x1, hmem⟩) : E) = z - x1
          rw [Φ.apply_symm_apply]
        rw [heq, sub_add_cancel]; exact hz
      · change emb (Φ.symm ⟨z - x1, hmem⟩) + x1 = z
        have heq : emb (Φ.symm ⟨z - x1, hmem⟩) = z - x1 := by
          change (Φ (Φ.symm ⟨z - x1, hmem⟩) : E) = z - x1
          rw [Φ.apply_symm_apply]
        rw [heq, sub_add_cancel]
  have hT2_img : T2 '' K2 = F2 := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hz
      have hmem : z - x2 ∈ W := hF2W ▸ budget_difference_mem hx2 hz
      refine ⟨Φ.symm ⟨z - x2, hmem⟩, ?_, ?_⟩
      · change emb (Φ.symm ⟨z - x2, hmem⟩) + x2 ∈ F2
        have heq : emb (Φ.symm ⟨z - x2, hmem⟩) = z - x2 := by
          change (Φ (Φ.symm ⟨z - x2, hmem⟩) : E) = z - x2
          rw [Φ.apply_symm_apply]
        rw [heq, sub_add_cancel]; exact hz
      · change emb (Φ.symm ⟨z - x2, hmem⟩) + x2 = z
        have heq : emb (Φ.symm ⟨z - x2, hmem⟩) = z - x2 := by
          change (Φ (Φ.symm ⟨z - x2, hmem⟩) : E) = z - x2
          rw [Φ.apply_symm_apply]
        rw [heq, sub_add_cancel]
  have hK1_dim : affineDim K1 = k := by
    have := affineDim_image_of_injOn T1 hT1_inj.injOn (K := K1)
    rw [hT1_img, hF1dim] at this; exact this.symm
  have hK2_dim : affineDim K2 = k := by
    have := affineDim_image_of_injOn T2 hT2_inj.injOn (K := K2)
    rw [hT2_img, hF2dim] at this; exact this.symm
  have hK1_box : IsParallelotope K1 := by
    obtain ⟨e1, he1_inj, he1_img⟩ := hF1box
    have hcast : Fin (affineDim K1) ≃ Fin (affineDim F1) := finCongr (hK1_dim.trans hF1dim.symm)
    let e1' : (Fin (affineDim K1) → ℝ) →ᵃ[ℝ] E :=
      e1.comp (LinearEquiv.funCongrLeft ℝ ℝ hcast.symm).toAffineMap
    obtain ⟨Ucomp, hUcomp⟩ := exists_isCompl W
    let projW : E →ₗ[ℝ] W := W.projectionOnto Ucomp hUcomp
    let S1 : E →ᵃ[ℝ] (Fin k → ℝ) :=
      (Φ.symm.toLinearMap.comp projW).toAffineMap - AffineMap.const ℝ E (Φ.symm (projW x1))
    have hS1_lin : ∀ v, S1.linear v = Φ.symm (projW v) := fun v => by simp [S1]
    have hS1_T1 : ∀ u, S1 (T1 u) = u := fun u => by
      change Φ.symm (projW (emb u + x1)) - Φ.symm (projW x1) = u
      rw [map_add, map_add, add_sub_cancel_right]
      have hp : projW (emb u) = Φ u := Submodule.projectionOnto_apply_left hUcomp (Φ u)
      rw [hp, Φ.symm_apply_apply]
    let g1 : (Fin (affineDim K1) → ℝ) →ᵃ[ℝ] (Fin k → ℝ) := S1.comp e1'
    have hg1_inj : Function.Injective g1 := by
      intro a b hab
      have ha_diff : e1' a - e1' b ∈ W := by
        have h0 : e1' 0 ∈ F1 := by
          rw [← he1_img]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, by
            dsimp only [e1', AffineMap.comp_apply]; congr 1⟩
        have h1 : ∀ u, e1' u - e1' 0 ∈ W := fun u => by
          have : e1' u - e1' 0 = e1'.linear u := by
            have := e1'.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; rw [this, add_sub_cancel_right]
          rw [this, ← hF1W]
          have hlin : e1'.linear u = ∑ j, u j • (e1' (Pi.single j 1) - e1' 0) := by
            have hu : u = ∑ j, u j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
            conv_lhs => rw [hu]; rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul]; congr 1
            have := e1'.map_vadd 0 (Pi.single j (1 : ℝ)); simp only [vadd_eq_add, add_zero] at this
            rw [this, add_sub_cancel_right]
          rw [hlin]
          refine (vectorSpan ℝ F1).sum_mem fun j _ => (vectorSpan ℝ F1).smul_mem _ ?_
          have hj : e1' (Pi.single j 1) ∈ F1 := by
            rw [← he1_img]; refine ⟨fun m => Pi.single (M := fun _ => ℝ) j (1 : ℝ) (hcast.symm m), fun m => ?_, by
              dsimp only [e1', AffineMap.comp_apply]; congr 1⟩
            by_cases hm : hcast.symm m = j
            · dsimp only; rw [hm, Pi.single_eq_same]; norm_num
            · dsimp only; rw [Pi.single_eq_of_ne hm]; norm_num
          exact budget_difference_mem h0 hj
        have : e1' a - e1' b = (e1' a - e1' 0) - (e1' b - e1' 0) := by abel
        rw [this]; exact W.sub_mem (h1 a) (h1 b)
      have hdiff0 : S1.linear (e1' a - e1' b) = 0 := by
        have := S1.map_vadd (e1' b) (e1' a - e1' b)
        simp only [vadd_eq_add, sub_add_cancel] at this
        have hab' : S1 (e1' a) = S1 (e1' b) := hab
        rw [hab'] at this
        have hsub0 := congrArg (· - S1 (e1' b)) this.symm
        simpa using hsub0
      have hp : projW (e1' a - e1' b) = ⟨e1' a - e1' b, ha_diff⟩ :=
        Submodule.projectionOnto_apply_left hUcomp ⟨e1' a - e1' b, ha_diff⟩
      have h1 : Φ.symm ⟨e1' a - e1' b, ha_diff⟩ = 0 := by
        rw [hS1_lin, hp] at hdiff0
        exact hdiff0
      have h2 : (⟨e1' a - e1' b, ha_diff⟩ : W) = 0 := by
        have := congrArg Φ h1; rwa [Φ.apply_symm_apply, map_zero] at this
      have h3 : e1' a = e1' b := sub_eq_zero.mp (congrArg Subtype.val h2)
      exact (he1_inj.comp (LinearEquiv.injective _)) h3
    have hg1_img : g1 '' unitCube (affineDim K1) = K1 := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        have he1w : e1' w ∈ F1 := by
          rw [← he1_img]; exact ⟨fun m => w (hcast.symm m), fun m => hw _, rfl⟩
        have hmem : e1' w - x1 ∈ W := hF1W ▸ budget_difference_mem hx1 he1w
        have hT1g : T1 (g1 w) = e1' w := by
          change emb (Φ.symm (projW (e1' w)) - Φ.symm (projW x1)) + x1 = e1' w
          rw [← map_sub, ← map_sub]
          have hp : projW (e1' w - x1) = ⟨e1' w - x1, hmem⟩ :=
            Submodule.projectionOnto_apply_left hUcomp ⟨e1' w - x1, hmem⟩
          rw [hp]
          have : emb (Φ.symm ⟨e1' w - x1, hmem⟩) = e1' w - x1 := by
            change (Φ (Φ.symm ⟨e1' w - x1, hmem⟩) : E) = e1' w - x1; rw [Φ.apply_symm_apply]
          rw [this, sub_add_cancel]
        change T1 (g1 w) ∈ F1; rwa [hT1g]
      · intro hu
        have hT1u : T1 u ∈ F1 := hu
        rw [← he1_img] at hT1u
        obtain ⟨w, hw, hweq⟩ := hT1u
        refine ⟨fun m => w (hcast m), fun m => hw _, ?_⟩
        have heq : e1' (fun m => w (hcast m)) = e1 w := by
          dsimp only [e1', AffineMap.comp_apply]; congr 1; ext m; simp
        change S1 (e1' (fun m => w (hcast m))) = u
        rw [heq, hweq, hS1_T1]
    exact ⟨g1, hg1_inj, hg1_img⟩
  have hK2_box : IsParallelotope K2 := by
    obtain ⟨e2, he2_inj, he2_img⟩ := hF2box
    have hcast : Fin (affineDim K2) ≃ Fin (affineDim F2) := finCongr (hK2_dim.trans hF2dim.symm)
    let e2' : (Fin (affineDim K2) → ℝ) →ᵃ[ℝ] E :=
      e2.comp (LinearEquiv.funCongrLeft ℝ ℝ hcast.symm).toAffineMap
    obtain ⟨Ucomp, hUcomp⟩ := exists_isCompl W
    let projW : E →ₗ[ℝ] W := W.projectionOnto Ucomp hUcomp
    let S2 : E →ᵃ[ℝ] (Fin k → ℝ) :=
      (Φ.symm.toLinearMap.comp projW).toAffineMap - AffineMap.const ℝ E (Φ.symm (projW x2))
    have hS2_lin : ∀ v, S2.linear v = Φ.symm (projW v) := fun v => by simp [S2]
    have hS2_T2 : ∀ u, S2 (T2 u) = u := fun u => by
      change Φ.symm (projW (emb u + x2)) - Φ.symm (projW x2) = u
      rw [map_add, map_add, add_sub_cancel_right]
      have hp : projW (emb u) = Φ u := Submodule.projectionOnto_apply_left hUcomp (Φ u)
      rw [hp, Φ.symm_apply_apply]
    let g2 : (Fin (affineDim K2) → ℝ) →ᵃ[ℝ] (Fin k → ℝ) := S2.comp e2'
    have hg2_inj : Function.Injective g2 := by
      intro a b hab
      have ha_diff : e2' a - e2' b ∈ W := by
        have h0 : e2' 0 ∈ F2 := by
          rw [← he2_img]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, by
            dsimp only [e2', AffineMap.comp_apply]; congr 1⟩
        have h1 : ∀ u, e2' u - e2' 0 ∈ W := fun u => by
          have : e2' u - e2' 0 = e2'.linear u := by
            have := e2'.map_vadd 0 u; simp only [vadd_eq_add, add_zero] at this; rw [this, add_sub_cancel_right]
          rw [this, ← hF2W]
          have hlin : e2'.linear u = ∑ j, u j • (e2' (Pi.single j 1) - e2' 0) := by
            have hu : u = ∑ j, u j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
            conv_lhs => rw [hu]; rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul]; congr 1
            have := e2'.map_vadd 0 (Pi.single j (1 : ℝ)); simp only [vadd_eq_add, add_zero] at this
            rw [this, add_sub_cancel_right]
          rw [hlin]
          refine (vectorSpan ℝ F2).sum_mem fun j _ => (vectorSpan ℝ F2).smul_mem _ ?_
          have hj : e2' (Pi.single j 1) ∈ F2 := by
            rw [← he2_img]; refine ⟨fun m => Pi.single (M := fun _ => ℝ) j (1 : ℝ) (hcast.symm m), fun m => ?_, by
              dsimp only [e2', AffineMap.comp_apply]; congr 1⟩
            by_cases hm : hcast.symm m = j
            · dsimp only; rw [hm, Pi.single_eq_same]; norm_num
            · dsimp only; rw [Pi.single_eq_of_ne hm]; norm_num
          exact budget_difference_mem h0 hj
        have : e2' a - e2' b = (e2' a - e2' 0) - (e2' b - e2' 0) := by abel
        rw [this]; exact W.sub_mem (h1 a) (h1 b)
      have hdiff0 : S2.linear (e2' a - e2' b) = 0 := by
        have := S2.map_vadd (e2' b) (e2' a - e2' b)
        simp only [vadd_eq_add, sub_add_cancel] at this
        have hab' : S2 (e2' a) = S2 (e2' b) := hab
        rw [hab'] at this
        have hsub0 := congrArg (· - S2 (e2' b)) this.symm
        simpa using hsub0
      have hp : projW (e2' a - e2' b) = ⟨e2' a - e2' b, ha_diff⟩ :=
        Submodule.projectionOnto_apply_left hUcomp ⟨e2' a - e2' b, ha_diff⟩
      have h1 : Φ.symm ⟨e2' a - e2' b, ha_diff⟩ = 0 := by
        rw [hS2_lin, hp] at hdiff0
        exact hdiff0
      have h2 : (⟨e2' a - e2' b, ha_diff⟩ : W) = 0 := by
        have := congrArg Φ h1; rwa [Φ.apply_symm_apply, map_zero] at this
      have h3 : e2' a = e2' b := sub_eq_zero.mp (congrArg Subtype.val h2)
      exact (he2_inj.comp (LinearEquiv.injective _)) h3
    have hg2_img : g2 '' unitCube (affineDim K2) = K2 := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        have he2w : e2' w ∈ F2 := by
          rw [← he2_img]; exact ⟨fun m => w (hcast.symm m), fun m => hw _, rfl⟩
        have hmem : e2' w - x2 ∈ W := hF2W ▸ budget_difference_mem hx2 he2w
        have hT2g : T2 (g2 w) = e2' w := by
          change emb (Φ.symm (projW (e2' w)) - Φ.symm (projW x2)) + x2 = e2' w
          rw [← map_sub, ← map_sub]
          have hp : projW (e2' w - x2) = ⟨e2' w - x2, hmem⟩ :=
            Submodule.projectionOnto_apply_left hUcomp ⟨e2' w - x2, hmem⟩
          rw [hp]
          have : emb (Φ.symm ⟨e2' w - x2, hmem⟩) = e2' w - x2 := by
            change (Φ (Φ.symm ⟨e2' w - x2, hmem⟩) : E) = e2' w - x2; rw [Φ.apply_symm_apply]
          rw [this, sub_add_cancel]
        change T2 (g2 w) ∈ F2; rwa [hT2g]
      · intro hu
        have hT2u : T2 u ∈ F2 := hu
        rw [← he2_img] at hT2u
        obtain ⟨w, hw, hweq⟩ := hT2u
        refine ⟨fun m => w (hcast m), fun m => hw _, ?_⟩
        have heq : e2' (fun m => w (hcast m)) = e2 w := by
          dsimp only [e2', AffineMap.comp_apply]; congr 1; ext m; simp
        change S2 (e2' (fun m => w (hcast m))) = u
        rw [heq, hweq, hS2_T2]
    exact ⟨g2, hg2_inj, hg2_img⟩
  obtain ⟨U, hUcard, _, hUK1, hUK2⟩ := (theorem_1_10_proof (by omega)).2 K1 K2 hK1_box hK1_dim hK2_box hK2_dim
  let V : Finset E := U.image emb
  have hVcard : V.card ≤ 2 ^ k := Finset.card_image_le.trans hUcard.le
  have hV_W : ∀ v ∈ V, v ∈ W := by
    intro v hv; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact (Φ u).2
  have hV_ne : V.Nonempty := by
    have h1 : 0 < U.card := by rw [hUcard]; positivity
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
    exact ⟨emb u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  obtain ⟨v0, hv0⟩ := hV_ne
  have hV_illum1 : Illuminates F1 (V : Set E) := by
    intro z hz
    rw [← hT1_img, intrinsicFrontier_image_of_injOn T1 hT1_inj.injOn] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨d, hd, hdu⟩ := hUK1 u hu
    refine ⟨emb d, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, Finset.mem_coe.mp hd, rfl⟩), ?_⟩
    rw [← hT1_img]
    have hT1_lin : T1.linear d = emb d := by simp [T1]
    rw [← hT1_lin]
    exact illuminatesBy_image_of_injOn_forward T1 hT1_inj.injOn hdu
  have hV_illum2 : Illuminates F2 (V : Set E) := by
    intro z hz
    rw [← hT2_img, intrinsicFrontier_image_of_injOn T2 hT2_inj.injOn] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨d, hd, hdu⟩ := hUK2 u hu
    refine ⟨emb d, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, Finset.mem_coe.mp hd, rfl⟩), ?_⟩
    rw [← hT2_img]
    have hT2_lin : T2.linear d = emb d := by simp [T2]
    rw [← hT2_lin]
    exact illuminatesBy_image_of_injOn_forward T2 hT2_inj.injOn hdu
  have hrel : ∀ (F : Set E), IsPolytope F → vectorSpan ℝ F = W → Illuminates F (V : Set E) →
      BudgetRelative F V := fun F hFp hFW hFill x hx => by
    by_cases hi : x ∈ intrinsicInterior ℝ F
    · have hv0F : v0 ∈ vectorSpan ℝ F := hFW ▸ hV_W v0 hv0
      obtain ⟨δ, hδ, hs⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hi hv0F
      have hr := half_pos hδ
      exact ⟨v0, hv0, hv0F, δ / 2, hr, hs _ (by rw [abs_of_pos hr]; exact half_lt_self hδ)⟩
    · have hf : x ∈ intrinsicFrontier ℝ F := by rw [intrinsicFrontier_eq_sdiff hFp.isClosed]; exact ⟨hx, hi⟩
      obtain ⟨v, hv, hvx⟩ := hFill x hf
      exact ⟨v, Finset.mem_coe.mp hv, hFW ▸ hV_W v (Finset.mem_coe.mp hv), hvx⟩
  exact ⟨V, hVcard, hrel F1 hF1p hF1W hV_illum1, hrel F2 hF2p hF2W hV_illum2⟩


private theorem budget_relative_half_cost {K A : Set E} (hK : IsPolytope K)
    (hA : IsExposedFace K A) (hlt : affineDim A < affineDim K)
    (ih : ∀ D : Set E, IsExposedFace K D → affineDim D < affineDim K →
      2 ≤ affineDim D → ¬ IsParallelotope D → BudgetBound D) :
    ∃ V : Finset E, 2 * V.card ≤ 2 * 2 ^ affineDim A + triangularTwoFaceCount A ∧
      BudgetRelative A V := by
  have hp := IsExposedFace.isPolytope hK hA
  by_cases hc : 2 ≤ affineDim A → illuminationNumber A ≤ 2 ^ affineDim A
  · obtain ⟨V, hv, hV⟩ := budget_relative_cover hp hA.2.1 hc
    exact ⟨V, by omega, hV⟩
  push_neg at hc
  obtain ⟨hd, hlarge⟩ := hc
  have hn : ¬ IsParallelotope A := by
    intro hb
    exact hlarge.not_ge (illuminationNumber_of_isParallelotope hb).le
  have hi := ((budget_nat_iff A).mp (ih A hA hlt hd hn)).1
  have he : (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2) * 4 := by
    calc
      (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2 + 2) := by
        rw [Nat.sub_add_cancel hd]
      _ = _ := by rw [pow_add]; norm_num
  have hbody := hp.isConvexBody hA.2.1
  obtain ⟨U, hu, hU⟩ :=
    exists_finset_illuminates_of_illuminationNumber hbody (by omega)
  obtain ⟨V, hv, hV⟩ := budget_relative_of_illuminates hp hU
    (show 1 ≤ illuminationNumber A by omega) hu.le
  exact ⟨V, by omega, hV⟩

private theorem budget_range_bounds {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    ∀ z ∈ K, 0 ≤ t z ∧ t z ≤ 1 := by
  intro z hz
  have hm : t z ∈ t '' K := ⟨z, hz, rfl⟩
  rw [ht] at hm
  exact hm

private theorem budget_sparse_common_height {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hne : (budgetSparseSet K t).Nonempty) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧
      (∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m) ∧
      ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨F, hF⟩ := hx.1
  have hxv := IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv hx0 hx1
  refine ⟨t x, hx0, hx1, ?_, hlevels⟩
  intro y hy
  obtain ⟨G, hG⟩ := hy.1
  have hyv := IsExposedFace.isVertex_of_isVertex hG.1.1 hG.2.2.1
  refine ⟨hyv, ?_⟩
  rcases hlevels y hyv with h | h | h
  · exact (hG.2.2.2.1.ne' h).elim
  · exact h
  · exact (hG.2.2.2.2.1.ne h).elim

private def BudgetRay (K : Set E) (t f : E →ᵃ[ℝ] ℝ) : Prop :=
  IsFacet K {z ∈ K | f z = 0} ∧
  (∀ z ∈ K, 0 ≤ f z) ∧
  (∀ z ∈ K, t z = 1 → f z = 0)

private theorem budget_ray_vertex {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    {f : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) :
    ∃ y, IsVertex K y ∧ f y = 0 ∧ t y < 1 := by
  let F := {z ∈ K | f z = 0}
  let C := {z ∈ K | t z = 1}
  have hFe : IsExposedFace K F := ⟨hf.1.1, hf.1.2.1, hf.1.2.2.2.1⟩
  have hp := IsExposedFace.isPolytope hK hFe
  have hFd : affineDim F + 1 = affineDim K := hf.1.2.2.2.2
  change affineDim K = affineDim C + 2 at hdim
  by_contra hn
  have hall : ∀ z, IsVertex F z → t z ∈ Set.Ici (1 : ℝ) := by
    intro z hz
    change 1 ≤ t z
    by_contra! hlt
    exact hn ⟨z, IsExposedFace.isVertex_of_isVertex hFe hz, hz.1.2, hlt⟩
  have hsub : F ⊆ C := by
    intro z hz
    have hle : 1 ≤ t z := budget_vertex_range hp t (convex_Ici _) hall z hz
    exact ⟨hz.1, le_antisymm (budget_range_bounds ht z hz.1).2 hle⟩
  have hle : affineDim F ≤ affineDim C :=
    Submodule.finrank_mono (budget_span_subset hsub)
  omega

private theorem budget_restrict_face {K A F : Set E}
    (hF : IsExposedFace K F) (hAK : A ⊆ K) (hFA : F ⊆ A) :
    IsExposedFace A F := by
  obtain ⟨p, hp, hFp⟩ := hF.2.2
  refine ⟨hFA, hF.2.1, p, fun z hz => hp z (hAK hz), ?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨hFA hz, ?_⟩
    rw [hFp] at hz
    exact hz.2
  · intro hz
    rw [hFp]
    exact ⟨hAK hz.1, hz.2⟩

/-- The two bounding rays of a two-dimensional quotient have nonnegative
slacks whose sum is the depth from the opposite face. -/
private theorem budget_interval_frame {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2) :
    ∃ f g : E →ᵃ[ℝ] ℝ, BudgetRay K t f ∧ BudgetRay K t g ∧
      ∀ z ∈ K, f z + g z = 1 - t z := by
  classical
  let C := {z ∈ K | t z = 1}
  obtain ⟨hCe, hCn⟩ := budget_opposite_face t ht
  obtain ⟨F, hF, hCF⟩ := budget_facet_containing hK hCe hCn
  obtain ⟨p, hp, hFp⟩ := hF.2.2.2.1
  have hpC : ∀ z ∈ K, t z = 1 → p z = 0 := by
    intro z hz he
    have hm := hCF (show z ∈ C from ⟨hz, he⟩)
    rw [hFp] at hm
    exact hm.2
  have hpRay : BudgetRay K t p := by
    refine ⟨?_, hp, hpC⟩
    rwa [← hFp]
  obtain ⟨a, ha, hpa, hta⟩ := budget_ray_vertex hK t ht hdim hpRay
  have hex : ∃ z, IsVertex K z ∧ 0 < p z := by
    by_contra! hn
    have hall : ∀ z ∈ K, p z ∈ Set.Iic (0 : ℝ) :=
      budget_vertex_range hK p (convex_Iic _) hn
    apply hF.2.2.1
    apply Set.Subset.antisymm hF.1
    intro z hz
    rw [hFp]
    exact ⟨hz, le_antisymm (hall z hz) (hp z hz)⟩
  obtain ⟨b, hb, hpb⟩ := hex
  let S := {z | IsVertex K z ∧ t z < 1}
  have hs : S.Finite := (budget_finite_vertices hK).subset (fun _ h => h.1)
  have htb : t b < 1 := by
    refine lt_of_le_of_ne (budget_range_bounds ht b hb.1).2 ?_
    exact fun he => hpb.ne' (hpC b hb.1 he)
  have hbS : b ∈ S := ⟨hb, htb⟩
  have hb' : b ∈ hs.toFinset := hs.mem_toFinset.mpr hbS
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image hs.toFinset
    (fun z => p z / (1 - t z)) ⟨b, hb'⟩
  have huS : u ∈ S := hs.mem_toFinset.mp hu
  let M := p u / (1 - t u)
  have hM : 0 < M :=
    (div_pos hpb (sub_pos.mpr htb)).trans_le (hmax b hb')
  let f : E →ᵃ[ℝ] ℝ := M⁻¹ • p
  let g : E →ᵃ[ℝ] ℝ := budgetReverse t - f
  have hf : ∀ z, f z = M⁻¹ * p z := fun _ => rfl
  have hg : ∀ z, g z = 1 - t z - f z := fun _ => rfl
  have hf0 : ∀ z, f z = 0 ↔ p z = 0 := by
    intro z
    simp only [hf, mul_eq_zero, inv_eq_zero, hM.ne', false_or]
  have hfC : ∀ z ∈ K, t z = 1 → f z = 0 :=
    fun z hz he => (hf0 z).mpr (hpC z hz he)
  have hgC : ∀ z ∈ K, t z = 1 → g z = 0 := by
    intro z hz he
    rw [hg, hfC z hz he, he]
    ring
  have hfn : ∀ z ∈ K, 0 ≤ f z := by
    intro z hz
    rw [hf]
    exact mul_nonneg (inv_pos.mpr hM).le (hp z hz)
  have hgn : ∀ z ∈ K, 0 ≤ g z := by
    apply budget_vertex_range hK g (convex_Ici (0 : ℝ))
    intro z hz
    change 0 ≤ g z
    rcases (budget_range_bounds ht z hz.1).2.eq_or_lt with he | he
    · rw [hgC z hz.1 he]
    · have hzS : z ∈ S := ⟨hz, he⟩
      have hle : p z / (1 - t z) ≤ M :=
        hmax z (hs.mem_toFinset.mpr hzS)
      have hle' := (div_le_iff₀ (sub_pos.mpr he)).mp hle
      rw [hg, hf]
      apply sub_nonneg.mpr
      calc
        M⁻¹ * p z ≤ M⁻¹ * (M * (1 - t z)) :=
          mul_le_mul_of_nonneg_left hle' (inv_pos.mpr hM).le
        _ = 1 - t z := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  have hgu : g u = 0 := by
    have he : M * (1 - t u) = p u :=
      div_mul_cancel₀ _ (sub_pos.mpr huS.2).ne'
    rw [hg, hf, ← he, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul, sub_self]
  have hga : 0 < g a := by
    rw [hg, (hf0 a).mpr hpa, sub_zero]
    exact sub_pos.mpr hta
  let G := {z ∈ K | g z = 0}
  have hCG : C ⊆ G := fun z hz => ⟨hz.1, hgC z hz.1 hz.2⟩
  have hGe : IsExposedFace K G :=
    ⟨fun _ hz => hz.1, ⟨u, huS.1.1, hgu⟩, g, hgn, rfl⟩
  have hGn : G ≠ K := by
    intro he
    have hm : a ∈ G := by rw [he]; exact ha.1
    exact hga.ne' hm.2
  have hCnG : C ≠ G := by
    intro he
    have hm : u ∈ C := by rw [he]; exact ⟨huS.1.1, hgu⟩
    exact huS.2.ne hm.2
  have hlt : affineDim C < affineDim G :=
    budget_face_dim_lt (budget_restrict_face hCe hGe.1 hCG) hCnG
  have hlt' := budget_face_dim_lt hGe hGn
  change affineDim K = affineDim C + 2 at hdim
  have hG : IsFacet K G :=
    ⟨hGe.1, hGe.2.1, hGn, hGe.2.2, by omega⟩
  have hF' : F = {z ∈ K | f z = 0} := by
    rw [hFp]
    ext z
    simp only [Set.mem_setOf_eq, hf0]
  refine ⟨f, g, ⟨?_, hfn, hfC⟩, ⟨hG, hgn, hgC⟩, ?_⟩
  · rwa [← hF']
  · intro z _
    rw [hg]
    ring

private theorem budget_span_ray_formula {K : Set E}
    (t : E →ᵃ[ℝ] ℝ)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    {f : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f)
    {a c : E} (ha : a ∈ K) (hfa : f a = 0) (hta : t a < 1)
    (hc : c ∈ K) (htc : t c = 1)
    (p : E →ᵃ[ℝ] ℝ)
    (hpW : ∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0) :
    ∃ α β : ℝ, ∀ z ∈ K,
      p z = p c + α * f z + β * (1 - t z) := by
  let F := {z ∈ K | f z = 0}
  let C := {z ∈ K | t z = 1}
  have hCF : C ⊆ F := fun z hz => ⟨hz.1, hf.2.2 z hz.1 hz.2⟩
  have hFK : F ⊆ K := fun _ hz => hz.1
  have hFd : affineDim F + 1 = affineDim K := hf.1.2.2.2.2
  change affineDim K = affineDim C + 2 at hdim
  have htc0 := affineMap_linear_eq_zero_of_const_on
    (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  have htne : ∃ v ∈ vectorSpan ℝ F, t.linear v ≠ 0 := by
    refine ⟨a - c, budget_difference_mem (hCF ⟨hc, htc⟩)
      (show a ∈ F from ⟨ha, hfa⟩), ?_⟩
    rw [budget_height_difference, htc]
    exact sub_ne_zero.mpr hta.ne
  obtain ⟨r, hr⟩ := linear_eq_smul_of_codim_one
    (K := F) (W := vectorSpan ℝ C) (budget_span_subset hCF)
    (show affineDim C + 1 = affineDim F by omega) htc0 hpW htne
  let l := p.linear - r • t.linear
  have hl : ∀ v ∈ vectorSpan ℝ F, l v = 0 := by
    intro v hv
    change p.linear v - r * t.linear v = 0
    rw [hr v hv, sub_self]
  have hf0 := affineMap_linear_eq_zero_of_const_on
    (F := F) (φ := f) (c := 0) (fun _ h => h.2)
  have hfne : ∃ v ∈ vectorSpan ℝ K, f.linear v ≠ 0 := by
    by_contra! hn
    apply hf.1.2.2.1
    apply Set.Subset.antisymm hFK
    intro z hz
    have he := hn _ (budget_difference_mem ha hz)
    rw [budget_height_difference, hfa, sub_zero] at he
    exact ⟨hz, he⟩
  obtain ⟨α, hα⟩ := linear_eq_smul_of_codim_one
    (K := K) (W := vectorSpan ℝ F) (budget_span_subset hFK)
    hFd hf0 hl hfne
  refine ⟨α, -r, ?_⟩
  intro z hz
  have he := hα _ (budget_difference_mem hc hz)
  change p.linear (z - c) - r * t.linear (z - c) =
    α * f.linear (z - c) at he
  rw [budget_height_difference, budget_height_difference,
    budget_height_difference, htc, hf.2.2 c hc htc] at he
  linarith

/-- A direction between the two normalized rays has prescribed slopes
on every functional that descends to the quotient. -/
private theorem budget_interval_direction {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    {c : E} (hc : c ∈ K) (htc : t c = 1) (w : ℝ) :
    ∃ d ∈ vectorSpan ℝ K, ∀ p : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ p z) →
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0) →
      ∃ α β : ℝ,
        (∀ z ∈ K, p z = p c + f z * α + g z * β) ∧
        p.linear d = w * α + (1 - w) * β ∧
        0 ≤ p c + (1 - m) * α ∧ 0 ≤ p c + (1 - m) * β := by
  obtain ⟨a, ha, hfa, hta⟩ := budget_ray_vertex hK t ht hdim hf
  obtain ⟨b, hb, hgb, htb⟩ := budget_ray_vertex hK t ht hdim hg
  have hga : g a = 1 - t a := by linarith [hsum a ha.1]
  have hfb : f b = 1 - t b := by linarith [hsum b hb.1]
  let u := (1 - t b)⁻¹ • (b - c)
  let v := (1 - t a)⁻¹ • (a - c)
  have hu : u ∈ vectorSpan ℝ K :=
    (vectorSpan ℝ K).smul_mem _ (budget_difference_mem hc hb.1)
  have hv : v ∈ vectorSpan ℝ K :=
    (vectorSpan ℝ K).smul_mem _ (budget_difference_mem hc ha.1)
  refine ⟨w • u + (1 - w) • v,
    (vectorSpan ℝ K).add_mem ((vectorSpan ℝ K).smul_mem _ hu)
      ((vectorSpan ℝ K).smul_mem _ hv), ?_⟩
  intro p hnn hpW
  obtain ⟨r, s, hrs⟩ :=
    budget_span_ray_formula t hdim hf ha.1 hfa hta hc htc p hpW
  let α := r + s
  let β := s
  have he : ∀ z ∈ K, p z = p c + f z * α + g z * β := by
    intro z hz
    rw [hrs z hz, ← hsum z hz]
    dsimp only [α, β]
    ring
  have hpa : p a - p c = (1 - t a) * β := by
    rw [he a ha.1, hfa, hga]
    ring
  have hpb : p b - p c = (1 - t b) * α := by
    rw [he b hb.1, hgb, hfb]
    ring
  have hpu : p.linear u = α := by
    dsimp only [u]
    rw [map_smul, smul_eq_mul, budget_height_difference, hpb,
      ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr htb).ne', one_mul]
  have hpv : p.linear v = β := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul, budget_height_difference, hpa,
      ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hta).ne', one_mul]
  have hnonneg : ∀ z, IsVertex K z → t z < 1 → ∀ q : ℝ,
      p z - p c = (1 - t z) * q → 0 ≤ p c + (1 - m) * q := by
    intro z hz htz q heq
    have hle : t z ≤ m := by
      rcases hlevels z hz with h | h | h <;> linarith
    rcases le_total 0 q with hq | hq
    · exact add_nonneg (hnn c hc) (mul_nonneg (sub_nonneg.mpr hm1.le) hq)
    · have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hq
      linarith [hnn z hz.1]
  refine ⟨α, β, he, ?_, hnonneg b hb htb α hpb, hnonneg a ha hta β hpa⟩
  rw [map_add, map_smul, hpu, map_smul, hpv, smul_eq_mul, smul_eq_mul]

private theorem budget_interval_slope {a b c u v w m A : ℝ}
    (hm : 0 < m) (hw : 0 < w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1 - m)
    (hact : c + u * a + v * b = 0)
    (hb : 0 ≤ c + (1 - m) * b)
    (hab : b < a)
    (htest : u = 0 → A < m * w ∧ 0 ≤ c + A * a + (1 - A) * b) :
    0 < w * a + (1 - w) * b := by
  have hu0 : u = 0 := by
    by_contra hn
    have hpos := mul_pos (lt_of_le_of_ne hu (Ne.symm hn)) (sub_pos.mpr hab)
    rw [← huv] at hb
    linarith
  obtain ⟨hA, hbase⟩ := htest hu0
  have hmul := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hab)
  have hv' : v = 1 - m := by linarith
  rw [hu0, hv'] at hact
  have hpos : 0 < m * (w * a + (1 - w) * b) := by linarith
  exact pos_of_mul_pos_right hpos hm.le

private def budgetRayRest (K : Set E) (t f : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ budgetSparseSet K t | f x = 0 ∧ ∀ z ∈ K, t z = 0 → 0 < f z}

private def budgetRayTriangles (K : Set E) (t f : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  {F ∈ budgetInternal K t | ∀ z ∈ F, f z = 0}

private theorem budget_ray_rest_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    {f : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hmid : ∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    ∃ V : Finset E,
      2 * V.card ≤ 2 * 2 ^ affineDim {z ∈ K | t z = 1} +
        (budgetRayTriangles K t f).ncard ∧
      ∀ z ∈ budgetRayRest K t f, ∃ v ∈ V, IlluminatesBy K v z := by
  classical
  by_cases hne : (budgetRayRest K t f).Nonempty
  · obtain ⟨x, hx⟩ := hne
    let F := {z ∈ K | f z = 0}
    let A := {z ∈ F | t z = m}
    have hFe : IsExposedFace K F :=
      ⟨hf.1.1, hf.1.2.1, hf.1.2.2.2.1⟩
    have hFp := IsExposedFace.isPolytope hK hFe
    have hFd : affineDim F + 1 = affineDim K := hf.1.2.2.2.2
    have hmin : ∀ z ∈ F, m ≤ t z := by
      apply budget_vertex_range hFp t (convex_Ici m)
      intro z hz
      change m ≤ t z
      have hzv := IsExposedFace.isVertex_of_isVertex hFe hz
      rcases hlevels z hzv with he | he | he
      · exact ((hx.2.2 z hzv.1 he).ne' hz.1.2).elim
      · exact he.ge
      · linarith
    have hsub : budgetRayRest K t f ⊆ A := by
      intro z hz
      obtain ⟨hzv, htz⟩ := hmid z hz.1
      exact ⟨⟨hzv.1, hz.2.1⟩, htz⟩
    let q := t - AffineMap.const ℝ E m
    have hAe : IsExposedFace F A := by
      refine ⟨fun _ hz => hz.1, ⟨x, hsub hx⟩, q, ?_, ?_⟩
      · intro z hz
        exact sub_nonneg.mpr (hmin z hz)
      · ext z
        change (z ∈ F ∧ t z = m) ↔ (z ∈ F ∧ t z - m = 0)
        rw [sub_eq_zero]
    have hAK := IsExposedFace.trans hK hFe hAe
    have hAn : A ≠ F := by
      obtain ⟨c, hc, htc⟩ := (budget_opposite_face t ht).1.2.1
      intro he
      have hcA : c ∈ A := by
        rw [he]
        exact ⟨hc, hf.2.2 c hc htc⟩
      exact hm1.ne (hcA.2.symm.trans htc)
    have hAd := budget_face_dim_lt hAe hAn
    obtain ⟨s, hs, hFs⟩ := budget_normalize_facet hK hf.1
    have hfront : A ⊆ intrinsicFrontier ℝ K := by
      have hfrontF : F ⊆ intrinsicFrontier ℝ K := by
        change {z ∈ K | f z = 0} ⊆ _
        rw [hFs]
        exact (budget_end_frontiers hK s hs).1
      exact hAe.1.trans hfrontF
    obtain ⟨V, hv, hV⟩ :=
      budget_general_face_cover hK (by omega) hAK hfront (by omega) ih
    have hpow : (2 : ℕ) ^ affineDim A ≤ 2 ^ affineDim {z ∈ K | t z = 1} :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hfin : (budgetRayTriangles K t f).Finite :=
      (budget_external_finite hK t).subset (fun _ h => h.1.1)
    have htri : budgetTriangles A ⊆ budgetRayTriangles K t f := by
      intro G hG
      have htwo : IsTwoFace K G :=
        ⟨IsExposedFace.trans hK hAK hG.1.1, hG.1.2⟩
      have htm : ∀ z ∈ G, t z = m :=
        fun _ hz => (hG.1.1.1 hz).2
      obtain ⟨z, hz⟩ := hG.1.1.2.1
      have htz := htm z hz
      refine ⟨⟨budget_external_of_middle t htwo hG.2 hz
        (by linarith) (by linarith), ?_⟩, ?_⟩
      · intro y hy
        rw [htm y hy]
        exact ⟨hm, hm1⟩
      · intro y hy
        exact (hG.1.1.1 hy).1.2
    have hcount : triangularTwoFaceCount A ≤ (budgetRayTriangles K t f).ncard :=
      Set.ncard_le_ncard htri hfin
    exact ⟨V, by omega, fun z hz => hV z (hmid z hz.1).1 (hsub hz)⟩
  · refine ⟨∅, by simp, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

private theorem budget_ray_triangle_sum {K : Set E} (hK : IsPolytope K)
    (t f g : E →ᵃ[ℝ] ℝ)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z) :
    (budgetRayTriangles K t f).ncard + (budgetRayTriangles K t g).ncard ≤
      (budgetInternal K t).ncard := by
  have hfin : (budgetInternal K t).Finite :=
    (budget_external_finite hK t).subset (fun _ h => h.1)
  have hf : budgetRayTriangles K t f ⊆ budgetInternal K t := fun _ h => h.1
  have hg : budgetRayTriangles K t g ⊆ budgetInternal K t := fun _ h => h.1
  have hdis : Disjoint (budgetRayTriangles K t f) (budgetRayTriangles K t g) := by
    apply Set.disjoint_left.mpr
    intro F hF hG
    obtain ⟨z, hz⟩ := hF.1.1.1.1.1.2.1
    have hzK : z ∈ K := hF.1.1.1.1.1.1 hz
    have hlt := (hF.1.2 z hz).2
    linarith [hsum z hzK, hF.2 z hz, hG.2 z hz]
  rw [← Set.ncard_union_eq hdis (hfin.subset hf) (hfin.subset hg)]
  exact Set.ncard_le_ncard (Set.union_subset hf hg) hfin

private def BudgetRayServed (K : Set E) (t f : E →ᵃ[ℝ] ℝ)
    (V : Finset E) (m w : ℝ) : Prop :=
  ∀ x ∈ budgetSparseSet K t, f x = 0 →
    (∃ z ∈ K, t z = 0 ∧ f z < m * w) ∨ (∃ v ∈ V, IlluminatesBy K v x)

private theorem budget_ray_served_of_cover {K : Set E}
    {t f : E →ᵃ[ℝ] ℝ} {V : Finset E} {m w : ℝ}
    (hm : 0 < m) (hw : 0 < w)
    (hV : ∀ z ∈ budgetRayRest K t f, ∃ v ∈ V, IlluminatesBy K v z) :
    BudgetRayServed K t f V m w := by
  intro x hx hfx
  by_cases h : ∃ z ∈ K, t z = 0 ∧ f z < m * w
  · exact Or.inl h
  right
  apply hV x
  refine ⟨hx, hfx, ?_⟩
  intro z hz htz
  have hle : m * w ≤ f z := by
    by_contra! hn
    exact h ⟨z, hz, htz, hn⟩
  exact (mul_pos hm hw).trans_le hle

private theorem budget_interval_lift {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hmid : ∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    {w : ℝ} (hw : 0 < w) (hw1 : w < 1)
    (V : Finset E) (hfV : BudgetRayServed K t f V m w)
    (hgV : BudgetRayServed K t g V m (1 - w))
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    ∃ W : Finset E,
      2 * W.card ≤ 2 * 2 ^ affineDim {z ∈ K | t z = 1} +
        triangularTwoFaceCount {z ∈ K | t z = 1} ∧
      (∀ z, IsVertex K z → t z = 1 → ∃ v ∈ W, IlluminatesBy K v z) ∧
      ∀ z ∈ budgetSparseSet K t,
        (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ v ∈ W, IlluminatesBy K v z) := by
  classical
  let C := {z ∈ K | t z = 1}
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  change affineDim K = affineDim C + 2 at hdim
  obtain ⟨c, hc, htc⟩ := hCe.2.1
  obtain ⟨d, hdK, hdform⟩ :=
    budget_interval_direction hK t ht hdim hf hg hsum hm hm1 hlevels hc htc w
  let S := C ∪ {x ∈ budgetSparseSet K t | ¬ ∃ v ∈ V, IlluminatesBy K v x}
  have hSK : S ⊆ K := by
    rintro x (h | h)
    · exact h.1
    · exact (hmid x h.1).1.1
  have hmin : ∀ x ∈ S, ∃ u ∈ C, ∀ p : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ p z) → p x = 0 → ∀ z ∈ C, p u ≤ p z := by
    rintro x (hx | hx)
    · refine ⟨x, hx, ?_⟩
      intro p hnn he z hz
      rw [he]
      exact hnn z hz.1
    · exact budget_sparse_opposite_minimum hK h3 t ht hB hx.1
  have hin : ∀ x ∈ S, BudgetQuotientInward K (vectorSpan ℝ C) x d := by
    intro x hx
    refine ⟨hdK, ?_⟩
    intro p hnn hpx hpos hpW
    obtain ⟨a, b, he, hpd, ha, hb⟩ := hdform p hnn hpW
    rw [hpd]
    have hpc := hnn c hc
    have hnonzero : ¬ (p c = 0 ∧ a = 0 ∧ b = 0) := by
      rintro ⟨hc0, ha0, hb0⟩
      obtain ⟨z, hz, hpz⟩ := hpos
      rw [he z hz, hc0, ha0, hb0] at hpz
      simp at hpz
    rcases hx with hx | hx
    · have hpc0 : p c = 0 := by
        have h := hpW _ (budget_difference_mem (F := C)
          (show c ∈ C from ⟨hc, htc⟩) hx)
        rw [budget_height_difference, hpx] at h
        linarith
      have ha0 : 0 ≤ a := by
        by_contra! hn
        have := mul_neg_of_pos_of_neg (sub_pos.mpr hm1) hn
        linarith
      have hb0 : 0 ≤ b := by
        by_contra! hn
        have := mul_neg_of_pos_of_neg (sub_pos.mpr hm1) hn
        linarith
      have hw' := sub_pos.mpr hw1
      rcases ha0.eq_or_lt with he' | hpos'
      · have hb' : 0 < b := lt_of_le_of_ne hb0 (by
          intro h
          exact hnonzero ⟨hpc0, he'.symm, h.symm⟩)
        rw [← he', mul_zero, zero_add]
        exact mul_pos hw' hb'
      · exact add_pos_of_pos_of_nonneg (mul_pos hw hpos') (mul_nonneg hw'.le hb0)
    · obtain ⟨hxS, hxV⟩ := hx
      obtain ⟨hxv, htx⟩ := hmid x hxS
      have hfx := hf.2.1 x hxv.1
      have hgx := hg.2.1 x hxv.1
      have hxsum := hsum x hxv.1
      rw [htx] at hxsum
      have hact := (he x hxv.1).symm.trans hpx
      rcases lt_trichotomy b a with hba | hba | hab
      · have hex : f x = 0 → ∃ A : ℝ, A < m * w ∧
            0 ≤ p c + A * a + (1 - A) * b := by
          intro hzero
          obtain ⟨z, hz, htz, hzlt⟩ := (hfV x hxS hzero).resolve_right hxV
          have hgz : g z = 1 - f z := by linarith [hsum z hz]
          refine ⟨f z, hzlt, ?_⟩
          have h := hnn z hz
          rwa [he z hz, hgz] at h
        by_cases hx0 : f x = 0
        · obtain ⟨A, hA⟩ := hex hx0
          exact budget_interval_slope hm hw hfx hgx hxsum hact hb hba
            (fun _ => hA)
        · exact budget_interval_slope (A := 0) hm hw hfx hgx hxsum hact hb hba
            (fun h => (hx0 h).elim)
      · have hact' : p c + (1 - m) * a = 0 := by
          rw [← hxsum, add_mul]
          rw [hba] at hact
          linarith
        have hbase : ∃ z ∈ K, t z = 0 := hB.2.1
        obtain ⟨z, hz, htz⟩ := hbase
        have hle := hnn z hz
        rw [he z hz, hba] at hle
        have hzsum := hsum z hz
        rw [htz, sub_zero] at hzsum
        have hle' : 0 ≤ p c + a := by
          have he' : f z * a + g z * a = a := by
            rw [← add_mul, hzsum, one_mul]
          linarith
        have hma : 0 ≤ m * a := by linarith
        have ha0 : 0 ≤ a := by
          by_contra! hn
          exact (mul_neg_of_pos_of_neg hm hn).not_ge hma
        have ha' : 0 < a := by
          refine lt_of_le_of_ne ha0 ?_
          intro hn
          have hc0 : p c = 0 := by rw [← hn] at hact'; linarith
          exact hnonzero ⟨hc0, hn.symm, hba.trans hn.symm⟩
        rw [hba]
        linarith
      · have hex : g x = 0 → ∃ A : ℝ, A < m * (1 - w) ∧
            0 ≤ p c + A * b + (1 - A) * a := by
          intro hzero
          obtain ⟨z, hz, htz, hzlt⟩ := (hgV x hxS hzero).resolve_right hxV
          have hfz : f z = 1 - g z := by linarith [hsum z hz]
          refine ⟨g z, hzlt, ?_⟩
          have h := hnn z hz
          rw [he z hz, hfz] at h
          linarith
        have hact' : p c + g x * b + f x * a = 0 := by linarith
        have hxsum' : g x + f x = 1 - m := by linarith
        have hpos' : 0 < (1 - w) * b + (1 - (1 - w)) * a := by
          by_cases hx0 : g x = 0
          · obtain ⟨A, hA⟩ := hex hx0
            exact budget_interval_slope hm (sub_pos.mpr hw1) hgx hfx
              hxsum' hact' ha hab (fun _ => hA)
          · exact budget_interval_slope (A := 0) hm (sub_pos.mpr hw1)
              hgx hfx hxsum' hact' ha hab (fun h => (hx0 h).elim)
        linarith
  obtain ⟨U, hu, hU⟩ := budget_relative_half_cost hK hCe (by omega) ih
  have hD : ∀ x ∈ S, ∃ w ∈ ({d} : Finset E),
      BudgetQuotientInward K (vectorSpan ℝ C) x w :=
    fun x hx => ⟨d, by simp, hin x hx⟩
  obtain ⟨W, hwcard, hW⟩ :=
    budget_lift_cover hK (by omega) hCe.1 hSK U {d} hU hD hmin
  simp only [Finset.card_singleton, mul_one] at hwcard
  change ∃ W : Finset E,
      2 * W.card ≤ 2 * 2 ^ affineDim C + triangularTwoFaceCount C ∧
      (∀ z, IsVertex K z → t z = 1 → ∃ v ∈ W, IlluminatesBy K v z) ∧
      ∀ z ∈ budgetSparseSet K t,
        (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ v ∈ W, IlluminatesBy K v z)
  refine ⟨W, by omega, fun z hz he => hW z (Or.inl ⟨hz.1, he⟩), ?_⟩
  intro z hz
  by_cases h : ∃ v ∈ V, IlluminatesBy K v z
  · exact Or.inl h
  · exact Or.inr (hW z (Or.inr ⟨hz, h⟩))

private theorem budget_interval_combine {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (V W : Finset E)
    (hw : 2 * W.card ≤ 2 * 2 ^ affineDim {z ∈ K | t z = 1} +
      triangularTwoFaceCount {z ∈ K | t z = 1})
    (hW : ∀ z, IsVertex K z → t z = 1 → ∃ v ∈ W, IlluminatesBy K v z)
    (hV : ∀ z ∈ budgetSparseSet K t,
      (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ v ∈ W, IlluminatesBy K v z))
    (hcost : 4 * illuminationNumber {z ∈ K | t z = 0} + 2 * V.card <
      8 * 2 ^ affineDim {z ∈ K | t z = 1} +
        2 * triangularTwoFaceCount {z ∈ K | t z = 0} +
        (budgetInternal K t).ncard) :
    BudgetBound K := by
  have hi := budget_transfer_cost hK hd h3 t ht hB W hW
  have hi' := budget_transfer_with_partial_cover hK hd h3 t ht hB W V hW hV
  have hcount := budget_external_count hK t ht hB
  have hweight := budget_weight_count_internal hK hd h3 t ht hB
  have he : affineDim K - 2 = affineDim {z ∈ K | t z = 1} := by omega
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by
    rw [he]
    omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩

private def BudgetRayFavored (K : Set E) (t f : E →ᵃ[ℝ] ℝ) (m : ℝ) : Prop :=
  (∀ x ∈ budgetSparseSet K t, f x ≠ 0) ∨
    ∃ z ∈ K, t z = 0 ∧ f z < m

private theorem budget_interval_one_ray {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hmid : ∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    (hfav : BudgetRayFavored K t f m)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  obtain ⟨V, hv, hV⟩ :=
    budget_ray_rest_cover hK hd t ht hdim hg hm hm1 hmid hlevels ih
  have hwex : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ BudgetRayServed K t f V m w := by
    rcases hfav with hnone | ⟨z, hz, htz, hfz⟩
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro x hx he
      exact (hnone x hx he).elim
    · have hlt : f z / m < 1 := by
        rw [div_lt_iff₀ hm, one_mul]
        exact hfz
      have hn := div_nonneg (hf.2.1 z hz) hm.le
      obtain ⟨w, hlow, hhigh⟩ := exists_between hlt
      refine ⟨w, hn.trans_lt hlow, hhigh, ?_⟩
      intro x hx he
      left
      refine ⟨z, hz, htz, ?_⟩
      rw [mul_comm]
      exact (div_lt_iff₀ hm).mp hlow
  obtain ⟨w, hw, hw1, hfV⟩ := hwex
  have hgV := budget_ray_served_of_cover hm (sub_pos.mpr hw1) hV
  obtain ⟨W, hwcard, hW, hcover⟩ := budget_interval_lift hK hd h3 t ht hB hdim
    hf hg hsum hm hm1 hmid hlevels hw hw1 V hfV hgV ih
  apply budget_interval_combine hK hd h3 t ht hB hdim V W hwcard hW hcover
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  change affineDim K = affineDim C + 2 at hdim
  have hi := ((budget_nat_iff B).mp (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hp : (2 : ℕ) ^ affineDim C = 2 ^ (affineDim B - 2) * 2 := by
    have he : affineDim C = affineDim B - 2 + 1 := by omega
    rw [he, pow_succ]
  have hcount := budget_ray_triangle_sum hK t f g hsum
  change 2 * V.card ≤ 2 * 2 ^ affineDim C + (budgetRayTriangles K t g).ncard at hv
  change 4 * illuminationNumber B + 2 * V.card <
    8 * 2 ^ affineDim C + 2 * triangularTwoFaceCount B +
      (budgetInternal K t).ncard
  omega

private theorem budget_triangle_extra_vertex {F : Set E}
    (hF : IsTriangle F) (x y : E) :
    ∃ z, IsVertex F z ∧ z ≠ x ∧ z ≠ y := by
  classical
  by_contra hn
  let S : Finset E := {x, y}
  have hsub : {z | IsVertex F z} ⊆ (S : Set E) := by
    intro z hz
    by_cases hzx : z = x
    · simp [S, hzx]
    by_cases hzy : z = y
    · simp [S, hzy]
    exact (hn ⟨z, hz, hzx, hzy⟩).elim
  have hle := Set.ncard_le_ncard hsub S.finite_toSet
  rw [Set.ncard_coe_finset, hF.2.2] at hle
  have hs : S.card ≤ 2 := by
    by_cases he : x = y <;> simp [S, he]
  omega

private theorem budget_paired_second_zero {K F : Set E}
    (hpaired : BudgetPairedCondition K)
    (p : E →ᵃ[ℝ] ℝ) (hp : p '' K = Set.Icc (0 : ℝ) 1)
    (hP : IsFacet K {z ∈ K | p z = 0})
    (hQ : IsFacet K {z ∈ K | budgetReverse p z = 0})
    (hF : IsTwoFace K F) (htri : IsTriangle F)
    {x : E} (hx : IsVertex F x) (hpx : p x = 0) :
    ∃ y, IsVertex F y ∧ y ≠ x ∧ p y = 0 := by
  rcases hpaired p hp hP hQ F hF htri with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨y, hy, hyx, hyu⟩ := budget_triangle_extra_vertex htri x u
    exact ⟨y, hy, hyx, hu.2.2.2.2.2.2 y hy hyu⟩
  · by_cases hxu : x = u
    · have hlt := hu.2.2.2.2.1
      rw [← hxu, budget_reverse_apply, hpx] at hlt
      linarith
    · have he := hu.2.2.2.2.2.2 x hx hxu
      rw [budget_reverse_apply, hpx] at he
      linarith

private theorem budget_unfavored_data {K : Set E}
    {t f : E →ᵃ[ℝ] ℝ} {m : ℝ}
    (hn : ¬ BudgetRayFavored K t f m) :
    (∃ x ∈ budgetSparseSet K t, f x = 0) ∧
    ∀ z ∈ K, t z = 0 → m ≤ f z := by
  constructor
  · by_contra! h
    exact hn (Or.inl h)
  · intro z hz htz
    by_contra! hlt
    exact hn (Or.inr ⟨z, hz, htz, hlt⟩)

private theorem budget_narrow_upper {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ)
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm1 : m < 1)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    (hgn : ¬ BudgetRayFavored K t g m) :
    ∀ z ∈ K, f z ≤ 1 - m := by
  have hbase := (budget_unfavored_data hgn).2
  apply budget_vertex_range hK f (convex_Iic (1 - m))
  intro z hz
  change f z ≤ 1 - m
  have he := hsum z hz.1
  rcases hlevels z hz with h | h | h
  · linarith [hbase z hz.1 h]
  · linarith [hg.2.1 z hz.1]
  · rw [hf.2.2 z hz.1 h]
    linarith

private theorem budget_narrow_max_face {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (hpaired : BudgetPairedCondition K)
    {f : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hfn : ¬ BudgetRayFavored K t f m)
    (hupper : ∀ z ∈ K, f z ≤ 1 - m)
    {y : E} (hy : y ∈ K) (hfy : f y = 1 - m) :
    IsExposedFace K {z ∈ K | f z = 1 - m} ∧
    affineDim {z ∈ K | f z = 1 - m} ≤ affineDim {z ∈ K | t z = 1} := by
  obtain ⟨⟨x, hx, hfx⟩, hbase⟩ := budget_unfavored_data hfn
  obtain ⟨F, hF⟩ := hx.1
  have hxK := hF.1.1.1 hF.2.2.1.1
  have hM := sub_pos.mpr hm1
  let p : E →ᵃ[ℝ] ℝ := (1 - m)⁻¹ • f
  have hp : ∀ z, p z = (1 - m)⁻¹ * f z := fun _ => rfl
  have hp0 : ∀ z, p z = 0 ↔ f z = 0 := by
    intro z
    simp only [hp, mul_eq_zero, inv_eq_zero, hM.ne', false_or]
  have hp1 : ∀ z, p z = 1 ↔ f z = 1 - m := by
    intro z
    rw [hp]
    constructor
    · intro he
      have hh := congrArg (fun a : ℝ => (1 - m) * a) he
      change (1 - m) * ((1 - m)⁻¹ * f z) = (1 - m) * 1 at hh
      rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul, mul_one] at hh
    · intro he
      rw [he, inv_mul_cancel₀ hM.ne']
  have hpx := (hp0 x).mpr hfx
  have hpy := (hp1 y).mpr hfy
  have hrange : p '' K = Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hp]
      refine ⟨mul_nonneg (inv_pos.mpr hM).le (hf.2.1 z hz), ?_⟩
      calc
        (1 - m)⁻¹ * f z ≤ (1 - m)⁻¹ * (1 - m) :=
          mul_le_mul_of_nonneg_left (hupper z hz) (inv_pos.mpr hM).le
        _ = 1 := inv_mul_cancel₀ hM.ne'
    · have hc : Convex ℝ (p '' K) := by
        rw [hK.eq_convexHull_extremePoints, AffineMap.image_convexHull]
        exact convex_convexHull ℝ _
      have h0 : (0 : ℝ) ∈ p '' K := ⟨x, hxK, hpx⟩
      have h1 : (1 : ℝ) ∈ p '' K := ⟨y, hy, hpy⟩
      intro r hr
      have h := hc h0 h1 (sub_nonneg.mpr hr.2) hr.1
        (by ring : 1 - r + r = 1)
      simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h
  have hP : IsFacet K {z ∈ K | p z = 0} := by
    have he : {z ∈ K | p z = 0} = {z ∈ K | f z = 0} := by
      ext z
      simp only [Set.mem_setOf_eq, hp0]
    rw [he]
    exact hf.1
  have hnot : ¬ IsFacet K {z ∈ K | budgetReverse p z = 0} := by
    intro hQ
    obtain ⟨z, hz, hzx, hpz⟩ := budget_paired_second_zero
      hpaired p hrange hP hQ hF.1 hF.2.1 hF.2.2.1 hpx
    have htz := hF.2.2.2.2.2.2 z hz hzx
    have hle := hbase z (hF.1.1.1 hz.1) htz
    have hfz := (hp0 z).mp hpz
    linarith
  let D := {z ∈ K | f z = 1 - m}
  have heD : {z ∈ K | p z = 1} = D := by
    ext z
    simp only [D, Set.mem_setOf_eq, hp1]
  obtain ⟨hDe, hDn⟩ := budget_opposite_face p hrange
  rw [heD] at hDe hDn
  have hlt := budget_face_dim_lt hDe hDn
  refine ⟨hDe, ?_⟩
  change affineDim D ≤ affineDim {z ∈ K | t z = 1}
  by_contra! hn
  apply hnot
  rw [budget_reverse_zero, heD]
  exact ⟨hDe.1, hDe.2.1, hDn, hDe.2.2, by omega⟩

private theorem budget_narrow_side {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (hpaired : BudgetPairedCondition K)
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hmid : ∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    (hfn : ¬ BudgetRayFavored K t f m)
    (hgn : ¬ BudgetRayFavored K t g m) :
    let B := {z ∈ K | t z = 0}
    let A := {z ∈ B | f z = 1 - m}
    IsExposedFace B A ∧
    affineDim A + 1 ≤ affineDim {z ∈ K | t z = 1} ∧
    (∀ r : ℝ, ∃ z, IsVertex B z ∧ f z ≠ r) ∧
    ∀ u v, IsVertex B u → IsVertex B v → f u ≠ f v →
      f u = 1 - m ∨ f v = 1 - m := by
  classical
  let B := {z ∈ K | t z = 0}
  let A := {z ∈ B | f z = 1 - m}
  let D := {z ∈ K | f z = 1 - m}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBp := IsExposedFace.isPolytope hK hBe
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  obtain ⟨⟨x, hx, hfx⟩, hbase⟩ := budget_unfavored_data hfn
  obtain ⟨⟨y, hy, hgy⟩, _⟩ := budget_unfavored_data hgn
  obtain ⟨hxv, htx⟩ := hmid x hx
  obtain ⟨hyv, hty⟩ := hmid y hy
  have hfy : f y = 1 - m := by linarith [hsum y hyv.1]
  have hupper := budget_narrow_upper hK t hf hg hsum hm1 hlevels hgn
  obtain ⟨hDe, hDd⟩ := budget_narrow_max_face hK t hdim hpaired hf
    hm hm1 hfn hupper hyv.1 hfy
  change IsExposedFace K D at hDe
  change affineDim D ≤ affineDim {z ∈ K | t z = 1} at hDd
  have hvar : ∀ r : ℝ, ∃ z, IsVertex B z ∧ f z ≠ r := by
    intro r
    by_contra! hn
    have hconst : ∀ z ∈ B, f z = r := by
      have h := budget_vertex_range hBp f (convex_singleton r)
        (fun z hz => show f z ∈ ({r} : Set ℝ) from hn z hz)
      exact fun z hz => h z hz
    have htlin := affineMap_linear_eq_zero_of_const_on
      (F := B) (φ := t) (c := 0) (fun _ h => h.2)
    have hflin := affineMap_linear_eq_zero_of_const_on hconst
    obtain ⟨b, hb⟩ := hBe.2.1
    have htne : ∃ v ∈ vectorSpan ℝ K, t.linear v ≠ 0 := by
      refine ⟨x - b, budget_difference_mem (hBe.1 hb) hxv.1, ?_⟩
      rw [budget_height_difference, htx, hb.2, sub_zero]
      exact hm.ne'
    obtain ⟨a, ha⟩ := linear_eq_smul_of_codim_one
      (K := K) (W := vectorSpan ℝ B) (budget_span_subset hBe.1)
      hBd htlin hflin htne
    have he := ha _ (budget_difference_mem hxv.1 hyv.1)
    rw [budget_height_difference, budget_height_difference,
      hfx, hfy, htx, hty, sub_self, mul_zero] at he
    linarith
  have hpair : ∀ u v, IsVertex B u → IsVertex B v → f u ≠ f v →
      f u = 1 - m ∨ f v = 1 - m := by
    intro u v hu hv huv
    by_contra! hn
    have huK := IsExposedFace.isVertex_of_isVertex hBe hu
    have hvK := IsExposedFace.isVertex_of_isVertex hBe hv
    have hu0 : 0 < f u := hm.trans_le (hbase u huK.1 hu.1.2)
    have hv0 : 0 < f v := hm.trans_le (hbase v hvK.1 hv.1.2)
    have hM := sub_pos.mpr hm1
    let S : Finset ℝ := {0, 1 - m, f u, f v}
    have hcard : S.card = 4 := by
      simp [S, hM.ne, hu0.ne, hv0.ne, hn.1.symm, hn.2.symm, huv]
    have hsub : (S : Set ℝ) ⊆ f '' {z | IsVertex K z} := by
      intro a ha
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨x, hxv, hfx⟩
      · exact ⟨y, hyv, hfy⟩
      · exact ⟨u, huK, rfl⟩
      · exact ⟨v, hvK, rfl⟩
    have hle := Set.ncard_le_ncard hsub ((budget_finite_vertices hK).image f)
    rw [Set.ncard_coe_finset, hcard] at hle
    have hcount := h3 _ hf.1 f hf.2.1 rfl
    omega
  obtain ⟨u, hu, hfu⟩ := hvar (1 - m)
  obtain ⟨v, hv, hfv⟩ := hvar (f u)
  have hvM := (hpair v u hv hu hfv).resolve_right hfu
  let q : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (1 - m) - f
  have hAe : IsExposedFace B A := by
    refine ⟨fun _ h => h.1, ⟨v, hv.1, hvM⟩, q, ?_, ?_⟩
    · intro z hz
      exact sub_nonneg.mpr (hupper z (hBe.1 hz))
    · ext z
      change (z ∈ B ∧ f z = 1 - m) ↔ (z ∈ B ∧ 1 - m - f z = 0)
      rw [sub_eq_zero, eq_comm (a := 1 - m)]
  have hAK := IsExposedFace.trans hK hBe hAe
  have hAD : A ⊆ D := fun z hz => ⟨hBe.1 hz.1, hz.2⟩
  have hne : A ≠ D := by
    intro he
    have hyA : y ∈ A := by rw [he]; exact ⟨hyv.1, hfy⟩
    have hty0 : t y = 0 := hyA.1.2
    linarith
  have hlt : affineDim A < affineDim D :=
    budget_face_dim_lt (budget_restrict_face hAK hDe.1 hAD) hne
  have hAd : affineDim A + 1 ≤ affineDim {z ∈ K | t z = 1} := by omega
  exact ⟨hAe, hAd, hvar, hpair⟩

private theorem budget_strict_face_cover {K A : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hA : IsExposedFace K A) (hn : A ≠ K)
    (ih : ∀ D : Set E, IsExposedFace K D → affineDim D < affineDim K →
      2 ≤ affineDim D → ¬ IsParallelotope D → BudgetBound D) :
    ∃ W : Finset E,
      2 * W.card ≤ 2 * 2 ^ affineDim A + triangularTwoFaceCount A ∧
      (0 < triangularTwoFaceCount A →
        2 * W.card < 2 * 2 ^ affineDim A + triangularTwoFaceCount A) ∧
      ∀ z, IsVertex K z → z ∈ A → ∃ w ∈ W, IlluminatesBy K w z := by
  have hlt := budget_face_dim_lt hA hn
  obtain ⟨B, hB, hAB⟩ := budget_facet_containing hK hA hn
  obtain ⟨p, hp, hBp⟩ := budget_normalize_facet hK hB
  rw [hBp] at hAB
  have hfront := hAB.trans (budget_end_frontiers hK p hp).1
  by_cases hpos : 0 < triangularTwoFaceCount A
  · have hAp := IsExposedFace.isPolytope hK hA
    obtain ⟨F, hF⟩ :=
      (Set.ncard_pos (budget_finite_triangles hAp)).mp hpos
    have hdA : 2 ≤ affineDim A := by
      have hle : affineDim F ≤ affineDim A :=
        Submodule.finrank_mono (budget_span_subset hF.1.1.1)
      rw [hF.1.2] at hle
      exact hle
    have hnot : ¬ IsParallelotope A := by
      intro hb
      have he := budget_box_triangle_free hAp (by omega)
        (IsExposedFace.isKLevel hK h3 hA) hb
      omega
    have hi := ((budget_nat_iff A).mp (ih A hA hlt hdA hnot)).2 hpos
    have he : (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2) * 4 := by
      calc
        (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2 + 2) := by
          rw [Nat.sub_add_cancel hdA]
        _ = _ := by rw [pow_add]; norm_num
    obtain ⟨V, hv, hV⟩ := exists_finset_illuminates_of_illuminationNumber
      (hAp.isConvexBody hA.2.1) (by omega)
    have hempty : IlluminatesSet K (V : Set E) ∅ := by
      intro z hz
      exact hz.elim
    obtain ⟨W, hw, hW, _⟩ := lemma_2_2
      (hK.isConvexBody (nonempty_of_one_le_affineDim hd)) hA hfront
      isCompact_empty (Set.empty_subset _) (Or.inl ⟨by omega, hV⟩) hempty
    exact ⟨W, by omega, by intro _; omega, fun z _ hz => hW z hz⟩
  · obtain ⟨W, hw, hW⟩ := budget_general_face_cover hK hd hA hfront hlt ih
    exact ⟨W, hw, fun h => (hpos h).elim, hW⟩

private theorem budget_two_face_cover {K A D : Set E}
    (hK : IsPolytope K) (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (k : ℕ) (hk : k < affineDim K)
    (hA : IsExposedFace K A) (hD : IsExposedFace K D)
    (ha : affineDim A + 1 ≤ k) (hd' : affineDim D + 1 ≤ k)
    (hdis : Disjoint A D)
    (hcover : ∀ z, IsVertex K z → z ∈ A ∨ z ∈ D)
    (hpos : 0 < triangularTwoFaceCount K)
    (ih : ∀ F : Set E, IsExposedFace K F → affineDim F < affineDim K →
      2 ≤ affineDim F → ¬ IsParallelotope F → BudgetBound F) :
    2 * illuminationNumber K < 2 * 2 ^ k + triangularTwoFaceCount K := by
  classical
  have hcost : ∀ F, IsExposedFace K F → affineDim F + 1 ≤ k →
      ∃ W : Finset E,
        2 * W.card ≤ 2 ^ k + triangularTwoFaceCount F ∧
        (0 < triangularTwoFaceCount F →
          2 * W.card < 2 ^ k + triangularTwoFaceCount F) ∧
        ∀ z, IsVertex K z → z ∈ F → ∃ w ∈ W, IlluminatesBy K w z := by
    intro F hF hdim
    have hn : F ≠ K := by
      intro he
      rw [he] at hdim
      omega
    obtain ⟨W, hw, hw', hW⟩ := budget_strict_face_cover hK hd h3 hF hn ih
    have hpow : (2 : ℕ) ^ (affineDim F + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) hdim
    rw [pow_succ] at hpow
    refine ⟨W, by omega, ?_, hW⟩
    intro h
    have := hw' h
    omega
  obtain ⟨U, hu, hu', hU⟩ := hcost A hA ha
  obtain ⟨V, hv, hv', hV⟩ := hcost D hD hd'
  have hlight : Illuminates K ((U ∪ V : Finset E) : Set E) := by
    apply illuminates_of_vertices hK
    intro z hz
    rcases hcover z hz with hm | hm
    · obtain ⟨u, hum, huz⟩ := hU z hz hm
      exact ⟨u, Finset.mem_union.mpr (Or.inl hum), huz⟩
    · obtain ⟨v, hvm, hvz⟩ := hV z hz hm
      exact ⟨v, Finset.mem_union.mpr (Or.inr hvm), hvz⟩
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim hd)
  have hi := (illuminationNumber_le_of_illuminates
    (hbody.intrinsicFrontier_nonempty hd) hlight).trans (Finset.card_union_le U V)
  have hsub : ∀ F, IsExposedFace K F → budgetTriangles F ⊆ budgetTriangles K := by
    intro F hF G hG
    exact ⟨⟨IsExposedFace.trans hK hF hG.1.1, hG.1.2⟩, hG.2⟩
  have hdis' : Disjoint (budgetTriangles A) (budgetTriangles D) := by
    apply Set.disjoint_left.mpr
    intro F hFA hFD
    obtain ⟨z, hz⟩ := hFA.1.1.2.1
    exact Set.disjoint_left.mp hdis (hFA.1.1.1 hz) (hFD.1.1.1 hz)
  have hfin := budget_finite_triangles hK
  have hcount : triangularTwoFaceCount A + triangularTwoFaceCount D ≤
      triangularTwoFaceCount K := by
    change (budgetTriangles A).ncard + (budgetTriangles D).ncard ≤
      (budgetTriangles K).ncard
    rw [← Set.ncard_union_eq hdis' (hfin.subset (hsub A hA))
      (hfin.subset (hsub D hD))]
    exact Set.ncard_le_ncard (Set.union_subset (hsub A hA) (hsub D hD)) hfin
  by_cases hta : 0 < triangularTwoFaceCount A
  · have := hu' hta
    omega
  by_cases htd : 0 < triangularTwoFaceCount D
  · have := hv' htd
    omega
  omega

private theorem budget_interval_narrow_base {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    {f g : E →ᵃ[ℝ] ℝ} (hf : BudgetRay K t f) (hg : BudgetRay K t g)
    (hsum : ∀ z ∈ K, f z + g z = 1 - t z)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hmid : ∀ x ∈ budgetSparseSet K t, IsVertex K x ∧ t x = m)
    (hlevels : ∀ y, IsVertex K y → t y = 0 ∨ t y = m ∨ t y = 1)
    (hfn : ¬ BudgetRayFavored K t f m)
    (hgn : ¬ BudgetRayFavored K t g m)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    2 * illuminationNumber {z ∈ K | t z = 0} <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} +
        triangularTwoFaceCount {z ∈ K | t z = 0} := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  let A := {z ∈ B | f z = 1 - m}
  let D := {z ∈ B | g z = 1 - m}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBp := IsExposedFace.isPolytope hK hBe
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  change affineDim K = affineDim C + 2 at hdim
  have hsum' : ∀ z ∈ K, g z + f z = 1 - t z := by
    intro z hz
    rw [add_comm, hsum z hz]
  obtain ⟨hAe, hAd, hvar, hfpair⟩ := budget_narrow_side hK h3 t hB hdim
    hpaired hf hg hsum hm hm1 hmid hlevels hfn hgn
  obtain ⟨hDe, hDd, _, hgpair⟩ := budget_narrow_side hK h3 t hB hdim
    hpaired hg hf hsum' hm hm1 hmid hlevels hgn hfn
  have hfupper := budget_narrow_upper hK t hf hg hsum hm1 hlevels hgn
  have hgupper := budget_narrow_upper hK t hg hf hsum' hm1 hlevels hfn
  have hsumB : ∀ z ∈ B, f z + g z = 1 := by
    intro z hz
    rw [hsum z hz.1, hz.2, sub_zero]
  have hwidth : 1 < 2 * (1 - m) := by
    obtain ⟨u, hu, hfu⟩ := hvar (1 - m)
    have hlt := lt_of_le_of_ne (hfupper u (hBe.1 hu.1)) hfu
    linarith [hgupper u (hBe.1 hu.1), hsumB u hu.1]
  have hdis : Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have he := hsumB z hz.1
    rw [hz.2, hz'.2] at he
    linarith
  have hcover : ∀ z, IsVertex B z → z ∈ A ∨ z ∈ D := by
    intro z hz
    by_cases hfz : f z = 1 - m
    · exact Or.inl ⟨hz.1, hfz⟩
    right
    refine ⟨hz.1, ?_⟩
    obtain ⟨u, hu, hfu⟩ := hvar (f z)
    have hgu : g u ≠ g z := by
      intro he
      apply hfu
      linarith [hsumB z hz.1, hsumB u hu.1]
    have hfu' := (hfpair u z hu hz hfu).resolve_right hfz
    have hgu' : g u ≠ 1 - m := by
      intro he
      linarith [hsumB u hu.1]
    exact (hgpair u z hu hz hgu).resolve_left hgu'
  apply budget_two_face_cover hBp (by omega) (IsExposedFace.isKLevel hK h3 hBe)
    (affineDim C) (by omega) hAe hDe hAd hDd hdis hcover htri
  intro F hF hlt hdF hnF
  exact ih F (IsExposedFace.trans hK hBe hF) (by omega) hdF hnF

private theorem budget_interval_quotient {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 2)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (hne : (budgetSparseSet K t).Nonempty)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  obtain ⟨m, hm, hm1, hmid, hlevels⟩ :=
    budget_sparse_common_height hK h3 t ht hB hne
  obtain ⟨f, g, hf, hg, hsum⟩ := budget_interval_frame hK t ht hdim
  by_cases hfn : BudgetRayFavored K t f m
  · exact budget_interval_one_ray hK hd h3 t ht hB hdim htri hBn
      hf hg hsum hm hm1 hmid hlevels hfn ih
  by_cases hgn : BudgetRayFavored K t g m
  · have hsum' : ∀ z ∈ K, g z + f z = 1 - t z := by
      intro z hz
      rw [add_comm, hsum z hz]
    exact budget_interval_one_ray hK hd h3 t ht hB hdim htri hBn
      hg hf hsum' hm hm1 hmid hlevels hgn ih
  have hbase := budget_interval_narrow_base hK hd h3 t ht hB hdim htri
    hpaired hf hg hsum hm hm1 hmid hlevels hfn hgn ih
  obtain ⟨U, hu, hU⟩ :=
    budget_ray_rest_cover hK hd t ht hdim hf hm hm1 hmid hlevels ih
  obtain ⟨L, hl, hL⟩ :=
    budget_ray_rest_cover hK hd t ht hdim hg hm hm1 hmid hlevels ih
  let V := U ∪ L
  have hVf : ∀ x ∈ budgetRayRest K t f, ∃ v ∈ V, IlluminatesBy K v x := by
    intro x hx
    obtain ⟨v, hv, hvx⟩ := hU x hx
    exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvx⟩
  have hVg : ∀ x ∈ budgetRayRest K t g, ∃ v ∈ V, IlluminatesBy K v x := by
    intro x hx
    obtain ⟨v, hv, hvx⟩ := hL x hx
    exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvx⟩
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hw1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfV := budget_ray_served_of_cover hm hw hVf
  have hgV := budget_ray_served_of_cover hm (sub_pos.mpr hw1) hVg
  obtain ⟨W, hwcard, hW, hcover⟩ :=
    budget_interval_lift hK hd h3 t ht hB hdim hf hg hsum hm hm1
      hmid hlevels hw hw1 V hfV hgV ih
  apply budget_interval_combine hK hd h3 t ht hB hdim V W hwcard hW hcover
  have hcount := budget_ray_triangle_sum hK t f g hsum
  have hv : V.card ≤ U.card + L.card := Finset.card_union_le U L
  omega

private def budgetTerminal (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ budgetSparseSet K t |
    ∃ l : E →ₗ[ℝ] ℝ,
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, l v = 0) ∧
      (∀ z ∈ K, 0 ≤ l (z - x)) ∧
      ∀ z ∈ K, l (z - x) = 0 → z ∈ budgetFiber K t x}

private theorem budget_positive_perturbation {S : Set E} (hS : S.Finite)
    (f g : E → ℝ) (hg : ∀ y ∈ S, 0 ≤ g y)
    (hf : ∀ y ∈ S, g y = 0 → 0 < f y) :
    ∃ M : ℝ, ∀ y ∈ S, 0 < f y + M * g y := by
  obtain ⟨M, hM⟩ := (hS.image (fun y => -f y / g y)).bddAbove
  refine ⟨M + 1, ?_⟩
  intro y hy
  rcases (hg y hy).eq_or_lt with he | hpos
  · rw [← he, mul_zero, add_zero]
    exact hf y hy he.symm
  · have hle : -f y / g y ≤ M := hM ⟨y, hy, rfl⟩
    have := (div_le_iff₀ hpos).mp hle
    linarith

private theorem budget_sparse_terminal_of_edges {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    (l : E →ₗ[ℝ] ℝ)
    (hl : ∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, l v = 0)
    (hpos : ∀ y ∈ budgetOut K t x, 0 < l (y - x)) :
    x ∈ budgetTerminal K t := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  have hfin : (budgetOut K t x).Finite :=
    (budget_finite_vertices hK).subset (fun _ h => h.1.2.1)
  have hedge : ∀ y, IsEdgeNeighbor K x y → 0 ≤ l (y - x) := by
    intro y hy
    by_cases hm : y - x ∈ W
    · exact (hl _ hm).ge
    · exact (hpos y ⟨hy, hm⟩).le
  refine ⟨hx, l, hl, budget_sparse_test hK t hx l hedge, ?_⟩
  intro z hz he
  refine ⟨hz, ?_⟩
  by_contra hn
  obtain ⟨r, hr, hrz⟩ := budget_separate_submodule W (z - x) hn
  obtain ⟨M, hM⟩ := budget_positive_perturbation hfin
    (fun y => r (y - x)) (fun y => l (y - x))
    (fun y hy => (hpos y hy).le)
    (fun y hy h => ((hpos y hy).ne' h).elim)
  let q := r + M • l
  have hq : ∀ v, q v = r v + M * l v := fun _ => rfl
  have hqedge : ∀ y, IsEdgeNeighbor K x y → 0 ≤ q (y - x) := by
    intro y hy
    rw [hq]
    by_cases hm : y - x ∈ W
    · rw [hr _ hm, hl _ hm, mul_zero, add_zero]
    · exact (hM y ⟨hy, hm⟩).le
  have h := budget_sparse_test hK t hx q hqedge z hz
  rw [hq, he, mul_zero, add_zero] at h
  exact hrz.not_ge h

/-- An active quotient slack positive at the opposite face exposes the
middle fiber after perturbation in the height and horizontal directions. -/
private theorem budget_terminal_of_slack {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetSparseSet K t)
    {c : E} (hc : c ∈ K) (htc : t c = 1)
    (p : E →ᵃ[ℝ] ℝ) (hp : ∀ z ∈ K, 0 ≤ p z) (hpx : p x = 0)
    (hpW : ∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0)
    (hpc : 0 < p c) :
    x ∈ budgetTerminal K t := by
  classical
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  let S := budgetOut K t x
  have hS : S.Finite :=
    (budget_finite_vertices hK).subset (fun _ h => h.1.2.1)
  obtain ⟨F, hF⟩ := hx.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hxv := IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv hx0 hx1
  obtain ⟨w, hw⟩ := budget_sparse_horizontal hK hd h3 t ht hB hx
  have hex : ∃ r : E →ₗ[ℝ] ℝ, (∀ v ∈ W, r v = 0) ∧
      ∀ y ∈ S, t y = t x → 0 < r (y - x) := by
    by_cases hm : w - x ∈ W
    · refine ⟨0, fun _ _ => rfl, ?_⟩
      intro y hy hty
      have he := hw y hy.1 hty hy.2
      exact (hy.2 (by rw [he]; exact hm)).elim
    · obtain ⟨l, hl, hlw⟩ := budget_separate_submodule W (w - x) hm
      refine ⟨-l, ?_, ?_⟩
      · intro v hv
        simp [hl v hv]
      · intro y hy hty
        rw [hw y hy.1 hty hy.2]
        exact neg_pos.mpr hlw
  obtain ⟨r, hr, hrpos⟩ := hex
  let A := {y ∈ S | p y = 0}
  have hA : A.Finite := hS.subset (fun _ h => h.1)
  have hlow : ∀ y ∈ A, 0 ≤ t x - t y := by
    intro y hy
    rcases hlevels y hy.1.1.2.1 with he | he | he
    · rw [he, sub_zero]
      exact hx0.le
    · rw [he, sub_self]
    · have hdiff := budget_difference_mem (F := C)
        (show c ∈ C from ⟨hc, htc⟩)
        (show y ∈ C from ⟨hy.1.1.2.1.1, he⟩)
      have h := hpW _ hdiff
      rw [budget_height_difference, hy.2] at h
      linarith
  obtain ⟨M, hM⟩ := budget_positive_perturbation hA
    (fun y => r (y - x)) (fun y => t x - t y) hlow
    (fun y hy he => hrpos y hy.1 (sub_eq_zero.mp he).symm)
  let q := r - M • t.linear
  have hq : ∀ y, q (y - x) = r (y - x) + M * (t x - t y) := by
    intro y
    change r (y - x) - M * t.linear (y - x) = _
    rw [budget_height_difference]
    ring
  have hqpos : ∀ y ∈ S, p y = 0 → 0 < q (y - x) := by
    intro y hy he
    rw [hq]
    exact hM y ⟨hy, he⟩
  obtain ⟨N, hN⟩ := budget_positive_perturbation hS
    (fun y => q (y - x)) (fun y => p y)
    (fun y hy => hp y hy.1.2.1.1) hqpos
  have htW := affineMap_linear_eq_zero_of_const_on
    (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  let l := q + N • p.linear
  apply budget_sparse_terminal_of_edges hK t hx l
  · intro v hv
    change r v - M * t.linear v + N * p.linear v = 0
    rw [hr v hv, htW v hv, hpW v hv]
    ring
  · intro y hy
    change 0 < q (y - x) + N * p.linear (y - x)
    rw [budget_height_difference, hpx, sub_zero]
    exact hN y hy

private theorem budget_terminal_face {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ)
    (hdim : affineDim {z ∈ K | t z = 1} < affineDim K)
    {x : E} (hx : x ∈ budgetTerminal K t) :
    IsExposedFace K (budgetFiber K t x) ∧
    budgetFiber K t x ⊆ intrinsicFrontier ℝ K ∧
    affineDim (budgetFiber K t x) ≤ affineDim {z ∈ K | t z = 1} := by
  obtain ⟨hxs, l, hl, hnn, hzero⟩ := hx
  have hxv := (budget_exception_slack hK t hxs.1).1
  let p : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l x)
  have hp : ∀ z, p z = l (z - x) := by
    intro z
    change l z - l x = l (z - x)
    rw [map_sub]
  have hface : IsExposedFace K (budgetFiber K t x) := by
    refine ⟨fun _ hz => hz.1, ⟨x, hxv.1, by simp⟩, p, ?_, ?_⟩
    · intro z hz
      rw [hp]
      exact hnn z hz
    · ext z
      constructor
      · intro hz
        exact ⟨hz.1, by rw [hp, hl _ hz.2]⟩
      · intro hz
        exact hzero z hz.1 (by rw [← hp]; exact hz.2)
  have hle := budget_fiber_dimension K t x
  have hne : budgetFiber K t x ≠ K := by
    intro he
    rw [he] at hle
    omega
  obtain ⟨B, hfac, hsub⟩ := budget_facet_containing hK hface hne
  obtain ⟨s, hs, hBs⟩ := budget_normalize_facet hK hfac
  rw [hBs] at hsub
  exact ⟨hface, hsub.trans (budget_end_frontiers hK s hs).1, hle⟩

private theorem budget_opposite_and_nonterminal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (V : Finset E) (hV : BudgetRelative {z ∈ K | t z = 1} V) :
    ∃ W : Finset E, W.card ≤ V.card ∧
      (∀ z, IsVertex K z → t z = 1 → ∃ w ∈ W, IlluminatesBy K w z) ∧
      ∀ x ∈ budgetSparseSet K t, x ∉ budgetTerminal K t →
        ∃ w ∈ W, IlluminatesBy K w x := by
  classical
  let C := {z ∈ K | t z = 1}
  let S := C ∪ (budgetSparseSet K t \ budgetTerminal K t)
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  obtain ⟨c, hc⟩ := hCe.2.1
  have hbody := hK.isConvexBody ⟨c, hc.1⟩
  obtain ⟨a, ha⟩ := hbody.intrinsicInterior_nonempty
  let d := a - c
  have hdK : d ∈ vectorSpan ℝ K :=
    budget_difference_mem hc.1 (budget_intrinsic_mem ha)
  have hSK : S ⊆ K := by
    rintro x (hx | hx)
    · exact hx.1
    · exact (budget_exception_slack hK t hx.1.1).1.1
  have hmin : ∀ x ∈ S, ∃ u ∈ C, ∀ p : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ p z) → p x = 0 → ∀ z ∈ C, p u ≤ p z := by
    rintro x (hx | hx)
    · refine ⟨x, hx, ?_⟩
      intro p hp he z hz
      rw [he]
      exact hp z hz.1
    · exact budget_sparse_opposite_minimum hK h3 t ht hB hx.1
  have hin : ∀ x ∈ S, BudgetQuotientInward K (vectorSpan ℝ C) x d := by
    intro x hx
    refine ⟨hdK, ?_⟩
    intro p hp hpx hpos hpW
    have hpc : p c = 0 := by
      rcases hx with hx | hx
      · have he := hpW _ (budget_difference_mem hc hx)
        rw [budget_height_difference, hpx] at he
        linarith
      · by_contra hn
        have hpc' := lt_of_le_of_ne (hp c hc.1) (Ne.symm hn)
        exact hx.2 (budget_terminal_of_slack hK hd h3 t ht hB hx.1
          hc.1 hc.2 p hp hpx hpW hpc')
    have hv : IlluminatesBy K d c := illuminatesBy_of_mem_intrinsicInterior ha
    apply budget_positive_slope hv p
    · intro z hz
      rw [hpc]
      exact hp z hz
    · rw [hpc]
      exact hpos
  have hD : ∀ x ∈ S, ∃ w ∈ ({d} : Finset E),
      BudgetQuotientInward K (vectorSpan ℝ C) x w :=
    fun x hx => ⟨d, by simp, hin x hx⟩
  obtain ⟨W, hw, hW⟩ := budget_lift_cover hK (by omega)
    hCe.1 hSK V {d} hV hD hmin
  simp only [Finset.card_singleton, mul_one] at hw
  exact ⟨W, hw, fun z hz he => hW z (Or.inl ⟨hz.1, he⟩),
    fun x hx hn => hW x (Or.inr ⟨hx, hn⟩)⟩

private theorem budget_terminal_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (t : E →ᵃ[ℝ] ℝ)
    (hdim : affineDim {z ∈ K | t z = 1} < affineDim K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    ∃ V : Finset E,
      2 * V.card ≤ (budgetFiber K t '' budgetTerminal K t).ncard *
        (2 * 2 ^ affineDim {z ∈ K | t z = 1}) + (budgetInternal K t).ncard ∧
      ∀ x ∈ budgetTerminal K t, ∃ v ∈ V, IlluminatesBy K v x := by
  classical
  let Z := budgetTerminal K t
  have hZ : Z ⊆ budgetSparseSet K t := fun _ h => h.1
  have hfinZ : Z.Finite :=
    (budget_finite_exceptions hK t).subset (fun _ h => h.1.1)
  have hfin := hfinZ.image (budgetFiber K t)
  let S := hfin.toFinset
  have hS : (S : Set (Set E)) = budgetFiber K t '' Z := hfin.coe_toFinset
  have hT : (budgetInternal K t).Finite :=
    (budget_external_finite hK t).subset (fun _ h => h.1)
  have hST : ∀ F ∈ S, budgetTriangles F ⊆ budgetInternal K t := by
    intro F hF
    have hm : F ∈ budgetFiber K t '' Z := by rw [← hS]; exact hF
    obtain ⟨x, hx, rfl⟩ := hm
    exact budget_fiber_internal hK t hx.1 (budget_terminal_face hK t hdim hx).1
  obtain ⟨V, hv, hV⟩ := budget_selected_fiber_cover hK hd t hdim Z hZ
    (fun _ hx => budget_terminal_face hK t hdim hx) ih
    S hS.subset (budgetInternal K t) hT hST
  have hcard : S.card = (budgetFiber K t '' Z).ncard := by
    rw [← Set.ncard_coe_finset, hS]
  rw [hcard] at hv
  refine ⟨V, hv, ?_⟩
  intro x hx
  have hm : budgetFiber K t x ∈ S := by
    change budgetFiber K t x ∈ (S : Set (Set E))
    rw [hS]
    exact ⟨x, hx, rfl⟩
  have hxv := (budget_exception_slack hK t hx.1.1).1
  exact hV _ hm x hxv ⟨hxv.1, by simp⟩

private theorem budget_polygon_four_terminal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hsmall : (budgetFiber K t '' budgetTerminal K t).ncard ≤ 4)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  change affineDim K = affineDim C + 3 at hdim
  have hBi := ((budget_nat_iff B).mp
    (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hpB : affineDim B - 2 = affineDim C := by omega
  rw [hpB] at hBi
  have hpK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ affineDim C * 2 := by
    have he : affineDim K - 2 = affineDim C + 1 := by omega
    rw [he, pow_succ]
  have hlt : affineDim C < affineDim K := by omega
  obtain ⟨U, hu, hU⟩ := budget_relative_half_cost hK hCe hlt ih
  obtain ⟨W, hw, hW, hnon⟩ :=
    budget_opposite_and_nonterminal hK hd h3 t ht hB U hU
  obtain ⟨V, hv, hV⟩ := budget_terminal_cover hK hd t hlt ih
  have hv' : 2 * V.card ≤ 8 * 2 ^ affineDim C +
      (budgetInternal K t).ncard := by
    have hmul := Nat.mul_le_mul_right (2 * 2 ^ affineDim C) hsmall
    change 2 * V.card ≤ (budgetFiber K t '' budgetTerminal K t).ncard *
      (2 * 2 ^ affineDim C) + (budgetInternal K t).ncard at hv
    omega
  have hpartial : ∀ z ∈ budgetSparseSet K t,
      (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ w ∈ W, IlluminatesBy K w z) := by
    intro z hz
    by_cases hm : z ∈ budgetTerminal K t
    · exact Or.inl (hV z hm)
    · exact Or.inr (hnon z hz hm)
  have hi := budget_transfer_cost hK hd h3 t ht hB W hW
  have hi' := budget_transfer_with_partial_cover hK hd h3 t ht hB W V hW hpartial
  have hcount := budget_external_count hK t ht hB
  have hweight := budget_weight_count_internal hK hd h3 t ht hB
  change illuminationNumber K ≤ illuminationNumber B + W.card +
    (budgetExceptions K t).ncard at hi
  change illuminationNumber K + (budgetSparseSet K t).ncard ≤
    illuminationNumber B + W.card + (budgetExceptions K t).ncard + V.card at hi'
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩

private theorem budget_rank_drop {U V : Submodule ℝ E}
    (hUV : U ≤ V) {v : E} (hv : v ∈ V) (hn : v ∉ U) :
    Module.finrank ℝ U < Module.finrank ℝ V := by
  by_contra! h
  have he := Submodule.eq_of_le_of_finrank_le hUV h
  exact hn (by rwa [he])

private theorem budget_terminal_finite {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) : (budgetTerminal K t).Finite :=
  (budget_finite_exceptions hK t).subset (fun _ h => h.1.1)

private theorem budget_terminal_height {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x y : E} (hx : x ∈ budgetTerminal K t) (hy : y ∈ budgetTerminal K t) :
    t y = t x := by
  obtain ⟨m, _, _, hmid, _⟩ :=
    budget_sparse_common_height hK h3 t ht hB ⟨x, hx.1⟩
  exact (hmid y hy.1).2.trans (hmid x hx.1).2.symm

/-- In a three-dimensional quotient, fixing the height and an independent
affine coordinate leaves at most one direction modulo the opposite face. -/
private theorem budget_polygon_line {K : Set E}
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (p : E →ᵃ[ℝ] ℝ)
    (hpW : ∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0)
    (hvar : ∃ v ∈ vectorSpan ℝ K, t.linear v = 0 ∧ p.linear v ≠ 0) :
    ∃ d : E, ∀ y ∈ K, ∀ z ∈ K, t y = t z → p y = p z →
      ∃ m : ℝ, y - z - m • d ∈ vectorSpan ℝ {u ∈ K | t u = 1} := by
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  let H := vectorSpan ℝ K ⊓ LinearMap.ker t.linear
  let L := H ⊓ LinearMap.ker p.linear
  have hWK : W ≤ vectorSpan ℝ K :=
    budget_span_subset (show C ⊆ K from fun _ h => h.1)
  have htW : ∀ v ∈ W, t.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on
      (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  have hWL : W ≤ L := by
    intro v hv
    exact ⟨⟨hWK hv, LinearMap.mem_ker.mpr (htW v hv)⟩,
      LinearMap.mem_ker.mpr (hpW v hv)⟩
  have h0 : (0 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, hta⟩ := h0
  obtain ⟨c, hc, htc⟩ := h1
  have hH : Module.finrank ℝ H < affineDim K := by
    apply budget_rank_drop (show H ≤ vectorSpan ℝ K from inf_le_left)
      (budget_difference_mem ha hc)
    intro hm
    have he := LinearMap.mem_ker.mp hm.2
    rw [budget_height_difference, hta, htc] at he
    norm_num at he
  obtain ⟨v, hv, htv, hpv⟩ := hvar
  have hL : Module.finrank ℝ L < Module.finrank ℝ H := by
    apply budget_rank_drop (show L ≤ H from inf_le_left)
      (show v ∈ H from ⟨hv, LinearMap.mem_ker.mpr htv⟩)
    exact fun h => hpv (LinearMap.mem_ker.mp h.2)
  change affineDim K = Module.finrank ℝ W + 3 at hdim
  have hex : ∃ d, L ≤ budgetAdd W d := by
    by_cases hle : L ≤ W
    · exact ⟨0, hle.trans (budget_add_le W 0)⟩
    · have hout : ∃ d ∈ L, d ∉ W := by
        by_contra! hn
        exact hle (fun v hv => hn v hv)
      obtain ⟨d, hd, hdW⟩ := hout
      have hsub : budgetAdd W d ≤ L :=
        sup_le hWL (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))
      have hgt := budget_rank_drop (budget_add_le W d)
        (budget_add_self W d) hdW
      have he := Submodule.eq_of_le_of_finrank_le hsub (by omega)
      exact ⟨d, he.ge⟩
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  intro y hy z hz hty hpy
  have hm : y - z ∈ L := by
    refine ⟨⟨budget_difference_mem hz hy, LinearMap.mem_ker.mpr ?_⟩,
      LinearMap.mem_ker.mpr ?_⟩
    · rw [budget_height_difference, hty, sub_self]
    · rw [budget_height_difference, hpy, sub_self]
  exact budget_add_cases (hd hm)

private theorem budget_horizontal_variation {K : Set E}
    (t p : E →ᵃ[ℝ] ℝ) {a b c : E}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (htab : t a ≠ t b) (hpa : p a = 0) (hpb : p b = 0)
    (hpc : p c ≠ 0) :
    ∃ v ∈ vectorSpan ℝ K, t.linear v = 0 ∧ p.linear v ≠ 0 := by
  let r := (t c - t b) / (t a - t b)
  have hr : r * (t a - t b) = t c - t b :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr htab)
  refine ⟨(c - b) - r • (a - b),
    (vectorSpan ℝ K).sub_mem (budget_difference_mem hb hc)
      ((vectorSpan ℝ K).smul_mem _ (budget_difference_mem hb ha)), ?_, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, budget_height_difference,
      budget_height_difference, hr, sub_self]
  · rw [map_sub, map_smul, smul_eq_mul, budget_height_difference,
      budget_height_difference, hpa, hpb]
    simpa using hpc

/-- The sign of an exposing functional on a line distinguishes its two
possible terminal fibers. -/
private theorem budget_terminal_line_sign {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (d : E) :
    ∃ s : E → Bool, ∀ x ∈ budgetTerminal K t, ∀ y ∈ budgetTerminal K t,
      s x = s y →
      (∃ m : ℝ, y - x - m • d ∈ vectorSpan ℝ {z ∈ K | t z = 1}) →
      budgetFiber K t x = budgetFiber K t y := by
  classical
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  have hex : ∀ x ∈ budgetTerminal K t, ∃ l : E →ₗ[ℝ] ℝ,
      (∀ v ∈ W, l v = 0) ∧ (∀ z ∈ K, 0 ≤ l (z - x)) ∧
      ∀ z ∈ K, l (z - x) = 0 → z ∈ budgetFiber K t x :=
    fun _ hx => hx.2
  choose! l hlW hln hlz using hex
  refine ⟨fun x => decide (0 < l x d), ?_⟩
  intro x hx y hy hes hline
  obtain ⟨m, hm⟩ := hline
  have hxK := (budget_exception_slack hK t hx.1.1).1.1
  have hyK := (budget_exception_slack hK t hy.1.1).1.1
  have hiff : 0 < l x d ↔ 0 < l y d := by
    simpa only [decide_eq_decide] using hes
  have h1 := hlW x hx _ hm
  have h2 := hlW y hy _ hm
  rw [map_sub, map_smul, smul_eq_mul] at h1 h2
  by_cases hx0 : l x (y - x) = 0
  · exact budget_fiber_eq t (hlz x hx y hyK hx0).2
  by_cases hy0 : l y (x - y) = 0
  · exact (budget_fiber_eq t (hlz y hy x hxK hy0).2).symm
  have hxp := lt_of_le_of_ne (hln x hx y hyK) (Ne.symm hx0)
  have hyp := lt_of_le_of_ne (hln y hy x hxK) (Ne.symm hy0)
  have hrev : l y (x - y) = -l y (y - x) := by
    rw [← map_neg, neg_sub]
  rw [hrev] at hyp
  have hp : 0 < m * l x d := by linarith
  have hn : m * l y d < 0 := by linarith
  rcases le_total 0 m with h | h
  · have hxd : 0 < l x d := by
      by_contra! hle
      exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos h hle)
    exact (hn.not_ge (mul_nonneg h (hiff.mp hxd).le)).elim
  · have hyd : 0 < l y d := by
      by_contra! hle
      exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos h hle)
    exact (hp.not_ge (mul_nonpos_of_nonpos_of_nonneg h (hiff.mpr hyd).le)).elim

private theorem budget_terminal_level_count {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (p : E →ᵃ[ℝ] ℝ)
    (hpW : ∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0)
    (hvar : ∃ v ∈ vectorSpan ℝ K, t.linear v = 0 ∧ p.linear v ≠ 0)
    (S : Set E) (hS : S ⊆ budgetTerminal K t)
    (A : Finset ℝ) (hA : ∀ x ∈ S, p x ∈ A) :
    (budgetFiber K t '' S).ncard ≤ A.card * 2 := by
  classical
  obtain ⟨d, hd⟩ := budget_polygon_line t ht hdim p hpW hvar
  obtain ⟨s, hs⟩ := budget_terminal_line_sign hK t d
  let R := budgetFiber K t '' S
  have hex : ∀ F ∈ R, ∃ x ∈ S, budgetFiber K t x = F := fun _ h => h
  choose! x hx hxF using hex
  let code : Set E → ℝ × Bool := fun F => (p (x F), s (x F))
  have hinj : Set.InjOn code R := by
    intro F hF G hG he
    have hxp : p (x F) = p (x G) := congrArg Prod.fst he
    have hxs : s (x F) = s (x G) := congrArg Prod.snd he
    have hf := hS (hx F hF)
    have hg := hS (hx G hG)
    have hfK := (budget_exception_slack hK t hf.1.1).1.1
    have hgK := (budget_exception_slack hK t hg.1.1).1.1
    rw [← hxF F hF, ← hxF G hG]
    exact hs _ hf _ hg hxs (hd _ hgK _ hfK
      (budget_terminal_height hK h3 t ht hB hf hg) hxp.symm)
  let D := A ×ˢ (Finset.univ : Finset Bool)
  have hsub : code '' R ⊆ (D : Set (ℝ × Bool)) := by
    rintro _ ⟨F, hF, rfl⟩
    exact Finset.mem_product.mpr ⟨hA _ (hx F hF), Finset.mem_univ _⟩
  have hle := Set.ncard_le_ncard hsub D.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  change R.ncard ≤ A.card * 2
  rw [← hinj.ncard_image]
  exact hle.trans (by simp [D])

private theorem budget_terminal_six {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3) :
    (budgetFiber K t '' budgetTerminal K t).ncard ≤ 6 := by
  classical
  let C := {z ∈ K | t z = 1}
  obtain ⟨hCe, hCn⟩ := budget_opposite_face t ht
  obtain ⟨F, hF, hCF⟩ := budget_facet_containing hK hCe hCn
  obtain ⟨p, hp, hFp⟩ := hF.2.2.2.1
  have hpF : ∀ z ∈ F, p z = 0 := by
    intro z hz
    rw [hFp] at hz
    exact hz.2
  have hpC : ∀ z ∈ C, p z = 0 := fun z hz => hpF z (hCF hz)
  have hpW := affineMap_linear_eq_zero_of_const_on hpC
  have ha : ∃ a ∈ F, t a ≠ 1 := by
    by_contra! hn
    have hFC : F ⊆ C := fun z hz => ⟨hF.1 hz, hn z hz⟩
    have hle : affineDim F ≤ affineDim C :=
      Submodule.finrank_mono (budget_span_subset hFC)
    have hf := hF.2.2.2.2
    change affineDim K = affineDim C + 3 at hdim
    omega
  obtain ⟨a, haF, hta⟩ := ha
  obtain ⟨b, hb⟩ := hCe.2.1
  have hc : ∃ c ∈ K, p c ≠ 0 := by
    by_contra! hn
    apply hF.2.2.1
    apply Set.Subset.antisymm hF.1
    intro z hz
    rw [hFp]
    exact ⟨hz, hn z hz⟩
  obtain ⟨c, hcK, hpc⟩ := hc
  have hvar := budget_horizontal_variation t p (hF.1 haF) hb.1 hcK
    (by rw [hb.2]; exact hta) (hpF a haF) (hpC b hb) hpc
  have hfin := (budget_finite_vertices hK).image p
  have hcard : hfin.toFinset.card ≤ 3 := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact h3 F hF p hp hFp
  have hle := budget_terminal_level_count hK h3 t ht hB hdim p hpW hvar
    (budgetTerminal K t) Set.Subset.rfl hfin.toFinset (by
      intro x hx
      exact hfin.mem_toFinset.mpr
        ⟨x, (budget_exception_slack hK t hx.1.1).1, rfl⟩)
  omega

private def BudgetHorizontal (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) : Prop :=
  ∃ y ∈ budgetOut K t x, t y = t x

private theorem budget_terminal_horizontal_weight {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetTerminal K t) (hh : BudgetHorizontal K t x) :
    ∃ F G : Set E, F ∈ budgetExternal K t ∧ G ∈ budgetExternal K t ∧
      F ≠ G ∧ budgetWeight t x F = 2 ∧ budgetWeight t x G = 1 := by
  obtain ⟨F, hF⟩ := hx.1.1
  obtain ⟨y, hy, hty⟩ := hh
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hFe := budget_external_of_middle t hF.1 hF.2.1 hF.2.2.1.1 hx0 hx1
  have hwF := budget_weight_single t (budget_charge_middle hF)
  obtain ⟨G, hG, _, hwG⟩ :=
    budget_horizontal_middle hK hd h3 t ht hB hy.1 hx0 hx1 hty hy.2
  have hne : F ≠ G := by
    intro he
    rw [he, hwG] at hwF
    omega
  exact ⟨F, G, hFe, hG, hne, hwF, hwG⟩

private theorem budget_individual_terminal_cover {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (t : E →ᵃ[ℝ] ℝ) :
    ∃ V : Finset E, V.card ≤ (budgetTerminal K t).ncard ∧
      ∀ x ∈ budgetTerminal K t, ∃ v ∈ V, IlluminatesBy K v x := by
  classical
  have hfin := budget_terminal_finite hK t
  obtain ⟨a, ha⟩ := (hK.isConvexBody
    (nonempty_of_one_le_affineDim hd)).intrinsicInterior_nonempty
  refine ⟨hfin.toFinset.image (fun x => a - x), ?_, ?_⟩
  · have he : hfin.toFinset.card = (budgetTerminal K t).ncard := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact Finset.card_image_le.trans he.le
  · intro x hx
    exact ⟨a - x, Finset.mem_image.mpr
      ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩,
      illuminatesBy_of_mem_intrinsicInterior ha⟩

/-- A terminal vertex with a horizontal edge contributes three half-units.
Vertices already covered from the opposite face require no charge. -/
private theorem budget_terminal_weight_count {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hhor : ∀ x ∈ budgetTerminal K t, BudgetHorizontal K t x) :
    4 * (budgetExceptions K t).ncard + 3 * (budgetTerminal K t).ncard +
      2 * (budgetInternal K t).ncard ≤
      2 * (budgetExternal K t).ncard + 4 * (budgetSparseSet K t).ncard := by
  let X := budgetExceptions K t
  let R := budgetSparseSet K t
  let Z := budgetTerminal K t
  let D := X \ R
  have hX : X.Finite := budget_finite_exceptions hK t
  have hR : R.Finite := hX.subset (fun _ h => h.1)
  have hZ : Z.Finite := budget_terminal_finite hK t
  have hD : D.Finite := hX.subset (fun _ h => h.1)
  have hdisR : Disjoint D R := by
    apply Set.disjoint_left.mpr
    exact fun _ h h' => h.2 h'
  have hdisZ : Disjoint D Z := by
    apply Set.disjoint_left.mpr
    exact fun _ h h' => h.2 h'.1
  have he : D ∪ R = X := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      by_cases hr : x ∈ R
      · exact Or.inr hr
      · exact Or.inl ⟨h, hr⟩
  have hc := Set.ncard_union_eq hdisR hD hR
  rw [he] at hc
  have hsub : D ∪ Z ⊆ budgetExceptions K t := by
    rintro x (h | h)
    · exact h.1
    · exact h.1.1
  have hrest : ∀ x ∈ D ∪ Z, x ∉ Z → ¬ BudgetSparse K t x := by
    intro x hx hn hs
    rcases hx with hx | hx
    · exact hx.2 ⟨hx.1, hs⟩
    · exact hn hx
  have hweight := budget_selected_weight_count hK t (D ∪ Z) Z hsub
    (fun _ h => Or.inr h) hrest 1 le_rfl
    (fun x hx => Or.inl
      (budget_terminal_horizontal_weight hK hd h3 t ht hB hx (hhor x hx)))
  rw [Set.ncard_union_eq hdisZ hD hZ, mul_one] at hweight
  change 4 * X.ncard + 3 * Z.ncard + 2 * (budgetInternal K t).ncard ≤
    2 * (budgetExternal K t).ncard + 4 * R.ncard
  omega

private theorem budget_polygon_horizontal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hhor : ∀ x ∈ budgetTerminal K t, BudgetHorizontal K t x)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  have hsix := budget_terminal_six hK h3 t ht hB hdim
  change affineDim K = affineDim C + 3 at hdim
  have hBi := ((budget_nat_iff B).mp
    (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hpB : affineDim B - 2 = affineDim C := by omega
  rw [hpB] at hBi
  have hpK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ affineDim C * 2 := by
    have he : affineDim K - 2 = affineDim C + 1 := by omega
    rw [he, pow_succ]
  have hlt : affineDim C < affineDim K := by omega
  obtain ⟨U, hu, hU⟩ := budget_relative_half_cost hK hCe hlt ih
  obtain ⟨W, hw, hW, hnon⟩ :=
    budget_opposite_and_nonterminal hK hd h3 t ht hB U hU
  obtain ⟨V, hv, hV⟩ := budget_terminal_cover hK hd t hlt ih
  obtain ⟨L, hl, hL⟩ := budget_individual_terminal_cover hK (by omega) t
  have hv' : 2 * V.card ≤ 12 * 2 ^ affineDim C +
      (budgetInternal K t).ncard := by
    have hmul := Nat.mul_le_mul_right (2 * 2 ^ affineDim C) hsix
    change 2 * V.card ≤ (budgetFiber K t '' budgetTerminal K t).ncard *
      (2 * 2 ^ affineDim C) + (budgetInternal K t).ncard at hv
    omega
  have hcost : ∀ D : Finset E,
      (∀ z ∈ budgetTerminal K t, ∃ v ∈ D, IlluminatesBy K v z) →
      illuminationNumber K + (budgetSparseSet K t).ncard ≤
        illuminationNumber B + W.card + (budgetExceptions K t).ncard + D.card := by
    intro D hD
    apply budget_transfer_with_partial_cover hK hd h3 t ht hB W D hW
    intro z hz
    by_cases hm : z ∈ budgetTerminal K t
    · exact Or.inl (hD z hm)
    · exact Or.inr (hnon z hz hm)
  have hi := hcost V hV
  have hi' := hcost L hL
  have hcount := budget_external_count hK t ht hB
  have hweight := budget_terminal_weight_count hK hd h3 t ht hB hhor
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩

private theorem budget_polygon_no_hor_coord {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    {x : E} (hx : x ∈ budgetSparseSet K t)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    {a b c : E} (ha : a ∈ budgetOut K t x)
    (hall : ∀ y ∈ budgetOut K t x, y = a ∨ y = b ∨ y = c) :
    ∃ p : E →ᵃ[ℝ] ℝ,
      p x = 0 ∧ 0 < p.linear (a - x) ∧
      p.linear (b - x) = 0 ∧ p.linear (c - x) = 0 ∧
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0) ∧
      (∀ z ∈ K, 0 ≤ p z) ∧
      (p '' {z | IsVertex K z}).ncard ≤ 3 := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  set U1 := budgetAdd W (b - x)
  set U := budgetAdd U1 (c - x)
  have hWU1 : W ≤ U1 := budget_add_le W (b - x)
  have hU1U : U1 ≤ U := budget_add_le U1 (c - x)
  have hWU : W ≤ U := hWU1.trans hU1U
  have hbU : b - x ∈ U := hU1U (budget_add_self W (b - x))
  have hcU : c - x ∈ U := budget_add_self U1 (c - x)
  have hUrank : Module.finrank ℝ U ≤ Module.finrank ℝ W + 2 := by
    have h1 := budget_add_rank W (b - x)
    have h2 := budget_add_rank U1 (c - x)
    change Module.finrank ℝ U1 ≤ Module.finrank ℝ W + 1 at h1
    change Module.finrank ℝ U ≤ Module.finrank ℝ U1 + 1 at h2
    omega
  have hother : ∀ y, IsEdgeNeighbor K x y → y ≠ a → y - x ∈ U := by
    intro y hy hya
    by_cases hm : y - x ∈ W
    · exact hWU hm
    rcases hall y ⟨hy, hm⟩ with he | he | he
    · exact (hya he).elim
    · rwa [he]
    · rwa [he]
  have haU : a - x ∉ U := by
    intro hm
    have hspan : vectorSpan ℝ K ≤ U := by
      apply budget_sparse_span hK t hx U
      intro y hy
      by_cases hya : y = a
      · rwa [hya]
      · exact hother y hy hya
    have hle : affineDim K ≤ Module.finrank ℝ U := Submodule.finrank_mono hspan
    change affineDim K = Module.finrank ℝ W + 3 at hdim
    omega
  obtain ⟨l0, hl0U, hl0a⟩ := budget_separate_submodule U (a - x) haU
  let l : E →ₗ[ℝ] ℝ := -l0
  have hlU : ∀ v ∈ U, l v = 0 := fun v hv => by simp [l, hl0U v hv]
  have hla : 0 < l (a - x) := by change 0 < -(l0 (a - x)); linarith
  let p : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l x)
  have hp_apply : ∀ z, p z = l (z - x) := fun z => by
    change l z - l x = l (z - x); rw [map_sub]
  have hp_lin : ∀ v, p.linear v = l v := fun v => by simp [p]
  have hp_nn : ∀ z ∈ K, 0 ≤ p z := by
    intro z hz
    rw [hp_apply]
    apply budget_sparse_test hK t hx l _ z hz
    intro y hy
    by_cases hya : y = a
    · rw [hya]; exact hla.le
    · rw [hlU _ (hother y hy hya)]
  let F := {z ∈ K | p z = 0}
  have hFe : IsExposedFace K F :=
    ⟨fun _ h => h.1, ⟨x, (budget_exception_slack hK t hx.1).1.1, by rw [hp_apply, sub_self, map_zero]⟩,
     p, hp_nn, rfl⟩
  have hFne : F ≠ K := by
    intro he
    have haF : a ∈ F := by rw [he]; exact ha.1.2.1.1
    have h0 := haF.2
    rw [hp_apply] at h0
    linarith
  have hFdim : affineDim F + 1 = affineDim K := by
    have hlt := budget_face_dim_lt hFe hFne
    have hFedges : ∀ y, IsEdgeNeighbor K x y → y ≠ a → y - x ∈ vectorSpan ℝ F := by
      intro y hy hya
      have hxF : x ∈ F := ⟨(budget_exception_slack hK t hx.1).1.1, by rw [hp_apply, sub_self, map_zero]⟩
      have hyF : y ∈ F := ⟨hy.2.1.1, by rw [hp_apply, hlU _ (hother y hy hya)]⟩
      exact budget_difference_mem hxF hyF
    have hspanK : vectorSpan ℝ K ≤ budgetAdd (vectorSpan ℝ F) (a - x) := by
      apply budget_sparse_span hK t hx (budgetAdd (vectorSpan ℝ F) (a - x))
      intro y hy
      by_cases hya : y = a
      · rw [hya]; exact budget_add_self _ _
      · exact budget_add_le _ _ (hFedges y hy hya)
    have h1 := budget_add_rank (vectorSpan ℝ F) (a - x)
    have h2 : affineDim K ≤ Module.finrank ℝ (budgetAdd (vectorSpan ℝ F) (a - x)) :=
      Submodule.finrank_mono hspanK
    change Module.finrank ℝ (budgetAdd (vectorSpan ℝ F) (a - x)) ≤ affineDim F + 1 at h1
    omega
  have hFfac : IsFacet K F := ⟨hFe.1, hFe.2.1, hFne, hFe.2.2, hFdim⟩
  exact ⟨p, by rw [hp_apply, sub_self, map_zero], by rw [hp_lin]; exact hla,
    by rw [hp_lin]; exact hlU _ hbU, by rw [hp_lin]; exact hlU _ hcU,
    fun v hv => by rw [hp_lin]; exact hlU _ (hWU hv), hp_nn, h3 F hFfac p hp_nn rfl⟩

set_option maxHeartbeats 800000 in
private theorem budget_polygon_five_of_no_hor {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    {x : E} (hx : x ∈ budgetTerminal K t)
    (hno : ¬ BudgetHorizontal K t x) :
    (budgetFiber K t '' budgetTerminal K t).ncard ≤ 5 := by
  classical
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  obtain ⟨⟨a, b, hab⟩, ⟨c, hc⟩⟩ := budget_sparse_ends hK h3 t ht hB hx.1
  obtain ⟨F0, hF0⟩ := hx.1.1
  have hxv := IsExposedFace.isVertex_of_isVertex hF0.1.1 hF0.2.2.1
  have hx0 := hF0.2.2.2.1
  have hx1 := hF0.2.2.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv hx0 hx1
  have hall : ∀ y ∈ budgetOut K t x, (y = a ∧ t y = 0) ∨ (y = b ∧ t y = 0) ∨ (y = c ∧ t y = 1) := by
    intro y hy
    rcases hlevels y hy.1.2.1 with he | he | he
    · rcases hab y hy.1 he with h | h
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr (Or.inl ⟨h, he⟩)
    · exact (hno ⟨y, hy, he⟩).elim
    · exact Or.inr (Or.inr ⟨hc y hy.1 he, he⟩)
  have hthird : ∀ u v : E, ∃ y ∈ budgetOut K t x, y ≠ u ∧ y ≠ v := by
    intro u v
    set U1 := budgetAdd W (u - x)
    set U := budgetAdd U1 (v - x)
    have hU : Module.finrank ℝ U ≤ Module.finrank ℝ W + 2 := by
      have h1 := budget_add_rank W (u - x)
      have h2 := budget_add_rank U1 (v - x)
      change Module.finrank ℝ U1 ≤ Module.finrank ℝ W + 1 at h1
      change Module.finrank ℝ U ≤ Module.finrank ℝ U1 + 1 at h2
      omega
    by_contra hn
    have hspan : vectorSpan ℝ K ≤ U := by
      apply budget_sparse_span hK t hx.1 U
      intro y hy
      by_cases hm : y - x ∈ W
      · exact (budget_add_le W (u - x)).trans (budget_add_le _ (v - x)) hm
      by_cases hyu : y = u
      · rw [hyu]; exact budget_add_le _ (v - x) (budget_add_self W (u - x))
      by_cases hyv : y = v
      · rw [hyv]; exact budget_add_self _ (v - x)
      exact (hn ⟨y, ⟨hy, hm⟩, hyu, hyv⟩).elim
    have hle : affineDim K ≤ Module.finrank ℝ U := Submodule.finrank_mono hspan
    change affineDim K = Module.finrank ℝ W + 3 at hdim
    omega
  have ha_info : a ∈ budgetOut K t x ∧ t a = 0 := by
    obtain ⟨y, hy, hyb, hyc⟩ := hthird b c
    rcases hall y hy with ⟨rfl, ht'⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · exact ⟨hy, ht'⟩
    · exact (hyb he).elim
    · exact (hyc he).elim
  have hb_info : b ∈ budgetOut K t x ∧ t b = 0 := by
    obtain ⟨y, hy, hya, hyc⟩ := hthird a c
    rcases hall y hy with ⟨he, _⟩ | ⟨rfl, ht'⟩ | ⟨he, _⟩
    · exact (hya he).elim
    · exact ⟨hy, ht'⟩
    · exact (hyc he).elim
  have hc_info : c ∈ budgetOut K t x ∧ t c = 1 := by
    obtain ⟨y, hy, hya, hyb⟩ := hthird a b
    rcases hall y hy with ⟨he, _⟩ | ⟨he, _⟩ | ⟨rfl, ht'⟩
    · exact (hya he).elim
    · exact (hyb he).elim
    · exact ⟨hy, ht'⟩
  have hall' : ∀ y ∈ budgetOut K t x, y = a ∨ y = b ∨ y = c := fun y hy => by
    rcases hall y hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨pa, hpax, hpaa, hpab, hpac, hpaW, hpa_nn, _⟩ :=
    budget_polygon_no_hor_coord hK h3 t hx.1 hdim ha_info.1 hall'
  obtain ⟨pb, hpbx, hpbb, hpba, hpbc, hpbW, hpb_nn, _⟩ :=
    budget_polygon_no_hor_coord hK h3 t hx.1 hdim hb_info.1
      (fun y hy => by rcases hall' y hy with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
  obtain ⟨pc, hpcx, hpcc, hpca, hpcb, hpcW, hpc_nn, hpc3⟩ :=
    budget_polygon_no_hor_coord hK h3 t hx.1 hdim hc_info.1
      (fun y hy => by rcases hall' y hy with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
  -- Express t.linear on vectorSpan K in terms of pa, pb, pc!
  let q : E →ₗ[ℝ] ℝ :=
    t.linear + (t x / pa.linear (a - x)) • pa.linear +
      (t x / pb.linear (b - x)) • pb.linear -
      ((1 - t x) / pc.linear (c - x)) • pc.linear
  have hq_zero : ∀ v ∈ vectorSpan ℝ K, q v = 0 := by
    have hle : vectorSpan ℝ K ≤ LinearMap.ker q := by
      apply budget_sparse_span hK t hx.1 (LinearMap.ker q)
      intro y hy
      rw [LinearMap.mem_ker]
      by_cases hm : y - x ∈ W
      · have htW := affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ h => h.2) _ hm
        simp only [q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          htW, hpaW _ hm, hpbW _ hm, hpcW _ hm, mul_zero, add_zero, sub_self]
      rcases hall' y ⟨hy, hm⟩ with hya | hyb | hyc
      · rw [hya]
        simp only [q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hpba, hpca, mul_zero, add_zero, sub_zero]
        rw [budget_height_difference t a x, ha_info.2, div_mul_cancel₀ _ hpaa.ne']; ring
      · rw [hyb]
        simp only [q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hpab, hpcb, mul_zero, add_zero, sub_zero]
        rw [budget_height_difference t b x, hb_info.2, div_mul_cancel₀ _ hpbb.ne']; ring
      · rw [hyc]
        simp only [q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hpac, hpbc, mul_zero, add_zero]
        rw [budget_height_difference t c x, hc_info.2, div_mul_cancel₀ _ hpcc.ne']; ring
    exact fun v hv => LinearMap.mem_ker.mp (hle hv)
  -- Any z ∈ budgetTerminal K t with pc z = 0 must lie in budgetFiber K t x!
  have hpc0_fiber : ∀ z ∈ budgetTerminal K t, pc z = 0 → budgetFiber K t z = budgetFiber K t x := by
    intro z hz hpcz
    have hzK := (budget_exception_slack hK t hz.1.1).1.1
    have htz : t z = t x := budget_terminal_height hK h3 t ht hB hx hz
    have hq0 := hq_zero (z - x) (budget_difference_mem hxv.1 hzK)
    have hq0' : (t x / pa.linear (a - x)) * pa z + (t x / pb.linear (b - x)) * pb z = 0 := by
      have htz_lin : t.linear (z - x) = 0 := by rw [budget_height_difference, htz, sub_self]
      have hpaz_lin : pa.linear (z - x) = pa z := by rw [budget_height_difference, hpax, sub_zero]
      have hpbz_lin : pb.linear (z - x) = pb z := by rw [budget_height_difference, hpbx, sub_zero]
      have hpcz_lin : pc.linear (z - x) = 0 := by rw [budget_height_difference, hpcz, hpcx, sub_self]
      simp only [q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        htz_lin, hpaz_lin, hpbz_lin, hpcz_lin, zero_add, mul_zero, sub_zero] at hq0
      exact hq0
    have h1 : 0 ≤ (t x / pa.linear (a - x)) * pa z := mul_nonneg (div_pos hx0 hpaa).le (hpa_nn z hzK)
    have h2 : 0 ≤ (t x / pb.linear (b - x)) * pb z := mul_nonneg (div_pos hx0 hpbb).le (hpb_nn z hzK)
    have hpaz : pa z = 0 := by
      have hm : (t x / pa.linear (a - x)) * pa z = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (div_pos hx0 hpaa).ne'
    have hpbz : pb z = 0 := by
      have hm : (t x / pb.linear (b - x)) * pb z = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left (div_pos hx0 hpbb).ne'
    -- Now z - x ∈ ker pa ∩ ker pb ∩ ker pc ∩ vectorSpan K = W!
    have hKspan : vectorSpan ℝ K ≤ budgetAdd (budgetAdd (budgetAdd W (a - x)) (b - x)) (c - x) := by
      apply budget_sparse_span hK t hx.1
      intro y hy
      by_cases hm : y - x ∈ W
      · exact ((budget_add_le W (a - x)).trans (budget_add_le _ (b - x))).trans (budget_add_le _ (c - x)) hm
      rcases hall' y ⟨hy, hm⟩ with hya | hyb | hyc
      · rw [hya]; exact (budget_add_le _ (b - x)).trans (budget_add_le _ (c - x)) (budget_add_self W (a - x))
      · rw [hyb]; exact budget_add_le _ (c - x) (budget_add_self _ (b - x))
      · rw [hyc]; exact budget_add_self _ (c - x)
    obtain ⟨γ, hγ⟩ := budget_add_cases (hKspan (budget_difference_mem hxv.1 hzK))
    obtain ⟨β, hβ⟩ := budget_add_cases hγ
    obtain ⟨α, hα⟩ := budget_add_cases hβ
    have hdecomp : z - x - α • (a - x) - β • (b - x) - γ • (c - x) ∈ W := by
      simpa only [sub_right_comm] using hα
    have hγ0 : γ = 0 := by
      have h := hpcW _ hdecomp
      have hlinz : pc.linear (z - x) = 0 := by rw [budget_height_difference, hpcz, hpcx, sub_self]
      rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hlinz, hpca, hpcb, mul_zero, mul_zero, sub_zero, sub_zero, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hpcc.ne'
    have hβ0 : β = 0 := by
      have h := hpbW _ hdecomp
      have hlinz : pb.linear (z - x) = 0 := by rw [budget_height_difference, hpbz, hpbx, sub_self]
      rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hlinz, hpba, hpbc, mul_zero, mul_zero, sub_zero, sub_zero, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hpbb.ne'
    have hα0 : α = 0 := by
      have h := hpaW _ hdecomp
      have hlinz : pa.linear (z - x) = 0 := by rw [budget_height_difference, hpaz, hpax, sub_self]
      rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hlinz, hpab, hpac, mul_zero, mul_zero, sub_zero, sub_zero, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hpaa.ne'
    rw [hα0, hβ0, hγ0, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero, sub_zero] at hdecomp
    exact (budget_fiber_eq t hdecomp).symm
  -- Now split budgetTerminal K t into {pc = 0} (≤ 1 fiber) and {pc ≠ 0} (≤ 4 fibers via budget_terminal_level_count)!
  have hpc_var : ∃ v ∈ vectorSpan ℝ K, t.linear v = 0 ∧ pc.linear v ≠ 0 := by
    refine budget_horizontal_variation t pc (ha_info.1.1.2.1.1) hxv.1 (hc_info.1.1.2.1.1)
      (by rw [ha_info.2]; exact hx0.ne) ?_ hpcx ?_
    · have := budget_height_difference pc a x; rw [hpca, hpcx, sub_zero] at this; exact this.symm
    · have := budget_height_difference pc c x; rw [hpcx, sub_zero] at this; rw [← this]; exact hpcc.ne'
  let Spos := {y ∈ budgetTerminal K t | pc y ≠ 0}
  have hfinV := (budget_finite_vertices hK).image pc
  have h0in : (0 : ℝ) ∈ hfinV.toFinset := hfinV.mem_toFinset.mpr ⟨x, hxv, hpcx⟩
  let A := hfinV.toFinset.erase 0
  have hAcard : A.card ≤ 2 := by
    have hle3 : hfinV.toFinset.card ≤ 3 := by
      rw [← Set.ncard_coe_finset, hfinV.coe_toFinset]; exact hpc3
    rw [Finset.card_erase_of_mem h0in]; omega
  have hSpos_le : (budgetFiber K t '' Spos).ncard ≤ 4 := by
    have hle := budget_terminal_level_count hK h3 t ht hB hdim pc hpcW hpc_var
      Spos (fun _ h => h.1) A fun y hy => Finset.mem_erase.mpr
        ⟨hy.2, hfinV.mem_toFinset.mpr ⟨y, (budget_exception_slack hK t hy.1.1.1).1, rfl⟩⟩
    omega
  have hsub : budgetFiber K t '' budgetTerminal K t ⊆
      insert (budgetFiber K t x) (budgetFiber K t '' Spos) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h0 : pc z = 0
    · exact Or.inl (hpc0_fiber z hz h0)
    · exact Or.inr ⟨z, ⟨hz, h0⟩, rfl⟩
  have hfin_pos : (budgetFiber K t '' Spos).Finite :=
    ((budget_terminal_finite hK t).subset (show Spos ⊆ budgetTerminal K t from fun _ h => h.1)).image _
  have hle := Set.ncard_le_ncard hsub (hfin_pos.insert _)
  have hins := Set.ncard_insert_le (budgetFiber K t x) (budgetFiber K t '' Spos)
  omega

/-- When there are at least 5 terminal fibers in quotient dimension 3, the projected
polygon R has at least 5 vertices, so is not a parallelogram and admits 3 relative directions. -/
private theorem budget_polygon_three_directions {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (hlarge : 5 ≤ (budgetFiber K t '' budgetTerminal K t).ncard) :
    ∃ D : Finset E, D.card ≤ 3 ∧
      ∀ y ∈ budgetTerminal K t, ∃ w ∈ D,
        BudgetQuotientInward K (vectorSpan ℝ {z ∈ K | t z = 1}) y w := by
  classical
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  have hneZ : (budgetTerminal K t).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.image_empty, Set.ncard_empty] at hlarge
    omega
  obtain ⟨x, hx⟩ := hneZ
  obtain ⟨F, hF⟩ := hx.1.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hxv := (budget_exception_slack hK t hx.1.1).1
  obtain ⟨⟨b, hb, htb⟩, ⟨c, hc, htc⟩, hlevels⟩ :=
    budget_height_levels hK h3 t ht hB hxv hx0 hx1
  have hmid : ∀ y ∈ budgetTerminal K t, IsVertex K y ∧ t y = t x := fun y hy =>
    ⟨(budget_exception_slack hK t hy.1.1).1, budget_terminal_height hK h3 t ht hB hx hy⟩
  have hWK : W ≤ vectorSpan ℝ K := budget_span_subset (show C ⊆ K from fun _ h => h.1)
  have htW : ∀ v ∈ W, t.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  obtain ⟨U, r, hdis, hr⟩ := budget_complement_representatives W
  let a : E → ℝ := fun z => (t x - 1) / (t z - 1)
  let A : E → E := fun z => if t z = 1 then x else c + a z • (z - c)
  let N : E → E := fun z => x + r (A z - x)
  have hNA : ∀ z, N z - A z ∈ W := fun z => by
    have hm := W.neg_mem (hr (A z - x)).2
    have he : N z - A z = -(A z - x - r (A z - x)) := by dsimp only [N]; abel
    rwa [he]
  have hNU : ∀ z, N z - x ∈ U := fun z => by dsimp only [N]; rw [add_sub_cancel_left]; exact (hr _).1
  have hAK : ∀ z ∈ K, A z - x ∈ vectorSpan ℝ K := fun z hz => by
    dsimp only [A]; split
    · simp
    · have he : c + a z • (z - c) - x = (c - x) + a z • (z - c) := by abel
      rw [he]; exact (vectorSpan ℝ K).add_mem (budget_difference_mem hxv.1 hc.1)
        ((vectorSpan ℝ K).smul_mem _ (budget_difference_mem hc.1 hz))
  have hNK : ∀ z ∈ K, N z - x ∈ vectorSpan ℝ K := fun z hz => by
    have hm := (vectorSpan ℝ K).add_mem (hWK (hNA z)) (hAK z hz)
    simpa only [sub_add_sub_cancel] using hm
  have htA : ∀ z, t (A z) = t x := fun z => by
    dsimp only [A]; split
    · rfl
    · rename_i hn
      rw [budget_affine_step, budget_height_difference, htc]
      have he : a z * (t z - 1) = t x - 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
      rw [he]; ring
  have htN : ∀ z, t (N z) = t x := fun z => by
    have he := htW _ (hNA z); rw [budget_height_difference, htA] at he; exact sub_eq_zero.mp he
  let J := {z | IsVertex K z ∧ t z < 1}
  have hJ : J.Finite := (budget_finite_vertices hK).subset fun _ h => h.1
  let R := convexHull ℝ (N '' J)
  have hR : IsPolytope R := ⟨(hJ.image N).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hNR : ∀ z, IsVertex K z → t z < 1 → N z ∈ R := fun z hz hlt =>
    subset_convexHull ℝ _ ⟨z, ⟨hz, hlt⟩, rfl⟩
  have hRV : ∀ z, IsVertex R z → ∃ y, IsVertex K y ∧ t y < 1 ∧ N y = z := fun _ hz => by
    obtain ⟨y, ⟨hyv, hlt⟩, rfl⟩ := extremePoints_convexHull_subset hz
    exact ⟨y, hyv, hlt, rfl⟩
  have hRU : vectorSpan ℝ R ≤ U := budget_span_of_vertices hR x U fun z hz => by
    obtain ⟨y, _, _, rfl⟩ := hRV z hz; exact hNU y
  have hRK : vectorSpan ℝ R ≤ vectorSpan ℝ K := budget_span_of_vertices hR x _ fun z hz => by
    obtain ⟨y, hy, _, rfl⟩ := hRV z hz; exact hNK y hy.1
  have htR : ∀ z ∈ R, t z = t x := fun z hz =>
    budget_vertex_range hR t (convex_singleton (t x))
      (fun w hw => by obtain ⟨y, _, _, rfl⟩ := hRV w hw; exact htN y) z hz
  have hrank := budget_section_rank t ht U hdis hRU hRK
    (affineMap_linear_eq_zero_of_const_on htR)
  change affineDim R + affineDim C < affineDim K at hrank
  change affineDim K = affineDim C + 3 at hdim
  -- Every y ∈ budgetTerminal K t maps to an exposed vertex N y of R, and distinct fibers give distinct N y!
  have hAy_eq : ∀ y, t y = t x → A y = y := fun y hty => by
    have hty1 : t y ≠ 1 := by rw [hty]; exact hx1.ne
    have hay : a y = 1 := by dsimp only [a]; rw [hty, div_self (sub_ne_zero.mpr hx1.ne)]
    dsimp only [A]; rw [if_neg hty1, hay, one_smul, add_sub_cancel]
  have hN_vert : ∀ y ∈ budgetTerminal K t, IsVertex R (N y) := by
    intro y hy
    obtain ⟨hyv, hty⟩ := hmid y hy
    obtain ⟨l, hlW, hln, hlz⟩ := hy.2
    let py : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l y)
    have hpy_val : ∀ z, py z = l (z - y) := fun z => by change l z - l y = l (z - y); rw [map_sub]
    have hpy_lin : ∀ v, py.linear v = l v := fun v => by simp [py]
    have hpyNA : ∀ z, py (N z) = py (A z) := fun z => by
      have := hlW _ (hNA z); rw [← hpy_lin, budget_height_difference] at this; exact sub_eq_zero.mp this
    have hpy_c : 0 < py c := by
      have hnn := hln c hc.1
      refine lt_of_le_of_ne (by rw [hpy_val]; exact hnn) fun h0 => ?_
      have hcF := hlz c hc.1 (by rw [hpy_val] at h0; exact h0.symm)
      have := htW _ hcF.2; rw [budget_height_difference, htc, hty] at this; linarith
    have hpy_pos_other : ∀ z ∈ J, N z ≠ N y → 0 < py (N z) := by
      intro z ⟨hzv, hlt⟩ hne
      rw [hpyNA]
      rcases hlevels z hzv with h0 | h0 | h0
      · dsimp only [A]; rw [if_neg (by linarith), budget_affine_step, budget_height_difference]
        have ha0 : a z = 1 - t x := by dsimp only [a]; rw [h0]; ring
        rw [ha0]
        have hz_nn : 0 ≤ py z := by rw [hpy_val]; exact hln z hzv.1
        nlinarith
      · rw [hAy_eq z h0]
        refine lt_of_le_of_ne (by rw [hpy_val]; exact hln z hzv.1) fun h0' => ?_
        have hzF := hlz z hzv.1 (by rw [hpy_val] at h0'; exact h0'.symm)
        have hdiffW : N z - N y ∈ W := by
          have heq : N z - N y = (N z - A z) - (N y - A y) + (z - y) := by
            rw [hAy_eq z h0, hAy_eq y hty]; abel
          rw [heq]; exact W.add_mem (W.sub_mem (hNA z) (hNA y)) hzF.2
        have hdiffU : N z - N y ∈ U := by
          have heq : N z - N y = (N z - x) - (N y - x) := by abel
          rw [heq]; exact U.sub_mem (hNU z) (hNU y)
        have h0'' : N z - N y = 0 := Submodule.disjoint_def.mp hdis _ hdiffU hdiffW
        exact hne (sub_eq_zero.mp h0'')
      · linarith
    have hpy_Ny : py (N y) = 0 := by rw [hpyNA, hAy_eq y hty, hpy_val, sub_self, map_zero]
    have hpy_Rnn : ∀ q ∈ R, 0 ≤ py q := by
      apply budget_vertex_range hR py (convex_Ici 0)
      intro q hq; obtain ⟨z, hzv, hlt, rfl⟩ := hRV q hq
      change 0 ≤ py (N z)
      by_cases h : N z = N y
      · rw [h, hpy_Ny]
      · exact (hpy_pos_other z ⟨hzv, hlt⟩ h).le
    have hpy_R0 : ∀ q ∈ R, py q = 0 → q = N y := by
      intro q hq h0
      by_contra hne
      let Fq := {u ∈ R | py u = 0}
      have hFq_exp : IsExposedFace R Fq := ⟨fun _ h => h.1, ⟨q, hq, h0⟩, py, hpy_Rnn, rfl⟩
      have hFqp := IsExposedFace.isPolytope hR hFq_exp
      have hall_v : ∀ w, IsVertex Fq w → w = N y := fun w hw => by
        obtain ⟨z, hzv, hlt, rfl⟩ := hRV w (IsExposedFace.isVertex_of_isVertex hFq_exp hw)
        by_contra hne'
        have := hpy_pos_other z ⟨hzv, hlt⟩ hne'
        linarith [hw.1.2]
      have hq_eq : q ∈ ({N y} : Set E) := by
        have hsubV : Set.extremePoints ℝ Fq ⊆ {N y} := fun w hw => hall_v w hw
        have hq' : q ∈ convexHull ℝ (Set.extremePoints ℝ Fq) := hFqp.eq_convexHull_extremePoints ▸ ⟨hq, h0⟩
        exact (convexHull_min (hsubV.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _) hq' |>
          fun h => by rwa [convexHull_singleton] at h)
      exact hne hq_eq
    refine ⟨hNR y hyv (by rw [hty]; exact hx1), fun q1 hq1 q2 hq2 hseg => ?_⟩
    obtain ⟨s1, s2, hs1, hs2, hs12, hcomb⟩ := hseg
    have hline : py (N y) = s1 * py q1 + s2 * py q2 := by
      have h1 : s1 • q1 + s2 • q2 = AffineMap.lineMap q1 q2 s2 := by
        rw [AffineMap.lineMap_apply_module]; congr 2; linarith
      rw [← hcomb, h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      have h2 : 1 - s2 = s1 := by linarith
      rw [h2]; ring
    rw [hpy_Ny] at hline
    have h1 : py q1 = 0 := by nlinarith [hpy_Rnn q1 hq1, hpy_Rnn q2 hq2]
    exact hpy_R0 q1 hq1 h1
  have hN_card5 : 5 ≤ {q | IsVertex R q}.ncard := by
    have hZfin := budget_terminal_finite hK t
    let Sfib := budgetFiber K t '' budgetTerminal K t
    have hchoose : ∀ F ∈ Sfib, ∃ y ∈ budgetTerminal K t, budgetFiber K t y = F := fun _ h => h
    choose! yF hyF hyFeq using hchoose
    have hinj : Set.InjOn (fun F => N (yF F)) Sfib := by
      intro F1 hF1 F2 hF2 heq
      have h1 := hyF F1 hF1; have h2 := hyF F2 hF2
      have hdiffW : yF F2 - yF F1 ∈ W := by
        have heq' : N (yF F1) = N (yF F2) := heq
        have he : yF F2 - yF F1 = (N (yF F2) - N (yF F1)) - (N (yF F2) - A (yF F2)) + (N (yF F1) - A (yF F1)) := by
          rw [hAy_eq _ (hmid _ h1).2, hAy_eq _ (hmid _ h2).2]; abel
        rw [he, show N (yF F2) - N (yF F1) = 0 from sub_eq_zero.mpr heq'.symm, zero_sub]
        exact W.add_mem (W.neg_mem (hNA _)) (hNA _)
      rw [← hyFeq F1 hF1, ← hyFeq F2 hF2]
      exact budget_fiber_eq t hdiffW
    have hsub : (fun F => N (yF F)) '' Sfib ⊆ {q | IsVertex R q} := by
      rintro _ ⟨F, hF, rfl⟩; exact hN_vert _ (hyF F hF)
    have hle := Set.ncard_le_ncard hsub (budget_finite_vertices hR)
    rw [hinj.ncard_image] at hle
    change 5 ≤ Sfib.ncard at hlarge
    omega
  -- Hence affineDim R = 2 and ¬ IsParallelotope R!
  have hR_not_box : ¬ IsParallelotope R := by
    intro ⟨eR, heR_inj, heR_img⟩
    have hsub : {q | IsVertex R q} ⊆ (fun σ : Fin (affineDim R) → Bool => eR (fun i => if σ i then 1 else 0)) '' Set.univ := by
      intro q hq
      have hqR : q ∈ eR '' unitCube (affineDim R) := (Set.ext_iff.mp heR_img q).mpr hq.1
      obtain ⟨u, hu, rfl⟩ := hqR
      have hu01 : ∀ i, u i = 0 ∨ u i = 1 := fun i => by
        by_contra! hne
        have h0 : 0 < u i := lt_of_le_of_ne (hu i).1 (Ne.symm hne.1)
        have h1 : u i < 1 := lt_of_le_of_ne (hu i).2 hne.2
        let δ := min (u i) (1 - u i)
        have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
        let u1 := Function.update u i (u i - δ)
        let u2 := Function.update u i (u i + δ)
        have hu1 : u1 ∈ unitCube (affineDim R) := fun k => by
          by_cases hk : k = i
          · subst hk; simp only [u1, Function.update_self, Set.mem_Icc]
            exact ⟨by linarith [min_le_left (u k) (1 - u k)], by linarith⟩
          · simp only [u1, Function.update_of_ne hk]; exact hu k
        have hu2 : u2 ∈ unitCube (affineDim R) := fun k => by
          by_cases hk : k = i
          · subst hk; simp only [u2, Function.update_self, Set.mem_Icc]
            exact ⟨by linarith, by linarith [min_le_right (u k) (1 - u k)]⟩
          · simp only [u2, Function.update_of_ne hk]; exact hu k
        have hseg : eR u ∈ openSegment ℝ (eR u1) (eR u2) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          have hline : AffineMap.lineMap u1 u2 (1 / 2 : ℝ) = u := by
            ext k; by_cases hk : k = i
            · subst hk; simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, u2, Function.update_self]; ring
            · simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, u2, Function.update_of_ne hk]; ring
          have hm := congrArg eR hline
          rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at hm
          norm_num at hm; exact hm
        have heq := hq.2 ((Set.ext_iff.mp heR_img _).mp ⟨u1, hu1, rfl⟩)
          ((Set.ext_iff.mp heR_img _).mp ⟨u2, hu2, rfl⟩) hseg
        have hu_eq := heR_inj heq
        have hki := congrFun hu_eq i; simp only [u1, Function.update_self] at hki; linarith
      refine ⟨fun i => decide (u i = 1), Set.mem_univ _, ?_⟩
      change eR (fun i => if decide (u i = 1) then 1 else 0) = eR u
      congr 1; ext i; rcases hu01 i with h | h <;> simp [h]
    have hle := Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
    have himg := Set.ncard_image_le (f := fun σ : Fin (affineDim R) → Bool => eR (fun i => if σ i then 1 else 0)) (Set.toFinite Set.univ)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at himg
    have hpow : 2 ^ affineDim R ≤ 4 := by
      have : affineDim R ≤ 2 := by omega
      calc 2 ^ affineDim R ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) this
        _ = 4 := by norm_num
    omega
  have hR_dim2 : affineDim R = 2 := by
    by_contra hne
    have hle1 : affineDim R ≤ 1 := by omega
    by_cases h0 : affineDim R = 0
    · obtain ⟨q0, hq0⟩ := (show R.Nonempty from ⟨N x, hNR x hxv hx1⟩)
      have hsub : {q | IsVertex R q} ⊆ {q0} := fun q hq => by
        by_contra hne'
        have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (budget_difference_mem hq0 hq.1)))
        rw [finrank_span_singleton (sub_ne_zero.mpr hne')] at h1
        change 1 ≤ affineDim R at h1; omega
      have := Set.ncard_le_ncard hsub (Set.finite_singleton q0)
      rw [Set.ncard_singleton] at this; omega
    · have h1 : affineDim R = 1 := by omega
      have hbox1 : IsParallelotope R := by
        -- Every 1D polytope is an affine image of [0, 1]!
        have hVfin := budget_finite_vertices hR
        have hVne : hVfin.toFinset.Nonempty := by
          obtain ⟨q0, hq0⟩ : {q | IsVertex R q}.Nonempty := by
            by_contra hem; rw [Set.not_nonempty_iff_eq_empty.mp hem, Set.ncard_empty] at hN_card5; omega
          exact ⟨q0, hVfin.mem_toFinset.mpr hq0⟩
        let b1 : Module.Basis (Fin 1) ℝ (vectorSpan ℝ R) := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ R) h1
        let f1 : E →ᵃ[ℝ] ℝ :=
          let proj1 : E →ₗ[ℝ] vectorSpan ℝ R :=
            (vectorSpan ℝ R).projectionOnto (exists_isCompl (vectorSpan ℝ R)).choose (exists_isCompl (vectorSpan ℝ R)).choose_spec
          ((LinearMap.proj (0 : Fin 1)).comp (b1.equivFun.toLinearMap.comp proj1)).toAffineMap
        obtain ⟨uMin, huMin, hmin_le⟩ := Finset.exists_min_image hVfin.toFinset f1 hVne
        obtain ⟨uMax, huMax, hmax_le⟩ := Finset.exists_max_image hVfin.toFinset f1 hVne
        have hVsub : {q | IsVertex R q} ⊆ {uMin, uMax} := fun q hq => by
          have hqM := hVfin.mem_toFinset.mpr hq
          have hlo := hmin_le q hqM; have hhi := hmax_le q hqM
          have hlin_inj : ∀ a ∈ R, ∀ b ∈ R, f1 a = f1 b → a = b := fun a ha b hb hab => by
            have hd' : a - b ∈ vectorSpan ℝ R := budget_difference_mem hb ha
            have h0' : f1.linear (a - b) = 0 := by rw [budget_height_difference, hab, sub_self]
            have hp : (vectorSpan ℝ R).projectionOnto (exists_isCompl (vectorSpan ℝ R)).choose
                (exists_isCompl (vectorSpan ℝ R)).choose_spec (a - b) = ⟨a - b, hd'⟩ :=
              Submodule.projectionOnto_apply_left (exists_isCompl (vectorSpan ℝ R)).choose_spec ⟨a - b, hd'⟩
            have hcoord : b1.equivFun ⟨a - b, hd'⟩ 0 = 0 := by
              change b1.equivFun ((vectorSpan ℝ R).projectionOnto _ _ (a - b)) 0 = 0 at h0'
              rwa [hp] at h0'
            have he0 : b1.equivFun ⟨a - b, hd'⟩ = 0 := by ext i; rw [Fin.eq_zero i]; exact hcoord
            have hsub0 : (⟨a - b, hd'⟩ : vectorSpan ℝ R) = 0 := by
              have := congrArg b1.equivFun.symm he0
              rwa [LinearEquiv.symm_apply_apply, map_zero] at this
            exact sub_eq_zero.mp (congrArg Subtype.val hsub0)
          rcases hlo.eq_or_lt with heq | hlt1
          · exact Or.inl (hlin_inj q hq.1 uMin (hVfin.mem_toFinset.mp huMin).1 heq.symm)
          rcases hhi.eq_or_lt with heq | hlt2
          · exact Or.inr (hlin_inj q hq.1 uMax (hVfin.mem_toFinset.mp huMax).1 heq)
          · exfalso
            let s := (f1 q - f1 uMin) / (f1 uMax - f1 uMin)
            have hs0 : 0 < s := div_pos (by linarith) (by linarith)
            have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            let mid := (1 - s) • uMin + s • uMax
            have hmidR : mid ∈ R := hR.convex (hVfin.mem_toFinset.mp huMin).1 (hVfin.mem_toFinset.mp huMax).1 (by linarith) hs0.le (by ring)
            have hfmid : f1 mid = f1 q := by
              have hl : mid = AffineMap.lineMap uMin uMax s := by rw [AffineMap.lineMap_apply_module]
              rw [hl, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
              dsimp only [s]; field_simp [show f1 uMax - f1 uMin ≠ 0 by linarith]; ring
            have hq_mid : q = mid := hlin_inj q hq.1 mid hmidR hfmid.symm
            have hseg : q ∈ openSegment ℝ uMin uMax := ⟨1 - s, s, by linarith, hs0, by ring, hq_mid.symm⟩
            have heq := hq.2 (hVfin.mem_toFinset.mp huMin).1 (hVfin.mem_toFinset.mp huMax).1 hseg
            rw [heq] at hlt1; linarith
        have hle := Set.ncard_le_ncard hVsub (Set.toFinite ({uMin, uMax} : Set E))
        have h2 : ({uMin, uMax} : Set E).ncard ≤ 2 := by
          rw [show ({uMin, uMax} : Set E) = ↑({uMin, uMax} : Finset E) by simp, Set.ncard_coe_finset]
          exact Finset.card_le_two
        omega
      exact hR_not_box hbox1
  -- By lemma_2_1, illuminationNumber R ≤ 3, so R admits a relative cover D of size ≤ 3!
  have hiR : illuminationNumber R ≤ 3 := lemma_2_1 hR hR_dim2 hR_not_box
  obtain ⟨D0, hD0_card, hD0_illum⟩ :=
    exists_finset_illuminates_of_illuminationNumber (hR.isConvexBody ⟨N x, hNR x hxv hx1⟩) (by omega)
  obtain ⟨D, hD_card, hD_rel⟩ := budget_relative_of_illuminates hR hD0_illum (by omega) (hD0_card.le.trans hiR)
  refine ⟨D, hD_card, fun y hy => ?_⟩
  obtain ⟨hyv, hty⟩ := hmid y hy
  obtain ⟨w, hw, hwR, hwy⟩ := hD_rel (N y) (hNR y hyv (by rw [hty]; exact hx1))
  refine ⟨w, hw, hRK hwR, ?_⟩
  intro p hnn hpy hpos hpW
  have hpNA : ∀ z, p (N z) = p (A z) := fun z => by
    have he := hpW _ (hNA z); rw [budget_height_difference] at he; exact sub_eq_zero.mp he
  have hpNy : p (N y) = 0 := by rw [hpNA, hAy_eq y hty, hpy]
  have hpA : ∀ z, t z ≠ 1 → p (A z) = p c + a z * (p z - p c) := fun z hn => by
    dsimp only [A]; rw [if_neg hn, budget_affine_step, budget_height_difference]
  have ha0 : ∀ z, t z = 0 → a z = 1 - t x := fun z hz => by dsimp only [a]; rw [hz]; ring
  have ham : ∀ z, t z = t x → a z = 1 := fun z hz => by dsimp only [a]; rw [hz, div_self (sub_ne_zero.mpr hx1.ne)]
  have hpc := hnn c hc.1
  have hpR : ∀ z ∈ R, p (N y) ≤ p z := by
    rw [hpNy]
    apply budget_vertex_range hR p (convex_Ici 0)
    intro z hz; obtain ⟨v, hv, hlt, rfl⟩ := hRV z hz
    change 0 ≤ p (N v)
    rw [hpNA]
    rcases hlevels v hv with he | he | he
    · rw [hpA v (by linarith), ha0 v he]; nlinarith [hnn v hv.1, hx0, hx1]
    · rw [hpA v (by linarith), ham v he]; linarith [hnn v hv.1]
    · linarith
  have hex : ∃ z ∈ R, p (N y) < p z := by
    rw [hpNy]
    by_cases hcpos : 0 < p c
    · refine ⟨N b, hNR b hb (by rw [htb]; norm_num), ?_⟩
      rw [hpNA, hpA b (by linarith), ha0 b htb]; nlinarith [hnn b hb.1, hx0, hx1]
    · have hpc0 : p c = 0 := le_antisymm (le_of_not_gt hcpos) hpc
      have hexv : ∃ z, IsVertex K z ∧ 0 < p z := by
        by_contra! hn
        have hle := budget_vertex_range hK p (convex_Iic 0) hn
        obtain ⟨z, hz, hpz⟩ := hpos; have hlez : p z ≤ 0 := hle z hz; linarith
      obtain ⟨z, hz, hpz⟩ := hexv
      have htz : t z ≠ 1 := fun he => by
        have hm := hpW _ (budget_difference_mem (F := C) ⟨hc.1, htc⟩ ⟨hz.1, he⟩)
        rw [budget_height_difference, hpc0, sub_zero] at hm; linarith
      have hlt : t z < 1 := lt_of_le_of_ne (budget_range_bounds ht z hz.1).2 htz
      have haz : 0 < a z := by
        rcases hlevels z hz with he | he | he
        · rw [ha0 z he]; exact sub_pos.mpr hx1
        · rw [ham z he]; exact zero_lt_one
        · exact (htz he).elim
      refine ⟨N z, hNR z hz hlt, ?_⟩
      rw [hpNA, hpA z htz, hpc0, sub_zero, zero_add]; exact mul_pos haz hpz
  exact budget_positive_slope hwy p hpR hex

set_option maxHeartbeats 1200000 in
private theorem budget_polygon_five_bound {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (hk2 : 2 ≤ affineDim {z ∈ K | t z = 1})
    (hCn : ¬ IsParallelotope {z ∈ K | t z = 1})
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hfive : (budgetFiber K t '' budgetTerminal K t).ncard = 5)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  set B := {z ∈ K | t z = 0}
  set C := {z ∈ K | t z = 1}
  set W := vectorSpan ℝ C
  set k := affineDim C
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  have hCp : IsPolytope C := IsExposedFace.isPolytope hK hCe
  have hCbody : IsConvexBody C := hCp.isConvexBody hCe.2.1
  have hBi := ((budget_nat_iff B).mp (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hpB : affineDim B - 2 = k := by omega
  rw [hpB] at hBi
  have hpK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ k * 2 := by
    have he : affineDim K - 2 = k + 1 := by omega
    rw [he, pow_succ]
  have hpC : (2 : ℕ) ^ k = 2 ^ (k - 2) * 4 := by
    calc (2 : ℕ) ^ k = 2 ^ (k - 2 + 2) := by rw [Nat.sub_add_cancel hk2]
      _ = _ := by rw [pow_add]; norm_num
  have hCi := ((budget_nat_iff C).mp (ih C hCe (by omega) hk2 hCn)).1
  -- Relative cover of C with size 4 * U.card ≤ 3 * 2^k + 2 * T_C!
  obtain ⟨U0, hU0c, hU0i⟩ := exists_finset_illuminates_of_illuminationNumber hCbody (by omega)
  have hU0_pos : 1 ≤ illuminationNumber C := by
    obtain ⟨c0, hc0⟩ := hCbody.intrinsicFrontier_nonempty (by omega)
    obtain ⟨u0, hu0, _⟩ := hU0i c0 hc0
    have hpos : 0 < U0.card := Finset.card_pos.mpr ⟨u0, Finset.mem_coe.mp hu0⟩
    omega
  obtain ⟨U, hUc, hUrel⟩ := budget_relative_of_illuminates hCp hU0i hU0_pos hU0c.le
  obtain ⟨WC, hWCc, hWC, hnon⟩ := budget_opposite_and_nonterminal hK hd h3 t ht hB U hUrel
  have hWC_bound : 4 * WC.card ≤ 3 * 2 ^ k + 2 * triangularTwoFaceCount C := by
    change 2 * illuminationNumber C ≤ 6 * 2 ^ (k - 2) + triangularTwoFaceCount C at hCi
    rw [hpC]; omega
  have hClt : affineDim {z ∈ K | t z = 1} < affineDim K := by change k < affineDim K; omega
  -- Construct a cover V of budgetTerminal K t with 4 * V.card ≤ 18 * 2^k + 2 * (budgetInternal K t).ncard!
  have hZfin := budget_terminal_finite hK t
  have hSfin := hZfin.image (budgetFiber K t)
  let S := hSfin.toFinset
  have hScoe : (S : Set (Set E)) = budgetFiber K t '' budgetTerminal K t := hSfin.coe_toFinset
  have hScard : S.card = 5 := by rw [← Set.ncard_coe_finset, hScoe]; exact hfive
  have hTfin : (budgetInternal K t).Finite := (budget_external_finite hK t).subset fun _ h => h.1
  -- Per-fiber refined cover bound: 4 * V_F.card ≤ (if k-box then 4 else 3) * 2^k + 2 * T_F!
  have hfib_one : ∀ F ∈ S,
      ∃ V : Finset E,
        4 * V.card ≤ (if IsParallelotope F ∧ affineDim F = k then 4 else 3) * 2 ^ k +
          2 * triangularTwoFaceCount F ∧
        ∀ z, IsVertex K z → z ∈ F → ∃ v ∈ V, IlluminatesBy K v z := by
    intro F hF
    have hFm : F ∈ budgetFiber K t '' budgetTerminal K t := hScoe ▸ hF
    obtain ⟨x, hx, rfl⟩ := hFm
    obtain ⟨hFe, hFfront, hFdim⟩ := budget_terminal_face hK t hClt hx
    change affineDim (budgetFiber K t x) ≤ k at hFdim
    have hFp := IsExposedFace.isPolytope hK hFe
    by_cases h0 : affineDim (budgetFiber K t x) = 0
    · obtain ⟨V, hv, hV⟩ := budget_zero_dim_cover (hK.isConvexBody (nonempty_of_one_le_affineDim (by omega))) hFe.2.1 h0
      have hpos2 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      have hne_k : ¬ (IsParallelotope (budgetFiber K t x) ∧ affineDim (budgetFiber K t x) = k) := by omega
      rw [if_neg hne_k]; exact ⟨V, by omega, hV⟩
    by_cases h1 : affineDim (budgetFiber K t x) = 1
    · obtain ⟨V, hv, hV⟩ := budget_small_face_cover (hK.isConvexBody (nonempty_of_one_le_affineDim (by omega))) h1.le
      have hpos2 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      have hne_k : ¬ (IsParallelotope (budgetFiber K t x) ∧ affineDim (budgetFiber K t x) = k) := by omega
      rw [if_neg hne_k]; exact ⟨V, by omega, hV⟩
    have hF2 : 2 ≤ affineDim (budgetFiber K t x) := by omega
    by_cases hbox_k : IsParallelotope (budgetFiber K t x) ∧ affineDim (budgetFiber K t x) = k
    · rw [if_pos hbox_k]
      obtain ⟨V, hv, hV⟩ := budget_general_face_cover hK (by omega) hFe hFfront (by omega) ih
      rw [hbox_k.2] at hv
      exact ⟨V, by omega, hV⟩
    · rw [if_neg hbox_k]
      by_cases hlt : affineDim (budgetFiber K t x) < k
      · obtain ⟨V, hv, hV⟩ := budget_general_face_cover hK (by omega) hFe hFfront (by omega) ih
        have hpow : 2 * 2 ^ affineDim (budgetFiber K t x) ≤ 2 ^ k := by
          calc 2 * 2 ^ affineDim (budgetFiber K t x) = 2 ^ (affineDim (budgetFiber K t x) + 1) := by rw [pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨V, by omega, hV⟩
      · have heq_k : affineDim (budgetFiber K t x) = k := by omega
        have hnot_box : ¬ IsParallelotope (budgetFiber K t x) := fun hb => hbox_k ⟨hb, heq_k⟩
        have hbound := ((budget_nat_iff _).mp (ih _ hFe (by omega) hF2 hnot_box)).1
        rw [heq_k] at hbound
        obtain ⟨U1, hU1c, hU1i⟩ := exists_finset_illuminates_of_illuminationNumber (hFp.isConvexBody hFe.2.1) (by omega)
        have hempty : IlluminatesSet K (U1 : Set E) ∅ := fun _ hz => hz.elim
        obtain ⟨V, hv, hV, _⟩ := lemma_2_2 (hK.isConvexBody (nonempty_of_one_le_affineDim (by omega)))
          hFe hFfront isCompact_empty (Set.empty_subset _) (Or.inl ⟨by omega, hU1i⟩) hempty
        exact ⟨V, by omega, fun z _ hz => hV z hz⟩
  -- Helper: inductively sum hfib_one over any subset S' ⊆ S tracking box vs non-box count and internal triangles!
  have hfib_sum : ∀ S' : Finset (Set E), S' ⊆ S →
      ∀ T : Set (Set E), T.Finite → (∀ F ∈ S', budgetTriangles F ⊆ T) →
      ∃ V : Finset E,
        4 * V.card ≤ 4 * (S'.filter fun F => IsParallelotope F ∧ affineDim F = k).card * 2 ^ k +
          3 * (S'.filter fun F => ¬ (IsParallelotope F ∧ affineDim F = k)).card * 2 ^ k +
          2 * T.ncard ∧
        ∀ F ∈ S', ∀ z, IsVertex K z → z ∈ F → ∃ v ∈ V, IlluminatesBy K v z := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => intro _ _ _ _; exact ⟨∅, by simp, by simp⟩
    | insert F S' hFnot ihS =>
      intro hsub T hTf hTsub
      have hFS : F ∈ S := hsub (Finset.mem_insert_self F S')
      have hS'sub : S' ⊆ S := (Finset.subset_insert F S').trans hsub
      obtain ⟨VF, hVFc, hVF⟩ := hfib_one F hFS
      let T' := T \ budgetTriangles F
      have hT'f : T'.Finite := hTf.subset fun _ h => h.1
      have hT'sub : ∀ G ∈ S', budgetTriangles G ⊆ T' := by
        intro G hG Q hQ
        refine ⟨hTsub G (Finset.mem_insert_of_mem hG) hQ, fun hQF => ?_⟩
        obtain ⟨xF, hxF, hFeq⟩ := (hScoe ▸ hFS : F ∈ budgetFiber K t '' budgetTerminal K t)
        obtain ⟨xG, hxG, hGeq⟩ := (hScoe ▸ hS'sub hG : G ∈ budgetFiber K t '' budgetTerminal K t)
        have hdisj : Disjoint F G := by
          apply Set.disjoint_left.mpr
          intro z hzF hzG
          rw [← hFeq] at hzF; rw [← hGeq] at hzG
          have hdiff : xG - xF ∈ W := by
            have := W.sub_mem hzF.2 hzG.2
            simpa only [sub_sub_sub_cancel_left] using this
          exact hFnot (by
            have hFG : F = G := by rw [← hFeq, ← hGeq]; exact budget_fiber_eq t hdiff
            rwa [hFG])
        obtain ⟨q0, hq0⟩ := hQ.1.1.2.1
        exact Set.disjoint_left.mp hdisj (hQF.1.1.1 hq0) (hQ.1.1.1 hq0)
      obtain ⟨VS', hVS'c, hVS'⟩ := ihS hS'sub T' hT'f hT'sub
      have hTsplit : triangularTwoFaceCount F + T'.ncard = T.ncard := by
        have hFT : budgetTriangles F ⊆ T := hTsub F (Finset.mem_insert_self F S')
        have hFfin : (budgetTriangles F).Finite := hTf.subset hFT
        have hdis : Disjoint (budgetTriangles F) T' := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
        have hu : budgetTriangles F ∪ T' = T := by
          ext Q; constructor
          · rintro (h | h); exact hFT h; exact h.1
          · intro h; by_cases hF' : Q ∈ budgetTriangles F; exact Or.inl hF'; exact Or.inr ⟨h, hF'⟩
        change (budgetTriangles F).ncard + T'.ncard = T.ncard
        rw [← Set.ncard_union_eq hdis hFfin hT'f, hu]
      refine ⟨VF ∪ VS', ?_, fun G hG z hz hzG => ?_⟩
      · have hcu := Finset.card_union_le VF VS'
        by_cases hbk : IsParallelotope F ∧ affineDim F = k
        · rw [if_pos hbk] at hVFc
          have hf1 : ((insert F S').filter fun G => IsParallelotope G ∧ affineDim G = k).card =
              (S'.filter fun G => IsParallelotope G ∧ affineDim G = k).card + 1 := by
            rw [Finset.filter_insert, if_pos hbk, Finset.card_insert_of_notMem (by simp [hFnot])]
          have hf2 : ((insert F S').filter fun G => ¬ (IsParallelotope G ∧ affineDim G = k)).card =
              (S'.filter fun G => ¬ (IsParallelotope G ∧ affineDim G = k)).card := by
            rw [Finset.filter_insert, if_neg (not_not.mpr hbk)]
          rw [hf1, hf2]; nlinarith
        · rw [if_neg hbk] at hVFc
          have hf1 : ((insert F S').filter fun G => IsParallelotope G ∧ affineDim G = k).card =
              (S'.filter fun G => IsParallelotope G ∧ affineDim G = k).card := by
            rw [Finset.filter_insert, if_neg hbk]
          have hf2 : ((insert F S').filter fun G => ¬ (IsParallelotope G ∧ affineDim G = k)).card =
              (S'.filter fun G => ¬ (IsParallelotope G ∧ affineDim G = k)).card + 1 := by
            rw [Finset.filter_insert, if_pos hbk, Finset.card_insert_of_notMem (by simp [hFnot])]
          rw [hf1, hf2]; nlinarith
      · rcases Finset.mem_insert.mp hG with rfl | hG'
        · obtain ⟨v, hv, hvz⟩ := hVF z hz hzG
          exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvz⟩
        · obtain ⟨v, hv, hvz⟩ := hVS' G hG' z hz hzG
          exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvz⟩
  have hS_int : ∀ F ∈ S, budgetTriangles F ⊆ budgetInternal K t := fun F hF => by
    obtain ⟨x, hx, rfl⟩ := (hScoe ▸ hF : F ∈ budgetFiber K t '' budgetTerminal K t)
    exact budget_fiber_internal hK t hx.1 (budget_terminal_face hK t hClt hx).1
  -- Build the cover V of all terminal vertices with 4 * V.card ≤ 18 * 2^k + 2 * (budgetInternal K t).ncard!
  have hVex : ∃ V : Finset E,
      4 * V.card ≤ 18 * 2 ^ k + 2 * (budgetInternal K t).ncard ∧
      ∀ z ∈ budgetTerminal K t, ∃ v ∈ V, IlluminatesBy K v z := by
    let S_box := S.filter fun F => IsParallelotope F ∧ affineDim F = k
    let S_non := S.filter fun F => ¬ (IsParallelotope F ∧ affineDim F = k)
    have hSsplit : S_box.card + S_non.card = 5 := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun F => IsParallelotope F ∧ affineDim F = k)
      change S_box.card + S_non.card = S.card at h
      omega
    by_cases hnon2 : 2 ≤ S_non.card
    · obtain ⟨V, hVc, hV⟩ := hfib_sum S Finset.Subset.rfl (budgetInternal K t) hTfin hS_int
      refine ⟨V, ?_, fun z hz => ?_⟩
      · change 4 * V.card ≤ 4 * S_box.card * 2 ^ k + 3 * S_non.card * 2 ^ k + 2 * (budgetInternal K t).ncard at hVc
        have h18 : 4 * S_box.card + 3 * S_non.card ≤ 18 := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ k) h18
        rw [Nat.add_mul] at hmul
        omega
      · have hFm : budgetFiber K t z ∈ S := by
          change budgetFiber K t z ∈ (S : Set (Set E)); rw [hScoe]; exact ⟨z, hz, rfl⟩
        have hzv := (budget_exception_slack hK t hz.1.1).1
        exact hV _ hFm z hzv ⟨hzv.1, by simp⟩
    · -- S_non.card ≤ 1, so 4 ≤ S_box.card! Use 3 directions from budget_polygon_three_directions + Pigeonhole!
      have hbox4 : 4 ≤ S_box.card := by omega
      obtain ⟨D, hDc, hD⟩ := budget_polygon_three_directions hK h3 t ht hB hdim (by omega)
      have hchoose_x : ∀ F ∈ S_box, ∃ x ∈ budgetTerminal K t, budgetFiber K t x = F := fun F hF => by
        have hFm : F ∈ (S : Set (Set E)) := (Finset.mem_filter.mp hF).1
        rwa [hScoe] at hFm
      choose! xF hxF hxFeq using hchoose_x
      have hchoose_w : ∀ F ∈ S_box, ∃ w ∈ D, BudgetQuotientInward K W (xF F) w := fun F hF =>
        hD (xF F) (hxF F hF)
      choose! wF hwFD hwFin using hchoose_w
      have hpair : ∃ F1 ∈ S_box, ∃ F2 ∈ S_box, F1 ≠ F2 ∧ wF F1 = wF F2 := by
        by_contra! hinj
        have hle := Finset.card_le_card_of_injOn wF (fun F hF => hwFD F hF)
          (fun F1 hF1 F2 hF2 heq => by by_contra hne; exact hinj F1 hF1 F2 hF2 hne heq)
        omega
      obtain ⟨F1, hF1, F2, hF2, h12, hw_eq⟩ := hpair
      have hF1_S : F1 ∈ S := (Finset.mem_filter.mp hF1).1
      have hF2_S : F2 ∈ S := (Finset.mem_filter.mp hF2).1
      have hF1_bk := (Finset.mem_filter.mp hF1).2
      have hF2_bk := (Finset.mem_filter.mp hF2).2
      have hF1_e := budget_terminal_face hK t hClt (hxF F1 hF1)
      have hF2_e := budget_terminal_face hK t hClt (hxF F2 hF2)
      rw [hxFeq F1 hF1] at hF1_e; rw [hxFeq F2 hF2] at hF2_e
      have hfib_leW : ∀ x0 : E, vectorSpan ℝ (budgetFiber K t x0) ≤ W := fun x0 => by
        unfold vectorSpan
        apply Submodule.span_le.mpr
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ W
        simpa only [sub_sub_sub_cancel_right] using W.sub_mem ha.2 hb.2
      have hF1_W : vectorSpan ℝ F1 = W :=
        Submodule.eq_of_le_of_finrank_eq
          (hxFeq F1 hF1 ▸ hfib_leW (xF F1)) hF1_bk.2
      have hF2_W : vectorSpan ℝ F2 = W :=
        Submodule.eq_of_le_of_finrank_eq
          (hxFeq F2 hF2 ▸ hfib_leW (xF F2)) hF2_bk.2
      obtain ⟨U12, hU12c, hU12_1, hU12_2⟩ :=
        budget_two_boxes_common_cover hk2 (rfl : Module.finrank ℝ W = k)
          (IsExposedFace.isPolytope hK hF1_e.1) (IsExposedFace.isPolytope hK hF2_e.1)
          hF1_bk.1 hF2_bk.1 hF1_bk.2 hF2_bk.2 hF1_W hF2_W
      -- Lift U12 against {w0} to cover F1 ∪ F2 with ≤ 2^k lights!
      let w0 := wF F1
      have hw0_in1 : ∀ z ∈ F1, BudgetQuotientInward K W z w0 := fun z hz => by
        have hdiff : z - xF F1 ∈ W := by rw [← hxFeq F1 hF1] at hz; exact hz.2
        have h0 := hwFin F1 hF1
        refine ⟨h0.1, fun p hnn hpz hpos hpW => h0.2 p hnn ?_ hpos hpW⟩
        have := hpW _ hdiff; rw [budget_height_difference, hpz, zero_sub, neg_eq_zero] at this; exact this
      have hw0_in2 : ∀ z ∈ F2, BudgetQuotientInward K W z w0 := fun z hz => by
        have hdiff : z - xF F2 ∈ W := by rw [← hxFeq F2 hF2] at hz; exact hz.2
        have h0 := hw_eq ▸ hwFin F2 hF2
        refine ⟨h0.1, fun p hnn hpz hpos hpW => h0.2 p hnn ?_ hpos hpW⟩
        have := hpW _ hdiff; rw [budget_height_difference, hpz, zero_sub, neg_eq_zero] at this; exact this
      -- Build a single lifted cover V12 of F1 ∪ F2 of size ≤ U12.card ≤ 2^k!
      obtain ⟨P, hP, hPrange, hPrep⟩ := budget_finite_tests hK (by omega)
      -- Pick ε > 0 small enough that for every φ ∈ P and u ∈ U12:
      -- if φ.linear u > 0 then φ.linear u + ε * φ.linear w0 > 0!
      let ratio : (E →ᵃ[ℝ] ℝ) × E → ℝ := fun a =>
        if 0 < a.1.linear a.2 then |a.1.linear w0| / a.1.linear a.2 else 0
      obtain ⟨M0, hM0⟩ := ((hP.prod U12.finite_toSet).image ratio).bddAbove
      let ε : ℝ := (max M0 0 + 1)⁻¹
      have hε_pos : 0 < ε := inv_pos.mpr (by linarith [le_max_right M0 (0 : ℝ)])
      have hε_small : ∀ φ ∈ P, ∀ u ∈ U12, 0 < φ.linear u → 0 < φ.linear u + ε * φ.linear w0 := by
        intro φ hφ u hu hpos
        have hle : ratio (φ, u) ≤ M0 := hM0 ⟨(φ, u), ⟨hφ, hu⟩, rfl⟩
        dsimp only [ratio] at hle; rw [if_pos hpos] at hle
        have hmul := (div_le_iff₀ hpos).mp hle
        have hden : 0 < max M0 0 + 1 := by linarith [le_max_right M0 (0 : ℝ)]
        have h1 : |φ.linear w0| < (max M0 0 + 1) * φ.linear u := by
          have := le_max_left M0 (0 : ℝ); nlinarith
        have h2 : ε * |φ.linear w0| < φ.linear u := by dsimp only [ε]; rwa [inv_mul_lt_iff₀ hden]
        have h3 : -|φ.linear w0| ≤ φ.linear w0 := neg_abs_le _
        nlinarith
      let V12 : Finset E := U12.image fun u => u + ε • w0
      have hV12c : V12.card ≤ 2 ^ k := Finset.card_image_le.trans hU12c
      have hV12_cov : ∀ (F : Set E), (F = F1 ∨ F = F2) → ∀ z ∈ F, ∃ v ∈ V12, IlluminatesBy K v z := by
        intro F hF12 z hz
        have hrel_z : ∃ u ∈ U12, u ∈ vectorSpan ℝ F ∧ IlluminatesBy F u z := by
          rcases hF12 with rfl | rfl
          · exact hU12_1 z hz
          · exact hU12_2 z hz
        have hFw : ∀ y ∈ F, BudgetQuotientInward K W y w0 := by
          rcases hF12 with rfl | rfl
          · exact hw0_in1
          · exact hw0_in2
        have hFW : vectorSpan ℝ F = W := by rcases hF12 with rfl | rfl; exact hF1_W; exact hF2_W
        have hFK : F ⊆ K := by rcases hF12 with rfl | rfl; exact hF1_e.1.1; exact hF2_e.1.1
        obtain ⟨u, hu, huF, huz⟩ := hrel_z
        refine ⟨u + ε • w0, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
        have hspan : u + ε • w0 ∈ vectorSpan ℝ K :=
          (vectorSpan ℝ K).add_mem (budget_span_subset hFK huF) ((vectorSpan ℝ K).smul_mem _ (hFw z hz).1)
        apply budget_inward_of_tests hP hPrange hPrep (hFK hz) hspan
        intro φ hφ hφz
        have hφ_nn : ∀ y ∈ K, 0 ≤ φ y := fun y hy => by
          have hm : φ y ∈ φ '' K := ⟨y, hy, rfl⟩; rw [hPrange φ hφ] at hm; exact hm.1
        have hφ_pos : ∃ y ∈ K, 0 < φ y := by
          have hm : (1 : ℝ) ∈ φ '' K := by rw [hPrange φ hφ]; exact ⟨zero_le_one, le_rfl⟩
          obtain ⟨y, hy, h1⟩ := hm; exact ⟨y, hy, by linarith⟩
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hφF : ∃ y ∈ F, 0 < φ y
        · have hu_pos : 0 < φ.linear u :=
            budget_positive_slope huz φ (fun y hy => by rw [hφz]; exact hφ_nn y (hFK hy))
              (by obtain ⟨y, hy, hpos⟩ := hφF; exact ⟨y, hy, by linarith⟩)
          exact hε_small φ hφ u hu hu_pos
        · push_neg at hφF
          have hφF0 : ∀ y ∈ F, φ y = 0 := fun y hy => le_antisymm (hφF y hy) (hφ_nn y (hFK hy))
          have hφW : ∀ v ∈ W, φ.linear v = 0 := hFW ▸ affineMap_linear_eq_zero_of_const_on hφF0
          have hu0 : φ.linear u = 0 := hφW u (hFW ▸ huF)
          rw [hu0, zero_add]
          exact mul_pos hε_pos ((hFw z hz).2 φ hφ_nn hφz hφ_pos hφW)
      -- Now cover the remaining 3 fibers S_rem = (S.erase F1).erase F2 with hfib_sum!
      let S_rem := (S.erase F1).erase F2
      have hSrem_sub : S_rem ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hSrem_card : S_rem.card = 3 := by
        have hF2_in : F2 ∈ S.erase F1 := Finset.mem_erase.mpr ⟨h12.symm, hF2_S⟩
        rw [Finset.card_erase_of_mem hF2_in, Finset.card_erase_of_mem hF1_S, hScard]
      obtain ⟨Vrem, hVrem_c, hVrem⟩ := hfib_sum S_rem hSrem_sub (budgetInternal K t) hTfin
        (fun F hF => hS_int F (hSrem_sub hF))
      have hrem_split : (S_rem.filter fun F => IsParallelotope F ∧ affineDim F = k).card +
          (S_rem.filter fun F => ¬ (IsParallelotope F ∧ affineDim F = k)).card = 3 := by
        have h := Finset.card_filter_add_card_filter_not (s := S_rem) (p := fun F => IsParallelotope F ∧ affineDim F = k)
        omega
      refine ⟨V12 ∪ Vrem, ?_, fun z hz => ?_⟩
      · have hcu := Finset.card_union_le V12 Vrem
        have h1 : 4 * (S_rem.filter fun F => IsParallelotope F ∧ affineDim F = k).card +
            3 * (S_rem.filter fun F => ¬ (IsParallelotope F ∧ affineDim F = k)).card ≤ 12 := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ k) h1
        rw [Nat.add_mul] at hmul
        omega
      · have hFm : budgetFiber K t z ∈ S := by
          change budgetFiber K t z ∈ (S : Set (Set E)); rw [hScoe]; exact ⟨z, hz, rfl⟩
        have hzv := (budget_exception_slack hK t hz.1.1).1
        have hzF : z ∈ budgetFiber K t z := ⟨hzv.1, by simp⟩
        by_cases h1 : budgetFiber K t z = F1
        · obtain ⟨v, hv, hvz⟩ := hV12_cov F1 (Or.inl rfl) z (h1 ▸ hzF)
          exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvz⟩
        by_cases h2 : budgetFiber K t z = F2
        · obtain ⟨v, hv, hvz⟩ := hV12_cov F2 (Or.inr rfl) z (h2 ▸ hzF)
          exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvz⟩
        · have hmem : budgetFiber K t z ∈ S_rem :=
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hFm⟩⟩
          obtain ⟨v, hv, hvz⟩ := hVrem _ hmem z hzv hzF
          exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvz⟩
  obtain ⟨V, hVc, hV⟩ := hVex
  have hpartial : ∀ z ∈ budgetSparseSet K t,
      (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ w ∈ WC, IlluminatesBy K w z) := fun z hz => by
    by_cases hm : z ∈ budgetTerminal K t
    · exact Or.inl (hV z hm)
    · exact Or.inr (hnon z hz hm)
  have hi := budget_transfer_cost hK hd h3 t ht hB WC hWC
  have hi' := budget_transfer_with_partial_cover hK hd h3 t ht hB WC V hWC hpartial
  have hcount := budget_external_count hK t ht hB
  have hweight := budget_weight_count_internal hK hd h3 t ht hB
  change illuminationNumber K ≤ illuminationNumber B + WC.card + (budgetExceptions K t).ncard at hi
  change illuminationNumber K + (budgetSparseSet K t).ncard ≤
    illuminationNumber B + WC.card + (budgetExceptions K t).ncard + V.card at hi'
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩

private theorem budget_polygon_many_terminal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hcase : affineDim K = affineDim {z ∈ K | t z = 1} + 3 ∧
       2 ≤ affineDim {z ∈ K | t z = 1} ∧
       ¬ IsParallelotope {z ∈ K | t z = 1} ∧
       2 ^ affineDim {z ∈ K | t z = 1} <
         illuminationNumber {z ∈ K | t z = 1} ∧
       2 ^ affineDim {z ∈ K | t z = 1} <
         2 * triangularTwoFaceCount {z ∈ K | t z = 1})
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (hmany : 3 * 2 ^ (affineDim K - 2) <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} + (budgetSparseSet K t).ncard)
    (hedges : ∀ x ∈ budgetSparseSet K t, ∃ a b c w : E,
      ∀ y, IsEdgeNeighbor K x y →
        y = a ∨ y = b ∨ y = c ∨ y = w ∨
          y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1})
    (hlarge : 4 < (budgetFiber K t '' budgetTerminal K t).ncard) :
    BudgetBound K := by
  by_cases hhor : ∀ x ∈ budgetTerminal K t, BudgetHorizontal K t x
  · exact budget_polygon_horizontal hK hd h3 t ht hB hcase.1 htri hBn hhor ih
  · push_neg at hhor
    obtain ⟨x, hx, hno⟩ := hhor
    have hle5 := budget_polygon_five_of_no_hor hK hd h3 t ht hB hcase.1 hx hno
    have heq5 : (budgetFiber K t '' budgetTerminal K t).ncard = 5 := by omega
    exact budget_polygon_five_bound hK hd h3 t ht hB hcase.1 hcase.2.1 hcase.2.2.1 htri hBn heq5 ih

private theorem budget_low_quotient_remaining {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hcase : affineDim K = affineDim {z ∈ K | t z = 1} + 3 ∧
       2 ≤ affineDim {z ∈ K | t z = 1} ∧
       ¬ IsParallelotope {z ∈ K | t z = 1} ∧
       2 ^ affineDim {z ∈ K | t z = 1} <
         illuminationNumber {z ∈ K | t z = 1} ∧
       2 ^ affineDim {z ∈ K | t z = 1} <
         2 * triangularTwoFaceCount {z ∈ K | t z = 1})
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (hmany : 3 * 2 ^ (affineDim K - 2) <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} + (budgetSparseSet K t).ncard)
    (hedges : ∀ x ∈ budgetSparseSet K t, ∃ a b c w : E,
      ∀ y, IsEdgeNeighbor K x y →
        y = a ∨ y = b ∨ y = c ∨ y = w ∨
          y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1}) :
    BudgetBound K := by
  by_cases hs : (budgetFiber K t '' budgetTerminal K t).ncard ≤ 4
  · exact budget_polygon_four_terminal hK hd h3 t ht hB hcase.1 htri hBn hs ih
  · exact budget_polygon_many_terminal hK hd h3 hnot t ht hB hcase htri hBn
      hpaired ih hmany hedges (lt_of_not_ge hs)

private theorem budget_low_quotient_geometry {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hgap : affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K)
    (hlow : affineDim K ≤ affineDim {z ∈ K | t z = 1} + 3)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (hmany : 3 * 2 ^ (affineDim K - 2) <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} + (budgetSparseSet K t).ncard)
    (hedges : ∀ x ∈ budgetSparseSet K t, ∃ a b c w : E,
      ∀ y, IsEdgeNeighbor K x y →
        y = a ∨ y = b ∨ y = c ∨ y = w ∨
          y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1}) :
    BudgetBound K := by
  let C := {z ∈ K | t z = 1}
  change affineDim C + 2 ≤ affineDim K at hgap
  change affineDim K ≤ affineDim C + 3 at hlow
  by_cases htwo : affineDim K = affineDim C + 2
  · exact budget_interval_quotient hK hd h3 t ht hB htwo htri hBn hpaired
      (budget_sparse_positive hK t hgap hmany) ih
  have hdim : affineDim K = affineDim C + 3 := by omega
  by_cases hcost : 2 ≤ affineDim C → illuminationNumber C ≤ 2 ^ affineDim C
  · exact budget_polygon_cheap_opposite hK hd h3 t ht hB hdim htri hBn
      (budget_sparse_positive hK t hgap hmany) hcost ih
  push_neg at hcost
  obtain ⟨hdC, hhigh⟩ := hcost
  have hCn : ¬ IsParallelotope C := by
    intro hbox
    exact hhigh.not_ge (illuminationNumber_of_isParallelotope hbox).le
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  have hbound := ((budget_nat_iff C).mp
    (ih C hCe (by omega) hdC hCn)).1
  have hp : (2 : ℕ) ^ affineDim C = 2 ^ (affineDim C - 2) * 4 := by
    calc
      (2 : ℕ) ^ affineDim C = 2 ^ (affineDim C - 2 + 2) := by
        rw [Nat.sub_add_cancel hdC]
      _ = _ := by rw [pow_add]; norm_num
  have hlarge : 2 ^ affineDim C < 2 * triangularTwoFaceCount C := by omega
  exact budget_low_quotient_remaining hK hd h3 hnot t ht hB
    ⟨hdim, hdC, hCn, hhigh, hlarge⟩
    htri hBn hpaired ih hmany hedges

private theorem budget_unpaired_sparse_geometry {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hgap : affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (hmany : 3 * 2 ^ (affineDim K - 2) <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} + (budgetSparseSet K t).ncard)
    (hedges : ∀ x ∈ budgetSparseSet K t, ∃ a b c w : E,
      ∀ y, IsEdgeNeighbor K x y →
        y = a ∨ y = b ∨ y = c ∨ y = w ∨
          y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1}) :
    BudgetBound K := by
  have hne := budget_sparse_positive hK t hgap hmany
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, c, w, hall⟩ := hedges x hx
  have hdim := budget_sparse_dimension hK t hx hall
  by_cases he : affineDim K = affineDim {z ∈ K | t z = 1} + 4
  · exact budget_four_quotient hK hd h3 t ht hB he hBn ⟨x, hx⟩ ih
  · exact budget_low_quotient_geometry hK hd h3 hnot t ht hB hgap
      (by omega) htri hBn hpaired ih hmany hedges

private theorem budget_unpaired_triangle_facet {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hgap : affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hpaired : BudgetPairedCondition K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  change affineDim C + 2 ≤ affineDim K at hgap
  change 0 < triangularTwoFaceCount B at htri
  have hBn : ¬ IsParallelotope B := by
    intro hbox
    have he := budget_box_triangle_free (IsExposedFace.isPolytope hK hBe)
      (by omega) (IsExposedFace.isKLevel hK h3 hBe) hbox
    omega
  have hBi := ((budget_nat_iff B).mp
    (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hp : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ (affineDim B - 2) * 2 := by
    have he : affineDim K - 2 = affineDim B - 2 + 1 := by omega
    rw [he, pow_succ]
  obtain ⟨W, hw, hW⟩ := budget_general_face_cover hK (by omega) hCe
    (budget_end_frontiers hK t ht).2 (by omega) ih
  have hi := budget_transfer_cost hK hd h3 t ht hB W
    (fun z hz he => hW z hz ⟨hz.1, he⟩)
  change illuminationNumber K ≤ illuminationNumber B + W.card +
    (budgetExceptions K t).ncard at hi
  have hcount := budget_external_count hK t ht hB
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hs := budget_sparse_count hK t
  by_cases hsmall : 2 * 2 ^ affineDim C + (budgetSparseSet K t).ncard ≤
      3 * 2 ^ (affineDim K - 2)
  · have hstrict : 2 * illuminationNumber K <
        6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
    exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩
  apply budget_unpaired_sparse_geometry hK hd h3 hnot t ht hB hgap htri hBn
    hpaired ih (lt_of_not_ge hsmall)
  intro x hx
  obtain ⟨⟨a, b, hab⟩, ⟨c, hc⟩⟩ := budget_sparse_ends hK h3 t ht hB hx
  obtain ⟨w, hw'⟩ := budget_sparse_horizontal hK hd h3 t ht hB hx
  obtain ⟨F, hF⟩ := hx.1
  have hxv := IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv
    hF.2.2.2.1 hF.2.2.2.2.1
  refine ⟨a, b, c, w, ?_⟩
  intro y hy
  rcases hlevels y hy.2.1 with he | he | he
  · rcases hab y hy he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases hmem : y - x ∈ vectorSpan ℝ C
    · exact Or.inr (Or.inr (Or.inr (Or.inr hmem)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hw' y hy he hmem))))
  · exact Or.inr (Or.inr (Or.inl (hc y hy he)))

private theorem budget_remaining_geometry {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (hvg : ¬ IsVertexGenerated K)
    (hbad : ∃ F, IsTwoFace K F ∧ VerticesOnTwoParallelLines F ∧ ¬ IsParallelogram F)
    (hrest : ¬ BudgetEasySplit K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  by_contra hfail
  have hcheap : ∀ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 →
      IsFacet K {z ∈ K | t z = 0} →
      IsFacet K {z ∈ K | budgetReverse t z = 0} →
      IsParallelotope {z ∈ K | t z = 0} → BudgetCheapEnd K t := by
    intro t ht hB hC hbox
    by_contra hn
    exact hfail (budget_nonexpanding_box hK hd h3 hnot t ht hB hC hbox hn ih)
  have hequality : ∀ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 →
      IsFacet K {z ∈ K | t z = 0} →
      IsFacet K {z ∈ K | budgetReverse t z = 0} →
      0 < triangularTwoFaceCount K ∧
      ∀ F, IsTwoFace K F → IsTriangle F →
        (∃ x, BudgetCharge K t x F) ∨
        (∃ x, BudgetCharge K (budgetReverse t) x F) := by
    intro t ht hB hC
    have hB' : IsFacet K {z ∈ K | budgetReverse (budgetReverse t) z = 0} := by
      rw [budget_reverse_reverse]
      exact hB
    exact budget_paired_equality hK hd h3 t ht hB hC
      (hcheap t ht hB hC)
      (hcheap (budgetReverse t) (budget_reverse_range t ht) hC hB') ih hfail
  have hpaired : BudgetPairedCondition K :=
    fun t ht hB hC => (hequality t ht hB hC).2
  have hex : ∃ F, IsTwoFace K F ∧ (HasNoTriangularTwoFace K ∨ IsTriangle F) := by
    by_cases hfree : HasNoTriangularTwoFace K
    · obtain ⟨F, hF, _, _⟩ := hbad
      exact ⟨F, hF, Or.inl hfree⟩
    · unfold HasNoTriangularTwoFace at hfree
      push_neg at hfree
      obtain ⟨F, hF, htri⟩ := hfree
      exact ⟨F, hF, Or.inr htri⟩
  obtain ⟨F, hF, hcase⟩ := hex
  have hproper : F ≠ K := by
    intro he
    have hdF := hF.2
    rw [he] at hdF
    omega
  obtain ⟨B, hB, hFB⟩ := budget_facet_containing hK hF.1 hproper
  obtain ⟨t, ht, hBt⟩ := budget_normalize_facet hK hB
  rw [hBt] at hB hFB
  have hnotpair : ¬ IsFacet K {z ∈ K | budgetReverse t z = 0} := by
    intro hC
    obtain ⟨hpos, hall⟩ := hequality t ht hB hC
    rcases hcase with hfree | htri
    · obtain ⟨G, hG⟩ :=
        (Set.ncard_pos (budget_finite_triangles hK)).mp hpos
      exact hfree G hG.1 hG.2
    · rcases hall F hF htri with ⟨x, hx⟩ | ⟨x, hx⟩
      · have he : t x = 0 := (hFB hx.2.2.1.1).2
        exact hx.2.2.2.1.ne' he
      · have he : t x = 0 := (hFB hx.2.2.1.1).2
        have hlt := hx.2.2.2.2.1
        rw [budget_reverse_apply, he] at hlt
        linarith
  obtain ⟨hCe, hCne⟩ := budget_opposite_face (K := K) t ht
  have hClt := budget_face_dim_lt hCe hCne
  have hgap : affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K := by
    by_contra! hn
    apply hnotpair
    rw [budget_reverse_zero]
    exact ⟨hCe.1, hCe.2.1, hCne, hCe.2.2, by omega⟩
  rcases hcase with hfree | htri
  · exact hrest ⟨hfree, t, ht, hB, Or.inl hgap⟩
  · have hpositive := budget_triangle_in_facet hK hB hF htri hFB
    exact hfail (budget_unpaired_triangle_facet hK hd h3 hnot t ht hB
      hgap hpositive hpaired ih)

private theorem budget_inductive_geometry {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (hnot : ¬ IsParallelotope K)
    (hvg : ¬ IsVertexGenerated K)
    (hbad : ∃ F, IsTwoFace K F ∧ VerticesOnTwoParallelLines F ∧ ¬ IsParallelogram F)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  by_cases hsplit : BudgetEasySplit K
  · exact budget_easy_split hK hd h3 hsplit ih
  · exact budget_remaining_geometry hK hd h3 hnot hvg hbad hsplit ih

private theorem budget_induction (n : ℕ) :
    ∀ K : Set E, IsPolytope K → affineDim K = n → 2 ≤ affineDim K →
      IsThreeLevel K → ¬ IsParallelotope K → BudgetBound K := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hdim hd h3 hnot
    by_cases hplanar : affineDim K = 2
    · exact budget_planar hK hplanar hnot
    have hd3 : 3 ≤ affineDim K := by omega
    have hd1 : 1 ≤ affineDim K := by omega
    by_cases hvg : IsVertexGenerated K
    · exact budget_vertex_generated hK hd1 h3 hnot hvg
    by_cases hpara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F →
        IsParallelogram F
    · exact budget_of_strong_bound
        ((theorem_1_8_proof hK hd1 h3 hpara).2.2.2 hnot)
    push_neg at hpara
    apply budget_inductive_geometry hK hd3 h3 hnot hvg hpara
    intro A hA hlt hdA hnotA
    exact ih (affineDim A) (by omega) A (IsExposedFace.isPolytope hK hA)
      rfl hdA (IsExposedFace.isKLevel hK h3 hA) hnotA

/-- **Theorem 1.3 (`\label{thm:budget}`):** Quantitative half-triangle illumination bound
`I(K) ≤ 3 · 2^{d-2} + T_K / 2`, strict for `T_K > 0`, and sharp at `T_K = 0`. -/
theorem theorem_1_3_proof :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {K : Set E}, IsPolytope K → 2 ≤ affineDim K → IsThreeLevel K → ¬ IsParallelotope K →
      ((illuminationNumber K : ℝ) ≤
          3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2) ∧
        (0 < triangularTwoFaceCount K →
          (illuminationNumber K : ℝ) <
            3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2)) ∧
    (∀ d : ℕ, 2 ≤ d → ∃ K : Set (Fin d → ℝ),
      IsPolytope K ∧ affineDim K = d ∧ IsThreeLevel K ∧ ¬ IsParallelotope K ∧
      triangularTwoFaceCount K = 0 ∧ illuminationNumber K = 3 * 2 ^ (d - 2)) := by
  constructor
  · intro E _ _ _ K hK hd h3 hnot
    exact budget_induction (affineDim K) K hK rfl hd h3 hnot
  · exact budget_sharp_example

end ThreeLevelBudget

end FewLevelIllumination
