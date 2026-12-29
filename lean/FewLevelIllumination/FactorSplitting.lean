-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PrelimBasic

/-!
# Section 4.1 & 4.2: Polygon Factor Splitting and Three-Level Zonotopes

Intermediate structural lemmas (the complete compared declaration `theorem_1_8_proof`, adding the
illumination conclusions, is assembled in `VertexGenerated.lean`):
- `lemma_4_1` (`\label{lem:p-prism}`): Under the hypotheses of Theorem 1.8, a face whose vertices
  lie on two distinct levels of an affine height has translate end sections,
- `lemma_4_2` (`\label{lem:p-polygon}`): Under the hypotheses of Theorem 1.8, every noncentrally
  symmetric two-face splits off as a Cartesian factor up to affine equivalence,
- `lemma_4_3_zonotope` & `lemma_4_3_blocks` (`\label{lem:blocks}`): Every positive-dimensional
  polytope whose two-faces are centrally symmetric is a zonotope; if also three-level, it is
  affinely equivalent to a product of segments and `Z_k` (`k ≥ 3`),
- `theorem_1_8_structural`: Structural factorization step of Theorem 1.8.
-/

@[expose] public section

namespace FewLevelIllumination

section FactorSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A set `K ⊆ E` is a zonotope if it is a translate of a finite Minkowski sum of segments
`[0, e_i]`. -/
def IsZonotope (K : Set E) : Prop :=
  ∃ (c : E) (n : ℕ) (g : Fin n → E),
    K = {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = c + ∑ i, t i • g i}

/-! ### Generic hyperplane-crossing induction and vertex exposure helpers -/

/-- Any nonzero vector in a finite-dimensional real vector space admits a dual functional nonzero on it. -/
private lemma exists_dual_ne_zero_fs {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {v : V} (hv : v ≠ 0) :
    ∃ ℓ : Module.Dual ℝ V, ℓ v ≠ 0 := by
  let b := Module.finBasis ℝ V
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h; push Not at h
    exact hv (b.repr.injective (Finsupp.ext fun i => by simpa using h i))
  exact ⟨b.coord i, hi⟩

/-- Avoiding finitely many proper subspaces inside a nonempty open subset of a finite-dimensional
real normed space. -/
private lemma exists_mem_open_avoid_subspaces {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set W} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (H : Finset (Submodule ℝ W)) (hH_ne : ∀ M ∈ H, M ≠ ⊤) :
    ∃ u ∈ U, ∀ M ∈ H, u ∉ M := by
  classical
  induction H using Finset.induction_on generalizing U with
  | empty => obtain ⟨u, hu⟩ := hU_ne; exact ⟨u, hu, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert M H' hMnot ih =>
    obtain ⟨u₀, hu₀U, hu₀H'⟩ := ih hU_open hU_ne (fun N hN => hH_ne N (Finset.mem_insert_of_mem hN))
    by_cases hu₀M : u₀ ∈ M
    · have hM_ne : M ≠ ⊤ := hH_ne M (Finset.mem_insert_self M H')
      obtain ⟨w, hwM⟩ : ∃ w : W, w ∉ M := by
        by_contra hall; push Not at hall; exact hM_ne (eq_top_iff.mpr fun w _ => hall w)
      let U' : Set W := U \ ⋃ N ∈ H', (N : Set W)
      have hU'_open : IsOpen U' := hU_open.sdiff (isClosed_biUnion_finset fun N _ =>
        Submodule.isClosed_of_finiteDimensional N)
      have hu₀U' : u₀ ∈ U' := ⟨hu₀U, fun hmem => by
        rcases Set.mem_iUnion₂.mp hmem with ⟨N, hN, huN⟩; exact hu₀H' N hN huN⟩
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU'_open u₀ hu₀U'
      let t : ℝ := r / (2 * (‖w‖ + 1))
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have hmemU' : u₀ + t • w ∈ U' := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h1 : t * (‖w‖ + 1) = r / 2 := by dsimp only [t]; field_simp
        nlinarith [norm_nonneg w])
      refine ⟨u₀ + t • w, hmemU'.1, fun N hN => ?_⟩
      rcases Finset.mem_insert.mp hN with rfl | hNH'
      · intro hmemM
        have htw : t • w ∈ N := by have := N.sub_mem hmemM hu₀M; rwa [add_sub_cancel_left] at this
        have hw' : w ∈ N := by
          have := N.smul_mem t⁻¹ htw; rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at this
        exact hwM hw'
      · intro hmemN; exact hmemU'.2 (Set.mem_iUnion₂.mpr ⟨N, hNH', hmemN⟩)
    · refine ⟨u₀, hu₀U, fun N hN => ?_⟩
      rcases Finset.mem_insert.mp hN with rfl | hNH'
      · exact hu₀M
      · exact hu₀H' N hNH'

/-- **Simple-crossing constancy lemma:** If `F : Module.Dual ℝ W → α` is constant on every open
sign chamber of a finite list of nonzero vectors `D ⊆ W` and does not change across any simple
crossing (where all vanishing `v ∈ D` are pairwise proportional), then `F` is constant on the
entire generic locus `{ξ | ∀ v ∈ D, ξ v ≠ 0}`. -/
private lemma simple_crossing_const {W α : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : Finset W) (hD_ne : ∀ v ∈ D, v ≠ 0)
    (F : Module.Dual ℝ W → α)
    (hchamber : ∀ ξ₁ ξ₂ : Module.Dual ℝ W,
      (∀ v ∈ D, (0 < ξ₁ v ↔ 0 < ξ₂ v) ∧ (ξ₁ v < 0 ↔ ξ₂ v < 0)) →
      (∀ v ∈ D, ξ₁ v ≠ 0) → F ξ₁ = F ξ₂)
    (hcross : ∀ (ξ₀ η : Module.Dual ℝ W) (v₀ : W), v₀ ∈ D →
      ξ₀ v₀ = 0 → η v₀ ≠ 0 →
      (∀ v ∈ D, ξ₀ v = 0 → ∃ c : ℝ, v = c • v₀) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → F (ξ₀ + ε • η) = F (ξ₀ - ε • η)) :
    ∀ ξ₁ ξ₂ : Module.Dual ℝ W,
      (∀ v ∈ D, ξ₁ v ≠ 0) → (∀ v ∈ D, ξ₂ v ≠ 0) → F ξ₁ = F ξ₂ := by
  classical
  intro ξ₁ ξ₂ hξ₁ hξ₂
  -- Equip Module.Dual ℝ W with a finite-dimensional norm via Bw.dualBasis.equivFun
  let Bw := Module.finBasis ℝ W
  let d := Module.finrank ℝ W
  let eDual : Module.Dual ℝ W ≃ₗ[ℝ] (Fin d → ℝ) := Bw.dualBasis.equivFun
  -- Open sign chamber U₂ of ξ₂ inside Fin d → ℝ!
  let U₂ : Set (Fin d → ℝ) := ⋂ v ∈ D, {c | if 0 < ξ₂ v then 0 < eDual.symm c v else eDual.symm c v < 0}
  have hU₂_open : IsOpen U₂ := isOpen_biInter_finset fun v _ => by
    have hcont : Continuous (fun c : Fin d → ℝ => eDual.symm c v) :=
      ((LinearMap.applyₗ (R := ℝ) v).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
    split_ifs
    · exact isOpen_Ioi.preimage hcont
    · exact isOpen_Iio.preimage hcont
  have hU₂_ne : U₂.Nonempty := ⟨eDual ξ₂, Set.mem_iInter₂.mpr fun v hv => by
    change (if 0 < ξ₂ v then 0 < eDual.symm (eDual ξ₂) v else eDual.symm (eDual ξ₂) v < 0)
    rw [eDual.symm_apply_apply]
    rcases lt_or_gt_of_ne (hξ₂ v hv) with hneg | hpos
    · simp [not_lt.mpr (le_of_lt hneg), hneg]
    · simp [hpos]⟩
  -- For each non-proportional pair (v₁, v₂) ∈ D × D, the hyperplane {c | ξ₁ v₁ * (eDual.symm c v₂) - ξ₁ v₂ * (eDual.symm c v₁) = 0} is proper!
  let badPairs := (D ×ˢ D).filter fun p => ¬ (∃ c : ℝ, p.2 = c • p.1)
  let pairForm : W × W → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun p =>
    { toFun := fun c => ξ₁ p.1 * eDual.symm c p.2 - ξ₁ p.2 * eDual.symm c p.1
      map_add' := fun c₁ c₂ => by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun r c => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let H : Finset (Submodule ℝ (Fin d → ℝ)) := badPairs.image fun p => LinearMap.ker (pairForm p)
  have hH_ne : ∀ M ∈ H, M ≠ ⊤ := fun M hM => by
    rcases Finset.mem_image.mp hM with ⟨⟨v₁, v₂⟩, hp, rfl⟩
    have hv1D : v₁ ∈ D := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hv2D : v₂ ∈ D := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hnot_prop : ¬ ∃ c : ℝ, v₂ = c • v₁ := (Finset.mem_filter.mp hp).2
    intro htop
    have hvan : ∀ ξ : Module.Dual ℝ W, ξ₁ v₁ * ξ v₂ = ξ₁ v₂ * ξ v₁ := fun ξ => by
      have hmem : eDual ξ ∈ LinearMap.ker (pairForm (v₁, v₂)) := htop.symm ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      change ξ₁ v₁ * eDual.symm (eDual ξ) v₂ - ξ₁ v₂ * eDual.symm (eDual ξ) v₁ = 0 at hmem
      rw [eDual.symm_apply_apply] at hmem
      linarith
    -- So ξ (ξ₁ v₁ • v₂ - ξ₁ v₂ • v₁) = 0 for ALL ξ : Dual ℝ W ⇒ ξ₁ v₁ • v₂ = ξ₁ v₂ • v₁!
    have hvec0 : ξ₁ v₁ • v₂ - ξ₁ v₂ • v₁ = 0 := by
      by_contra hne0
      obtain ⟨ξ, hξ⟩ := exists_dual_ne_zero_fs hne0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hξ
      exact hξ (sub_eq_zero.mpr (hvan ξ))
    apply hnot_prop
    refine ⟨ξ₁ v₂ / ξ₁ v₁, ?_⟩
    have h1 : ξ₁ v₁ • v₂ = ξ₁ v₂ • v₁ := sub_eq_zero.mp hvec0
    have h2 := congrArg ((ξ₁ v₁)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (hξ₁ v₁ hv1D), one_smul, smul_smul, ← div_eq_inv_mul] at h2
    exact h2
  obtain ⟨c₂', hc₂'U, hc₂'H⟩ := exists_mem_open_avoid_subspaces hU₂_open hU₂_ne H hH_ne
  let ξ₂' : Module.Dual ℝ W := eDual.symm c₂'
  have hξ₂'_same : F ξ₂' = F ξ₂ := by
    refine hchamber ξ₂' ξ₂ (fun v hv => ?_) (fun v hv => ?_)
    · have h1 : (if 0 < ξ₂ v then 0 < ξ₂' v else ξ₂' v < 0) := Set.mem_iInter₂.mp hc₂'U v hv
      rcases lt_or_gt_of_ne (hξ₂ v hv) with hneg | hpos
      · simp only [not_lt.mpr (le_of_lt hneg), ↓reduceIte] at h1
        exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro _ <;> assumption⟩
      · simp only [hpos, ↓reduceIte] at h1
        exact ⟨by constructor <;> intro _ <;> assumption, by constructor <;> intro h <;> linarith⟩
    · have h1 : (if 0 < ξ₂ v then 0 < ξ₂' v else ξ₂' v < 0) := Set.mem_iInter₂.mp hc₂'U v hv
      split_ifs at h1 <;> linarith
  rw [← hξ₂'_same]
  -- Now walk along the straight segment γ t = (1 - t) • ξ₁ + t • ξ₂' from t = 0 to t = 1!
  let γ : ℝ → Module.Dual ℝ W := fun t => (1 - t) • ξ₁ + t • ξ₂'
  let Cross : Finset W := D.filter fun v => (0 < ξ₁ v ∧ ξ₂' v < 0) ∨ (ξ₁ v < 0 ∧ 0 < ξ₂' v)
  let τ : W → ℝ := fun v => ξ₁ v / (ξ₁ v - ξ₂' v)
  have hτ_01 : ∀ v ∈ Cross, 0 < τ v ∧ τ v < 1 ∧ ξ₁ v - ξ₂' v ≠ 0 := fun v hv => by
    rcases (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hden : 0 < ξ₁ v - ξ₂' v := by linarith
      exact ⟨div_pos h1 hden, (div_lt_one hden).mpr (by linarith), ne_of_gt hden⟩
    · have hden : ξ₁ v - ξ₂' v < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h1 hden, (div_lt_one_of_neg hden).mpr (by linarith), ne_of_lt hden⟩
  have hγ_zero_iff : ∀ v ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t v = 0 ↔ v ∈ Cross ∧ t = τ v := by
    intro v hvD t ⟨ht0, ht1⟩
    have hval : γ t v = (1 - t) * ξ₁ v + t * ξ₂' v := by simp [γ]
    have h1ne : ξ₁ v ≠ 0 := hξ₁ v hvD
    have h2ne : ξ₂' v ≠ 0 := by
      have h1 : (if 0 < ξ₂ v then 0 < ξ₂' v else ξ₂' v < 0) := Set.mem_iInter₂.mp hc₂'U v hvD
      split_ifs at h1 <;> linarith
    constructor
    · intro h0
      rw [hval] at h0
      have hcross_v : v ∈ Cross := by
        refine Finset.mem_filter.mpr ⟨hvD, ?_⟩
        rcases lt_or_gt_of_ne h1ne with h1n | h1p <;> rcases lt_or_gt_of_ne h2ne with h2n | h2p
        · exfalso; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
        · exact Or.inr ⟨h1n, h2p⟩
        · exact Or.inl ⟨h1p, h2n⟩
        · exfalso; rcases eq_or_lt_of_le ht0 with rfl | ht0' <;> nlinarith
      refine ⟨hcross_v, ?_⟩
      have hden := (hτ_01 v hcross_v).2.2
      exact eq_div_of_mul_eq hden (by linarith)
    · rintro ⟨hcross_v, rfl⟩
      have hden := (hτ_01 v hcross_v).2.2
      rw [hval]; dsimp only [τ]; field_simp [hden]; ring
  -- Sort the distinct crossing times Tset = Cross.image τ!
  let Tset : Finset ℝ := Cross.image τ
  let r := Tset.card
  let ord := Tset.orderEmbOfFin rfl
  let samp : Fin (r + 1) → ℝ := fun j =>
    if hj0 : j.val = 0 then 0
    else if hjr : j.val = r then 1
    else (ord ⟨j.val - 1, by omega⟩ + ord ⟨j.val, by omega⟩) / 2
  have hsamp_bounds : ∀ j : Fin (r + 1), 0 ≤ samp j ∧ samp j ≤ 1 ∧
      (∀ q : Fin r, (q.val < j.val → ord q < samp j) ∧ (j.val ≤ q.val → samp j < ord q)) := by
    intro j
    have hord_01 : ∀ q : Fin r, 0 < ord q ∧ ord q < 1 := fun q => by
      rcases Finset.mem_image.mp (Tset.orderEmbOfFin_mem rfl q) with ⟨v, hvC, hvEq⟩
      rw [← hvEq]; exact ⟨(hτ_01 v hvC).1, (hτ_01 v hvC).2.1⟩
    dsimp only [samp]; split_ifs with hj0 hjr
    · exact ⟨le_rfl, zero_le_one, fun q => ⟨fun h => by omega, fun _ => (hord_01 q).1⟩⟩
    · exact ⟨zero_le_one, le_rfl, fun q => ⟨fun _ => (hord_01 q).2, fun h => by have := q.2; omega⟩⟩
    · have hjlt : j.val < r := by have := j.2; omega
      have ha := hord_01 ⟨j.val - 1, by omega⟩; have hb := hord_01 ⟨j.val, hjlt⟩
      have hlt : ord ⟨j.val - 1, by omega⟩ < ord ⟨j.val, hjlt⟩ := ord.strictMono (by change j.val - 1 < j.val; omega)
      refine ⟨by linarith, by linarith, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
      · exact lt_of_le_of_lt (ord.monotone (show q ≤ ⟨j.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))) (by linarith)
      · exact lt_of_lt_of_le (by linarith) (ord.monotone (show (⟨j.val, hjlt⟩ : Fin r) ≤ q from Fin.le_def.mpr (by dsimp; omega)))
  -- Any two points in the same open interval between consecutive ord values lie in the same sign chamber!
  have hsame_interval : ∀ (j : Fin (r + 1)) (t₁ t₂ : ℝ),
      0 ≤ t₁ → t₁ ≤ 1 → 0 ≤ t₂ → t₂ ≤ 1 →
      (∀ q : Fin r, (q.val < j.val → ord q < t₁ ∧ ord q < t₂) ∧ (j.val ≤ q.val → t₁ < ord q ∧ t₂ < ord q)) →
      F (γ t₁) = F (γ t₂) := by
    intro j t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hord
    have hne_all : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (∀ q : Fin r, (q.val < j.val → ord q < t) ∧ (j.val ≤ q.val → t < ord q)) →
        ∀ v ∈ D, γ t v ≠ 0 := fun t ht0 ht1 hq v hvD h0 => by
      obtain ⟨hvC, rfl⟩ := (hγ_zero_iff v hvD t ⟨ht0, ht1⟩).mp h0
      have hmem : τ v ∈ Set.range ord := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hvC, rfl⟩)
      rcases hmem with ⟨q, hqEq⟩
      by_cases hqj : q.val < j.val
      · exact ne_of_lt ((hq q).1 hqj) hqEq
      · exact ne_of_gt ((hq q).2 (not_lt.mp hqj)) hqEq
    refine hchamber (γ t₁) (γ t₂) (fun v hvD => ?_) (hne_all t₁ ht₁0 ht₁1 fun q => ⟨fun h => ((hord q).1 h).1, fun h => ((hord q).2 h).1⟩)
    -- No zero of t ↦ γ t v lies between t₁ and t₂, so by IVT they have the same sign!
    have hno_zero : ∀ t ∈ Set.uIcc t₁ t₂, γ t v ≠ 0 := fun t ht h0 => by
      have ht_lo : min t₁ t₂ ≤ t := ht.1; have ht_hi : t ≤ max t₁ t₂ := ht.2
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_min ht₁0 ht₂0) ht_lo, le_trans ht_hi (max_le ht₁1 ht₂1)⟩
      obtain ⟨hvC, rfl⟩ := (hγ_zero_iff v hvD t ht01).mp h0
      have hmem : τ v ∈ Set.range ord := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hvC, rfl⟩)
      rcases hmem with ⟨q, hqEq⟩
      rw [← hqEq] at ht_lo ht_hi
      by_cases hqj : q.val < j.val
      · have := (hord q).1 hqj; linarith [lt_min this.1 this.2]
      · have := (hord q).2 (not_lt.mp hqj); linarith [max_lt this.1 this.2]
    have h1ne : γ t₁ v ≠ 0 := hno_zero t₁ Set.left_mem_uIcc
    have h2ne : γ t₂ v ≠ 0 := hno_zero t₂ Set.right_mem_uIcc
    have hsame_sign : (0 < γ t₁ v ∧ 0 < γ t₂ v) ∨ (γ t₁ v < 0 ∧ γ t₂ v < 0) := by
      rcases lt_or_gt_of_ne h1ne with h1n | h1p <;> rcases lt_or_gt_of_ne h2ne with h2n | h2p
      · exact Or.inr ⟨h1n, h2n⟩
      · exfalso
        have hcont : Continuous (fun t : ℝ => γ t v) := by
          have : (fun t : ℝ => γ t v) = fun t => (1 - t) * ξ₁ v + t * ξ₂' v := funext fun t => by simp [γ]
          rw [this]; fun_prop
        have hmem : (0 : ℝ) ∈ Set.Icc (γ t₁ v) (γ t₂ v) := ⟨le_of_lt h1n, le_of_lt h2p⟩
        obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hcont.continuousOn (Set.Icc_subset_uIcc hmem)
        exact hno_zero t ht h0
      · exfalso
        have hcont : Continuous (fun t : ℝ => γ t v) := by
          have : (fun t : ℝ => γ t v) = fun t => (1 - t) * ξ₁ v + t * ξ₂' v := funext fun t => by simp [γ]
          rw [this]; fun_prop
        have hmem : (0 : ℝ) ∈ Set.Icc (γ t₂ v) (γ t₁ v) := ⟨le_of_lt h2n, le_of_lt h1p⟩
        obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hcont.continuousOn (Set.Icc_subset_uIcc' hmem)
        exact hno_zero t ht h0
      · exact Or.inl ⟨h1p, h2p⟩
    rcases hsame_sign with ⟨h1p, h2p⟩ | ⟨h1n, h2n⟩
    · exact ⟨⟨fun _ => h2p, fun _ => h1p⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => h2n, fun _ => h1n⟩⟩
  -- Step across each crossing time ord j!
  have hstep : ∀ j : Fin r, F (γ (samp ⟨j.val, Nat.lt_succ_of_lt j.2⟩)) =
      F (γ (samp ⟨j.val + 1, Nat.succ_lt_succ j.2⟩)) := by
    intro j
    rcases Finset.mem_image.mp (Tset.orderEmbOfFin_mem rfl j) with ⟨v₀, hv₀C, hv₀Eq⟩
    have hv₀D : v₀ ∈ D := (Finset.mem_filter.mp hv₀C).1
    have ht0_01 : ord j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (hv₀Eq ▸ (hτ_01 v₀ hv₀C).1), le_of_lt (hv₀Eq ▸ (hτ_01 v₀ hv₀C).2.1)⟩
    let ξ₀ := γ (ord j)
    let η := ξ₂' - ξ₁
    have hξ₀_v₀ : ξ₀ v₀ = 0 := (hγ_zero_iff v₀ hv₀D (ord j) ht0_01).mpr ⟨hv₀C, hv₀Eq.symm⟩
    have hη_v₀ : η v₀ ≠ 0 := fun h0 => (hτ_01 v₀ hv₀C).2.2 (by
      simp only [η, LinearMap.sub_apply] at h0; linarith)
    have hprop_all : ∀ v ∈ D, ξ₀ v = 0 → ∃ c : ℝ, v = c • v₀ := fun v hvD h0 => by
      obtain ⟨hvC, hτeq⟩ := (hγ_zero_iff v hvD (ord j) ht0_01).mp h0
      have hτsame : τ v₀ = τ v := hv₀Eq.trans hτeq
      by_contra hnot_p
      have hcross_eq : ξ₁ v₀ * (ξ₁ v - ξ₂' v) = ξ₁ v * (ξ₁ v₀ - ξ₂' v₀) :=
        (div_eq_div_iff (hτ_01 v₀ hv₀C).2.2 (hτ_01 v hvC).2.2).mp hτsame
      have hker : c₂' ∈ LinearMap.ker (pairForm (v₀, v)) := by
        rw [LinearMap.mem_ker]
        change ξ₁ v₀ * ξ₂' v - ξ₁ v * ξ₂' v₀ = 0; linarith
      exact hc₂'H _ (Finset.mem_image.mpr ⟨(v₀, v), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hv₀D, hvD⟩, hnot_p⟩, rfl⟩) hker
    obtain ⟨ε₀, hε₀_pos, hε₀_eq⟩ := hcross ξ₀ η v₀ hv₀D hξ₀_v₀ hη_v₀ hprop_all
    let jL : Fin (r + 1) := ⟨j.val, Nat.lt_succ_of_lt j.2⟩
    let jR : Fin (r + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.2⟩
    let loGap : ℝ := ord j - samp jL
    let hiGap : ℝ := samp jR - ord j
    have hloGap : 0 < loGap := sub_pos.mpr (((hsamp_bounds jL).2.2 j).2 (le_refl _))
    have hhiGap : 0 < hiGap := sub_pos.mpr (((hsamp_bounds jR).2.2 j).1 (Nat.lt_succ_self _))
    let ε := min ε₀ (min loGap hiGap / 2)
    have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos (lt_min hloGap hhiGap))
    have hε_le : ε ≤ ε₀ := min_le_left _ _
    have hε_lo : samp jL < ord j - ε := by
      have h1 : ε ≤ loGap / 2 := le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      dsimp only [loGap] at h1; linarith
    have hε_hi : ord j + ε < samp jR := by
      have h1 : ε ≤ hiGap / 2 := le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      dsimp only [hiGap] at h1; linarith
    have hγ_plus : γ (ord j + ε) = ξ₀ + ε • η := by
      ext w; simp only [γ, ξ₀, η, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring
    have hγ_minus : γ (ord j - ε) = ξ₀ - ε • η := by
      ext w; simp only [γ, ξ₀, η, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring
    have hleft : F (γ (samp jL)) = F (γ (ord j - ε)) := by
      refine hsame_interval jL (samp jL) (ord j - ε)
        (hsamp_bounds jL).1 (hsamp_bounds jL).2.1 (by linarith [(hsamp_bounds jL).1])
        (by linarith [ht0_01.2]) fun q => ⟨fun hq => ?_, fun hq => ?_⟩
      · have h1 := ((hsamp_bounds jL).2.2 q).1 hq
        exact ⟨h1, lt_trans h1 hε_lo⟩
      · have h1 := ((hsamp_bounds jL).2.2 q).2 hq
        have h2 : ord j ≤ ord q := ord.monotone (by change j.val ≤ q.val; exact hq)
        exact ⟨h1, by linarith⟩
    have hright : F (γ (ord j + ε)) = F (γ (samp jR)) := by
      refine hsame_interval jR (ord j + ε) (samp jR)
        (by linarith [ht0_01.1]) (by linarith [(hsamp_bounds jR).2.1])
        (hsamp_bounds jR).1 (hsamp_bounds jR).2.1 fun q => ⟨fun hq => ?_, fun hq => ?_⟩
      · have h1 := ((hsamp_bounds jR).2.2 q).1 hq
        have h2 : ord q ≤ ord j := ord.monotone (by change q.val ≤ j.val; exact Nat.lt_succ_iff.mp hq)
        exact ⟨by linarith, h1⟩
      · have h1 := ((hsamp_bounds jR).2.2 q).2 hq
        exact ⟨lt_trans hε_hi h1, h1⟩
    rw [hleft, hγ_minus, ← hε₀_eq ε hε_pos hε_le, ← hγ_plus, hright]
  -- If r = 0, Cross = ∅ so ξ₁ and ξ₂' lie in the same open chamber directly!
  by_cases hr0 : r = 0
  · refine hchamber ξ₁ ξ₂' (fun v hvD => ?_) hξ₁
    have hvNotC : v ∉ Cross := fun hvC => by
      have hmem : τ v ∈ Tset := Finset.mem_image.mpr ⟨v, hvC, rfl⟩
      have hcard : 0 < Tset.card := Finset.card_pos.mpr ⟨τ v, hmem⟩
      omega
    have h1ne : ξ₁ v ≠ 0 := hξ₁ v hvD
    have h2ne : ξ₂' v ≠ 0 := by
      have h1 : (if 0 < ξ₂ v then 0 < ξ₂' v else ξ₂' v < 0) := Set.mem_iInter₂.mp hc₂'U v hvD
      split_ifs at h1 <;> linarith
    rcases lt_or_gt_of_ne h1ne with h1n | h1p <;> rcases lt_or_gt_of_ne h2ne with h2n | h2p
    · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => h2n, fun _ => h1n⟩⟩
    · exact False.elim (hvNotC (Finset.mem_filter.mpr ⟨hvD, Or.inr ⟨h1n, h2p⟩⟩))
    · exact False.elim (hvNotC (Finset.mem_filter.mpr ⟨hvD, Or.inl ⟨h1p, h2n⟩⟩))
    · exact ⟨⟨fun _ => h2p, fun _ => h1p⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have hwalk : ∀ m : ℕ, (hm : m ≤ r) →
        F (γ (samp ⟨0, Nat.zero_lt_succ r⟩)) = F (γ (samp ⟨m, Nat.lt_succ_of_le hm⟩)) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hmlt : m < r := Nat.lt_of_succ_le hm
        exact (ih (Nat.le_of_lt hmlt)).trans (hstep ⟨m, hmlt⟩)
    have hγ0 : γ (samp ⟨0, Nat.zero_lt_succ r⟩) = ξ₁ := by
      have : samp ⟨0, Nat.zero_lt_succ r⟩ = 0 := by simp [samp]
      rw [this]; simp [γ]
    have hγr : γ (samp ⟨r, Nat.lt_succ_self r⟩) = ξ₂' := by
      have : samp ⟨r, Nat.lt_succ_self r⟩ = 1 := by simp [samp, hr0]
      rw [this]; simp [γ]
    have hwr := hwalk r le_rfl
    rw [hγ0, hγr] at hwr
    exact hwr

/-- A vertex of `K` that lies in a subset `A ⊆ K` is also a vertex of `A`. -/
private lemma isVertex_of_subset_of_isVertex {A K : Set E} (hAK : A ⊆ K) {v : E}
    (hvA : v ∈ A) (hvK : IsVertex K v) : IsVertex A v :=
  ⟨hvA, fun _ hx _ hy hseg => hvK.2 (hAK hx) (hAK hy) hseg⟩

/-- Any polytope has a finite `Finset` of vertices whose convex hull equals `K`. -/
private lemma polytope_vertices_finset {K : Set E} (hPoly : IsPolytope K) :
    ∃ V : Finset E, (V : Set E) = {v | IsVertex K v} ∧ K = convexHull ℝ (V : Set E) := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  have hsub : Set.extremePoints ℝ (convexHull ℝ (S : Set E)) ⊆ (S : Set E) :=
    extremePoints_convexHull_subset
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E))).Finite :=
    S.finite_toSet.subset hsub
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · ext x; simp [IsVertex, hfin.mem_toFinset]
  · have heq : (hfin.toFinset : Set E) = Set.extremePoints ℝ (convexHull ℝ (S : Set E)) := by
      ext x; simp [hfin.mem_toFinset]
    rw [heq]
    exact IsPolytope.eq_convexHull_extremePoints ⟨S, rfl⟩

/-- Any vertex `v` of a polytope `K` is strictly exposed by a linear functional `ℓ : E →ₗ[ℝ] ℝ`
against all other vertices of `K`. -/
private lemma exists_strict_linear_of_vertex {K : Set E} (hPoly : IsPolytope K)
    {v : E} (hv : IsVertex K v) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ u, IsVertex K u → u ≠ v → ℓ u < ℓ v := by
  classical
  obtain ⟨V, hV_eq, hK_eq⟩ := polytope_vertices_finset hPoly
  have hvV : v ∈ V := by
    have : v ∈ (V : Set E) := hV_eq.symm ▸ hv
    exact Finset.mem_coe.mp this
  let V' : Finset E := V.erase v
  by_cases hV'e : V' = ∅
  · refine ⟨0, fun u hu huv => ?_⟩
    have huV : u ∈ V := Finset.mem_coe.mp (hV_eq.symm ▸ hu)
    have : u ∈ V' := Finset.mem_erase.mpr ⟨huv, huV⟩
    rw [hV'e] at this; exact False.elim (Finset.notMem_empty _ this)
  · have hv_not : v ∉ convexHull ℝ (V' : Set E) := by
      intro hmem
      rw [convexHull_eq] at hmem
      rcases hmem with ⟨ι, s, c, u, hc0, hc1, huV', hcm⟩
      have hex_pos : ∃ i ∈ s, 0 < c i := by
        by_contra hall; push Not at hall
        have h0 : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hc0 i hi)
        linarith
      obtain ⟨i₀, hi₀, hc_pos⟩ := hex_pos
      have hu₀_ne : u i₀ ≠ v := Finset.ne_of_mem_erase (Finset.mem_coe.mp (huV' i₀ hi₀))
      have hu₀K : u i₀ ∈ K := by
        rw [hK_eq]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp (huV' i₀ hi₀))))
      have hc_lt1 : c i₀ < 1 := by
        by_contra hge; push Not at hge
        have hle1 : c i₀ ≤ 1 := by
          calc c i₀ ≤ ∑ i ∈ s, c i := Finset.single_le_sum hc0 hi₀
            _ = 1 := hc1
        have hc1' : c i₀ = 1 := le_antisymm hle1 hge
        have hrest0 : ∀ j ∈ s.erase i₀, c j = 0 := fun j hj => by
          have hsum_er : ∑ i ∈ s.erase i₀, c i = 0 := by
            have := Finset.add_sum_erase s c hi₀; linarith
          exact le_antisymm (by
            have hle := Finset.single_le_sum (fun i hi => hc0 i (Finset.mem_of_mem_erase hi)) hj
            linarith) (hc0 j (Finset.mem_of_mem_erase hj))
        have hveq : v = u i₀ := by
          rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hc1, ← Finset.add_sum_erase _ _ hi₀]
          have h0 : ∑ i ∈ s.erase i₀, c i • u i = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hrest0 j hj, zero_smul]
          rw [h0, add_zero, hc1', one_smul]
        exact hu₀_ne hveq.symm
      let rest := ∑ i ∈ s.erase i₀, (c i / (1 - c i₀)) • u i
      have hrest_K : rest ∈ K := by
        rw [hK_eq, convexHull_eq]
        have hsum_rest : ∑ i ∈ s.erase i₀, c i / (1 - c i₀) = 1 := by
          rw [← Finset.sum_div]
          have h1 := Finset.add_sum_erase s c hi₀
          have hnum : ∑ i ∈ s.erase i₀, c i = 1 - c i₀ := by linarith
          rw [hnum, div_self (sub_ne_zero.mpr (ne_of_gt hc_lt1))]
        refine ⟨ι, s.erase i₀, fun i => c i / (1 - c i₀), u,
          fun i hi => div_nonneg (hc0 i (Finset.mem_of_mem_erase hi)) (le_of_lt (sub_pos.mpr hc_lt1)),
          hsum_rest,
          fun i hi => Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp (huV' i (Finset.mem_of_mem_erase hi)))),
          by rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_rest]⟩
      have hv_seg : v ∈ openSegment ℝ (u i₀) rest := by
        refine ⟨c i₀, 1 - c i₀, hc_pos, sub_pos.mpr hc_lt1, by ring, ?_⟩
        rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hc1, ← Finset.add_sum_erase _ _ hi₀]
        congr 1
        dsimp only [rest]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hc_lt1))]
      exact hu₀_ne (hv.2 hu₀K hrest_K hv_seg)
    have hclosed : IsClosed (convexHull ℝ (V' : Set E)) := IsPolytope.isClosed ⟨V', rfl⟩
    obtain ⟨f, r, hlt, hgt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hv_not
    refine ⟨f.toLinearMap, fun u hu huv => ?_⟩
    have huV' : u ∈ (V' : Set E) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, Finset.mem_coe.mp (hV_eq.symm ▸ hu)⟩)
    exact lt_trans (hlt u (subset_convexHull ℝ _ huV')) hgt

/-- Evaluating an affine function on a finite convex combination. -/
private lemma affineMap_apply_centerMass {ι : Type*} (f : E →ᵃ[ℝ] ℝ)
    (s : Finset ι) (c : ι → ℝ) (u : ι → E) (hc1 : ∑ i ∈ s, c i = 1) :
    f (s.centerMass c u) = ∑ i ∈ s, c i * f (u i) := by
  have hf_eq : ∀ z : E, f z = f 0 + f.linear z := fun z => by
    have := f.map_vadd 0 z; simp only [vadd_eq_add, add_zero] at this; linarith
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, hf_eq, map_sum]
  have hlin : ∑ i ∈ s, f.linear (c i • u i) = ∑ i ∈ s, c i * f.linear (u i) :=
    Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [hlin]
  calc f 0 + ∑ i ∈ s, c i * f.linear (u i)
      = (∑ i ∈ s, c i) * f 0 + ∑ i ∈ s, c i * f.linear (u i) := by rw [hc1, one_mul]
    _ = ∑ i ∈ s, (c i * f 0 + c i * f.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
    _ = ∑ i ∈ s, c i * f (u i) := Finset.sum_congr rfl fun i _ => by rw [hf_eq (u i), mul_add]

/-- On a parallelogram `G` whose vertices take only two distinct values `a < b` under an affine
function `t` (attaining both), the `{t = a}` and `{t = b}` vertex sets are two-point translates
`{a₁, a₁ + d}` and `{b₁, b₁ + d}` with `d ≠ 0`. -/
private lemma parallelogram_two_level_translate {G : Set E} (hPar : IsParallelogram G)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex G v → t v = a ∨ t v = b)
    (ha : ∃ v, IsVertex G v ∧ t v = a) (hb : ∃ v, IsVertex G v ∧ t v = b) :
    ∃ (a₁ b₁ d : E), d ≠ 0 ∧
      {v | IsVertex G v ∧ t v = a} = {a₁, a₁ + d} ∧
      {v | IsVertex G v ∧ t v = b} = {b₁, b₁ + d} := by
  classical
  rcases hPar with ⟨hdim2, e0, he0_inj, he0_img⟩
  let cast2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin (affineDim G) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.cast (by rw [hdim2])).symm
  let e : (Fin 2 → ℝ) →ᵃ[ℝ] E := e0.comp cast2.toAffineMap
  have he_inj : Function.Injective e := he0_inj.comp cast2.injective
  have he_img : e '' unitCube 2 = G := by
    rw [← he0_img]
    have hcube_cast : cast2 '' unitCube 2 = unitCube (affineDim G) := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩ i; exact hx _
      · intro hu; refine ⟨cast2.symm u, fun i => hu _, cast2.apply_symm_apply u⟩
    change (e0 ∘ cast2) '' unitCube 2 = e0 '' unitCube (affineDim G)
    rw [Set.image_comp, hcube_cast]
  let c00 : Fin 2 → ℝ := cornerVec (fun _ : Fin 2 => false)
  let c10 : Fin 2 → ℝ := cornerVec (fun i : Fin 2 => decide (i = 0))
  let c01 : Fin 2 → ℝ := cornerVec (fun i : Fin 2 => decide (i = 1))
  let c11 : Fin 2 → ℝ := cornerVec (fun _ : Fin 2 => true)
  let p00 := e c00; let p10 := e c10; let p01 := e c01; let p11 := e c11
  have hcorner_vert : ∀ w : Fin 2 → Bool, IsVertex G (e (cornerVec w)) := fun w => by
    have hmem : e (cornerVec w) ∈ G := he_img ▸ ⟨cornerVec w, cornerVec_mem_unitCube w, rfl⟩
    refine ⟨hmem, fun x hx y hy hseg => ?_⟩
    rw [← he_img] at hx hy
    rcases hx with ⟨ux, hux, rfl⟩; rcases hy with ⟨uy, huy, rfl⟩
    rcases hseg with ⟨r, s, hr, hs, hrs, hEq⟩
    have hcomb : e (r • ux + s • uy) = e (cornerVec w) := by
      have hline : r • ux + s • uy = AffineMap.lineMap ux uy s := by
        rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - s = r by linarith]
      have hline2 : r • e ux + s • e uy = AffineMap.lineMap (e ux) (e uy) s := by
        rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - s = r by linarith]
      rw [hline, AffineMap.apply_lineMap, ← hline2]; exact hEq
    have hu_eq : r • ux + s • uy = cornerVec w := he_inj hcomb
    have hux_eq : ux = cornerVec w := by
      ext i; have hi := congrFun hu_eq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVec] at hi
      have hx01 := hux i; have hy01 := huy i
      cases hw : w i <;> simp only [hw, cornerVec, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        nlinarith [hr, hs, hrs, hx01.1, hx01.2, hy01.1, hy01.2]
    exact congrArg e hux_eq
  have hcube_hull : unitCube 2 = convexHull ℝ ({c00, c10, c01, c11} : Set (Fin 2 → ℝ)) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0
      have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1
      let w00 := (1 - x 0) * (1 - x 1); let w10 := x 0 * (1 - x 1)
      let w01 := (1 - x 0) * x 1; let w11 := x 0 * x 1
      let wf : Fin 4 → ℝ := ![w00, w10, w01, w11]
      let pf : Fin 4 → (Fin 2 → ℝ) := ![c00, c10, c01, c11]
      have hsum : ∑ i : Fin 4, wf i = 1 := by
        rw [Fin.sum_univ_four]; simp [wf, w00, w10, w01, w11]; ring
      rw [convexHull_eq]
      refine ⟨Fin 4, Finset.univ, wf, pf, fun i _ => by fin_cases i <;> dsimp [wf, w00, w10, w01, w11] <;> nlinarith [hx0.1, hx0.2, hx1.1, hx1.2],
        hsum, fun i _ => by
          fin_cases i
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum, Fin.sum_univ_four]
      ext k; fin_cases k
      · simp [wf, pf, c00, c10, c01, c11, cornerVec, w00, w10, w01, w11]; ring
      · simp [wf, pf, c00, c10, c01, c11, cornerVec, w00, w10, w01, w11]; ring
    · refine convexHull_min ?_ (isConvexBody_unitCube 2).1
      rintro u (rfl | rfl | rfl | rfl) <;> exact cornerVec_mem_unitCube _
  have hG_verts : ∀ v, IsVertex G v ↔ v = p00 ∨ v = p10 ∨ v = p01 ∨ v = p11 := fun v => by
    constructor
    · intro hv
      have hG_hull : G = convexHull ℝ (({p00, p10, p01, p11} : Finset E) : Set E) := by
        rw [← he_img, hcube_hull, AffineMap.image_convexHull]
        congr 1; ext x; simp [p00, p10, p01, p11]
      rw [hG_hull] at hv
      have hmem := extremePoints_convexHull_subset hv
      simpa using hmem
    · rintro (rfl | rfl | rfl | rfl) <;> exact hcorner_vert _
  have hpar_eq : p11 - p10 = p01 - p00 := by
    have hc : c11 - c10 = c01 - c00 := by
      ext k; fin_cases k <;> simp [c00, c10, c01, c11, cornerVec]
    have h1 := e.linearMap_vsub c11 c10; have h2 := e.linearMap_vsub c01 c00
    simp only [vsub_eq_sub] at h1 h2; rw [← h1, ← h2, hc]
  have hpar_eq2 : p11 - p01 = p10 - p00 := by
    calc p11 - p01 = (p11 - p10) + (p10 - p01) := by abel
      _ = (p01 - p00) + (p10 - p01) := by rw [hpar_eq]
      _ = p10 - p00 := by abel
  have ht_par : t p11 - t p10 = t p01 - t p00 := by
    have h1 := t.linearMap_vsub p11 p10; have h2 := t.linearMap_vsub p01 p00
    simp only [vsub_eq_sub] at h1 h2; rw [← h1, ← h2, hpar_eq]
  have hd1_ne : p10 - p00 ≠ 0 := fun h0 => by
    have h1 : c10 = c00 := he_inj (sub_eq_zero.mp h0)
    have := congrFun h1 0; simp [c10, c00, cornerVec] at this
  have hd2_ne : p01 - p00 ≠ 0 := fun h0 => by
    have h1 : c01 = c00 := he_inj (sub_eq_zero.mp h0)
    have := congrFun h1 1; simp [c01, c00, cornerVec] at this
  have h00 := ht p00 ((hG_verts p00).mpr (Or.inl rfl))
  have h10 := ht p10 ((hG_verts p10).mpr (Or.inr (Or.inl rfl)))
  have h01 := ht p01 ((hG_verts p01).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have h11 := ht p11 ((hG_verts p11).mpr (Or.inr (Or.inr (Or.inr rfl))))
  have hne_all : ∀ x, (∀ v, IsVertex G v → t v = x) → False := fun x hall => by
    rcases ha with ⟨va, hva, hta⟩; rcases hb with ⟨vb, hvb, htb⟩
    have := hall va hva; have := hall vb hvb; linarith
  rcases h00 with h00 | h00 <;> rcases h10 with h10 | h10 <;>
    rcases h01 with h01 | h01 <;> rcases h11 with h11 | h11
  · exfalso; exact hne_all a fun v hv => by rcases (hG_verts v).mp hv with rfl | rfl | rfl | rfl <;> assumption
  · linarith
  · linarith
  · refine ⟨p00, p01, p10 - p00, hd1_ne, ?_, ?_⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · exact Or.inl rfl
        · exact Or.inr (by abel)
        · linarith
        · linarith
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h00⟩
        · exact ⟨Or.inr (Or.inl (by abel)), by rw [show p00 + (p10 - p00) = p10 by abel]; exact h10⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · linarith
        · linarith
        · exact Or.inl rfl
        · exact Or.inr (by rw [← hpar_eq2]; abel)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h01⟩
        · have heq : p01 + (p10 - p00) = p11 := by rw [← hpar_eq2]; abel
          exact ⟨Or.inr (Or.inr (Or.inr heq)), by rw [heq]; exact h11⟩
  · linarith
  · refine ⟨p00, p10, p01 - p00, hd2_ne, ?_, ?_⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr (by abel)
        · linarith
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h00⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (by abel))), by rw [show p00 + (p01 - p00) = p01 by abel]; exact h01⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · linarith
        · exact Or.inl rfl
        · linarith
        · exact Or.inr (by rw [← hpar_eq]; abel)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h10⟩
        · have heq : p10 + (p01 - p00) = p11 := by rw [← hpar_eq]; abel
          exact ⟨Or.inr (Or.inr (Or.inr heq)), by rw [heq]; exact h11⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · refine ⟨p10, p00, p01 - p00, hd2_ne, ?_, ?_⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · linarith
        · exact Or.inl rfl
        · linarith
        · exact Or.inr (by rw [← hpar_eq]; abel)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h10⟩
        · have heq : p10 + (p01 - p00) = p11 := by rw [← hpar_eq]; abel
          exact ⟨Or.inr (Or.inr (Or.inr heq)), by rw [heq]; exact h11⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · exact Or.inl rfl
        · linarith
        · exact Or.inr (by abel)
        · linarith
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h00⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (by abel))), by rw [show p00 + (p01 - p00) = p01 by abel]; exact h01⟩
  · linarith
  · refine ⟨p01, p00, p10 - p00, hd1_ne, ?_, ?_⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · linarith
        · linarith
        · exact Or.inl rfl
        · exact Or.inr (by rw [← hpar_eq2]; abel)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h01⟩
        · have heq : p01 + (p10 - p00) = p11 := by rw [← hpar_eq2]; abel
          exact ⟨Or.inr (Or.inr (Or.inr heq)), by rw [heq]; exact h11⟩
    · ext v; simp only [Set.mem_setOf_eq, hG_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, htv⟩
        · exact Or.inl rfl
        · exact Or.inr (by abel)
        · linarith
        · linarith
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h00⟩
        · exact ⟨Or.inr (Or.inl (by abel)), by rw [show p00 + (p10 - p00) = p10 by abel]; exact h10⟩
  · linarith
  · linarith
  · exfalso; exact hne_all b fun v hv => by rcases (hG_verts v).mp hv with rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 800000 in
/-- **Lemma 4.1 (`\label{lem:p-prism}`):** Two-level face under Theorem 1.8 hypotheses has
translate end sections. -/
theorem lemma_4_1 {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty) (h3 : IsThreeLevel K)
    (hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : ∃ v, IsVertex K v ∧ t v = a) (hb : ∃ v, IsVertex K v ∧ t v = b) :
    ∃ w : E, {x ∈ K | t x = b} = (fun x => x + w) '' {x ∈ K | t x = a} := by
  classical
  let _ := h3
  obtain ⟨V, hV_eq, hK_eq⟩ := polytope_vertices_finset hPoly
  let VA : Finset E := V.filter fun v => t v = a
  let VB : Finset E := V.filter fun v => t v = b
  obtain ⟨a₀, ha₀_v, ha₀_t⟩ := ha
  obtain ⟨b₀, hb₀_v, hb₀_t⟩ := hb
  have ha₀VA : a₀ ∈ VA := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hV_eq.symm ▸ ha₀_v), ha₀_t⟩
  have hb₀VB : b₀ ∈ VB := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hV_eq.symm ▸ hb₀_v), hb₀_t⟩
  have hVA_ne : VA.Nonempty := ⟨a₀, ha₀VA⟩
  have hVB_ne : VB.Nonempty := ⟨b₀, hb₀VB⟩
  -- Check that t is bounded in [a, b] on K and the end sections A, B are convex hulls of VA, VB!
  have ht_bounds : ∀ x ∈ K, a ≤ t x ∧ t x ≤ b := fun x hx => by
    rw [hK_eq, convexHull_eq] at hx
    rcases hx with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
    rw [affineMap_apply_centerMass t s c u hc1]
    constructor
    · calc a = ∑ i ∈ s, c i * a := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ ∑ i ∈ s, c i * t (u i) := Finset.sum_le_sum fun i hi => by
            have hv : IsVertex K (u i) := show u i ∈ {v | IsVertex K v} from hV_eq ▸ huV i hi
            rcases ht (u i) hv with h | h
            · rw [h]
            · rw [h]; exact mul_le_mul_of_nonneg_left (le_of_lt hab) (hc0 i hi)
    · calc ∑ i ∈ s, c i * t (u i) ≤ ∑ i ∈ s, c i * b := Finset.sum_le_sum fun i hi => by
            have hv : IsVertex K (u i) := show u i ∈ {v | IsVertex K v} from hV_eq ▸ huV i hi
            rcases ht (u i) hv with h | h
            · rw [h]; exact mul_le_mul_of_nonneg_left (le_of_lt hab) (hc0 i hi)
            · rw [h]
        _ = b := by rw [← Finset.sum_mul, hc1, one_mul]
  let A : Set E := {x ∈ K | t x = a}
  let B : Set E := {x ∈ K | t x = b}
  have hA_exp : IsExposedFace K A := ⟨fun _ h => h.1, ⟨a₀, ha₀_v.1, ha₀_t⟩,
    t - AffineMap.const ℝ E a, fun x hx => sub_nonneg.mpr (ht_bounds x hx).1,
    by ext x; change x ∈ A ↔ x ∈ K ∧ t x - a = 0; simp only [A, Set.mem_setOf_eq, sub_eq_zero]⟩
  have hB_exp : IsExposedFace K B := ⟨fun _ h => h.1, ⟨b₀, hb₀_v.1, hb₀_t⟩,
    AffineMap.const ℝ E b - t, fun x hx => sub_nonneg.mpr (ht_bounds x hx).2,
    by ext x; change x ∈ B ↔ x ∈ K ∧ b - t x = 0; simp only [B, Set.mem_setOf_eq, sub_eq_zero]; tauto⟩
  have hA_hull : A = convexHull ℝ (VA : Set E) := by
    have h := exposedFace_eq_convexHull_filter (S := V) (φ := t - AffineMap.const ℝ E a)
      (fun v hv => sub_nonneg.mpr (ht_bounds v (hK_eq ▸ hv)).1)
    rw [← hK_eq] at h
    calc A = {x ∈ K | (t - AffineMap.const ℝ E a) x = 0} := by
          ext x; change x ∈ A ↔ x ∈ K ∧ t x - a = 0; simp only [A, Set.mem_setOf_eq, sub_eq_zero]
      _ = convexHull ℝ (({s ∈ V | (t - AffineMap.const ℝ E a) s = 0} : Finset E) : Set E) := h
      _ = convexHull ℝ (VA : Set E) := by
          congr 1; ext v
          simp only [Finset.mem_coe, Finset.mem_filter, VA]
          change (v ∈ V ∧ t v - a = 0) ↔ (v ∈ V ∧ t v = a)
          simp only [sub_eq_zero]
  have hB_hull : B = convexHull ℝ (VB : Set E) := by
    have h := exposedFace_eq_convexHull_filter (S := V) (φ := AffineMap.const ℝ E b - t)
      (fun v hv => sub_nonneg.mpr (ht_bounds v (hK_eq ▸ hv)).2)
    rw [← hK_eq] at h
    calc B = {x ∈ K | (AffineMap.const ℝ E b - t) x = 0} := by
          ext x; change x ∈ B ↔ x ∈ K ∧ b - t x = 0; simp only [B, Set.mem_setOf_eq, sub_eq_zero]; tauto
      _ = convexHull ℝ (({s ∈ V | (AffineMap.const ℝ E b - t) s = 0} : Finset E) : Set E) := h
      _ = convexHull ℝ (VB : Set E) := by
          congr 1; ext v
          simp only [Finset.mem_coe, Finset.mem_filter, VB]
          change (v ∈ V ∧ b - t v = 0) ↔ (v ∈ V ∧ t v = b)
          simp only [sub_eq_zero]; tauto
  -- Horizontal subspace W = ker t.linear, with projection π : E →ₗ W along p₀ = (b - a)⁻¹ • (b₀ - a₀)!
  let W : Submodule ℝ E := LinearMap.ker t.linear
  let p₀ : E := (b - a)⁻¹ • (b₀ - a₀)
  have ht_p₀ : t.linear p₀ = 1 := by
    have h1 := t.linearMap_vsub b₀ a₀
    simp only [vsub_eq_sub, hb₀_t, ha₀_t] at h1
    simp only [p₀, map_smul, smul_eq_mul, h1, inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hab))]
  let π : E →ₗ[ℝ] W :=
    { toFun := fun x => ⟨x - (t.linear x) • p₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, ht_p₀, mul_one, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun c x => Subtype.ext (by simp [smul_sub, smul_smul]) }
  have hπ_sub_mem : ∀ {x y : E}, t x = t y → x - y ∈ W := fun {x y} hxy => by
    have h1 := t.linearMap_vsub x y; simp only [vsub_eq_sub, hxy, sub_self] at h1
    exact LinearMap.mem_ker.mpr h1
  have hπ_diff : ∀ (ξ : Module.Dual ℝ W) {x y : E} (hxy : t x = t y),
      (ξ.comp π) x - (ξ.comp π) y = ξ ⟨x - y, hπ_sub_mem hxy⟩ := fun ξ {x y} hxy => by
    have hker : t.linear (x - y) = 0 := hπ_sub_mem hxy
    change ξ (π x) - ξ (π y) = ξ ⟨x - y, hπ_sub_mem hxy⟩
    rw [← map_sub, ← map_sub]
    congr 1; apply Subtype.ext
    simp [π, hker]
  let pairsAB : Finset (E × E) := (VA ×ˢ VA ∪ VB ×ˢ VB).filter fun p => p.1 ≠ p.2
  have hpairs_t : ∀ p ∈ pairsAB, t p.1 = t p.2 := fun p hp => by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hp).1 with h | h
    · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.symm
    · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2.symm
  let Dset : Finset W := pairsAB.attach.image fun p => ⟨p.1.1 - p.1.2, hπ_sub_mem (hpairs_t p.1 p.2)⟩
  have hD_ne : ∀ v ∈ Dset, v ≠ 0 := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨⟨⟨x, y⟩, hp⟩, _, rfl⟩
    intro h0; exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp (congrArg Subtype.val h0))
  have hmem_D_A : ∀ u (hu : u ∈ VA) v (hv : v ∈ VA), u ≠ v →
      (⟨u - v, hπ_sub_mem ((Finset.mem_filter.mp hu).2.trans
        (Finset.mem_filter.mp hv).2.symm)⟩ : W) ∈ Dset := fun u hu v hv huv => by
    have hp : (u, v) ∈ pairsAB := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu, hv⟩), huv⟩
    exact Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, rfl⟩
  have hmem_D_B : ∀ u (hu : u ∈ VB) v (hv : v ∈ VB), u ≠ v →
      (⟨u - v, hπ_sub_mem ((Finset.mem_filter.mp hu).2.trans
        (Finset.mem_filter.mp hv).2.symm)⟩ : W) ∈ Dset := fun u hu v hv huv => by
    have hp : (u, v) ∈ pairsAB := Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu, hv⟩), huv⟩
    exact Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, rfl⟩
  -- For any generic ξ, unique maximizer on VA and VB!
  have huniq_A : ∀ ξ : Module.Dual ℝ W, (∀ v ∈ Dset, ξ v ≠ 0) →
      ∃! x ∈ VA, ∀ y ∈ VA, (ξ.comp π) y ≤ (ξ.comp π) x := fun ξ hgen => by
    obtain ⟨x, hx, hmax⟩ := VA.exists_max_image (ξ.comp π) hVA_ne
    refine ⟨x, ⟨hx, hmax⟩, fun y ⟨hy, hmaxy⟩ => ?_⟩
    by_contra hne
    have heq : (ξ.comp π) y = (ξ.comp π) x := le_antisymm (hmax y hy) (hmaxy x hx)
    have h0 : ξ ⟨y - x, hπ_sub_mem ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)⟩ = 0 := by
      rw [← hπ_diff ξ ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm), heq, sub_self]
    exact hgen _ (hmem_D_A y hy x hx hne) h0
  have huniq_B : ∀ ξ : Module.Dual ℝ W, (∀ v ∈ Dset, ξ v ≠ 0) →
      ∃! x ∈ VB, ∀ y ∈ VB, (ξ.comp π) y ≤ (ξ.comp π) x := fun ξ hgen => by
    obtain ⟨x, hx, hmax⟩ := VB.exists_max_image (ξ.comp π) hVB_ne
    refine ⟨x, ⟨hx, hmax⟩, fun y ⟨hy, hmaxy⟩ => ?_⟩
    by_contra hne
    have heq : (ξ.comp π) y = (ξ.comp π) x := le_antisymm (hmax y hy) (hmaxy x hx)
    have h0 : ξ ⟨y - x, hπ_sub_mem ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)⟩ = 0 := by
      rw [← hπ_diff ξ ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm), heq, sub_self]
    exact hgen _ (hmem_D_B y hy x hx hne) h0
  let vA : Module.Dual ℝ W → E := fun ξ =>
    if h : ∀ v ∈ Dset, ξ v ≠ 0 then Classical.choose (huniq_A ξ h) else a₀
  let vB : Module.Dual ℝ W → E := fun ξ =>
    if h : ∀ v ∈ Dset, ξ v ≠ 0 then Classical.choose (huniq_B ξ h) else b₀
  have hvA_spec : ∀ ξ (h : ∀ v ∈ Dset, ξ v ≠ 0), vA ξ ∈ VA ∧ ∀ y ∈ VA, (ξ.comp π) y ≤ (ξ.comp π) (vA ξ) :=
    fun ξ h => by simp only [vA, dif_pos h]; exact (Classical.choose_spec (huniq_A ξ h)).1
  have hvB_spec : ∀ ξ (h : ∀ v ∈ Dset, ξ v ≠ 0), vB ξ ∈ VB ∧ ∀ y ∈ VB, (ξ.comp π) y ≤ (ξ.comp π) (vB ξ) :=
    fun ξ h => by simp only [vB, dif_pos h]; exact (Classical.choose_spec (huniq_B ξ h)).1
  have hvA_eq : ∀ ξ (h : ∀ v ∈ Dset, ξ v ≠ 0) x, x ∈ VA → (∀ y ∈ VA, (ξ.comp π) y ≤ (ξ.comp π) x) → vA ξ = x :=
    fun ξ h x hx hmax => by
      simp only [vA, dif_pos h]
      exact ((Classical.choose_spec (huniq_A ξ h)).2 x ⟨hx, hmax⟩).symm
  have hvB_eq : ∀ ξ (h : ∀ v ∈ Dset, ξ v ≠ 0) x, x ∈ VB → (∀ y ∈ VB, (ξ.comp π) y ≤ (ξ.comp π) x) → vB ξ = x :=
    fun ξ h x hx hmax => by
      simp only [vB, dif_pos h]
      exact ((Classical.choose_spec (huniq_B ξ h)).2 x ⟨hx, hmax⟩).symm
  -- Apply simple_crossing_const to F ξ = vB ξ - vA ξ!
  let F : Module.Dual ℝ W → E := fun ξ => vB ξ - vA ξ
  have hF_const : ∀ ξ₁ ξ₂ : Module.Dual ℝ W,
      (∀ v ∈ Dset, ξ₁ v ≠ 0) → (∀ v ∈ Dset, ξ₂ v ≠ 0) → F ξ₁ = F ξ₂ := by
    refine simple_crossing_const Dset hD_ne F ?_ ?_
    · -- Same sign chamber ⇒ same maximizers vA and vB
      intro ξ₁ ξ₂ hsign hξ₁
      have hξ₂ : ∀ v ∈ Dset, ξ₂ v ≠ 0 := fun v hv h0 => by
        rcases lt_or_gt_of_ne (hξ₁ v hv) with hneg | hpos
        · have := (hsign v hv).2.mp hneg; linarith
        · have := (hsign v hv).1.mp hpos; linarith
      have hA_eq : vA ξ₁ = vA ξ₂ := by
        refine (hvA_eq ξ₂ hξ₂ (vA ξ₁) (hvA_spec ξ₁ hξ₁).1 fun y hy => ?_).symm
        by_cases hyx : y = vA ξ₁
        · rw [hyx]
        · have h1 := (hvA_spec ξ₁ hξ₁).2 y hy
          have ht_eq := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp (hvA_spec ξ₁ hξ₁).1).2.symm
          have hne := hξ₁ _ (hmem_D_A y hy (vA ξ₁) (hvA_spec ξ₁ hξ₁).1 hyx)
          have hlt1 : ξ₁ ⟨y - vA ξ₁, hπ_sub_mem ht_eq⟩ < 0 := by
            rw [← hπ_diff ξ₁ ht_eq] at hne ⊢; exact lt_of_le_of_ne (sub_nonpos.mpr h1) hne
          have hlt2 := (hsign _ (hmem_D_A y hy (vA ξ₁) (hvA_spec ξ₁ hξ₁).1 hyx)).2.mp hlt1
          rw [← hπ_diff ξ₂ ht_eq] at hlt2; linarith
      have hB_eq : vB ξ₁ = vB ξ₂ := by
        refine (hvB_eq ξ₂ hξ₂ (vB ξ₁) (hvB_spec ξ₁ hξ₁).1 fun y hy => ?_).symm
        by_cases hyx : y = vB ξ₁
        · rw [hyx]
        · have h1 := (hvB_spec ξ₁ hξ₁).2 y hy
          have ht_eq := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp (hvB_spec ξ₁ hξ₁).1).2.symm
          have hne := hξ₁ _ (hmem_D_B y hy (vB ξ₁) (hvB_spec ξ₁ hξ₁).1 hyx)
          have hlt1 : ξ₁ ⟨y - vB ξ₁, hπ_sub_mem ht_eq⟩ < 0 := by
            rw [← hπ_diff ξ₁ ht_eq] at hne ⊢; exact lt_of_le_of_ne (sub_nonpos.mpr h1) hne
          have hlt2 := (hsign _ (hmem_D_B y hy (vB ξ₁) (hvB_spec ξ₁ hξ₁).1 hyx)).2.mp hlt1
          rw [← hπ_diff ξ₂ ht_eq] at hlt2; linarith
      dsimp only [F]; rw [hA_eq, hB_eq]
    · -- Simple crossing at (ξ₀, η, v₀): maximizing faces MA ⊆ VA and MB ⊆ VB!
      intro ξ₀ η v₀ hv₀D hξ₀v₀ hηv₀ hprop
      obtain ⟨xA0, hxA0, hmaxA0⟩ := VA.exists_max_image (ξ₀.comp π) hVA_ne
      obtain ⟨xB0, hxB0, hmaxB0⟩ := VB.exists_max_image (ξ₀.comp π) hVB_ne
      let maxA : ℝ := (ξ₀.comp π) xA0
      let maxB : ℝ := (ξ₀.comp π) xB0
      let MA : Finset E := VA.filter fun y => (ξ₀.comp π) y = maxA
      let MB : Finset E := VB.filter fun y => (ξ₀.comp π) y = maxB
      have hMA_ne : MA.Nonempty := ⟨xA0, Finset.mem_filter.mpr ⟨hxA0, rfl⟩⟩
      have hMB_ne : MB.Nonempty := ⟨xB0, Finset.mem_filter.mpr ⟨hxB0, rfl⟩⟩
      -- Choose small ε₀ > 0 preserving all strict inequalities on Dset (those with ξ₀ v ≠ 0)
      let Dnz := Dset.filter fun v => ξ₀ v ≠ 0
      have hε₀_ex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (∀ v ∈ Dnz, (0 < ξ₀ v → 0 < (ξ₀ + ε • η) v ∧ 0 < (ξ₀ - ε • η) v) ∧
            (ξ₀ v < 0 → (ξ₀ + ε • η) v < 0 ∧ (ξ₀ - ε • η) v < 0)) := by
        by_cases hDe : Dnz = ∅
        · exact ⟨1, zero_lt_one, fun _ _ _ v hv => False.elim (by rw [hDe] at hv; exact Finset.notMem_empty _ hv)⟩
        · let bd : W → ℝ := fun v => |ξ₀ v| / (2 * (|η v| + 1))
          have hbd_pos : ∀ v ∈ Dnz, 0 < bd v := fun v hv =>
            div_pos (abs_pos.mpr (Finset.mem_filter.mp hv).2) (by positivity)
          have hne_bd : (Dnz.image bd).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hDe).image bd
          let ε₀ := (Dnz.image bd).min' hne_bd
          have hε₀_pos : 0 < ε₀ := by
            obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_bd)
            dsimp only [ε₀]; rw [← hvEq]; exact hbd_pos v hv
          refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle v hv => ?_⟩
          have hle : ε ≤ bd v := le_trans hεle (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
          have hmul : ε * (|η v| + 1) ≤ |ξ₀ v| / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|η v| + 1))).mp hle; linarith
          have habs : |ε * η v| ≤ |ξ₀ v| / 2 := by
            rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg (η v)]
          have h1 := (abs_le.mp habs).1; have h2 := (abs_le.mp habs).2
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          constructor
          · intro hpos; rw [abs_of_pos hpos] at h1 h2; exact ⟨by linarith, by linarith⟩
          · intro hneg; rw [abs_of_neg hneg] at h1 h2; exact ⟨by linarith, by linarith⟩
      obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := hε₀_ex
      -- For every ε ∈ (0, ε₀], both ξ₀ ± ε η are generic on Dset, and maximize on MA / MB according to ±η!
      have hgen_pm : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (∀ v ∈ Dset, (ξ₀ + ε • η) v ≠ 0) ∧ (∀ v ∈ Dset, (ξ₀ - ε • η) v ≠ 0) := fun ε hε0 hεle => by
        constructor <;> intro v hvD
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hD_ne _ hvD (by simp [hc])
            simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_add]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hneg | hpos
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hneg).1
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hpos).1
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hD_ne _ hvD (by simp [hc])
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_sub]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hneg | hpos
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hneg).2
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hpos).2
      -- Also for ε ∈ (0, ε₀], vA (ξ₀ + ε η) maximizes η on MA and vA (ξ₀ - ε η) minimizes η on MA (and same for B)!
      have hvA_pm : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (vA (ξ₀ + ε • η) ∈ MA ∧ ∀ y ∈ MA, (η.comp π) y ≤ (η.comp π) (vA (ξ₀ + ε • η))) ∧
          (vA (ξ₀ - ε • η) ∈ MA ∧ ∀ y ∈ MA, (η.comp π) (vA (ξ₀ - ε • η)) ≤ (η.comp π) y) := by
        intro ε hε0 hεle
        obtain ⟨hgp, hgm⟩ := hgen_pm ε hε0 hεle
        constructor
        · have hx := hvA_spec (ξ₀ + ε • η) hgp
          have hxMA : vA (ξ₀ + ε • η) ∈ MA := by
            refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmaxA0 _ hx.1) ?_⟩
            by_contra hlt; push Not at hlt
            have ht_eq := (Finset.mem_filter.mp hx.1).2.trans (Finset.mem_filter.mp hxA0).2.symm
            have hne : vA (ξ₀ + ε • η) ≠ xA0 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hneg0 : ξ₀ ⟨vA (ξ₀ + ε • η) - xA0, hπ_sub_mem ht_eq⟩ < 0 := by
              rw [← hπ_diff ξ₀ ht_eq]; linarith
            have hvN : ⟨vA (ξ₀ + ε • η) - xA0, hπ_sub_mem ht_eq⟩ ∈ Dnz :=
              Finset.mem_filter.mpr ⟨hmem_D_A _ hx.1 _ hxA0 hne, ne_of_lt hneg0⟩
            have hneg_p := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).1
            rw [← hπ_diff (ξ₀ + ε • η) ht_eq] at hneg_p
            have := hx.2 xA0 hxA0; linarith
          refine ⟨hxMA, fun y hy => ?_⟩
          have hyA : y ∈ VA := (Finset.mem_filter.mp hy).1
          have h1 := hx.2 y hyA
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
          have hy0 : (ξ₀.comp π) y = maxA := (Finset.mem_filter.mp hy).2
          have hx0 : (ξ₀.comp π) (vA (ξ₀ + ε • η)) = maxA := (Finset.mem_filter.mp hxMA).2
          simp only [LinearMap.comp_apply] at hy0 hx0 ⊢
          nlinarith
        · have hx := hvA_spec (ξ₀ - ε • η) hgm
          have hxMA : vA (ξ₀ - ε • η) ∈ MA := by
            refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmaxA0 _ hx.1) ?_⟩
            by_contra hlt; push Not at hlt
            have ht_eq := (Finset.mem_filter.mp hx.1).2.trans (Finset.mem_filter.mp hxA0).2.symm
            have hne : vA (ξ₀ - ε • η) ≠ xA0 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hneg0 : ξ₀ ⟨vA (ξ₀ - ε • η) - xA0, hπ_sub_mem ht_eq⟩ < 0 := by
              rw [← hπ_diff ξ₀ ht_eq]; linarith
            have hvN : ⟨vA (ξ₀ - ε • η) - xA0, hπ_sub_mem ht_eq⟩ ∈ Dnz :=
              Finset.mem_filter.mpr ⟨hmem_D_A _ hx.1 _ hxA0 hne, ne_of_lt hneg0⟩
            have hneg_m := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).2
            rw [← hπ_diff (ξ₀ - ε • η) ht_eq] at hneg_m
            have := hx.2 xA0 hxA0; linarith
          refine ⟨hxMA, fun y hy => ?_⟩
          have hyA : y ∈ VA := (Finset.mem_filter.mp hy).1
          have h1 := hx.2 y hyA
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
          have hy0 : (ξ₀.comp π) y = maxA := (Finset.mem_filter.mp hy).2
          have hx0 : (ξ₀.comp π) (vA (ξ₀ - ε • η)) = maxA := (Finset.mem_filter.mp hxMA).2
          simp only [LinearMap.comp_apply] at hy0 hx0 ⊢
          nlinarith
      have hvB_pm : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (vB (ξ₀ + ε • η) ∈ MB ∧ ∀ y ∈ MB, (η.comp π) y ≤ (η.comp π) (vB (ξ₀ + ε • η))) ∧
          (vB (ξ₀ - ε • η) ∈ MB ∧ ∀ y ∈ MB, (η.comp π) (vB (ξ₀ - ε • η)) ≤ (η.comp π) y) := by
        intro ε hε0 hεle
        obtain ⟨hgp, hgm⟩ := hgen_pm ε hε0 hεle
        constructor
        · have hx := hvB_spec (ξ₀ + ε • η) hgp
          have hxMB : vB (ξ₀ + ε • η) ∈ MB := by
            refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmaxB0 _ hx.1) ?_⟩
            by_contra hlt; push Not at hlt
            have ht_eq := (Finset.mem_filter.mp hx.1).2.trans (Finset.mem_filter.mp hxB0).2.symm
            have hne : vB (ξ₀ + ε • η) ≠ xB0 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hneg0 : ξ₀ ⟨vB (ξ₀ + ε • η) - xB0, hπ_sub_mem ht_eq⟩ < 0 := by
              rw [← hπ_diff ξ₀ ht_eq]; linarith
            have hvN : ⟨vB (ξ₀ + ε • η) - xB0, hπ_sub_mem ht_eq⟩ ∈ Dnz :=
              Finset.mem_filter.mpr ⟨hmem_D_B _ hx.1 _ hxB0 hne, ne_of_lt hneg0⟩
            have hneg_p := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).1
            rw [← hπ_diff (ξ₀ + ε • η) ht_eq] at hneg_p
            have := hx.2 xB0 hxB0; linarith
          refine ⟨hxMB, fun y hy => ?_⟩
          have hyB : y ∈ VB := (Finset.mem_filter.mp hy).1
          have h1 := hx.2 y hyB
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
          have hy0 : (ξ₀.comp π) y = maxB := (Finset.mem_filter.mp hy).2
          have hx0 : (ξ₀.comp π) (vB (ξ₀ + ε • η)) = maxB := (Finset.mem_filter.mp hxMB).2
          simp only [LinearMap.comp_apply] at hy0 hx0 ⊢
          nlinarith
        · have hx := hvB_spec (ξ₀ - ε • η) hgm
          have hxMB : vB (ξ₀ - ε • η) ∈ MB := by
            refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmaxB0 _ hx.1) ?_⟩
            by_contra hlt; push Not at hlt
            have ht_eq := (Finset.mem_filter.mp hx.1).2.trans (Finset.mem_filter.mp hxB0).2.symm
            have hne : vB (ξ₀ - ε • η) ≠ xB0 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hneg0 : ξ₀ ⟨vB (ξ₀ - ε • η) - xB0, hπ_sub_mem ht_eq⟩ < 0 := by
              rw [← hπ_diff ξ₀ ht_eq]; linarith
            have hvN : ⟨vB (ξ₀ - ε • η) - xB0, hπ_sub_mem ht_eq⟩ ∈ Dnz :=
              Finset.mem_filter.mpr ⟨hmem_D_B _ hx.1 _ hxB0 hne, ne_of_lt hneg0⟩
            have hneg_m := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).2
            rw [← hπ_diff (ξ₀ - ε • η) ht_eq] at hneg_m
            have := hx.2 xB0 hxB0; linarith
          refine ⟨hxMB, fun y hy => ?_⟩
          have hyB : y ∈ VB := (Finset.mem_filter.mp hy).1
          have h1 := hx.2 y hyB
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
          have hy0 : (ξ₀.comp π) y = maxB := (Finset.mem_filter.mp hy).2
          have hx0 : (ξ₀.comp π) (vB (ξ₀ - ε • η)) = maxB := (Finset.mem_filter.mp hxMB).2
          simp only [LinearMap.comp_apply] at hy0 hx0 ⊢
          nlinarith
      refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle => ?_⟩
      -- Case 1: Both MA and MB have cardinality 1!
      by_cases hsing : MA.card ≤ 1 ∧ MB.card ≤ 1
      · obtain ⟨⟨haP, _⟩, ⟨haM, _⟩⟩ := hvA_pm ε hε0 hεle
        obtain ⟨⟨hbP, _⟩, ⟨hbM, _⟩⟩ := hvB_pm ε hε0 hεle
        have hAeq : vA (ξ₀ + ε • η) = vA (ξ₀ - ε • η) := Finset.card_le_one.mp hsing.1 _ haP _ haM
        have hBeq : vB (ξ₀ + ε • η) = vB (ξ₀ - ε • η) := Finset.card_le_one.mp hsing.2 _ hbP _ hbM
        dsimp only [F]; rw [hAeq, hBeq]
      · -- Case 2: At least one of MA, MB has ≥ 2 vertices ⇒ exposed face G = conv (MA ∪ MB) is a 2-face!
        let slope : ℝ := (maxB - maxA) / (b - a)
        let ψ : E →ᵃ[ℝ] ℝ :=
          AffineMap.const ℝ E maxA - (ξ₀.comp π).toAffineMap +
            slope • (t - AffineMap.const ℝ E a)
        have hψ_eval : ∀ x : E, ψ x = maxA - (ξ₀.comp π) x + slope * (t x - a) := fun x => by
          change (maxA - (ξ₀.comp π) x) + slope * (t x - a) = _; rfl
        have hψ_VA : ∀ v ∈ VA, 0 ≤ ψ v ∧ (ψ v = 0 ↔ v ∈ MA) := fun v hv => by
          have htv : t v = a := (Finset.mem_filter.mp hv).2
          rw [hψ_eval, htv, sub_self, mul_zero, add_zero]
          refine ⟨sub_nonneg.mpr (hmaxA0 v hv), ?_⟩
          rw [sub_eq_zero]; simp only [MA, Finset.mem_filter, hv, true_and, eq_comm]
        have hψ_VB : ∀ v ∈ VB, 0 ≤ ψ v ∧ (ψ v = 0 ↔ v ∈ MB) := fun v hv => by
          have htv : t v = b := (Finset.mem_filter.mp hv).2
          rw [hψ_eval, htv]
          have hmul : slope * (b - a) = maxB - maxA := div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab))
          rw [hmul]
          have halg : maxA - (ξ₀.comp π) v + (maxB - maxA) = maxB - (ξ₀.comp π) v := by ring
          rw [halg]
          refine ⟨sub_nonneg.mpr (hmaxB0 v hv), ?_⟩
          rw [sub_eq_zero]; simp only [MB, Finset.mem_filter, hv, true_and, eq_comm]
        have hψ_nn : ∀ x ∈ K, 0 ≤ ψ x := fun x hx => by
          rw [hK_eq, convexHull_eq] at hx
          rcases hx with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
          rw [affineMap_apply_centerMass ψ s c u hc1]
          refine Finset.sum_nonneg fun i hi => mul_nonneg (hc0 i hi) ?_
          have huv : IsVertex K (u i) := show u i ∈ {v | IsVertex K v} from hV_eq ▸ huV i hi
          rcases ht (u i) huv with h | h
          · exact (hψ_VA _ (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (huV i hi), h⟩)).1
          · exact (hψ_VB _ (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (huV i hi), h⟩)).1
        let G : Set E := {x ∈ K | ψ x = 0}
        have hG_exp : IsExposedFace K G :=
          ⟨fun _ h => h.1, ⟨xA0, (show xA0 ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hxA0).1).1,
            (hψ_VA xA0 hxA0).2.mpr (Finset.mem_filter.mpr ⟨hxA0, rfl⟩)⟩, ψ, hψ_nn, rfl⟩
        have hG_hull : G = convexHull ℝ ((MA ∪ MB : Finset E) : Set E) := by
          have h := exposedFace_eq_convexHull_filter (S := V) (φ := ψ)
            (fun v hv => hψ_nn v (hK_eq ▸ hv))
          rw [← hK_eq] at h
          refine h.trans (congrArg (convexHull ℝ) ?_)
          ext v; simp only [Finset.coe_filter, Finset.coe_union, Set.mem_setOf_eq, Set.mem_union,
            Finset.mem_coe]
          constructor
          · rintro ⟨hvV, hψ0⟩
            rcases ht v (show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr hvV) with h | h
            · exact Or.inl ((hψ_VA v (Finset.mem_filter.mpr ⟨hvV, h⟩)).2.mp hψ0)
            · exact Or.inr ((hψ_VB v (Finset.mem_filter.mpr ⟨hvV, h⟩)).2.mp hψ0)
          · rintro (h | h)
            · have hvA := (Finset.mem_filter.mp h).1
              exact ⟨(Finset.mem_filter.mp hvA).1, (hψ_VA v hvA).2.mpr h⟩
            · have hvB := (Finset.mem_filter.mp h).1
              exact ⟨(Finset.mem_filter.mp hvB).1, (hψ_VB v hvB).2.mpr h⟩
        -- Compute affineDim G = 2!
        have hvecG : vectorSpan ℝ G = Submodule.span ℝ ({v₀.1, xB0 - xA0} : Set E) := by
          have hv0_neE : v₀.1 ≠ 0 := fun h => hD_ne v₀ hv₀D (Subtype.ext h)
          apply le_antisymm
          · rw [hG_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
              vectorSpan_def, Submodule.span_le]
            rintro _ ⟨p, hp, q, hq, rfl⟩
            have hmem_span : ∀ z ∈ (MA ∪ MB : Finset E), z - xA0 ∈ Submodule.span ℝ ({v₀.1, xB0 - xA0} : Set E) := fun z hz => by
              rcases Finset.mem_union.mp hz with hzA | hzB
              · by_cases hzeq : z = xA0
                · rw [hzeq, sub_self]; exact Submodule.zero_mem _
                · have htz := (Finset.mem_filter.mp (Finset.mem_filter.mp hzA).1).2.trans (Finset.mem_filter.mp hxA0).2.symm
                  have hξ0 : ξ₀ ⟨z - xA0, hπ_sub_mem htz⟩ = 0 := by
                    rw [← hπ_diff ξ₀ htz, (Finset.mem_filter.mp hzA).2]; exact sub_self maxA
                  obtain ⟨c, hc⟩ := hprop _ (hmem_D_A z (Finset.mem_filter.mp hzA).1 xA0 hxA0 hzeq) hξ0
                  have hEq : z - xA0 = c • v₀.1 := congrArg Subtype.val hc
                  rw [hEq]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
              · by_cases hzeq : z = xB0
                · rw [hzeq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
                · have htz := (Finset.mem_filter.mp (Finset.mem_filter.mp hzB).1).2.trans (Finset.mem_filter.mp hxB0).2.symm
                  have hξ0 : ξ₀ ⟨z - xB0, hπ_sub_mem htz⟩ = 0 := by
                    rw [← hπ_diff ξ₀ htz, (Finset.mem_filter.mp hzB).2]; exact sub_self maxB
                  obtain ⟨c, hc⟩ := hprop _ (hmem_D_B z (Finset.mem_filter.mp hzB).1 xB0 hxB0 hzeq) hξ0
                  have hEq : z - xB0 = c • v₀.1 := congrArg Subtype.val hc
                  have hsum : z - xA0 = c • v₀.1 + (xB0 - xA0) := by rw [← hEq]; abel
                  rw [hsum]
                  exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _)))
                    (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
            have hsub : p - q = (p - xA0) - (q - xA0) := by abel
            change p - q ∈ _
            rw [hsub]; exact Submodule.sub_mem _ (hmem_span p (Finset.mem_coe.mp hp)) (hmem_span q (Finset.mem_coe.mp hq))
          · rw [Submodule.span_le]
            rintro u (rfl | rfl)
            · -- Some pair of distinct vertices in MA or MB has difference c • v₀.1 with c ≠ 0!
              have hex_pair : ∃ p ∈ G, ∃ q ∈ G, ∃ c : ℝ, c ≠ 0 ∧ p - q = c • v₀.1 := by
                by_cases hMA2 : 1 < MA.card
                · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hMA2
                  have htz := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.trans
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.symm
                  have hξ0 : ξ₀ ⟨p - q, hπ_sub_mem htz⟩ = 0 := by
                    rw [← hπ_diff ξ₀ htz, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, sub_self]
                  obtain ⟨c, hc⟩ := hprop _ (hmem_D_A p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq) hξ0
                  have hcne : c ≠ 0 := fun h0 => by
                    have hEq := congrArg Subtype.val hc; rw [h0, zero_smul] at hEq; exact hpq (sub_eq_zero.mp hEq)
                  exact ⟨p, hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hp)),
                    q, hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hq)),
                    c, hcne, congrArg Subtype.val hc⟩
                · have hMB2 : 1 < MB.card := by omega
                  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hMB2
                  have htz := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.trans
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.symm
                  have hξ0 : ξ₀ ⟨p - q, hπ_sub_mem htz⟩ = 0 := by
                    rw [← hπ_diff ξ₀ htz, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, sub_self]
                  obtain ⟨c, hc⟩ := hprop _ (hmem_D_B p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq) hξ0
                  have hcne : c ≠ 0 := fun h0 => by
                    have hEq := congrArg Subtype.val hc; rw [h0, zero_smul] at hEq; exact hpq (sub_eq_zero.mp hEq)
                  exact ⟨p, hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ hp)),
                    q, hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ hq)),
                    c, hcne, congrArg Subtype.val hc⟩
              obtain ⟨p, hpG, q, hqG, c, hcne, hEq⟩ := hex_pair
              have hmem : p - q ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ hpG hqG
              rw [hEq] at hmem
              have := (vectorSpan ℝ G).smul_mem c⁻¹ hmem
              rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
            · exact vsub_mem_vectorSpan ℝ
                (hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB0, rfl⟩))))
                (hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA0, rfl⟩))))
        have hG_dim2 : affineDim G = 2 := by
          rw [affineDim, hvecG]
          have hind : LinearIndependent ℝ ![v₀.1, xB0 - xA0] := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            rw [Fin.sum_univ_two] at hc
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
            have ht0 : t.linear (c 0 • v₀.1 + c 1 • (xB0 - xA0)) = 0 := by rw [hc, map_zero]
            have htv0 : t.linear v₀.1 = 0 := LinearMap.mem_ker.mp v₀.2
            have htBA : t.linear (xB0 - xA0) = b - a := by
              have h1 := t.linearMap_vsub xB0 xA0
              simp only [vsub_eq_sub, (Finset.mem_filter.mp hxB0).2, (Finset.mem_filter.mp hxA0).2] at h1
              exact h1
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, htv0, htBA, mul_zero, zero_add] at ht0
            have hc1 : c 1 = 0 := (mul_eq_zero.mp ht0).resolve_right (sub_ne_zero.mpr (ne_of_gt hab))
            rw [hc1, zero_smul, add_zero] at hc
            have hv0_ne : v₀.1 ≠ 0 := fun h => hD_ne v₀ hv₀D (Subtype.ext h)
            have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv0_ne
            intro i; fin_cases i; exact hc0; exact hc1
          have hrange : Set.range ![v₀.1, xB0 - xA0] = ({v₀.1, xB0 - xA0} : Set E) := by
            ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
          rw [← hrange, finrank_span_eq_card hind, Fintype.card_fin]
        -- Vertices of G are precisely MA ∪ MB!
        have hG_verts : ∀ v, IsVertex G v ↔ v ∈ MA ∨ v ∈ MB := fun v => by
          constructor
          · intro hv
            have hmem := extremePoints_convexHull_subset (hG_hull ▸ hv)
            exact Finset.mem_union.mp (Finset.mem_coe.mp hmem)
          · rintro (hv | hv)
            · have hvV : IsVertex K v := show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
              exact isVertex_of_subset_of_isVertex hG_exp.1 (hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hv))) hvV
            · have hvV : IsVertex K v := show v ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
              exact isVertex_of_subset_of_isVertex hG_exp.1 (hG_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ hv))) hvV
        have hG_two_lines : VerticesOnTwoParallelLines G := by
          refine ⟨t, ?_⟩
          have himg : t '' {v | IsVertex G v} = {a, b} := by
            ext r; constructor
            · rintro ⟨v, hv, rfl⟩
              rcases (hG_verts v).mp hv with h | h
              · exact Or.inl (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
              · exact Or.inr (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
            · rintro (rfl | rfl)
              · exact ⟨xA0, (hG_verts xA0).mpr (Or.inl (Finset.mem_filter.mpr ⟨hxA0, rfl⟩)), (Finset.mem_filter.mp hxA0).2⟩
              · exact ⟨xB0, (hG_verts xB0).mpr (Or.inr (Finset.mem_filter.mpr ⟨hxB0, rfl⟩)), (Finset.mem_filter.mp hxB0).2⟩
          rw [himg, Set.ncard_pair (ne_of_lt hab)]
        have hG_par : IsParallelogram G := hPara G ⟨hG_exp, hG_dim2⟩ hG_two_lines
        obtain ⟨a₁, b₁, d, hd_ne, hGa, hGb⟩ := parallelogram_two_level_translate hG_par t hab
          (fun v hv => by
            rcases (hG_verts v).mp hv with h | h
            · exact Or.inl (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
            · exact Or.inr (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
          ⟨xA0, (hG_verts xA0).mpr (Or.inl (Finset.mem_filter.mpr ⟨hxA0, rfl⟩)), (Finset.mem_filter.mp hxA0).2⟩
          ⟨xB0, (hG_verts xB0).mpr (Or.inr (Finset.mem_filter.mpr ⟨hxB0, rfl⟩)), (Finset.mem_filter.mp hxB0).2⟩
        have hMA_eq : (MA : Set E) = {a₁, a₁ + d} := by
          rw [← hGa]; ext v; simp only [Finset.mem_coe, Set.mem_setOf_eq, hG_verts]
          constructor
          · intro h; exact ⟨Or.inl h, (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩
          · rintro ⟨h | h, htv⟩
            · exact h
            · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2; linarith
        have hMB_eq : (MB : Set E) = {b₁, b₁ + d} := by
          rw [← hGb]; ext v; simp only [Finset.mem_coe, Set.mem_setOf_eq, hG_verts]
          constructor
          · intro h; exact ⟨Or.inr h, (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩
          · rintro ⟨h | h, htv⟩
            · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2; linarith
            · exact h
        have ha₁MA : a₁ ∈ MA := Finset.mem_coe.mp (hMA_eq.symm ▸ Set.mem_insert _ _)
        have ha₂MA : a₁ + d ∈ MA := Finset.mem_coe.mp (hMA_eq.symm ▸ Set.mem_insert_of_mem _ rfl)
        have hb₁MB : b₁ ∈ MB := Finset.mem_coe.mp (hMB_eq.symm ▸ Set.mem_insert _ _)
        have hb₂MB : b₁ + d ∈ MB := Finset.mem_coe.mp (hMB_eq.symm ▸ Set.mem_insert_of_mem _ rfl)
        have hd_t : t (a₁ + d) = t a₁ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂MA).1).2.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁MA).1).2.symm
        have hd_η_ne : (η.comp π) d ≠ 0 := by
          have hξ0 : ξ₀ ⟨(a₁ + d) - a₁, hπ_sub_mem hd_t⟩ = 0 := by
            rw [← hπ_diff ξ₀ hd_t, (Finset.mem_filter.mp ha₂MA).2, (Finset.mem_filter.mp ha₁MA).2, sub_self]
          have hne_a : a₁ + d ≠ a₁ := fun h => hd_ne (by simpa using h)
          obtain ⟨c, hc⟩ := hprop _ (hmem_D_A _ (Finset.mem_filter.mp ha₂MA).1 _ (Finset.mem_filter.mp ha₁MA).1 hne_a) hξ0
          have hc_ne : c ≠ 0 := fun h0 => hd_ne (by
            have h1 := congrArg Subtype.val hc; simp only [add_sub_cancel_left, h0, zero_smul] at h1; exact h1)
          have hd_eq : (⟨(a₁ + d) - a₁, hπ_sub_mem hd_t⟩ : W) = c • v₀ := hc
          have h1 : (η.comp π) d = η ⟨(a₁ + d) - a₁, hπ_sub_mem hd_t⟩ := by
            have := hπ_diff η hd_t; rw [map_add, add_sub_cancel_left] at this; exact this
          rw [h1, hd_eq, map_smul, smul_eq_mul]
          exact mul_ne_zero hc_ne hηv₀
        obtain ⟨⟨haP, hmaxAP⟩, ⟨haM, hminAM⟩⟩ := hvA_pm ε hε0 hεle
        obtain ⟨⟨hbP, hmaxBP⟩, ⟨hbM, hminBM⟩⟩ := hvB_pm ε hε0 hεle
        have hmemA_P : vA (ξ₀ + ε • η) = a₁ ∨ vA (ξ₀ + ε • η) = a₁ + d := by
          have : vA (ξ₀ + ε • η) ∈ (MA : Set E) := Finset.mem_coe.mpr haP; rwa [hMA_eq] at this
        have hmemA_M : vA (ξ₀ - ε • η) = a₁ ∨ vA (ξ₀ - ε • η) = a₁ + d := by
          have : vA (ξ₀ - ε • η) ∈ (MA : Set E) := Finset.mem_coe.mpr haM; rwa [hMA_eq] at this
        have hmemB_P : vB (ξ₀ + ε • η) = b₁ ∨ vB (ξ₀ + ε • η) = b₁ + d := by
          have : vB (ξ₀ + ε • η) ∈ (MB : Set E) := Finset.mem_coe.mpr hbP; rwa [hMB_eq] at this
        have hmemB_M : vB (ξ₀ - ε • η) = b₁ ∨ vB (ξ₀ - ε • η) = b₁ + d := by
          have : vB (ξ₀ - ε • η) ∈ (MB : Set E) := Finset.mem_coe.mpr hbM; rwa [hMB_eq] at this
        rcases lt_or_gt_of_ne hd_η_ne with hneg | hpos
        · have h1 : vA (ξ₀ + ε • η) = a₁ := by
            rcases hmemA_P with h | h; exact h
            have := hmaxAP a₁ ha₁MA; rw [h, map_add] at this; linarith
          have h2 : vA (ξ₀ - ε • η) = a₁ + d := by
            rcases hmemA_M with h | h
            · have := hminAM (a₁ + d) ha₂MA; rw [h, map_add] at this; linarith
            · exact h
          have h3 : vB (ξ₀ + ε • η) = b₁ := by
            rcases hmemB_P with h | h; exact h
            have := hmaxBP b₁ hb₁MB; rw [h, map_add] at this; linarith
          have h4 : vB (ξ₀ - ε • η) = b₁ + d := by
            rcases hmemB_M with h | h
            · have := hminBM (b₁ + d) hb₂MB; rw [h, map_add] at this; linarith
            · exact h
          dsimp only [F]; rw [h1, h2, h3, h4]; abel
        · have h1 : vA (ξ₀ + ε • η) = a₁ + d := by
            rcases hmemA_P with h | h
            · have := hmaxAP (a₁ + d) ha₂MA; rw [h, map_add] at this; linarith
            · exact h
          have h2 : vA (ξ₀ - ε • η) = a₁ := by
            rcases hmemA_M with h | h; exact h
            have := hminAM a₁ ha₁MA; rw [h, map_add] at this; linarith
          have h3 : vB (ξ₀ + ε • η) = b₁ + d := by
            rcases hmemB_P with h | h
            · have := hmaxBP (b₁ + d) hb₂MB; rw [h, map_add] at this; linarith
            · exact h
          have h4 : vB (ξ₀ - ε • η) = b₁ := by
            rcases hmemB_M with h | h; exact h
            have := hminBM b₁ hb₁MB; rw [h, map_add] at this; linarith
          dsimp only [F]; rw [h1, h2, h3, h4]; abel
  -- Pick ONE generic ξ* ∈ Dual ℝ W avoiding all ker(eval d) for d ∈ Dset, and set w := F ξ*!
  let Bw := Module.finBasis ℝ W
  let dW := Module.finrank ℝ W
  let eDual : Module.Dual ℝ W ≃ₗ[ℝ] (Fin dW → ℝ) := Bw.dualBasis.equivFun
  let HD : Finset (Submodule ℝ (Fin dW → ℝ)) :=
    Dset.image fun v => LinearMap.ker ((LinearMap.applyₗ (R := ℝ) v).comp eDual.symm.toLinearMap)
  have hHD_ne : ∀ M ∈ HD, M ≠ ⊤ := fun M hM => by
    rcases Finset.mem_image.mp hM with ⟨v, hv, rfl⟩
    intro htop
    obtain ⟨ξ, hξ⟩ := exists_dual_ne_zero_fs (hD_ne v hv)
    have hmem : eDual ξ ∈ LinearMap.ker _ := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      eDual.symm_apply_apply, LinearMap.applyₗ_apply_apply] at hmem
    exact hξ hmem
  obtain ⟨c0, _, hc0H⟩ := exists_mem_open_avoid_subspaces isOpen_univ ⟨0, trivial⟩ HD hHD_ne
  let ξ0 : Module.Dual ℝ W := eDual.symm c0
  have hξ0_gen : ∀ v ∈ Dset, ξ0 v ≠ 0 := fun v hv h0 =>
    hc0H _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (LinearMap.mem_ker.mpr h0)
  let w : E := F ξ0
  -- Every vertex in VA is generically exposed ⇒ v + w ∈ VB; symmetrically every vertex in VB has v - w ∈ VA!
  have hVB_eq : VB = VA.image (fun x => x + w) := by
    ext z; simp only [Finset.mem_image]
    constructor
    · intro hzB
      have hz_vert : IsVertex B z := isVertex_of_subset_of_isVertex hB_exp.1
        (hB_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hzB))
        (show z ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hzB).1)
      obtain ⟨ℓ, hℓ⟩ := exists_strict_linear_of_vertex (hB_exp.isPolytope hPoly) hz_vert
      let ξ_init : Module.Dual ℝ W := ℓ.comp W.subtype
      let U : Set (Fin dW → ℝ) :=
        ⋂ y ∈ VB.erase z, {c | 0 < ((eDual.symm c).comp π) z - ((eDual.symm c).comp π) y}
      have hU_open : IsOpen U := isOpen_biInter_finset fun y hy => by
        have hyB : y ∈ VB := Finset.mem_of_mem_erase hy
        have ht_eq := (Finset.mem_filter.mp hzB).2.trans (Finset.mem_filter.mp hyB).2.symm
        have hEq : {c : Fin dW → ℝ | 0 < ((eDual.symm c).comp π) z - ((eDual.symm c).comp π) y} =
            (fun c : Fin dW → ℝ => eDual.symm c ⟨z - y, hπ_sub_mem ht_eq⟩) ⁻¹' Set.Ioi 0 := by
          ext c; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, hπ_diff _ ht_eq]
        rw [hEq]
        exact isOpen_Ioi.preimage ((LinearMap.applyₗ (R := ℝ) _).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
      have hU_ne : U.Nonempty := ⟨eDual ξ_init, Set.mem_iInter₂.mpr fun y hy => by
        have hyB : y ∈ VB := Finset.mem_of_mem_erase hy
        have ht_eq := (Finset.mem_filter.mp hzB).2.trans (Finset.mem_filter.mp hyB).2.symm
        change 0 < ((eDual.symm (eDual ξ_init)).comp π) z - ((eDual.symm (eDual ξ_init)).comp π) y
        rw [eDual.symm_apply_apply, hπ_diff ξ_init ht_eq]
        have hy_vert : IsVertex B y := isVertex_of_subset_of_isVertex hB_exp.1
          (hB_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hyB))
          (show y ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hyB).1)
        have := hℓ y hy_vert (Finset.ne_of_mem_erase hy)
        simpa [ξ_init, map_sub] using sub_pos.mpr this⟩
      obtain ⟨c, hcU, hcH⟩ := exists_mem_open_avoid_subspaces hU_open hU_ne HD hHD_ne
      let ξ := eDual.symm c
      have hξ_gen : ∀ v ∈ Dset, ξ v ≠ 0 := fun v hv h0 =>
        hcH _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (LinearMap.mem_ker.mpr h0)
      have hvB_z : vB ξ = z := hvB_eq ξ hξ_gen z hzB fun y hy => by
        by_cases hyz : y = z
        · rw [hyz]
        · have hpos : 0 < (ξ.comp π) z - (ξ.comp π) y := Set.mem_iInter₂.mp hcU y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
          linarith
      have hFw : vB ξ - vA ξ = w := hF_const ξ ξ0 hξ_gen hξ0_gen
      rw [hvB_z] at hFw
      exact ⟨vA ξ, (hvA_spec ξ hξ_gen).1, by rw [← hFw]; abel⟩
    · rintro ⟨x, hxA, rfl⟩
      have hx_vert : IsVertex A x := isVertex_of_subset_of_isVertex hA_exp.1
        (hA_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxA))
        (show x ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hxA).1)
      obtain ⟨ℓ, hℓ⟩ := exists_strict_linear_of_vertex (hA_exp.isPolytope hPoly) hx_vert
      let ξ_init : Module.Dual ℝ W := ℓ.comp W.subtype
      let U : Set (Fin dW → ℝ) :=
        ⋂ y ∈ VA.erase x, {c | 0 < ((eDual.symm c).comp π) x - ((eDual.symm c).comp π) y}
      have hU_open : IsOpen U := isOpen_biInter_finset fun y hy => by
        have hyA : y ∈ VA := Finset.mem_of_mem_erase hy
        have ht_eq := (Finset.mem_filter.mp hxA).2.trans (Finset.mem_filter.mp hyA).2.symm
        have hEq : {c : Fin dW → ℝ | 0 < ((eDual.symm c).comp π) x - ((eDual.symm c).comp π) y} =
            (fun c : Fin dW → ℝ => eDual.symm c ⟨x - y, hπ_sub_mem ht_eq⟩) ⁻¹' Set.Ioi 0 := by
          ext c; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, hπ_diff _ ht_eq]
        rw [hEq]
        exact isOpen_Ioi.preimage ((LinearMap.applyₗ (R := ℝ) _).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
      have hU_ne : U.Nonempty := ⟨eDual ξ_init, Set.mem_iInter₂.mpr fun y hy => by
        have hyA : y ∈ VA := Finset.mem_of_mem_erase hy
        have ht_eq := (Finset.mem_filter.mp hxA).2.trans (Finset.mem_filter.mp hyA).2.symm
        change 0 < ((eDual.symm (eDual ξ_init)).comp π) x - ((eDual.symm (eDual ξ_init)).comp π) y
        rw [eDual.symm_apply_apply, hπ_diff ξ_init ht_eq]
        have hy_vert : IsVertex A y := isVertex_of_subset_of_isVertex hA_exp.1
          (hA_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hyA))
          (show y ∈ {u | IsVertex K u} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hyA).1)
        have := hℓ y hy_vert (Finset.ne_of_mem_erase hy)
        simpa [ξ_init, map_sub] using sub_pos.mpr this⟩
      obtain ⟨c, hcU, hcH⟩ := exists_mem_open_avoid_subspaces hU_open hU_ne HD hHD_ne
      let ξ := eDual.symm c
      have hξ_gen : ∀ v ∈ Dset, ξ v ≠ 0 := fun v hv h0 =>
        hcH _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (LinearMap.mem_ker.mpr h0)
      have hvA_x : vA ξ = x := hvA_eq ξ hξ_gen x hxA fun y hy => by
        by_cases hyx : y = x
        · rw [hyx]
        · have hpos : 0 < (ξ.comp π) x - (ξ.comp π) y := Set.mem_iInter₂.mp hcU y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
          linarith
      have hFw : vB ξ - vA ξ = w := hF_const ξ ξ0 hξ_gen hξ0_gen
      rw [hvA_x] at hFw
      have hEq : x + w = vB ξ := by rw [← hFw]; abel
      rw [hEq]; exact (hvB_spec ξ hξ_gen).1
  refine ⟨w, ?_⟩
  change B = (fun x => x + w) '' A
  rw [hB_hull, hA_hull, hVB_eq, Finset.coe_image]
  let T : E →ᵃ[ℝ] E := AffineMap.id ℝ E + AffineMap.const ℝ E w
  have hT_fun : (T : E → E) = fun x => x + w := rfl
  rw [← hT_fun, ← AffineMap.image_convexHull]

section Lemma42Prover
open Filter Topology

private lemma fs_affine_add
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E →ᵃ[ℝ] V) (x y : E) :
    f (x + y) = f x + f.linear y := by
  simpa [vadd_eq_add, add_comm] using f.map_vadd x y

private lemma fs_affine_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E →ᵃ[ℝ] V) (x y : E) :
    f.linear (x - y) = f x - f y := by
  have h := fs_affine_add f y (x - y)
  rw [show y + (x - y) = x by abel] at h
  rw [h]
  abel

private lemma fs_affine_combo
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E →ᵃ[ℝ] V) (x y : E) {r s : ℝ} (hrs : r + s = 1) :
    f (r • x + s • y) = r • f x + s • f y := by
  have h (z : E) : f z = f 0 + f.linear z := by
    simpa using fs_affine_add f 0 z
  have h0 : r • f 0 + s • f 0 = f 0 := by
    rw [← add_smul, hrs, one_smul]
  rw [h (r • x + s • y), map_add, map_smul, map_smul, h x, h y,
    smul_add, smul_add]
  calc
    _ = (r • f 0 + s • f 0) + (r • f.linear x + s • f.linear y) := by rw [h0]
    _ = _ := by abel

private lemma fs_vertices_finite {K : Set E} (hP : IsPolytope K) :
    {x | IsVertex K x}.Finite := by
  obtain ⟨S, rfl⟩ := hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

private lemma fs_vertex_exists {K : Set E} (hP : IsPolytope K) (hne : K.Nonempty) :
    ∃ x, IsVertex K x := by
  by_contra h
  have he : Set.extremePoints ℝ K = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h ⟨x, hx⟩
  have hk := hP.eq_convexHull_extremePoints
  rw [he, convexHull_empty] at hk
  rw [hk] at hne
  exact Set.not_nonempty_empty hne

private lemma fs_nonneg_vertices {K : Set E} (hP : IsPolytope K)
    (f : E →ᵃ[ℝ] ℝ) (h : ∀ x, IsVertex K x → 0 ≤ f x) :
    ∀ x ∈ K, 0 ≤ f x := by
  have hi : f '' K ⊆ Set.Ici (0 : ℝ) := by
    rw [hP.eq_convexHull_extremePoints, AffineMap.image_convexHull]
    apply convexHull_min
    · rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    · exact convex_Ici _
  exact fun x hx => hi ⟨x, hx, rfl⟩

private lemma fs_zero_dim {K : Set E} (hd : affineDim K = 0) :
    K.Subsingleton := by
  have hbot : vectorSpan ℝ K = ⊥ := Submodule.finrank_eq_zero.mp hd
  intro x hx y hy
  have h := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hy)
  rw [hbot, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

private lemma fs_face_dim_lt {K F : Set E} (hF : IsExposedFace K F)
    (hne : F ≠ K) : affineDim F < affineDim K := by
  obtain ⟨hsub, ⟨p, hp⟩, φ, hφ, he⟩ := hF
  have hle : vectorSpan ℝ F ≤ vectorSpan ℝ K := by
    apply vectorSpan_mono
    exact hsub
  by_contra! hdim
  have hspan : vectorSpan ℝ F = vectorSpan ℝ K :=
    Submodule.eq_of_le_of_finrank_le hle hdim
  have hzero : ∀ x ∈ F, φ x = 0 := by
    intro x hx
    rw [he] at hx
    exact hx.2
  have hl := affineMap_linear_eq_zero_of_const_on hzero
  rw [hspan] at hl
  obtain ⟨c, hc⟩ := affineMap_const_on_of_linear_eq_zero
    (F := K) (φ := φ) ⟨p, hsub hp⟩ hl
  have hc0 : c = 0 := (hc p (hsub hp)).symm.trans (hzero p hp)
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  rw [he]
  exact ⟨hx, (hc x hx).trans hc0⟩

private lemma fs_separate {x y : E} (h : x ≠ y) :
    ∃ u : E →L[ℝ] ℝ, u x < u y := by
  have hy : y ∉ ({x} : Set E) := by simpa using Ne.symm h
  obtain ⟨u, r, h₁, h₂⟩ :=
    geometric_hahn_banach_closed_point (convex_singleton x) isClosed_singleton hy
  exact ⟨u, (h₁ x (Set.mem_singleton x)).trans h₂⟩

private lemma fs_singleton_dim (p : E) : affineDim ({p} : Set E) = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply le_bot_iff.mp
  intro v hv
  change v = 0
  by_contra hn
  obtain ⟨u, hu⟩ := fs_separate hn
  have h := affineMap_linear_eq_zero_of_const_on
    (F := ({p} : Set E)) (φ := u.toLinearMap.toAffineMap) (c := u p)
    (by rintro x rfl; rfl) v hv
  change u v = 0 at h
  rw [h, map_zero] at hu
  exact lt_irrefl _ hu

private lemma fs_self_exposed {K : Set E} (hne : K.Nonempty) :
    IsExposedFace K K := by
  exact ⟨Set.Subset.rfl, hne, 0, by simp, by simp⟩

private def fsPeak (A : Set E) (u : E →L[ℝ] ℝ) : Set E :=
  {x ∈ A | ∀ y ∈ A, u y ≤ u x}

private lemma fs_peak_nonempty {A : Set E} (hP : IsPolytope A) (hne : A.Nonempty)
    (u : E →L[ℝ] ℝ) : (fsPeak A u).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hP.isCompact.exists_isMaxOn hne u.continuous.continuousOn
  exact ⟨x, hx, fun y hy => hm hy⟩

private lemma fs_peak_face {A : Set E} (hP : IsPolytope A) (hne : A.Nonempty)
    (u : E →L[ℝ] ℝ) : IsExposedFace A (fsPeak A u) := by
  obtain ⟨x, hx⟩ := fs_peak_nonempty hP hne u
  refine ⟨fun _ h => h.1, ⟨x, hx⟩,
    AffineMap.const ℝ E (u x) - u.toLinearMap.toAffineMap, ?_, ?_⟩
  · intro y hy
    change 0 ≤ u x - u y
    exact sub_nonneg.mpr (hx.2 y hy)
  · ext y
    change (y ∈ A ∧ ∀ z ∈ A, u z ≤ u y) ↔ y ∈ A ∧ u x - u y = 0
    constructor
    · rintro ⟨hy, hm⟩
      exact ⟨hy, sub_eq_zero.mpr (le_antisymm (hm x hx.1) (hx.2 y hy))⟩
    · rintro ⟨hy, he⟩
      exact ⟨hy, fun z hz => (hx.2 z hz).trans_eq (sub_eq_zero.mp he)⟩

private lemma fs_peak_near {A : Set E} (hP : IsPolytope A) (hne : A.Nonempty)
    (u : E →L[ℝ] ℝ) :
    ∀ᶠ v in 𝓝 u, fsPeak A v ⊆ fsPeak A u := by
  classical
  have hevent (S : Finset E) :
      ∀ᶠ v : E →L[ℝ] ℝ in 𝓝 u,
        ∀ x ∈ S, x ∈ fsPeak A v → x ∈ fsPeak A u := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      by_cases h : ∃ y ∈ A, u x < u y
      · obtain ⟨y, hy, hxy⟩ := h
        have hopen : IsOpen {v : E →L[ℝ] ℝ | v x < v y} :=
          isOpen_lt (continuous_id.clm_apply continuous_const)
            (continuous_id.clm_apply continuous_const)
        have hnear : ∀ᶠ v : E →L[ℝ] ℝ in 𝓝 u, v x < v y :=
          hopen.mem_nhds hxy
        filter_upwards [ih, hnear] with v hv hvxy
        intro z hz hzv
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (not_lt_of_ge (hzv.2 y hy) hvxy).elim
        · exact hv z hz hzv
      · filter_upwards [ih] with v hv
        intro z hz hzv
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hzv.1, fun y hy => le_of_not_gt (fun hlt => h ⟨y, hy, hlt⟩)⟩
        · exact hv z hz hzv
  have hfin := fs_vertices_finite hP
  have hU := IsExposedFace.isPolytope hP (fs_peak_face hP hne u)
  filter_upwards [hevent hfin.toFinset] with v hv
  have hV := fs_peak_face hP hne v
  have hPV := IsExposedFace.isPolytope hP hV
  rw [hPV.eq_convexHull_extremePoints]
  apply convexHull_min _ hU.convex
  intro x hx
  have hxA : IsVertex A x := hV.isVertex_of_isVertex hx
  exact hv x (hfin.mem_toFinset.mpr hxA) hx.1

private def fsPaired (A B : Set E) (w : E) : Prop :=
  (∀ x ∈ A, x + w ∈ B) ∧ (∀ y ∈ B, y - w ∈ A)

private lemma fs_paired_iff {A B : Set E} {w : E} :
    fsPaired A B w ↔ B = (fun x => x + w) '' A := by
  constructor
  · rintro ⟨h₁, h₂⟩
    apply Set.Subset.antisymm
    · intro y hy
      exact ⟨y - w, h₂ y hy, sub_add_cancel y w⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h₁ x hx
  · rintro rfl
    constructor
    · exact fun x hx => ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx

private lemma fs_paired_unique {A B : Set E} (hP : IsPolytope A) (hne : A.Nonempty)
    {w v : E} (hw : fsPaired A B w) (hv : fsPaired A B v) : w = v := by
  by_contra h
  obtain ⟨u, hu⟩ := fs_separate h
  obtain ⟨x, hx⟩ := fs_peak_nonempty hP hne u
  have hmem := hw.2 _ (hv.1 x hx.1)
  have hle := hx.2 _ hmem
  rw [map_sub, map_add] at hle
  linarith

private lemma fs_paired_peak {A B : Set E} {w : E} (h : fsPaired A B w)
    (u : E →L[ℝ] ℝ) : fsPaired (fsPeak A u) (fsPeak B u) w := by
  constructor
  · intro x hx
    refine ⟨h.1 x hx.1, ?_⟩
    intro y hy
    have hh := hx.2 _ (h.2 y hy)
    rw [map_sub] at hh
    rw [map_add]
    linarith
  · intro y hy
    refine ⟨h.2 y hy.1, ?_⟩
    intro x hx
    have hh := hy.2 _ (h.1 x hx)
    rw [map_add] at hh
    rw [map_sub]
    linarith

private lemma fs_peak_restrict {A C : Set E} {u : E →L[ℝ] ℝ}
    (hne : (fsPeak A u).Nonempty) (hCA : C ⊆ A) (hAC : fsPeak A u ⊆ C) :
    fsPeak C u = fsPeak A u := by
  obtain ⟨x, hx⟩ := hne
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨hCA hy.1, fun z hz => (hx.2 z hz).trans (hy.2 x (hAC hx))⟩
  · intro y hy
    exact ⟨hAC hy, fun z hz => hy.2 z (hCA hz)⟩

private lemma fs_paired_near {A B : Set E}
    (hA : IsPolytope A) (ha : A.Nonempty)
    (hB : IsPolytope B) (hb : B.Nonempty)
    {u : E →L[ℝ] ℝ} {w : E} (hw : fsPaired (fsPeak A u) (fsPeak B u) w) :
    ∀ᶠ v in 𝓝 u, fsPaired (fsPeak A v) (fsPeak B v) w := by
  filter_upwards [fs_peak_near hA ha u, fs_peak_near hB hb u] with v hvA hvB
  have h := fs_paired_peak hw v
  rw [fs_peak_restrict (C := fsPeak A u) (fs_peak_nonempty hA ha v)
      (fun _ h => h.1) hvA,
    fs_peak_restrict (C := fsPeak B u) (fs_peak_nonempty hB hb v)
      (fun _ h => h.1) hvB] at h
  exact h

private lemma fs_paired_connected {A B : Set E}
    (hA : IsPolytope A) (ha : A.Nonempty)
    (hB : IsPolytope B) (hb : B.Nonempty)
    {S : Set (E →L[ℝ] ℝ)} (hS : IsPreconnected S)
    (hex : ∀ u ∈ S, ∃ w, fsPaired (fsPeak A u) (fsPeak B u) w)
    {u v : E →L[ℝ] ℝ} (hu : u ∈ S) (hv : v ∈ S) (w : E) :
    fsPaired (fsPeak A u) (fsPeak B u) w ↔
      fsPaired (fsPeak A v) (fsPeak B v) w := by
  let U : Set (E →L[ℝ] ℝ) := {p | fsPaired (fsPeak A p) (fsPeak B p) w}
  have hpos (p : E →L[ℝ] ℝ) (hp : p ∈ U) : p ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (fs_paired_near hA ha hB hb hp)
  have hneg (p : E →L[ℝ] ℝ) (hp : p ∈ S) (hn : p ∉ U) :
      p ∈ interior Uᶜ := by
    obtain ⟨z, hz⟩ := hex p hp
    apply mem_interior_iff_mem_nhds.mpr
    have hnear := fs_paired_near hA ha hB hb hz
    filter_upwards [hnear] with q hq
    intro hqw
    have heq : z = w := fs_paired_unique
      (IsExposedFace.isPolytope hA (fs_peak_face hA ha q))
      (fs_peak_nonempty hA ha q) hq hqw
    subst z
    exact hn hz
  have hcover : S ⊆ interior U ∪ interior Uᶜ := by
    intro p hp
    by_cases h : p ∈ U
    · exact Or.inl (hpos p h)
    · exact Or.inr (hneg p hp h)
  have hstep (p q : E →L[ℝ] ℝ) (hp : p ∈ S) (hq : q ∈ S)
      (hpU : p ∈ U) : q ∈ U := by
    by_contra hn
    obtain ⟨z, _, hz, hz'⟩ := hS (interior U) (interior Uᶜ)
      isOpen_interior isOpen_interior hcover
      ⟨p, hp, hpos p hpU⟩ ⟨q, hq, hneg q hq hn⟩
    exact (interior_subset hz' : z ∈ Uᶜ) (interior_subset hz)
  exact ⟨hstep u v hu hv, hstep v u hv hu⟩

private def fsVaries (K : Set E) (t : E →ᵃ[ℝ] ℝ) (u : E →L[ℝ] ℝ) : Prop :=
  ∃ x ∈ affineSpan ℝ K, ∃ y ∈ affineSpan ℝ K, t x = t y ∧ u x ≠ u y

private lemma fs_collision {K : Set E} (hd : 2 < affineDim K)
    (t : E →ᵃ[ℝ] ℝ) (u : E →L[ℝ] ℝ) :
    ∃ x ∈ affineSpan ℝ K, ∃ y ∈ affineSpan ℝ K,
      x ≠ y ∧ t x = t y ∧ u x = u y := by
  let e : E →ᵃ[ℝ] ℝ × ℝ := t.prod u.toLinearMap.toAffineMap
  by_contra h
  have hi : Set.InjOn e (affineSpan ℝ K) := by
    intro x hx y hy he
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hle : affineDim (e '' K) ≤ Module.finrank ℝ (ℝ × ℝ) :=
    Submodule.finrank_le _
  rw [affineDim_image_of_injOn e hi] at hle
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    simp [Module.finrank_prod]
  omega

private lemma fs_regular_pairing {K A B : Set E} (hd : 2 < affineDim K)
    (t : E →ᵃ[ℝ] ℝ)
    (hA : IsPolytope A) (ha : A.Nonempty)
    (hB : IsPolytope B) (hb : B.Nonempty)
    (hex : ∀ u, fsVaries K t u → ∃ w, fsPaired (fsPeak A u) (fsPeak B u) w) :
    ∃ w, ∀ u, fsVaries K t u → fsPaired (fsPeak A u) (fsPeak B u) w := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀, ht₀, _⟩ := fs_collision hd t 0
  obtain ⟨u₀, hu₀⟩ := fs_separate hne₀
  have hreg₀ : fsVaries K t u₀ := ⟨x₀, hx₀, y₀, hy₀, ht₀, hu₀.ne⟩
  obtain ⟨w, hw⟩ := hex u₀ hreg₀
  refine ⟨w, ?_⟩
  have step (u v : E →L[ℝ] ℝ) (hu : fsVaries K t u)
      (x y : E) (hx : x ∈ affineSpan ℝ K) (hy : y ∈ affineSpan ℝ K)
      (ht : t x = t y) (huxy : u x = u y) (hvxy : v x ≠ v y) :
      fsPaired (fsPeak A u) (fsPeak B u) w ↔
        fsPaired (fsPeak A v) (fsPeak B v) w := by
    have hseg : ∀ p ∈ segment ℝ u v, fsVaries K t p := by
      rintro p ⟨r, s, hr, hs, hrs, rfl⟩
      by_cases hs0 : s = 0
      · have hr1 : r = 1 := by linarith
        simpa [hs0, hr1] using hu
      · refine ⟨x, hx, y, hy, ht, ?_⟩
        change r * u x + s * v x ≠ r * u y + s * v y
        rw [huxy]
        intro he
        exact hvxy (mul_left_cancel₀ hs0 (add_left_cancel he))
    have hcv : Convex ℝ (segment ℝ u v) := by apply convex_segment
    exact fs_paired_connected hA ha hB hb hcv.isPreconnected
      (fun p hp => hex p (hseg p hp))
      (left_mem_segment ℝ u v) (right_mem_segment ℝ u v) w
  intro v hv
  obtain ⟨x, hx, y, hy, hne, ht, hu⟩ := fs_collision hd t u₀
  by_cases hvxy : v x = v y
  · obtain ⟨p, hp⟩ := fs_separate hne
    have hpw := (step u₀ p hreg₀ x y hx hy ht hu hp.ne).mp hw
    exact (step v p hv x y hx hy ht hvxy hp.ne).mpr hpw
  · exact (step u₀ v hreg₀ x y hx hy ht hu hvxy).mp hw

private lemma fs_from_support {A B : Set E} (hA : IsPolytope A) (hB : IsPolytope B)
    (w : E) (h : ∀ u : E →L[ℝ] ℝ, ∃ x ∈ fsPeak A u, x + w ∈ fsPeak B u) :
    fsPaired A B w := by
  constructor
  · intro x hx
    by_contra hn
    obtain ⟨u, r, h₁, h₂⟩ :=
      geometric_hahn_banach_closed_point hB.convex hB.isClosed hn
    obtain ⟨y, hy, hyw⟩ := h u
    have hlt := h₁ _ hyw.1
    have hle := hy.2 x hx
    rw [map_add] at hlt h₂
    linarith
  · intro y hy
    by_contra hn
    obtain ⟨u, r, h₁, h₂⟩ :=
      geometric_hahn_banach_closed_point hA.convex hA.isClosed hn
    obtain ⟨x, hx, hxw⟩ := h u
    have hlt := h₁ _ hx.1
    have hle := hxw.2 y hy
    rw [map_sub] at h₂
    rw [map_add] at hle
    linarith

private lemma fs_end_faces {K : Set E} (hP : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty) :
    IsExposedFace K {x ∈ K | t x = a} ∧ IsExposedFace K {x ∈ K | t x = b} := by
  constructor
  · refine ⟨fun _ h => h.1, ha, t - AffineMap.const ℝ E a, ?_, ?_⟩
    · apply fs_nonneg_vertices hP
      intro x hx
      change 0 ≤ t x - a
      rcases ht x hx with h | h <;> linarith
    · ext x
      change (x ∈ K ∧ t x = a) ↔ x ∈ K ∧ t x - a = 0
      rw [sub_eq_zero]
  · refine ⟨fun _ h => h.1, hb, AffineMap.const ℝ E b - t, ?_, ?_⟩
    · apply fs_nonneg_vertices hP
      intro x hx
      change 0 ≤ b - t x
      rcases ht x hx with h | h <;> linarith
    · ext x
      change (x ∈ K ∧ t x = b) ↔ x ∈ K ∧ b - t x = 0
      rw [sub_eq_zero, eq_comm (a := b)]

private lemma fs_two_lines {K : Set E} (hP : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty) :
    VerticesOnTwoParallelLines K := by
  obtain ⟨hA, hB⟩ := fs_end_faces hP t hab ht ha hb
  obtain ⟨x, hx⟩ := fs_vertex_exists (IsExposedFace.isPolytope hP hA) ha
  obtain ⟨y, hy⟩ := fs_vertex_exists (IsExposedFace.isPolytope hP hB) hb
  have he : t '' {v | IsVertex K v} = {a, b} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ht z hz
    · intro z hz
      rcases (show z = a ∨ z = b from hz) with rfl | rfl
      · exact ⟨x, hA.isVertex_of_isVertex hx, hx.1.2⟩
      · exact ⟨y, hB.isVertex_of_isVertex hy, hy.1.2⟩
  refine ⟨t, ?_⟩
  rw [he]
  exact Set.ncard_pair hab.ne

private lemma fs_tilt {K : Set E} (hP : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty)
    (u : E →L[ℝ] ℝ) (hu : fsVaries K t u) :
    ∃ F, IsExposedFace K F ∧ affineDim F < affineDim K ∧
      {x ∈ F | t x = a} = fsPeak {x ∈ K | t x = a} u ∧
      {x ∈ F | t x = b} = fsPeak {x ∈ K | t x = b} u := by
  obtain ⟨hA, hB⟩ := fs_end_faces hP t hab ht ha hb
  obtain ⟨x, hx⟩ := fs_peak_nonempty (IsExposedFace.isPolytope hP hA) ha u
  obtain ⟨y, hy⟩ := fs_peak_nonempty (IsExposedFace.isPolytope hP hB) hb u
  let r := (u y - u x) / (b - a)
  have hr : r * (b - a) = u y - u x := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  let φ : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E (u x) - u.toLinearMap.toAffineMap +
      r • (t - AffineMap.const ℝ E a)
  have hφ (z : E) : φ z = u x - u z + r * (t z - a) := rfl
  have haφ (z : E) (hz : t z = a) : φ z = u x - u z := by
    rw [hφ, hz, sub_self, mul_zero, add_zero]
  have hbφ (z : E) (hz : t z = b) : φ z = u y - u z := by
    rw [hφ, hz, hr]
    ring
  have hnn : ∀ z ∈ K, 0 ≤ φ z := by
    apply fs_nonneg_vertices hP
    intro z hz
    rcases ht z hz with h | h
    · rw [haφ z h]
      exact sub_nonneg.mpr (hx.2 z ⟨hz.1, h⟩)
    · rw [hbφ z h]
      exact sub_nonneg.mpr (hy.2 z ⟨hz.1, h⟩)
  let F := {z ∈ K | φ z = 0}
  have hxF : x ∈ F := ⟨hx.1.1, by rw [haφ x hx.1.2, sub_self]⟩
  have hF : IsExposedFace K F :=
    ⟨fun _ h => h.1, ⟨x, hxF⟩, φ, hnn, rfl⟩
  have hproper : F ≠ K := by
    intro he
    have hz : ∀ z ∈ K, φ z = 0 := by
      intro z hz
      have hzF : z ∈ F := he.symm ▸ hz
      exact hzF.2
    obtain ⟨p, hp, q, hq, hpq, hne⟩ := hu
    have hl := affineMap_linear_eq_zero_of_const_on hz (p - q)
      (sub_mem_vectorSpan_of_mem_affineSpan hp hq)
    rw [fs_affine_sub, hφ, hφ, hpq] at hl
    exact hne (by linarith)
  refine ⟨F, hF, fs_face_dim_lt hF hproper, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨hz, hzφ⟩, hza⟩
      rw [haφ z hza] at hzφ
      refine ⟨⟨hz, hza⟩, ?_⟩
      intro p hp
      exact (hx.2 p hp).trans_eq (sub_eq_zero.mp hzφ)
    · intro hz
      refine ⟨⟨hz.1.1, ?_⟩, hz.1.2⟩
      rw [haφ z hz.1.2]
      exact sub_eq_zero.mpr (le_antisymm (hz.2 x hx.1) (hx.2 z hz.1))
  · ext z
    constructor
    · rintro ⟨⟨hz, hzφ⟩, hzb⟩
      rw [hbφ z hzb] at hzφ
      refine ⟨⟨hz, hzb⟩, ?_⟩
      intro p hp
      exact (hy.2 p hp).trans_eq (sub_eq_zero.mp hzφ)
    · intro hz
      refine ⟨⟨hz.1.1, ?_⟩, hz.1.2⟩
      rw [hbφ z hz.1.2]
      exact sub_eq_zero.mpr (le_antisymm (hz.2 y hy.1) (hy.2 z hz.1))

private lemma fs_corner_scalar {r s p q c : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hc : c = 0 ∨ c = 1) (he : r * p + s * q = c) :
    p = c ∧ q = c := by
  rcases hc with rfl | rfl
  · have h₁ := mul_nonneg hr.le hp.1
    have h₂ := mul_nonneg hs.le hq.1
    have hp0 : r * p = 0 := by linarith
    have hq0 : s * q = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hp0).resolve_left hr.ne',
      (mul_eq_zero.mp hq0).resolve_left hs.ne'⟩
  · have h₁ := mul_nonneg hr.le (sub_nonneg.mpr hp.2)
    have h₂ := mul_nonneg hs.le (sub_nonneg.mpr hq.2)
    have hp0 : r * (1 - p) = 0 := by nlinarith
    have hq0 : s * (1 - q) = 0 := by nlinarith
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hp0).resolve_left hr.ne')).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left hs.ne')).symm⟩

private lemma fs_corner_vertex {d : ℕ} (e : (Fin d → ℝ) →ᵃ[ℝ] E)
    (hi : Function.Injective e) (c : Fin d → ℝ)
    (hc : ∀ i, c i = 0 ∨ c i = 1) :
    IsVertex (e '' unitCube d) (e c) := by
  have hmem : c ∈ unitCube d := by
    intro i
    rcases hc i with h | h <;> simp [h]
  refine ⟨⟨c, hmem, rfl⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩ z ⟨q, hq, rfl⟩ ⟨r, s, hr, hs, hrs, he⟩
  have he' : r • p + s • q = c := by
    apply hi
    rw [fs_affine_combo e p q hrs]
    exact he
  have hcoord (i : Fin d) : p i = c i ∧ q i = c i := by
    apply fs_corner_scalar hr hs hrs (hp i) (hq i) (hc i)
    exact congrFun he' i
  have hpc : p = c := funext fun i => (hcoord i).1
  have hqc : q = c := funext fun i => (hcoord i).2
  subst p
  subst q
  simp

private lemma fs_rectangle_pairing {K : Set E} {o p q : E}
    (hK : ∀ x, x ∈ K ↔ ∃ i ∈ Set.Icc (0 : ℝ) 1, ∃ j ∈ Set.Icc (0 : ℝ) 1,
      x = o + i • p + j • q)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty)
    (hp : t.linear p = 0) :
    ∃ w, fsPaired {x ∈ K | t x = a} {x ∈ K | t x = b} w := by
  have hval (i j : ℝ) : t (o + i • p + j • q) = t o + j * t.linear q := by
    rw [fs_affine_add, fs_affine_add, map_smul, map_smul, hp]
    simp
  obtain ⟨x, hxK, hxa⟩ := ha
  obtain ⟨y, hyK, hyb⟩ := hb
  obtain ⟨i, hi, j, hj, rfl⟩ := (hK x).mp hxK
  obtain ⟨k, hk, l, hl, rfl⟩ := (hK y).mp hyK
  rw [hval] at hxa hyb
  have hq : t.linear q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxa hyb
    linarith
  refine ⟨l • q - j • q, ?_, ?_⟩
  · rintro z ⟨hz, htz⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := (hK z).mp hz
    rw [hval] at htz
    have hsj : s = j := mul_right_cancel₀ hq (by linarith)
    subst s
    rw [show o + r • p + j • q + (l • q - j • q) = o + r • p + l • q by abel]
    exact ⟨(hK _).mpr ⟨r, hr, l, hl, rfl⟩, (hval r l).trans hyb⟩
  · rintro z ⟨hz, htz⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := (hK z).mp hz
    rw [hval] at htz
    have hsl : s = l := mul_right_cancel₀ hq (by linarith)
    subst s
    rw [show o + r • p + l • q - (l • q - j • q) = o + r • p + j • q by abel]
    exact ⟨(hK _).mpr ⟨r, hr, j, hj, rfl⟩, (hval r j).trans hxa⟩

private lemma fs_parallelogram_ends {K : Set E} (hpar : IsParallelogram K)
    (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty) :
    ∃ w, fsPaired {x ∈ K | t x = a} {x ∈ K | t x = b} w := by
  obtain ⟨hd, hpar⟩ := hpar
  unfold IsParallelotope at hpar
  rw [hd] at hpar
  obtain ⟨e, hi, he⟩ := hpar
  let o := e 0
  let p := e.linear ![1, 0]
  let q := e.linear ![0, 1]
  have hrep (i j : ℝ) : e ![i, j] = o + i • p + j • q := by
    have hv : (![i, j] : Fin 2 → ℝ) =
        i • (![1, 0] : Fin 2 → ℝ) + j • (![0, 1] : Fin 2 → ℝ) := by
      ext k
      fin_cases k <;> simp
    have h := fs_affine_add e 0 (![i, j] : Fin 2 → ℝ)
    rw [zero_add] at h
    calc
      e ![i, j] = e 0 + e.linear ![i, j] := h
      _ = o + i • p + j • q := by
        rw [hv, map_add e.linear, map_smul e.linear, map_smul e.linear]
        simp only [o, p, q, add_assoc]
  have hK (x : E) : x ∈ K ↔ ∃ i ∈ Set.Icc (0 : ℝ) 1,
      ∃ j ∈ Set.Icc (0 : ℝ) 1, x = o + i • p + j • q := by
    rw [← he]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z = ![z 0, z 1] := by
        ext i
        fin_cases i <;> simp
      exact ⟨z 0, hz 0, z 1, hz 1, (congrArg e hz').trans (hrep _ _)⟩
    · rintro ⟨i, hi', j, hj, rfl⟩
      refine ⟨![i, j], ?_, hrep i j⟩
      intro k
      fin_cases k
      · exact hi'
      · exact hj
  have hcorner (i j : ℝ) (hi' : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
      t o + i * t.linear p + j * t.linear q = a ∨
      t o + i * t.linear p + j * t.linear q = b := by
    have hv : IsVertex K (e ![i, j]) := by
      rw [← he]
      apply fs_corner_vertex e hi
      intro k
      fin_cases k
      · exact hi'
      · exact hj
    have h := ht _ hv
    rw [hrep, fs_affine_add, fs_affine_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    exact h
  have h00 := hcorner 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := hcorner 1 0 (Or.inr rfl) (Or.inl rfl)
  have h01 := hcorner 0 1 (Or.inl rfl) (Or.inr rfl)
  have h11 := hcorner 1 1 (Or.inr rfl) (Or.inr rfl)
  have hzero : t.linear p = 0 ∨ t.linear q = 0 := by
    simp only [zero_mul, one_mul, add_zero] at h00 h10 h01 h11
    by_cases h : t.linear p = 0
    · exact Or.inl h
    · right
      rcases h00 with h00 | h00 <;> rcases h10 with h10 | h10 <;>
        rcases h01 with h01 | h01 <;> rcases h11 with h11 | h11 <;>
        first | exfalso; apply h; linarith | linarith
  rcases hzero with hp | hq
  · exact fs_rectangle_pairing hK t hab ha hb hp
  · have hK' (x : E) : x ∈ K ↔ ∃ i ∈ Set.Icc (0 : ℝ) 1,
        ∃ j ∈ Set.Icc (0 : ℝ) 1, x = o + i • q + j • p := by
      rw [hK]
      constructor
      · rintro ⟨i, hi', j, hj, rfl⟩
        exact ⟨j, hj, i, hi', by abel⟩
      · rintro ⟨i, hi', j, hj, rfl⟩
        exact ⟨j, hj, i, hi', by abel⟩
    exact fs_rectangle_pairing hK' t hab ha hb hq

private lemma fs_inherit_para {K F : Set E} (hP : IsPolytope K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsExposedFace K F) :
    ∀ G, IsTwoFace F G → VerticesOnTwoParallelLines G → IsParallelogram G := by
  intro G hG
  exact hpara G ⟨IsExposedFace.trans hP hF hG.1, hG.2⟩

private lemma fs_prism_induction (t : E →ᵃ[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (n : ℕ) {K : Set E} (hP : IsPolytope K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (ht : ∀ v, IsVertex K v → t v = a ∨ t v = b)
    (ha : {x ∈ K | t x = a}.Nonempty) (hb : {x ∈ K | t x = b}.Nonempty)
    (hd : affineDim K = n) :
    ∃ w, fsPaired {x ∈ K | t x = a} {x ∈ K | t x = b} w := by
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    let A := {x ∈ K | t x = a}
    let B := {x ∈ K | t x = b}
    obtain ⟨hFA, hFB⟩ := fs_end_faces hP t hab ht ha hb
    have hA : IsPolytope A := IsExposedFace.isPolytope hP hFA
    have hB : IsPolytope B := IsExposedFace.isPolytope hP hFB
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    have hneA : A ≠ K := by
      intro he
      have hyA : y ∈ A := he.symm ▸ hy.1
      exact hab.ne (hyA.2.symm.trans hy.2)
    have hneB : B ≠ K := by
      intro he
      have hxB : x ∈ B := he.symm ▸ hx.1
      exact hab.ne (hx.2.symm.trans hxB.2)
    by_cases hsmall : affineDim K < 2
    · have hdA : affineDim A < affineDim K := fs_face_dim_lt hFA hneA
      have hdB : affineDim B < affineDim K := fs_face_dim_lt hFB hneB
      have hsA := fs_zero_dim (K := A) (by omega)
      have hsB := fs_zero_dim (K := B) (by omega)
      refine ⟨y - x, ?_, ?_⟩
      · intro z hz
        rw [hsA hz hx, show x + (y - x) = y by abel]
        exact hy
      · intro z hz
        rw [hsB hz hy, show y - (y - x) = x by abel]
        exact hx
    by_cases heq : affineDim K = 2
    · have hself : IsExposedFace K K := by
        refine ⟨Set.Subset.rfl, ⟨x, hx.1⟩, 0, ?_, ?_⟩
        · simp
        · simp
      have hp := hpara K ⟨hself, heq⟩
        (fs_two_lines hP t hab ht ⟨x, hx⟩ ⟨y, hy⟩)
      exact fs_parallelogram_ends hp t hab ht ⟨x, hx⟩ ⟨y, hy⟩
    have hlarge : 2 < affineDim K := by omega
    have hex (u : E →L[ℝ] ℝ) (hu : fsVaries K t u) :
        ∃ w, fsPaired (fsPeak A u) (fsPeak B u) w := by
      obtain ⟨F, hF, hdim, h₁, h₂⟩ :=
        fs_tilt hP t hab ht ⟨x, hx⟩ ⟨y, hy⟩ u hu
      have hFa : {z ∈ F | t z = a}.Nonempty := by
        rw [h₁]
        exact fs_peak_nonempty hA ⟨x, hx⟩ u
      have hFb : {z ∈ F | t z = b}.Nonempty := by
        rw [h₂]
        exact fs_peak_nonempty hB ⟨y, hy⟩ u
      have hrec := ih (affineDim F) (by omega) (K := F)
        (IsExposedFace.isPolytope hP hF) (fs_inherit_para hP hpara hF)
        (fun v hv => ht v (hF.isVertex_of_isVertex hv)) hFa hFb rfl
      rw [h₁, h₂] at hrec
      exact hrec
    obtain ⟨w, hw⟩ := fs_regular_pairing hlarge t hA ⟨x, hx⟩ hB ⟨y, hy⟩ hex
    obtain ⟨p, hp, q, hq, hpq, htpq, _⟩ := fs_collision hlarge t 0
    obtain ⟨u₀, hu₀⟩ := fs_separate hpq
    have hw₀ := hw u₀ ⟨p, hp, q, hq, htpq, hu₀.ne⟩
    obtain ⟨z, hz⟩ := fs_peak_nonempty hA ⟨x, hx⟩ u₀
    have hzw := hw₀.1 z hz
    refine ⟨w, fs_from_support hA hB w ?_⟩
    intro u
    by_cases hu : fsVaries K t u
    · obtain ⟨v, hv⟩ := fs_peak_nonempty hA ⟨x, hx⟩ u
      exact ⟨v, hv, (hw u hu).1 v hv⟩
    · have hequal (v w' : E) (hv : v ∈ K) (hw' : w' ∈ K)
          (he : t v = t w') : u v = u w' := by
        by_contra h
        exact hu ⟨v, subset_affineSpan ℝ K hv, w', subset_affineSpan ℝ K hw', he, h⟩
      refine ⟨z, ⟨hz.1, ?_⟩, ⟨hzw.1, ?_⟩⟩
      · intro v hv
        exact (hequal v z hv.1 hz.1.1 (hv.2.trans hz.1.2.symm)).le
      · intro v hv
        exact (hequal v (z + w) hv.1 hzw.1.1 (hv.2.trans hzw.1.2.symm)).le

/-- **Lemma 4.1 (`\label{lem:p-prism}`):** Two-level face under Theorem 1.8 hypotheses has
translate end sections. -/
private lemma fs_parallelotope_symmetric {K : Set E} (h : IsParallelotope K) :
    IsCentrallySymmetric K := by
  obtain ⟨e, hi, he⟩ := h
  let c : Fin (affineDim K) → ℝ := fun _ => 1 / 2
  have hreflect (x : E) (hx : x ∈ K) : (2 : ℝ) • e c - x ∈ K := by
    rw [← he] at hx
    apply he.le
    obtain ⟨p, hp, rfl⟩ := hx
    refine ⟨(2 : ℝ) • c - p, ?_, ?_⟩
    · intro i
      have hi' := hp i
      change 0 ≤ (2 : ℝ) * (1 / 2) - p i ∧ (2 : ℝ) * (1 / 2) - p i ≤ 1
      constructor <;> linarith [hi'.1, hi'.2]
    · have hcombo := fs_affine_combo e c p (r := 2) (s := -1) (by norm_num)
      simpa [sub_eq_add_neg] using hcombo
  refine ⟨e c, fun x => ⟨hreflect x, ?_⟩⟩
  intro hx
  simpa using hreflect _ hx

private lemma fs_self_factor {K : Set E} :
    ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
      IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ K) := by
  let D : Set (Fin 0 → ℝ) := {0}
  have hD : IsPolytope D := by
    refine ⟨{0}, ?_⟩
    simp [D]
  let e : E →ᵃ[ℝ] (Fin 0 → ℝ) × E :=
    (AffineMap.const ℝ E 0).prod (AffineMap.id ℝ E)
  refine ⟨0, D, hD, ⟨0, rfl⟩, e, ?_, ?_⟩
  · intro x hx y hy hxy
    exact congrArg Prod.snd hxy
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨hp, hx⟩
      exact ⟨p.2, hx, Prod.ext (show 0 = p.1 from (show p.1 = 0 from hp).symm) rfl⟩

private lemma fs_const_vertices {K : Set E} (hP : IsPolytope K)
    (φ : E →ᵃ[ℝ] ℝ) (c : ℝ) (hc : ∀ x, IsVertex K x → φ x = c) :
    ∀ x ∈ K, φ x = c := by
  have h₁ := fs_nonneg_vertices hP (φ - AffineMap.const ℝ E c)
    (fun x hx => sub_nonneg.mpr (hc x hx).ge)
  have h₂ := fs_nonneg_vertices hP (AffineMap.const ℝ E c - φ)
    (fun x hx => sub_nonneg.mpr (hc x hx).le)
  intro x hx
  exact le_antisymm (sub_nonneg.mp (h₂ x hx)) (sub_nonneg.mp (h₁ x hx))

private lemma fs_facet_alternative {K F H : Set E} (hP : IsPolytope K)
    (h3 : IsThreeLevel K) (hF : IsExposedFace K F)
    (hlines : ¬ VerticesOnTwoParallelLines F)
    (hH : IsFacet K H) (φ : E →ᵃ[ℝ] ℝ)
    (hnn : ∀ x ∈ K, 0 ≤ φ x) (he : H = {x ∈ K | φ x = 0}) :
    (∃ c, ∀ x ∈ F, φ x = c) ∨
      (∀ x, IsVertex K x → ∃ y, IsVertex F y ∧ φ y = φ x) := by
  classical
  have hFP := IsExposedFace.isPolytope hP hF
  obtain ⟨p, hp⟩ := fs_vertex_exists hFP hF.2.1
  by_cases hc : ∀ x, IsVertex F x → φ x = φ p
  · exact Or.inl ⟨φ p, fs_const_vertices hFP φ _ hc⟩
  push Not at hc
  obtain ⟨q, hq, hneq⟩ := hc
  let A := φ '' {x | IsVertex F x}
  let B := φ '' {x | IsVertex K x}
  have hfinA : A.Finite := (fs_vertices_finite hFP).image _
  have hfinB : B.Finite := (fs_vertices_finite hP).image _
  have hsub : A ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hF.isVertex_of_isVertex hx, rfl⟩
  have hpair : ({φ q, φ p} : Set ℝ) ⊆ A := by
    intro z hz
    rcases (show z = φ q ∨ z = φ p from hz) with rfl | rfl
    · exact ⟨q, hq, rfl⟩
    · exact ⟨p, hp, rfl⟩
  have hlo := Set.ncard_le_ncard hpair hfinA
  rw [Set.ncard_pair hneq] at hlo
  have hne : A.ncard ≠ 2 := fun h => hlines ⟨φ, h⟩
  have hhi : B.ncard ≤ 3 := h3 H hH φ hnn he
  have hback : B ⊆ A := by
    by_contra h
    have hlt := Set.ncard_lt_ncard (show A ⊂ B from ⟨hsub, h⟩) hfinB
    omega
  exact Or.inr fun x hx => hback ⟨x, hx, rfl⟩

private lemma fs_facet_nonconstant {K H : Set E} (hH : IsFacet K H)
    {φ : E →ᵃ[ℝ] ℝ} (he : H = {x ∈ K | φ x = 0}) :
    ∃ v ∈ vectorSpan ℝ K, φ.linear v ≠ 0 := by
  obtain ⟨p, hp⟩ := hH.2.1
  have hp0 : φ p = 0 := by
    rw [he] at hp
    exact hp.2
  by_contra hn
  apply hH.2.2.1
  apply Set.Subset.antisymm hH.1
  intro x hx
  have hm := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K (hH.1 hp))
  have hz : φ.linear (x - p) = 0 := by
    by_contra h
    exact hn ⟨_, hm, h⟩
  rw [fs_affine_sub, hp0, sub_zero] at hz
  rw [he]
  exact ⟨hx, hz⟩

private lemma fs_facet_proportional {K H : Set E} (hH : IsFacet K H)
    {φ ψ : E →ᵃ[ℝ] ℝ} (he : H = {x ∈ K | φ x = 0})
    {c : ℝ} (hc : ∀ x ∈ H, ψ x = c) :
    ∃ a : ℝ, ∀ v ∈ vectorSpan ℝ K, ψ.linear v = a * φ.linear v := by
  have hle : vectorSpan ℝ H ≤ vectorSpan ℝ K := by
    apply vectorSpan_mono
    exact hH.1
  have hz : ∀ x ∈ H, φ x = 0 := by
    intro x hx
    rw [he] at hx
    exact hx.2
  exact linear_eq_smul_of_codim_one (K := K) hle hH.2.2.2.2
    (affineMap_linear_eq_zero_of_const_on hz)
    (affineMap_linear_eq_zero_of_const_on hc) (fs_facet_nonconstant hH he)

private def fsSlides (K F : Set E) : Set E :=
  {v | ∀ x ∈ F, x + v ∈ K}

private lemma fs_slide_annihilate {K F : Set E} (hP : IsPolytope K)
    (hF : IsExposedFace K F) (φ : E →ᵃ[ℝ] ℝ)
    (hrange : ∀ x, IsVertex K x → ∃ y, IsVertex F y ∧ φ y = φ x) :
    ∀ v ∈ Submodule.span ℝ (fsSlides K F), φ.linear v = 0 := by
  classical
  have hFP := IsExposedFace.isPolytope hP hF
  let S := (fs_vertices_finite hFP).toFinset
  have hS (x : E) : x ∈ S ↔ IsVertex F x :=
    (fs_vertices_finite hFP).mem_toFinset
  obtain ⟨p, hp⟩ := fs_vertex_exists hFP hF.2.1
  have hne : S.Nonempty := ⟨p, (hS p).mpr hp⟩
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image φ hne
  obtain ⟨y, hy, hmin⟩ := S.exists_min_image φ hne
  have hupper : ∀ z ∈ K, 0 ≤ (AffineMap.const ℝ E (φ x) - φ) z := by
    apply fs_nonneg_vertices hP
    intro z hz
    obtain ⟨w, hw, he⟩ := hrange z hz
    change 0 ≤ φ x - φ z
    rw [← he]
    exact sub_nonneg.mpr (hmax w ((hS w).mpr hw))
  have hlower : ∀ z ∈ K, 0 ≤ (φ - AffineMap.const ℝ E (φ y)) z := by
    apply fs_nonneg_vertices hP
    intro z hz
    obtain ⟨w, hw, he⟩ := hrange z hz
    change 0 ≤ φ z - φ y
    rw [← he]
    exact sub_nonneg.mpr (hmin w ((hS w).mpr hw))
  have hle : Submodule.span ℝ (fsSlides K F) ≤ LinearMap.ker φ.linear := by
    apply Submodule.span_le.mpr
    intro v hv
    have h₁ := hupper _ (hv x ((hS x).mp hx).1)
    have h₂ := hlower _ (hv y ((hS y).mp hy).1)
    change 0 ≤ φ x - φ (x + v) at h₁
    change 0 ≤ φ (y + v) - φ y at h₂
    rw [fs_affine_add] at h₁ h₂
    change φ.linear v = 0
    linarith
  exact fun _ hv => hle hv

private lemma fs_height_alternative {K F : Set E} (hP : IsPolytope K)
    (h3 : IsThreeLevel K) (hF : IsExposedFace K F)
    (hlines : ¬ VerticesOnTwoParallelLines F)
    {W : Submodule ℝ E} (hW : W ∈ facetDirections K)
    {h : E →ᵃ[ℝ] ℝ} (hh : IsDirectionHeight K W h) :
    (∀ v ∈ vectorSpan ℝ F, h.linear v = 0) ∨
      (∀ v ∈ Submodule.span ℝ (fsSlides K F), h.linear v = 0) := by
  obtain ⟨H, hH, rfl⟩ := hW
  obtain ⟨φ, hnn, he⟩ := hH.2.2.2.1
  obtain ⟨c, hc⟩ := hh.2 H hH rfl
  obtain ⟨a, ha⟩ := fs_facet_proportional hH he hc
  rcases fs_facet_alternative hP h3 hF hlines hH φ hnn he with
      ⟨b, hb⟩ | hr
  · left
    have hle : vectorSpan ℝ F ≤ vectorSpan ℝ K := by
      apply vectorSpan_mono
      exact hF.1
    intro v hv
    rw [ha v (hle hv), affineMap_linear_eq_zero_of_const_on hb v hv, mul_zero]
  · right
    have hle : Submodule.span ℝ (fsSlides K F) ≤ vectorSpan ℝ K := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨x, hx⟩ := hF.2.1
      have hm := sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ K (hv x hx)) (subset_affineSpan ℝ K (hF.1 hx))
      simpa using hm
    intro v hv
    rw [ha v (hle hv), fs_slide_annihilate hP hF φ hr v hv, mul_zero]

private lemma fs_rectangular {K F : Set E} (hP : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hF : IsExposedFace K F) (hlines : ¬ VerticesOnTwoParallelLines F)
    {x w v : E} (hx : x ∈ K) (hw : w ∈ vectorSpan ℝ F)
    (hv : v ∈ Submodule.span ℝ (fsSlides K F)) (hend : x + w + v ∈ K) :
    x + w ∈ K ∧ x + v ∈ K := by
  classical
  let S := facetDirections K
  letI : Fintype S := (finite_facetDirections hP).fintype
  let b := (Fintype.equivFin S).symm
  let W := fun i : Fin (Fintype.card S) => (b i).val
  have hW : facetDirections K ⊆ Set.range W := by
    intro U hU
    obtain ⟨i, hi⟩ := b.surjective ⟨U, hU⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hex (i : Fin (Fintype.card S)) :
      ∃ h : E →ᵃ[ℝ] ℝ, IsDirectionHeight K (W i) h :=
    exists_directionHeight hP (b i).property
  choose h hh using hex
  have he := polytope_eq_inter_directionHeights hP hd W hW h hh
  have hle : vectorSpan ℝ F ≤ vectorSpan ℝ K := by
    apply vectorSpan_mono
    exact hF.1
  have hxw := add_mem_affineSpan_of_mem_vectorSpan
    (subset_affineSpan ℝ K hx) (hle hw)
  have hvK : v ∈ vectorSpan ℝ K := by
    have hm := sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hend) hxw
    simpa using hm
  have hxv := add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hx) hvK
  have hval (i : Fin (Fintype.card S)) :
      h i (x + w) ∈ Set.Icc (0 : ℝ) 1 ∧ h i (x + v) ∈ Set.Icc (0 : ℝ) 1 := by
    have h₁ := (he.le hx).2 i
    have h₂ := (he.le hend).2 i
    rw [fs_affine_add, fs_affine_add] at h₂
    rw [fs_affine_add, fs_affine_add]
    rcases fs_height_alternative hP h3 hF hlines (b i).property (hh i) with ha | ha
    · rw [ha w hw, add_zero] at h₂ ⊢
      exact ⟨h₁, h₂⟩
    · rw [ha v hv, add_zero] at h₂ ⊢
      exact ⟨h₂, h₁⟩
  exact ⟨he.ge ⟨hxw, fun i => (hval i).1⟩, he.ge ⟨hxv, fun i => (hval i).2⟩⟩

private lemma fs_slide_disjoint {K F : Set E} (hP : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hF : IsExposedFace K F) (hlines : ¬ VerticesOnTwoParallelLines F) :
    Disjoint (vectorSpan ℝ F) (Submodule.span ℝ (fsSlides K F)) := by
  rw [Submodule.disjoint_def]
  intro v hw hv
  by_contra hn
  obtain ⟨u, hu⟩ := fs_separate (Ne.symm hn)
  rw [map_zero] at hu
  obtain ⟨x, hx⟩ := fs_peak_nonempty hP (nonempty_of_one_le_affineDim hd) u
  have hm := (fs_rectangular hP hd h3 hF hlines hx.1 hw
    ((Submodule.span ℝ (fsSlides K F)).neg_mem hv)
    (by simpa using hx.1)).1
  have hh := hx.2 _ hm
  rw [map_add] at hh
  linarith

private lemma fs_slide_product {K F : Set E} (hP : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hF : IsExposedFace K F) (hlines : ¬ VerticesOnTwoParallelLines F)
    (hspan : vectorSpan ℝ K ≤ vectorSpan ℝ F ⊔ Submodule.span ℝ (fsSlides K F)) :
    ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
      IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F) := by
  classical
  let W := vectorSpan ℝ F
  let T := Submodule.span ℝ (fsSlides K F)
  have hdis : Disjoint W T := fs_slide_disjoint hP hd h3 hF hlines
  have hex : ∃ U : Submodule ℝ E, T ≤ U ∧ IsCompl W U := by
    first
    | exact hdis.exists_isCompl
    | exact hdis.symm.exists_isCompl
    | obtain ⟨U, h₁, h₂⟩ := hdis.exists_isCompl
      exact ⟨U, h₂, h₁⟩
    | obtain ⟨U, h₁, h₂⟩ := hdis.symm.exists_isCompl
      exact ⟨U, h₁, h₂.symm⟩
    | obtain ⟨U, h₁, h₂⟩ := hdis.exists_isCompl
      exact ⟨U, h₁, h₂.symm⟩
    | obtain ⟨U, h₁, h₂⟩ := hdis.symm.exists_isCompl
      exact ⟨U, h₂, h₁.symm⟩
  obtain ⟨U, hTU, hWU⟩ := hex
  let π : E →ₗ[ℝ] E := W.subtype.comp (W.projectionOnto U hWU)
  have hπW (w : E) (hw : w ∈ W) : π w = w := by
    let w' : W := ⟨w, hw⟩
    change ((W.projectionOnto U hWU (w' : E)) : E) = w
    rw [Submodule.projectionOnto_apply_left]
  have hπT (v : E) (hv : v ∈ T) : π v = 0 := by
    let v' : U := ⟨v, hTU hv⟩
    change ((W.projectionOnto U hWU (v' : E)) : E) = 0
    rw [Submodule.projectionOnto_apply_right]
    rfl
  obtain ⟨p, hp⟩ := hF.2.1
  let g : E →ᵃ[ℝ] E := AffineMap.const ℝ E p +
    π.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E p)
  let m := Module.finrank ℝ E
  let b : E ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ E).equivFun
  let f : E →ᵃ[ℝ] (Fin m → ℝ) :=
    b.toLinearMap.toAffineMap.comp (AffineMap.id ℝ E - g)
  let D := f '' K
  have hf (x : E) : f x = b (x - g x) := rfl
  have hg (x : E) : g x = p + π (x - p) := rfl
  have hD : IsPolytope D := by
    obtain ⟨S, hS⟩ := hP
    refine ⟨S.image f, ?_⟩
    unfold D
    rw [hS, AffineMap.image_convexHull, Finset.coe_image]
  have hsplit (x : E) (hx : x ∈ K) :
      g x ∈ F ∧ x - g x ∈ T ∧ p + (x - g x) ∈ K := by
    have hm := hspan (sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K (hF.1 hp)))
    obtain ⟨w, hw, v, hv, he⟩ := Submodule.mem_sup.mp hm
    have hx' : p + w + v = x := by rw [add_assoc, he]; abel
    have hg' : g x = p + w := by
      rw [hg, ← he, map_add, hπW w hw, hπT v hv, add_zero]
    have hv' : x - g x = v := by rw [hg', ← hx']; abel
    have hrect := fs_rectangular hP hd h3 hF hlines (hF.1 hp) hw hv
      (hx'.symm ▸ hx)
    obtain ⟨φ, hφ, hFe⟩ := hF.2.2
    have hzero : ∀ z ∈ F, φ z = 0 := by
      intro z hz
      rw [hFe] at hz
      exact hz.2
    rw [hv', hg']
    refine ⟨?_, hv, hrect.2⟩
    rw [hFe]
    exact ⟨hrect.1, by rw [fs_affine_add, hzero p hp,
      affineMap_linear_eq_zero_of_const_on hzero w hw, add_zero]⟩
  refine ⟨m, D, hD, ⟨f p, p, hF.1 hp, rfl⟩, f.prod g, ?_, ?_⟩
  · intro x hx y hy hxy
    have h₁ : f x = f y := congrArg Prod.fst hxy
    have h₂ : g x = g y := congrArg Prod.snd hxy
    rw [hf, hf, h₂] at h₁
    have hsub : x - g y = y - g y := b.injective h₁
    rw [sub_eq_add_neg, sub_eq_add_neg] at hsub
    exact add_right_cancel hsub
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hsplit x hx).1⟩
    · rintro ⟨d, y⟩ ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨_, hv, hpv⟩ := hsplit x hx
      let v := x - g x
      have hw : p - y ∈ W := sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ F hp) (subset_affineSpan ℝ F hy)
      have hyv : y + v ∈ K := by
        refine (fs_rectangular hP hd h3 hF hlines (hF.1 hy) hw hv ?_).2
        rw [show y + (p - y) = p by abel]
        exact hpv
      have hyw : y - p ∈ W := sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hp)
      have hgy : g (y + v) = y := by
        rw [hg, show y + v - p = y - p + v by abel,
          map_add, hπW _ hyw, hπT _ hv]
        abel
      refine ⟨y + v, hyv, Prod.ext ?_ hgy⟩
      change f (y + v) = f x
      rw [hf, hf, hgy, add_sub_cancel_left]

private lemma fs_subspace_separator (W : Submodule ℝ E) {x : E} (hx : x ∉ W) :
    ∃ u : E →L[ℝ] ℝ, u x = 1 ∧ ∀ y ∈ W, u y = 0 := by
  obtain ⟨v, r, hv, hr⟩ :=
    geometric_hahn_banach_closed_point W.convex W.closed_of_finiteDimensional hx
  have hpos : 0 < v x := by
    have h := hv 0 W.zero_mem
    rw [map_zero] at h
    exact h.trans hr
  refine ⟨(v x)⁻¹ • v, ?_, ?_⟩
  · change (v x)⁻¹ * v x = 1
    exact inv_mul_cancel₀ hpos.ne'
  · intro y hy
    have hzero : v y = 0 := by
      by_contra hn
      have h := hv _ (W.smul_mem (r / v y) hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at h
      exact lt_irrefl _ h
    change (v x)⁻¹ * v y = 0
    rw [hzero, mul_zero]

private lemma fs_span_from_differences {K : Set E} (P : Submodule ℝ E) (p : E)
    (h : ∀ x ∈ K, x - p ∈ P) : vectorSpan ℝ K ≤ P := by
  intro v hv
  by_contra hn
  obtain ⟨u, hu, huP⟩ := fs_subspace_separator P hn
  have hc : ∀ x ∈ K, u.toLinearMap.toAffineMap x = u p := by
    intro x hx
    have hh := huP _ (h x hx)
    rw [map_sub] at hh
    exact sub_eq_zero.mp hh
  have hz : u v = 0 := affineMap_linear_eq_zero_of_const_on hc v hv
  exact one_ne_zero (hu.symm.trans hz)

private lemma fs_span_by_faces {K F : Set E} (hP : IsPolytope K)
    (hF : IsExposedFace K F) (P : Submodule ℝ E)
    (hFP : vectorSpan ℝ F ≤ P)
    {p x : E} (hp : p ∈ F) (hx : x ∈ K) (hxF : x ∉ F) (hxP : x - p ∈ P)
    (hproper : ∀ G, IsExposedFace K G → F ⊆ G → G ≠ K → vectorSpan ℝ G ≤ P) :
    vectorSpan ℝ K ≤ P := by
  classical
  apply fs_span_from_differences P p
  intro y hy
  by_contra hn
  obtain ⟨u, hu, huP⟩ := fs_subspace_separator P hn
  obtain ⟨t, ht, hFe⟩ := hF.2.2
  have hzero (z : E) (hz : z ∈ F) : t z = 0 := by
    rw [hFe] at hz
    exact hz.2
  have hconst (z : E) (hz : z ∈ F) : u z = u p := by
    have h := huP _ (hFP (sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ F hz) (subset_affineSpan ℝ F hp)))
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have htx : 0 < t x := by
    refine lt_of_le_of_ne (ht x hx) ?_
    intro h
    apply hxF
    rw [hFe]
    exact ⟨hx, h.symm⟩
  let S := (fs_vertices_finite hP).toFinset
  have hS (z : E) : z ∈ S ↔ IsVertex K z :=
    (fs_vertices_finite hP).mem_toFinset
  obtain ⟨z₀, hz₀⟩ := fs_vertex_exists hP ⟨x, hx⟩
  let r := fun z : E => (u z - u p) / t z
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image r ⟨z₀, (hS z₀).mpr hz₀⟩
  let a := r z
  let φ : E →ᵃ[ℝ] ℝ :=
    a • t - (u.toLinearMap.toAffineMap - AffineMap.const ℝ E (u p))
  have hφ (q : E) : φ q = a * t q - (u q - u p) := rfl
  have hnn : ∀ q ∈ K, 0 ≤ φ q := by
    apply fs_nonneg_vertices hP
    intro q hq
    rw [hφ]
    rcases (ht q hq.1).eq_or_lt with h | h
    · have hqF : q ∈ F := by rw [hFe]; exact ⟨hq.1, h.symm⟩
      rw [← h, hconst q hqF]
      simp
    · exact sub_nonneg.mpr ((div_le_iff₀ h).mp (hmax q ((hS q).mpr hq)))
  have ha : 0 < a := by
    have h := hnn y hy
    rw [hφ] at h
    rw [map_sub] at hu
    by_contra! hbad
    linarith [mul_nonpos_of_nonpos_of_nonneg hbad (ht y hy)]
  have htz : t z ≠ 0 := by
    intro h
    have hz0 : a = 0 := by simp [a, r, h]
    exact ha.ne' hz0
  have haz : a * t z = u z - u p := div_mul_cancel₀ _ htz
  let G := {q ∈ K | φ q = 0}
  have hFG : F ⊆ G := by
    intro q hq
    exact ⟨hF.1 hq, by rw [hφ, hzero q hq, hconst q hq]; ring⟩
  have hG : IsExposedFace K G :=
    ⟨fun _ h => h.1, ⟨p, hFG hp⟩, φ, hnn, rfl⟩
  have hne : G ≠ K := by
    intro he
    have hxG : x ∈ G := he.symm ▸ hx
    have hh := hxG.2
    have hux := huP _ hxP
    rw [map_sub] at hux
    rw [hφ, hux, sub_zero] at hh
    exact (mul_pos ha htx).ne' hh
  have hzG : z ∈ G := ⟨((hS z).mp hz).1, by rw [hφ, haz, sub_self]⟩
  have hzp := hproper G hG hFG hne
    (sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ G hzG) (subset_affineSpan ℝ G (hFG hp)))
  have hh := huP _ hzp
  rw [map_sub] at hh
  exact (mul_ne_zero ha.ne' htz) (haz.trans hh)

private lemma fs_intermediate_face {K F : Set E} (hP : IsPolytope K)
    (hF : IsTwoFace K F) (hd : 3 < affineDim K) :
    ∃ G, IsExposedFace K G ∧ F ⊆ G ∧ F ≠ G ∧ G ≠ K := by
  have hdF := hF.2
  have hne : F ≠ K := by
    intro he
    rw [he] at hdF
    omega
  obtain ⟨p, hp⟩ := hF.1.2.1
  obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp
    (show ¬ K ⊆ F from fun h => hne (Set.Subset.antisymm hF.1.1 h))
  have hxp : x - p ≠ 0 := sub_ne_zero.mpr (fun h => hxF (h.symm ▸ hp))
  let W := vectorSpan ℝ F
  let L := Submodule.span ℝ {x - p}
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hxp
  have hW : Module.finrank ℝ W = 2 := hdF
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W L
  by_contra hn
  have hle : vectorSpan ℝ K ≤ W ⊔ L := by
    refine fs_span_by_faces hP hF.1 _ le_sup_left hp hx hxF
      (show x - p ∈ W ⊔ L from
        (le_sup_right : L ≤ W ⊔ L) (Submodule.subset_span (Set.mem_singleton _))) ?_
    intro G hG hFG hGK
    have he : F = G := by
      by_contra h
      exact hn ⟨G, hG, hFG, h, hGK⟩
    rw [← he]
    exact le_sup_left
  have hle' : affineDim K ≤ Module.finrank ℝ ↥(W ⊔ L : Submodule ℝ E) :=
    Submodule.finrank_mono hle
  omega

private def fsLayer (K : Set E) (t : E →ᵃ[ℝ] ℝ) (a : ℝ) : Set E :=
  convexHull ℝ {x | IsVertex K x ∧ t x = a}

private lemma fs_layer_data {K : Set E} (hP : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (a : ℝ) :
    IsPolytope (fsLayer K t a) ∧ fsLayer K t a ⊆ {x ∈ K | t x = a} := by
  classical
  let V := {x | IsVertex K x ∧ t x = a}
  have hfin : V.Finite := (fs_vertices_finite hP).subset (fun _ h => h.1)
  have hval : t '' fsLayer K t a ⊆ {a} := by
    unfold fsLayer
    rw [AffineMap.image_convexHull]
    apply convexHull_min _ (convex_singleton a)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hsub : fsLayer K t a ⊆ K :=
    convexHull_min (fun _ h => h.1.1) hP.convex
  refine ⟨⟨hfin.toFinset, ?_⟩, fun x hx => ⟨hsub hx, hval ⟨x, hx, rfl⟩⟩⟩
  rw [hfin.coe_toFinset]
  rfl

private lemma fs_layer_mem {K : Set E} {t : E →ᵃ[ℝ] ℝ} {a : ℝ}
    {x : E} (hx : IsVertex K x) (ht : t x = a) : x ∈ fsLayer K t a :=
  subset_convexHull ℝ _ (show IsVertex K x ∧ t x = a from ⟨hx, ht⟩)

private lemma fs_gap_unique {K F B C : Set E} (hP : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsFacet K F) (hlines : ¬ VerticesOnTwoParallelLines F)
    (t : E →ᵃ[ℝ] ℝ) (hFe : F = {x ∈ K | t x = 0})
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hB : B ⊆ {x ∈ K | t x = a}) (hC : C ⊆ {x ∈ K | t x = b})
    (hcover : ∀ v, IsVertex K v → v ∈ F ∨ v ∈ B ∨ v ∈ C)
    (u : E →L[ℝ] ℝ) {x y z : E}
    (hx : x ∈ fsPeak F u) (hy : y ∈ fsPeak B u) (hz : z ∈ fsPeak C u)
    (hgap : 0 < b * (u y - u x) - a * (u z - u x)) :
    (fsPeak F u).Subsingleton ∧ (fsPeak B u).Subsingleton ∧
      (fsPeak C u).Subsingleton := by
  have hEF : IsExposedFace K F := ⟨hF.1, hF.2.1, hF.2.2.2.1⟩
  have htF (p : E) (hp : p ∈ F) : t p = 0 := by
    rw [hFe] at hp
    exact hp.2
  let α := (u y - u x) / a
  let β := (u z - u y) / (b - a)
  have hα : α * a = u y - u x := div_mul_cancel₀ _ ha.ne'
  have hβ : β * (b - a) = u z - u y :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  have hαb : u z - u x < α * b := by
    apply lt_of_mul_lt_mul_left _ ha.le
    have hh : b * (α * a) = b * (u y - u x) :=
      congrArg (fun r : ℝ => b * r) hα
    linarith only [hh, hgap]
  have hβa : β * a < u y - u x := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
    have hh : a * (β * (b - a)) = a * (u z - u y) :=
      congrArg (fun r : ℝ => a * r) hβ
    linarith only [hh, hgap]
  let φ : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E (u x) - u.toLinearMap.toAffineMap + α • t
  let ψ : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E (u y) - u.toLinearMap.toAffineMap +
      β • (t - AffineMap.const ℝ E a)
  have hφ (p : E) : φ p = u x - u p + α * t p := rfl
  have hψ (p : E) : ψ p = u y - u p + β * (t p - a) := rfl
  have hφA (p : E) (hp : p ∈ F) : φ p = u x - u p := by
    rw [hφ, htF p hp, mul_zero, add_zero]
  have hφB (p : E) (hp : p ∈ B) : φ p = u y - u p := by
    rw [hφ, (hB hp).2, hα]
    ring
  have hφC (p : E) (hp : p ∈ C) : 0 < φ p := by
    rw [hφ, (hC hp).2]
    linarith [hz.2 p hp]
  have hψA (p : E) (hp : p ∈ F) : 0 < ψ p := by
    rw [hψ, htF p hp]
    linarith [hx.2 p hp]
  have hψB (p : E) (hp : p ∈ B) : ψ p = u y - u p := by
    rw [hψ, (hB hp).2, sub_self, mul_zero, add_zero]
  have hψC (p : E) (hp : p ∈ C) : ψ p = u z - u p := by
    rw [hψ, (hC hp).2, hβ]
    ring
  have hφnn : ∀ p ∈ K, 0 ≤ φ p := by
    apply fs_nonneg_vertices hP
    intro p hp
    rcases hcover p hp with h | h | h
    · rw [hφA p h]
      exact sub_nonneg.mpr (hx.2 p h)
    · rw [hφB p h]
      exact sub_nonneg.mpr (hy.2 p h)
    · exact (hφC p h).le
  have hψnn : ∀ p ∈ K, 0 ≤ ψ p := by
    apply fs_nonneg_vertices hP
    intro p hp
    rcases hcover p hp with h | h | h
    · exact (hψA p h).le
    · rw [hψB p h]
      exact sub_nonneg.mpr (hy.2 p h)
    · rw [hψC p h]
      exact sub_nonneg.mpr (hz.2 p h)
  let G := {p ∈ K | φ p = 0}
  let H := {p ∈ K | ψ p = 0}
  have hxG : x ∈ G := ⟨hF.1 hx.1, by rw [hφA x hx.1, sub_self]⟩
  have hyG : y ∈ G := ⟨(hB hy.1).1, by rw [hφB y hy.1, sub_self]⟩
  have hyH : y ∈ H := ⟨(hB hy.1).1, by rw [hψB y hy.1, sub_self]⟩
  have hzH : z ∈ H := ⟨(hC hz.1).1, by rw [hψC z hz.1, sub_self]⟩
  have hG : IsExposedFace K G := ⟨fun _ h => h.1, ⟨x, hxG⟩, φ, hφnn, rfl⟩
  have hH : IsExposedFace K H := ⟨fun _ h => h.1, ⟨y, hyH⟩, ψ, hψnn, rfl⟩
  have hHne : H ≠ K := by
    intro he
    have hm : x ∈ H := he.symm ▸ hF.1 hx.1
    exact (hψA x hx.1).ne' hm.2
  have hdimH : affineDim H ≤ 1 := by
    have hlt := fs_face_dim_lt hH hHne
    by_contra! hbad
    have hHf : IsFacet K H :=
      ⟨hH.1, hH.2.1, hHne, hH.2.2, by omega⟩
    rcases fs_facet_alternative hP h3 hEF hlines hHf ψ hψnn rfl with
        ⟨c, hc⟩ | hr
    · obtain ⟨r, hr⟩ := fs_facet_proportional hF hFe hc
      have hv := hr (z - y) (sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ K hzH.1) (subset_affineSpan ℝ K hyH.1))
      rw [fs_affine_sub, fs_affine_sub, hzH.2, hyH.2,
        (hC hz.1).2, (hB hy.1).2, sub_self] at hv
      have hr0 : r = 0 :=
        (mul_eq_zero.mp hv.symm).resolve_right (sub_ne_zero.mpr hab.ne')
      have hw := hr (x - y) (sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ K hxG.1) (subset_affineSpan ℝ K hyH.1))
      rw [fs_affine_sub, hyH.2, sub_zero, hr0, zero_mul] at hw
      exact (hψA x hx.1).ne' hw
    · obtain ⟨p, hp⟩ := fs_vertex_exists (IsExposedFace.isPolytope hP hH) hH.2.1
      obtain ⟨q, hq, heq⟩ := hr p (hH.isVertex_of_isVertex hp)
      exact (hψA q hq.1).ne' (heq.trans hp.1.2)
  have hHt (p : E) (hp : IsVertex H p) : t p = a ∨ t p = b := by
    rcases hcover p (hH.isVertex_of_isVertex hp) with h | h | h
    · exact ((hψA p h).ne' hp.1.2).elim
    · exact Or.inl (hB h).2
    · exact Or.inr (hC h).2
  have hHP := IsExposedFace.isPolytope hP hH
  obtain ⟨hHa, hHb⟩ := fs_end_faces hHP t hab hHt
    ⟨y, hyH, (hB hy.1).2⟩ ⟨z, hzH, (hC hz.1).2⟩
  have hHa' : {p ∈ H | t p = a} ≠ H := by
    intro he
    have hm : z ∈ {p ∈ H | t p = a} := he.symm ▸ hzH
    exact hab.ne (hm.2.symm.trans (hC hz.1).2)
  have hHb' : {p ∈ H | t p = b} ≠ H := by
    intro he
    have hm : y ∈ {p ∈ H | t p = b} := he.symm ▸ hyH
    exact hab.ne ((hB hy.1).2.symm.trans hm.2)
  have hsa := fs_zero_dim (K := {p ∈ H | t p = a})
    (by have := fs_face_dim_lt hHa hHa'; omega)
  have hsb := fs_zero_dim (K := {p ∈ H | t p = b})
    (by have := fs_face_dim_lt hHb hHb'; omega)
  have hGt (p : E) (hp : IsVertex G p) : t p = 0 ∨ t p = a := by
    rcases hcover p (hG.isVertex_of_isVertex hp) with h | h | h
    · exact Or.inl (htF p h)
    · exact Or.inr (hB h).2
    · exact ((hφC p h).ne' hp.1.2).elim
  obtain ⟨w, hw⟩ := fs_prism_induction t ha (affineDim G)
    (IsExposedFace.isPolytope hP hG) (fs_inherit_para hP hpara hG) hGt
    ⟨x, hxG, htF x hx.1⟩ ⟨y, hyG, (hB hy.1).2⟩ rfl
  have hmove (p : E) (hp : p ∈ fsPeak F u) : p + w ∈ {q ∈ H | t q = a} := by
    have hpG : p ∈ G := by
      refine ⟨hF.1 hp.1, ?_⟩
      rw [hφA p hp.1]
      exact sub_eq_zero.mpr (le_antisymm (hp.2 x hx.1) (hx.2 p hp.1))
    have hm := hw.1 p ⟨hpG, htF p hp.1⟩
    refine ⟨⟨hm.1.1, ?_⟩, hm.2⟩
    have heq := hm.1.2
    rw [hφ, hm.2, hα] at heq
    rw [hψ, hm.2, sub_self, mul_zero]
    linarith
  have hBm (p : E) (hp : p ∈ fsPeak B u) : p ∈ {q ∈ H | t q = a} := by
    refine ⟨⟨(hB hp.1).1, ?_⟩, (hB hp.1).2⟩
    rw [hψB p hp.1]
    exact sub_eq_zero.mpr (le_antisymm (hp.2 y hy.1) (hy.2 p hp.1))
  have hCm (p : E) (hp : p ∈ fsPeak C u) : p ∈ {q ∈ H | t q = b} := by
    refine ⟨⟨(hC hp.1).1, ?_⟩, (hC hp.1).2⟩
    rw [hψC p hp.1]
    exact sub_eq_zero.mpr (le_antisymm (hp.2 z hz.1) (hz.2 p hp.1))
  exact ⟨fun p hp q hq => add_right_cancel (hsa (hmove p hp) (hmove q hq)),
    fun p hp q hq => hsa (hBm p hp) (hBm q hq),
    fun p hp q hq => hsb (hCm p hp) (hCm q hq)⟩

private lemma fs_local_constant {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (P : X → Prop)
    (hloc : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → (P x ↔ P y))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hpx : P x) : P y := by
  let U : Set X := {z | z ∈ S → P z}
  let V : Set X := {z | z ∈ S → ¬ P z}
  have hu (z : X) (hz : z ∈ S) (hp : P z) : z ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hloc z hz] with w hw
    exact fun h => (hw h).mp hp
  have hv (z : X) (hz : z ∈ S) (hp : ¬ P z) : z ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hloc z hz] with w hw
    exact fun h hp' => hp ((hw h).mpr hp')
  have hcover : S ⊆ interior U ∪ interior V := by
    intro z hz
    by_cases hp : P z
    · exact Or.inl (hu z hz hp)
    · exact Or.inr (hv z hz hp)
  by_contra hn
  obtain ⟨z, hz, hzU, hzV⟩ := hS (interior U) (interior V)
    isOpen_interior isOpen_interior hcover
    ⟨x, hx, hu x hx hpx⟩ ⟨y, hy, hv y hy hn⟩
  have h₁ : z ∈ U := interior_subset hzU
  have h₂ : z ∈ V := interior_subset hzV
  exact h₂ hz (h₁ hz)

private lemma fs_gap_impossible {A B C : Set E}
    (hA : IsPolytope A) (hB : IsPolytope B) (hC : IsPolytope C)
    (hd : affineDim A = 2) (a b : ℝ)
    (hunique : ∀ (u : E →L[ℝ] ℝ) (x y z : E),
      x ∈ fsPeak A u → y ∈ fsPeak B u → z ∈ fsPeak C u →
      0 < b * (u y - u x) - a * (u z - u x) →
      (fsPeak A u).Subsingleton ∧ (fsPeak B u).Subsingleton ∧
        (fsPeak C u).Subsingleton)
    (u : E →L[ℝ] ℝ) {x y z : E}
    (hx : x ∈ fsPeak A u) (hy : y ∈ fsPeak B u) (hz : z ∈ fsPeak C u)
    (hgap : 0 < b * (u y - u x) - a * (u z - u x)) : False := by
  let d := b • (y - x) - a • (z - x)
  have hval (v : E →L[ℝ] ℝ) :
      v d = b * (v y - v x) - a * (v z - v x) := by
    unfold d
    rw [map_sub, map_smul, map_smul, map_sub, map_sub, smul_eq_mul, smul_eq_mul]
  have hud : 0 < u d := by rw [hval]; exact hgap
  have hdne : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hud
    exact lt_irrefl _ hud
  let S := {v : E →L[ℝ] ℝ | 0 < v d}
  let P := fun v : E →L[ℝ] ℝ =>
    x ∈ fsPeak A v ∧ y ∈ fsPeak B v ∧ z ∈ fsPeak C v
  have hcv : Convex ℝ S := by
    intro v hv w hw r s hr hs hrs
    change 0 < v d at hv
    change 0 < w d at hw
    change 0 < r * v d + s * w d
    rcases hr.eq_or_lt with h | h
    · have hs1 : s = 1 := by linarith
      rw [← h, zero_mul, hs1, one_mul, zero_add]
      exact hw
    · exact add_pos_of_pos_of_nonneg (mul_pos h hv) (mul_nonneg hs hw.le)
  have ha : A.Nonempty := ⟨x, hx.1⟩
  have hb : B.Nonempty := ⟨y, hy.1⟩
  have hc : C.Nonempty := ⟨z, hz.1⟩
  have hloc (v : E →L[ℝ] ℝ) (hv : v ∈ S) :
      ∀ᶠ w in 𝓝 v, w ∈ S → (P v ↔ P w) := by
    filter_upwards [fs_peak_near hA ha v, fs_peak_near hB hb v,
      fs_peak_near hC hc v] with w hwA hwB hwC
    intro _
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have hv' : 0 < v d := hv
      rw [hval] at hv'
      obtain ⟨hs₁, hs₂, hs₃⟩ := hunique v x y z h₁ h₂ h₃ hv'
      obtain ⟨p, hp⟩ := fs_peak_nonempty hA ha w
      obtain ⟨q, hq⟩ := fs_peak_nonempty hB hb w
      obtain ⟨r, hr⟩ := fs_peak_nonempty hC hc w
      exact ⟨hs₁ (hwA hp) h₁ ▸ hp, hs₂ (hwB hq) h₂ ▸ hq,
        hs₃ (hwC hr) h₃ ▸ hr⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨hwA h₁, hwB h₂, hwC h₃⟩
  have hprop (v : E →L[ℝ] ℝ) (hv : 0 < v d) : x ∈ fsPeak A v :=
    (fs_local_constant hcv.isPreconnected P hloc
      (show u ∈ S from hud) (show v ∈ S from hv) ⟨hx, hy, hz⟩).1
  let L := Submodule.span ℝ {d}
  have hle : vectorSpan ℝ A ≤ L := by
    apply fs_span_from_differences L x
    intro p hp
    by_contra hn
    obtain ⟨v, hv, hvL⟩ := fs_subspace_separator L hn
    have hvd : v d = 0 := hvL _ (Submodule.subset_span (Set.mem_singleton _))
    rw [map_sub] at hv
    let r := u x - u p + 1
    have hpos : 0 < (u + r • v) d := by
      change 0 < u d + r * v d
      rw [hvd, mul_zero, add_zero]
      exact hud
    have hineq := (hprop _ hpos).2 p hp
    change u p + r * v p ≤ u x + r * v x at hineq
    have hr : r * (v p - v x) = u x - u p + 1 := by
      rw [hv, mul_one]
    linarith
  have hdim : Module.finrank ℝ L = 1 := finrank_span_singleton hdne
  have hle' : affineDim A ≤ Module.finrank ℝ L := Submodule.finrank_mono hle
  omega

private lemma fs_no_middle_vertex {K F : Set E} (hP : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsFacet K F) (hlines : ¬ VerticesOnTwoParallelLines F)
    (t : E →ᵃ[ℝ] ℝ) (hFe : F = {x ∈ K | t x = 0})
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : ∀ v, IsVertex K v → t v = 0 ∨ t v = a ∨ t v = b)
    {m q : E} (hm : IsVertex K m) (hma : t m = a)
    (hq : IsVertex K q) (hqb : t q = b) : False := by
  classical
  let B := fsLayer K t a
  let C := fsLayer K t b
  obtain ⟨hBP, hB⟩ := fs_layer_data hP t a
  obtain ⟨hCP, hC⟩ := fs_layer_data hP t b
  have hFP := IsFacet.isPolytope hP hF
  have hEF : IsExposedFace K F := ⟨hF.1, hF.2.1, hF.2.2.2.1⟩
  have hcover (v : E) (hv : IsVertex K v) : v ∈ F ∨ v ∈ B ∨ v ∈ C := by
    rcases ht v hv with h | h | h
    · left
      rw [hFe]
      exact ⟨hv.1, h⟩
    · exact Or.inr (Or.inl (fs_layer_mem hv h))
    · exact Or.inr (Or.inr (fs_layer_mem hv h))
  let V := {v | IsVertex K v ∧ (t v = 0 ∨ t v = b)}
  let D := convexHull ℝ V
  have hfin : V.Finite := (fs_vertices_finite hP).subset (fun _ hv => hv.1)
  have hDK : D ⊆ K := convexHull_min (fun _ hv => hv.1.1) hP.convex
  have hmD : m ∉ D := by
    intro h
    have hm' : IsVertex D m := by
      refine ⟨h, ?_⟩
      intro x hx y hy hseg
      exact hm.2 (hDK hx) (hDK hy) hseg
    have hv : m ∈ V := extremePoints_convexHull_subset hm'
    rcases hv.2 with h | h <;> linarith
  have hFD : F ⊆ D := by
    rw [hFP.eq_convexHull_extremePoints]
    apply convexHull_mono
    intro v hv
    have hvF : v ∈ F := hv.1
    rw [hFe] at hvF
    exact ⟨hEF.isVertex_of_isVertex hv, Or.inl hvF.2⟩
  have hCD : C ⊆ D := by
    apply convexHull_mono
    intro v hv
    exact ⟨hv.1, Or.inr hv.2⟩
  have hDP : IsPolytope D := by
    refine ⟨hfin.toFinset, ?_⟩
    simp only [D, hfin.coe_toFinset]
  obtain ⟨u, r, hu, hr⟩ :=
    geometric_hahn_banach_closed_point hDP.convex hDP.isClosed hmD
  obtain ⟨x, hx⟩ := fs_peak_nonempty hFP hF.2.1 u
  obtain ⟨y, hy⟩ := fs_peak_nonempty hBP ⟨m, fs_layer_mem hm hma⟩ u
  obtain ⟨z, hz⟩ := fs_peak_nonempty hCP ⟨q, fs_layer_mem hq hqb⟩ u
  have hxy : u x < u y :=
    ((hu x (hFD hx.1)).trans hr).trans_le (hy.2 m (fs_layer_mem hm hma))
  have hzy : u z < u y :=
    ((hu z (hCD hz.1)).trans hr).trans_le (hy.2 m (fs_layer_mem hm hma))
  have hgap : 0 < b * (u y - u x) - a * (u z - u x) := by
    linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy),
      mul_pos ha (sub_pos.mpr hzy)]
  have hdF : affineDim F = 2 := by
    have := hF.2.2.2.2
    omega
  refine fs_gap_impossible hFP hBP hCP hdF a b ?_ u hx hy hz hgap
  intro v p s w hp hs hw hgap'
  exact fs_gap_unique hP hd h3 hpara hF hlines t hFe ha hab hB hC
    hcover v hp hs hw hgap'

private lemma fs_three_dim_slide {K F : Set E} (hP : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsTwoFace K F) (hlines : ¬ VerticesOnTwoParallelLines F)
    {p : E} (hp : p ∈ F) :
    ∃ x ∈ K, x ∉ F ∧ x - p ∈ Submodule.span ℝ (fsSlides K F) := by
  classical
  have hdF := hF.2
  have hne : F ≠ K := by
    intro he
    rw [he] at hdF
    omega
  have hfac : IsFacet K F :=
    ⟨hF.1.1, hF.1.2.1, hne, hF.1.2.2, by omega⟩
  obtain ⟨t, hnn, hFe⟩ := hF.1.2.2
  let S := (fs_vertices_finite hP).toFinset
  have hS (v : E) : v ∈ S ↔ IsVertex K v :=
    (fs_vertices_finite hP).mem_toFinset
  obtain ⟨o, ho⟩ := fs_vertex_exists (IsExposedFace.isPolytope hP hF.1) hF.1.2.1
  have hoK := hF.1.isVertex_of_isVertex ho
  have ho0 : t o = 0 := by
    have hm := ho.1
    rw [hFe] at hm
    exact hm.2
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image t ⟨o, (hS o).mpr hoK⟩
  have hqK := (hS q).mp hq
  let b := t q
  have hb : 0 < b := by
    by_contra! hn
    have hc : ∀ v, IsVertex K v → t v = 0 := by
      intro v hv
      exact le_antisymm ((hmax v ((hS v).mpr hv)).trans hn) (hnn v hv.1)
    have hz := fs_const_vertices hP t 0 hc
    apply hne
    apply Set.Subset.antisymm hF.1.1
    intro v hv
    rw [hFe]
    exact ⟨hv, hz v hv⟩
  have ht (v : E) (hv : IsVertex K v) : t v = 0 ∨ t v = b := by
    by_cases hv0 : t v = 0
    · exact Or.inl hv0
    by_cases hvb : t v = b
    · exact Or.inr hvb
    have ha : 0 < t v := lt_of_le_of_ne (hnn v hv.1) (Ne.symm hv0)
    have hab : t v < b := lt_of_le_of_ne (hmax v ((hS v).mpr hv)) hvb
    let A : Set ℝ := {0, t v, b}
    let R := t '' {z | IsVertex K z}
    have hsub : A ⊆ R := by
      intro r hr
      rcases (show r = 0 ∨ r = t v ∨ r = b from hr) with rfl | rfl | rfl
      · exact ⟨o, hoK, ho0⟩
      · exact ⟨v, hv, rfl⟩
      · exact ⟨q, hqK, rfl⟩
    have hcard : A.ncard = 3 := by
      have hnot : (0 : ℝ) ∉ ({t v, b} : Set ℝ) := by
        simp [ha.ne, hb.ne]
      unfold A
      rw [Set.ncard_insert_of_notMem hnot, Set.ncard_pair hab.ne]
    have hR : R.ncard ≤ 3 := h3 F hfac t hnn hFe
    have hback : R ⊆ A := by
      by_contra hn
      have hlt := Set.ncard_lt_ncard (show A ⊂ R from ⟨hsub, hn⟩)
        ((fs_vertices_finite hP).image t)
      omega
    have hall (w : E) (hw : IsVertex K w) :
        t w = 0 ∨ t w = t v ∨ t w = b := hback ⟨w, hw, rfl⟩
    exact (fs_no_middle_vertex hP hd h3 hpara hfac hlines t hFe ha hab
      hall hv rfl hqK rfl).elim
  obtain ⟨w, hw⟩ := fs_prism_induction t hb (affineDim K) hP hpara ht
    ⟨o, hoK.1, ho0⟩ ⟨q, hqK.1, rfl⟩ rfl
  have hmove (y : E) (hy : y ∈ F) : y + w ∈ {x ∈ K | t x = b} :=
    hw.1 y (hFe ▸ hy)
  refine ⟨p + w, (hmove p hp).1, ?_, ?_⟩
  · intro h
    rw [hFe] at h
    exact hb.ne (h.2.symm.trans (hmove p hp).2)
  · rw [add_sub_cancel_left]
    exact Submodule.subset_span (show w ∈ fsSlides K F from
      fun y hy => (hmove y hy).1)

private lemma fs_slide_span_induction (n : ℕ) {K F : Set E}
    (hP : IsPolytope K) (hn : affineDim K = n) (h3 : IsThreeLevel K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsTwoFace K F) (hlines : ¬ VerticesOnTwoParallelLines F) :
    vectorSpan ℝ K ≤ vectorSpan ℝ F ⊔ Submodule.span ℝ (fsSlides K F) := by
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases he : F = K
    · subst F
      exact le_sup_left
    have hlt := fs_face_dim_lt hF.1 he
    have hdF := hF.2
    let P := vectorSpan ℝ F ⊔ Submodule.span ℝ (fsSlides K F)
    have hproper (G : Set E) (hG : IsExposedFace K G) (hFG : F ⊆ G)
        (hGK : G ≠ K) : vectorSpan ℝ G ≤ P := by
      have hdim := fs_face_dim_lt hG hGK
      have hFG' : IsTwoFace G F := by
        obtain ⟨φ, hφ, hFe⟩ := hF.1.2.2
        refine ⟨⟨hFG, hF.1.2.1, φ, fun x hx => hφ x (hG.1 hx), ?_⟩, hdF⟩
        apply Set.Subset.antisymm
        · intro x hx
          have hm := hFe ▸ hx
          exact ⟨hFG hx, (show x ∈ {z ∈ K | φ z = 0} from hm).2⟩
        · rintro x ⟨hx, hxφ⟩
          rw [hFe]
          exact ⟨hG.1 hx, hxφ⟩
      have hrec := ih (affineDim G) (by omega) (K := G)
        (IsExposedFace.isPolytope hP hG) rfl (IsExposedFace.isKLevel hP h3 hG)
        (fs_inherit_para hP hpara hG) hFG'
      have hsub : fsSlides G F ⊆ fsSlides K F :=
        fun v hv x hx => hG.1 (hv x hx)
      exact hrec.trans (sup_le_sup_left (Submodule.span_mono hsub) _)
    obtain ⟨p, hp⟩ := hF.1.2.1
    by_cases hdim : affineDim K = 3
    · obtain ⟨x, hx, hxF, hxS⟩ := fs_three_dim_slide hP hdim h3 hpara hF hlines hp
      exact fs_span_by_faces hP hF.1 P le_sup_left hp hx hxF
        ((le_sup_right : Submodule.span ℝ (fsSlides K F) ≤ P) hxS) hproper
    obtain ⟨G, hG, hFG, hne, hGK⟩ := fs_intermediate_face hP hF (by omega)
    obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp
      (show ¬ G ⊆ F from fun h => hne (Set.Subset.antisymm hFG h))
    have hxP := hproper G hG hFG hGK
      (sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ G hx) (subset_affineSpan ℝ G (hFG hp)))
    exact fs_span_by_faces hP hF.1 P le_sup_left hp (hG.1 hx) hxF hxP hproper

private lemma fs_polygon_proper {K F : Set E}
    (hP : IsPolytope K) (h3 : IsThreeLevel K)
    (hpara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    (hF : IsTwoFace K F) (hd : 2 < affineDim K)
    (hFP : IsPolytope F) (hF3 : IsThreeLevel F)
    (hnot : ¬ IsCentrallySymmetric F) (hlines : ¬ VerticesOnTwoParallelLines F)
    (hprism : ∀ G, IsExposedFace K G → ∀ t : E →ᵃ[ℝ] ℝ, ∀ a b : ℝ, a < b →
      (∀ v, IsVertex G v → t v = a ∨ t v = b) →
      (∃ v, IsVertex G v ∧ t v = a) → (∃ v, IsVertex G v ∧ t v = b) →
      ∃ w : E, {x ∈ G | t x = b} = (fun x => x + w) '' {x ∈ G | t x = a}) :
    ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
      IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F) := by
  exact fs_slide_product hP (by omega) h3 hF.1 hlines
    (fs_slide_span_induction (affineDim K) hP rfl h3 hpara hF hlines)

end Lemma42Prover

/-- **Lemma 4.2 (`\label{lem:p-polygon}`):** Under Theorem 1.8 hypotheses, every noncentrally
symmetric two-face `F` of `K` splits off as a Cartesian factor up to affine equivalence. -/
theorem lemma_4_2 {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hPara : ∀ G, IsTwoFace K G → VerticesOnTwoParallelLines G → IsParallelogram G)
    {F : Set E} (hF : IsTwoFace K F) (hNotSym : ¬ IsCentrallySymmetric F) :
    ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
      IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F) := by
  by_cases he : F = K
  · subst F
    exact fs_self_factor
  have hlt := fs_face_dim_lt hF.1 he
  have hdF := hF.2
  have hFP := IsExposedFace.isPolytope hPoly hF.1
  have hF3 : IsThreeLevel F := IsExposedFace.isKLevel hPoly h3 hF.1
  have hlines : ¬ VerticesOnTwoParallelLines F := by
    intro h
    exact hNotSym (fs_parallelotope_symmetric (hPara F hF h).2)
  refine fs_polygon_proper hPoly h3 hPara hF (by omega) hFP hF3 hNotSym hlines ?_
  intro G hG t a b hab ht ha hb
  exact lemma_4_1 (IsExposedFace.isPolytope hPoly hG) hG.2.1
    (IsExposedFace.isKLevel hPoly h3 hG) (fs_inherit_para hPoly hPara hG)
    t hab ht ha hb


/-- In a centrally symmetric set `G` whose linear image `π '' G` is a nondegenerate segment
`convexHull ℝ {p₁, p₂}`, the central symmetry `x ↦ 2 • c - x` swaps the fibers over `p₁` and `p₂`. -/
private lemma centrallySymmetric_segment_fiber_swap {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {G : Set E} (hSym : IsCentrallySymmetric G) (π : E →ₗ[ℝ] Q)
    {p₁ p₂ : Q} (hpne : p₁ ≠ p₂)
    (himg : π '' G = convexHull ℝ ({p₁, p₂} : Set Q)) :
    ∃ c : E, ∀ x : E,
      (x ∈ G ∧ π x = p₁) ↔ ((2 : ℝ) • c - x ∈ G ∧ π ((2 : ℝ) • c - x) = p₂) := by
  rcases hSym with ⟨c, hc⟩
  -- Every point y ∈ convexHull ℝ {p₁, p₂} has form (1 - t) • p₁ + t • p₂ with t ∈ [0, 1]
  have hseg_char : ∀ y : Q, y ∈ convexHull ℝ ({p₁, p₂} : Set Q) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, y = (1 - t) • p₁ + t • p₂ := fun y => by
    rw [convexHull_pair, segment_eq_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  have hsym_Q : ∀ y ∈ convexHull ℝ ({p₁, p₂} : Set Q),
      (2 : ℝ) • π c - y ∈ convexHull ℝ ({p₁, p₂} : Set Q) := fun y hy => by
    rw [← himg] at hy ⊢
    rcases hy with ⟨x, hxG, rfl⟩
    refine ⟨(2 : ℝ) • c - x, (hc x).mp hxG, ?_⟩
    rw [map_sub, map_smul]
  have hp1_mem : p₁ ∈ convexHull ℝ ({p₁, p₂} : Set Q) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hp2_mem : p₂ ∈ convexHull ℝ ({p₁, p₂} : Set Q) := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨t₁, ht₁, h1⟩ := (hseg_char _).mp (hsym_Q p₁ hp1_mem)
  obtain ⟨t₂, ht₂, h2⟩ := (hseg_char _).mp (hsym_Q p₂ hp2_mem)
  have hdiff : p₂ - p₁ = (t₁ - t₂) • (p₂ - p₁) := by
    have hsub := congrArg₂ (· - ·) h1 h2
    have hL : ((2 : ℝ) • π c - p₁) - ((2 : ℝ) • π c - p₂) = p₂ - p₁ := by abel
    have hR : ((1 - t₁) • p₁ + t₁ • p₂) - ((1 - t₂) • p₁ + t₂ • p₂) = (t₁ - t₂) • (p₂ - p₁) := by module
    rw [hL, hR] at hsub; exact hsub
  have ht_diff : t₁ - t₂ = 1 := by
    have h0 : (t₁ - t₂ - 1) • (p₂ - p₁) = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hdiff.symm
    have hne : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hpne.symm
    have := (smul_eq_zero.mp h0).resolve_right hne
    linarith
  have ht1 : t₁ = 1 := by linarith [ht₁.2, ht₂.1]
  have h2c : (2 : ℝ) • π c = p₁ + p₂ := by
    rw [ht1, sub_self, zero_smul, zero_add, one_smul] at h1
    have := congrArg (· + p₁) h1
    simpa [sub_add_cancel, add_comm] using this
  refine ⟨c, fun x => ?_⟩
  have hπ_sym : π ((2 : ℝ) • c - x) = p₁ + p₂ - π x := by
    rw [map_sub, map_smul, h2c]
  constructor
  · rintro ⟨hxG, hx1⟩
    exact ⟨(hc x).mp hxG, by rw [hπ_sym, hx1]; abel⟩
  · rintro ⟨hxG', hx2⟩
    refine ⟨(hc x).mpr hxG', ?_⟩
    rw [hπ_sym] at hx2
    have h1 := congrArg (fun q => p₁ + p₂ - q) hx2
    have hL : p₁ + p₂ - (p₁ + p₂ - π x) = π x := by abel
    have hR : p₁ + p₂ - p₂ = p₁ := by abel
    rw [hL, hR] at h1; exact h1

set_option maxHeartbeats 800000 in
/-- **Edge-translate fiber lemma (Shephard):** If every two-face of a polytope `K` is centrally
symmetric and `e = convexHull ℝ {u₀, v₀}` is an edge of `K` (`d₀ = v₀ - u₀ ≠ 0`), then in the
projection `π : E → E ⧸ ℝ d₀`, every vertex fiber of `P = π '' K` is a translate of `[0, d₀]`. -/
private lemma edge_fiber_translate_of_symm {K : Set E} (hPoly : IsPolytope K)
    (hSym : ∀ F, IsTwoFace K F → IsCentrallySymmetric F)
    {e : Set E} (he : IsEdge K e) {u₀ v₀ : E} (hu₀ : u₀ ∈ e) (hv₀ : v₀ ∈ e)
    (huv : u₀ ≠ v₀) (he_eq : e = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = u₀ + s • (v₀ - u₀)})
    [IsClosed (Submodule.span ℝ {v₀ - u₀} : Set E)] :
    ∀ p : E ⧸ Submodule.span ℝ {v₀ - u₀},
      IsVertex ((Submodule.span ℝ {v₀ - u₀}).mkQ '' K) p →
      ∃ a : E, {x ∈ K | (Submodule.span ℝ {v₀ - u₀}).mkQ x = p} =
        {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = a + s • (v₀ - u₀)} := by
  classical
  let d₀ : E := v₀ - u₀
  have hd₀_ne : d₀ ≠ 0 := sub_ne_zero.mpr huv.symm
  let L : Submodule ℝ E := Submodule.span ℝ {d₀}
  let Q := E ⧸ L
  let π : E →ₗ[ℝ] Q := L.mkQ
  let P : Set Q := π '' K
  obtain ⟨V, hV_eq, hK_eq⟩ := polytope_vertices_finset hPoly
  have hP_poly : IsPolytope P := ⟨V.image π, by
    change π '' K = _
    rw [hK_eq, Finset.coe_image, ← LinearMap.coe_toAffineMap, ← AffineMap.image_convexHull]⟩
  obtain ⟨VP, hVP_eq, hP_eq⟩ := polytope_vertices_finset hP_poly
  have hπ_d₀ : π d₀ = 0 := Submodule.Quotient.mk_eq_zero L |>.mpr (Submodule.subset_span rfl)
  have hπ_u0v0 : π v₀ = π u₀ := by
    have : π (v₀ - u₀) = 0 := hπ_d₀
    rw [map_sub] at this; exact sub_eq_zero.mp this
  let p₀ : Q := π u₀
  have hp₀_fiber : {x ∈ K | π x = p₀} = e := by
    rcases he with ⟨heK, heNe, ⟨φ, hφ_nn, hφ_zero⟩, _⟩
    have hφ_u0 : φ u₀ = 0 := (hφ_zero ▸ hu₀).2
    have hφ_v0 : φ v₀ = 0 := (hφ_zero ▸ hv₀).2
    have hφ_d0 : φ.linear d₀ = 0 := by
      have h1 := φ.linearMap_vsub v₀ u₀; simp only [vsub_eq_sub, hφ_v0, hφ_u0, sub_self] at h1; exact h1
    ext x; constructor
    · rintro ⟨hxK, hxπ⟩
      have hsub_L : x - u₀ ∈ L := by
        have : π (x - u₀) = 0 := by rw [map_sub, hxπ, sub_self]
        exact (Submodule.Quotient.mk_eq_zero L).mp this
      rcases Submodule.mem_span_singleton.mp hsub_L with ⟨s, hs⟩
      have hφx : φ x = 0 := by
        have h1 := φ.linearMap_vsub x u₀
        simp only [vsub_eq_sub, hφ_u0, sub_zero] at h1
        rw [← h1, ← hs, map_smul, hφ_d0, smul_zero]
      exact hφ_zero.symm ▸ ⟨hxK, hφx⟩
    · intro hxe
      refine ⟨heK hxe, ?_⟩
      rcases (he_eq ▸ hxe) with ⟨s, _, rfl⟩
      rw [map_add, map_smul, hπ_d₀, smul_zero, add_zero]
  have hp₀_vert : IsVertex P p₀ := by
    rcases he with ⟨heK, heNe, ⟨φ, hφ_nn, hφ_zero⟩, _⟩
    have hφ_u0 : φ u₀ = 0 := (hφ_zero ▸ hu₀).2
    have hφ_v0 : φ v₀ = 0 := (hφ_zero ▸ hv₀).2
    have hφ_d0 : φ.linear d₀ = 0 := by
      have h1 := φ.linearMap_vsub v₀ u₀; simp only [vsub_eq_sub, hφ_v0, hφ_u0, sub_self] at h1; exact h1
    have hker : L ≤ LinearMap.ker φ.linear := by
      rw [Submodule.span_le]; rintro _ rfl; exact LinearMap.mem_ker.mpr hφ_d0
    let φQ_lin : Q →ₗ[ℝ] ℝ := L.liftQ φ.linear hker
    let φQ : Q →ᵃ[ℝ] ℝ := φQ_lin.toAffineMap + AffineMap.const ℝ Q (φ 0)
    have hφQ_comp : ∀ x : E, φQ (π x) = φ x := fun x => by
      have h1 := φ.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at h1
      change φQ_lin (π x) + φ 0 = φ x
      have h2 : φQ_lin (π x) = φ.linear x := rfl
      rw [h2]; linarith
    refine ⟨⟨u₀, heK hu₀, rfl⟩, fun q₁ hq₁ q₂ hq₂ hseg => ?_⟩
    rcases hq₁ with ⟨x₁, hx₁, rfl⟩; rcases hq₂ with ⟨x₂, hx₂, rfl⟩
    rcases hseg with ⟨r, s, hr, hs, hrs, hEq⟩
    have h0 : r * φ x₁ + s * φ x₂ = 0 := by
      have h1 := congrArg φQ hEq
      rw [show r • π x₁ + s • π x₂ = π (r • x₁ + s • x₂) by rw [map_add, map_smul, map_smul]] at h1
      rw [hφQ_comp, hφQ_comp] at h1
      have hcm := affineMap_apply_centerMass φ Finset.univ ![r, s] ![x₁, x₂] (by rw [Fin.sum_univ_two]; exact hrs)
      rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [Fin.sum_univ_two]; exact hrs),
        Fin.sum_univ_two, Fin.sum_univ_two] at hcm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcm
      rw [← hcm, h1]; exact hφ_u0
    have h1_0 : φ x₁ = 0 := by nlinarith [hφ_nn x₁ hx₁, hφ_nn x₂ hx₂]
    have hx1e : x₁ ∈ e := hφ_zero.symm ▸ ⟨hx₁, h1_0⟩
    exact (hp₀_fiber.symm ▸ hx1e).2
  have hVP_ne : VP.Nonempty := ⟨p₀, Finset.mem_coe.mp (hVP_eq.symm ▸ hp₀_vert)⟩
  -- Apply simple_crossing_const on W_P = vectorSpan ℝ P to the boolean predicate `hasFiber`!
  let hasFiber : Q → Bool := fun p =>
    decide (∃ a : E, {x ∈ K | π x = p} = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = a + s • d₀})
  let WP : Submodule ℝ Q := vectorSpan ℝ P
  let pairsP : Finset (Q × Q) := (VP ×ˢ VP).filter fun pq => pq.1 ≠ pq.2
  let DP : Finset WP := pairsP.attach.image fun pq =>
    ⟨pq.1.1 - pq.1.2, vsub_mem_vectorSpan ℝ
      (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp pq.2).1).1))
      (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp pq.2).1).2))⟩
  have hDP_ne : ∀ v ∈ DP, v ≠ 0 := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨⟨⟨p, q⟩, hpq⟩, _, rfl⟩
    intro h0; exact (Finset.mem_filter.mp hpq).2 (sub_eq_zero.mp (congrArg Subtype.val h0))
  have hmem_DP : ∀ p (hp : p ∈ VP) q (hq : q ∈ VP), p ≠ q →
      (⟨p - q, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
        (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))⟩ : WP) ∈ DP := fun p hp q hq hpq =>
    Finset.mem_image.mpr ⟨⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  -- For any ξ : Dual ℝ WP, evaluate ξ (q - p₀) on q ∈ P!
  let evalP : Module.Dual ℝ WP → Q → ℝ := fun ξ q =>
    if h : q - p₀ ∈ WP then ξ ⟨q - p₀, h⟩ else 0
  have hevalP_mem : ∀ q ∈ VP, q - p₀ ∈ WP := fun q hq =>
    vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)) hp₀_vert.1
  have hevalP_diff : ∀ (ξ : Module.Dual ℝ WP) {p q : Q} (hp : p ∈ VP) (hq : q ∈ VP),
      evalP ξ p - evalP ξ q = ξ ⟨p - q, vsub_mem_vectorSpan ℝ
        (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
        (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))⟩ := fun ξ {p q} hp hq => by
    simp only [evalP, dif_pos (hevalP_mem p hp), dif_pos (hevalP_mem q hq), ← map_sub]
    congr 1; apply Subtype.ext; simp only [Submodule.coe_sub]; abel
  have huniq_P : ∀ ξ : Module.Dual ℝ WP, (∀ v ∈ DP, ξ v ≠ 0) →
      ∃! p ∈ VP, ∀ q ∈ VP, evalP ξ q ≤ evalP ξ p := fun ξ hgen => by
    obtain ⟨p, hp, hmax⟩ := VP.exists_max_image (evalP ξ) hVP_ne
    refine ⟨p, ⟨hp, hmax⟩, fun q ⟨hq, hmaxq⟩ => ?_⟩
    by_contra hne
    have heq : evalP ξ q = evalP ξ p := le_antisymm (hmax q hq) (hmaxq p hp)
    have h0 : ξ ⟨q - p, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))
        (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))⟩ = 0 := by
      rw [← hevalP_diff ξ hq hp, heq, sub_self]
    exact hgen _ (hmem_DP q hq p hp hne) h0
  let vP : Module.Dual ℝ WP → Q := fun ξ =>
    if h : ∀ v ∈ DP, ξ v ≠ 0 then Classical.choose (huniq_P ξ h) else p₀
  have hvP_spec : ∀ ξ (h : ∀ v ∈ DP, ξ v ≠ 0), vP ξ ∈ VP ∧ ∀ q ∈ VP, evalP ξ q ≤ evalP ξ (vP ξ) :=
    fun ξ h => by simp only [vP, dif_pos h]; exact (Classical.choose_spec (huniq_P ξ h)).1
  have hvP_eq : ∀ ξ (h : ∀ v ∈ DP, ξ v ≠ 0) p, p ∈ VP → (∀ q ∈ VP, evalP ξ q ≤ evalP ξ p) → vP ξ = p :=
    fun ξ h p hp hmax => by simp only [vP, dif_pos h]; exact ((Classical.choose_spec (huniq_P ξ h)).2 p ⟨hp, hmax⟩).symm
  let F : Module.Dual ℝ WP → Bool := fun ξ => hasFiber (vP ξ)
  have hF_const : ∀ ξ₁ ξ₂ : Module.Dual ℝ WP,
      (∀ v ∈ DP, ξ₁ v ≠ 0) → (∀ v ∈ DP, ξ₂ v ≠ 0) → F ξ₁ = F ξ₂ := by
    refine simple_crossing_const DP hDP_ne F ?_ ?_
    · intro ξ₁ ξ₂ hsign hξ₁
      have hξ₂ : ∀ v ∈ DP, ξ₂ v ≠ 0 := fun v hv h0 => by
        rcases lt_or_gt_of_ne (hξ₁ v hv) with hn | hp
        · have := (hsign v hv).2.mp hn; linarith
        · have := (hsign v hv).1.mp hp; linarith
      have hvEq : vP ξ₁ = vP ξ₂ := by
        refine (hvP_eq ξ₂ hξ₂ (vP ξ₁) (hvP_spec ξ₁ hξ₁).1 fun q hq => ?_).symm
        by_cases hqp : q = vP ξ₁
        · rw [hqp]
        · have h1 := (hvP_spec ξ₁ hξ₁).2 q hq
          have hne := hξ₁ _ (hmem_DP q hq (vP ξ₁) (hvP_spec ξ₁ hξ₁).1 hqp)
          have hlt1 : ξ₁ ⟨q - vP ξ₁, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))
              (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvP_spec ξ₁ hξ₁).1))⟩ < 0 := by
            rw [← hevalP_diff ξ₁ hq (hvP_spec ξ₁ hξ₁).1] at hne ⊢; exact lt_of_le_of_ne (sub_nonpos.mpr h1) hne
          have hlt2 := (hsign _ (hmem_DP q hq (vP ξ₁) (hvP_spec ξ₁ hξ₁).1 hqp)).2.mp hlt1
          rw [← hevalP_diff ξ₂ hq (hvP_spec ξ₁ hξ₁).1] at hlt2; linarith
      dsimp only [F]; rw [hvEq]
    · intro ξ₀ η v₀ hv₀D hξ₀v₀ hηv₀ hprop
      obtain ⟨q₀, hq₀, hmax₀⟩ := VP.exists_max_image (evalP ξ₀) hVP_ne
      let maxVal : ℝ := evalP ξ₀ q₀
      let MP : Finset Q := VP.filter fun q => evalP ξ₀ q = maxVal
      let Dnz := DP.filter fun v => ξ₀ v ≠ 0
      have hε₀_ex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (∀ v ∈ Dnz, (0 < ξ₀ v → 0 < (ξ₀ + ε • η) v ∧ 0 < (ξ₀ - ε • η) v) ∧
            (ξ₀ v < 0 → (ξ₀ + ε • η) v < 0 ∧ (ξ₀ - ε • η) v < 0)) := by
        by_cases hDe : Dnz = ∅
        · exact ⟨1, zero_lt_one, fun _ _ _ v hv => False.elim (by rw [hDe] at hv; exact Finset.notMem_empty _ hv)⟩
        · let bd : WP → ℝ := fun v => |ξ₀ v| / (2 * (|η v| + 1))
          have hne_bd : (Dnz.image bd).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hDe).image bd
          let ε₀ := (Dnz.image bd).min' hne_bd
          have hε₀_pos : 0 < ε₀ := by
            obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_bd)
            dsimp only [ε₀]; rw [← hvEq]; exact div_pos (abs_pos.mpr (Finset.mem_filter.mp hv).2) (by positivity)
          refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle v hv => ?_⟩
          have hle : ε ≤ bd v := le_trans hεle (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
          have hmul : ε * (|η v| + 1) ≤ |ξ₀ v| / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|η v| + 1))).mp hle; linarith
          have habs : |ε * η v| ≤ |ξ₀ v| / 2 := by rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg (η v)]
          have h1 := (abs_le.mp habs).1; have h2 := (abs_le.mp habs).2
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          constructor
          · intro hp; rw [abs_of_pos hp] at h1 h2; exact ⟨by linarith, by linarith⟩
          · intro hn; rw [abs_of_neg hn] at h1 h2; exact ⟨by linarith, by linarith⟩
      obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := hε₀_ex
      refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle => ?_⟩
      have hgen_pm : (∀ v ∈ DP, (ξ₀ + ε • η) v ≠ 0) ∧ (∀ v ∈ DP, (ξ₀ - ε • η) v ≠ 0) := by
        constructor <;> intro v hvD
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hDP_ne _ hvD (by simp [hc])
            simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_add]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hn | hp
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hn).1
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hp).1
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hDP_ne _ hvD (by simp [hc])
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_sub]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hn | hp
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hn).2
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hp).2
      let pPlus := vP (ξ₀ + ε • η)
      let pMinus := vP (ξ₀ - ε • η)
      have hpP_MP : pPlus ∈ MP ∧ ∀ q ∈ MP, evalP η q ≤ evalP η pPlus := by
        have hx := hvP_spec (ξ₀ + ε • η) hgen_pm.1
        have hxMP : pPlus ∈ MP := by
          refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmax₀ _ hx.1) ?_⟩
          by_contra hlt; push Not at hlt
          have hne : pPlus ≠ q₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          have hneg0 : ξ₀ ⟨pPlus - q₀, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx.1))
              (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq₀))⟩ < 0 := by
            rw [← hevalP_diff ξ₀ hx.1 hq₀]; linarith
          have hvN : ⟨pPlus - q₀, _⟩ ∈ Dnz := Finset.mem_filter.mpr ⟨hmem_DP _ hx.1 _ hq₀ hne, ne_of_lt hneg0⟩
          have hneg_p := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).1
          rw [← hevalP_diff (ξ₀ + ε • η) hx.1 hq₀] at hneg_p
          have := hx.2 q₀ hq₀; linarith
        refine ⟨hxMP, fun q hq => ?_⟩
        have h1 := hx.2 q (Finset.mem_filter.mp hq).1
        have h2 : evalP (ξ₀ + ε • η) q = evalP ξ₀ q + ε * evalP η q := by
          simp [evalP, dif_pos (hevalP_mem q (Finset.mem_filter.mp hq).1)]
        have h3 : evalP (ξ₀ + ε • η) pPlus = evalP ξ₀ pPlus + ε * evalP η pPlus := by
          simp [evalP, dif_pos (hevalP_mem pPlus hx.1)]
        rw [h2, h3, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hxMP).2] at h1
        nlinarith
      have hpM_MP : pMinus ∈ MP ∧ ∀ q ∈ MP, evalP η pMinus ≤ evalP η q := by
        have hx := hvP_spec (ξ₀ - ε • η) hgen_pm.2
        have hxMP : pMinus ∈ MP := by
          refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmax₀ _ hx.1) ?_⟩
          by_contra hlt; push Not at hlt
          have hne : pMinus ≠ q₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          have hneg0 : ξ₀ ⟨pMinus - q₀, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx.1))
              (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hq₀))⟩ < 0 := by
            rw [← hevalP_diff ξ₀ hx.1 hq₀]; linarith
          have hvN : ⟨pMinus - q₀, _⟩ ∈ Dnz := Finset.mem_filter.mpr ⟨hmem_DP _ hx.1 _ hq₀ hne, ne_of_lt hneg0⟩
          have hneg_m := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).2
          rw [← hevalP_diff (ξ₀ - ε • η) hx.1 hq₀] at hneg_m
          have := hx.2 q₀ hq₀; linarith
        refine ⟨hxMP, fun q hq => ?_⟩
        have h1 := hx.2 q (Finset.mem_filter.mp hq).1
        have h2 : evalP (ξ₀ - ε • η) q = evalP ξ₀ q - ε * evalP η q := by
          simp [evalP, dif_pos (hevalP_mem q (Finset.mem_filter.mp hq).1)]
        have h3 : evalP (ξ₀ - ε • η) pMinus = evalP ξ₀ pMinus - ε * evalP η pMinus := by
          simp [evalP, dif_pos (hevalP_mem pMinus hx.1)]
        rw [h2, h3, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hxMP).2] at h1
        nlinarith
      by_cases hpeq : pPlus = pMinus
      · dsimp only [F]; change hasFiber pPlus = hasFiber pMinus; rw [hpeq]
      · -- pPlus ≠ pMinus! If neither hasFiber, both are false; if either hasFiber, lift MP = conv {pMinus, pPlus} to a 2-face G!
        by_cases hneither : hasFiber pPlus = false ∧ hasFiber pMinus = false
        · dsimp only [F]; change hasFiber pPlus = hasFiber pMinus; rw [hneither.1, hneither.2]
        · -- Extend ξ₀ to an ambient affine functional ψ on Q and pull back to K!
          obtain ⟨ξQ, hξQ⟩ := ξ₀.exists_extend
          let ψQ : Q →ᵃ[ℝ] ℝ := AffineMap.const ℝ Q (maxVal + ξQ p₀) - ξQ.toAffineMap
          have hψQ_eq : ∀ q (hq : q ∈ P), ψQ q = maxVal - ξ₀ ⟨q - p₀, vsub_mem_vectorSpan ℝ hq hp₀_vert.1⟩ := fun q hq => by
            have h1 := LinearMap.congr_fun hξQ ⟨q - p₀, vsub_mem_vectorSpan ℝ hq hp₀_vert.1⟩
            simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_sub] at h1
            change (maxVal + ξQ p₀) - ξQ q = maxVal - ξ₀ ⟨q - p₀, vsub_mem_vectorSpan ℝ hq hp₀_vert.1⟩
            linarith
          have hψQ_nn : ∀ q ∈ P, 0 ≤ ψQ q := fun q hq => by
            rw [hP_eq, convexHull_eq] at hq
            rcases hq with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
            rw [affineMap_apply_centerMass ψQ s c u hc1]
            refine Finset.sum_nonneg fun i hi => mul_nonneg (hc0 i hi) ?_
            have huVP : u i ∈ VP := Finset.mem_coe.mp (huV i hi)
            have huP : u i ∈ P := hP_eq ▸ subset_convexHull ℝ _ (huV i hi)
            rw [hψQ_eq _ huP]
            have := hmax₀ (u i) huVP
            simp only [evalP, dif_pos (hevalP_mem _ huVP)] at this
            linarith
          let Mset : Set Q := {q ∈ P | ψQ q = 0}
          have hMset_hull : Mset = convexHull ℝ (MP : Set Q) := by
            have h := exposedFace_eq_convexHull_filter (S := VP) (φ := ψQ)
              (fun q hq => hψQ_nn q (hP_eq ▸ hq))
            rw [← hP_eq] at h
            refine h.trans (congrArg (convexHull ℝ) ?_)
            ext q; simp only [MP, Finset.coe_filter, Set.mem_setOf_eq]
            constructor
            · rintro ⟨hqV, h0⟩
              refine ⟨hqV, ?_⟩
              have hqP : q ∈ P := hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hqV)
              rw [hψQ_eq q hqP] at h0
              simp only [evalP, dif_pos (hevalP_mem q hqV)]; linarith
            · rintro ⟨hqV, heq⟩
              refine ⟨hqV, ?_⟩
              have hqP : q ∈ P := hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hqV)
              rw [hψQ_eq q hqP]
              simp only [evalP, dif_pos (hevalP_mem q hqV)] at heq; linarith
          -- Show Mset = convexHull ℝ {pMinus, pPlus}!
          have hMset_seg : Mset = convexHull ℝ ({pMinus, pPlus} : Set Q) := by
            rw [hMset_hull]
            apply Set.Subset.antisymm
            · refine convexHull_min (fun q hq => ?_) (convex_convexHull ℝ _)
              have hqMP : q ∈ MP := Finset.mem_coe.mp hq
              have hqVP : q ∈ VP := (Finset.mem_filter.mp hqMP).1
              have hpMVP : pMinus ∈ VP := (Finset.mem_filter.mp hpM_MP.1).1
              have hpPVP : pPlus ∈ VP := (Finset.mem_filter.mp hpP_MP.1).1
              -- Every difference in MP is a scalar multiple of v₀, so q lies on the segment [pMinus, pPlus]!
              have hcol : ∀ u ∈ MP, ∃ c : ℝ, u - pMinus = c • v₀.1 := fun u hu => by
                by_cases hueq : u = pMinus
                · exact ⟨0, by simp [hueq]⟩
                · have h0 : ξ₀ ⟨u - pMinus, vsub_mem_vectorSpan ℝ
                      (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1))
                      (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpMVP))⟩ = 0 := by
                    rw [← hevalP_diff ξ₀ (Finset.mem_filter.mp hu).1 hpMVP,
                      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hpM_MP.1).2, sub_self]
                  obtain ⟨c, hc⟩ := hprop _ (hmem_DP u (Finset.mem_filter.mp hu).1 pMinus hpMVP hueq) h0
                  exact ⟨c, congrArg Subtype.val hc⟩
              obtain ⟨cq, hcq⟩ := hcol q hqMP
              obtain ⟨cp, hcp⟩ := hcol pPlus hpP_MP.1
              have hcp_ne : cp ≠ 0 := fun h0 => hpeq (sub_eq_zero.mp (by rw [hcp, h0, zero_smul]))
              have hη_q : evalP η q - evalP η pMinus = cq * η v₀ := by
                rw [hevalP_diff η hqVP hpMVP]
                have hEq : (⟨q - pMinus, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hqVP))
                    (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpMVP))⟩ : WP) = cq • v₀ := Subtype.ext hcq
                rw [hEq, map_smul, smul_eq_mul]
              have hη_p : evalP η pPlus - evalP η pMinus = cp * η v₀ := by
                rw [hevalP_diff η hpPVP hpMVP]
                have hEq : (⟨pPlus - pMinus, vsub_mem_vectorSpan ℝ (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpPVP))
                    (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpMVP))⟩ : WP) = cp • v₀ := Subtype.ext hcp
                rw [hEq, map_smul, smul_eq_mul]
              have hlo : 0 ≤ evalP η q - evalP η pMinus := sub_nonneg.mpr (hpM_MP.2 q hqMP)
              have hhi : evalP η q - evalP η pMinus ≤ evalP η pPlus - evalP η pMinus := sub_le_sub_right (hpP_MP.2 q hqMP) _
              let t := cq / cp
              have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
                have hpos : 0 < cp * η v₀ := by
                  have hne0 : cp * η v₀ ≠ 0 := mul_ne_zero hcp_ne hηv₀
                  have hnn : 0 ≤ cp * η v₀ := by linarith [hpM_MP.2 pPlus hpP_MP.1]
                  exact lt_of_le_of_ne hnn hne0.symm
                rcases lt_or_gt_of_ne hηv₀ with hηn | hηp
                · have hcp_neg : cp < 0 := by nlinarith
                  have hcq_le : cq ≤ 0 := by nlinarith
                  have hcq_ge : cp ≤ cq := by nlinarith
                  exact ⟨div_nonneg_of_nonpos hcq_le (le_of_lt hcp_neg), (div_le_one_of_neg hcp_neg).mpr hcq_ge⟩
                · have hcp_pos : 0 < cp := by nlinarith
                  have hcq_nn : 0 ≤ cq := by nlinarith
                  have hcq_le : cq ≤ cp := by nlinarith
                  exact ⟨div_nonneg hcq_nn (le_of_lt hcp_pos), (div_le_one hcp_pos).mpr hcq_le⟩
              rw [convexHull_pair, segment_eq_image]
              refine ⟨t, ht01, ?_⟩
              have hq_eq : q = pMinus + t • (pPlus - pMinus) := by
                have : t • (pPlus - pMinus) = q - pMinus := by
                  rw [hcp, hcq, smul_smul, div_mul_cancel₀ _ hcp_ne]
                rw [this]; abel
              rw [hq_eq]; module
            · refine convexHull_min ?_ (convex_convexHull ℝ _)
              rintro q (rfl | rfl)
              · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpM_MP.1)
              · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hpP_MP.1)
          -- Pull ψQ back to K to expose G := {x ∈ K | ψQ (π x) = 0}!
          let ψK : E →ᵃ[ℝ] ℝ := ψQ.comp π.toAffineMap
          let G : Set E := {x ∈ K | ψK x = 0}
          have hG_img : π '' G = Mset := by
            ext q; constructor
            · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩; exact ⟨⟨x, hxK, rfl⟩, hx0⟩
            · rintro ⟨⟨x, hxK, rfl⟩, hq0⟩; exact ⟨x, ⟨hxK, hq0⟩, rfl⟩
          have hG_exp : IsExposedFace K G :=
            ⟨fun _ h => h.1, by
              obtain ⟨x, hxK, hxπ⟩ := (hpP_MP.1 |> fun h => hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp h).1))
              have hx0 : ψK x = 0 := by
                have hmem : pPlus ∈ Mset := hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpP_MP.1)
                simpa [ψK, hxπ] using hmem.2
              exact ⟨x, hxK, hx0⟩,
              ψK, fun x hxK => hψQ_nn (π x) ⟨x, hxK, rfl⟩, rfl⟩
          -- Since at least one of pPlus, pMinus has fiber a translate of [0, d₀], d₀ ∈ vectorSpan ℝ G!
          have hd₀_in_G : d₀ ∈ vectorSpan ℝ G := by
            have hor : hasFiber pPlus = true ∨ hasFiber pMinus = true := by
              cases h1 : hasFiber pPlus <;> cases h2 : hasFiber pMinus
              · exact False.elim (hneither ⟨h1, h2⟩)
              · exact Or.inr rfl
              · exact Or.inl rfl
              · exact Or.inl rfl
            have hof : ∀ p, p ∈ Mset → hasFiber p = true → d₀ ∈ vectorSpan ℝ G := fun p hpM hfb => by
              obtain ⟨a, ha⟩ := of_decide_eq_true hfb
              have ha0 : a ∈ K ∧ π a = p := by
                have : a ∈ {x ∈ K | π x = p} := ha.symm ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
                exact this
              have ha1 : a + d₀ ∈ K ∧ π (a + d₀) = p := by
                have : a + d₀ ∈ {x ∈ K | π x = p} := ha.symm ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
                exact this
              have h0G : a ∈ G := ⟨ha0.1, by change ψQ (π a) = 0; rw [ha0.2]; exact hpM.2⟩
              have h1G : a + d₀ ∈ G := ⟨ha1.1, by change ψQ (π (a + d₀)) = 0; rw [ha1.2]; exact hpM.2⟩
              simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h1G h0G
            rcases hor with h | h
            · exact hof pPlus (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl)) h
            · exact hof pMinus (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert _ _)) h
          -- Compute affineDim G = 2 by rank-nullity on π restricted to vectorSpan ℝ G!
          have hG_dim2 : affineDim G = 2 := by
            let fπ : vectorSpan ℝ G →ₗ[ℝ] Q := π.domRestrict (vectorSpan ℝ G)
            have hker_eq : LinearMap.ker fπ = Submodule.span ℝ {⟨d₀, hd₀_in_G⟩} := by
              ext ⟨v, hvG⟩
              simp only [LinearMap.mem_ker, fπ, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
              constructor
              · intro h0
                have hvL : v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp h0
                rcases Submodule.mem_span_singleton.mp hvL with ⟨c, rfl⟩
                exact ⟨c, rfl⟩
              · rintro ⟨c, hc⟩
                have hv : v = c • d₀ := congrArg Subtype.val hc.symm
                rw [hv, map_smul, hπ_d₀, smul_zero]
            have hker_dim : Module.finrank ℝ (LinearMap.ker fπ) = 1 := by
              rw [hker_eq]
              exact finrank_span_singleton fun h0 => hd₀_ne (congrArg Subtype.val h0)
            have hrange_eq : LinearMap.range fπ = Submodule.span ℝ {pPlus - pMinus} := by
              apply le_antisymm
              · rintro _ ⟨⟨v, hvG⟩, rfl⟩
                have hvM : π v ∈ vectorSpan ℝ Mset := by
                  rw [← hG_img]
                  rw [vectorSpan_def] at hvG
                  refine Submodule.span_induction ?_ (by simp)
                    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
                    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hvG
                  rintro _ ⟨x, hxG, y, hyG, rfl⟩
                  change π (x - y) ∈ vectorSpan ℝ (π '' G)
                  rw [map_sub]; exact vsub_mem_vectorSpan ℝ ⟨x, hxG, rfl⟩ ⟨y, hyG, rfl⟩
                rw [hMset_seg, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
                  vectorSpan_pair] at hvM
                have hsym_span : Submodule.span ℝ ({pMinus - pPlus} : Set Q) = Submodule.span ℝ {pPlus - pMinus} := by
                  ext q; simp only [Submodule.mem_span_singleton]; constructor
                  · rintro ⟨c, rfl⟩; exact ⟨-c, by module⟩
                  · rintro ⟨c, rfl⟩; exact ⟨-c, by module⟩
                rw [vsub_eq_sub, hsym_span] at hvM; exact hvM
              · rw [Submodule.span_le]; rintro _ rfl
                have hxP_ex : pPlus ∈ π '' G := hG_img.symm ▸ (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl))
                have hxM_ex : pMinus ∈ π '' G := hG_img.symm ▸ (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert _ _))
                rcases hxP_ex with ⟨xP, hxP, hπP⟩; rcases hxM_ex with ⟨xM, hxM, hπM⟩
                exact ⟨⟨xP - xM, vsub_mem_vectorSpan ℝ hxP hxM⟩, by change π (xP - xM) = pPlus - pMinus; rw [map_sub, hπP, hπM]⟩
            have hrange_dim : Module.finrank ℝ (LinearMap.range fπ) = 1 := by
              rw [hrange_eq]
              exact finrank_span_singleton (sub_ne_zero.mpr hpeq)
            have hrn := LinearMap.finrank_range_add_finrank_ker fπ
            rw [hrange_dim, hker_dim] at hrn
            dsimp only [affineDim]; omega
          have hG_sym : IsCentrallySymmetric G := hSym G ⟨hG_exp, hG_dim2⟩
          obtain ⟨c, hc_swap⟩ := centrallySymmetric_segment_fiber_swap hG_sym π (Ne.symm hpeq) (hG_img.trans hMset_seg)
          -- Note {x ∈ K | π x = pMinus} = {x ∈ G | π x = pMinus} and same for pPlus!
          have hfib_G : ∀ p, p ∈ Mset → {x ∈ K | π x = p} = {x ∈ G | π x = p} := fun p hpM => by
            ext x; simp only [G, Set.mem_setOf_eq, ψK, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
            constructor
            · rintro ⟨hxK, rfl⟩; exact ⟨⟨hxK, hpM.2⟩, rfl⟩
            · rintro ⟨⟨hxK, _⟩, rfl⟩; exact ⟨hxK, rfl⟩
          have hiff : (∃ a : E, {x ∈ K | π x = pMinus} = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = a + s • d₀}) ↔
              (∃ a : E, {x ∈ K | π x = pPlus} = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = a + s • d₀}) := by
            rw [hfib_G pMinus (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert _ _)),
              hfib_G pPlus (hMset_seg.symm ▸ subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl))]
            constructor
            · rintro ⟨a, ha⟩
              refine ⟨(2 : ℝ) • c - a - d₀, ?_⟩
              ext x; simp only [Set.mem_setOf_eq]
              have h1 := (hc_swap ((2 : ℝ) • c - x)).symm
              have hinv : (2 : ℝ) • c - ((2 : ℝ) • c - x) = x := by abel
              rw [hinv] at h1
              rw [h1, show ((2 : ℝ) • c - x ∈ G ∧ π ((2 : ℝ) • c - x) = pMinus) ↔
                  (2 : ℝ) • c - x ∈ {y ∈ G | π y = pMinus} from Iff.rfl, ha]
              constructor
              · rintro ⟨s, hs, hEq⟩
                refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
                have := congrArg (fun z => (2 : ℝ) • c - z) hEq
                rw [hinv] at this; rw [this]; module
              · rintro ⟨s, hs, rfl⟩
                refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩; module
            · rintro ⟨a, ha⟩
              refine ⟨(2 : ℝ) • c - a - d₀, ?_⟩
              ext x; simp only [Set.mem_setOf_eq]
              rw [hc_swap x, show ((2 : ℝ) • c - x ∈ G ∧ π ((2 : ℝ) • c - x) = pPlus) ↔
                  (2 : ℝ) • c - x ∈ {y ∈ G | π y = pPlus} from Iff.rfl, ha]
              constructor
              · rintro ⟨s, hs, hEq⟩
                refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
                have hinv : (2 : ℝ) • c - ((2 : ℝ) • c - x) = x := by abel
                have := congrArg (fun z => (2 : ℝ) • c - z) hEq
                rw [hinv] at this; rw [this]; module
              · rintro ⟨s, hs, rfl⟩
                refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩; module
          dsimp only [F, hasFiber]
          change decide _ = decide _
          exact decide_eq_decide.mpr hiff.symm
  -- Finally, every vertex p of P is generically exposed; compare against p₀ (which has fiber e = [u₀, u₀ + d₀])!
  let Bw := Module.finBasis ℝ WP
  let dW := Module.finrank ℝ WP
  let eDual : Module.Dual ℝ WP ≃ₗ[ℝ] (Fin dW → ℝ) := Bw.dualBasis.equivFun
  let HD : Finset (Submodule ℝ (Fin dW → ℝ)) :=
    DP.image fun v => LinearMap.ker ((LinearMap.applyₗ (R := ℝ) v).comp eDual.symm.toLinearMap)
  have hHD_ne : ∀ M ∈ HD, M ≠ ⊤ := fun M hM => by
    rcases Finset.mem_image.mp hM with ⟨v, hv, rfl⟩
    intro htop
    obtain ⟨ξ, hξ⟩ := exists_dual_ne_zero_fs (hDP_ne v hv)
    have hmem : eDual ξ ∈ LinearMap.ker _ := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      eDual.symm_apply_apply, LinearMap.applyₗ_apply_apply] at hmem
    exact hξ hmem
  have hex_gen_for : ∀ p : Q, IsVertex P p → ∃ ξ : Module.Dual ℝ WP,
      (∀ v ∈ DP, ξ v ≠ 0) ∧ vP ξ = p := fun p hp => by
    have hpVP : p ∈ VP := Finset.mem_coe.mp (hVP_eq.symm ▸ hp)
    obtain ⟨ℓ, hℓ⟩ := exists_strict_linear_of_vertex hP_poly hp
    let ξ_init : Module.Dual ℝ WP := ℓ.comp WP.subtype
    let U : Set (Fin dW → ℝ) :=
      ⋂ q ∈ VP.erase p, {c | 0 < evalP (eDual.symm c) p - evalP (eDual.symm c) q}
    have hU_open : IsOpen U := isOpen_biInter_finset fun q hq => by
      have hqVP : q ∈ VP := Finset.mem_of_mem_erase hq
      have hEq : {c : Fin dW → ℝ | 0 < evalP (eDual.symm c) p - evalP (eDual.symm c) q} =
          (fun c : Fin dW → ℝ => eDual.symm c ⟨p - q, vsub_mem_vectorSpan ℝ
            (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hpVP))
            (hP_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hqVP))⟩) ⁻¹' Set.Ioi 0 := by
        ext c; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, hevalP_diff _ hpVP hqVP]
      rw [hEq]
      exact isOpen_Ioi.preimage ((LinearMap.applyₗ (R := ℝ) _).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
    have hU_ne : U.Nonempty := ⟨eDual ξ_init, Set.mem_iInter₂.mpr fun q hq => by
      have hqVP : q ∈ VP := Finset.mem_of_mem_erase hq
      change 0 < evalP (eDual.symm (eDual ξ_init)) p - evalP (eDual.symm (eDual ξ_init)) q
      rw [eDual.symm_apply_apply, hevalP_diff ξ_init hpVP hqVP]
      have := hℓ q (show q ∈ {v | IsVertex P v} from hVP_eq ▸ Finset.mem_coe.mpr hqVP) (Finset.ne_of_mem_erase hq)
      simpa [ξ_init, map_sub] using sub_pos.mpr this⟩
    obtain ⟨c, hcU, hcH⟩ := exists_mem_open_avoid_subspaces hU_open hU_ne HD hHD_ne
    let ξ := eDual.symm c
    have hξ_gen : ∀ v ∈ DP, ξ v ≠ 0 := fun v hv h0 =>
      hcH _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (LinearMap.mem_ker.mpr h0)
    refine ⟨ξ, hξ_gen, hvP_eq ξ hξ_gen p hpVP fun q hq => ?_⟩
    by_cases hqp : q = p
    · rw [hqp]
    · have hpos : 0 < evalP ξ p - evalP ξ q := Set.mem_iInter₂.mp hcU q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
      linarith
  intro p hp
  obtain ⟨ξ₁, hξ₁_gen, hξ₁_eq⟩ := hex_gen_for p₀ hp₀_vert
  obtain ⟨ξ₂, hξ₂_gen, hξ₂_eq⟩ := hex_gen_for p hp
  have hF1 : F ξ₁ = true := by
    dsimp only [F, hasFiber]; rw [hξ₁_eq]
    exact decide_eq_true ⟨u₀, hp₀_fiber.trans he_eq⟩
  have hF2 : F ξ₂ = true := (hF_const ξ₁ ξ₂ hξ₁_gen hξ₂_gen).symm.trans hF1
  dsimp only [F, hasFiber] at hF2
  rw [hξ₂_eq] at hF2
  exact of_decide_eq_true hF2

open scoped Classical in
/-- A zonotope sum `{∑ i, t i • g i | t ∈ [0, 1]^n}` equals the convex hull of its `{0, 1}^n` sums. -/
private lemma zonotope_eq_convexHull_bool {n : ℕ} (g : Fin n → E) :
    {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, t i • g i} =
      convexHull ℝ ((Finset.univ.image fun b : Fin n → Bool =>
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) • g i : Finset E) : Set E) := by
  classical
  let φ : (Fin n → ℝ) →ₗ[ℝ] E :=
    { toFun := fun t => ∑ i : Fin n, t i • g i
      map_add' := fun t₁ t₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c t => by simp [Finset.smul_sum, smul_smul] }
  have hL : {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, t i • g i} =
      φ '' unitCube n := by
    ext x; simp [φ, unitCube, eq_comm]
  have hcube : unitCube n = convexHull ℝ ((Finset.univ.image (cornerVec (d := n)) : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    apply Set.Subset.antisymm
    · intro t ht
      -- Explicit multilinear product weights w(b) = ∏ i, (if b i then t i else 1 - t i)!
      let w : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, if b i then t i else 1 - t i
      have hw_nn : ∀ b, 0 ≤ w b := fun b =>
        Finset.prod_nonneg fun i _ => by cases b i <;> simp [(ht i).1, sub_nonneg.mpr (ht i).2]
      have hw_sum : ∑ b : Fin n → Bool, w b = 1 := by
        have h := (Fintype.prod_sum fun (i : Fin n) (x : Bool) => if x then t i else 1 - t i).symm
        calc ∑ b : Fin n → Bool, w b
            = ∏ i : Fin n, ∑ x : Bool, (if x then t i else 1 - t i) := h
          _ = ∏ _i : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun i _ => by simp
          _ = 1 := Finset.prod_const_one
      have hw_coord : ∀ j : Fin n, ∑ b : Fin n → Bool, w b * cornerVec b j = t j := fun j => by
        let f : (i : Fin n) → Bool → ℝ := fun i x =>
          if i = j then (if x then t j else 0) else (if x then t i else 1 - t i)
        have hterm : ∀ b : Fin n → Bool, w b * cornerVec b j = ∏ i : Fin n, f i (b i) := fun b => by
          dsimp only [w]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          have hrest : ∏ i ∈ Finset.univ.erase j, (if b i = true then t i else 1 - t i) =
              ∏ i ∈ Finset.univ.erase j, f i (b i) :=
            Finset.prod_congr rfl fun i hi => by simp [f, Finset.ne_of_mem_erase hi]
          rw [hrest, mul_right_comm]
          congr 1; cases hbj : b j <;> simp [hbj, f, cornerVec]
        simp_rw [hterm]
        rw [← Fintype.prod_sum f]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, ∑ x : Bool, f i x = 1 :=
          Finset.prod_eq_one fun i hi => by simp [f, Finset.ne_of_mem_erase hi]
        rw [hrest, mul_one]; simp [f]
      rw [convexHull_eq]
      refine ⟨Fin n → Bool, Finset.univ, w, cornerVec, fun b _ => hw_nn b, hw_sum,
        fun b _ => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩), ?_⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hw_coord j
    · refine convexHull_min ?_ (isConvexBody_unitCube n).1
      rintro _ h; rcases Finset.mem_image.mp (Finset.mem_coe.mp h) with ⟨b, _, rfl⟩
      exact cornerVec_mem_unitCube b
  rw [hL, hcube, ← LinearMap.coe_toAffineMap, AffineMap.image_convexHull]
  congr 1; ext x; simp [φ, cornerVec]

/-- **Lemma 4.3, part 1 (`\label{lem:blocks}`):** Every positive-dimensional polytope whose
two-faces are all centrally symmetric is a zonotope (Shephard's characterization). -/
theorem lemma_4_3_zonotope {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hSym : ∀ F, IsTwoFace K F → IsCentrallySymmetric F) :
    IsZonotope K := by
  classical
  obtain ⟨V, hV_eq, hK_eq⟩ := polytope_vertices_finset hPoly
  have hKne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, affineDim, vectorSpan_empty, finrank_bot] at hd; omega
  have hV_ne : V.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, convexHull_empty] at hK_eq
    exact Set.not_nonempty_empty (hK_eq ▸ hKne)
  obtain ⟨v₀_base, hv₀_base⟩ := hV_ne
  -- Collect all edge direction vectors v - u (u, v ∈ V, IsEdgeNeighbor K u v) and extract a maximal
  -- pairwise non-proportional finset `Evecs`!
  let edgePairs : Finset (E × E) := (V ×ˢ V).filter fun p => IsEdgeNeighbor K p.1 p.2
  let allEdgeVecs : Finset E := edgePairs.image fun p => p.2 - p.1
  have hex_rep : ∀ S : Finset E, (∀ v ∈ S, v ≠ 0) →
      ∃ R ⊆ S, (∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ ∃ c : ℝ, v = c • u) ∧
        ∀ v ∈ S, ∃ u ∈ R, ∃ c : ℝ, v = c • u := by
    intro S hSne
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s ha ih =>
      obtain ⟨R, hRs, hR_np, hR_cov⟩ := ih fun v hv => hSne v (Finset.mem_insert_of_mem hv)
      by_cases hcov : ∃ u ∈ R, ∃ c : ℝ, a = c • u
      · refine ⟨R, hRs.trans (Finset.subset_insert _ _), hR_np, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hcov
        · exact hR_cov v hvs
      · refine ⟨insert a R, Finset.insert_subset_insert a hRs, ?_, fun v hv => ?_⟩
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huR <;> rcases Finset.mem_insert.mp hv with hveq | hvR
          · exact absurd hveq.symm huv
          · rintro ⟨c, hvc⟩
            have hc_ne : c ≠ 0 := fun h0 => hSne v (Finset.mem_insert_of_mem (hRs hvR)) (by simp [hvc, h0])
            exact hcov ⟨v, hvR, c⁻¹, by rw [hvc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
          · rintro ⟨c, hc⟩; rw [hveq] at hc; exact hcov ⟨u, huR, c, hc⟩
          · exact hR_np u huR v hvR huv
        · rcases Finset.mem_insert.mp hv with hveq | hvs
          · rw [hveq]; exact ⟨a, Finset.mem_insert_self a R, 1, by simp⟩
          · obtain ⟨u, huR, c, hc⟩ := hR_cov v hvs
            exact ⟨u, Finset.mem_insert_of_mem huR, c, hc⟩
  have hall_ne : ∀ v ∈ allEdgeVecs, v ≠ 0 := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨⟨x, y⟩, hp, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2.2.2.1.symm
  obtain ⟨Evecs, hEvecs_sub, hEvecs_np, hEvecs_cov⟩ := hex_rep allEdgeVecs hall_ne
  let n : ℕ := Evecs.card
  let eEvecs : Fin n ≃ Evecs := (Fintype.equivFinOfCardEq (Fintype.card_coe Evecs)).symm
  let g : Fin n → E := fun i => (eEvecs i).1
  have hg_mem : ∀ i : Fin n, g i ∈ allEdgeVecs := fun i => hEvecs_sub (eEvecs i).2
  have hg_ne : ∀ i : Fin n, g i ≠ 0 := fun i => hall_ne _ (hg_mem i)
  have hg_np : ∀ i j : Fin n, i ≠ j → ¬ ∃ c : ℝ, g j = c • g i := fun i j hij =>
    hEvecs_np (g i) (eEvecs i).2 (g j) (eEvecs j).2 fun h => hij (eEvecs.injective (Subtype.ext h))
  -- Every g i realizes an actual edge [u_i, u_i + g i] of K, so edge_fiber_translate_of_symm applies to g i!
  have hg_edge_fiber : ∀ i : Fin n,
      letI : IsClosed (Submodule.span ℝ {g i} : Set E) := Submodule.isClosed_of_finiteDimensional _
      let πi := (Submodule.span ℝ {g i}).mkQ
      ∀ p, IsVertex (πi '' K) p →
        ∃ a : E, {x ∈ K | πi x = p} = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = a + s • g i} := by
    intro i
    rcases Finset.mem_image.mp (hg_mem i) with ⟨⟨u, v⟩, hp, hEq⟩
    have hnb : IsEdgeNeighbor K u v := (Finset.mem_filter.mp hp).2
    rcases hnb with ⟨huV, hvV, huv, e, he, hue, hve⟩
    have he_seg : e = {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = u + s • (v - u)} := by
      have he_poly := IsExposedFace.isPolytope hPoly ⟨he.1, he.2.1, he.2.2.1⟩
      have hu_ev : IsVertex e u := isVertex_of_subset_of_isVertex he.1 hue huV
      have hv_ev : IsVertex e v := isVertex_of_subset_of_isVertex he.1 hve hvV
      have hvec_e : vectorSpan ℝ e = Submodule.span ℝ {v - u} := by
        have hle : Submodule.span ℝ {v - u} ≤ vectorSpan ℝ e := by
          rw [Submodule.span_le]; rintro _ rfl; exact vsub_mem_vectorSpan ℝ hve hue
        have hdim1 : Module.finrank ℝ (Submodule.span ℝ {v - u}) = 1 :=
          finrank_span_singleton (sub_ne_zero.mpr huv.symm)
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1]; exact he.2.2.2.symm)).symm
      have he_sub_seg : e ⊆ {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, x = u + s • (v - u)} := fun x hxe => by
        have hmem : x - u ∈ Submodule.span ℝ {v - u} := hvec_e ▸ vsub_mem_vectorSpan ℝ hxe hue
        rcases Submodule.mem_span_singleton.mp hmem with ⟨s, hs⟩
        have hx_eq : x = u + s • (v - u) := by rw [hs]; abel
        refine ⟨s, ⟨?_, ?_⟩, hx_eq⟩
        · by_contra hlt; push Not at hlt
          have hne : (1 : ℝ) - s ≠ 0 := by linarith
          have hu_seg : u ∈ openSegment ℝ x v := by
            refine ⟨1 / (1 - s), (-s) / (1 - s), div_pos zero_lt_one (by linarith),
              div_pos (by linarith) (by linarith), by field_simp [hne]; ring, ?_⟩
            rw [hx_eq]
            have h1 : (1 / (1 - s)) • (u + s • (v - u)) + (-s / (1 - s)) • v =
                (1 / (1 - s) - s / (1 - s)) • u + (s / (1 - s) + -s / (1 - s)) • v := by module
            rw [h1, show (1 : ℝ) / (1 - s) - s / (1 - s) = 1 by field_simp [hne],
              show s / (1 - s) + -s / (1 - s) = 0 by ring, one_smul, zero_smul, add_zero]
          have hxeq : x = u := hu_ev.2 hxe hve hu_seg
          rw [hxeq] at hs; exact huv (sub_eq_zero.mp ((smul_eq_zero.mp (hs.trans (sub_self u))).resolve_left (ne_of_lt hlt))).symm
        · by_contra hgt; push Not at hgt
          have hne : s ≠ 0 := by linarith
          have hv_seg : v ∈ openSegment ℝ u x := by
            refine ⟨(s - 1) / s, 1 / s, div_pos (by linarith) (by linarith),
              div_pos zero_lt_one (by linarith), by field_simp [hne]; ring, ?_⟩
            rw [hx_eq]
            have h1 : ((s - 1) / s) • u + (1 / s) • (u + s • (v - u)) =
                ((s - 1) / s + 1 / s - 1) • u + 1 • v := by
              rw [smul_add, smul_smul, show (1 / s) * s = 1 by field_simp [hne], one_smul]; module
            rw [h1, show (s - 1) / s + 1 / s - 1 = 0 by field_simp [hne]; ring, zero_smul, one_smul, zero_add]
          exact huv (hv_ev.2 hue hxe hv_seg)
      apply Set.Subset.antisymm he_sub_seg
      rintro _ ⟨s, hs, rfl⟩
      have hconv := (he_poly.convex) hue hve (sub_nonneg.mpr hs.2) hs.1 (by ring)
      convert hconv using 1; module
    haveI : IsClosed (Submodule.span ℝ {v - u} : Set E) := Submodule.isClosed_of_finiteDimensional _
    have hmain := edge_fiber_translate_of_symm hPoly hSym he hue hve huv he_seg
    rw [← hEq]; exact hmain
  -- Define the zonotope Z = {∑ i, t i • g i | t ∈ [0, 1]^n} and its {0,1}-sums VZ!
  let Z : Set E := {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, t i • g i}
  let VZ : Finset E := Finset.univ.image fun b : Fin n → Bool =>
    ∑ i : Fin n, (if b i then (1 : ℝ) else 0) • g i
  have hZ_hull : Z = convexHull ℝ (VZ : Set E) := zonotope_eq_convexHull_bool g
  have hZ_poly : IsPolytope Z := ⟨VZ, hZ_hull⟩
  -- Every g i ∈ W := vectorSpan ℝ K, so every difference of VZ lies in W too!
  let W : Submodule ℝ E := vectorSpan ℝ K
  have hg_W : ∀ i : Fin n, g i ∈ W := fun i => by
    rcases Finset.mem_image.mp (hg_mem i) with ⟨⟨u, v⟩, hp, hEq⟩
    rw [← hEq]
    have hnb := (Finset.mem_filter.mp hp).2
    exact vsub_mem_vectorSpan ℝ hnb.2.1.1 hnb.1.1
  have hVZ_W : ∀ z ∈ VZ, z ∈ W := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg_W i)
  -- Build finite set D ⊆ W of all nonzero vertex differences of K and of Z!
  let pairsK : Finset (E × E) := (V ×ˢ V).filter fun p => p.1 ≠ p.2
  let pairsZ : Finset (E × E) := (VZ ×ˢ VZ).filter fun p => p.1 ≠ p.2
  let DK : Finset W := pairsK.attach.image fun p =>
    ⟨p.1.1 - p.1.2, vsub_mem_vectorSpan ℝ
      (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1))
      (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2))⟩
  let DZ : Finset W := pairsZ.attach.image fun p =>
    ⟨p.1.1 - p.1.2, Submodule.sub_mem _
      (hVZ_W _ (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1)
      (hVZ_W _ (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2)⟩
  let D : Finset W := DK ∪ DZ
  have hD_ne : ∀ v ∈ D, v ≠ 0 := fun v hv => by
    rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_image.mp h with ⟨⟨⟨x, y⟩, hp⟩, _, rfl⟩
      intro h0; exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp (congrArg Subtype.val h0))
    · rcases Finset.mem_image.mp h with ⟨⟨⟨x, y⟩, hp⟩, _, rfl⟩
      intro h0; exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp (congrArg Subtype.val h0))
  have hmem_DK : ∀ u (hu : u ∈ V) v (hv : v ∈ V), u ≠ v →
      (⟨u - v, vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hu))
        (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))⟩ : W) ∈ D := fun u hu v hv huv =>
    Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have hmem_DZ : ∀ u (hu : u ∈ VZ) v (hv : v ∈ VZ), u ≠ v →
      (⟨u - v, Submodule.sub_mem _ (hVZ_W u hu) (hVZ_W v hv)⟩ : W) ∈ D := fun u hu v hv huv =>
    Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have hg_in_D : ∀ i : Fin n, (⟨g i, hg_W i⟩ : W) ∈ D := fun i => by
    rcases Finset.mem_image.mp (hg_mem i) with ⟨⟨u, v⟩, hp, hEq⟩
    have huV := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hvV := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hvu : v ≠ u := (Finset.mem_filter.mp hp).2.2.2.1.symm
    have hm := hmem_DK v hvV u huV hvu
    convert hm using 1; exact Subtype.ext hEq.symm
  -- Evaluation of ξ : Dual ℝ W on K (relative to v₀_base) and on Z (directly in W)!
  let evalK : Module.Dual ℝ W → E → ℝ := fun ξ x =>
    if h : x - v₀_base ∈ W then ξ ⟨x - v₀_base, h⟩ else 0
  have hevalK_mem : ∀ x ∈ V, x - v₀_base ∈ W := fun x hx =>
    vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
      (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀_base))
  have hevalK_diff : ∀ (ξ : Module.Dual ℝ W) {x y : E} (hx : x ∈ V) (hy : y ∈ V),
      evalK ξ x - evalK ξ y = ξ ⟨x - y, vsub_mem_vectorSpan ℝ
        (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
        (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))⟩ := fun ξ {x y} hx hy => by
    simp only [evalK, dif_pos (hevalK_mem x hx), dif_pos (hevalK_mem y hy), ← map_sub]
    congr 1; apply Subtype.ext; simp only [Submodule.coe_sub]; abel
  have huniq_K : ∀ ξ : Module.Dual ℝ W, (∀ v ∈ D, ξ v ≠ 0) →
      ∃! x ∈ V, ∀ y ∈ V, evalK ξ y ≤ evalK ξ x := fun ξ hgen => by
    obtain ⟨x, hx, hmax⟩ := V.exists_max_image (evalK ξ) ⟨v₀_base, hv₀_base⟩
    refine ⟨x, ⟨hx, hmax⟩, fun y ⟨hy, hmaxy⟩ => ?_⟩
    by_contra hne
    have heq : evalK ξ y = evalK ξ x := le_antisymm (hmax y hy) (hmaxy x hx)
    have h0 : ξ ⟨y - x, vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
        (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))⟩ = 0 := by
      rw [← hevalK_diff ξ hy hx, heq, sub_self]
    exact hgen _ (hmem_DK y hy x hx hne) h0
  let vK : Module.Dual ℝ W → E := fun ξ =>
    if h : ∀ v ∈ D, ξ v ≠ 0 then Classical.choose (huniq_K ξ h) else v₀_base
  have hvK_spec : ∀ ξ (h : ∀ v ∈ D, ξ v ≠ 0), vK ξ ∈ V ∧ ∀ y ∈ V, evalK ξ y ≤ evalK ξ (vK ξ) :=
    fun ξ h => by simp only [vK, dif_pos h]; exact (Classical.choose_spec (huniq_K ξ h)).1
  have hvK_eq : ∀ ξ (h : ∀ v ∈ D, ξ v ≠ 0) x, x ∈ V → (∀ y ∈ V, evalK ξ y ≤ evalK ξ x) → vK ξ = x :=
    fun ξ h x hx hmax => by simp only [vK, dif_pos h]; exact ((Classical.choose_spec (huniq_K ξ h)).2 x ⟨hx, hmax⟩).symm
  let vZ : Module.Dual ℝ W → E := fun ξ =>
    ∑ i : Fin n, (if 0 < ξ ⟨g i, hg_W i⟩ then (1 : ℝ) else 0) • g i
  have hvZ_mem : ∀ ξ : Module.Dual ℝ W, vZ ξ ∈ VZ := fun ξ =>
    Finset.mem_image.mpr ⟨fun i => decide (0 < ξ ⟨g i, hg_W i⟩), Finset.mem_univ _, by
      refine Finset.sum_congr rfl fun i _ => by by_cases h : 0 < ξ ⟨g i, hg_W i⟩ <;> simp [h]⟩
  have hvZ_max : ∀ ξ : Module.Dual ℝ W, ∀ z (hz : z ∈ VZ), ξ ⟨z, hVZ_W z hz⟩ ≤ ξ ⟨vZ ξ, hVZ_W _ (hvZ_mem ξ)⟩ := by
    intro ξ z hz
    rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
    have h1 : (⟨∑ i : Fin n, (if b i then (1 : ℝ) else 0) • g i, hVZ_W _ hz⟩ : W) =
        ∑ i : Fin n, (if b i then (1 : ℝ) else 0) • (⟨g i, hg_W i⟩ : W) := by
      apply Subtype.ext; change _ = W.subtype _; rw [map_sum]; rfl
    have h2 : (⟨vZ ξ, hVZ_W _ (hvZ_mem ξ)⟩ : W) =
        ∑ i : Fin n, (if 0 < ξ ⟨g i, hg_W i⟩ then (1 : ℝ) else 0) • (⟨g i, hg_W i⟩ : W) := by
      apply Subtype.ext; change _ = W.subtype _; rw [map_sum]; rfl
    rw [h1, h2, map_sum, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [map_smul, smul_eq_mul]
    by_cases hpos : 0 < ξ ⟨g i, hg_W i⟩ <;> cases b i <;> simp [hpos] <;> linarith
  -- Apply simple_crossing_const to F ξ = vK ξ - vZ ξ!
  let F : Module.Dual ℝ W → E := fun ξ => vK ξ - vZ ξ
  have hF_const : ∀ ξ₁ ξ₂ : Module.Dual ℝ W,
      (∀ v ∈ D, ξ₁ v ≠ 0) → (∀ v ∈ D, ξ₂ v ≠ 0) → F ξ₁ = F ξ₂ := by
    refine simple_crossing_const D hD_ne F ?_ ?_
    · intro ξ₁ ξ₂ hsign hξ₁
      have hξ₂ : ∀ v ∈ D, ξ₂ v ≠ 0 := fun v hv h0 => by
        rcases lt_or_gt_of_ne (hξ₁ v hv) with hn | hp
        · have := (hsign v hv).2.mp hn; linarith
        · have := (hsign v hv).1.mp hp; linarith
      have hK_eq' : vK ξ₁ = vK ξ₂ := by
        refine (hvK_eq ξ₂ hξ₂ (vK ξ₁) (hvK_spec ξ₁ hξ₁).1 fun y hy => ?_).symm
        by_cases hyx : y = vK ξ₁
        · rw [hyx]
        · have h1 := (hvK_spec ξ₁ hξ₁).2 y hy
          have hne := hξ₁ _ (hmem_DK y hy (vK ξ₁) (hvK_spec ξ₁ hξ₁).1 hyx)
          have hlt1 : ξ₁ ⟨y - vK ξ₁, vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvK_spec ξ₁ hξ₁).1))⟩ < 0 := by
            rw [← hevalK_diff ξ₁ hy (hvK_spec ξ₁ hξ₁).1] at hne ⊢; exact lt_of_le_of_ne (sub_nonpos.mpr h1) hne
          have hlt2 := (hsign _ (hmem_DK y hy (vK ξ₁) (hvK_spec ξ₁ hξ₁).1 hyx)).2.mp hlt1
          rw [← hevalK_diff ξ₂ hy (hvK_spec ξ₁ hξ₁).1] at hlt2; linarith
      have hZ_eq' : vZ ξ₁ = vZ ξ₂ := Finset.sum_congr rfl fun i _ => by
        have hs := (hsign ⟨g i, hg_W i⟩ (hg_in_D i)).1
        by_cases h1 : 0 < ξ₁ ⟨g i, hg_W i⟩
        · simp [h1, hs.mp h1]
        · simp [h1, show ¬ 0 < ξ₂ ⟨g i, hg_W i⟩ from fun h2 => h1 (hs.mpr h2)]
      dsimp only [F]; rw [hK_eq', hZ_eq']
    · intro ξ₀ η v₀ hv₀D hξ₀v₀ hηv₀ hprop
      obtain ⟨x₀, hx₀, hmax₀⟩ := V.exists_max_image (evalK ξ₀) ⟨v₀_base, hv₀_base⟩
      let maxVal : ℝ := evalK ξ₀ x₀
      let MK : Finset E := V.filter fun y => evalK ξ₀ y = maxVal
      let Dnz := D.filter fun v => ξ₀ v ≠ 0
      have hε₀_ex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          (∀ v ∈ Dnz, (0 < ξ₀ v → 0 < (ξ₀ + ε • η) v ∧ 0 < (ξ₀ - ε • η) v) ∧
            (ξ₀ v < 0 → (ξ₀ + ε • η) v < 0 ∧ (ξ₀ - ε • η) v < 0)) := by
        by_cases hDe : Dnz = ∅
        · exact ⟨1, zero_lt_one, fun _ _ _ v hv => False.elim (by rw [hDe] at hv; exact Finset.notMem_empty _ hv)⟩
        · let bd : W → ℝ := fun v => |ξ₀ v| / (2 * (|η v| + 1))
          have hne_bd : (Dnz.image bd).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hDe).image bd
          let ε₀ := (Dnz.image bd).min' hne_bd
          have hε₀_pos : 0 < ε₀ := by
            obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_bd)
            dsimp only [ε₀]; rw [← hvEq]; exact div_pos (abs_pos.mpr (Finset.mem_filter.mp hv).2) (by positivity)
          refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle v hv => ?_⟩
          have hle : ε ≤ bd v := le_trans hεle (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
          have hmul : ε * (|η v| + 1) ≤ |ξ₀ v| / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|η v| + 1))).mp hle; linarith
          have habs : |ε * η v| ≤ |ξ₀ v| / 2 := by rw [abs_mul, abs_of_pos hε0]; nlinarith [abs_nonneg (η v)]
          have h1 := (abs_le.mp habs).1; have h2 := (abs_le.mp habs).2
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          constructor
          · intro hp; rw [abs_of_pos hp] at h1 h2; exact ⟨by linarith, by linarith⟩
          · intro hn; rw [abs_of_neg hn] at h1 h2; exact ⟨by linarith, by linarith⟩
      obtain ⟨ε₀, hε₀_pos, hε₀_ok⟩ := hε₀_ex
      refine ⟨ε₀, hε₀_pos, fun ε hε0 hεle => ?_⟩
      have hgen_pm : (∀ v ∈ D, (ξ₀ + ε • η) v ≠ 0) ∧ (∀ v ∈ D, (ξ₀ - ε • η) v ≠ 0) := by
        constructor <;> intro v hvD
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hD_ne _ hvD (by simp [hc])
            simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_add]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hn | hp
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hn).1
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hp).1
        · by_cases hv0 : ξ₀ v = 0
          · rcases hprop v hvD hv0 with ⟨c, rfl⟩
            have hc_ne : c ≠ 0 := fun hc => hD_ne _ hvD (by simp [hc])
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hξ₀v₀, mul_zero, zero_sub]
            intro h0; exact mul_ne_zero (ne_of_gt hε0) (mul_ne_zero hc_ne hηv₀) (by linarith)
          · have hvN : v ∈ Dnz := Finset.mem_filter.mpr ⟨hvD, hv0⟩
            rcases lt_or_gt_of_ne hv0 with hn | hp
            · exact ne_of_lt ((hε₀_ok ε hε0 hεle v hvN).2 hn).2
            · exact ne_of_gt ((hε₀_ok ε hε0 hεle v hvN).1 hp).2
      let xP := vK (ξ₀ + ε • η)
      let xM := vK (ξ₀ - ε • η)
      have hxP_MK : xP ∈ MK ∧ ∀ y ∈ MK, evalK η y ≤ evalK η xP := by
        have hx := hvK_spec (ξ₀ + ε • η) hgen_pm.1
        have hxMK : xP ∈ MK := by
          refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmax₀ _ hx.1) ?_⟩
          by_contra hlt; push Not at hlt
          have hne : xP ≠ x₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          have hneg0 : ξ₀ ⟨xP - x₀, vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx.1))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀))⟩ < 0 := by
            rw [← hevalK_diff ξ₀ hx.1 hx₀]; linarith
          have hvN : ⟨xP - x₀, _⟩ ∈ Dnz := Finset.mem_filter.mpr ⟨hmem_DK _ hx.1 _ hx₀ hne, ne_of_lt hneg0⟩
          have hneg_p := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).1
          rw [← hevalK_diff (ξ₀ + ε • η) hx.1 hx₀] at hneg_p
          have := hx.2 x₀ hx₀; linarith
        refine ⟨hxMK, fun y hy => ?_⟩
        have h1 := hx.2 y (Finset.mem_filter.mp hy).1
        have h2 : evalK (ξ₀ + ε • η) y = evalK ξ₀ y + ε * evalK η y := by
          simp [evalK, dif_pos (hevalK_mem y (Finset.mem_filter.mp hy).1)]
        have h3 : evalK (ξ₀ + ε • η) xP = evalK ξ₀ xP + ε * evalK η xP := by
          simp [evalK, dif_pos (hevalK_mem xP hx.1)]
        rw [h2, h3, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hxMK).2] at h1
        nlinarith
      have hxM_MK : xM ∈ MK ∧ ∀ y ∈ MK, evalK η xM ≤ evalK η y := by
        have hx := hvK_spec (ξ₀ - ε • η) hgen_pm.2
        have hxMK : xM ∈ MK := by
          refine Finset.mem_filter.mpr ⟨hx.1, le_antisymm (hmax₀ _ hx.1) ?_⟩
          by_contra hlt; push Not at hlt
          have hne : xM ≠ x₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          have hneg0 : ξ₀ ⟨xM - x₀, vsub_mem_vectorSpan ℝ (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx.1))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀))⟩ < 0 := by
            rw [← hevalK_diff ξ₀ hx.1 hx₀]; linarith
          have hvN : ⟨xM - x₀, _⟩ ∈ Dnz := Finset.mem_filter.mpr ⟨hmem_DK _ hx.1 _ hx₀ hne, ne_of_lt hneg0⟩
          have hneg_m := ((hε₀_ok ε hε0 hεle _ hvN).2 hneg0).2
          rw [← hevalK_diff (ξ₀ - ε • η) hx.1 hx₀] at hneg_m
          have := hx.2 x₀ hx₀; linarith
        refine ⟨hxMK, fun y hy => ?_⟩
        have h1 := hx.2 y (Finset.mem_filter.mp hy).1
        have h2 : evalK (ξ₀ - ε • η) y = evalK ξ₀ y - ε * evalK η y := by
          simp [evalK, dif_pos (hevalK_mem y (Finset.mem_filter.mp hy).1)]
        have h3 : evalK (ξ₀ - ε • η) xM = evalK ξ₀ xM - ε * evalK η xM := by
          simp [evalK, dif_pos (hevalK_mem xM hx.1)]
        rw [h2, h3, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hxMK).2] at h1
        nlinarith
      -- Extend ξ₀ to an exposing affine functional ψK of Mset := conv MK on K!
      obtain ⟨ξE, hξE⟩ := ξ₀.exists_extend
      let ψK : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (maxVal + ξE v₀_base) - ξE.toAffineMap
      have hψK_eq : ∀ x (hx : x ∈ K), ψK x = maxVal - ξ₀ ⟨x - v₀_base, vsub_mem_vectorSpan ℝ hx
          (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀_base))⟩ := fun x hx => by
        have h1 := LinearMap.congr_fun hξE ⟨x - v₀_base, vsub_mem_vectorSpan ℝ hx
          (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀_base))⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_sub] at h1
        change (maxVal + ξE v₀_base) - ξE x = maxVal - ξ₀ ⟨x - v₀_base, _⟩
        linarith
      have hψK_nn : ∀ x ∈ K, 0 ≤ ψK x := fun x hx => by
        rw [hK_eq, convexHull_eq] at hx
        rcases hx with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
        rw [affineMap_apply_centerMass ψK s c u hc1]
        refine Finset.sum_nonneg fun i hi => mul_nonneg (hc0 i hi) ?_
        have huK : u i ∈ K := hK_eq ▸ subset_convexHull ℝ _ (huV i hi)
        rw [hψK_eq _ huK]
        have := hmax₀ (u i) (Finset.mem_coe.mp (huV i hi))
        simp only [evalK, dif_pos (hevalK_mem _ (Finset.mem_coe.mp (huV i hi)))] at this
        linarith
      let Mset : Set E := {x ∈ K | ψK x = 0}
      have hMset_hull : Mset = convexHull ℝ (MK : Set E) := by
        have h := exposedFace_eq_convexHull_filter (S := V) (φ := ψK)
          (fun x hx => hψK_nn x (hK_eq ▸ hx))
        rw [← hK_eq] at h
        refine h.trans (congrArg (convexHull ℝ) ?_)
        ext x; simp only [MK, Finset.coe_filter, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hxV, h0⟩
          refine ⟨hxV, ?_⟩
          have hxK : x ∈ K := hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxV)
          rw [hψK_eq x hxK] at h0; simp only [evalK, dif_pos (hevalK_mem x hxV)]; linarith
        · rintro ⟨hxV, heq⟩
          refine ⟨hxV, ?_⟩
          have hxK : x ∈ K := hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxV)
          rw [hψK_eq x hxK]; simp only [evalK, dif_pos (hevalK_mem x hxV)] at heq; linarith
      have hM_vec_le : vectorSpan ℝ Mset ≤ Submodule.span ℝ {v₀.1} := by
        rw [hMset_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
          vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p, hp, q, hq, rfl⟩
        by_cases hpq : p = q
        · subst hpq; change p -ᵥ p ∈ _; rw [vsub_self]; exact Submodule.zero_mem _
        · have hpMK : p ∈ MK := Finset.mem_coe.mp hp
          have hqMK : q ∈ MK := Finset.mem_coe.mp hq
          have h0 : ξ₀ ⟨p - q, vsub_mem_vectorSpan ℝ
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hpMK).1))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hqMK).1))⟩ = 0 := by
            rw [← hevalK_diff ξ₀ (Finset.mem_filter.mp hpMK).1 (Finset.mem_filter.mp hqMK).1,
              (Finset.mem_filter.mp hpMK).2, (Finset.mem_filter.mp hqMK).2, sub_self]
          obtain ⟨c, hc⟩ := hprop _ (hmem_DK p (Finset.mem_filter.mp hpMK).1 q (Finset.mem_filter.mp hqMK).1 hpq) h0
          exact Submodule.mem_span_singleton.mpr ⟨c, (congrArg Subtype.val hc).symm⟩
      -- Subcase split: does some generator g i₀ satisfy ξ₀ ⟨g i₀, _⟩ = 0?
      by_cases hex_i₀ : ∃ i₀ : Fin n, ξ₀ ⟨g i₀, hg_W i₀⟩ = 0
      · rcases hex_i₀ with ⟨i₀, hi₀_0⟩
        -- Uniqueness of i₀ (no two g i are proportional!)
        obtain ⟨c₀, hc₀⟩ := hprop ⟨g i₀, hg_W i₀⟩ (hg_in_D i₀) hi₀_0
        have hc₀_ne : c₀ ≠ 0 := fun h0 => hg_ne i₀ (by have := congrArg Subtype.val hc₀; simp [h0] at this; exact this)
        have hi₀_uniq : ∀ i : Fin n, i ≠ i₀ → ξ₀ ⟨g i, hg_W i⟩ ≠ 0 := fun i hi h0 => by
          obtain ⟨ci, hci⟩ := hprop ⟨g i, hg_W i⟩ (hg_in_D i) h0
          apply hg_np i₀ i hi.symm
          refine ⟨ci / c₀, ?_⟩
          have h1 : g i₀ = c₀ • v₀.1 := congrArg Subtype.val hc₀
          have h2 : g i = ci • v₀.1 := congrArg Subtype.val hci
          rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc₀_ne]
        -- Descend ψK along πi₀ : E → E ⧸ ℝ • g i₀!
        let Li := Submodule.span ℝ {g i₀}
        letI : IsClosed (Li : Set E) := Submodule.isClosed_of_finiteDimensional Li
        let πi := Li.mkQ
        have hψ_gi : ψK.linear (g i₀) = 0 := by
          have h1 := LinearMap.congr_fun hξE ⟨g i₀, hg_W i₀⟩
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, hi₀_0] at h1
          have h2 : ψK.linear (g i₀) = -(ξE (g i₀)) := by
            have h := ψK.linearMap_vsub (g i₀) 0
            change ψK.linear (g i₀ - 0) = ((maxVal + ξE v₀_base) - ξE (g i₀)) - ((maxVal + ξE v₀_base) - ξE 0) at h
            rw [sub_zero, map_zero] at h; linarith
          rw [h2, h1, neg_zero]
        have hker_i : Li ≤ LinearMap.ker ψK.linear := by
          rw [Submodule.span_le]; rintro _ rfl; exact LinearMap.mem_ker.mpr hψ_gi
        let ψQ_lin := Li.liftQ ψK.linear hker_i
        let ψQ : (E ⧸ Li) →ᵃ[ℝ] ℝ := ψQ_lin.toAffineMap + AffineMap.const ℝ (E ⧸ Li) (ψK 0)
        have hψQ_comp : ∀ x : E, ψQ (πi x) = ψK x := fun x => by
          have h1 := ψK.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at h1
          change ψQ_lin (πi x) + ψK 0 = ψK x
          have h2 : ψQ_lin (πi x) = ψK.linear x := rfl
          rw [h2]; linarith
        have hx₀M : x₀ ∈ Mset := hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx₀, rfl⟩))
        have hM_const_π : ∀ x ∈ Mset, πi x = πi x₀ := fun x hx => by
          have hsub : x - x₀ ∈ Submodule.span ℝ {v₀.1} := hM_vec_le (vsub_mem_vectorSpan ℝ hx hx₀M)
          rcases Submodule.mem_span_singleton.mp hsub with ⟨c, hc⟩
          have hsub_Li : x - x₀ ∈ Li := Submodule.mem_span_singleton.mpr ⟨c / c₀, by
            have h1 : g i₀ = c₀ • v₀.1 := congrArg Subtype.val hc₀
            rw [h1, smul_smul, div_mul_cancel₀ _ hc₀_ne, hc]⟩
          have : πi (x - x₀) = 0 := (Submodule.Quotient.mk_eq_zero Li).mpr hsub_Li
          rw [map_sub] at this; exact sub_eq_zero.mp this
        have hpi₀_vert : IsVertex (πi '' K) (πi x₀) := by
          refine ⟨⟨x₀, hx₀M.1, rfl⟩, fun q₁ hq₁ q₂ hq₂ hseg => ?_⟩
          rcases hq₁ with ⟨y₁, hy₁, rfl⟩; rcases hq₂ with ⟨y₂, hy₂, rfl⟩
          rcases hseg with ⟨r, s, hr, hs, hrs, hEq⟩
          have h0 : r * ψK y₁ + s * ψK y₂ = 0 := by
            have h1 := congrArg ψQ hEq
            rw [show r • πi y₁ + s • πi y₂ = πi (r • y₁ + s • y₂) by rw [map_add, map_smul, map_smul]] at h1
            rw [hψQ_comp, hψQ_comp] at h1
            have hcm := affineMap_apply_centerMass ψK Finset.univ ![r, s] ![y₁, y₂] (by rw [Fin.sum_univ_two]; exact hrs)
            rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [Fin.sum_univ_two]; exact hrs),
              Fin.sum_univ_two, Fin.sum_univ_two] at hcm
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcm
            rw [← hcm, h1]; exact hx₀M.2
          have hy1M : y₁ ∈ Mset := ⟨hy₁, by nlinarith [hψK_nn y₁ hy₁, hψK_nn y₂ hy₂]⟩
          exact hM_const_π y₁ hy1M
        have hM_eq_fiber : Mset = {x ∈ K | πi x = πi x₀} := by
          ext x; constructor
          · intro hx; exact ⟨hx.1, hM_const_π x hx⟩
          · rintro ⟨hxK, hπeq⟩
            refine ⟨hxK, ?_⟩
            rw [← hψQ_comp x, hπeq, hψQ_comp x₀]; exact hx₀M.2
        obtain ⟨a, ha_fib⟩ := hg_edge_fiber i₀ (πi x₀) hpi₀_vert
        rw [← hM_eq_fiber] at ha_fib
        have ha_in_MK : a ∈ MK ∧ a + g i₀ ∈ MK := by
          have ha_ext : ∀ u ∈ Mset, u = a ∨ u = a + g i₀ → IsVertex Mset u := fun u hu hor => by
            refine ⟨hu, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
            rcases (ha_fib ▸ hy₁) with ⟨s₁, hs₁, rfl⟩
            rcases (ha_fib ▸ hy₂) with ⟨s₂, hs₂, rfl⟩
            rcases hseg with ⟨r, t, hr, ht, hrt, hEq⟩
            rcases hor with hu_eq | hu_eq
            · have h0 : (r * s₁ + t * s₂) • g i₀ = 0 := by
                have hcomb : r • (a + s₁ • g i₀) + t • (a + s₂ • g i₀) = a + (r * s₁ + t * s₂) • g i₀ := by
                  calc r • (a + s₁ • g i₀) + t • (a + s₂ • g i₀)
                      = (r + t) • a + (r * s₁ + t * s₂) • g i₀ := by module
                    _ = a + (r * s₁ + t * s₂) • g i₀ := by rw [hrt, one_smul]
                rw [hcomb, hu_eq] at hEq; exact add_eq_left.mp hEq
              have hs0 := (smul_eq_zero.mp h0).resolve_right (hg_ne i₀)
              have h1 : s₁ = 0 := by nlinarith [hs₁.1, hs₂.1]
              rw [h1, zero_smul, add_zero, hu_eq]
            · have h0 : (r * s₁ + t * s₂ - 1) • g i₀ = 0 := by
                have hcomb : r • (a + s₁ • g i₀) + t • (a + s₂ • g i₀) = a + (r * s₁ + t * s₂) • g i₀ := by
                  calc r • (a + s₁ • g i₀) + t • (a + s₂ • g i₀)
                      = (r + t) • a + (r * s₁ + t * s₂) • g i₀ := by module
                    _ = a + (r * s₁ + t * s₂) • g i₀ := by rw [hrt, one_smul]
                rw [hcomb, hu_eq] at hEq
                have := add_left_cancel hEq
                rw [sub_smul, one_smul]; exact sub_eq_zero.mpr this
              have hs1 := (smul_eq_zero.mp h0).resolve_right (hg_ne i₀)
              have h1 : s₁ = 1 := by nlinarith [hs₁.2, hs₂.2]
              rw [h1, one_smul, hu_eq]
          have haM : a ∈ Mset := ha_fib.symm ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
          have ha1M : a + g i₀ ∈ Mset := ha_fib.symm ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
          have hmem_MK_of_ext : ∀ u, IsVertex Mset u → u ∈ MK := fun u hu =>
            Finset.mem_coe.mp (extremePoints_convexHull_subset (hMset_hull ▸ hu))
          exact And.intro (hmem_MK_of_ext a (ha_ext a haM (Or.inl rfl))) (hmem_MK_of_ext (a + g i₀) (ha_ext (a + g i₀) ha1M (Or.inr rfl)))
        have hMK_sub : ∀ y ∈ MK, y = a ∨ y = a + g i₀ := fun y hy => by
          have hyM : y ∈ Mset := hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
          rcases (ha_fib ▸ hyM) with ⟨s, hs, rfl⟩
          by_cases hs0 : s = 0
          · exact Or.inl (by simp [hs0])
          · by_cases hs1 : s = 1
            · exact Or.inr (by simp [hs1])
            · exfalso
              have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
              have hyV : IsVertex K (a + s • g i₀) :=
                show a + s • g i₀ ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1
              have hseg : a + s • g i₀ ∈ openSegment ℝ a (a + g i₀) :=
                ⟨1 - s, s, sub_pos.mpr hs_lt1, hs_pos, by ring, by module⟩
              have haK : a ∈ K := (ha_fib.symm ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ : a ∈ Mset).1
              have ha1K : a + g i₀ ∈ K := (ha_fib.symm ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩ : a + g i₀ ∈ Mset).1
              have h1 := hyV.2 haK ha1K hseg
              have : s • g i₀ = 0 := by simpa using sub_eq_zero.mpr h1.symm
              exact hg_ne i₀ ((smul_eq_zero.mp this).resolve_left (ne_of_gt hs_pos))
        -- Compute xP - xM AND vZ (ξ₀ + ε η) - vZ (ξ₀ - ε η): BOTH equal ± g i₀ depending on sign of η ⟨g i₀, _⟩!
        have hη_gi_ne : η ⟨g i₀, hg_W i₀⟩ ≠ 0 := by
          rw [hc₀, map_smul, smul_eq_mul]; exact mul_ne_zero hc₀_ne hηv₀
        have hdiff_eval : evalK η (a + g i₀) - evalK η a = η ⟨g i₀, hg_W i₀⟩ := by
          rw [hevalK_diff η (Finset.mem_filter.mp ha_in_MK.2).1 (Finset.mem_filter.mp ha_in_MK.1).1]
          congr 1; apply Subtype.ext; simp
        have hZ_diff : vZ (ξ₀ + ε • η) - vZ (ξ₀ - ε • η) =
            if 0 < η ⟨g i₀, hg_W i₀⟩ then g i₀ else -g i₀ := by
          dsimp only [vZ]
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              ((if 0 < (ξ₀ + ε • η) ⟨g i, hg_W i⟩ then (1 : ℝ) else 0) • g i -
                (if 0 < (ξ₀ - ε • η) ⟨g i, hg_W i⟩ then (1 : ℝ) else 0) • g i) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hne0 := hi₀_uniq i (Finset.ne_of_mem_erase hi)
              have hvN : (⟨g i, hg_W i⟩ : W) ∈ Dnz := Finset.mem_filter.mpr ⟨hg_in_D i, hne0⟩
              rcases lt_or_gt_of_ne hne0 with hn | hp
              · obtain ⟨h1, h2⟩ := (hε₀_ok ε hε0 hεle _ hvN).2 hn
                simp only [not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2), ↓reduceIte, sub_self]
              · obtain ⟨h1, h2⟩ := (hε₀_ok ε hε0 hεle _ hvN).1 hp
                simp only [h1, h2, ↓reduceIte, sub_self]
          rw [hrest, add_zero]
          have hplus : (ξ₀ + ε • η) ⟨g i₀, hg_W i₀⟩ = ε * η ⟨g i₀, hg_W i₀⟩ := by simp [hi₀_0]
          have hminus : (ξ₀ - ε • η) ⟨g i₀, hg_W i₀⟩ = -(ε * η ⟨g i₀, hg_W i₀⟩) := by simp [hi₀_0]
          rw [hplus, hminus]
          rcases lt_or_gt_of_ne hη_gi_ne with hn | hp
          · have h1 : ¬ 0 < ε * η ⟨g i₀, hg_W i₀⟩ := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hε0 hn))
            have h2 : 0 < -(ε * η ⟨g i₀, hg_W i₀⟩) := neg_pos.mpr (mul_neg_of_pos_of_neg hε0 hn)
            simp [not_lt.mpr (le_of_lt hn), h1, h2]
          · have h1 : 0 < ε * η ⟨g i₀, hg_W i₀⟩ := mul_pos hε0 hp
            have h2 : ¬ 0 < -(ε * η ⟨g i₀, hg_W i₀⟩) := not_lt.mpr (le_of_lt (neg_lt_zero.mpr h1))
            simp [hp, h1, h2]
        have hK_diff : xP - xM = if 0 < η ⟨g i₀, hg_W i₀⟩ then g i₀ else -g i₀ := by
          rcases lt_or_gt_of_ne hη_gi_ne with hn | hp
          · simp only [not_lt.mpr (le_of_lt hn), ↓reduceIte]
            have hxP_eq : xP = a := by
              rcases hMK_sub xP hxP_MK.1 with h | h; exact h
              have := hxP_MK.2 a ha_in_MK.1; rw [h] at this; linarith
            have hxM_eq : xM = a + g i₀ := by
              rcases hMK_sub xM hxM_MK.1 with h | h
              · have := hxM_MK.2 (a + g i₀) ha_in_MK.2; rw [h] at this; linarith
              · exact h
            rw [hxP_eq, hxM_eq]; abel
          · simp only [hp, ↓reduceIte]
            have hxP_eq : xP = a + g i₀ := by
              rcases hMK_sub xP hxP_MK.1 with h | h
              · have := hxP_MK.2 (a + g i₀) ha_in_MK.2; rw [h] at this; linarith
              · exact h
            have hxM_eq : xM = a := by
              rcases hMK_sub xM hxM_MK.1 with h | h; exact h
              have := hxM_MK.2 a ha_in_MK.1; rw [h] at this; linarith
            rw [hxP_eq, hxM_eq]; abel
        dsimp only [F]
        change xP - vZ (ξ₀ + ε • η) = xM - vZ (ξ₀ - ε • η)
        have h1 : xP - xM = vZ (ξ₀ + ε • η) - vZ (ξ₀ - ε • η) := hK_diff.trans hZ_diff.symm
        calc xP - vZ (ξ₀ + ε • η)
            = (xP - xM) - (vZ (ξ₀ + ε • η) - vZ (ξ₀ - ε • η)) + (xM - vZ (ξ₀ - ε • η)) := by abel
          _ = xM - vZ (ξ₀ - ε • η) := by rw [h1, sub_self, zero_add]
      · -- Subcase 2: No generator vanishes under ξ₀! Then vZ is unchanged AND Mset is a single vertex!
        push Not at hex_i₀
        have hZ_same : vZ (ξ₀ + ε • η) = vZ (ξ₀ - ε • η) := Finset.sum_congr rfl fun i _ => by
          have hvN : (⟨g i, hg_W i⟩ : W) ∈ Dnz := Finset.mem_filter.mpr ⟨hg_in_D i, hex_i₀ i⟩
          rcases lt_or_gt_of_ne (hex_i₀ i) with hn | hp
          · have ⟨h1, h2⟩ := (hε₀_ok ε hε0 hεle _ hvN).2 hn
            simp only [not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2), ↓reduceIte]
          · have ⟨h1, h2⟩ := (hε₀_ok ε hε0 hεle _ hvN).1 hp
            simp only [h1, h2, ↓reduceIte]
        have hK_same : xP = xM := by
          by_contra hne
          -- If xP ≠ xM, then Mset is a 1D exposed face = an EDGE of K, so xP - xM is parallel to some g i, contradiction!
          have hM_dim1 : affineDim Mset = 1 := by
            have hge1 : 1 ≤ affineDim Mset := by
              have hne_sub : xP - xM ≠ 0 := sub_ne_zero.mpr hne
              have hle : Submodule.span ℝ {xP - xM} ≤ vectorSpan ℝ Mset := by
                rw [Submodule.span_le]; rintro _ rfl
                exact vsub_mem_vectorSpan ℝ
                  (hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxP_MK.1))
                  (hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxM_MK.1))
              have h1 := Submodule.finrank_mono hle
              rwa [finrank_span_singleton hne_sub] at h1
            have hle1 : affineDim Mset ≤ 1 := by
              have h1 := Submodule.finrank_mono hM_vec_le
              have hv0_ne : v₀.1 ≠ 0 := fun h => hD_ne v₀ hv₀D (Subtype.ext h)
              rwa [finrank_span_singleton hv0_ne] at h1
            omega
          have hM_edge : IsEdge K Mset :=
            ⟨fun _ h => h.1, ⟨xP, hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxP_MK.1)⟩,
              ⟨ψK, hψK_nn, rfl⟩, hM_dim1⟩
          have hnb : IsEdgeNeighbor K xM xP :=
            ⟨show xM ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hxM_MK.1).1,
             show xP ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hxP_MK.1).1,
             Ne.symm hne, Mset, hM_edge,
             hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxM_MK.1),
             hMset_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hxP_MK.1)⟩
          have hmem_all : xP - xM ∈ allEdgeVecs :=
            Finset.mem_image.mpr ⟨(xM, xP), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hxM_MK.1).1, (Finset.mem_filter.mp hxP_MK.1).1⟩, hnb⟩, rfl⟩
          obtain ⟨u, huE, c, hc⟩ := hEvecs_cov (xP - xM) hmem_all
          let i₀ := eEvecs.symm ⟨u, huE⟩
          have hgi₀ : g i₀ = u := by simp [g, i₀]
          have hc_ne : c ≠ 0 := fun h0 => hne (sub_eq_zero.mp (by rw [hc, h0, zero_smul]))
          have h0 : ξ₀ ⟨xP - xM, vsub_mem_vectorSpan ℝ
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hxP_MK.1).1))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hxM_MK.1).1))⟩ = 0 := by
            rw [← hevalK_diff ξ₀ (Finset.mem_filter.mp hxP_MK.1).1 (Finset.mem_filter.mp hxM_MK.1).1,
              (Finset.mem_filter.mp hxP_MK.1).2, (Finset.mem_filter.mp hxM_MK.1).2, sub_self]
          have hEqW : (⟨xP - xM, vsub_mem_vectorSpan ℝ
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hxP_MK.1).1))
              (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hxM_MK.1).1))⟩ : W) =
              c • ⟨g i₀, hg_W i₀⟩ := Subtype.ext (by change xP - xM = c • g i₀; rw [hgi₀]; exact hc)
          rw [hEqW, map_smul, smul_eq_mul] at h0
          exact hex_i₀ i₀ ((mul_eq_zero.mp h0).resolve_left hc_ne)
        dsimp only [F]; change xP - vZ (ξ₀ + ε • η) = xM - vZ (ξ₀ - ε • η); rw [hK_same, hZ_same]
  -- Pick ONE generic ξ* and set c := F ξ* = vK ξ* - vZ ξ*; prove K = c + Z!
  let Bw := Module.finBasis ℝ W
  let dW := Module.finrank ℝ W
  let eDual : Module.Dual ℝ W ≃ₗ[ℝ] (Fin dW → ℝ) := Bw.dualBasis.equivFun
  let HD : Finset (Submodule ℝ (Fin dW → ℝ)) :=
    D.image fun v => LinearMap.ker ((LinearMap.applyₗ (R := ℝ) v).comp eDual.symm.toLinearMap)
  have hHD_ne : ∀ M ∈ HD, M ≠ ⊤ := fun M hM => by
    rcases Finset.mem_image.mp hM with ⟨v, hv, rfl⟩
    intro htop
    obtain ⟨ξ, hξ⟩ := exists_dual_ne_zero_fs (hD_ne v hv)
    have hmem : eDual ξ ∈ LinearMap.ker _ := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      eDual.symm_apply_apply, LinearMap.applyₗ_apply_apply] at hmem
    exact hξ hmem
  obtain ⟨c0, _, hc0H⟩ := exists_mem_open_avoid_subspaces isOpen_univ ⟨0, trivial⟩ HD hHD_ne
  let ξ0 : Module.Dual ℝ W := eDual.symm c0
  have hξ0_gen : ∀ v ∈ D, ξ0 v ≠ 0 := fun v hv h0 =>
    hc0H _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) (LinearMap.mem_ker.mpr h0)
  let c : E := F ξ0
  -- Every vertex of K lies in (· + c) '' Z, and every vertex of Z has (c + z) ∈ K!
  have hV_in_cZ : (V : Set E) ⊆ (fun z => c + z) '' Z := fun v hv => by
    have hvV : v ∈ V := Finset.mem_coe.mp hv
    obtain ⟨ℓ, hℓ⟩ := exists_strict_linear_of_vertex hPoly (hV_eq ▸ hv)
    let ξ_init : Module.Dual ℝ W := ℓ.comp W.subtype
    let U : Set (Fin dW → ℝ) :=
      ⋂ y ∈ V.erase v, {u | 0 < evalK (eDual.symm u) v - evalK (eDual.symm u) y}
    have hU_open : IsOpen U := isOpen_biInter_finset fun y hy => by
      have hyV : y ∈ V := Finset.mem_of_mem_erase hy
      have hEq : {u : Fin dW → ℝ | 0 < evalK (eDual.symm u) v - evalK (eDual.symm u) y} =
          (fun u : Fin dW → ℝ => eDual.symm u ⟨v - y, vsub_mem_vectorSpan ℝ
            (hK_eq ▸ subset_convexHull ℝ _ hv)
            (hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hyV))⟩) ⁻¹' Set.Ioi 0 := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, hevalK_diff _ hvV hyV]
      rw [hEq]
      exact isOpen_Ioi.preimage ((LinearMap.applyₗ (R := ℝ) _).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
    have hU_ne : U.Nonempty := ⟨eDual ξ_init, Set.mem_iInter₂.mpr fun y hy => by
      have hyV : y ∈ V := Finset.mem_of_mem_erase hy
      change 0 < evalK (eDual.symm (eDual ξ_init)) v - evalK (eDual.symm (eDual ξ_init)) y
      rw [eDual.symm_apply_apply, hevalK_diff ξ_init hvV hyV]
      have := hℓ y (show y ∈ {v | IsVertex K v} from hV_eq ▸ Finset.mem_coe.mpr hyV) (Finset.ne_of_mem_erase hy)
      simpa [ξ_init, map_sub] using sub_pos.mpr this⟩
    obtain ⟨u, huU, huH⟩ := exists_mem_open_avoid_subspaces hU_open hU_ne HD hHD_ne
    let ξ := eDual.symm u
    have hξ_gen : ∀ w ∈ D, ξ w ≠ 0 := fun w hw h0 =>
      huH _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩) (LinearMap.mem_ker.mpr h0)
    have hvK_v : vK ξ = v := hvK_eq ξ hξ_gen v hvV fun y hy => by
      by_cases hyv : y = v
      · rw [hyv]
      · have hpos : 0 < evalK ξ v - evalK ξ y := Set.mem_iInter₂.mp huU y (Finset.mem_erase.mpr ⟨hyv, hy⟩)
        linarith
    have hFc : vK ξ - vZ ξ = c := hF_const ξ ξ0 hξ_gen hξ0_gen
    rw [hvK_v] at hFc
    exact ⟨vZ ξ, hZ_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvZ_mem ξ)), by rw [← hFc]; abel⟩
  have hVZ_in_K : ∀ z, IsVertex Z z → c + z ∈ K := fun z hz => by
    have hzVZ : z ∈ VZ := Finset.mem_coe.mp (extremePoints_convexHull_subset (hZ_hull ▸ hz))
    obtain ⟨ℓ, hℓ⟩ := exists_strict_linear_of_vertex hZ_poly hz
    let ξ_init : Module.Dual ℝ W := ℓ.comp W.subtype
    let evalZ : Module.Dual ℝ W → E → ℝ := fun ξ x => if h : x ∈ W then ξ ⟨x, h⟩ else 0
    let U : Set (Fin dW → ℝ) :=
      ⋂ y ∈ VZ.erase z, {u | 0 < evalZ (eDual.symm u) z - evalZ (eDual.symm u) y}
    have hU_open : IsOpen U := isOpen_biInter_finset fun y hy => by
      have hyVZ : y ∈ VZ := Finset.mem_of_mem_erase hy
      have hEq : {u : Fin dW → ℝ | 0 < evalZ (eDual.symm u) z - evalZ (eDual.symm u) y} =
          (fun u : Fin dW → ℝ => eDual.symm u ⟨z - y, Submodule.sub_mem _ (hVZ_W z hzVZ) (hVZ_W y hyVZ)⟩) ⁻¹' Set.Ioi 0 := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, evalZ, dif_pos (hVZ_W z hzVZ), dif_pos (hVZ_W y hyVZ), ← map_sub]
        rfl
      rw [hEq]
      exact isOpen_Ioi.preimage ((LinearMap.applyₗ (R := ℝ) _).comp eDual.symm.toLinearMap).continuous_of_finiteDimensional
    have hU_ne : U.Nonempty := ⟨eDual ξ_init, Set.mem_iInter₂.mpr fun y hy => by
      have hyVZ : y ∈ VZ := Finset.mem_of_mem_erase hy
      change 0 < evalZ (eDual.symm (eDual ξ_init)) z - evalZ (eDual.symm (eDual ξ_init)) y
      rw [eDual.symm_apply_apply]
      simp only [evalZ, dif_pos (hVZ_W z hzVZ), dif_pos (hVZ_W y hyVZ), ← map_sub]
      -- Wait: y ∈ VZ.erase z might not be a vertex of Z, so instead use convexHull ℝ (VZ.erase z) separation?
      -- Even simpler: ℓ y < ℓ z holds for ALL y ∈ Z \ {z} (by convexity of Z = convexHull V(Z))!
      have hyZ : y ∈ Z := hZ_hull.symm ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hy))
      have hlt : ℓ y < ℓ z := by
        rw [hZ_poly.eq_convexHull_extremePoints, convexHull_eq] at hyZ
        rcases hyZ with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
        change ℓ.toAffineMap (s.centerMass w u) < ℓ z
        rw [affineMap_apply_centerMass ℓ.toAffineMap s w u hw1]
        have hex_ne : ∃ i ∈ s, 0 < w i ∧ u i ≠ z := by
          by_contra hall; push Not at hall
          have hyeq : s.centerMass w u = z := by
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
            calc ∑ i ∈ s, w i • u i = ∑ i ∈ s, w i • z := Finset.sum_congr rfl fun i hi => by
                  rcases eq_or_lt_of_le (hw0 i hi) with h0 | hpos
                  · rw [← h0, zero_smul, zero_smul]
                  · rw [hall i hi hpos]
              _ = (∑ i ∈ s, w i) • z := Finset.sum_smul.symm
              _ = z := by rw [hw1, one_smul]
          exact Finset.ne_of_mem_erase hy hyeq
        obtain ⟨i₀, hi₀, hw₀, hu₀⟩ := hex_ne
        have hlt₀ : ℓ (u i₀) < ℓ z := hℓ (u i₀) (huV i₀ hi₀) hu₀
        calc ∑ i ∈ s, w i * ℓ (u i)
            = w i₀ * ℓ (u i₀) + ∑ i ∈ s.erase i₀, w i * ℓ (u i) := (Finset.add_sum_erase _ _ hi₀).symm
          _ < w i₀ * ℓ z + ∑ i ∈ s.erase i₀, w i * ℓ z := by
              have hle : ∑ i ∈ s.erase i₀, w i * ℓ (u i) ≤ ∑ i ∈ s.erase i₀, w i * ℓ z :=
                Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
                  by_cases heq : u i = z
                  · rw [heq]
                  · exact le_of_lt (hℓ (u i) (huV i (Finset.mem_of_mem_erase hi)) heq)) (hw0 i (Finset.mem_of_mem_erase hi))
              have hstrict : w i₀ * ℓ (u i₀) < w i₀ * ℓ z := mul_lt_mul_of_pos_left hlt₀ hw₀
              linarith
          _ = (∑ i ∈ s, w i) * ℓ z := by rw [Finset.add_sum_erase _ (fun i => w i * ℓ z) hi₀, Finset.sum_mul]
          _ = ℓ z := by rw [hw1, one_mul]
      simpa [ξ_init, map_sub] using sub_pos.mpr hlt⟩
    obtain ⟨u, huU, huH⟩ := exists_mem_open_avoid_subspaces hU_open hU_ne HD hHD_ne
    let ξ := eDual.symm u
    have hξ_gen : ∀ w ∈ D, ξ w ≠ 0 := fun w hw h0 =>
      huH _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩) (LinearMap.mem_ker.mpr h0)
    have hvZ_z : vZ ξ = z := by
      by_contra hne
      have hpos : 0 < evalZ ξ z - evalZ ξ (vZ ξ) :=
        Set.mem_iInter₂.mp huU (vZ ξ) (Finset.mem_erase.mpr ⟨hne, hvZ_mem ξ⟩)
      simp only [evalZ, dif_pos (hVZ_W z hzVZ), dif_pos (hVZ_W _ (hvZ_mem ξ))] at hpos
      have hmax := hvZ_max ξ z hzVZ
      linarith
    have hFc : vK ξ - vZ ξ = c := hF_const ξ ξ0 hξ_gen hξ0_gen
    rw [hvZ_z] at hFc
    have hEq : c + z = vK ξ := by rw [← hFc]; abel
    rw [hEq]; exact hK_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvK_spec ξ hξ_gen).1)
  refine ⟨c, n, g, ?_⟩
  have hT_eq : {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = c + ∑ i, t i • g i} =
      (fun z => c + z) '' Z := by
    ext x; simp only [Z, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨∑ i, t i • g i, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [hT_eq]
  apply Set.Subset.antisymm
  · rw [hK_eq]
    have hconvZ : Convex ℝ ((fun z => c + z) '' Z) := by
      let T : E →ᵃ[ℝ] E := AffineMap.id ℝ E + AffineMap.const ℝ E c
      have hTf : (T : E → E) = fun z => c + z := funext fun z => by change z + c = c + z; exact add_comm z c
      rw [← hTf]; exact hZ_poly.convex.affine_image T
    exact convexHull_min hV_in_cZ hconvZ
  · rintro _ ⟨z, hzZ, rfl⟩
    rw [hZ_poly.eq_convexHull_extremePoints] at hzZ
    let T : E →ᵃ[ℝ] E := AffineMap.id ℝ E + AffineMap.const ℝ E c
    have hTf : (T : E → E) = fun z => c + z := funext fun z => by change z + c = c + z; exact add_comm z c
    have hmem : c + z ∈ T '' convexHull ℝ (Set.extremePoints ℝ Z) := ⟨z, hzZ, by change z + c = c + z; exact add_comm z c⟩
    rw [AffineMap.image_convexHull] at hmem
    refine convexHull_min (fun x hx => ?_) hPoly.convex hmem
    rcases hx with ⟨v, hv, rfl⟩
    rw [hTf]; exact hVZ_in_K v hv

/-- Every subspace of a finite-dimensional real normed space admits a linear projection onto it. -/
private lemma exists_linear_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    ∃ proj : E →ₗ[ℝ] W, ∀ w : W, proj (w : E) = w := by
  let d := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasisOfFinrankEq ℝ W rfl
  have hext : ∀ i : Fin d, ∃ f : E →ₗ[ℝ] ℝ, f.comp W.subtype = b.coord i :=
    fun i => LinearMap.exists_extend (b.coord i)
  let f : Fin d → (E →ₗ[ℝ] ℝ) := fun i => (hext i).choose
  have hf : ∀ i (w : W), f i (w : E) = b.coord i w := fun i w => by
    have := congrArg (fun g => g w) (hext i).choose_spec
    simpa [LinearMap.comp_apply, Submodule.coe_subtype] using this
  refine ⟨{ toFun := fun x => ∑ i : Fin d, f i x • b i
            map_add' := fun x y => by simp only [map_add, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r x => by
              change ∑ i : Fin d, f i (r • x) • b i = r • ∑ i : Fin d, f i x • b i
              simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul] }, fun w => ?_⟩
  change ∑ i : Fin d, f i (w : E) • b i = w
  simp_rw [hf]
  exact b.sum_repr w

/-- An affine map sends `affineSpan ℝ K` into `affineSpan ℝ (e '' K)`. -/
private lemma apply_mem_affineSpan_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (e : E →ᵃ[ℝ] F) {x : E} (hx : x ∈ affineSpan ℝ K) :
    e x ∈ affineSpan ℝ (e '' K) := by
  by_cases hK : K.Nonempty
  · obtain ⟨p, hp⟩ := hK
    have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
    have hep_span : e p ∈ affineSpan ℝ (e '' K) := subset_affineSpan ℝ (e '' K) ⟨p, hp, rfl⟩
    have hv : x - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan hx hp_span
    have hev : e x = e p + e.linear (x - p) := by
      have := e.map_vadd p (x - p)
      simp only [vadd_eq_add, sub_add_cancel] at this
      rw [this, add_comm]
    have hdir : e.linear (x - p) ∈ vectorSpan ℝ (e '' K) := by
      rw [← AffineMap.map_vectorSpan]
      exact Submodule.mem_map_of_mem hv
    rw [hev]
    exact add_mem_affineSpan_of_mem_vectorSpan hep_span hdir
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    have hbot : affineSpan ℝ (∅ : Set E) = ⊥ := by simp
    rw [hbot] at hx
    exact False.elim hx

/-- Symmetry of affine equivalence of sets. -/
theorem isAffineEquivSet_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K₁ : Set E} {K₂ : Set F} (h : IsAffineEquivSet K₁ K₂) :
    IsAffineEquivSet K₂ K₁ := by
  classical
  rcases h with ⟨e, hinj, rfl⟩
  by_cases hne : K₁.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hp_span : p ∈ affineSpan ℝ K₁ := subset_affineSpan ℝ K₁ hp
    have hep_span : e p ∈ affineSpan ℝ (e '' K₁) := subset_affineSpan ℝ (e '' K₁) ⟨p, hp, rfl⟩
    let L := linearEquivVectorSpanOfInjOn e hinj
    obtain ⟨proj, hproj_eq⟩ := exists_linear_proj (vectorSpan ℝ (e '' K₁))
    let M : F →ₗ[ℝ] E := (vectorSpan ℝ K₁).subtype.comp (L.symm.toLinearMap.comp proj)
    let e' : F →ᵃ[ℝ] E := M.toAffineMap + AffineMap.const ℝ F (p - M (e p))
    have he'_apply : ∀ y : F, e' y = p + M (y - e p) := fun y => by
      change M y + (p - M (e p)) = p + M (y - e p)
      rw [map_sub]; abel
    have he'_on_span : ∀ (y : F) (hy : y ∈ affineSpan ℝ (e '' K₁)),
        e' y = p + (L.symm ⟨y - e p, sub_mem_vectorSpan_of_mem_affineSpan hy hep_span⟩ : E) := by
      intro y hy
      rw [he'_apply]
      have hsub : y - e p ∈ vectorSpan ℝ (e '' K₁) := sub_mem_vectorSpan_of_mem_affineSpan hy hep_span
      have hproj : proj (y - e p) = ⟨y - e p, hsub⟩ := hproj_eq ⟨y - e p, hsub⟩
      simp only [M, LinearMap.comp_apply, Submodule.coe_subtype, hproj, LinearEquiv.coe_toLinearMap]
    have he'_left : ∀ x ∈ K₁, e' (e x) = x := fun x hx => by
      have hx_span : x ∈ affineSpan ℝ K₁ := subset_affineSpan ℝ K₁ hx
      have hex_span : e x ∈ affineSpan ℝ (e '' K₁) := subset_affineSpan ℝ (e '' K₁) ⟨x, hx, rfl⟩
      rw [he'_on_span (e x) hex_span]
      have hsub : x - p ∈ vectorSpan ℝ K₁ := sub_mem_vectorSpan_of_mem_affineSpan hx_span hp_span
      have hL : (L ⟨x - p, hsub⟩ : F) = e x - e p := by
        change e.linear (x - p) = e x - e p
        simpa [vsub_eq_sub] using e.linear_apply_vsub x p
      have harg : (⟨e x - e p, sub_mem_vectorSpan_of_mem_affineSpan hex_span hep_span⟩ :
          vectorSpan ℝ (e '' K₁)) = L ⟨x - p, hsub⟩ := Subtype.ext hL.symm
      rw [harg, LinearEquiv.symm_apply_apply]
      simp only [add_sub_cancel]
    refine ⟨e', ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      rw [he'_on_span y₁ hy₁, he'_on_span y₂ hy₂] at hEq
      have h1 : (L.symm ⟨y₁ - e p, sub_mem_vectorSpan_of_mem_affineSpan hy₁ hep_span⟩ : E) =
          (L.symm ⟨y₂ - e p, sub_mem_vectorSpan_of_mem_affineSpan hy₂ hep_span⟩ : E) :=
        add_left_cancel hEq
      have h2 := L.symm.injective (Subtype.ext h1)
      have h3 : y₁ - e p = y₂ - e p := congrArg Subtype.val h2
      exact sub_left_injective h3
    · ext x
      constructor
      · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
        rwa [he'_left x' hx']
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, he'_left x hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨AffineMap.const ℝ F 0, by simp, by simp⟩

/-- Transitivity of affine equivalence of sets. -/
theorem isAffineEquivSet_trans {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K₁ : Set E} {K₂ : Set F} {K₃ : Set G}
    (h12 : IsAffineEquivSet K₁ K₂) (h23 : IsAffineEquivSet K₂ K₃) :
    IsAffineEquivSet K₁ K₃ := by
  rcases h12 with ⟨e₁, hinj₁, rfl⟩
  rcases h23 with ⟨e₂, hinj₂, rfl⟩
  refine ⟨e₂.comp e₁, ?_, Set.image_comp e₂ e₁ K₁⟩
  intro x₁ hx₁ x₂ hx₂ hEq
  have h1 : e₁ x₁ ∈ affineSpan ℝ (e₁ '' K₁) := apply_mem_affineSpan_image e₁ hx₁
  have h2 : e₁ x₂ ∈ affineSpan ℝ (e₁ '' K₁) := apply_mem_affineSpan_image e₁ hx₂
  exact hinj₁ hx₁ hx₂ (hinj₂ h1 h2 hEq)

/-- Reflexivity of affine equivalence of sets. -/
theorem isAffineEquivSet_refl {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) : IsAffineEquivSet K K :=
  ⟨AffineMap.id ℝ E, fun _ _ _ _ h => h, Set.image_id K⟩

/-- An affine map injective on `affineSpan ℝ K` maps `IsPolytope` to `IsPolytope`. -/
theorem isPolytope_image_of_affineMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hPoly : IsPolytope K) (e : E →ᵃ[ℝ] F) :
    IsPolytope (e '' K) := by
  classical
  rcases hPoly with ⟨S, rfl⟩
  refine ⟨S.image e, ?_⟩
  rw [Finset.coe_image, AffineMap.image_convexHull]

/-- Vertices correspond under an affine map injective on `affineSpan ℝ K`. -/
theorem isVertex_image_iff_of_injOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (e : E →ᵃ[ℝ] F) (hinj : Set.InjOn e (affineSpan ℝ K))
    {x : E} (hx : x ∈ K) :
    IsVertex (e '' K) (e x) ↔ IsVertex K x := by
  constructor
  · intro hv
    refine ⟨hx, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg' : e x ∈ openSegment ℝ (e y₁) (e y₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hcomb' := e.apply_lineMap y₁ y₂ b
      have h1 : a • y₁ + b • y₂ = AffineMap.lineMap y₁ y₂ b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      have h2 : a • e y₁ + b • e y₂ = AffineMap.lineMap (e y₁) (e y₂) b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      rw [h2, ← hcomb', ← h1, hcomb]
    have heq := hv.2 ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ hseg'
    exact hinj (subset_affineSpan ℝ K hy₁) (subset_affineSpan ℝ K hx) heq
  · intro hv
    refine ⟨⟨x, hx, rfl⟩, fun w₁ hw₁ w₂ hw₂ hseg => ?_⟩
    rcases hw₁ with ⟨y₁, hy₁, rfl⟩
    rcases hw₂ with ⟨y₂, hy₂, rfl⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb_mem : a • y₁ + b • y₂ ∈ affineSpan ℝ K := by
      have : a • y₁ + b • y₂ = AffineMap.lineMap y₁ y₂ b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      rw [this]
      exact AffineMap.lineMap_mem b (subset_affineSpan ℝ K hy₁) (subset_affineSpan ℝ K hy₂)
    have he_comb : e (a • y₁ + b • y₂) = a • e y₁ + b • e y₂ := by
      have h1 : a • y₁ + b • y₂ = AffineMap.lineMap y₁ y₂ b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      have h2 : a • e y₁ + b • e y₂ = AffineMap.lineMap (e y₁) (e y₂) b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      rw [h1, h2, e.apply_lineMap]
    have hxy : a • y₁ + b • y₂ = x :=
      hinj hcomb_mem (subset_affineSpan ℝ K hx) (he_comb.trans hcomb)
    have hy1x := hv.2 hy₁ hy₂ ⟨a, b, ha, hb, hab, hxy⟩
    rw [hy1x]

/-- `IsKLevel` is preserved under affine equivalence. -/
theorem isKLevel_of_isAffineEquivSet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {K₁ : Set E} {K₂ : Set F}
    (hEq : IsAffineEquivSet K₁ K₂) (hk : IsKLevel k K₁) :
    IsKLevel k K₂ := by
  rcases hEq with ⟨e, hinj, rfl⟩
  intro G' hG' φ' hφ'nn hG'_eq
  let φ : E →ᵃ[ℝ] ℝ := φ'.comp e
  let G : Set E := {x ∈ K₁ | φ x = 0}
  have hG_img : e '' G = G' := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩
      rw [hG'_eq]; exact ⟨⟨x, hxK, rfl⟩, hx0⟩
    · intro hy
      rw [hG'_eq] at hy
      rcases hy.1 with ⟨x, hxK, rfl⟩
      exact ⟨x, ⟨hxK, hy.2⟩, rfl⟩
  have hG_sub : G ⊆ K₁ := fun _ h => h.1
  have hG_ne : G.Nonempty := by
    obtain ⟨y, hy⟩ := hG'.2.1
    rw [← hG_img] at hy
    rcases hy with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have hG_neK : G ≠ K₁ := fun h => hG'.2.2.1 (by rw [← hG_img, h])
  have hinjG : Set.InjOn e (affineSpan ℝ G) :=
    hinj.mono (affineSpan_mono ℝ hG_sub)
  have hG_dim : affineDim G + 1 = affineDim K₁ := by
    have h1 := affineDim_image_of_injOn e hinjG
    have h2 := affineDim_image_of_injOn e hinj
    rw [hG_img] at h1
    have h3 := hG'.2.2.2.2
    omega
  have hG_facet : IsFacet K₁ G :=
    ⟨hG_sub, hG_ne, hG_neK, ⟨φ, fun x hx => hφ'nn (e x) ⟨x, hx, rfl⟩, rfl⟩, hG_dim⟩
  have hcard := hk G hG_facet φ (fun x hx => hφ'nn (e x) ⟨x, hx, rfl⟩) rfl
  have himg_eq : φ' '' {v | IsVertex (e '' K₁) v} = φ '' {v | IsVertex K₁ v} := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw.1 with ⟨x, hxK, rfl⟩
      exact ⟨x, (isVertex_image_iff_of_injOn e hinj hxK).mp hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, (isVertex_image_iff_of_injOn e hinj hx.1).mpr hx, rfl⟩
  rw [himg_eq]; exact hcard

/-- Every affine map injective on `affineSpan ℝ K` admits a global affine left inverse on `affineSpan ℝ K`. -/
theorem exists_affine_left_inv_of_injOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hKne : K.Nonempty) (e : E →ᵃ[ℝ] F) (hinj : Set.InjOn e (affineSpan ℝ K)) :
    ∃ e' : F →ᵃ[ℝ] E,
      Set.InjOn e' (affineSpan ℝ (e '' K)) ∧
      (∀ x ∈ affineSpan ℝ K, e' (e x) = x) ∧
      (∀ y ∈ affineSpan ℝ (e '' K), e (e' y) = y) := by
  classical
  obtain ⟨p, hp⟩ := hKne
  have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
  have hep_span : e p ∈ affineSpan ℝ (e '' K) := subset_affineSpan ℝ (e '' K) ⟨p, hp, rfl⟩
  let L := linearEquivVectorSpanOfInjOn e hinj
  obtain ⟨proj, hproj_eq⟩ := exists_linear_proj (vectorSpan ℝ (e '' K))
  let M : F →ₗ[ℝ] E := (vectorSpan ℝ K).subtype.comp (L.symm.toLinearMap.comp proj)
  let e' : F →ᵃ[ℝ] E := M.toAffineMap + AffineMap.const ℝ F (p - M (e p))
  have he'_apply : ∀ y : F, e' y = p + M (y - e p) := fun y => by
    change M y + (p - M (e p)) = p + M (y - e p)
    rw [map_sub]; abel
  have he'_on_span : ∀ (y : F) (hy : y ∈ affineSpan ℝ (e '' K)),
      e' y = p + (L.symm ⟨y - e p, sub_mem_vectorSpan_of_mem_affineSpan hy hep_span⟩ : E) := by
    intro y hy
    rw [he'_apply]
    have hsub : y - e p ∈ vectorSpan ℝ (e '' K) := sub_mem_vectorSpan_of_mem_affineSpan hy hep_span
    have hproj : proj (y - e p) = ⟨y - e p, hsub⟩ := hproj_eq ⟨y - e p, hsub⟩
    simp only [M, LinearMap.comp_apply, Submodule.coe_subtype, hproj, LinearEquiv.coe_toLinearMap]
  refine ⟨e', ?_, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hEq
    rw [he'_on_span y₁ hy₁, he'_on_span y₂ hy₂] at hEq
    have h1 : (L.symm ⟨y₁ - e p, sub_mem_vectorSpan_of_mem_affineSpan hy₁ hep_span⟩ : E) =
        (L.symm ⟨y₂ - e p, sub_mem_vectorSpan_of_mem_affineSpan hy₂ hep_span⟩ : E) :=
      add_left_cancel hEq
    exact sub_left_injective (congrArg Subtype.val (L.symm.injective (Subtype.ext h1)))
  · intro x hx
    have hex : e x ∈ affineSpan ℝ (e '' K) := apply_mem_affineSpan_image e hx
    rw [he'_on_span (e x) hex]
    have hsub : x - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan hx hp_span
    have hL : (L ⟨x - p, hsub⟩ : F) = e x - e p := by
      change e.linear (x - p) = e x - e p
      simpa [vsub_eq_sub] using e.linear_apply_vsub x p
    have harg : (⟨e x - e p, sub_mem_vectorSpan_of_mem_affineSpan hex hep_span⟩ :
        vectorSpan ℝ (e '' K)) = L ⟨x - p, hsub⟩ := Subtype.ext hL.symm
    rw [harg, LinearEquiv.symm_apply_apply]
    simp only [add_sub_cancel]
  · intro y hy
    rw [he'_on_span y hy]
    set v := L.symm ⟨y - e p, sub_mem_vectorSpan_of_mem_affineSpan hy hep_span⟩
    have hv : e (p + (v : E)) = e p + e.linear (v : E) := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd p (v : E)
    rw [hv]
    have hLv : e.linear (v : E) = (L v : F) := rfl
    rw [hLv, LinearEquiv.apply_symm_apply]
    simp only [add_sub_cancel]

/-- Any zonotope can be represented with nonzero, pairwise non-parallel generators. -/
private lemma isZonotope_reduced {K : Set E} (hZ : IsZonotope K) :
    ∃ (c : E) (m : ℕ) (e : Fin m → E),
      K = {x : E | ∃ t : Fin m → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = c + ∑ i, t i • e i} ∧
      (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ r : ℝ, e j ≠ r • e i) := by
  classical
  rcases hZ with ⟨c₀, n₀, g₀, hK₀⟩
  suffices ∀ n : ℕ, ∀ (c : E) (g : Fin n → E),
      K = {x : E | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = c + ∑ i, t i • g i} →
      ∃ (c' : E) (m : ℕ) (e : Fin m → E),
        K = {x : E | ∃ t : Fin m → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = c' + ∑ i, t i • e i} ∧
        (∀ i, e i ≠ 0) ∧
        (∀ i j, i ≠ j → ∀ r : ℝ, e j ≠ r • e i) from this n₀ c₀ g₀ hK₀
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c g hK
    by_cases hzero : ∃ i₀ : Fin n, g i₀ = 0
    · rcases hzero with ⟨i₀, hi₀⟩
      cases n with
      | zero => exact Fin.elim0 i₀
      | succ n' =>
        let g' : Fin n' → E := fun k => g (i₀.succAbove k)
        refine ih n' (Nat.lt_succ_self n') c g' ?_
        rw [hK]; ext x; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨fun k => t (i₀.succAbove k), fun k => ht _, ?_⟩
          rw [Fin.sum_univ_succAbove _ i₀, hi₀, smul_zero, zero_add]
        · rintro ⟨t', ht', rfl⟩
          refine ⟨i₀.insertNth 0 t', fun i => ?_, ?_⟩
          · refine Fin.succAboveCases i₀ ?_ ?_ i
            · simp only [Fin.insertNth_apply_same]; exact ⟨le_rfl, zero_le_one⟩
            · intro k; simp only [Fin.insertNth_apply_succAbove]; exact ht' k
          · rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same, hi₀, smul_zero, zero_add]
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fin.insertNth_apply_succAbove]
    · push Not at hzero
      by_cases hpar : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ ∃ r : ℝ, g j₀ = r • g i₀
      · rcases hpar with ⟨i₀, j₀, hij, r, hr_eq⟩
        cases n with
        | zero => exact Fin.elim0 i₀
        | succ n' =>
          obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hij
          by_cases hr_nn : 0 ≤ r
          · let g' : Fin n' → E := fun k =>
              if k = i₁ then (1 + r) • g i₀ else g (j₀.succAbove k)
            refine ih n' (Nat.lt_succ_self n') c g' ?_
            rw [hK]; ext x; simp only [Set.mem_setOf_eq]
            have h1r_pos : 0 < 1 + r := by linarith
            constructor
            · rintro ⟨t, ht, rfl⟩
              refine ⟨fun k => if k = i₁ then (t i₀ + r * t j₀) / (1 + r) else t (j₀.succAbove k),
                fun k => ?_, ?_⟩
              · by_cases hk : k = i₁
                · simp only [hk, ↓reduceIte]
                  constructor
                  · exact div_nonneg (by nlinarith [(ht i₀).1, (ht j₀).1]) (le_of_lt h1r_pos)
                  · rw [div_le_one h1r_pos]; nlinarith [(ht i₀).2, (ht j₀).2]
                · simp only [hk, ↓reduceIte]; exact ht _
              · congr 1
                rw [Fin.sum_univ_succAbove _ j₀]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
                rw [← Finset.add_sum_erase _ (fun k => (if k = i₁ then (t i₀ + r * t j₀) / (1 + r) else t (j₀.succAbove k)) • g' k) (Finset.mem_univ i₁)]
                have hrest : ∑ k ∈ Finset.univ.erase i₁, t (j₀.succAbove k) • g (j₀.succAbove k) =
                    ∑ k ∈ Finset.univ.erase i₁,
                      (if k = i₁ then (t i₀ + r * t j₀) / (1 + r) else t (j₀.succAbove k)) • g' k :=
                  Finset.sum_congr rfl fun k hk => by
                    have hne : k ≠ i₁ := Finset.ne_of_mem_erase hk
                    simp only [hne, ↓reduceIte, g']
                rw [hrest, ← add_assoc]
                congr 1
                simp only [↓reduceIte, g', hi₁, hr_eq, smul_smul]
                rw [div_mul_cancel₀ _ (ne_of_gt h1r_pos)]
                module
            · rintro ⟨t', ht', rfl⟩
              refine ⟨j₀.insertNth (t' i₁) t', fun i => ?_, ?_⟩
              · refine Fin.succAboveCases j₀ ?_ ?_ i
                · simp only [Fin.insertNth_apply_same]; exact ht' i₁
                · intro k; simp only [Fin.insertNth_apply_succAbove]; exact ht' k
              · congr 1
                rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same]
                simp_rw [Fin.insertNth_apply_succAbove]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
                rw [← Finset.add_sum_erase _ (fun k => t' k • g (j₀.succAbove k)) (Finset.mem_univ i₁)]
                have hrest : ∑ k ∈ Finset.univ.erase i₁, t' k • g' k =
                    ∑ k ∈ Finset.univ.erase i₁, t' k • g (j₀.succAbove k) :=
                  Finset.sum_congr rfl fun k hk => by
                    have hne : k ≠ i₁ := Finset.ne_of_mem_erase hk
                    simp only [g', hne, ↓reduceIte]
                rw [hrest, ← add_assoc]
                congr 1
                simp only [g', ↓reduceIte, hi₁, hr_eq, smul_smul]
                module
          · push Not at hr_nn
            let g' : Fin n' → E := fun k =>
              if k = i₁ then (1 - r) • g i₀ else g (j₀.succAbove k)
            refine ih n' (Nat.lt_succ_self n') (c + g j₀) g' ?_
            rw [hK]; ext x; simp only [Set.mem_setOf_eq]
            have h1r_pos : 0 < 1 - r := by linarith
            constructor
            · rintro ⟨t, ht, rfl⟩
              refine ⟨fun k => if k = i₁ then (t i₀ + (-r) * (1 - t j₀)) / (1 - r) else t (j₀.succAbove k),
                fun k => ?_, ?_⟩
              · by_cases hk : k = i₁
                · simp only [hk, ↓reduceIte]
                  constructor
                  · exact div_nonneg (by nlinarith [(ht i₀).1, (ht j₀).2]) (le_of_lt h1r_pos)
                  · rw [div_le_one h1r_pos]; nlinarith [(ht i₀).2, (ht j₀).1]
                · simp only [hk, ↓reduceIte]; exact ht _
              · rw [Fin.sum_univ_succAbove _ j₀]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
                rw [← Finset.add_sum_erase _ (fun k => (if k = i₁ then (t i₀ + (-r) * (1 - t j₀)) / (1 - r) else t (j₀.succAbove k)) • g' k) (Finset.mem_univ i₁)]
                have hrest : ∑ k ∈ Finset.univ.erase i₁, t (j₀.succAbove k) • g (j₀.succAbove k) =
                    ∑ k ∈ Finset.univ.erase i₁,
                      (if k = i₁ then (t i₀ + (-r) * (1 - t j₀)) / (1 - r) else t (j₀.succAbove k)) • g' k :=
                  Finset.sum_congr rfl fun k hk => by
                    have hne : k ≠ i₁ := Finset.ne_of_mem_erase hk
                    simp only [hne, ↓reduceIte, g']
                rw [hrest]
                simp only [↓reduceIte, g', hi₁, hr_eq, smul_smul]
                rw [div_mul_cancel₀ _ (ne_of_gt h1r_pos)]
                module
            · rintro ⟨t', ht', rfl⟩
              refine ⟨j₀.insertNth (1 - t' i₁) t', fun i => ?_, ?_⟩
              · refine Fin.succAboveCases j₀ ?_ ?_ i
                · simp only [Fin.insertNth_apply_same]
                  exact ⟨sub_nonneg.mpr (ht' i₁).2, by linarith [(ht' i₁).1]⟩
                · intro k; simp only [Fin.insertNth_apply_succAbove]; exact ht' k
              · rw [Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same]
                simp_rw [Fin.insertNth_apply_succAbove]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
                rw [← Finset.add_sum_erase _ (fun k => t' k • g (j₀.succAbove k)) (Finset.mem_univ i₁)]
                have hrest : ∑ k ∈ Finset.univ.erase i₁, t' k • g' k =
                    ∑ k ∈ Finset.univ.erase i₁, t' k • g (j₀.succAbove k) :=
                  Finset.sum_congr rfl fun k hk => by
                    have hne : k ≠ i₁ := Finset.ne_of_mem_erase hk
                    simp only [g', hne, ↓reduceIte]
                rw [hrest]
                simp only [g', ↓reduceIte, hi₁, hr_eq, smul_smul]
                module
      · push Not at hpar
        exact ⟨c, n, g, hK, hzero, hpar⟩

/-- Linear equivalence between `ℝ^{k-1}` and `diagCubeQuotientSpace k` for `k ≥ 1`. -/
noncomputable def diagCubeQuotientEquiv (k : ℕ) (hk : 1 ≤ k) :
    (Fin (k - 1) → ℝ) ≃ₗ[ℝ] diagCubeQuotientSpace k :=
  LinearEquiv.ofLinear
    { toFun := fun w => (diagLine k).mkQ (fun q : Fin k => if h : q.val < k - 1 then w ⟨q.val, h⟩ else 0)
      map_add' := fun w₁ w₂ => by
        rw [← map_add]; congr 1; ext q
        by_cases h : q.val < k - 1 <;> simp [h]
      map_smul' := fun c w => by
        rw [← map_smul]; congr 1; ext q
        by_cases h : q.val < k - 1 <;> simp [h] }
    ((diagLine k).liftQ
      { toFun := fun z p => z ⟨p.val, by omega⟩ - z ⟨k - 1, by omega⟩
        map_add' := fun z₁ z₂ => by ext p; simp; ring
        map_smul' := fun c z => by ext p; simp; ring }
      (by
        intro z hz
        rw [LinearMap.mem_ker]
        rw [diagLine, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        ext p; simp))
    (LinearMap.ext fun z => by
      refine Submodule.Quotient.induction_on _ z fun y => ?_
      change (diagLine k).mkQ (fun q : Fin k =>
        if h : q.val < k - 1 then y ⟨q.val, by omega⟩ - y ⟨k - 1, by omega⟩ else 0) = (diagLine k).mkQ y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      rw [diagLine, Submodule.mem_span_singleton]
      refine ⟨-y ⟨k - 1, by omega⟩, ?_⟩
      ext q
      by_cases h : q.val < k - 1
      · simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, h, ↓reduceDIte]
        have hq : (⟨q.val, by omega⟩ : Fin k) = q := Fin.ext rfl
        rw [hq]; ring
      · have hq : q = ⟨k - 1, by omega⟩ := Fin.ext (by change q.val = k - 1; have := q.isLt; omega)
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply, h, ↓reduceDIte, hq,
          lt_irrefl (k - 1), zero_sub])
    (LinearMap.ext fun w => funext fun p => by
      change (if h : p.val < k - 1 then w ⟨p.val, h⟩ else 0) -
        (if h : k - 1 < k - 1 then w ⟨k - 1, h⟩ else 0) = w p
      simp [p.isLt])

/-- Image of `diagCubeQuotient k` under `(diagCubeQuotientEquiv k hk).symm`. -/
theorem diagCubeQuotientEquiv_symm_image (k : ℕ) (hk : 1 ≤ k) :
    (diagCubeQuotientEquiv k hk).symm '' diagCubeQuotient k =
      {w : Fin (k - 1) → ℝ | ∃ (t : Fin (k - 1) → ℝ) (s : ℝ),
        (∀ p, t p ∈ Set.Icc (0 : ℝ) 1) ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ w = fun p => t p - s} := by
  ext w
  simp only [Set.mem_image, diagCubeQuotient, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun p => y ⟨p.val, by omega⟩, y ⟨k - 1, by omega⟩, fun p => hy _, hy _, ?_⟩
    ext p; rfl
  · rintro ⟨t, s, ht, hs, rfl⟩
    let y : Fin k → ℝ := fun q => if h : q.val < k - 1 then t ⟨q.val, h⟩ else s
    refine ⟨(diagLine k).mkQ y, ⟨y, fun q => ?_, rfl⟩, ?_⟩
    · by_cases h : q.val < k - 1
      · simp [y, h]; exact ht _
      · simp [y, h]; exact hs
    · ext p
      change y ⟨p.val, by omega⟩ - y ⟨k - 1, by omega⟩ = t p - s
      simp [y, p.isLt]

/-- **Lemma 4.3, part 2 (`\label{lem:blocks}`):** Every positive-dimensional three-level polytope
whose two-faces are all centrally symmetric is affinely equivalent to `[0, 1]^a × ∏ Z_{k_ℓ}`
(`k_ℓ ≥ 3`). -/
theorem lemma_4_3_blocks {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K) (hSym : ∀ F, IsTwoFace K F → IsCentrallySymmetric F) :
    ∃ (a : ℕ) (ks : List ℕ), 1 ≤ a + ks.length ∧ (∀ k ∈ ks, 3 ≤ k) ∧
      IsAffineEquivSet K (vgProduct a 0 ks) := by
  classical
  have hZ : IsZonotope K := lemma_4_3_zonotope hPoly hd hSym
  obtain ⟨c, m, e, hK_zono, he_ne, he_npar⟩ := isZonotope_reduced hZ
  -- Step 1: vectorSpan ℝ K = span ℝ (range e), extract a basis of size d = affineDim K
  have hc_mem : c ∈ K := by
    rw [hK_zono]; exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hce_mem : ∀ i : Fin m, c + e i ∈ K := fun i => by
    rw [hK_zono]
    refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  have he_in_W : ∀ i : Fin m, e i ∈ vectorSpan ℝ K := fun i => by
    have := vsub_mem_vectorSpan ℝ (hce_mem i) hc_mem
    simpa [vsub_eq_sub] using this
  let W : Submodule ℝ E := vectorSpan ℝ K
  let d : ℕ := affineDim K
  have hd_finrank : Module.finrank ℝ W = d := rfl
  let eW : Fin m → W := fun i => ⟨e i, he_in_W i⟩
  have hspan_eW : Submodule.span ℝ (Set.range eW) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨w, hw⟩ _
    have hK_sub : vectorSpan ℝ K ≤ Submodule.span ℝ (Set.range e) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [hK_zono] at hx hy
      rcases hx with ⟨tx, _, rfl⟩
      rcases hy with ⟨ty, _, rfl⟩
      have hsub : (c + ∑ i, tx i • e i) - (c + ∑ i, ty i • e i) =
          ∑ i : Fin m, (tx i - ty i) • e i := by
        simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
      change (c + ∑ i, tx i • e i) - (c + ∑ i, ty i • e i) ∈ Submodule.span ℝ (Set.range e)
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hw_span : w ∈ Submodule.span ℝ (Set.range e) := hK_sub hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_span ⊢
    rcases hw_span with ⟨coeff, hcoeff⟩
    refine ⟨coeff, Subtype.ext ?_⟩
    simpa [eW] using hcoeff
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℝ (Set.range eW)
  rw [hspan_eW] at hI_span
  let bI : Module.Basis I ℝ W := Module.Basis.mk hI_li (by
    rw [Subtype.range_coe_subtype]; change ⊤ ≤ Submodule.span ℝ I; rw [hI_span])
  have hI_fin : I.Finite := (Set.finite_range eW).subset hI_sub
  letI : Fintype I := hI_fin.fintype
  have hcardI : Fintype.card I = d := by
    rw [← Module.finrank_eq_card_basis bI]; exact hd_finrank
  let eqI : Fin d ≃ I := (finCongr hcardI.symm).trans (Fintype.equivFin I).symm
  let bW : Module.Basis (Fin d) ℝ W := bI.reindex eqI.symm
  have hbW_in_range : ∀ j : Fin d, ∃ i : Fin m, eW i = bW j := fun j => by
    have hmem : (eqI j : W) ∈ Set.range eW := hI_sub (eqI j).2
    rcases hmem with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simpa [bW, bI] using hi
  let idx : Fin d → Fin m := fun j => (hbW_in_range j).choose
  have hidx_eq : ∀ j : Fin d, eW (idx j) = bW j := fun j => (hbW_in_range j).choose_spec
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h => by
    have h1 : bW j₁ = bW j₂ := by rw [← hidx_eq j₁, ← hidx_eq j₂, h]
    exact bW.injective h1
  -- Step 2: Transport K to K' ⊆ Fin d → ℝ via affine equivalence ψ
  let L : W ≃ₗ[ℝ] (Fin d → ℝ) := bW.equivFun
  obtain ⟨projW, hprojW_eq⟩ := exists_linear_proj W
  let M : E →ₗ[ℝ] (Fin d → ℝ) := L.toLinearMap.comp projW
  let ψ : E →ᵃ[ℝ] (Fin d → ℝ) := M.toAffineMap - AffineMap.const ℝ E (M c)
  have hψ_apply : ∀ x : E, ψ x = M (x - c) := fun x => by
    change M x - M c = M (x - c); rw [map_sub]
  have hψ_on_span : ∀ (x : E) (hx : x ∈ affineSpan ℝ K),
      ψ x = L ⟨x - c, sub_mem_vectorSpan_of_mem_affineSpan hx (subset_affineSpan ℝ K hc_mem)⟩ := by
    intro x hx
    rw [hψ_apply]
    have hsub : x - c ∈ W := sub_mem_vectorSpan_of_mem_affineSpan hx (subset_affineSpan ℝ K hc_mem)
    have hproj : projW (x - c) = ⟨x - c, hsub⟩ := hprojW_eq ⟨x - c, hsub⟩
    simp only [M, LinearMap.comp_apply, hproj, LinearEquiv.coe_toLinearMap]
  have hψ_inj : Set.InjOn ψ (affineSpan ℝ K) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hψ_on_span x₁ hx₁, hψ_on_span x₂ hx₂] at hEq
    have h1 := congrArg Subtype.val (L.injective hEq)
    exact sub_left_injective h1
  let K' : Set (Fin d → ℝ) := ψ '' K
  have hEquiv_KK' : IsAffineEquivSet K K' := ⟨ψ, hψ_inj, rfl⟩
  have hK'_3 : IsThreeLevel K' := isKLevel_of_isAffineEquivSet hEquiv_KK' h3
  have hK'_dim : affineDim K' = d := affineDim_image_of_injOn ψ hψ_inj
  let v : Fin m → (Fin d → ℝ) := fun i => L (eW i)
  have hv_idx : ∀ j : Fin d, v (idx j) = Pi.single j (1 : ℝ) := fun j => by
    ext k
    simp only [v, hidx_eq, L, Module.Basis.equivFun_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hv_ne : ∀ i : Fin m, v i ≠ 0 := fun i h0 =>
    he_ne i (congrArg Subtype.val (L.injective (by simpa [v] using h0)))
  have hv_npar : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → ∀ r : ℝ, v i₂ ≠ r • v i₁ := fun i₁ i₂ hne r hr => by
    have h1 : eW i₂ = r • eW i₁ := L.injective (by simpa [v, map_smul] using hr)
    exact he_npar i₁ i₂ hne r (congrArg Subtype.val h1)
  have hK'_zono : K' = {x : Fin d → ℝ | ∃ t : Fin m → ℝ,
      (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, t i • v i} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : y ∈ K := hy
      rw [hψ_on_span y (subset_affineSpan ℝ K hy)]
      rw [hK_zono] at hy
      rcases hy with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      have hsub : (⟨c + ∑ i, t i • e i - c,
          sub_mem_vectorSpan_of_mem_affineSpan (subset_affineSpan ℝ K hmem)
            (subset_affineSpan ℝ K hc_mem)⟩ : W) = ∑ i : Fin m, t i • eW i := by
        ext; simp [eW]
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨c + ∑ i, t i • e i, ?_, ?_⟩
      · rw [hK_zono]; exact ⟨t, ht, rfl⟩
      · have hmem : c + ∑ i, t i • e i ∈ K := by rw [hK_zono]; exact ⟨t, ht, rfl⟩
        rw [hψ_on_span _ (subset_affineSpan ℝ K hmem)]
        have hsub : (⟨c + ∑ i, t i • e i - c,
            sub_mem_vectorSpan_of_mem_affineSpan (subset_affineSpan ℝ K hmem)
              (subset_affineSpan ℝ K hc_mem)⟩ : W) = ∑ i : Fin m, t i • eW i := by
          ext; simp [eW]
        rw [hsub, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
  -- Step 3: Generic functional vertex generator on K'
  have hvert_of_gen : ∀ (ξ : (Fin d → ℝ) →ₗ[ℝ] ℝ), (∀ i : Fin m, ξ (v i) ≠ 0) →
      IsVertex K' (∑ i : Fin m, (if 0 < ξ (v i) then (1 : ℝ) else 0) • v i) := by
    intro ξ hξ_ne
    set x₀ : Fin d → ℝ := ∑ i : Fin m, (if 0 < ξ (v i) then (1 : ℝ) else 0) • v i
    have hx₀_mem : x₀ ∈ K' := by
      rw [hK'_zono]
      exact ⟨fun i => if 0 < ξ (v i) then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, rfl⟩
    have huniq : ∀ y ∈ K', ξ y ≤ ξ x₀ ∧ (ξ y = ξ x₀ → y = x₀) := by
      intro y hy
      rw [hK'_zono] at hy
      rcases hy with ⟨t, ht, rfl⟩
      have hterm : ∀ i : Fin m, t i * ξ (v i) ≤ (if 0 < ξ (v i) then (1 : ℝ) else 0) * ξ (v i) := by
        intro i
        by_cases hp : 0 < ξ (v i)
        · simp only [hp, ↓reduceIte, one_mul]; nlinarith [(ht i).2]
        · have hn : ξ (v i) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hξ_ne i)
          simp only [hp, ↓reduceIte, zero_mul]; nlinarith [(ht i).1]
      have hle : ξ (∑ i, t i • v i) ≤ ξ x₀ := by
        simp only [x₀, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_le_sum fun i _ => hterm i
      refine ⟨hle, fun hEq => ?_⟩
      simp only [x₀, map_sum, map_smul, smul_eq_mul] at hEq
      have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          t i * ξ (v i) = (if 0 < ξ (v i) then (1 : ℝ) else 0) * ξ (v i) :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hterm i)).mp hEq
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := mul_right_cancel₀ (hξ_ne i) (hterm_eq i (Finset.mem_univ i))
      rw [hi]
    refine ⟨hx₀_mem, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    rcases hseg with ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have h1 := (huniq y₁ hy₁).1
    have h2 := (huniq y₂ hy₂).1
    have hEq : r₁ * ξ y₁ + r₂ * ξ y₂ = ξ x₀ := by
      have := congrArg ξ hcomb
      simpa [map_add, map_smul, smul_eq_mul] using this
    have h1eq : ξ y₁ = ξ x₀ := by
      have hdiff : r₁ * (ξ x₀ - ξ y₁) + r₂ * (ξ x₀ - ξ y₂) = 0 := by
        calc r₁ * (ξ x₀ - ξ y₁) + r₂ * (ξ x₀ - ξ y₂)
            = (r₁ + r₂) * ξ x₀ - (r₁ * ξ y₁ + r₂ * ξ y₂) := by ring
          _ = 0 := by rw [hr12, one_mul, hEq, sub_self]
      nlinarith
    exact (huniq y₁ hy₁).2 h1eq
  -- Step 4: Every coordinate functional proj j exposes a facet of K', so takes ≤ 3 values on V(K')
  have hproj_three : ∀ j : Fin d,
      ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}).ncard ≤ 3 := by
    intro j
    let Mj : ℝ := ∑ i : Fin m, if 0 < v i j then v i j else 0
    let φj : (Fin d → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin d → ℝ) Mj - (LinearMap.proj j).toAffineMap
    have hφj_nn : ∀ x ∈ K', 0 ≤ φj x := by
      intro x hx
      rw [hK'_zono] at hx
      rcases hx with ⟨t, ht, rfl⟩
      change 0 ≤ Mj - (∑ i : Fin m, t i • v i) j
      rw [Finset.sum_apply]
      have hle : ∑ i : Fin m, (t i • v i) j ≤ Mj := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hp : 0 < v i j
        · simp only [hp, ↓reduceIte]; nlinarith [(ht i).2]
        · simp only [hp, ↓reduceIte]; nlinarith [(ht i).1]
      linarith
    let Fj : Set (Fin d → ℝ) := {x ∈ K' | φj x = 0}
    let x₀ : Fin d → ℝ := ∑ i : Fin m, (if 0 < v i j then (1 : ℝ) else 0) • v i
    have hx₀_Fj : x₀ ∈ Fj := by
      refine ⟨?_, ?_⟩
      · rw [hK'_zono]
        exact ⟨fun i => if 0 < v i j then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, rfl⟩
      · change Mj - x₀ j = 0
        have hx₀j : x₀ j = Mj := by
          simp only [x₀, Mj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        linarith
    have hFj_neK : Fj ≠ K' := by
      intro hEq
      let x₁ : Fin d → ℝ := ∑ i : Fin m, (if i = idx j then 0 else if 0 < v i j then (1 : ℝ) else 0) • v i
      have hx₁_K' : x₁ ∈ K' := by
        rw [hK'_zono]
        refine ⟨fun i => if i = idx j then 0 else if 0 < v i j then 1 else 0, fun i => ?_, rfl⟩
        dsimp only; split_ifs <;> norm_num
      have hx₁_Fj : x₁ ∈ Fj := hEq ▸ hx₁_K'
      have h0 : Mj - x₁ j = 0 := hx₁_Fj.2
      have hdiff : x₀ j - x₁ j = 1 := by
        simp only [x₀, x₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single (idx j)]
        · have hvjj : v (idx j) j = 1 := by rw [hv_idx, Pi.single_eq_same]
          simp [hvjj]
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hx₀j : x₀ j = Mj := by
        have := hx₀_Fj.2; change Mj - x₀ j = 0 at this; linarith
      linarith
    have hFj_dim : affineDim Fj + 1 = affineDim K' := by
      have hle_ker : vectorSpan ℝ Fj ≤ LinearMap.ker (LinearMap.proj (R := ℝ) j) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro u ⟨a, ha, b, hb, rfl⟩
        change (a - b) j = 0
        have ha0 : Mj - a j = 0 := ha.2
        have hb0 : Mj - b j = 0 := hb.2
        simp only [Pi.sub_apply]; linarith
      have hge_ker : LinearMap.ker (LinearMap.proj (R := ℝ) j) ≤ vectorSpan ℝ Fj := by
        intro u hu
        rw [LinearMap.mem_ker] at hu
        have hu_sum : u = ∑ k : Fin d, u k • Pi.single k (1 : ℝ) := by
          ext p; simp [Finset.sum_apply, Pi.single_apply]
        rw [hu_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; have huk : u k = 0 := hu; simp [huk]
        · refine Submodule.smul_mem _ _ ?_
          have hvkj : v (idx k) j = 0 := by rw [hv_idx, Pi.single_eq_of_ne (Ne.symm hkj)]
          let xk : Fin d → ℝ :=
            ∑ i : Fin m, (if i = idx k then (1 : ℝ) else if 0 < v i j then 1 else 0) • v i
          have hxk_Fj : xk ∈ Fj := by
            refine ⟨?_, ?_⟩
            · rw [hK'_zono]
              refine ⟨fun i => if i = idx k then 1 else if 0 < v i j then 1 else 0,
                fun i => by dsimp only; split_ifs <;> norm_num, rfl⟩
            · change Mj - xk j = 0
              have hxk_j : xk j = Mj := by
                simp only [xk, Mj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hik : i = idx k
                · subst hik; simp [hvkj]
                · simp only [hik, ↓reduceIte]; split_ifs <;> simp
              linarith
          have hsub : xk -ᵥ x₀ = Pi.single k (1 : ℝ) := by
            rw [vsub_eq_sub, ← hv_idx k]
            simp only [xk, x₀, ← Finset.sum_sub_distrib, ← sub_smul]
            rw [Finset.sum_eq_single (idx k)]
            · simp [hvkj]
            · intro i _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← hsub]
          exact vsub_mem_vectorSpan ℝ hxk_Fj hx₀_Fj
      have hVeq : vectorSpan ℝ Fj = LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) :=
        le_antisymm hle_ker hge_ker
      have hker_dim : Module.finrank ℝ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)) + 1 = d := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
        have hsurj : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro r; exact ⟨Pi.single j r, by simp⟩
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
        omega
      rw [hK'_dim]
      change Module.finrank ℝ (vectorSpan ℝ Fj) + 1 = d
      rw [hVeq]; exact hker_dim
    have hFj_facet : IsFacet K' Fj :=
      ⟨fun _ h => h.1, ⟨x₀, hx₀_Fj⟩, hFj_neK, ⟨φj, hφj_nn, rfl⟩, hFj_dim⟩
    have h3j := hK'_3 Fj hFj_facet φj hφj_nn rfl
    have hinj_sub : Function.Injective (fun r : ℝ => Mj - r) := fun a b h => by linarith
    have himg : φj '' {x | IsVertex K' x} = (fun r => Mj - r) '' ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}) := by
      rw [← Set.image_comp]; rfl
    rw [himg, Set.ncard_image_of_injective _ hinj_sub] at h3j
    exact h3j
  -- Step 5: For every coordinate j, at most 2 generators have v i j ≠ 0, and any non-basis one has |v i j| = 1
  let S : Fin d → Finset (Fin m) := fun j => Finset.univ.filter (fun i : Fin m => v i j ≠ 0)
  have hS_props : ∀ j : Fin d, (S j).card ≤ 2 ∧ ∀ i ∈ S j, |v i j| = 1 := by
    intro j
    let dot : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u =>
          { toFun := fun x => ∑ k : Fin d, u k * x k
            map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
        map_add' := fun u₁ u₂ => by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r u => by ext x; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
    have hker_ne_top : ∀ w : Fin d → ℝ, w ≠ 0 →
        LinearMap.ker (LinearMap.flip dot w) ≠ ⊤ := fun w hw htop => by
      have h1 : dot w w = 0 := by
        have := (eq_top_iff.mp htop) (Submodule.mem_top (x := w))
        simpa [LinearMap.mem_ker] using this
      have hsum : ∑ k : Fin d, w k * w k = 0 := h1
      have h0 : ∀ k ∈ (Finset.univ : Finset (Fin d)), w k * w k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (w k)).mp hsum
      apply hw; ext k
      exact mul_self_eq_zero.mp (h0 k (Finset.mem_univ k))
    let H1 : Finset (Submodule ℝ (Fin d → ℝ)) :=
      Finset.univ.image fun i : Fin m => LinearMap.ker (LinearMap.flip dot (v i))
    let H2 : Finset (Submodule ℝ (Fin d → ℝ)) :=
      ((S j ×ˢ S j).filter fun p => p.1 ≠ p.2).image fun p =>
        LinearMap.ker (LinearMap.flip dot ((v p.2 j) • v p.1 - (v p.1 j) • v p.2))
    have hH_ne : ∀ M ∈ H1 ∪ H2, M ≠ ⊤ := by
      intro M hM
      rcases Finset.mem_union.mp hM with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        exact hker_ne_top (v i) (hv_ne i)
      · rcases Finset.mem_image.mp h2 with ⟨⟨i₁, i₂⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
        rcases Finset.mem_product.mp hprod with ⟨hi₁, hi₂⟩
        have h1ne : v i₁ j ≠ 0 := (Finset.mem_filter.mp hi₁).2
        have hw_ne : (v i₂ j) • v i₁ - (v i₁ j) • v i₂ ≠ 0 := by
          intro h0
          have hEq : (v i₁ j) • v i₂ = (v i₂ j) • v i₁ := (sub_eq_zero.mp h0).symm
          have hpar : v i₂ = (v i₂ j / v i₁ j) • v i₁ := by
            have := congrArg (fun x => (v i₁ j)⁻¹ • x) hEq
            simp only [smul_smul, inv_mul_cancel₀ h1ne, one_smul] at this
            simpa [div_eq_inv_mul] using this
          exact hv_npar i₁ i₂ hne (v i₂ j / v i₁ j) hpar
        exact hker_ne_top _ hw_ne
    obtain ⟨u, _, huH⟩ := exists_mem_open_avoid_subspaces isOpen_univ Set.univ_nonempty (H1 ∪ H2) hH_ne
    let η : (Fin d → ℝ) →ₗ[ℝ] ℝ := dot u
    have hη_ne : ∀ i : Fin m, η (v i) ≠ 0 := fun i h0 =>
      huH _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        (LinearMap.mem_ker.mpr h0)
    let τ : Fin m → ℝ := fun i => -(η (v i)) / v i j
    have hτ_inj : ∀ i₁ ∈ S j, ∀ i₂ ∈ S j, τ i₁ = τ i₂ → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ hEq
      by_contra hne
      have h1ne : v i₁ j ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have h2ne : v i₂ j ≠ 0 := (Finset.mem_filter.mp hi₂).2
      have hcross : (v i₂ j) * η (v i₁) - (v i₁ j) * η (v i₂) = 0 := by
        simp only [τ] at hEq
        have := (div_eq_div_iff h1ne h2ne).mp hEq
        linarith
      have hker : η ((v i₂ j) • v i₁ - (v i₁ j) • v i₂) = 0 := by
        simpa [map_sub, map_smul, smul_eq_mul] using hcross
      exact huH _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, hne⟩, rfl⟩))
        (LinearMap.mem_ker.mpr hker)
    let mj : ℝ := ∑ i : Fin m, if v i j < 0 then v i j else 0
    -- Key formula: for any s ∉ τ '' S j, (x_{s • proj j + η}) j = mj + ∑_{i ∈ S j, τ i < s} |v i j|
    have hval_mem : ∀ (η' : (Fin d → ℝ) →ₗ[ℝ] ℝ), (∀ i, η' (v i) ≠ 0) →
        ∀ s : ℝ, (∀ i ∈ S j, s ≠ -(η' (v i)) / v i j) →
        mj + ∑ i ∈ (S j).filter (fun i => -(η' (v i)) / v i j < s), |v i j| ∈
          (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
      intro η' hη'_ne s hs
      let ξ : (Fin d → ℝ) →ₗ[ℝ] ℝ := s • LinearMap.proj j + η'
      have hξ_ne : ∀ i : Fin m, ξ (v i) ≠ 0 := fun i => by
        by_cases hi : i ∈ S j
        · have hvne : v i j ≠ 0 := (Finset.mem_filter.mp hi).2
          intro h0
          have h1 : s * v i j + η' (v i) = 0 := h0
          exact hs i hi (eq_div_of_mul_eq hvne (by linarith))
        · have hv0 : v i j = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          change s * v i j + η' (v i) ≠ 0
          rw [hv0, mul_zero, zero_add]; exact hη'_ne i
      refine ⟨∑ i : Fin m, (if 0 < ξ (v i) then (1 : ℝ) else 0) • v i, hvert_of_gen ξ hξ_ne, ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mj]
      have hsum_filter : ∑ i ∈ (S j).filter (fun i => -(η' (v i)) / v i j < s), |v i j| =
          ∑ i : Fin m, if i ∈ S j ∧ -(η' (v i)) / v i j < s then |v i j| else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp
      rw [hsum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : v i j = 0
      · have hnotS : i ∉ S j := by simp [S, hi]
        simp [hi, hnotS]
      · have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hsne : s ≠ -(η' (v i)) / v i j := hs i hiS
        rcases lt_or_gt_of_ne hi with hneg | hpos
        · have hiff : (0 < ξ (v i)) ↔ (s < -(η' (v i)) / v i j) := by
            change 0 < s * v i j + η' (v i) ↔ s < -(η' (v i)) / v i j
            rw [lt_div_iff_of_neg hneg]; constructor <;> intro h <;> linarith
          by_cases hlt : -(η' (v i)) / v i j < s
          · have hnot : ¬ (0 < ξ (v i)) := by rw [hiff]; linarith
            simp only [hnot, ↓reduceIte, zero_mul, hneg, hiS, hlt, and_self, abs_of_neg hneg]
            ring
          · have hgt : s < -(η' (v i)) / v i j := lt_of_le_of_ne (not_lt.mp hlt) hsne
            have hposξ : 0 < ξ (v i) := hiff.mpr hgt
            simp only [hposξ, ↓reduceIte, one_mul, hneg, hiS, hlt, and_false, add_zero]
        · have hiff : (0 < ξ (v i)) ↔ (-(η' (v i)) / v i j < s) := by
            change 0 < s * v i j + η' (v i) ↔ -(η' (v i)) / v i j < s
            rw [div_lt_iff₀ hpos]; constructor <;> intro h <;> linarith
          have hnotneg : ¬ (v i j < 0) := not_lt.mpr (le_of_lt hpos)
          by_cases hlt : -(η' (v i)) / v i j < s
          · have hposξ : 0 < ξ (v i) := hiff.mpr hlt
            simp only [hposξ, ↓reduceIte, one_mul, hnotneg, hiS, hlt, and_self, zero_add, abs_of_pos hpos]
          · have hnot : ¬ (0 < ξ (v i)) := by rw [hiff]; exact hlt
            simp only [hnot, ↓reduceIte, zero_mul, hnotneg, hiS, hlt, and_false, add_zero]
    -- Show (S j).card ≤ 2
    have hcard_le2 : (S j).card ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      have h3le : 3 ≤ (S j).card := hgt2
      let Uτ : Finset ℝ := (S j).image τ
      have hUτ_card : 3 ≤ Uτ.card := by
        rw [Finset.card_image_of_injOn (fun x hx y hy h => hτ_inj x hx y hy h)]
        exact h3le
      let Lτ : List ℝ := Uτ.sort (· ≤ ·)
      have hLτ_len : 3 ≤ Lτ.length := by rwa [Finset.length_sort]
      have hLτ_le : Lτ.Pairwise (· ≤ ·) := Uτ.pairwise_sort (· ≤ ·)
      have hLτ_nd : Lτ.Nodup := Uτ.sort_nodup (· ≤ ·)
      have hLτ_sorted : Lτ.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        have hle := List.pairwise_iff_getElem.mp hLτ_le p q hp hq hpq
        have hne : Lτ[p] ≠ Lτ[q] := fun h =>
          (Nat.ne_of_lt hpq) ((List.Nodup.getElem_inj_iff hLτ_nd).mp h)
        exact lt_of_le_of_ne hle hne
      let t0 : ℝ := Lτ[0]'(by omega)
      let t1 : ℝ := Lτ[1]'(by omega)
      let t2 : ℝ := Lτ[2]'(by omega)
      have ht01 : t0 < t1 := List.pairwise_iff_getElem.mp hLτ_sorted 0 1 (by omega) (by omega) (by omega)
      have ht12 : t1 < t2 := List.pairwise_iff_getElem.mp hLτ_sorted 1 2 (by omega) (by omega) (by omega)
      have hU_mem_iff : ∀ r, r ∈ Uτ ↔ r ∈ Lτ := fun r => (Finset.mem_sort (· ≤ ·)).symm
      have hno_between : ∀ (k : ℕ) (hk : k + 1 < Lτ.length) (r : ℝ), r ∈ Uτ →
          ¬ (Lτ[k]'(by omega) < r ∧ r < Lτ[k + 1]'hk) := by
        intro k hk r hr hbet
        have hrL : r ∈ Lτ := (hU_mem_iff r).mp hr
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hrL
        by_cases hpk : p ≤ k
        · rcases eq_or_lt_of_le hpk with rfl | hlt
          · exact lt_irrefl _ hbet.1
          · have := List.pairwise_iff_getElem.mp hLτ_sorted p k hp (by omega) hlt
            linarith [hbet.1]
        · have hge : k + 1 ≤ p := by omega
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl _ hbet.2
          · have := List.pairwise_iff_getElem.mp hLτ_sorted (k + 1) p hk hp hlt
            linarith [hbet.2]
      let smax : ℝ := Lτ[Lτ.length - 1]'(by omega)
      have ht2_le_smax : t2 ≤ smax := by
        by_cases h2 : 2 = Lτ.length - 1
        · simp [t2, smax, h2]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hLτ_sorted 2 (Lτ.length - 1) (by omega) (by omega) (by omega))
      let s0 : ℝ := t0 - 1
      let s1 : ℝ := (t0 + t1) / 2
      let s2 : ℝ := (t1 + t2) / 2
      let s3 : ℝ := smax + 1
      have hs_avoid : ∀ s ∈ ({s0, s1, s2, s3} : Finset ℝ), ∀ i ∈ S j, s ≠ τ i := by
        intro s hs i hi hEq
        have hτU : τ i ∈ Uτ := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hτL : τ i ∈ Lτ := (hU_mem_iff _).mp hτU
        obtain ⟨p, hp, hpEq⟩ := List.mem_iff_getElem.mp hτL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · have hle : t0 ≤ τ i := by
            rw [← hpEq]
            by_cases hp0 : p = 0
            · subst hp0; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hLτ_sorted 0 p (by omega) hp (by omega))
          linarith
        · dsimp only [s1] at hEq
          have ht01' : Lτ[0]'(by omega) < Lτ[1]'(by omega) := ht01
          exact hno_between 0 (by omega) (τ i) hτU
            ⟨by change Lτ[0]'(by omega) < τ i; linarith [ht01', hEq],
             by change τ i < Lτ[1]'(by omega); linarith [ht01', hEq]⟩
        · dsimp only [s2] at hEq
          have ht12' : Lτ[1]'(by omega) < Lτ[2]'(by omega) := ht12
          exact hno_between 1 (by omega) (τ i) hτU
            ⟨by change Lτ[1]'(by omega) < τ i; linarith [ht12', hEq],
             by change τ i < Lτ[2]'(by omega); linarith [ht12', hEq]⟩
        · have hle : τ i ≤ smax := by
            rw [← hpEq]
            by_cases hplast : p = Lτ.length - 1
            · subst hplast; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hLτ_sorted p (Lτ.length - 1) hp (by omega) (by omega))
          linarith
      let fval : ℝ → ℝ := fun s => mj + ∑ i ∈ (S j).filter (fun i => τ i < s), |v i j|
      have hstrict : ∀ s s' : ℝ, s < s' → (∃ i ∈ S j, s < τ i ∧ τ i < s') → fval s < fval s' := by
        intro s s' hlt ⟨i₀, hi₀S, h1, h2⟩
        have hsub : (S j).filter (fun i => τ i < s) ⊆ (S j).filter (fun i => τ i < s') := by
          intro i hi; rcases Finset.mem_filter.mp hi with ⟨hS, hlti⟩
          exact Finset.mem_filter.mpr ⟨hS, lt_trans hlti hlt⟩
        have hi₀_in : i₀ ∈ (S j).filter (fun i => τ i < s') := Finset.mem_filter.mpr ⟨hi₀S, h2⟩
        have hi₀_not : i₀ ∉ (S j).filter (fun i => τ i < s) := fun h => by
          have := (Finset.mem_filter.mp h).2; linarith
        have hpos : 0 < |v i₀ j| := abs_pos.mpr (Finset.mem_filter.mp hi₀S).2
        have hsum_lt : ∑ i ∈ (S j).filter (fun i => τ i < s), |v i j| <
            ∑ i ∈ (S j).filter (fun i => τ i < s'), |v i j| :=
          Finset.sum_lt_sum_of_subset hsub hi₀_in hi₀_not hpos (fun i _ _ => abs_nonneg _)
        dsimp only [fval]; linarith
      obtain ⟨i0, hi0S, hi0_eq⟩ := Finset.mem_image.mp ((hU_mem_iff t0).mpr (List.getElem_mem _))
      obtain ⟨i1, hi1S, hi1_eq⟩ := Finset.mem_image.mp ((hU_mem_iff t1).mpr (List.getElem_mem _))
      obtain ⟨i2, hi2S, hi2_eq⟩ := Finset.mem_image.mp ((hU_mem_iff t2).mpr (List.getElem_mem _))
      have hf01 : fval s0 < fval s1 := hstrict s0 s1 (by dsimp [s0, s1]; linarith)
        ⟨i0, hi0S, by change t0 - 1 < τ i0; linarith [hi0_eq],
          by change τ i0 < (t0 + t1) / 2; linarith [hi0_eq, ht01]⟩
      have hf12 : fval s1 < fval s2 := hstrict s1 s2 (by dsimp [s1, s2]; linarith)
        ⟨i1, hi1S, by change (t0 + t1) / 2 < τ i1; linarith [hi1_eq, ht01],
          by change τ i1 < (t1 + t2) / 2; linarith [hi1_eq, ht12]⟩
      have hf23 : fval s2 < fval s3 := hstrict s2 s3 (by dsimp [s2, s3]; linarith)
        ⟨i2, hi2S, by change (t1 + t2) / 2 < τ i2; linarith [hi2_eq, ht12],
          by change τ i2 < smax + 1; linarith [hi2_eq, ht2_le_smax]⟩
      let Vvals : Finset ℝ := {fval s0, fval s1, fval s2, fval s3}
      have hVvals_card : Vvals.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt hf23]
        · simp [ne_of_lt hf12, ne_of_lt (lt_trans hf12 hf23)]
        · simp [ne_of_lt hf01, ne_of_lt (lt_trans hf01 hf12), ne_of_lt (lt_trans hf01 (lt_trans hf12 hf23))]
      have hVvals_sub : (Vvals : Set ℝ) ⊆ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
        intro r hr
        simp only [Vvals, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hval_mem η hη_ne s0 (hs_avoid s0 (by simp))
        · exact hval_mem η hη_ne s1 (hs_avoid s1 (by simp))
        · exact hval_mem η hη_ne s2 (hs_avoid s2 (by simp))
        · exact hval_mem η hη_ne s3 (hs_avoid s3 (by simp))
      have hfin_V : ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}).Finite := by
        obtain ⟨V', hV'_eq, _⟩ := polytope_vertices_finset (isPolytope_image_of_affineMap hPoly ψ)
        have hV'_fin : {x | IsVertex K' x}.Finite := by
          have : {x | IsVertex K' x} = (V' : Set (Fin d → ℝ)) := hV'_eq.symm
          rw [this]; exact V'.finite_toSet
        exact hV'_fin.image _
      have h4le : 4 ≤ ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}).ncard := by
        calc 4 = Vvals.card := hVvals_card.symm
          _ = (Vvals : Set ℝ).ncard := (Set.ncard_coe_finset Vvals).symm
          _ ≤ _ := Set.ncard_le_ncard hVvals_sub hfin_V
      have hle3 := hproj_three j
      omega
    -- Now show ∀ i ∈ S j, |v i j| = 1
    refine ⟨hcard_le2, fun i hi => ?_⟩
    by_cases hij : i = idx j
    · subst hij; rw [hv_idx, Pi.single_eq_same]; norm_num
    · have hidx_in : idx j ∈ S j := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hv_idx, Pi.single_eq_same]; exact one_ne_zero⟩
      have hSeq : S j = {idx j, i} := by
        have hsub : ({idx j, i} : Finset (Fin m)) ⊆ S j := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl; exacts [hidx_in, hi]
        have hcard2 : ({idx j, i} : Finset (Fin m)).card = 2 :=
          Finset.card_pair (Ne.symm hij)
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hv_ne0 : v i j ≠ 0 := (Finset.mem_filter.mp hi).2
      have hv_pos : 0 < |v i j| := abs_pos.mpr hv_ne0
      have hτ_ne : τ (idx j) ≠ τ i := fun h => hij (hτ_inj _ hidx_in _ hi h).symm
      -- Using η and -η, show mj, mj + 1, mj + |v i j|, mj + 1 + |v i j| are all in the image!
      let a := min (τ (idx j)) (τ i)
      let b := max (τ (idx j)) (τ i)
      have hab : a < b := lt_of_le_of_ne (min_le_max) (by
        rcases lt_or_gt_of_ne hτ_ne with h | h
        · simp [a, b, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), ne_of_lt h]
        · simp [a, b, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), Ne.symm hτ_ne])
      have hmid_mem : ∀ (η' : (Fin d → ℝ) →ₗ[ℝ] ℝ), (∀ k, η' (v k) ≠ 0) →
          ∀ s : ℝ, (∀ k ∈ S j, s ≠ -(η' (v k)) / v k j) →
          mj + ∑ k ∈ (S j).filter (fun k => -(η' (v k)) / v k j < s), |v k j| ∈
            (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := hval_mem
      have h0_mem : mj ∈ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
        have h := hmid_mem η hη_ne (a - 1) (fun k hk => by
          rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> [exact ne_of_lt (lt_of_lt_of_le (by linarith) (min_le_left _ _));
            exact ne_of_lt (lt_of_lt_of_le (by linarith) (min_le_right _ _))])
        have hempty : (S j).filter (fun k => τ k < a - 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k hk
          rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact not_lt.mpr (le_trans (by linarith) (min_le_left _ _))
          · exact not_lt.mpr (le_trans (by linarith) (min_le_right _ _))
        simpa [τ, hempty] using h
      have htop_mem : mj + 1 + |v i j| ∈ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
        have h := hmid_mem η hη_ne (b + 1) (fun k hk => by
          rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> [exact ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (by linarith));
            exact ne_of_gt (lt_of_le_of_lt (le_max_right _ _) (by linarith))])
        have hall : (S j).filter (fun k => τ k < b + 1) = {idx j, i} := by
          rw [hSeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl)
          · exact lt_of_le_of_lt (le_max_left _ _) (by linarith)
          · exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
        have hsum : ∑ k ∈ ({idx j, i} : Finset (Fin m)), |v k j| = 1 + |v i j| := by
          rw [Finset.sum_pair (Ne.symm hij), hv_idx, Pi.single_eq_same]; norm_num
        have : mj + ∑ k ∈ (S j).filter (fun k => -(η (v k)) / v k j < b + 1), |v k j| = mj + 1 + |v i j| := by
          change mj + ∑ k ∈ (S j).filter (fun k => τ k < b + 1), |v k j| = _
          rw [hall, hsum]; ring
        rwa [this] at h
      have hmid_both : mj + 1 ∈ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} ∧
          mj + |v i j| ∈ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
        have hnegη_ne : ∀ k, (-η) (v k) ≠ 0 := fun k => by simp [hη_ne k]
        have hτ_neg : ∀ k, -((-η) (v k)) / v k j = -τ k := fun k => by simp [τ, neg_div]
        rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
        · -- τ (idx j) < τ i
          have h1 := hmid_mem η hη_ne ((τ (idx j) + τ i) / 2) (fun k hk => by
            rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> [exact ne_of_gt (by linarith); exact ne_of_lt (by linarith)])
          have hf1 : (S j).filter (fun k => -(η (v k)) / v k j < (τ (idx j) + τ i) / 2) = {idx j} := by
            rw [hSeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            change (k = idx j ∨ k = i) ∧ τ k < (τ (idx j) + τ i) / 2 ↔ k = idx j
            constructor
            · rintro ⟨rfl | rfl, hlt'⟩; exact rfl; linarith
            · rintro rfl; exact ⟨Or.inl rfl, by linarith⟩
          rw [hf1, Finset.sum_singleton, hv_idx, Pi.single_eq_same] at h1
          have h1' : mj + 1 ∈ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by simpa using h1
          have h2 := hmid_mem (-η) hnegη_ne (-(τ (idx j) + τ i) / 2) (fun k hk => by
            rw [hτ_neg]; rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> [exact ne_of_lt (by linarith); exact ne_of_gt (by linarith)])
          have hf2 : (S j).filter (fun k => -((-η) (v k)) / v k j < -(τ (idx j) + τ i) / 2) = {i} := by
            rw [hSeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hτ_neg]
            constructor
            · rintro ⟨rfl | rfl, hlt'⟩; linarith; exact rfl
            · rintro rfl; exact ⟨Or.inr rfl, by linarith⟩
          rw [hf2, Finset.sum_singleton] at h2
          exact ⟨h1', h2⟩
        · -- τ i < τ (idx j)
          have h1 := hmid_mem η hη_ne ((τ (idx j) + τ i) / 2) (fun k hk => by
            rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> [exact ne_of_lt (by linarith); exact ne_of_gt (by linarith)])
          have hf1 : (S j).filter (fun k => -(η (v k)) / v k j < (τ (idx j) + τ i) / 2) = {i} := by
            rw [hSeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            change (k = idx j ∨ k = i) ∧ τ k < (τ (idx j) + τ i) / 2 ↔ k = i
            constructor
            · rintro ⟨rfl | rfl, hlt'⟩; linarith; exact rfl
            · rintro rfl; exact ⟨Or.inr rfl, by linarith⟩
          rw [hf1, Finset.sum_singleton] at h1
          have h2 := hmid_mem (-η) hnegη_ne (-(τ (idx j) + τ i) / 2) (fun k hk => by
            rw [hτ_neg]; rw [hSeq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> [exact ne_of_gt (by linarith); exact ne_of_lt (by linarith)])
          have hf2 : (S j).filter (fun k => -((-η) (v k)) / v k j < -(τ (idx j) + τ i) / 2) = {idx j} := by
            rw [hSeq]; ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hτ_neg]
            constructor
            · rintro ⟨rfl | rfl, hlt'⟩; exact rfl; linarith
            · rintro rfl; exact ⟨Or.inl rfl, by linarith⟩
          rw [hf2, Finset.sum_singleton, hv_idx, Pi.single_eq_same] at h2
          exact ⟨by simpa using h2, h1⟩
      by_contra hne1
      let V4 : Finset ℝ := {mj, mj + 1, mj + |v i j|, mj + 1 + |v i j|}
      have hV4_card : V4.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; rw [Finset.mem_singleton] at h; linarith
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · exact hne1 (by linarith)
          · linarith
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h <;> linarith
      have hV4_sub : (V4 : Set ℝ) ⊆ (fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x} := by
        intro r hr
        simp only [V4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [h0_mem, hmid_both.1, hmid_both.2, htop_mem]
      have hfin_V : ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}).Finite := by
        obtain ⟨V', hV'_eq, _⟩ := polytope_vertices_finset (isPolytope_image_of_affineMap hPoly ψ)
        have : {x | IsVertex K' x} = (V' : Set (Fin d → ℝ)) := hV'_eq.symm
        rw [this]; exact V'.finite_toSet.image _
      have h4le : 4 ≤ ((fun x : Fin d → ℝ => x j) '' {x | IsVertex K' x}).ncard := by
        calc 4 = V4.card := hV4_card.symm
          _ = (V4 : Set ℝ).ncard := (Set.ncard_coe_finset V4).symm
          _ ≤ _ := Set.ncard_le_ncard hV4_sub hfin_V
      have hle3 := hproj_three j
      omega
  -- Step 6: Partition coordinates into unused coordinates U and disjoint supports of non-basis generators
  let basisIdx : Finset (Fin m) := Finset.univ.image idx
  let nonBasis : Finset (Fin m) := Finset.univ \ basisIdx
  let supp : Fin m → Finset (Fin d) := fun i => Finset.univ.filter (fun j : Fin d => v i j ≠ 0)
  have hsupp_card : ∀ i ∈ nonBasis, 2 ≤ (supp i).card := by
    intro i hi
    have hi_not : i ∉ basisIdx := (Finset.mem_sdiff.mp hi).2
    by_contra hlt2
    push Not at hlt2
    have hne0 : (supp i).card ≠ 0 := by
      intro h0
      have hemp := Finset.card_eq_zero.mp h0
      apply hv_ne i; ext j
      by_contra hne
      have : j ∈ supp i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hcard1 : (supp i).card = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    have hi_ne_idx : i ≠ idx j₀ := fun h => hi_not (h ▸ Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩)
    have hpar : v i = (v i j₀) • v (idx j₀) := by
      ext j
      rw [hv_idx, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hjj : j = j₀
      · subst hjj; simp
      · simp only [hjj, ↓reduceIte, mul_zero]
        by_contra hne
        have hmem : j ∈ supp i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hjj hmem
    exact hv_npar (idx j₀) i (Ne.symm hi_ne_idx) (v i j₀) hpar
  have hsupp_disj : ∀ i₁ ∈ nonBasis, ∀ i₂ ∈ nonBasis, i₁ ≠ i₂ → Disjoint (supp i₁) (supp i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 : i₁ ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₁).2⟩
    have h2 : i₂ ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₂).2⟩
    have h0 : idx j ∈ S j := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hv_idx, Pi.single_eq_same]; exact one_ne_zero⟩
    have hne01 : idx j ≠ i₁ := fun h => (Finset.mem_sdiff.mp hi₁).2 (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hne02 : idx j ≠ i₂ := fun h => (Finset.mem_sdiff.mp hi₂).2 (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    let T3 : Finset (Fin m) := {idx j, i₁, i₂}
    have hT3_sub : T3 ⊆ S j := by
      intro k hk; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl; exacts [h0, h1, h2]
    have hT3_card : T3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
      simp [hne01, hne02]
    have := Finset.card_le_card hT3_sub
    have := (hS_props j).1
    omega
  have hsupp_pm1 : ∀ i ∈ nonBasis, ∀ j ∈ supp i, v i j = 1 ∨ v i j = -1 := fun i _ j hj => by
    have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ((hS_props j).2 i hiS)
  -- Enumerate unused coordinates U and nonBasis list Lnb
  let U : Finset (Fin d) := Finset.univ \ nonBasis.biUnion supp
  let a : ℕ := U.card
  let Lnb : List (Fin m) := nonBasis.toList
  have hLnb_nodup : Lnb.Nodup := Finset.nodup_toList nonBasis
  have hLnb_mem : ∀ i, i ∈ Lnb ↔ i ∈ nonBasis := fun i => Finset.mem_toList
  let ks : List ℕ := Lnb.map (fun i => (supp i).card + 1)
  have hks_len : ks.length = Lnb.length := List.length_map _
  have hks_ge3 : ∀ k ∈ ks, 3 ≤ k := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨i, hi, rfl⟩
    have := hsupp_card i ((hLnb_mem i).mp hi)
    omega
  have ha_ks_ge1 : 1 ≤ a + ks.length := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hks0 : ks.length = 0 := by omega
    have hnb0 : nonBasis = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have : i ∈ Lnb := (hLnb_mem i).mpr hi
      have hpos : 0 < Lnb.length := List.length_pos_of_mem this
      omega
    have hU_univ : U = Finset.univ := by simp [U, hnb0]
    have hd0 : d = 0 := by
      have : (Finset.univ : Finset (Fin d)).card = 0 := by rw [← hU_univ]; exact ha0
      simpa using this
    exact absurd hd0 (by omega)
  -- Build equivalence Fin d ≃ Fin a ⊕ (l : Fin ks.length) × Fin (ks.get l - 1)
  have hks_pos : ∀ l : Fin ks.length, 1 ≤ ks.get l := fun l => by
    have := hks_ge3 (ks.get l) (List.get_mem ks l); omega
  have hks_get : ∀ l : Fin ks.length, ks.get l - 1 = (supp (Lnb.get ⟨l.val, by omega⟩)).card := fun l => by
    simp [ks]
  let eU : Fin a ≃ {j : Fin d // j ∈ U} :=
    (finCongr (by simp [a] : a = Fintype.card {j : Fin d // j ∈ U})).trans
      (Fintype.equivFin {j : Fin d // j ∈ U}).symm
  let eBlock : ∀ l : Fin ks.length, Fin (ks.get l - 1) ≃ {j : Fin d // j ∈ supp (Lnb.get ⟨l.val, by omega⟩)} :=
    fun l =>
      let l' : Fin Lnb.length := ⟨l.val, by omega⟩
      (finCongr (by rw [hks_get l]; exact (Fintype.card_coe _).symm)).trans
        (Fintype.equivFin {j : Fin d // j ∈ supp (Lnb.get l')}).symm
  let toCoord : Fin a ⊕ ((l : Fin ks.length) × Fin (ks.get l - 1)) → Fin d
    | Sum.inl p => (eU p).val
    | Sum.inr ⟨l, q⟩ => (eBlock l q).val
  have htoCoord_bij : Function.Bijective toCoord := by
    constructor
    · rintro (p₁ | ⟨l₁, q₁⟩) (p₂ | ⟨l₂, q₂⟩) hEq
      · exact congrArg Sum.inl (eU.injective (Subtype.ext hEq))
      · exfalso
        have h1 : (eU p₁).val ∈ U := (eU p₁).2
        have h2 : (eBlock l₂ q₂).val ∈ nonBasis.biUnion supp :=
          Finset.mem_biUnion.mpr ⟨Lnb.get ⟨l₂.val, by omega⟩, (hLnb_mem _).mp (List.get_mem _ _), (eBlock l₂ q₂).2⟩
        have hEq' : (eU p₁).val = (eBlock l₂ q₂).val := hEq
        rw [← hEq'] at h2
        exact (Finset.mem_sdiff.mp h1).2 h2
      · exfalso
        have h1 : (eU p₂).val ∈ U := (eU p₂).2
        have h2 : (eBlock l₁ q₁).val ∈ nonBasis.biUnion supp :=
          Finset.mem_biUnion.mpr ⟨Lnb.get ⟨l₁.val, by omega⟩, (hLnb_mem _).mp (List.get_mem _ _), (eBlock l₁ q₁).2⟩
        have hEq' : (eBlock l₁ q₁).val = (eU p₂).val := hEq
        rw [hEq'] at h2
        exact (Finset.mem_sdiff.mp h1).2 h2
      · have hl : l₁ = l₂ := by
          by_contra hne
          have hidx_ne : Lnb.get ⟨l₁.val, by omega⟩ ≠ Lnb.get ⟨l₂.val, by omega⟩ := fun h => by
            have hfin := (List.nodup_iff_injective_get.mp hLnb_nodup) h
            exact hne (Fin.ext (congrArg (fun z : Fin Lnb.length => z.val) hfin))
          have hdisj := hsupp_disj _ ((hLnb_mem _).mp (List.get_mem _ _))
            _ ((hLnb_mem _).mp (List.get_mem _ _)) hidx_ne
          have hEq' : (eBlock l₁ q₁).val = (eBlock l₂ q₂).val := hEq
          have hmem2 : (eBlock l₁ q₁).val ∈ supp (Lnb.get ⟨l₂.val, by omega⟩) := by
            rw [hEq']; exact (eBlock l₂ q₂).2
          exact Finset.disjoint_left.mp hdisj (eBlock l₁ q₁).2 hmem2
        subst hl
        have hq : q₁ = q₂ := (eBlock l₁).injective (Subtype.ext hEq)
        rw [hq]
    · intro j
      by_cases hjU : j ∈ U
      · exact ⟨Sum.inl (eU.symm ⟨j, hjU⟩), by simp [toCoord]⟩
      · have hjB : j ∈ nonBasis.biUnion supp := by
          by_contra hnot; exact hjU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
        rcases Finset.mem_biUnion.mp hjB with ⟨i, hi_nb, hj_supp⟩
        obtain ⟨l', hl'⟩ := List.mem_iff_get.mp ((hLnb_mem i).mpr hi_nb)
        let l : Fin ks.length := ⟨l'.val, by omega⟩
        have hl_eq : Lnb.get ⟨l.val, by omega⟩ = i := hl'
        refine ⟨Sum.inr ⟨l, (eBlock l).symm ⟨j, hl_eq.symm ▸ hj_supp⟩⟩, ?_⟩
        simp [toCoord]
  let eCoord : (Fin a ⊕ ((l : Fin ks.length) × Fin (ks.get l - 1))) ≃ Fin d :=
    Equiv.ofBijective toCoord htoCoord_bij
  -- Sign flips σ : Fin d → ℝ so every non-basis generator has entry -1 on its support
  let σ : Fin d → ℝ := fun j =>
    match eCoord.symm j with
    | Sum.inl _ => 1
    | Sum.inr ⟨l, _⟩ => -(v (Lnb.get ⟨l.val, by omega⟩) j)
  let shift : Fin d → ℝ := fun j => if σ j = -1 then 1 else 0
  have hσ_pm1 : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    simp only [σ]
    cases h : eCoord.symm j with
    | inl p => left; rfl
    | inr lq =>
      rcases lq with ⟨l, q⟩
      dsimp only
      have hj_supp : j ∈ supp (Lnb.get ⟨l.val, by omega⟩) := by
        have hEq : eCoord (Sum.inr ⟨l, q⟩) = j := by rw [← h, Equiv.apply_symm_apply]
        rw [← hEq]; exact (eBlock l q).2
      rcases hsupp_pm1 _ ((hLnb_mem _).mp (List.get_mem _ _)) j hj_supp with h1 | h1
      · right; rw [h1]
      · left; rw [h1]; norm_num
  have hσ_sq : ∀ j, σ j * σ j = 1 := fun j => by
    rcases hσ_pm1 j with h | h <;> rw [h] <;> norm_num
  -- Affine equivalence Φ : (Fin d → ℝ) →ᵃ[ℝ] VGProductSpace a 0 ks
  let Φ_lin : (Fin d → ℝ) →ₗ[ℝ] VGProductSpace a 0 ks :=
    { toFun := fun x =>
        (fun p => σ (eCoord (Sum.inl p)) * x (eCoord (Sum.inl p)),
         Fin.elim0,
         fun l => diagCubeQuotientEquiv (ks.get l) (hks_pos l)
           (fun q => σ (eCoord (Sum.inr ⟨l, q⟩)) * x (eCoord (Sum.inr ⟨l, q⟩))))
      map_add' := fun x y => by
        refine Prod.ext ?_ (Prod.ext (funext fun i => Fin.elim0 i) ?_)
        · ext p; simp [mul_add]
        · ext l
          change diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ =
            diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ +
              diagCubeQuotientEquiv (ks.get l) (hks_pos l) _
          rw [← map_add]; congr 1; ext q; simp [mul_add]
      map_smul' := fun r x => by
        refine Prod.ext ?_ (Prod.ext (funext fun i => Fin.elim0 i) ?_)
        · ext p; simp; ring
        · ext l
          change diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ =
            r • diagCubeQuotientEquiv (ks.get l) (hks_pos l) _
          rw [← map_smul]; congr 1; ext q; simp; ring }
  let Φ_const : VGProductSpace a 0 ks :=
    (fun p => shift (eCoord (Sum.inl p)),
     Fin.elim0,
     fun l => diagCubeQuotientEquiv (ks.get l) (hks_pos l)
       (fun q => shift (eCoord (Sum.inr ⟨l, q⟩))))
  let Φ : (Fin d → ℝ) →ᵃ[ℝ] VGProductSpace a 0 ks :=
    Φ_lin.toAffineMap + AffineMap.const ℝ (Fin d → ℝ) Φ_const
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ hEq
    have hlin : Φ_lin x₁ = Φ_lin x₂ := by
      have h1 : Φ_lin x₁ + Φ_const = Φ_lin x₂ + Φ_const := hEq
      exact add_right_cancel h1
    ext j
    have hmul : σ j * x₁ j = σ j * x₂ j := by
      cases h : eCoord.symm j with
      | inl p =>
        have hp : eCoord (Sum.inl p) = j := by rw [← h, Equiv.apply_symm_apply]
        have := congrFun (congrArg Prod.fst hlin) p
        simpa [Φ_lin, hp] using this
      | inr lq =>
        rcases lq with ⟨l, q⟩
        have hp : eCoord (Sum.inr ⟨l, q⟩) = j := by rw [← h, Equiv.apply_symm_apply]
        have h2 := congrFun (congrArg (fun z => z.2.2) hlin) l
        have h3 := (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).injective h2
        have h4 := congrFun h3 q
        simpa [Φ_lin, hp] using h4
    have hne0 : σ j ≠ 0 := by rcases hσ_pm1 j with h | h <;> rw [h] <;> norm_num
    exact mul_left_cancel₀ hne0 hmul
  -- Check Φ '' K' = vgProduct a 0 ks
  have hΦ_img : Φ '' K' = vgProduct a 0 ks := by
    have hcoord_eval : ∀ (t : Fin m → ℝ) (j : Fin d),
        σ j * (∑ i : Fin m, t i • v i) j + shift j =
          match eCoord.symm j with
          | Sum.inl _ => t (idx j)
          | Sum.inr ⟨l, _⟩ => (σ j * t (idx j) + shift j) - t (Lnb.get ⟨l.val, by omega⟩) := by
      intro t j
      have hsum_j : (∑ i : Fin m, t i • v i) j =
          t (idx j) + ∑ i ∈ nonBasis, t i * v i j := by
        rw [Finset.sum_apply]
        have huniv : (Finset.univ : Finset (Fin m)) = basisIdx ∪ nonBasis := by
          ext i; simp [nonBasis, basisIdx]
        have hdisj : Disjoint basisIdx nonBasis := disjoint_sdiff_self_right
        rw [huniv, Finset.sum_union hdisj]
        congr 1
        · rw [Finset.sum_eq_single (idx j)]
          · simp [hv_idx]
          · intro i hi hne
            rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
            have hkj : k ≠ j := fun h => hne (by rw [h])
            simp [hv_idx, Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro h; exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h
      rw [hsum_j]
      cases h : eCoord.symm j with
      | inl p =>
        have hσ1 : σ j = 1 := by simp [σ, h]
        have hsh0 : shift j = 0 := by simp only [shift, hσ1]; norm_num
        have hjU : j ∈ U := by
          have hp : eCoord (Sum.inl p) = j := by rw [← h, Equiv.apply_symm_apply]
          rw [← hp]; exact (eU p).2
        have hnb0 : ∑ i ∈ nonBasis, t i * v i j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hj_notsupp : j ∉ supp i := fun hs =>
            (Finset.mem_sdiff.mp hjU).2 (Finset.mem_biUnion.mpr ⟨i, hi, hs⟩)
          have hv0 : v i j = 0 := by
            by_contra hne; exact hj_notsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hv0]
        simp [hσ1, hsh0, hnb0]
      | inr lq =>
        rcases lq with ⟨l, q⟩
        let i₀ := Lnb.get ⟨l.val, by omega⟩
        have hi₀_nb : i₀ ∈ nonBasis := (hLnb_mem i₀).mp (List.get_mem _ _)
        have hj_supp : j ∈ supp i₀ := by
          have hp : eCoord (Sum.inr ⟨l, q⟩) = j := by rw [← h, Equiv.apply_symm_apply]
          rw [← hp]; exact (eBlock l q).2
        have hnb_single : ∑ i ∈ nonBasis, t i * v i j = t i₀ * v i₀ j := by
          rw [Finset.sum_eq_single i₀]
          · intro i hi hne
            have hdisj := hsupp_disj i hi i₀ hi₀_nb hne
            have hnot : j ∉ supp i := Finset.disjoint_right.mp hdisj hj_supp
            have hv0 : v i j = 0 := by
              by_contra hne0; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)
            simp [hv0]
          · intro h; exact absurd hi₀_nb h
        have hσ_val : σ j = -(v i₀ j) := by simp [σ, h, i₀]
        have hprod : σ j * v i₀ j = -1 := by
          rw [hσ_val]
          rcases hsupp_pm1 i₀ hi₀_nb j hj_supp with h1 | h1 <;> rw [h1] <;> norm_num
        rw [hnb_single, mul_add]
        have hassoc : σ j * (t i₀ * v i₀ j) = -t i₀ := by
          calc σ j * (t i₀ * v i₀ j) = t i₀ * (σ j * v i₀ j) := by ring
            _ = t i₀ * (-1) := by rw [hprod]
            _ = -t i₀ := by ring
        rw [hassoc]; ring
    ext ⟨xa, x0, xz⟩
    constructor
    · rintro ⟨x, hxK', hΦx⟩
      rw [hK'_zono] at hxK'
      rcases hxK' with ⟨t, ht, rfl⟩
      have hxa : xa = fun p => t (idx (eCoord (Sum.inl p))) := by
        have h1 := congrArg Prod.fst hΦx
        ext p
        have hp := congrFun h1 p
        change σ (eCoord (Sum.inl p)) * (∑ i, t i • v i) (eCoord (Sum.inl p)) +
          shift (eCoord (Sum.inl p)) = xa p at hp
        rw [hcoord_eval t (eCoord (Sum.inl p)), Equiv.symm_apply_apply] at hp
        exact hp.symm
      have hxz : ∀ l : Fin ks.length, xz l ∈ diagCubeQuotient (ks.get l) := fun l => by
        have hEq_l : (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) =
            fun q => (σ (eCoord (Sum.inr ⟨l, q⟩)) * t (idx (eCoord (Sum.inr ⟨l, q⟩))) +
              shift (eCoord (Sum.inr ⟨l, q⟩))) - t (Lnb.get ⟨l.val, by omega⟩) := by
          have hΦl : Φ_lin (∑ i, t i • v i) + Φ_const = (xa, x0, xz) := hΦx
          have h2 : diagCubeQuotientEquiv (ks.get l) (hks_pos l)
              (fun q => σ (eCoord (Sum.inr ⟨l, q⟩)) * (∑ i, t i • v i) (eCoord (Sum.inr ⟨l, q⟩)) +
                shift (eCoord (Sum.inr ⟨l, q⟩))) = xz l := by
            have hraw := congrFun (congrArg (fun z => z.2.2) hΦl) l
            change diagCubeQuotientEquiv (ks.get l) (hks_pos l)
                (fun q => σ (eCoord (Sum.inr ⟨l, q⟩)) * (∑ i, t i • v i) (eCoord (Sum.inr ⟨l, q⟩))) +
              diagCubeQuotientEquiv (ks.get l) (hks_pos l)
                (fun q => shift (eCoord (Sum.inr ⟨l, q⟩))) = xz l at hraw
            rw [← map_add] at hraw
            exact hraw
          rw [← h2, LinearEquiv.symm_apply_apply]
          ext q
          rw [hcoord_eval t (eCoord (Sum.inr ⟨l, q⟩)), Equiv.symm_apply_apply]
        have hmem_img : (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) ∈
            (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm '' diagCubeQuotient (ks.get l) := by
          rw [diagCubeQuotientEquiv_symm_image, hEq_l]
          refine ⟨fun q => σ (eCoord (Sum.inr ⟨l, q⟩)) * t (idx (eCoord (Sum.inr ⟨l, q⟩))) +
              shift (eCoord (Sum.inr ⟨l, q⟩)),
            t (Lnb.get ⟨l.val, by omega⟩), fun q => ?_, ht _, rfl⟩
          set j := eCoord (Sum.inr ⟨l, q⟩)
          change σ j * t (idx j) + shift j ∈ Set.Icc (0 : ℝ) 1
          rcases hσ_pm1 j with h1 | h1
          · have hsh : shift j = 0 := by simp only [shift, h1]; norm_num
            simp only [h1, hsh, one_mul, add_zero]; exact ht _
          · have hsh : shift j = 1 := by simp only [shift, h1]; norm_num
            simp only [h1, hsh]; constructor <;> linarith [(ht (idx j)).1, (ht (idx j)).2]
        rcases hmem_img with ⟨z, hz, hz_eq⟩
        rwa [← (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm.injective hz_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro p; rw [hxa]; exact ht _
      · intro i _; exact Fin.elim0 i
      · intro l _; exact hxz l
    · rintro ⟨hxa, hx0, hxz⟩
      have hx0_eq : x0 = Fin.elim0 := funext fun i => Fin.elim0 i
      -- For each l, pick t'_l : Fin (ks.get l - 1) → [0, 1] and s_l ∈ [0, 1] representing xz l
      have hrep : ∀ l : Fin ks.length, ∃ (tl : Fin (ks.get l - 1) → ℝ) (sl : ℝ),
          (∀ q, tl q ∈ Set.Icc (0 : ℝ) 1) ∧ sl ∈ Set.Icc (0 : ℝ) 1 ∧
          (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) =
            fun q => tl q - sl := fun l => by
        have hmem : (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) ∈
            (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm '' diagCubeQuotient (ks.get l) :=
          ⟨xz l, hxz l (Set.mem_univ l), rfl⟩
        rwa [diagCubeQuotientEquiv_symm_image] at hmem
      let tl : ∀ l : Fin ks.length, Fin (ks.get l - 1) → ℝ := fun l => (hrep l).choose
      let sl : Fin ks.length → ℝ := fun l => (hrep l).choose_spec.choose
      have htl_mem : ∀ l q, tl l q ∈ Set.Icc (0 : ℝ) 1 := fun l => (hrep l).choose_spec.choose_spec.1
      have hsl_mem : ∀ l, sl l ∈ Set.Icc (0 : ℝ) 1 := fun l => (hrep l).choose_spec.choose_spec.2.1
      have hrep_eq : ∀ l, (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) = fun q => tl l q - sl l :=
        fun l => (hrep l).choose_spec.choose_spec.2.2
      -- Define t : Fin m → ℝ
      let t : Fin m → ℝ := fun i =>
        if h : ∃ j : Fin d, idx j = i then
          let j := h.choose
          match eCoord.symm j with
          | Sum.inl p => xa p
          | Sum.inr ⟨l, q⟩ => σ j * (tl l q - shift j)
        else
          if h2 : ∃ l : Fin ks.length, Lnb.get ⟨l.val, by omega⟩ = i then
            sl h2.choose
          else 0
      have ht_idx : ∀ j : Fin d, t (idx j) =
          match eCoord.symm j with
          | Sum.inl p => xa p
          | Sum.inr ⟨l, q⟩ => σ j * (tl l q - shift j) := fun j => by
        have hex : ∃ j' : Fin d, idx j' = idx j := ⟨j, rfl⟩
        have hch : hex.choose = j := hidx_inj hex.choose_spec
        simp only [t, hex, ↓reduceDIte, hch]
      have ht_nb : ∀ l : Fin ks.length, t (Lnb.get ⟨l.val, by omega⟩) = sl l := fun l => by
        have hnot : ¬ ∃ j : Fin d, idx j = Lnb.get ⟨l.val, by omega⟩ := by
          rintro ⟨j, hj⟩
          have hmem_nb : Lnb.get ⟨l.val, by omega⟩ ∈ nonBasis := (hLnb_mem _).mp (List.get_mem _ _)
          exact (Finset.mem_sdiff.mp hmem_nb).2 (hj ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        have hex2 : ∃ l' : Fin ks.length, Lnb.get ⟨l'.val, by omega⟩ = Lnb.get ⟨l.val, by omega⟩ := ⟨l, rfl⟩
        have hch2 : hex2.choose = l :=
          Fin.ext (congrArg (fun z : Fin Lnb.length => z.val)
            ((List.nodup_iff_injective_get.mp hLnb_nodup) hex2.choose_spec))
        simp only [t, hnot, ↓reduceDIte, hex2, hch2]
      have ht_mem : ∀ i : Fin m, t i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases h1 : ∃ j : Fin d, idx j = i
        · rcases h1 with ⟨j, rfl⟩
          rw [ht_idx j]
          cases eCoord.symm j with
          | inl p => exact hxa p
          | inr lq =>
            rcases lq with ⟨l, q⟩
            rcases hσ_pm1 j with hσ | hσ
            · have hsh : shift j = 0 := by simp only [shift, hσ]; norm_num
              simp only [hσ, hsh, sub_zero, one_mul]; exact htl_mem l q
            · have hsh : shift j = 1 := by simp only [shift, hσ]; norm_num
              simp only [hσ, hsh]; constructor <;> linarith [(htl_mem l q).1, (htl_mem l q).2]
        · by_cases h2 : ∃ l : Fin ks.length, Lnb.get ⟨l.val, by omega⟩ = i
          · rcases h2 with ⟨l, rfl⟩; rw [ht_nb l]; exact hsl_mem l
          · simp only [t, h1, h2, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩
      refine ⟨∑ i, t i • v i, by rw [hK'_zono]; exact ⟨t, ht_mem, rfl⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext (by rw [hx0_eq]; exact funext fun i => Fin.elim0 i) ?_)
      · ext p
        change σ (eCoord (Sum.inl p)) * (∑ i, t i • v i) (eCoord (Sum.inl p)) +
          shift (eCoord (Sum.inl p)) = xa p
        rw [hcoord_eval t (eCoord (Sum.inl p)), Equiv.symm_apply_apply, ht_idx, Equiv.symm_apply_apply]
      · ext l
        change diagCubeQuotientEquiv (ks.get l) (hks_pos l) (fun q =>
          σ (eCoord (Sum.inr ⟨l, q⟩)) * (∑ i, t i • v i) (eCoord (Sum.inr ⟨l, q⟩))) +
          diagCubeQuotientEquiv (ks.get l) (hks_pos l) (fun q => shift (eCoord (Sum.inr ⟨l, q⟩))) = xz l
        rw [← map_add]
        apply (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm.injective
        rw [LinearEquiv.symm_apply_apply, hrep_eq l]
        ext q
        change σ (eCoord (Sum.inr ⟨l, q⟩)) * (∑ i, t i • v i) (eCoord (Sum.inr ⟨l, q⟩)) +
          shift (eCoord (Sum.inr ⟨l, q⟩)) = tl l q - sl l
        rw [hcoord_eval t (eCoord (Sum.inr ⟨l, q⟩)), Equiv.symm_apply_apply, ht_idx,
          Equiv.symm_apply_apply]
        dsimp only
        rw [ht_nb l]
        set j := eCoord (Sum.inr ⟨l, q⟩)
        have hmul : σ j * (σ j * (tl l q - shift j)) = tl l q - shift j := by
          rw [← mul_assoc, hσ_sq j, one_mul]
        rw [hmul]; ring
  exact ⟨a, ks, ha_ks_ge1, hks_ge3, isAffineEquivSet_trans hEquiv_KK' ⟨Φ, fun _ _ _ _ h => hΦ_inj h, hΦ_img⟩⟩

/-- `IsAffineProductOf` transfers along `IsAffineEquivSet`. -/
theorem isAffineProductOf_of_isAffineEquivSet {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {P : ∀ {m : ℕ}, Set (Fin m → ℝ) → Prop} {K₁ : Set E₁} {K₂ : Set E₂}
    (hEq : IsAffineEquivSet K₁ K₂) (hProd : IsAffineProductOf P K₂) :
    IsAffineProductOf P K₁ := by
  rcases hProd with ⟨r, m, F, hPF, e₂, hinj₂, himg₂⟩
  obtain ⟨e, hinj, himg⟩ := isAffineEquivSet_trans ⟨e₂, hinj₂, himg₂⟩ (isAffineEquivSet_symm hEq)
  exact ⟨r, m, F, hPF, e, hinj, himg⟩

/-- Every polytope is affinely equivalent to a subset of `Fin (affineDim K) → ℝ`. -/
theorem exists_affineEquiv_fin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hKne : K.Nonempty) :
    ∃ K₀ : Set (Fin (affineDim K) → ℝ), IsAffineEquivSet K K₀ := by
  classical
  obtain ⟨p, hp⟩ := hKne
  let W := vectorSpan ℝ K
  let b : Module.Basis (Fin (affineDim K)) ℝ W := Module.finBasisOfFinrankEq ℝ W rfl
  obtain ⟨proj, hproj⟩ := exists_linear_proj W
  let M : E →ₗ[ℝ] (Fin (affineDim K) → ℝ) := b.equivFun.toLinearMap.comp proj
  let ψ : E →ᵃ[ℝ] (Fin (affineDim K) → ℝ) := M.toAffineMap - AffineMap.const ℝ E (M p)
  have hψ_inj : Set.InjOn ψ (affineSpan ℝ K) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hsub1 : x₁ - p ∈ W := sub_mem_vectorSpan_of_mem_affineSpan hx₁ (subset_affineSpan ℝ K hp)
    have hsub2 : x₂ - p ∈ W := sub_mem_vectorSpan_of_mem_affineSpan hx₂ (subset_affineSpan ℝ K hp)
    have h1 : ψ x₁ = b.equivFun ⟨x₁ - p, hsub1⟩ := by
      change M x₁ - M p = _; rw [← map_sub]
      simp [M, hproj ⟨x₁ - p, hsub1⟩]
    have h2 : ψ x₂ = b.equivFun ⟨x₂ - p, hsub2⟩ := by
      change M x₂ - M p = _; rw [← map_sub]
      simp [M, hproj ⟨x₂ - p, hsub2⟩]
    rw [h1, h2] at hEq
    exact sub_left_injective (congrArg Subtype.val (b.equivFun.injective hEq))
  exact ⟨ψ '' K, ⟨ψ, hψ_inj, rfl⟩⟩

/-- Two-face hypothesis `hPara` transfers under affine equivalence. -/
private lemma hPara_of_isAffineEquivSet {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hEq : IsAffineEquivSet K₁ K₂)
    (hPara : ∀ F, IsTwoFace K₁ F → VerticesOnTwoParallelLines F → IsParallelogram F) :
    ∀ F, IsTwoFace K₂ F → VerticesOnTwoParallelLines F → IsParallelogram F := by
  rcases hEq with ⟨e, hinj, rfl⟩
  intro F₂ hF₂ h2L₂
  rcases hF₂.1 with ⟨hsub₂, hne₂, φ₂, hφ₂nn, hF₂_eq⟩
  let F₁ : Set E₁ := {x ∈ K₁ | φ₂ (e x) = 0}
  have hF₁_img : e '' F₁ = F₂ := by
    ext y; constructor
    · rintro ⟨x, ⟨hxK, hx0⟩, rfl⟩
      rw [hF₂_eq]; exact ⟨⟨x, hxK, rfl⟩, hx0⟩
    · intro hy
      rw [hF₂_eq] at hy
      rcases hy.1 with ⟨x, hxK, rfl⟩
      exact ⟨x, ⟨hxK, hy.2⟩, rfl⟩
  have hinjF : Set.InjOn e (affineSpan ℝ F₁) := hinj.mono (affineSpan_mono ℝ fun _ h => h.1)
  have hF₁_dim : affineDim F₁ = 2 := by
    have := affineDim_image_of_injOn e hinjF
    rw [hF₁_img, hF₂.2] at this; exact this.symm
  have hF₁_2face : IsTwoFace K₁ F₁ := by
    refine ⟨⟨fun _ h => h.1, ?_, φ₂.comp e, fun x hx => hφ₂nn (e x) ⟨x, hx, rfl⟩, rfl⟩, hF₁_dim⟩
    obtain ⟨y, hy⟩ := hne₂
    rw [← hF₁_img] at hy
    rcases hy with ⟨x, hx, _⟩; exact ⟨x, hx⟩
  have h2L₁ : VerticesOnTwoParallelLines F₁ := by
    rcases h2L₂ with ⟨ψ, hψ⟩
    refine ⟨ψ.comp e, ?_⟩
    have himg : (ψ.comp e) '' {v | IsVertex F₁ v} = ψ '' {v | IsVertex F₂ v} := by
      ext r; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e x, hF₁_img ▸ (isVertex_image_iff_of_injOn e hinjF hx.1).mpr hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rcases (hF₁_img ▸ hy.1) with ⟨x, hx, rfl⟩
        exact ⟨x, (isVertex_image_iff_of_injOn e hinjF hx).mp (hF₁_img.symm ▸ hy), rfl⟩
    rw [himg]; exact hψ
  have hPar₁ := hPara F₁ hF₁_2face h2L₁
  exact ⟨hF₂.2, hF₁_img ▸ (isParallelotope_image_of_injOn e hinjF).mpr hPar₁.2⟩

/-- `vgProduct a 0 ks` (with `∀ k ∈ ks, 3 ≤ k`) satisfies `IsAffineProductOf IsThreeLevelFactor`. -/
private lemma vgProduct_zero_isAffineProductOf (a : ℕ) (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) :
    IsAffineProductOf IsThreeLevelFactor (vgProduct a 0 ks) := by
  have hks_pos : ∀ l : Fin ks.length, 1 ≤ ks.get l := fun l => by
    have := hks (ks.get l) (List.get_mem ks l); omega
  let r := a + ks.length
  let m : Fin r → ℕ := fun j =>
    if h : j.val < a then 1 else ks.get ⟨j.val - a, by omega⟩ - 1
  have hm_lt : ∀ (j : Fin r) (h : j.val < a), m j = 1 := fun j h => by simp [m, h]
  have hm_ge : ∀ (j : Fin r) (h : ¬ j.val < a), m j = ks.get ⟨j.val - a, by omega⟩ - 1 :=
    fun j h => by simp [m, h]
  let F : ∀ j : Fin r, Set (Fin (m j) → ℝ) := fun j =>
    if h : j.val < a then
      unitCube (m j)
    else
      let l : Fin ks.length := ⟨j.val - a, by omega⟩
      {w : Fin (m j) → ℝ |
        (fun q : Fin (ks.get l - 1) => w ⟨q.val, by rw [hm_ge j h]; exact q.isLt⟩) ∈
          (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm ''
              diagCubeQuotient (ks.get l)}
  have hF_fac : ∀ j : Fin r, IsThreeLevelFactor (F j) := fun j => by
    by_cases h : j.val < a
    · left
      refine ⟨hm_lt j h, ?_⟩
      simp only [F, h, ↓reduceDIte]
    · right; right
      let l : Fin ks.length := ⟨j.val - a, by omega⟩
      have hkl : 3 ≤ ks.get l := hks (ks.get l) (List.get_mem ks l)
      refine ⟨ks.get l, hkl, ?_⟩
      let eL : (Fin (m j) → ℝ) ≃ₗ[ℝ] diagCubeQuotientSpace (ks.get l) :=
        { toFun := fun w =>
            diagCubeQuotientEquiv (ks.get l) (hks_pos l)
              (fun q => w ⟨q.val, by rw [hm_ge j h]; exact q.isLt⟩)
          invFun := fun z q =>
            (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm z
              ⟨q.val, by rw [← hm_ge j h]; exact q.isLt⟩
          map_add' := fun w₁ w₂ => by rw [← map_add]; rfl
          map_smul' := fun c w => by rw [← map_smul]; rfl
          left_inv := fun w => by ext q; simp
          right_inv := fun z => by
            have h1 : (fun q : Fin (ks.get l - 1) =>
                (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm z ⟨q.val, by omega⟩) =
                (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm z := rfl
            change diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ = z
            rw [h1, LinearEquiv.apply_symm_apply] }
      refine ⟨eL.toAffineMap, fun _ _ _ _ heq => eL.injective heq, ?_⟩
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [F, h, ↓reduceDIte, Set.mem_setOf_eq] at hw
        rcases hw with ⟨y, hy, hy_eq⟩
        change diagCubeQuotientEquiv (ks.get l) (hks_pos l)
          (fun q => w ⟨q.val, by rw [hm_ge j h]; exact q.isLt⟩) ∈ diagCubeQuotient (ks.get l)
        rw [← hy_eq, LinearEquiv.apply_symm_apply]; exact hy
      · intro hz
        refine ⟨eL.symm z, ?_, ?_⟩
        · simp only [F, h, ↓reduceDIte, Set.mem_setOf_eq]
          exact ⟨z, hz, rfl⟩
        · exact eL.apply_symm_apply z
  let eProd : (((j : Fin r) → Fin (m j) → ℝ)) ≃ₗ[ℝ] VGProductSpace a 0 ks :=
    { toFun := fun x =>
        (fun p => x ⟨p.val, by omega⟩ ⟨0, by rw [hm_lt ⟨p.val, by omega⟩ p.isLt]; exact Nat.zero_lt_one⟩,
         Fin.elim0,
         fun l =>
           let j : Fin r := ⟨a + l.val, by omega⟩
           have hnot : ¬ (j.val < a) := by simp [j]
           diagCubeQuotientEquiv (ks.get l) (hks_pos l)
             (fun q => x j ⟨q.val, by
               have hmj : m j = ks.get l - 1 := by
                 rw [hm_ge j hnot]; congr 2; exact Fin.ext (by simp [j])
               rw [hmj]; exact q.isLt⟩))
      invFun := fun ⟨xa, _, xz⟩ j =>
        if h : j.val < a then
          fun _ => xa ⟨j.val, h⟩
        else
          let l : Fin ks.length := ⟨j.val - a, by omega⟩
          fun q => (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm
            (xz l) ⟨q.val, by rw [← hm_ge j h]; exact q.isLt⟩
      map_add' := fun x y => by
        refine Prod.ext (funext fun p => rfl) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun l => ?_))
        change diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ =
          diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ +
            diagCubeQuotientEquiv (ks.get l) (hks_pos l) _
        rw [← map_add]; rfl
      map_smul' := fun c x => by
        refine Prod.ext (funext fun p => rfl) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun l => ?_))
        change diagCubeQuotientEquiv (ks.get l) (hks_pos l) _ =
          c • diagCubeQuotientEquiv (ks.get l) (hks_pos l) _
        rw [← map_smul]; rfl
      left_inv := fun x => by
        have hcongr : ∀ {j₁ j₂ : Fin r} (hj : j₁ = j₂) (q₁ : Fin (m j₁)) (q₂ : Fin (m j₂)),
            q₁.val = q₂.val → x j₁ q₁ = x j₂ q₂ := by
          rintro j₁ _ rfl q₁ q₂ hq; congr 1; exact Fin.ext hq
        ext j q
        by_cases h : j.val < a
        · simp only [h, ↓reduceDIte]
          have hm1 : m j = 1 := hm_lt j h
          have hq0 : q.val = 0 := by have := q.isLt; omega
          exact hcongr (Fin.ext rfl) _ _ hq0.symm
        · simp only [h, ↓reduceDIte]
          rw [LinearEquiv.symm_apply_apply]
          exact hcongr (Fin.ext (by change a + (j.val - a) = j.val; omega)) _ _ rfl
      right_inv := fun ⟨xa, x0, xz⟩ => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun i => Fin.elim0 i) (funext fun l => ?_))
        · simp [p.isLt]
        · have hnot : ¬ (a + l.val < a) := by omega
          simp only [hnot, ↓reduceDIte]
          have hfun : ∀ (l₁ : Fin ks.length) (hl : l₁ = l),
              (fun q : Fin (ks.get l - 1) =>
                (diagCubeQuotientEquiv (ks.get l₁) (hks_pos l₁)).symm
                  (xz l₁) ⟨q.val, by rw [hl]; exact q.isLt⟩) =
              (diagCubeQuotientEquiv (ks.get l) (hks_pos l)).symm (xz l) := by
            rintro _ rfl; rfl
          rw [hfun _ (Fin.ext (by change a + l.val - a = l.val; omega)), LinearEquiv.apply_symm_apply] }
  have hImg : eProd '' Set.pi Set.univ F = vgProduct a 0 ks := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun p => ?_, fun i _ => Fin.elim0 i, fun l _ => ?_⟩
      · have hp := hx ⟨p.val, by omega⟩ (Set.mem_univ _)
        have hlt : (⟨p.val, by omega⟩ : Fin r).val < a := p.isLt
        simp only [F, hlt, ↓reduceDIte] at hp
        exact hp ⟨0, by rw [hm_lt ⟨p.val, by omega⟩ hlt]; exact Nat.zero_lt_one⟩
      · let j : Fin r := ⟨a + l.val, by omega⟩
        have hnot : ¬ (j.val < a) := by simp [j]
        have hj := hx j (Set.mem_univ _)
        simp only [F, hnot, ↓reduceDIte, Set.mem_setOf_eq] at hj
        have hmem_of_eq : ∀ {l₁ l₂ : Fin ks.length} (hl : l₁ = l₂)
            (f : Fin (ks.get l₂ - 1) → ℝ)
            (g : Fin (ks.get l₁ - 1) → ℝ),
            (∀ (q : Fin (ks.get l₂ - 1)), f q = g ⟨q.val, hl ▸ q.isLt⟩) →
            g ∈ (diagCubeQuotientEquiv (ks.get l₁) (hks_pos l₁)).symm '' diagCubeQuotient (ks.get l₁) →
            diagCubeQuotientEquiv (ks.get l₂) (hks_pos l₂) f ∈ diagCubeQuotient (ks.get l₂) := by
          rintro l₁ _ rfl f g hfg ⟨z, hz, hz_eq⟩
          have hEq : f = (diagCubeQuotientEquiv (ks.get l₁) (hks_pos l₁)).symm z := by
            ext q; rw [hfg q, ← hz_eq]
          rw [hEq, LinearEquiv.apply_symm_apply]; exact hz
        exact hmem_of_eq (Fin.ext (by change a + l.val - a = l.val; omega)) _ _
          (fun q => by congr 1) hj
    · rintro ⟨hxa, _, hxz⟩
      refine ⟨eProd.symm y, ?_, eProd.apply_symm_apply y⟩
      intro j _
      by_cases h : j.val < a
      · simp only [F, h, ↓reduceDIte]
        intro q
        simpa [eProd, h] using hxa ⟨j.val, h⟩
      · simp only [F, h, ↓reduceDIte, Set.mem_setOf_eq]
        let l : Fin ks.length := ⟨j.val - a, by omega⟩
        refine ⟨y.2.2 l, hxz l (Set.mem_univ l), ?_⟩
        ext q
        simp only [eProd, LinearEquiv.coe_symm_mk, h, ↓reduceDIte]
        rfl
  exact ⟨r, m, F, hF_fac, eProd.toAffineMap, fun _ _ _ _ h => eProd.injective h, hImg⟩

/-- Appending one `Fin 2 → ℝ` factor to an `IsAffineProductOf` product. -/
private lemma isAffineProductOf_prod_fin2 {P : ∀ {m : ℕ}, Set (Fin m → ℝ) → Prop}
    {mD : ℕ} {D : Set (Fin mD → ℝ)} {F2 : Set (Fin 2 → ℝ)}
    (hD : IsAffineProductOf P D) (hF2 : P F2) :
    IsAffineProductOf P (D ×ˢ F2) := by
  have hP_reindex : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (S : Set (Fin n₁ → ℝ)),
      P S → P {w : Fin n₂ → ℝ | (fun q : Fin n₁ => w ⟨q.val, by rw [← h]; exact q.isLt⟩) ∈ S} := by
    rintro n₁ _ rfl S hS
    exact hS
  rcases hD with ⟨rD, mD', FD, hFD_fac, eD, heD_inj, heD_img⟩
  let r := rD + 1
  let mAll : Fin r → ℕ := fun j => if h : j.val < rD then mD' ⟨j.val, h⟩ else 2
  have hm_lt : ∀ (j : Fin r) (h : j.val < rD), mAll j = mD' ⟨j.val, h⟩ := fun j h => by simp [mAll, h]
  have hm_ge : ∀ (j : Fin r) (h : ¬ j.val < rD), mAll j = 2 := fun j h => by simp [mAll, h]
  let FAll : ∀ j : Fin r, Set (Fin (mAll j) → ℝ) := fun j =>
    if h : j.val < rD then
      {w : Fin (mAll j) → ℝ |
        (fun q : Fin (mD' ⟨j.val, h⟩) => w ⟨q.val, by rw [hm_lt j h]; exact q.isLt⟩) ∈ FD ⟨j.val, h⟩}
    else
      {w : Fin (mAll j) → ℝ |
        (fun q : Fin 2 => w ⟨q.val, by rw [hm_ge j h]; exact q.isLt⟩) ∈ F2}
  have hFAll_fac : ∀ j : Fin r, P (FAll j) := fun j => by
    by_cases h : j.val < rD
    · simp only [FAll, h, ↓reduceDIte]
      exact hP_reindex (hm_lt j h).symm _ (hFD_fac ⟨j.val, h⟩)
    · simp only [FAll, h, ↓reduceDIte]
      exact hP_reindex (hm_ge j h).symm _ hF2
  let eSplit : (((j : Fin r) → Fin (mAll j) → ℝ)) ≃ₗ[ℝ]
      (((j : Fin rD) → Fin (mD' j) → ℝ) × (Fin 2 → ℝ)) :=
    { toFun := fun x =>
        (fun j q => x ⟨j.val, by omega⟩ ⟨q.val, by rw [hm_lt ⟨j.val, by omega⟩ j.isLt]; exact q.isLt⟩,
         fun q => x ⟨rD, by omega⟩ ⟨q.val, by rw [hm_ge ⟨rD, by omega⟩ (by simp)]; exact q.isLt⟩)
      invFun := fun ⟨xD, xF⟩ j =>
        if h : j.val < rD then
          fun q => xD ⟨j.val, h⟩ ⟨q.val, by rw [← hm_lt j h]; exact q.isLt⟩
        else
          fun q => xF ⟨q.val, by rw [← hm_ge j h]; exact q.isLt⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        have hcongr : ∀ {j₁ j₂ : Fin r} (hj : j₁ = j₂) (q₁ : Fin (mAll j₁)) (q₂ : Fin (mAll j₂)),
            q₁.val = q₂.val → x j₁ q₁ = x j₂ q₂ := by
          rintro j₁ _ rfl q₁ q₂ hq; congr 1; exact Fin.ext hq
        ext j q
        by_cases h : j.val < rD
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          exact hcongr (Fin.ext (by change rD = j.val; have := j.isLt; omega)) _ _ rfl
      right_inv := fun ⟨xD, xF⟩ => by
        refine Prod.ext ?_ ?_
        · ext j q; simp [j.isLt]
        · ext q; simp }
  have hSplit_img : eSplit '' Set.pi Set.univ FAll = (Set.pi Set.univ FD) ×ˢ F2 := by
    ext ⟨xD, xF⟩
    constructor
    · rintro ⟨x, hx, hEq⟩
      have hxD : xD = (eSplit x).1 := (congrArg Prod.fst hEq).symm
      have hxF : xF = (eSplit x).2 := (congrArg Prod.snd hEq).symm
      refine ⟨fun j _ => ?_, ?_⟩
      · have hj := hx ⟨j.val, by omega⟩ (Set.mem_univ _)
        have hlt : (⟨j.val, by omega⟩ : Fin r).val < rD := j.isLt
        simp only [FAll, hlt, ↓reduceDIte, Set.mem_setOf_eq] at hj
        rw [hxD]; exact hj
      · have hj := hx ⟨rD, by omega⟩ (Set.mem_univ _)
        have hnot : ¬ ((⟨rD, by omega⟩ : Fin r).val < rD) := by simp
        simp only [FAll, hnot, ↓reduceDIte, Set.mem_setOf_eq] at hj
        rw [hxF]; exact hj
    · rintro ⟨hxD, hxF⟩
      refine ⟨eSplit.symm (xD, xF), ?_, eSplit.apply_symm_apply _⟩
      intro j _
      by_cases h : j.val < rD
      · simp only [FAll, h, ↓reduceDIte, Set.mem_setOf_eq]
        simpa [eSplit, h] using hxD ⟨j.val, h⟩ (Set.mem_univ _)
      · simp only [FAll, h, ↓reduceDIte, Set.mem_setOf_eq]
        simpa [eSplit, h] using hxF
  let eProdDF : (((j : Fin rD) → Fin (mD' j) → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] ((Fin mD → ℝ) × (Fin 2 → ℝ)) :=
    AffineMap.prod (eD.comp (LinearMap.fst ℝ _ _).toAffineMap) (LinearMap.snd ℝ _ _).toAffineMap
  have heProdDF_inj : Set.InjOn eProdDF (affineSpan ℝ ((Set.pi Set.univ FD) ×ˢ F2)) := by
    have hspan_sub : affineSpan ℝ ((Set.pi Set.univ FD) ×ˢ F2) ≤
        (affineSpan ℝ (Set.pi Set.univ FD)).prod (affineSpan ℝ F2) := by
      rw [affineSpan_le]
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact ⟨subset_affineSpan ℝ _ ha, subset_affineSpan ℝ _ hb⟩
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
    have h1' := hspan_sub h1
    have h2' := hspan_sub h2
    have hfst : eD a₁ = eD a₂ := congrArg Prod.fst hEq
    have hsnd : b₁ = b₂ := congrArg Prod.snd hEq
    exact Prod.ext (heD_inj h1'.1 h2'.1 hfst) hsnd
  have heProdDF_img : eProdDF '' ((Set.pi Set.univ FD) ×ˢ F2) = D ×ˢ F2 := by
    ext ⟨dPt, fPt⟩
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
      have hdPt : eD a = dPt := congrArg Prod.fst hEq
      have hfPt : b = fPt := congrArg Prod.snd hEq
      exact ⟨hdPt ▸ heD_img ▸ ⟨a, ha, rfl⟩, hfPt ▸ hb⟩
    · rintro ⟨hdPt, hfPt⟩
      rcases (heD_img ▸ hdPt) with ⟨a, ha, rfl⟩
      exact ⟨(a, fPt), ⟨ha, hfPt⟩, rfl⟩
  obtain ⟨eFinal, hinjFinal, himgFinal⟩ :=
    isAffineEquivSet_trans
      ⟨eSplit.toAffineMap, fun _ _ _ _ h => eSplit.injective h, hSplit_img⟩
      ⟨eProdDF, heProdDF_inj, heProdDF_img⟩
  exact ⟨r, mAll, FAll, hFAll_fac, eFinal, hinjFinal, himgFinal⟩

/-- A Cartesian factor `D` of `K ≃ D ×ˢ F2` inherits `IsThreeLevel` and the 2-face parallelogram
condition by exposing a slice `D ×ˢ {fv}` at a vertex `fv` of `F2` and transporting directly into `K`. -/
private lemma prod_left_slice_inherit {E E₁ E₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {K : Set E} {D : Set E₁} {F2 : Set E₂}
    (hK_poly : IsPolytope K) (hK_3 : IsThreeLevel K)
    (hK_para : ∀ H, IsTwoFace K H → VerticesOnTwoParallelLines H → IsParallelogram H)
    (hEq : IsAffineEquivSet K (D ×ˢ F2))
    (hDne : D.Nonempty) (hF2_poly : IsPolytope F2) (hF2_ne : F2.Nonempty) :
    IsThreeLevel D ∧ (∀ G, IsTwoFace D G → VerticesOnTwoParallelLines G → IsParallelogram G) := by
  obtain ⟨VF2, hVF2_eq, hF2_hull⟩ := polytope_vertices_finset hF2_poly
  have hVF2_ne : VF2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hF2_hull
    obtain ⟨y, hy⟩ := hF2_ne; rw [hF2_hull] at hy; exact hy
  obtain ⟨fv, hfv_VF2⟩ := hVF2_ne
  have hfv_vert : IsVertex F2 fv := show fv ∈ {v | IsVertex F2 v} from hVF2_eq ▸ Finset.mem_coe.mpr hfv_VF2
  obtain ⟨ℓF, hℓF_strict⟩ := exists_strict_linear_of_vertex hF2_poly hfv_vert
  have hℓF_all : ∀ y ∈ F2, ℓF y ≤ ℓF fv ∧ (ℓF y = ℓF fv → y = fv) := by
    intro y hy
    rw [hF2_hull, convexHull_eq] at hy
    rcases hy with ⟨ι, s, w, u, hw0, hw1, huV, rfl⟩
    have hcm_eq : ℓF (s.centerMass w u) = ∑ i ∈ s, w i * ℓF (u i) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hle_i : ∀ i ∈ s, ℓF (u i) ≤ ℓF fv := fun i hi => by
      by_cases heq : u i = fv
      · rw [heq]
      · exact le_of_lt (hℓF_strict (u i) (show u i ∈ {v | IsVertex F2 v} from hVF2_eq ▸ huV i hi) heq)
    have hle : ℓF (s.centerMass w u) ≤ ℓF fv := by
      rw [hcm_eq]
      calc ∑ i ∈ s, w i * ℓF (u i) ≤ ∑ i ∈ s, w i * ℓF fv :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle_i i hi) (hw0 i hi)
        _ = (∑ i ∈ s, w i) * ℓF fv := (Finset.sum_mul _ _ _).symm
        _ = ℓF fv := by rw [hw1, one_mul]
    refine ⟨hle, fun hEq => ?_⟩
    rw [hcm_eq] at hEq
    have hsum_eq : ∑ i ∈ s, w i * ℓF (u i) = ∑ i ∈ s, w i * ℓF fv := by
      rw [hEq, ← Finset.sum_mul, hw1, one_mul]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun i hi =>
      mul_le_mul_of_nonneg_left (hle_i i hi) (hw0 i hi)).mp hsum_eq
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    calc ∑ i ∈ s, w i • u i = ∑ i ∈ s, w i • fv := Finset.sum_congr rfl fun i hi => by
          by_cases hwi : w i = 0
          · simp [hwi]
          · have hℓi : ℓF (u i) = ℓF fv := mul_left_cancel₀ hwi (hterm_eq i hi)
            by_contra hne
            have hlt := hℓF_strict (u i) (show u i ∈ {v | IsVertex F2 v} from hVF2_eq ▸ huV i hi)
              (fun h => hne (by rw [h]))
            linarith
      _ = (∑ i ∈ s, w i) • fv := (Finset.sum_smul).symm
      _ = fv := by rw [hw1, one_smul]
  let φv : E₂ →ᵃ[ℝ] ℝ := AffineMap.const ℝ E₂ (ℓF fv) - ℓF.toAffineMap
  have hφv_nn : ∀ y ∈ F2, 0 ≤ φv y := fun y hy => sub_nonneg.mpr (hℓF_all y hy).1
  have hφv_zero : ∀ y ∈ F2, φv y = 0 ↔ y = fv := fun y hy => by
    change ℓF fv - ℓF y = 0 ↔ y = fv
    exact ⟨fun h0 => (hℓF_all y hy).2 (by linarith), fun h => by rw [h, sub_self]⟩
  rcases hEq with ⟨f, hf_inj, hf_img⟩
  let embD : E₁ →ᵃ[ℝ] (E₁ × E₂) :=
    AffineMap.prod (AffineMap.id ℝ E₁) (AffineMap.const ℝ E₁ fv)
  have hembD_inj : Function.Injective embD := fun x₁ x₂ h => congrArg Prod.fst h
  have hDF2_poly : IsPolytope (D ×ˢ F2) := hf_img ▸ isPolytope_image_of_affineMap hK_poly f
  have hDF2_3 : IsThreeLevel (D ×ˢ F2) := isKLevel_of_isAffineEquivSet ⟨f, hf_inj, hf_img⟩ hK_3
  have hDfv_exp : IsExposedFace (D ×ˢ F2) (D ×ˢ {fv}) := by
    refine ⟨fun ⟨x, y⟩ ⟨hx, hy⟩ => ⟨hx, by rw [Set.mem_singleton_iff.mp hy]; exact hfv_vert.1⟩,
      by obtain ⟨d₀, hd₀⟩ := hDne; exact ⟨(d₀, fv), hd₀, rfl⟩,
      φv.comp (LinearMap.snd ℝ E₁ E₂).toAffineMap,
      fun ⟨_, y⟩ ⟨_, hy⟩ => hφv_nn y hy, ?_⟩
    ext ⟨x, y⟩
    change (x ∈ D ∧ y = fv) ↔ (x ∈ D ∧ y ∈ F2) ∧ φv y = 0
    constructor
    · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hfv_vert.1⟩, (hφv_zero _ hfv_vert.1).mpr rfl⟩
    · rintro ⟨⟨hx, hy⟩, h0⟩; exact ⟨hx, (hφv_zero y hy).mp h0⟩
  have hembD_img : embD '' D = D ×ˢ {fv} := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨a, ha, hEq⟩
      exact ⟨(congrArg Prod.fst hEq) ▸ ha, (congrArg Prod.snd hEq).symm⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x, hx, Prod.ext rfl (Set.mem_singleton_iff.mp hy).symm⟩
  have hD_equiv : IsAffineEquivSet (D ×ˢ {fv}) D :=
    isAffineEquivSet_symm ⟨embD, fun _ _ _ _ h => hembD_inj h, hembD_img⟩
  have hD_3 : IsThreeLevel D :=
    isKLevel_of_isAffineEquivSet hD_equiv (hDfv_exp.isKLevel hDF2_poly hDF2_3)
  refine ⟨hD_3, ?_⟩
  intro G hG h2L
  rcases hG.1 with ⟨hGD, hGne, φG, hφG_nn, hG_eq⟩
  -- Expose H := {x ∈ K | (f x).1 ∈ G ∧ (f x).2 = fv} = f⁻¹(G ×ˢ {fv}) ∩ K directly in K!
  let H : Set E := {x ∈ K | f x ∈ G ×ˢ ({fv} : Set E₂)}
  have hH_exp : IsExposedFace K H := by
    let ψH : E →ᵃ[ℝ] ℝ :=
      φG.comp ((LinearMap.fst ℝ E₁ E₂).toAffineMap.comp f) +
      φv.comp ((LinearMap.snd ℝ E₁ E₂).toAffineMap.comp f)
    have hψH_nn : ∀ x ∈ K, 0 ≤ ψH x := fun x hx => by
      have hfx : f x ∈ D ×ˢ F2 := hf_img ▸ ⟨x, hx, rfl⟩
      exact add_nonneg (hφG_nn (f x).1 hfx.1) (hφv_nn (f x).2 hfx.2)
    have hH_ne : H.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hGne
      have hmem : (g₀, fv) ∈ D ×ˢ F2 := ⟨hGD hg₀, hfv_vert.1⟩
      rcases (hf_img ▸ hmem) with ⟨x₀, hx₀K, hx₀eq⟩
      exact ⟨x₀, hx₀K, hx₀eq ▸ ⟨hg₀, rfl⟩⟩
    refine ⟨fun _ h => h.1, hH_ne, ψH, hψH_nn, ?_⟩
    ext x
    change (x ∈ K ∧ (f x).1 ∈ G ∧ (f x).2 = fv) ↔ x ∈ K ∧ φG (f x).1 + φv (f x).2 = 0
    constructor
    · rintro ⟨hxK, h1, h2⟩
      have h10 : φG (f x).1 = 0 := (hG_eq ▸ h1).2
      have h20 : φv (f x).2 = 0 := (hφv_zero _ (h2.symm ▸ hfv_vert.1)).mpr h2
      exact ⟨hxK, by linarith⟩
    · rintro ⟨hxK, hsum⟩
      have hfx : f x ∈ D ×ˢ F2 := hf_img ▸ ⟨x, hxK, rfl⟩
      have h1nn := hφG_nn (f x).1 hfx.1
      have h2nn := hφv_nn (f x).2 hfx.2
      have h10 : φG (f x).1 = 0 := by linarith
      have h20 : φv (f x).2 = 0 := by linarith
      exact ⟨hxK, hG_eq ▸ ⟨hfx.1, h10⟩, (hφv_zero _ hfx.2).mp h20⟩
  -- Map H → G via (LinearMap.fst ℝ E₁ E₂).toAffineMap.comp f!
  let πG : E →ᵃ[ℝ] E₁ := (LinearMap.fst ℝ E₁ E₂).toAffineMap.comp f
  have hπG_img : πG '' H = G := by
    ext a; constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx.1
    · intro ha
      have hmem : (a, fv) ∈ D ×ˢ F2 := ⟨hGD ha, hfv_vert.1⟩
      rcases (hf_img ▸ hmem) with ⟨x, hxK, hxeq⟩
      refine ⟨x, ⟨hxK, hxeq ▸ ⟨ha, rfl⟩⟩, ?_⟩
      change (f x).1 = a; rw [hxeq]
  have hπG_inj : Set.InjOn πG (affineSpan ℝ H) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hH_sub_span : affineSpan ℝ H ≤ affineSpan ℝ K := affineSpan_mono ℝ hH_exp.1
    have hfx_snd : ∀ x ∈ H, (f x).2 = fv := fun x hx => Set.mem_singleton_iff.mp hx.2.2
    have hker_snd : vectorSpan ℝ H ≤ LinearMap.ker ((LinearMap.snd ℝ E₁ E₂).comp f.linear) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      change (LinearMap.snd ℝ E₁ E₂) (f.linear (a -ᵥ b)) = 0
      rw [f.linear_apply_vsub]
      change (f a - f b).2 = 0
      rw [Prod.snd_sub, hfx_snd a ha, hfx_snd b hb, sub_self]
    have hdiff_snd : (f x₁ - f x₂).2 = 0 := by
      have h1 := hker_snd (sub_mem_vectorSpan_of_mem_affineSpan hx₁ hx₂)
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at h1
      have hlin := f.linear_apply_vsub x₁ x₂
      simp only [vsub_eq_sub] at hlin
      rwa [hlin] at h1
    have hf_eq : f x₁ = f x₂ := Prod.ext hEq (sub_eq_zero.mp hdiff_snd)
    exact hf_inj (hH_sub_span hx₁) (hH_sub_span hx₂) hf_eq
  have hH_dim : affineDim H = 2 := by
    have h1 := affineDim_image_of_injOn πG hπG_inj
    rw [hπG_img, hG.2] at h1; exact h1.symm
  have hH_2L : VerticesOnTwoParallelLines H := by
    rcases h2L with ⟨ψ2, hψ2⟩
    refine ⟨ψ2.comp πG, ?_⟩
    have himg2 : (ψ2.comp πG) '' {v | IsVertex H v} = ψ2 '' {v | IsVertex G v} := by
      ext r; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨πG x, hπG_img ▸ (isVertex_image_iff_of_injOn πG hπG_inj hx.1).mpr hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rcases (hπG_img ▸ ha.1) with ⟨x, hxH, rfl⟩
        exact ⟨x, (isVertex_image_iff_of_injOn πG hπG_inj hxH).mp (hπG_img.symm ▸ ha), rfl⟩
    rw [himg2]; exact hψ2
  have hH_par : IsParallelogram H := hK_para H ⟨hH_exp, hH_dim⟩ hH_2L
  exact ⟨hG.2, hπG_img ▸ (isParallelotope_image_of_injOn πG hπG_inj).mpr hH_par.2⟩

set_option maxHeartbeats 800000 in
/-- Universe-0 inductive core of `theorem_1_8_structural`. -/
private lemma theorem_1_8_structural_fin :
    ∀ d : ℕ, 1 ≤ d →
      ∀ (n : ℕ) (K : Set (Fin n → ℝ)),
        IsPolytope K → affineDim K = d → IsThreeLevel K →
        (∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F) →
        IsAffineProductOf IsThreeLevelFactor K := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 n K hPoly hdim h3 hPara
    by_cases hSym : ∀ F, IsTwoFace K F → IsCentrallySymmetric F
    · obtain ⟨a, ks, _, hks, hEq⟩ := lemma_4_3_blocks hPoly (hdim ▸ hd1) h3 hSym
      exact isAffineProductOf_of_isAffineEquivSet hEq (vgProduct_zero_isAffineProductOf a ks hks)
    · push Not at hSym
      rcases hSym with ⟨F, hF, hNotSym⟩
      obtain ⟨m, D, hDPoly, hDne, hEqDF⟩ := lemma_4_2 hPoly (hdim ▸ hd1) h3 hPara hF hNotSym
      -- Embed F into Fin 2 → ℝ via affine equivalence
      have hF_poly : IsPolytope F := hF.1.isPolytope hPoly
      have hF_3 : IsThreeLevel F := hF.1.isKLevel hPoly h3
      have hF_ne : F.Nonempty := hF.1.2.1
      obtain ⟨F2_raw, hF2_raw⟩ := exists_affineEquiv_fin hF_ne
      let eCast2 : (Fin (affineDim F) → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        LinearEquiv.funCongrLeft ℝ ℝ (finCongr hF.2.symm)
      let F2 : Set (Fin 2 → ℝ) := eCast2 '' F2_raw
      have hF2_eq : IsAffineEquivSet F F2 :=
        isAffineEquivSet_trans hF2_raw ⟨eCast2.toAffineMap, fun _ _ _ _ h => eCast2.injective h, rfl⟩
      rcases hF2_eq with ⟨ψF, hψF_inj, hψF_img⟩
      have hF2_fac : IsThreeLevelFactor F2 :=
        Or.inr (Or.inl ⟨hψF_img ▸ isPolytope_image_of_affineMap hF_poly ψF,
          (hψF_img ▸ affineDim_image_of_injOn ψF hψF_inj).trans hF.2,
          isKLevel_of_isAffineEquivSet ⟨ψF, hψF_inj, hψF_img⟩ hF_3⟩)
      -- K is affinely equivalent to D ×ˢ F2
      have hEqDF2 : IsAffineEquivSet K (D ×ˢ F2) := by
        let eMap : ((Fin m → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] ((Fin m → ℝ) × (Fin 2 → ℝ)) :=
          AffineMap.prod (LinearMap.fst ℝ _ _).toAffineMap (ψF.comp (LinearMap.snd ℝ _ _).toAffineMap)
        have heMap_inj : Set.InjOn eMap (affineSpan ℝ (D ×ˢ F)) := by
          have hspan_sub : affineSpan ℝ (D ×ˢ F) ≤ (affineSpan ℝ D).prod (affineSpan ℝ F) := by
            rw [affineSpan_le]; rintro ⟨a, b⟩ ⟨ha, hb⟩
            exact ⟨subset_affineSpan ℝ _ ha, subset_affineSpan ℝ _ hb⟩
          intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
          have hfst : a₁ = a₂ := congrArg Prod.fst hEq
          have hsnd : ψF b₁ = ψF b₂ := congrArg Prod.snd hEq
          exact Prod.ext hfst (hψF_inj (hspan_sub h1).2 (hspan_sub h2).2 hsnd)
        have heMap_img : eMap '' (D ×ˢ F) = D ×ˢ F2 := by
          ext ⟨x, y⟩; constructor
          · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
            have hx : a = x := congrArg Prod.fst hEq
            have hy : ψF b = y := congrArg Prod.snd hEq
            exact ⟨hx ▸ ha, hy ▸ hψF_img ▸ ⟨b, hb, rfl⟩⟩
          · rintro ⟨hx, hy⟩
            rcases (hψF_img ▸ hy) with ⟨b, hb, rfl⟩
            exact ⟨(x, b), ⟨hx, hb⟩, rfl⟩
        exact isAffineEquivSet_trans hEqDF ⟨eMap, heMap_inj, heMap_img⟩
      -- Compute affineDim (D ×ˢ F2) = affineDim D + 2
      have hF2_dim : affineDim F2 = 2 := by
        rw [← hψF_img, affineDim_image_of_injOn ψF hψF_inj, hF.2]
      have hF2_ne : F2.Nonempty := by
        obtain ⟨y, hy⟩ := hF_ne; exact ⟨ψF y, hψF_img ▸ ⟨y, hy, rfl⟩⟩
      have hdim_prod : affineDim (D ×ˢ F2) = affineDim D + 2 := by
        obtain ⟨d₀, hd₀⟩ := hDne
        obtain ⟨f₀, hf₀⟩ := hF2_ne
        have hvec : vectorSpan ℝ (D ×ˢ F2) = (vectorSpan ℝ D).prod (vectorSpan ℝ F2) := by
          apply le_antisymm
          · rw [vectorSpan_def, Submodule.span_le]
            rintro ⟨u, v⟩ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hEq⟩
            have hu : x₁ - x₂ = u := congrArg Prod.fst hEq
            have hv : y₁ - y₂ = v := congrArg Prod.snd hEq
            exact ⟨hu ▸ vsub_mem_vectorSpan ℝ hx₁ hx₂, hv ▸ vsub_mem_vectorSpan ℝ hy₁ hy₂⟩
          · rintro ⟨u, v⟩ ⟨hu, hv⟩
            have hu' : (u, (0 : Fin 2 → ℝ)) ∈ vectorSpan ℝ (D ×ˢ F2) := by
              have hsub : vectorSpan ℝ D ≤ (vectorSpan ℝ (D ×ˢ F2)).comap (LinearMap.inl ℝ (Fin m → ℝ) (Fin 2 → ℝ)) := by
                rw [vectorSpan_def, Submodule.span_le]
                rintro w ⟨x₁, hx₁, x₂, hx₂, rfl⟩
                change (x₁ - x₂, (0 : Fin 2 → ℝ)) ∈ vectorSpan ℝ (D ×ˢ F2)
                have := vsub_mem_vectorSpan ℝ (Set.mk_mem_prod hx₁ hf₀) (Set.mk_mem_prod hx₂ hf₀)
                simpa [vsub_eq_sub] using this
              exact hsub hu
            have hv' : ((0 : Fin m → ℝ), v) ∈ vectorSpan ℝ (D ×ˢ F2) := by
              have hsub : vectorSpan ℝ F2 ≤ (vectorSpan ℝ (D ×ˢ F2)).comap (LinearMap.inr ℝ (Fin m → ℝ) (Fin 2 → ℝ)) := by
                rw [vectorSpan_def, Submodule.span_le]
                rintro w ⟨y₁, hy₁, y₂, hy₂, rfl⟩
                change ((0 : Fin m → ℝ), y₁ - y₂) ∈ vectorSpan ℝ (D ×ˢ F2)
                have := vsub_mem_vectorSpan ℝ (Set.mk_mem_prod hd₀ hy₁) (Set.mk_mem_prod hd₀ hy₂)
                simpa [vsub_eq_sub] using this
              exact hsub hv
            simpa using Submodule.add_mem _ hu' hv'
        let eProdVec : ((vectorSpan ℝ D).prod (vectorSpan ℝ F2)) ≃ₗ[ℝ]
            (vectorSpan ℝ D × vectorSpan ℝ F2) :=
          { toFun := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
            invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hfr : Module.finrank ℝ ((vectorSpan ℝ D).prod (vectorSpan ℝ F2)) =
            Module.finrank ℝ (vectorSpan ℝ D) + Module.finrank ℝ (vectorSpan ℝ F2) := by
          rw [eProdVec.finrank_eq, Module.finrank_prod]
        change Module.finrank ℝ (vectorSpan ℝ (D ×ˢ F2)) = Module.finrank ℝ (vectorSpan ℝ D) + 2
        rw [hvec, hfr]
        have : Module.finrank ℝ (vectorSpan ℝ F2) = 2 := hF2_dim
        omega
      have hdim_D : affineDim D + 2 = d := by
        rcases hEqDF2 with ⟨e, hinj, himg⟩
        have h1 := affineDim_image_of_injOn e hinj
        rw [himg, hdim_prod, hdim] at h1
        exact h1
      by_cases hD0 : affineDim D = 0
      · -- D is a single point, so D ×ˢ F2 ≃ F2
        obtain ⟨d₀, hd₀⟩ := hDne
        have hD_eq : D = {d₀} := by
          ext x; constructor
          · intro hx
            have hsub : x - d₀ ∈ vectorSpan ℝ D := vsub_mem_vectorSpan ℝ hx hd₀
            have hbot : vectorSpan ℝ D = ⊥ := Submodule.finrank_eq_zero.mp hD0
            rw [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
            exact hsub
          · rintro rfl; exact hd₀
        let e1 : ((j : Fin 1) → Fin 2 → ℝ) →ᵃ[ℝ] ((Fin m → ℝ) × (Fin 2 → ℝ)) :=
          AffineMap.prod (AffineMap.const ℝ _ d₀)
            (LinearEquiv.funUnique (Fin 1) ℝ (Fin 2 → ℝ)).toLinearMap.toAffineMap
        have he1_inj : Function.Injective e1 := fun g₁ g₂ hEq => by
          have h := congrArg Prod.snd hEq
          ext j q; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          exact congrFun h q
        have he1_img : e1 '' Set.pi Set.univ (fun _ : Fin 1 => F2) = D ×ˢ F2 := by
          rw [hD_eq]; ext ⟨x, y⟩; constructor
          · rintro ⟨g, hg, hEq⟩
            have hx : d₀ = x := congrArg Prod.fst hEq
            have hy : g 0 = y := congrArg Prod.snd hEq
            exact ⟨hx.symm, hy ▸ hg 0 (Set.mem_univ 0)⟩
          · rintro ⟨rfl, hy⟩
            exact ⟨fun _ => y, fun _ _ => hy, rfl⟩
        exact isAffineProductOf_of_isAffineEquivSet hEqDF2
          ⟨1, fun _ => 2, fun _ => F2, fun _ => hF2_fac, e1, fun _ _ _ _ h => he1_inj h, he1_img⟩
      · -- 1 ≤ affineDim D < d: expose D ×ˢ {fv} in K ≃ D ×ˢ F2, inherit hypotheses, recurse!
        have hD_pos : 1 ≤ affineDim D := by omega
        have hF2_poly : IsPolytope F2 := hψF_img ▸ isPolytope_image_of_affineMap hF_poly ψF
        obtain ⟨hD_3, hD_para⟩ := prod_left_slice_inherit hPoly h3 hPara hEqDF2 hDne hF2_poly hF2_ne
        have hD_prod := ih (affineDim D) (by omega) hD_pos m D hDPoly rfl hD_3 hD_para
        exact isAffineProductOf_of_isAffineEquivSet hEqDF2 (isAffineProductOf_prod_fin2 hD_prod hF2_fac)

/-- **Structural factorization of Theorem 1.8:** iterating Lemma 4.2 and applying Lemma 4.3. -/
theorem theorem_1_8_structural {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K)
    (hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F) :
    IsAffineProductOf IsThreeLevelFactor K := by
  obtain ⟨K₀, hEq⟩ := exists_affineEquiv_fin (nonempty_of_one_le_affineDim hd)
  rcases hEq with ⟨e, hinj, rfl⟩
  have hK₀_poly : IsPolytope (e '' K) := isPolytope_image_of_affineMap hPoly e
  have hK₀_dim : affineDim (e '' K) = affineDim K := affineDim_image_of_injOn e hinj
  have hK₀_3 : IsThreeLevel (e '' K) := isKLevel_of_isAffineEquivSet ⟨e, hinj, rfl⟩ h3
  have hK₀_para := hPara_of_isAffineEquivSet ⟨e, hinj, rfl⟩ hPara
  exact isAffineProductOf_of_isAffineEquivSet ⟨e, hinj, rfl⟩
    (theorem_1_8_structural_fin (affineDim K) hd (affineDim K) (e '' K) hK₀_poly hK₀_dim hK₀_3 hK₀_para)

end FactorSplitting

end FewLevelIllumination
