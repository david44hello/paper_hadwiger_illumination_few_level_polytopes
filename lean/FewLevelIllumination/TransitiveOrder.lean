-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.VertexGenerated
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 4.4: Ordering the Targets and Theorem 1.9

Intermediate selection lemma and complete compared theorem proof:
- Intermediate lemma `lemma_4_5` (`\label{lem:order}`): Direct Borel earliest-active selection giving
  `V_μ(Y) - V_μ(Q) ≥ m(Y) - #Q` for any interior Borel probability measure `μ`,
- Complete theorem `theorem_1_9_proof` (`\label{thm:light}`): For a full-dimensional three-level `d`-polytope `K`
  and `Y = Q ⊔ P` with `Q` independent and `P ⊆ V(K)` transitively orientable,
  `m(Y) ≤ V_μ(Y)`, `m(Y) ≤ |K + Y| / |K| ≤ 2^d`, and `m(Y) = 2^d ↔ IsParallelotope K ∧ V(K) ⊆ Y`.
-/

@[expose] public section

namespace FewLevelIllumination

open scoped ENNReal Pointwise
open MeasureTheory

section TransitiveOrderHelpers

/-- Full-dimensional facet H-representation and interior/illumination characterization for a
polytope `K ⊆ Fin d → ℝ` (`affineDim K = d ≥ 1`). -/
private lemma exists_facet_system_fullDim {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hPoly : IsPolytope K) (hdim : affineDim K = d) :
    ∃ (k : ℕ) (F : Fin k → Set (Fin d → ℝ)) (φ : Fin k → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)),
      (∀ j, IsFacet K (F j) ∧ (∀ z ∈ K, 0 ≤ φ j z) ∧ F j = {z ∈ K | φ j z = 0}) ∧
      K = {z | ∀ j : Fin k, 0 ≤ φ j z} ∧
      interior K = {z | ∀ j : Fin k, 0 < φ j z} ∧
      (∀ x ∈ K, ∀ v : Fin d → ℝ,
        IlluminatesBy K v x ↔ ∀ j : Fin k, φ j x = 0 → 0 < (φ j).linear v) := by
  classical
  have ⟨S, hKS⟩ := hPoly
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have htop : affineSpan ℝ K = ⊤ := affineSpan_eq_top_of_affineDim_eq hKne hdim
  have hint_eq : intrinsicInterior ℝ K = interior K :=
    intrinsicInterior_eq_interior_of_affineDim_eq hKne hdim
  have hHfin : {H : Set (Fin d → ℝ) | IsFacet K H}.Finite := finite_facets hPoly
  let Hfin := hHfin.toFinset
  let eH := Hfin.equivFin
  let F : Fin Hfin.card → Set (Fin d → ℝ) := fun j => (eH.symm j).1
  have hF_isFacet : ∀ j, IsFacet K (F j) := fun j => hHfin.mem_toFinset.mp (eH.symm j).2
  have hF_all : {H : Set (Fin d → ℝ) | IsFacet K H} ⊆ Set.range F := fun H hH =>
    ⟨eH ⟨H, hHfin.mem_toFinset.mpr hH⟩, by simp [F]⟩
  choose φ hφ using fun j => (hF_isFacet j).2.2.2.1
  have hKeq : K = {z | ∀ j : Fin Hfin.card, 0 ≤ φ j z} := by
    ext x
    constructor
    · exact fun hx j => (hφ j).1 x hx
    · intro hnn
      by_contra hxK
      obtain ⟨H, ψ, hH, hψ_nn, hH_eq, hψx_neg⟩ :=
        exists_facet_separating_fullDim hd (hKS ▸ hdim) (hKS ▸ hxK)
      rw [← hKS] at hH hψ_nn hH_eq
      obtain ⟨j, hj⟩ := hF_all hH
      have hEqH : H = F j := hj.symm
      obtain ⟨p, hpH⟩ := hH.2.1
      have hpK : p ∈ K := hH.1 hpH
      have hψp : ψ p = 0 := (hH_eq ▸ hpH).2
      have hφp : φ j p = 0 := ((hφ j).2 ▸ (hEqH ▸ hpH)).2
      have hex_q : ∃ q ∈ K, q ∉ H := by
        by_contra hall; push Not at hall
        exact hH.2.2.1 (Set.Subset.antisymm hH.1 hall)
      obtain ⟨q, hqK, hqH⟩ := hex_q
      have hψq_pos : 0 < ψ q :=
        lt_of_le_of_ne (hψ_nn q hqK) (Ne.symm fun h0 => hqH (hH_eq ▸ ⟨hqK, h0⟩))
      have hφq_pos : 0 < φ j q :=
        lt_of_le_of_ne ((hφ j).1 q hqK) (Ne.symm fun h0 => hqH (hEqH ▸ (hφ j).2 ▸ ⟨hqK, h0⟩))
      have hφ_ne : ∃ v ∈ vectorSpan ℝ K, (φ j).linear v ≠ 0 := by
        refine ⟨q - p, vsub_mem_vectorSpan ℝ hqK hpK, ?_⟩
        have h2 := (φ j).map_vadd p (q - p)
        simp only [vadd_eq_add, sub_add_cancel] at h2
        linarith
      obtain ⟨c, hc⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hH.1) hH.2.2.2.2
        (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => ((hφ j).2 ▸ (hEqH ▸ hz)).2))
        (affineMap_linear_eq_zero_of_const_on (c := 0) (fun z hz => (hH_eq ▸ hz).2))
        hφ_ne
      have hvec_top : vectorSpan ℝ K = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
      have hscale : ∀ z : Fin d → ℝ, ψ z = c * φ j z := fun z => by
        have h1 := ψ.map_vadd p (z - p)
        have h2 := (φ j).map_vadd p (z - p)
        simp only [vadd_eq_add, sub_add_cancel] at h1 h2
        have h3 := hc (z - p) (hvec_top.symm ▸ Submodule.mem_top)
        rw [h1, h2, hψp, hφp, add_zero, add_zero, h3]
      have hcq := hscale q
      have hc_pos : 0 < c := by nlinarith
      have hcx := hscale x
      have hnnj := hnn j
      nlinarith
  have hint_char : interior K = {z | ∀ j : Fin Hfin.card, 0 < φ j z} := by
    apply Set.Subset.antisymm
    · intro z hz j
      have hzK : z ∈ K := interior_subset hz
      have hnn : 0 ≤ φ j z := (hφ j).1 z hzK
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        have hex_q : ∃ q ∈ K, q ∉ F j := by
          by_contra hall; push Not at hall
          exact (hF_isFacet j).2.2.1 (Set.Subset.antisymm (hF_isFacet j).1 hall)
        obtain ⟨q, hqK, hqF⟩ := hex_q
        have hφq_pos : 0 < φ j q :=
          lt_of_le_of_ne ((hφ j).1 q hqK) (Ne.symm fun h => hqF ((hφ j).2 ▸ ⟨hqK, h⟩))
        have hvec_top : vectorSpan ℝ K = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
        obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior
          (hint_eq.symm ▸ hz) (v := q - z) (hvec_top.symm ▸ Submodule.mem_top)
        have hmemK : z + (-(δ / 2)) • (q - z) ∈ K :=
          intrinsicInterior_subset (hδmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))
        have hval : φ j (z + (-(δ / 2)) • (q - z)) = -(δ / 2) * φ j q := by
          have h1 := (φ j).map_vadd z ((-(δ / 2)) • (q - z))
          have h2 := (φ j).map_vadd z (q - z)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel, ← h0, add_zero] at h1 h2
          rw [add_comm] at h1
          nlinarith
        have hnn2 := (hφ j).1 _ hmemK
        nlinarith
      · exact hpos
    · have hopen : IsOpen {z | ∀ j : Fin Hfin.card, 0 < φ j z} := by
        have hEq : {z | ∀ j : Fin Hfin.card, 0 < φ j z} =
            ⋂ j : Fin Hfin.card, (fun z => φ j z) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext z; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (φ j).continuous_of_finiteDimensional
      exact interior_maximal (fun z hz => hKeq ▸ fun j => le_of_lt (hz j)) hopen
  have hillum_char : ∀ x ∈ K, ∀ v : Fin d → ℝ,
      IlluminatesBy K v x ↔ ∀ j : Fin Hfin.card, φ j x = 0 → 0 < (φ j).linear v := by
    intro x hxK v
    constructor
    · rintro ⟨s, hs, hmem⟩ j h0
      rw [hint_eq, hint_char] at hmem
      have hpos : 0 < φ j (x + s • v) := hmem j
      have h1 := (φ j).map_vadd x (s • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, h0, add_zero] at h1
      rw [add_comm] at h1
      rw [h1] at hpos
      nlinarith
    · intro hall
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
      rw [hint_eq, hint_char]
      intro j
      have h1 := (φ j).map_vadd x (s • v)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at h1
      rw [add_comm] at h1; rw [h1]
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

/-- ENNReal domination mass `V_μ^*(Y) = ∫⁻ z, (Y.sup fun y => dμ_y/dν_Y) ∂ν_Y`. -/
private noncomputable def measureUnionMassENN {d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) : ℝ≥0∞ :=
  let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ y ∈ Y, translateMeasure μ y
  ∫⁻ z, (Y.sup fun y => (translateMeasure μ y).rnDeriv ν z) ∂ν

private lemma measureUnionMass_eq_toReal {d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) :
    measureUnionMass μ Y = (measureUnionMassENN μ Y).toReal := rfl

private lemma finset_sum_measure_apply {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Measure (Fin d → ℝ)) (t : Set (Fin d → ℝ)) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma translateMeasure_isProb {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    [MeasureTheory.IsProbabilityMeasure μ] (y : Fin d → ℝ) :
    MeasureTheory.IsProbabilityMeasure (translateMeasure μ y) := by
  constructor
  dsimp only [translateMeasure]
  rw [Measure.map_apply (measurable_add_const y) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma sum_translateMeasure_isFinite {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    [MeasureTheory.IsProbabilityMeasure μ] (Y : Finset (Fin d → ℝ)) :
    MeasureTheory.IsFiniteMeasure (∑ y ∈ Y, translateMeasure μ y) := by
  classical
  constructor
  rw [finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun y _ => ?_
  haveI := translateMeasure_isProb μ y
  exact MeasureTheory.measure_lt_top _ _

private lemma translateMeasure_le_sum {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    {Y : Finset (Fin d → ℝ)} {y : Fin d → ℝ} (hy : y ∈ Y) :
    translateMeasure μ y ≤ ∑ z ∈ Y, translateMeasure μ z := by
  classical
  intro s
  rw [finset_sum_measure_apply]
  exact Finset.single_le_sum (f := fun z => translateMeasure μ z s) (fun _ _ => zero_le) hy

/-- The canonical dominating measure `ρ Y` whose total mass is `measureUnionMassENN μ Y`. -/
private noncomputable def domMeasure {d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ y ∈ Y, translateMeasure μ y
  ν.withDensity (fun z => Y.sup fun y => (translateMeasure μ y).rnDeriv ν z)

private lemma domMeasure_univ {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    (Y : Finset (Fin d → ℝ)) :
    domMeasure μ Y Set.univ = measureUnionMassENN μ Y := by
  simp only [domMeasure, measureUnionMassENN, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.Measure.restrict_univ]

private lemma translateMeasure_le_domMeasure {d : ℕ} (μ : MeasureTheory.Measure (Fin d → ℝ))
    [MeasureTheory.IsProbabilityMeasure μ] {Y : Finset (Fin d → ℝ)} {y : Fin d → ℝ} (hy : y ∈ Y) :
    translateMeasure μ y ≤ domMeasure μ Y := by
  let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ z ∈ Y, translateMeasure μ z
  haveI : MeasureTheory.IsFiniteMeasure ν := sum_translateMeasure_isFinite μ Y
  haveI : MeasureTheory.IsProbabilityMeasure (translateMeasure μ y) := translateMeasure_isProb μ y
  have hle : translateMeasure μ y ≤ ν := translateMeasure_le_sum μ hy
  have hac : translateMeasure μ y ≪ ν := MeasureTheory.Measure.absolutelyContinuous_of_le hle
  have hwd : ν.withDensity ((translateMeasure μ y).rnDeriv ν) = translateMeasure μ y :=
    MeasureTheory.Measure.withDensity_rnDeriv_eq _ _ hac
  rw [← hwd]
  exact MeasureTheory.withDensity_mono (Filter.Eventually.of_forall fun z =>
    Finset.le_sup (f := fun w => (translateMeasure μ w).rnDeriv ν z) hy)

/-- Universal minimality of `measureUnionMassENN`: any measure `σ` dominating every `μ_y` (`y ∈ Y`)
has total mass `≥ measureUnionMassENN μ Y`. -/
private lemma measureUnionMassENN_le_of_dominates {d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Finset (Fin d → ℝ)) (σ : MeasureTheory.Measure (Fin d → ℝ))
    (hdom : ∀ y ∈ Y, translateMeasure μ y ≤ σ) :
    measureUnionMassENN μ Y ≤ σ Set.univ := by
  classical
  by_cases hYne : Y.Nonempty
  · let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ z ∈ Y, translateMeasure μ z
    haveI : MeasureTheory.IsFiniteMeasure ν := sum_translateMeasure_isFinite μ Y
    let eY := Y.equivFin
    let g : Fin Y.card → (Fin d → ℝ) → ℝ≥0∞ := fun i z =>
      (translateMeasure μ (eY.symm i).1).rnDeriv ν z
    let M : (Fin d → ℝ) → ℝ≥0∞ := fun z => Y.sup fun y => (translateMeasure μ y).rnDeriv ν z
    have hg_meas : ∀ i, Measurable (g i) := fun i => MeasureTheory.Measure.measurable_rnDeriv _ _
    have hM_meas : Measurable M := by
      have hEq : M = fun z => Finset.univ.sup (fun i : Fin Y.card => g i z) := by
        ext z; dsimp only [M, g]
        apply le_antisymm
        · exact Finset.sup_le fun y hy =>
            Finset.le_sup (f := fun i : Fin Y.card => (translateMeasure μ (eY.symm i).1).rnDeriv ν z)
              (Finset.mem_univ (eY ⟨y, hy⟩)) |> fun h => by simpa using h
        · exact Finset.sup_le fun i _ =>
            Finset.le_sup (f := fun y => (translateMeasure μ y).rnDeriv ν z) (eY.symm i).2
      rw [hEq]
      have hsup_meas : ∀ s : Finset (Fin Y.card), Measurable (fun z => s.sup (fun i => g i z)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sup_empty]; exact measurable_const
        | insert a s _ ih =>
          simp only [Finset.sup_insert]
          exact (hg_meas a).sup ih
      exact hsup_meas Finset.univ
    let E : Fin Y.card → Set (Fin d → ℝ) := fun i =>
      {z | g i z = M z ∧ ∀ j : Fin Y.card, j < i → g j z < M z}
    have hE_meas : ∀ i, MeasurableSet (E i) := fun i => by
      have hEq : E i = {z | g i z = M z} ∩ ⋂ j : {j : Fin Y.card // j < i}, {z | g j.1 z < M z} := by
        ext z; simp [E]
      rw [hEq]
      exact (measurableSet_eq_fun (hg_meas i) hM_meas).inter
        (MeasurableSet.iInter fun j => measurableSet_lt (hg_meas j.1) hM_meas)
    have hE_disj : Pairwise (fun i j : Fin Y.card => Disjoint (E i) (E j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ne_of_lt (hzj.2 i hlt) hzi.1
      · exact ne_of_lt (hzi.2 j hgt) hzj.1
    have hE_union : (⋃ i : Fin Y.card, E i) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      -- Find first i achieving M z
      have hex : ∃ i : Fin Y.card, g i z = M z := by
        obtain ⟨y, hy, hMy⟩ := Finset.exists_mem_eq_sup Y hYne (fun y => (translateMeasure μ y).rnDeriv ν z)
        exact ⟨eY ⟨y, hy⟩, by simpa [g, M] using hMy.symm⟩
      let S : Finset (Fin Y.card) := Finset.univ.filter (fun i => g i z = M z)
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := S.min' hSne
      refine ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj => ?_⟩
      have hle : g j z ≤ M z :=
        Finset.le_sup (f := fun y => (translateMeasure μ y).rnDeriv ν z) (eY.symm j).2
      refine lt_of_le_of_ne hle fun hEq => ?_
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩
      exact not_lt.mpr (Finset.min'_le S j hjS) hj
    -- Sum lintegral over E i!
    calc measureUnionMassENN μ Y = ∫⁻ z in (⋃ i : Fin Y.card, E i), M z ∂ν := by
            rw [hE_union, MeasureTheory.Measure.restrict_univ]; rfl
      _ = ∑ i : Fin Y.card, ∫⁻ z in E i, M z ∂ν := by
            rw [MeasureTheory.lintegral_iUnion hE_meas hE_disj, tsum_fintype]
      _ = ∑ i : Fin Y.card, ∫⁻ z in E i, g i z ∂ν := by
            refine Finset.sum_congr rfl fun i _ =>
              MeasureTheory.setLIntegral_congr_fun (hE_meas i) fun z hz => hz.1.symm
      _ = ∑ i : Fin Y.card, translateMeasure μ (eY.symm i).1 (E i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            haveI := translateMeasure_isProb μ (eY.symm i).1
            have hac : translateMeasure μ (eY.symm i).1 ≪ ν :=
              MeasureTheory.Measure.absolutelyContinuous_of_le (translateMeasure_le_sum μ (eY.symm i).2)
            exact MeasureTheory.Measure.setLIntegral_rnDeriv hac (E i)
      _ ≤ ∑ i : Fin Y.card, σ (E i) :=
            Finset.sum_le_sum fun i _ => hdom (eY.symm i).1 (eY.symm i).2 (E i)
      _ = σ (⋃ i : Fin Y.card, E i) := by
            rw [MeasureTheory.measure_iUnion hE_disj hE_meas, tsum_fintype]
      _ = σ Set.univ := by rw [hE_union]
  · rw [Finset.not_nonempty_iff_eq_empty] at hYne
    subst hYne
    simp [measureUnionMassENN]

private lemma measureUnionMassENN_lt_top {d : ℕ}
    (μ : MeasureTheory.Measure (Fin d → ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Finset (Fin d → ℝ)) :
    measureUnionMassENN μ Y < ⊤ := by
  let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ z ∈ Y, translateMeasure μ z
  haveI : MeasureTheory.IsFiniteMeasure ν := sum_translateMeasure_isFinite μ Y
  exact lt_of_le_of_lt
    (measureUnionMassENN_le_of_dominates μ Y ν (fun y hy => translateMeasure_le_sum μ hy))
    (MeasureTheory.measure_lt_top ν Set.univ)

end TransitiveOrderHelpers

/-- **Lemma 4.5 (`\label{lem:order}`):** Earliest-active Borel selection bound
`V_μ(Y) - V_μ(Q) ≥ m(Y) - #Q` for an arbitrary full-dimensional polytope `K` and total order
`lt` on `P` avoiding `0 < g(a) < g(b)` at incident facet slacks `g` of `j` for compatible
`b < a < j`. -/
theorem lemma_4_5 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hPoly : IsPolytope K) (hdim : affineDim K = d)
    {Q P : Finset (Fin d → ℝ)} (hdisj : Disjoint Q P)
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hPsub : (P : Set (Fin d → ℝ)) ⊆ frontier K)
    (lt : (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    (hlt_irrefl : ∀ x ∈ P, ¬ lt x x)
    (hlt_trans : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, lt x y → lt y z → lt x z)
    (hlt_total : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → lt x y ∨ lt y x)
    (hno_inc : ∀ b ∈ P, ∀ a ∈ P, ∀ j ∈ P,
      lt b a → lt a j → AreCompatible K b a → AreCompatible K a j →
      ∀ F, IsFacet K F → j ∈ F →
      ∀ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ g z) → F = {z ∈ K | g z = 0} →
      ¬ (0 < g a ∧ g a < g b))
    (μ : MeasureTheory.Measure (Fin d → ℝ))
    (hμ_prob : MeasureTheory.IsProbabilityMeasure μ)
    (hμ_int : μ (interior K) = 1) :
    (minLights K ((Q ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : ℝ) - (Q.card : ℝ) ≤
      measureUnionMass μ (Q ∪ P) - measureUnionMass μ Q := by
  classical
  haveI : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  have hint_eq : intrinsicInterior ℝ K = interior K :=
    intrinsicInterior_eq_interior_of_affineDim_eq hKne hdim
  have hfront_eq : intrinsicFrontier ℝ K = frontier K :=
    intrinsicFrontier_eq_frontier_of_affineDim_eq hKne hdim
  have hQ_K : ∀ q ∈ Q, q ∈ K := fun q hq =>
    (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hfront_eq ▸ hQsub (Finset.mem_coe.mpr hq)).1
  have hP_K : ∀ a ∈ P, a ∈ K := fun a ha =>
    (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hfront_eq ▸ hPsub (Finset.mem_coe.mpr ha)).1
  obtain ⟨k, F, φ, hFφ, hKeq, hint_char, hillum_char⟩ := exists_facet_system_fullDim hd hPoly hdim
  let U : Set (Fin d → ℝ) := interior K
  have hU_open : IsOpen U := isOpen_interior
  -- Active condition: a ∈ P is active at t ∈ U iff no light t - q (q ∈ Q) illuminates a
  let Active : (Fin d → ℝ) → Set (Fin d → ℝ) := fun a =>
    {t ∈ U | ∀ q ∈ Q, ¬ IlluminatesBy K (t - q) a}
  have hActive_meas : ∀ a ∈ P, MeasurableSet (Active a) := by
    intro a ha
    have hEq : Active a = U ∩ (⋃ q ∈ Q, {t : Fin d → ℝ | IlluminatesBy K (t - q) a})ᶜ := by
      ext t; simp [Active]
    rw [hEq]
    refine hU_open.measurableSet.inter (MeasurableSet.compl ?_)
    refine Finset.measurableSet_biUnion Q fun q _ => ?_
    -- {t | IlluminatesBy K (t - q) a} is open by hillum_char!
    have hopen_q : IsOpen {t : Fin d → ℝ | IlluminatesBy K (t - q) a} := by
      have hEq2 : {t : Fin d → ℝ | IlluminatesBy K (t - q) a} =
          ⋂ j : {j : Fin k // φ j a = 0}, {t : Fin d → ℝ | φ j.1 q < φ j.1 t} := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_iInter, hillum_char a (hP_K a ha)]
        constructor
        · intro h ⟨j, hj⟩
          have hpos := h j hj
          have h1 := (φ j).map_vadd q (t - q)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          linarith
        · intro h j hj
          have hlt := h ⟨j, hj⟩
          have h1 := (φ j).map_vadd q (t - q)
          simp only [vadd_eq_add, sub_add_cancel] at h1
          linarith
      rw [hEq2]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_Ioi.preimage (φ j.1).continuous_of_finiteDimensional
    exact hopen_q.measurableSet
  -- Earliest-active selection sets A a ⊆ Active a
  let A : (Fin d → ℝ) → Set (Fin d → ℝ) := fun a =>
    {t ∈ Active a | ∀ b ∈ P, lt b a → t + (a - b) ∉ Active b}
  have hA_meas : ∀ a ∈ P, MeasurableSet (A a) := by
    intro a ha
    have hEq : A a = Active a ∩
        ⋂ b ∈ P.filter (fun b => lt b a),
          ((fun t : Fin d → ℝ => t + (a - b)) ⁻¹' Active b)ᶜ := by
      ext t; simp [A]
    rw [hEq]
    exact (hActive_meas a ha).inter (Finset.measurableSet_biInter _ fun b hb =>
      ((hActive_meas b (Finset.mem_filter.mp hb).1).preimage (measurable_add_const (a - b))).compl)
  let UQ : Set (Fin d → ℝ) := ⋃ q ∈ Q, (fun t => t + q) '' U
  have hUQ_open : IsOpen UQ := isOpen_biUnion fun q _ =>
    (Homeomorph.addRight q).isOpenMap U hU_open
  -- Disjointness: (A a + a) is disjoint from UQ, and pairwise disjoint for distinct a, b ∈ P
  have hA_disj_UQ : ∀ a ∈ P, Disjoint ((fun t => t + a) '' A a) UQ := by
    intro a ha
    rw [Set.disjoint_left]
    rintro _ ⟨t, htA, rfl⟩ hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨q, hqQ, s, hsU, hst⟩
    have hst' : s + q = t + a := hst
    have hill : IlluminatesBy K (t - q) a := by
      refine ⟨1, zero_lt_one, ?_⟩
      rw [hint_eq, one_smul]
      have hEq : a + (t - q) = s := by
        calc a + (t - q) = (t + a) - q := by abel
          _ = (s + q) - q := by rw [← hst']
          _ = s := by abel
      rw [hEq]; exact hsU
    exact htA.1.2 q hqQ hill
  have hA_pair_disj : Set.PairwiseDisjoint (P : Set (Fin d → ℝ)) (fun a => (fun t => t + a) '' A a) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨t, htA, rfl⟩ ⟨s, hsA, hst⟩
    have hst' : s + b = t + a := hst
    have haP : a ∈ P := Finset.mem_coe.mp ha
    have hbP : b ∈ P := Finset.mem_coe.mp hb
    rcases hlt_total a haP b hbP hab with hlt | hlt
    · have hEq : s + (b - a) = t := by
        calc s + (b - a) = (s + b) - a := by abel
          _ = (t + a) - a := by rw [hst']
          _ = t := by abel
      exact hsA.2 a haP hlt (hEq.symm ▸ htA.1)
    · have hEq : t + (a - b) = s := by
        calc t + (a - b) = (t + a) - b := by abel
          _ = (s + b) - b := by rw [← hst']
          _ = s := by abel
      exact htA.2 b hbP hlt (hEq.symm ▸ hsA.1)
  -- Key earliest-active replacement step: for every t ∈ U and every j ∈ P,
  -- either some q ∈ Q illuminates j via (t - q), or some a ∈ P with t ∈ A a illuminates j via (t - a)!
  have hselect : ∀ t ∈ U, ∀ j ∈ P,
      (∃ q ∈ Q, IlluminatesBy K (t - q) j) ∨ (∃ a ∈ P, t ∈ A a ∧ IlluminatesBy K (t - a) j) := by
    intro t htU j hjP
    by_cases hact : t ∈ Active j
    · right
      -- Strong induction on the number of predecessors of a in P!
      suffices ∀ n : ℕ, ∀ a ∈ P, (P.filter (fun b => lt b a)).card ≤ n →
          t ∈ Active a → (a = j ∨ lt a j) → IlluminatesBy K (t - a) j →
          ∃ c ∈ P, t ∈ A c ∧ IlluminatesBy K (t - c) j by
        refine this P.card j hjP (Finset.card_filter_le _ _) hact (Or.inl rfl)
          ⟨1, zero_lt_one, by rw [hint_eq, one_smul, add_sub_cancel]; exact htU⟩
      intro n
      induction n with
      | zero =>
        intro a haP hcard hact_a haj hill_a
        refine ⟨a, haP, ⟨hact_a, fun b hbP hba => ?_⟩, hill_a⟩
        exfalso
        have hpos : 0 < (P.filter (fun b => lt b a)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbP, hba⟩⟩
        omega
      | succ m ih =>
        intro a haP hcard hact_a haj hill_a
        by_cases hmemA : t ∈ A a
        · exact ⟨a, haP, hmemA, hill_a⟩
        · -- Not in A a, so there exists b ∈ P with lt b a and s := t + (a - b) ∈ Active b
          have hex_b : ∃ b ∈ P, lt b a ∧ t + (a - b) ∈ Active b := by
            by_contra hall; push Not at hall
            exact hmemA ⟨hact_a, hall⟩
          obtain ⟨b, hbP, hba, hsAct⟩ := hex_b
          let s := t + (a - b)
          have hsU : s ∈ U := hsAct.1
          have hts : t + a = s + b := by dsimp only [s]; abel
          -- 1. b and a are compatible (via t - b)
          have hba_ne : b ≠ a := fun h => hlt_irrefl a haP (h ▸ hba)
          have hcompat_ba : AreCompatible K b a := by
            refine ⟨hba_ne, t - b, ⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
            · rw [hint_eq, one_smul, add_sub_cancel]; exact htU
            · rw [hint_eq, one_smul]
              have : a + (t - b) = s := by dsimp only [s]; abel
              rw [this]; exact hsU
          -- 2. b is active at t (f(t) = f(s) - f(a) ≤ f(s) for incident facet slacks f of b)
          have hact_b : t ∈ Active b := by
            refine ⟨htU, fun q hqQ hill_qb => ?_⟩
            apply hsAct.2 q hqQ
            rw [hillum_char b (hP_K b hbP)] at hill_qb ⊢
            intro idx hφb0
            have hpos := hill_qb idx hφb0
            have h1 := (φ idx).map_vadd q (t - q)
            have h2 := (φ idx).map_vadd q (s - q)
            have h3 := (φ idx).map_vadd b (t - b)
            have h4 := (φ idx).map_vadd a (s - a)
            simp only [vadd_eq_add, sub_add_cancel] at h1 h2 h3 h4
            have hEq_tb : t - b = s - a := by dsimp only [s]; abel
            have hφa_nn : 0 ≤ φ idx a := (hFφ idx).2.1 a (hP_K a haP)
            rw [hEq_tb] at h3
            linarith
          -- 3. t - b illuminates j!
          have hill_b : IlluminatesBy K (t - b) j := by
            rcases haj with rfl | hlt_aj
            · -- a = j: b + (t - b) = t and a + (t - b) = s ∈ U!
              refine ⟨1, zero_lt_one, ?_⟩
              rw [hint_eq, one_smul]
              have hEq_s : a + (t - b) = s := by dsimp only [s]; abel
              rw [hEq_s]; exact hsU
            · -- b < a < j: use hno_inc on every incident facet slack φ idx of j!
              have haj_ne : a ≠ j := fun h => hlt_irrefl a haP (h ▸ hlt_aj)
              have hcompat_aj : AreCompatible K a j :=
                ⟨haj_ne, t - a, ⟨1, zero_lt_one, by rw [hint_eq, one_smul, add_sub_cancel]; exact htU⟩, hill_a⟩
              rw [hillum_char j (hP_K j hjP)] at hill_a ⊢
              intro idx hφj0
              have hpos_a := hill_a idx hφj0
              have h1 := (φ idx).map_vadd a (t - a)
              have h2 := (φ idx).map_vadd b (t - b)
              have h3 := (φ idx).map_vadd a (s - a)
              simp only [vadd_eq_add, sub_add_cancel] at h1 h2 h3
              have hEq_tb : t - b = s - a := by dsimp only [s]; abel
              have hφa_nn : 0 ≤ φ idx a := (hFφ idx).2.1 a (hP_K a haP)
              rcases eq_or_lt_of_le hφa_nn with hφa0 | hφa_pos
              · have hφs_pos : 0 < φ idx s := by
                  have hs' : s ∈ interior K := hsU
                  rw [hint_char] at hs'
                  exact hs' idx
                have hlin_eq : (φ idx).linear (t - b) = (φ idx).linear (s - a) := congrArg (φ idx).linear hEq_tb
                linarith
              · have hnot := hno_inc b hbP a haP j hjP hba hlt_aj hcompat_ba hcompat_aj
                  (F idx) (hFφ idx).1 ((hFφ idx).2.2 ▸ ⟨hP_K j hjP, hφj0⟩)
                  (φ idx) (hFφ idx).2.1 (hFφ idx).2.2
                have hφb_le : φ idx b ≤ φ idx a := by
                  by_contra hgt; push Not at hgt
                  exact hnot ⟨hφa_pos, hgt⟩
                linarith
          -- Strictly fewer predecessors for b than for a!
          have hsub_pred : P.filter (fun c => lt c b) ⊂ P.filter (fun c => lt c a) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨b, Finset.mem_filter.mpr ⟨hbP, hba⟩, fun hb' =>
                hlt_irrefl b hbP (Finset.mem_filter.mp hb').2⟩
            · intro c hc
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
                hlt_trans c (Finset.mem_filter.mp hc).1 b hbP a haP (Finset.mem_filter.mp hc).2 hba⟩
          have hcard_lt : (P.filter (fun c => lt c b)).card ≤ m := by
            have := Finset.card_lt_card hsub_pred; omega
          have hlt_bj : lt b j := by
            rcases haj with rfl | hlt_aj
            · exact hba
            · exact hlt_trans b hbP a haP j hjP hba hlt_aj
          exact ih b hbP hcard_lt hact_b (Or.inr hlt_bj) hill_b
    · left
      by_contra hnone; push Not at hnone
      exact hact ⟨htU, hnone⟩
  -- For every t ∈ U, minLights K (Q ∪ P) ≤ Q.card + (P.filter (fun a => t ∈ A a)).card
  have hpointwise : ∀ t ∈ U,
      minLights K ((Q ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≤
        Q.card + (P.filter (fun a => t ∈ A a)).card := by
    intro t htU
    by_cases hYne : ((Q ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)).Nonempty
    · let S_t := P.filter (fun a => t ∈ A a)
      let V : Finset (Fin d → ℝ) := Q.image (fun q => t - q) ∪ S_t.image (fun a => t - a)
      have hVcard : V.card ≤ Q.card + S_t.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      have hVill : IlluminatesSet K (V : Set (Fin d → ℝ)) ((Q ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
        intro y hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyQ | hyP
        · exact ⟨t - y, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyQ, rfl⟩)),
            1, zero_lt_one, by rw [hint_eq, one_smul, add_sub_cancel]; exact htU⟩
        · rcases hselect t htU y hyP with ⟨q, hqQ, hill⟩ | ⟨a, haP, htA, hill⟩
          · exact ⟨t - q, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hqQ, rfl⟩)), hill⟩
          · exact ⟨t - a, Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haP, htA⟩, rfl⟩)), hill⟩
      dsimp only [minLights]
      rw [if_pos hYne]
      exact Nat.sInf_le ⟨V, hVcard, hVill⟩
    · dsimp only [minLights]; rw [if_neg hYne]; exact Nat.zero_le _
  -- Integrate indicator sum over U in ENNReal!
  let mY := minLights K ((Q ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
  have hsum_A : ((mY - Q.card : ℕ) : ℝ≥0∞) ≤ ∑ a ∈ P, μ (A a) := by
    have h1 : ∀ t ∈ U, ((mY - Q.card : ℕ) : ℝ≥0∞) ≤
        ∑ a ∈ P, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t := by
      intro t htU
      have hle : mY - Q.card ≤ (P.filter (fun a => t ∈ A a)).card := by
        have := hpointwise t htU; omega
      have hsum_ind : (∑ a ∈ P, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t) =
          ((P.filter (fun a => t ∈ A a)).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : t ∈ A a <;> simp [Set.indicator, h]
      rw [hsum_ind]
      exact_mod_cast hle
    calc ((mY - Q.card : ℕ) : ℝ≥0∞) = ∫⁻ _ in U, ((mY - Q.card : ℕ) : ℝ≥0∞) ∂μ := by
            rw [MeasureTheory.setLIntegral_const, hμ_int, mul_one]
      _ ≤ ∫⁻ t in U, (∑ a ∈ P, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t) ∂μ :=
            MeasureTheory.setLIntegral_mono' hU_open.measurableSet h1
      _ = ∑ a ∈ P, ∫⁻ t in U, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t ∂μ := by
            have hsum_lint : ∀ s : Finset (Fin d → ℝ), (∀ a ∈ s, MeasurableSet (A a)) →
                ∫⁻ t in U, (∑ a ∈ s, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t) ∂μ =
                ∑ a ∈ s, ∫⁻ t in U, Set.indicator (A a) (fun _ => (1 : ℝ≥0∞)) t ∂μ := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro _; simp
              | insert a s ha ih =>
                intro hm
                simp only [Finset.sum_insert ha]
                rw [lintegral_add_left (measurable_const.indicator (hm a (Finset.mem_insert_self a s))),
                  ih (fun b hb => hm b (Finset.mem_insert_of_mem hb))]
            exact hsum_lint P hA_meas
      _ = ∑ a ∈ P, μ (A a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [MeasureTheory.lintegral_indicator (hA_meas a ha), MeasureTheory.setLIntegral_const,
              one_mul, MeasureTheory.Measure.restrict_apply (hA_meas a ha)]
            have hAU : A a ∩ U = A a := Set.inter_eq_left.mpr fun t ht => ht.1.1
            rw [hAU]
  -- Bound domMeasure μ (Q ∪ P) from below on UQ and ⋃ a ∈ P, (A a + a)!
  let ρ := domMeasure μ (Q ∪ P)
  have hQ_dom : measureUnionMassENN μ Q ≤ ρ UQ := by
    have hdom_UQ : ∀ q ∈ Q, translateMeasure μ q ≤ ρ.restrict UQ := by
      intro q hqQ s
      have hq_supp : translateMeasure μ q ((fun t => t + q) '' U)ᶜ = 0 := by
        dsimp only [translateMeasure]
        have hopen_q : IsOpen ((fun t => t + q) '' U) := (Homeomorph.addRight q).isOpenMap U hU_open
        rw [MeasureTheory.Measure.map_apply (measurable_add_const q)
          hopen_q.measurableSet.compl]
        have hpre : (fun t : Fin d → ℝ => t + q) ⁻¹' ((fun t => t + q) '' U)ᶜ = Uᶜ := by
          ext t; simp [add_left_inj]
        rw [hpre, MeasureTheory.prob_compl_eq_zero_iff hU_open.measurableSet]
        exact hμ_int
      have hsub_UQ : (fun t => t + q) '' U ⊆ UQ := fun z hz => Set.mem_iUnion₂.mpr ⟨q, hqQ, hz⟩
      have hq_UQ_compl : translateMeasure μ q UQᶜ = 0 :=
        MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr hsub_UQ) hq_supp
      have hEq_rest : (translateMeasure μ q).restrict UQ = translateMeasure μ q :=
        MeasureTheory.Measure.restrict_eq_self_of_ae_mem (MeasureTheory.ae_iff.mpr hq_UQ_compl)
      rw [← hEq_rest]
      exact MeasureTheory.Measure.restrict_mono Set.Subset.rfl
        (translateMeasure_le_domMeasure μ (Finset.mem_union_left P hqQ)) s
    have h1 := measureUnionMassENN_le_of_dominates μ Q (ρ.restrict UQ) hdom_UQ
    simpa [MeasureTheory.Measure.restrict_apply_univ] using h1
  have hA_dom : ∀ a ∈ P, μ (A a) ≤ ρ ((fun t => t + a) '' A a) := by
    intro a haP
    have hle := translateMeasure_le_domMeasure μ (Finset.mem_union_right Q haP) ((fun t => t + a) '' A a)
    have hmeas_img : MeasurableSet ((fun t => t + a) '' A a) :=
      (Homeomorph.addRight a).measurableEmbedding.measurableSet_image.mpr (hA_meas a haP)
    have hEq_map : translateMeasure μ a ((fun t => t + a) '' A a) = μ (A a) := by
      dsimp only [translateMeasure]
      rw [MeasureTheory.Measure.map_apply (measurable_add_const a) hmeas_img]
      have hpre : (fun t : Fin d → ℝ => t + a) ⁻¹' ((fun t => t + a) '' A a) = A a := by
        ext t; simp [add_left_inj]
      rw [hpre]
    rw [← hEq_map]; exact hle
  have hρ_total : measureUnionMassENN μ Q + ∑ a ∈ P, μ (A a) ≤ measureUnionMassENN μ (Q ∪ P) := by
    let AP : Set (Fin d → ℝ) := ⋃ a ∈ P, (fun t => t + a) '' A a
    have hAP_meas : MeasurableSet AP := Finset.measurableSet_biUnion P fun a ha =>
      (Homeomorph.addRight a).measurableEmbedding.measurableSet_image.mpr (hA_meas a ha)
    have hdisj_UQ_AP : Disjoint UQ AP := by
      rw [Set.disjoint_right]
      intro z hzAP hzUQ
      rcases Set.mem_iUnion₂.mp hzAP with ⟨a, haP, hza⟩
      exact Set.disjoint_left.mp (hA_disj_UQ a haP) hza hzUQ
    have hρ_AP : ∑ a ∈ P, μ (A a) ≤ ρ AP := by
      calc ∑ a ∈ P, μ (A a) ≤ ∑ a ∈ P, ρ ((fun t => t + a) '' A a) :=
            Finset.sum_le_sum fun a ha => hA_dom a ha
        _ = ρ AP := (MeasureTheory.measure_biUnion_finset hA_pair_disj fun a ha =>
            (Homeomorph.addRight a).measurableEmbedding.measurableSet_image.mpr (hA_meas a ha)).symm
    calc measureUnionMassENN μ Q + ∑ a ∈ P, μ (A a)
        ≤ ρ UQ + ρ AP := add_le_add hQ_dom hρ_AP
      _ = ρ (UQ ∪ AP) := (MeasureTheory.measure_union hdisj_UQ_AP hAP_meas).symm
      _ ≤ ρ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = measureUnionMassENN μ (Q ∪ P) := domMeasure_univ μ (Q ∪ P)
  -- Convert ENNReal inequality to ℝ!
  have hfin_QP : measureUnionMassENN μ (Q ∪ P) ≠ ⊤ := ne_of_lt (measureUnionMassENN_lt_top μ (Q ∪ P))
  have hfin_Q : measureUnionMassENN μ Q ≠ ⊤ := ne_of_lt (measureUnionMassENN_lt_top μ Q)
  have hfin_sum : (∑ a ∈ P, μ (A a)) ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ => MeasureTheory.measure_lt_top μ (A a))
  have hENN : measureUnionMassENN μ Q + ((mY - Q.card : ℕ) : ℝ≥0∞) ≤ measureUnionMassENN μ (Q ∪ P) :=
    le_trans (add_le_add_right hsum_A (measureUnionMassENN μ Q)) hρ_total
  have hReal := ENNReal.toReal_mono hfin_QP hENN
  rw [ENNReal.toReal_add hfin_Q (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast] at hReal
  rw [measureUnionMass_eq_toReal, measureUnionMass_eq_toReal]
  by_cases hleQ : mY ≤ Q.card
  · have hleR : (mY : ℝ) - (Q.card : ℝ) ≤ 0 := by
      have : (mY : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hleQ
      linarith
    have hmono : measureUnionMassENN μ Q ≤ measureUnionMassENN μ (Q ∪ P) :=
      le_trans (le_self_add) hρ_total
    have hmonoR := ENNReal.toReal_mono hfin_QP hmono
    linarith
  · have hsubR : ((mY - Q.card : ℕ) : ℝ) = (mY : ℝ) - (Q.card : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    linarith

/-- **Theorem 1.9 (`\label{thm:light}`):** Measure, volume, and parallelotope rigidity theorem
for three-level polytopes via independent set plus transitively orientable vertex subset. -/
theorem theorem_1_9_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hPoly : IsPolytope K) (hdim : affineDim K = d) (h3 : IsThreeLevel K)
    {Q P : Finset (Fin d → ℝ)} (hdisj : Disjoint Q P)
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hPsub : (P : Set (Fin d → ℝ)) ⊆ {v | IsVertex K v})
    (hQind : IsIndependentCompat K Q)
    (hPtrans : HasTransitiveOrientationCompat K P) :
    let Y := Q ∪ P
    (∀ μ : MeasureTheory.Measure (Fin d → ℝ),
      MeasureTheory.IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ measureUnionMass μ Y) ∧
    ((minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ volumeRatio K Y ∧
      volumeRatio K Y ≤ (2 : ℝ) ^ d) ∧
    (minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d ↔
      IsParallelotope K ∧ {v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ))) ∧
    ({v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ)) →
      illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K)) := by
  classical
  intro Y
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim (by omega)
  have hbody : IsConvexBody K := hPoly.isConvexBody hKne
  have hint_eq : intrinsicInterior ℝ K = interior K :=
    intrinsicInterior_eq_interior_of_affineDim_eq hKne hdim
  have hfront_eq : intrinsicFrontier ℝ K = frontier K :=
    intrinsicFrontier_eq_frontier_of_affineDim_eq hKne hdim
  -- Every vertex of a full-dimensional polytope lies on frontier K!
  have hV_front : {v | IsVertex K v} ⊆ frontier K := by
    intro v hv
    rw [← hfront_eq, intrinsicFrontier_eq_sdiff hbody.isClosed]
    refine ⟨hv.1, fun hv_int => ?_⟩
    have htop : vectorSpan ℝ K = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
    obtain ⟨δ, hδpos, hδmem⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hv_int
      (v := Pi.single ⟨0, by omega⟩ (1 : ℝ)) (htop.symm ▸ Submodule.mem_top)
    have ha : v + (δ / 2) • Pi.single ⟨0, by omega⟩ (1 : ℝ) ∈ K :=
      intrinsicInterior_subset (hδmem (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))
    have hb : v + (-(δ / 2)) • Pi.single ⟨0, by omega⟩ (1 : ℝ) ∈ K :=
      intrinsicInterior_subset (hδmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))
    have hseg : v ∈ openSegment ℝ (v + (δ / 2) • Pi.single ⟨0, by omega⟩ (1 : ℝ))
        (v + (-(δ / 2)) • Pi.single ⟨0, by omega⟩ (1 : ℝ)) :=
      ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hEq := hv.2 ha hb hseg
    have hc := congrFun hEq ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hc
    linarith
  have hPfront : (P : Set (Fin d → ℝ)) ⊆ frontier K := hPsub.trans hV_front
  -- 1. Core measure bound for ANY Q', P' satisfying the hypotheses (reused at equality on V(K)!)
  have hmeasure_bound : ∀ {Q' P' : Finset (Fin d → ℝ)}, Disjoint Q' P' →
      (Q' : Set (Fin d → ℝ)) ⊆ frontier K →
      (P' : Set (Fin d → ℝ)) ⊆ {v | IsVertex K v} →
      IsIndependentCompat K Q' →
      HasTransitiveOrientationCompat K P' →
      ∀ μ : MeasureTheory.Measure (Fin d → ℝ),
        MeasureTheory.IsProbabilityMeasure μ → μ (interior K) = 1 →
        (minLights K ((Q' ∪ P' : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : ℝ) ≤
          measureUnionMass μ (Q' ∪ P') := by
    intro Q' P' hdisj' hQ'sub hP'sub hQ'ind hP'trans μ hμ_prob hμ_int
    haveI : MeasureTheory.IsProbabilityMeasure μ := hμ_prob
    -- Topological sort of dir on P' via predecessor count + arbitrary tie-breaker!
    rcases hP'trans with ⟨dir, hdir_compat, hdir_asym, hdir_trans⟩
    let rank : (Fin d → ℝ) → ℕ := fun x => (P'.filter (fun y => dir y x)).card
    let eP' := P'.equivFin
    let idx : (Fin d → ℝ) → ℕ := fun x => if h : x ∈ P' then (eP' ⟨x, h⟩).val else 0
    let lt : (Fin d → ℝ) → (Fin d → ℝ) → Prop := fun x y =>
      rank x < rank y ∨ (rank x = rank y ∧ idx x < idx y)
    have hlt_irrefl : ∀ x ∈ P', ¬ lt x x := fun x _ h => by
      rcases h with h1 | ⟨_, h2⟩ <;> exact lt_irrefl _ (by assumption)
    have hlt_trans : ∀ x ∈ P', ∀ y ∈ P', ∀ z ∈ P', lt x y → lt y z → lt x z := by
      intro x _ y _ z _ hxy hyz
      rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
    have hlt_total : ∀ x ∈ P', ∀ y ∈ P', x ≠ y → lt x y ∨ lt y x := by
      intro x hx y hy hxy
      rcases lt_trichotomy (rank x) (rank y) with h | heq | h
      · exact Or.inl (Or.inl h)
      · have hne_idx : idx x ≠ idx y := by
          intro hEq
          simp only [idx, dif_pos hx, dif_pos hy] at hEq
          have : (⟨x, hx⟩ : P') = ⟨y, hy⟩ := eP'.injective (Fin.ext hEq)
          exact hxy (congrArg Subtype.val this)
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · exact Or.inl (Or.inr ⟨heq, hlt⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
      · exact Or.inr (Or.inl h)
    have hdir_imp_lt : ∀ x ∈ P', ∀ y ∈ P', dir x y → lt x y := by
      intro x hx y hy hxy
      left
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun hx' =>
          hdir_asym x hx x hx (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hx').2⟩
      · intro z hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          hdir_trans z (Finset.mem_filter.mp hz).1 x hx y hy (Finset.mem_filter.mp hz).2 hxy⟩
    -- Verify hno_inc using three-levelness!
    have hno_inc : ∀ b ∈ P', ∀ a ∈ P', ∀ j ∈ P',
        lt b a → lt a j → AreCompatible K b a → AreCompatible K a j →
        ∀ F, IsFacet K F → j ∈ F →
        ∀ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ g z) → F = {z ∈ K | g z = 0} →
        ¬ (0 < g a ∧ g a < g b) := by
      intro b hb a ha j hj hba haj hcba hcaj F hF hjF g hg_nn hF_eq ⟨hga_pos, hga_lt⟩
      have hdir_ba : dir b a := by
        rcases (hdir_compat b hb a ha).mp hcba with h | h
        · exact h
        · exfalso; exact hlt_irrefl b hb (hlt_trans b hb a ha b hb hba (hdir_imp_lt a ha b hb h))
      have hdir_aj : dir a j := by
        rcases (hdir_compat a ha j hj).mp hcaj with h | h
        · exact h
        · exfalso; exact hlt_irrefl a ha (hlt_trans a ha j hj a ha haj (hdir_imp_lt j hj a ha h))
      have hcompat_bj : AreCompatible K b j :=
        (hdir_compat b hb j hj).mpr (Or.inl (hdir_trans b hb a ha j hj hdir_ba hdir_aj))
      -- Three-levelness forces g v ≤ g b for every vertex v of K!
      have hgj : g j = 0 := (hF_eq ▸ hjF).2
      have hgb_max_V : ∀ v, IsVertex K v → g v ≤ g b := by
        intro v hv
        by_contra hgt; push Not at hgt
        -- Four distinct values {0, g a, g b, g v} in g '' V(K) contradict IsThreeLevel K!
        have ⟨S, hKS⟩ := hPoly
        have hVfin : {w | IsVertex K w}.Finite :=
          S.finite_toSet.subset fun w hw => extremePoints_convexHull_subset (hKS ▸ hw)
        let four : Finset ℝ := {0, g a, g b, g v}
        have hfour_card : four.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp; refine ⟨by linarith, by linarith, by linarith⟩),
            Finset.card_insert_of_notMem (by simp; refine ⟨by linarith, by linarith⟩),
            Finset.card_pair (by linarith)]
        have hsub : (four : Set ℝ) ⊆ g '' {w | IsVertex K w} := by
          intro r hr
          simp only [four, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨j, hP'sub (Finset.mem_coe.mpr hj), hgj⟩
          · exact ⟨a, hP'sub (Finset.mem_coe.mpr ha), rfl⟩
          · exact ⟨b, hP'sub (Finset.mem_coe.mpr hb), rfl⟩
          · exact ⟨v, hv, rfl⟩
        have hle := Set.ncard_le_ncard hsub (hVfin.image g)
        rw [Set.ncard_coe_finset, hfour_card] at hle
        have h3g := h3 F hF g hg_nn hF_eq
        omega
      have hgb_max_K : ∀ z ∈ K, g z ≤ g b := by
        intro z hz
        rw [hPoly.eq_convexHull_extremePoints, convexHull_eq] at hz
        rcases hz with ⟨ι, s, c, u, hc0, hc1, huV, rfl⟩
        have hg_eq : ∀ y, g y = g 0 + g.linear y := fun y => by
          have := g.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
        rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, hg_eq, map_sum]
        have hlin : ∑ i ∈ s, g.linear (c i • u i) = ∑ i ∈ s, c i * g.linear (u i) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        rw [hlin]
        have hsum : g 0 + ∑ i ∈ s, c i * g.linear (u i) = ∑ i ∈ s, c i * g (u i) := by
          calc g 0 + ∑ i ∈ s, c i * g.linear (u i)
              = (∑ i ∈ s, c i) * g 0 + ∑ i ∈ s, c i * g.linear (u i) := by rw [hc1, one_mul]
            _ = ∑ i ∈ s, (c i * g 0 + c i * g.linear (u i)) := by rw [Finset.sum_mul, Finset.sum_add_distrib]
            _ = ∑ i ∈ s, c i * g (u i) := Finset.sum_congr rfl fun i _ => by rw [hg_eq (u i), mul_add]
        rw [hsum]
        calc ∑ i ∈ s, c i * g (u i) ≤ ∑ i ∈ s, c i * g b :=
              Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hgb_max_V (u i) (huV i hi)) (hc0 i hi)
          _ = g b := by rw [← Finset.sum_mul, hc1, one_mul]
      -- Hence j and b are antipodal via g.linear, contradicting hcompat_bj!
      have hant_jb : AreAntipodal K j b := by
        have hg_eq : ∀ y, g y = g 0 + g.linear y := fun y => by
          have := g.map_vadd 0 y; simp only [vadd_eq_add, add_zero] at this; linarith
        refine ⟨(hP'sub (Finset.mem_coe.mpr hj)).1, (hP'sub (Finset.mem_coe.mpr hb)).1, g.linear,
          fun z hz => ⟨?_, ?_⟩, ?_⟩
        · have := hg_nn z hz; have := hg_eq z; have := hg_eq j; linarith
        · have := hgb_max_K z hz; have := hg_eq z; have := hg_eq b; linarith
        · have := hg_eq j; have := hg_eq b; linarith
      have hjb_not : ¬ AreCompatible K b j := by
        rw [areCompatible_iff_not_areAntipodal hbody
          (hfront_eq ▸ hV_front (hP'sub (Finset.mem_coe.mpr hb)))
          (hfront_eq ▸ hV_front (hP'sub (Finset.mem_coe.mpr hj)))]
        rintro ⟨_, hnot⟩
        rcases hant_jb with ⟨hjK, hbK, ℓ, hℓ, hlt⟩
        exact hnot ⟨hbK, hjK, -ℓ, fun z hz => ⟨neg_le_neg (hℓ z hz).2, neg_le_neg (hℓ z hz).1⟩, neg_lt_neg hlt⟩
      exact hjb_not hcompat_bj
    -- Apply lemma_4_5 and check measureUnionMass μ Q' = Q'.card!
    have h45 := lemma_4_5 hd hPoly hdim hdisj' hQ'sub (hP'sub.trans hV_front)
      lt hlt_irrefl hlt_trans hlt_total hno_inc μ hμ_prob hμ_int
    have hQ'_mass : measureUnionMass μ Q' = (Q'.card : ℝ) := by
      rw [measureUnionMass_eq_toReal]
      have hQ'_ENN : measureUnionMassENN μ Q' = (Q'.card : ℝ≥0∞) := by
        apply le_antisymm
        · let ν := ∑ q ∈ Q', translateMeasure μ q
          have h1 := measureUnionMassENN_le_of_dominates μ Q' ν (fun q hq => translateMeasure_le_sum μ hq)
          have hν_univ : ν Set.univ = (Q'.card : ℝ≥0∞) := by
            dsimp only [ν]
            rw [finset_sum_measure_apply]
            calc ∑ q ∈ Q', translateMeasure μ q Set.univ
                = ∑ _q ∈ Q', (1 : ℝ≥0∞) := Finset.sum_congr rfl fun q _ => by
                  haveI := translateMeasure_isProb μ q; exact MeasureTheory.measure_univ
              _ = (Q'.card : ℝ≥0∞) := by simp
          exact hν_univ ▸ h1
        · -- Pairwise disjointness of (interior K + q) for q ∈ Q' by hQ'ind!
          have hpair : Set.PairwiseDisjoint (Q' : Set (Fin d → ℝ)) (fun q => (fun t => t + q) '' interior K) := by
            intro q₁ hq₁ q₂ hq₂ hne
            dsimp only [Function.onFun]
            rw [Set.disjoint_iff]
            by_contra hnonempty
            have hne_inter : (((fun t => t + q₁) '' intrinsicInterior ℝ K) ∩
                ((fun t => t + q₂) '' intrinsicInterior ℝ K)).Nonempty := by
              rw [hint_eq]
              exact Set.nonempty_iff_ne_empty.mpr (fun h => hnonempty (by rw [h]))
            have hcompat : AreCompatible K q₁ q₂ :=
              (areCompatible_iff_inter_nonempty hbody (hfront_eq ▸ hQ'sub hq₁) (hfront_eq ▸ hQ'sub hq₂)).mpr
                ⟨hne, hne_inter⟩
            exact hQ'ind q₁ (Finset.mem_coe.mp hq₁) q₂ (Finset.mem_coe.mp hq₂) hcompat
          let ρQ := domMeasure μ Q'
          calc (Q'.card : ℝ≥0∞) = ∑ q ∈ Q', μ (interior K) := by simp [hμ_int]
            _ = ∑ q ∈ Q', translateMeasure μ q ((fun t => t + q) '' interior K) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hopen_q : IsOpen ((fun t => t + q) '' interior K) :=
                  (Homeomorph.addRight q).isOpenMap _ isOpen_interior
                dsimp only [translateMeasure]
                rw [MeasureTheory.Measure.map_apply (measurable_add_const q) hopen_q.measurableSet]
                have hpre : (fun t : Fin d → ℝ => t + q) ⁻¹' ((fun t => t + q) '' interior K) = interior K := by
                  ext t; simp [add_left_inj]
                rw [hpre]
            _ ≤ ∑ q ∈ Q', ρQ ((fun t => t + q) '' interior K) :=
                Finset.sum_le_sum fun q hq => translateMeasure_le_domMeasure μ hq _
            _ = ρQ (⋃ q ∈ Q', (fun t => t + q) '' interior K) :=
                (MeasureTheory.measure_biUnion_finset hpair fun q _ =>
                  ((Homeomorph.addRight q).isOpenMap _ isOpen_interior).measurableSet).symm
            _ ≤ ρQ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
            _ = measureUnionMassENN μ Q' := domMeasure_univ μ Q'
      rw [hQ'_ENN, ENNReal.toReal_natCast]
    linarith
  -- 2. Lebesgue volume properties of K: 0 < volume K < ∞ and volume (frontier K) = 0!
  have hvol_pos : 0 < MeasureTheory.volume K := by
    obtain ⟨p, hp⟩ := hbody.intrinsicInterior_nonempty
    rw [hint_eq] at hp
    exact lt_of_lt_of_le (isOpen_interior.measure_pos MeasureTheory.volume ⟨p, hp⟩)
      (MeasureTheory.measure_mono interior_subset)
  have hvol_lt_top : MeasureTheory.volume K < ⊤ := hbody.2.1.measure_lt_top
  have hvol_front : MeasureTheory.volume (frontier K) = 0 := by
    obtain ⟨k, F, φ, hFφ, hKeq, hint_char, _⟩ := exists_facet_system_fullDim hd hPoly hdim
    have hfront_sub : frontier K ⊆ ⋃ j : Fin k, F j := by
      intro x hx
      rw [frontier, hbody.isClosed.closure_eq] at hx
      have hxK : x ∈ K := hx.1
      have hx_not_int : x ∉ interior K := hx.2
      rw [hint_char, Set.mem_setOf_eq] at hx_not_int
      push Not at hx_not_int
      obtain ⟨j, hj⟩ := hx_not_int
      have h0 : φ j x = 0 := le_antisymm hj ((hFφ j).2.1 x hxK)
      exact Set.mem_iUnion.mpr ⟨j, (hFφ j).2.2 ▸ ⟨hxK, h0⟩⟩
    refine MeasureTheory.measure_mono_null hfront_sub (MeasureTheory.measure_iUnion_null fun j => ?_)
    -- Each facet F j lies in an affine translate of a proper submodule vectorSpan ℝ (F j) < ⊤!
    obtain ⟨p, hpF⟩ := (hFφ j).1.2.1
    have hsub : F j ⊆ (fun v => v + p) '' (vectorSpan ℝ (F j) : Set (Fin d → ℝ)) := by
      intro x hx
      exact ⟨x - p, vsub_mem_vectorSpan ℝ hx hpF, sub_add_cancel x p⟩
    refine MeasureTheory.measure_mono_null hsub ?_
    have hproper : vectorSpan ℝ (F j) ≠ ⊤ := by
      intro htop
      have h1 : affineDim (F j) = d := by rw [affineDim, htop, finrank_top, Module.finrank_fin_fun]
      have h2 := (hFφ j).1.2.2.2.2
      omega
    rw [show ((fun v => v + p) '' (vectorSpan ℝ (F j) : Set (Fin d → ℝ))) =
        (fun v => v + (-p)) ⁻¹' (vectorSpan ℝ (F j) : Set (Fin d → ℝ)) by
      ext x; simp [Set.mem_image, ← sub_eq_add_neg, sub_eq_iff_eq_add]]
    rw [MeasureTheory.measure_preimage_add_right]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (vectorSpan ℝ (F j)) hproper
  -- Normalized Lebesgue measure μK = (volume K)⁻¹ • volume.restrict K
  let μK : MeasureTheory.Measure (Fin d → ℝ) := (MeasureTheory.volume K)⁻¹ • MeasureTheory.volume.restrict K
  have hμK_prob : MeasureTheory.IsProbabilityMeasure μK := by
    constructor
    change (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict K) Set.univ = 1
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
  have hμK_int : μK (interior K) = 1 := by
    have hvol_int : MeasureTheory.volume (interior K) = MeasureTheory.volume K := by
      have hEq : interior K ∪ frontier K = K := by
        ext x
        simp only [frontier, hbody.isClosed.closure_eq, Set.mem_union, Set.mem_diff]
        exact ⟨fun h => h.elim (fun h1 => interior_subset h1) (fun h2 => h2.1),
          fun hx => if hi : x ∈ interior K then Or.inl hi else Or.inr ⟨hx, hi⟩⟩
      have hdisj_if : Disjoint (interior K) (frontier K) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
      conv_rhs => rw [← hEq]
      rw [MeasureTheory.measure_union hdisj_if isClosed_frontier.measurableSet, hvol_front, add_zero]
    change (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict K) (interior K) = 1
    rw [MeasureTheory.Measure.restrict_apply isOpen_interior.measurableSet,
      Set.inter_eq_left.mpr interior_subset, hvol_int]
    exact ENNReal.inv_mul_cancel (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
  have hμK_le_volRatio : ∀ Z : Finset (Fin d → ℝ),
      measureUnionMass μK Z ≤ volumeRatio K Z := by
    intro Z
    haveI : MeasureTheory.IsProbabilityMeasure μK := hμK_prob
    let σ : MeasureTheory.Measure (Fin d → ℝ) :=
      (MeasureTheory.volume K)⁻¹ • MeasureTheory.volume.restrict (translateUnion K Z)
    have hdom : ∀ y ∈ Z, translateMeasure μK y ≤ σ := by
      intro y hy s
      -- Compare on measurable sets, or directly via map_apply / outerMeasure!
      have hmeas_trans : translateMeasure μK y =
          (MeasureTheory.volume K)⁻¹ • MeasureTheory.volume.restrict ((fun p => p + y) '' K) := by
        ext t ht
        dsimp only [translateMeasure, μK]
        rw [MeasureTheory.Measure.map_apply (measurable_add_const y) ht]
        change (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict K) ((fun p => p + y) ⁻¹' t) =
          (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict ((fun p => p + y) '' K)) t
        rw [MeasureTheory.Measure.restrict_apply ((measurable_add_const y) ht),
          MeasureTheory.Measure.restrict_apply ht]
        congr 1
        have hpre_eq : ((fun p : Fin d → ℝ => p + y) ⁻¹' t) ∩ K =
            (fun p : Fin d → ℝ => p + y) ⁻¹' (t ∩ (fun p => p + y) '' K) := by
          ext p; simp [add_left_inj]
        rw [hpre_eq, MeasureTheory.measure_preimage_add_right]
      rw [hmeas_trans]
      have hsub : (fun p => p + y) '' K ⊆ translateUnion K Z := fun z hz =>
        Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
      change (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict ((fun p => p + y) '' K)) s ≤
        (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict (translateUnion K Z)) s
      exact mul_le_mul_of_nonneg_left (MeasureTheory.Measure.restrict_mono hsub le_rfl s) bot_le
    have hENN := measureUnionMassENN_le_of_dominates μK Z σ hdom
    have hσ_univ : σ Set.univ = (MeasureTheory.volume K)⁻¹ * MeasureTheory.volume (translateUnion K Z) := by
      change (MeasureTheory.volume K)⁻¹ * (MeasureTheory.volume.restrict (translateUnion K Z)) Set.univ = _
      rw [MeasureTheory.Measure.restrict_apply_univ]
    rw [hσ_univ] at hENN
    have hTU_lt_top : MeasureTheory.volume (translateUnion K Z) < ⊤ := by
      have hcomp : IsCompact (translateUnion K Z) :=
        Z.isCompact_biUnion fun y _ => hbody.2.1.image (continuous_id.add continuous_const)
      exact hcomp.measure_lt_top
    have hprod_ne : (MeasureTheory.volume K)⁻¹ * MeasureTheory.volume (translateUnion K Z) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt hvol_pos)) (ne_of_lt hTU_lt_top)
    have hReal := ENNReal.toReal_mono hprod_ne hENN
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at hReal
    rw [measureUnionMass_eq_toReal, volumeRatio, div_eq_inv_mul]
    exact hReal
  -- Volume ratio upper bound: volumeRatio K Z ≤ 2^d for any Z ⊆ K
  have hvol_2K : MeasureTheory.volume ((fun x : Fin d → ℝ => (2 : ℝ) • x) '' K) =
      ((2 : ℝ) ^ d |> ENNReal.ofReal) * MeasureTheory.volume K := by
    have hEq : (fun x : Fin d → ℝ => (2 : ℝ) • x) '' K = (2 : ℝ) • K := rfl
    rw [hEq, MeasureTheory.Measure.addHaar_smul]
    simp only [Module.finrank_fin_fun]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d), ENNReal.ofReal_pow (by norm_num)]
  have hvolRatio_le : ∀ Z : Finset (Fin d → ℝ), (Z : Set (Fin d → ℝ)) ⊆ K →
      volumeRatio K Z ≤ (2 : ℝ) ^ d := by
    intro Z hZK
    have hsub : translateUnion K Z ⊆ (fun x : Fin d → ℝ => (2 : ℝ) • x) '' K := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨y, hyZ, p, hpK, rfl⟩
      refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y,
        hbody.1 hpK (hZK (Finset.mem_coe.mpr hyZ)) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      module
    have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [hvol_2K] at hmono
    have hfin2 : ENNReal.ofReal ((2 : ℝ) ^ d) * MeasureTheory.volume K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hvol_lt_top)
    have hR := ENNReal.toReal_mono hfin2 hmono
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hR
    have hvolK_pos : 0 < (MeasureTheory.volume K).toReal :=
      ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
    rw [volumeRatio, div_le_iff₀ hvolK_pos]
    exact hR
  have hY_sub_front : (Y : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro y hy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyQ | hyP
    · exact hQsub (Finset.mem_coe.mpr hyQ)
    · exact hPfront (Finset.mem_coe.mpr hyP)
  have hY_sub_K : (Y : Set (Fin d → ℝ)) ⊆ K := fun y hy =>
    (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hfront_eq ▸ hY_sub_front hy).1
  -- Part 1 & Part 2
  have hPart1 : ∀ μ : MeasureTheory.Measure (Fin d → ℝ),
      MeasureTheory.IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ measureUnionMass μ Y :=
    fun μ h1 h2 => hmeasure_bound hdisj hQsub hPsub hQind hPtrans μ h1 h2
  have hPart2a : (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ volumeRatio K Y :=
    le_trans (hPart1 μK hμK_prob hμK_int) (hμK_le_volRatio Y)
  have hPart2b : volumeRatio K Y ≤ (2 : ℝ) ^ d := hvolRatio_le Y hY_sub_K
  -- Helper: if volumeRatio K Z = 2^d and Z ⊆ K, then translateUnion K Z = 2 • K!
  have hTU_eq_2K_of_vol : ∀ Z : Finset (Fin d → ℝ), (Z : Set (Fin d → ℝ)) ⊆ K →
      volumeRatio K Z = (2 : ℝ) ^ d →
      translateUnion K Z = (fun x : Fin d → ℝ => (2 : ℝ) • x) '' K := by
    intro Z hZK hEq
    have hsub : translateUnion K Z ⊆ (fun x : Fin d → ℝ => (2 : ℝ) • x) '' K := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨y, hyZ, p, hpK, rfl⟩
      refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y,
        hbody.1 hpK (hZK (Finset.mem_coe.mpr hyZ)) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      module
    have hTU_closed : IsClosed (translateUnion K Z) :=
      (Z.isCompact_biUnion fun y _ => hbody.2.1.image (continuous_id.add continuous_const)).isClosed
    have hvol_eq : MeasureTheory.volume (translateUnion K Z) =
        MeasureTheory.volume ((fun x : Fin d → ℝ => (2 : ℝ) • x) '' K) := by
      have hvolK_pos : 0 < (MeasureTheory.volume K).toReal :=
        ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
      have hR : (MeasureTheory.volume (translateUnion K Z)).toReal =
          (2 : ℝ) ^ d * (MeasureTheory.volume K).toReal := by
        rw [volumeRatio, div_eq_iff (ne_of_gt hvolK_pos)] at hEq; exact hEq
      have hfin_TU : MeasureTheory.volume (translateUnion K Z) ≠ ⊤ :=
        ne_of_lt ((Z.isCompact_biUnion fun y _ => hbody.2.1.image (continuous_id.add continuous_const)).measure_lt_top)
      have hfin_2K : MeasureTheory.volume ((fun x : Fin d → ℝ => (2 : ℝ) • x) '' K) ≠ ⊤ := by
        rw [hvol_2K]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hvol_lt_top)
      rw [← ENNReal.toReal_eq_toReal_iff' hfin_TU hfin_2K, hvol_2K, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      exact hR
    apply Set.Subset.antisymm hsub
    rintro _ ⟨x, hxK, rfl⟩
    by_contra hnot
    -- Open ball around 2 • x missing closed translateUnion K Z meets interior (2 • K)!
    have hopen_compl : IsOpen (translateUnion K Z)ᶜ := hTU_closed.isOpen_compl
    obtain ⟨p₀, hp₀_int⟩ := hbody.intrinsicInterior_nonempty
    rw [hint_eq] at hp₀_int
    have hcont : Continuous (fun s : ℝ => (2 : ℝ) • ((1 - s) • x + s • p₀)) := by
      fun_prop
    have hopen_s : IsOpen {s : ℝ | (2 : ℝ) • ((1 - s) • x + s • p₀) ∈ (translateUnion K Z)ᶜ} :=
      hopen_compl.preimage hcont
    rw [Metric.isOpen_iff] at hopen_s
    obtain ⟨δ, hδpos, hball⟩ := hopen_s 0 (by simpa using hnot)
    let s := min (δ / 2) (1 / 2)
    have hs0 : 0 < s := lt_min (half_pos hδpos) (by norm_num)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hpt_int : (1 - s) • x + s • p₀ ∈ interior K := by
      rw [← hint_eq]
      exact hbody.1.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        (hint_eq.symm ▸ hp₀_int) (subset_intrinsicClosure hxK)
        ⟨s, 1 - s, hs0, sub_pos.mpr hs1, by ring, add_comm _ _⟩
    have hpt_notTU : (2 : ℝ) • ((1 - s) • x + s • p₀) ∈ (translateUnion K Z)ᶜ :=
      hball (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    let W := ((fun u : Fin d → ℝ => (2 : ℝ) • u) '' interior K) ∩ (translateUnion K Z)ᶜ
    have hW_open : IsOpen W :=
      ((Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isOpenMap _ isOpen_interior).inter hopen_compl
    have hW_ne : W.Nonempty := ⟨(2 : ℝ) • ((1 - s) • x + s • p₀), ⟨_, hpt_int, rfl⟩, hpt_notTU⟩
    have hW_pos : 0 < MeasureTheory.volume W := hW_open.measure_pos MeasureTheory.volume hW_ne
    have hW_sub : W ⊆ ((fun u : Fin d → ℝ => (2 : ℝ) • u) '' K) \ translateUnion K Z :=
      fun w hw => ⟨by rcases hw.1 with ⟨u, hu, rfl⟩; exact ⟨u, interior_subset hu, rfl⟩, hw.2⟩
    have hdiff_zero : MeasureTheory.volume (((fun u : Fin d → ℝ => (2 : ℝ) • u) '' K) \ translateUnion K Z) = 0 := by
      have hfin_TU : MeasureTheory.volume (translateUnion K Z) ≠ ⊤ :=
        ne_of_lt ((Z.isCompact_biUnion fun y _ => hbody.2.1.image (continuous_id.add continuous_const)).measure_lt_top)
      rw [MeasureTheory.measure_diff hsub hTU_closed.measurableSet.nullMeasurableSet hfin_TU, hvol_eq, tsub_self]
    exact ne_of_gt hW_pos (MeasureTheory.measure_mono_null hW_sub hdiff_zero)
  -- Helper: V(K) ⊆ Y implies minLights K Y = illuminationNumber K
  have hmin_eq_illum : ∀ Z : Finset (Fin d → ℝ), (Z : Set (Fin d → ℝ)) ⊆ frontier K →
      {v | IsVertex K v} ⊆ (Z : Set (Fin d → ℝ)) →
      minLights K (Z : Set (Fin d → ℝ)) = illuminationNumber K := by
    intro Z hZfront hVZ
    have hZne : (Z : Set (Fin d → ℝ)).Nonempty := by
      have hKeqV := hPoly.eq_convexHull_extremePoints
      have hVne : {v | IsVertex K v}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have h0 : K = ∅ := by
          rw [hKeqV]; change convexHull ℝ {v | IsVertex K v} = ∅; rw [hempty, convexHull_empty]
        obtain ⟨z₀, hz₀⟩ := hKne; rw [h0] at hz₀; exact hz₀
      obtain ⟨v, hv⟩ := hVne; exact ⟨v, hVZ hv⟩
    have hFne : (intrinsicFrontier ℝ K).Nonempty := hbody.intrinsicFrontier_nonempty (by omega)
    dsimp only [minLights, illuminationNumber]
    rw [if_pos hZne, if_pos hFne]
    congr 1
    ext n
    constructor
    · rintro ⟨V, hVcard, hVZ_ill⟩
      exact ⟨V, hVcard, illuminates_of_vertices hPoly fun v hv => hVZ_ill v (hVZ hv)⟩
    · rintro ⟨V, hVcard, hVK_ill⟩
      exact ⟨V, hVcard, fun z hz => hVK_ill z (hfront_eq ▸ hZfront hz)⟩
  -- Part 3: Equality characterization
  have hPart3 : minLights K (Y : Set (Fin d → ℝ)) = 2 ^ d ↔
      IsParallelotope K ∧ {v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ)) := by
    constructor
    · intro hEq
      have hvolY : volumeRatio K Y = (2 : ℝ) ^ d := by
        have h1 : ((2 ^ d : ℕ) : ℝ) ≤ volumeRatio K Y := hEq ▸ hPart2a
        push_cast at h1
        linarith
      have h2K_Y := hTU_eq_2K_of_vol Y hY_sub_K hvolY
      -- Step 3a: V(K) ⊆ Y
      have hVY : {v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ)) := by
        intro v hv
        have h2v : (2 : ℝ) • v ∈ translateUnion K Y := h2K_Y ▸ ⟨v, hv.1, rfl⟩
        rcases Set.mem_iUnion₂.mp h2v with ⟨y, hyY, z, hzK, hzy⟩
        have hzy' : z + y = (2 : ℝ) • v := hzy
        have hseg : v ∈ openSegment ℝ z y := by
          refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          have h1 : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (z + y) := by module
          rw [h1, hzy']; module
        have hzv : z = v := hv.2 hzK (hY_sub_K (Finset.mem_coe.mpr hyY)) hseg
        have hyv : y = v := by
          rw [hzv] at hzy'
          have : (2 : ℝ) • v = v + v := by module
          rw [this] at hzy'
          exact add_left_cancel hzy'
        exact hyv ▸ Finset.mem_coe.mpr hyY
      -- Step 3b: Restrict Q to Q' = Q ∩ V(K), so Q' ∪ P = V(K), and get IsVertexGenerated K!
      have ⟨S, hKS⟩ := hPoly
      have hVfin : {v | IsVertex K v}.Finite :=
        S.finite_toSet.subset fun v hv => extremePoints_convexHull_subset (hKS ▸ hv)
      let Q' : Finset (Fin d → ℝ) := Q.filter (fun x => IsVertex K x)
      have hdisj' : Disjoint Q' P := Disjoint.mono_left (Finset.filter_subset _ _) hdisj
      have hQ'sub : (Q' : Set (Fin d → ℝ)) ⊆ frontier K := fun x hx =>
        hQsub (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hx)))
      have hQ'ind : IsIndependentCompat K Q' := fun x hx y hy =>
        hQind x (Finset.filter_subset _ _ hx) y (Finset.filter_subset _ _ hy)
      have hQ'P_eq_V : ((Q' ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = {v | IsVertex K v} := by
        ext x
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Q', Finset.mem_filter, Set.mem_setOf_eq]
        constructor
        · rintro (⟨_, hv⟩ | hxP)
          · exact hv
          · exact hPsub (Finset.mem_coe.mpr hxP)
        · intro hv
          rcases Finset.mem_union.mp (Finset.mem_coe.mp (hVY hv)) with hxQ | hxP
          · exact Or.inl ⟨hxQ, hv⟩
          · exact Or.inr hxP
      have hminV_eq : minLights K ((Q' ∪ P : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = 2 ^ d := by
        rw [hmin_eq_illum (Q' ∪ P) (hQ'P_eq_V.symm ▸ hV_front) (hQ'P_eq_V.symm ▸ Set.Subset.rfl),
          ← hmin_eq_illum Y hY_sub_front hVY, hEq]
      have hvolV_ge : ((2 : ℝ) ^ d) ≤ volumeRatio K (Q' ∪ P) := by
        have h1 := le_trans (hmeasure_bound hdisj' hQ'sub hPsub hQ'ind hPtrans μK hμK_prob hμK_int)
          (hμK_le_volRatio (Q' ∪ P))
        rw [hminV_eq] at h1
        simpa using h1
      have hvolV_le : volumeRatio K (Q' ∪ P) ≤ (2 : ℝ) ^ d :=
        hvolRatio_le (Q' ∪ P) (hQ'P_eq_V.symm ▸ fun _ hv => hv.1)
      have hVG_TU := hTU_eq_2K_of_vol (Q' ∪ P) (hQ'P_eq_V.symm ▸ fun _ hv => hv.1)
        (le_antisymm hvolV_le hvolV_ge)
      have hVG : IsVertexGenerated K := by
        dsimp only [IsVertexGenerated]
        rw [← hVG_TU]
        dsimp only [translateUnion]
        ext z
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, ← hQ'P_eq_V, Finset.mem_coe]
      -- Step 3c: Apply Theorem 1.6 and Theorem 1.7 to conclude IsParallelotope K!
      have htfae := theorem_1_6_proof.1 hPoly (by omega) h3
      have hprod : ∃ (a b : ℕ) (ks : List ℕ),
          1 ≤ a + b + ks.length ∧ (∀ k ∈ ks, 3 ≤ k) ∧
          IsAffineEquivSet K (vgProduct a b ks) :=
        (htfae (IsVertexGenerated K) (by simp) _ (by simp)).mp hVG
      rcases hprod with ⟨a, b, ks, hne_prod, hks, hEquiv⟩
      have h17 := theorem_1_7_proof hne_prod hks hEquiv
      have hillum_eq : illuminationNumber K = 2 ^ d := by
        rw [← hmin_eq_illum Y hY_sub_front hVY, hEq]
      refine ⟨?_, hVY⟩
      by_contra hNotPar
      have hbd := (h17.2.2.2 hNotPar).1
      rw [hdim, hillum_eq] at hbd
      -- Need d ≥ 2 (for d = 1, every 1D convex body is a parallelotope!)
      by_cases hd1 : d = 1
      · subst hd1
        have hK_Icc : ∃ lo hi : ℝ, lo < hi ∧ K = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc lo hi} := by
          have hf_cont : ContinuousOn (fun x : Fin 1 → ℝ => x 0) K := (continuous_apply 0).continuousOn
          obtain ⟨p1, hp1, hmin⟩ := hbody.2.1.exists_isMinOn hKne hf_cont
          obtain ⟨p2, hp2, hmax⟩ := hbody.2.1.exists_isMaxOn hKne hf_cont
          have hlt : p1 0 < p2 0 := by
            rcases eq_or_lt_of_le (hmin hp2) with h0 | hlt
            · exfalso
              have hKsing : K = {p1} := by
                apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hp1)
                intro z hz; ext i; fin_cases i
                have h1 : p1 0 ≤ z 0 := hmin hz
                have h2 : z 0 ≤ p2 0 := hmax hz
                change z 0 = p1 0
                linarith
              have : affineDim K = 0 := by rw [hKsing, affineDim, vectorSpan_singleton, finrank_bot]
              omega
            · exact hlt
          refine ⟨p1 0, p2 0, hlt, ?_⟩
          ext z
          constructor
          · intro hz; exact ⟨hmin hz, hmax hz⟩
          · intro hz
            let t := (z 0 - p1 0) / (p2 0 - p1 0)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr (le_of_lt hlt))
            have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hz.2])
            have hEqz : z = (1 - t) • p1 + t • p2 := by
              ext i; fin_cases i
              change z 0 = (1 - t) * p1 0 + t * p2 0
              dsimp only [t]
              field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
            rw [hEqz]
            exact hbody.1 hp1 hp2 (sub_nonneg.mpr ht1) ht0 (by ring)
        obtain ⟨lo, hi, hlt, hKIcc⟩ := hK_Icc
        apply hNotPar
        dsimp only [IsParallelotope]
        rw [hdim]
        let e1 : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) :=
          { toFun := fun u _ => lo + (hi - lo) * u 0
            linear :=
              { toFun := fun u _ => (hi - lo) * u 0
                map_add' := fun u v => by ext i; simp only [Pi.add_apply]; ring
                map_smul' := fun c u => by ext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
            map_vadd' := fun u v => by ext i; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring }
        refine ⟨e1, fun u₁ u₂ hEq => by
          ext i; fin_cases i
          have h := congrFun hEq 0
          simp only [e1, AffineMap.coe_mk] at h
          have : (hi - lo) * (u₁ 0 - u₂ 0) = 0 := by linarith
          have h0 : u₁ 0 - u₂ 0 = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt (sub_pos.mpr hlt))
          change u₁ 0 = u₂ 0; linarith, ?_⟩
        rw [hKIcc]
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hu0 := hu 0
          simp only [e1, AffineMap.coe_mk, Set.mem_setOf_eq, Set.mem_Icc]
          exact ⟨by nlinarith [hu0.1, hu0.2], by nlinarith [hu0.1, hu0.2]⟩
        · intro hz
          refine ⟨fun _ => (z 0 - lo) / (hi - lo), fun _ =>
            ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr (le_of_lt hlt)),
             (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hz.2])⟩, ?_⟩
          ext i; fin_cases i
          change lo + (hi - lo) * ((z 0 - lo) / (hi - lo)) = z 0
          rw [mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))]; ring
      · have hd2 : 2 ≤ d := by omega
        have hpow : 2 ^ d = 4 * 2 ^ (d - 2) := by
          have : d = (d - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          rw [show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
        have hpos : 0 < 2 ^ (d - 2) := by positivity
        omega
    · rintro ⟨hPar, hVY⟩
      rw [hmin_eq_illum Y hY_sub_front hVY, illuminationNumber_of_isParallelotope hPar, hdim]
  -- Part 4: Corollary when V(K) ⊆ Y
  have hPart4 : {v | IsVertex K v} ⊆ (Y : Set (Fin d → ℝ)) →
      illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by
    intro hVY
    rw [← hmin_eq_illum Y hY_sub_front hVY]
    have hle : minLights K (Y : Set (Fin d → ℝ)) ≤ 2 ^ d := by
      have h1 : (minLights K (Y : Set (Fin d → ℝ)) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
        push_cast; exact le_trans hPart2a hPart2b
      exact_mod_cast h1
    exact ⟨hle, ⟨fun hEq => (hPart3.mp hEq).1, fun hPar => hPart3.mpr ⟨hPar, hVY⟩⟩⟩
  exact ⟨hPart1, ⟨hPart2a, hPart2b⟩, hPart3, hPart4⟩

end FewLevelIllumination
