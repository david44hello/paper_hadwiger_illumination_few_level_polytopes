-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Shared Convexity, Polytope, and Illumination Core

Intermediate geometric lemmas providing the shared convexity, polytope, and illumination toolkit
used across the proof library (helper lemmas only; no top-level compared paper theorems):
- Relative interior / boundary properties (`intrinsicFrontier_eq_sdiff`, step shortening,
  finite illuminating sets, characterization of `illuminationNumber`),
- Affine invariance of `affineDim`, `intrinsicInterior`, `intrinsicFrontier`, `Illuminates`,
  `illuminationNumber`, `IsParallelotope`, and `AreAntipodal`,
- Vertex sufficiency for polytopes (`illuminates_of_convexHull`, `illuminates_of_vertices`),
- Antipodal lower bound (`card_le_illuminationNumber_of_pairwise_antipodal`),
- Exact illumination number `2^d` for `unitCube d` and all parallelotopes.
-/

@[expose] public section

namespace FewLevelIllumination

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add_mem_affineSpan_of_mem_vectorSpan {K : Set E} {p v : E}
    (hp : p ∈ affineSpan ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    p + v ∈ affineSpan ℝ K := by
  have hdir : v ∈ (affineSpan ℝ K).direction := by
    rwa [direction_affineSpan]
  have := AffineSubspace.vadd_mem_of_mem_direction hdir hp
  simpa [vadd_eq_add, add_comm] using this

theorem sub_mem_vectorSpan_of_mem_affineSpan {K : Set E} {x y : E}
    (hx : x ∈ affineSpan ℝ K) (hy : y ∈ affineSpan ℝ K) :
    x - y ∈ vectorSpan ℝ K := by
  simpa [vsub_eq_sub] using vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx hy

/-- If `z ∈ intrinsicInterior ℝ K` and `v ∈ vectorSpan ℝ K`, then `z + t • v ∈ intrinsicInterior ℝ K`
for all sufficiently small `|t|`. -/
theorem exists_pos_forall_add_smul_mem_intrinsicInterior {K : Set E} {z v : E}
    (hz : z ∈ intrinsicInterior ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → z + t • v ∈ intrinsicInterior ℝ K := by
  rcases mem_intrinsicInterior.mp hz with ⟨⟨z', hz'_span⟩, hz'_int, rfl⟩
  let γ : ℝ → affineSpan ℝ K := fun t =>
    ⟨z' + t • v, add_mem_affineSpan_of_mem_vectorSpan hz'_span ((vectorSpan ℝ K).smul_mem t hv)⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
    convert hz'_int using 1
    ext; simp [γ]
  have hopen : IsOpen (γ ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))) :=
    isOpen_interior.preimage hγ_cont
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδpos, hball⟩ := hopen 0 hγ0
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have ht' : dist t 0 < δ := by rwa [Real.dist_eq, sub_zero]
  exact mem_intrinsicInterior.mpr ⟨γ t, hball ht', rfl⟩

end Helpers

section BasicIntrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem intrinsicFrontier_eq_sdiff {K : Set E} (hK : IsClosed K) :
    intrinsicFrontier ℝ K = K \ intrinsicInterior ℝ K := by
  rw [← closure_sdiff_intrinsicInterior (𝕜 := ℝ) K, hK.closure_eq]

theorem IsPolytope.convex {K : Set E} (h : IsPolytope K) : Convex ℝ K := by
  rcases h with ⟨S, rfl⟩
  exact convex_convexHull ℝ (S : Set E)

theorem IsPolytope.isCompact {K : Set E} (h : IsPolytope K) : IsCompact K := by
  rcases h with ⟨S, rfl⟩
  exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem IsPolytope.isClosed {K : Set E} (h : IsPolytope K) : IsClosed K :=
  h.isCompact.isClosed

theorem IsPolytope.isConvexBody {K : Set E} (h : IsPolytope K) (hne : K.Nonempty) :
    IsConvexBody K :=
  ⟨h.convex, h.isCompact, hne⟩

theorem IsConvexBody.isClosed {K : Set E} (h : IsConvexBody K) : IsClosed K :=
  h.2.1.isClosed

theorem nonempty_of_one_le_affineDim {K : Set E} (hd : 1 ≤ affineDim K) :
    K.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  simp [affineDim] at hd

theorem IsConvexBody.intrinsicInterior_nonempty {K : Set E} (h : IsConvexBody K) :
    (intrinsicInterior ℝ K).Nonempty :=
  Set.Nonempty.intrinsicInterior h.1 h.2.2

/-- If `x ∈ K`, `K` is convex, and `x + s • v ∈ intrinsicInterior ℝ K` with `s > 0`,
then `x + t • v ∈ intrinsicInterior ℝ K` for every `0 < t ≤ s`. -/
theorem illuminatesBy_mono {K : Set E} (hconv : Convex ℝ K) {x v : E} {s t : ℝ}
    (hx : x ∈ K) (hs : 0 < s) (hv : x + s • v ∈ intrinsicInterior ℝ K)
    (ht0 : 0 < t) (hts : t ≤ s) :
    x + t • v ∈ intrinsicInterior ℝ K := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact hv
  · have hmem : x + t • v ∈ openSegment ℝ (x + s • v) x := by
      refine ⟨t / s, 1 - t / s, div_pos ht0 hs, sub_pos.mpr ((div_lt_one hs).mpr hlt),
        by ring, ?_⟩
      rw [smul_add, smul_smul]
      have hts' : t / s * s = t := div_mul_cancel₀ t (ne_of_gt hs)
      rw [hts']
      module
    exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hv (subset_intrinsicClosure hx) hmem

theorem illuminatesBy_of_mem_intrinsicInterior {K : Set E} {x y : E}
    (hy : y ∈ intrinsicInterior ℝ K) :
    IlluminatesBy K (y - x) x :=
  ⟨1, zero_lt_one, by simpa using hy⟩

/-- If `K` is a compact convex body of dimension `≥ 1`, its relative boundary is nonempty. -/
theorem IsConvexBody.intrinsicFrontier_nonempty {K : Set E} (h : IsConvexBody K)
    (hd : 1 ≤ affineDim K) : (intrinsicFrontier ℝ K).Nonempty := by
  obtain ⟨p, hp⟩ := h.intrinsicInterior_nonempty
  have hne_span : (vectorSpan ℝ K) ≠ ⊥ := by
    intro hbot
    have : affineDim K = 0 := by simp [affineDim, hbot]
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_span
  have hbdd : Bornology.IsBounded K := h.2.1.isBounded
  have hex : ∃ t : ℝ, 0 < t ∧ p + t • u ∉ K := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall p
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    refine ⟨(|R| + 1) / ‖u‖, by positivity, fun hmem => ?_⟩
    have hle := mem_closedBall_iff_norm.mp (hR hmem)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (ne_of_gt hu_pos)] at hle
    linarith [le_abs_self R]
  obtain ⟨T, hTpos, hTout⟩ := hex
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • u ∈ K}
  have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using intrinsicInterior_subset hp⟩
  have hSbdd : BddAbove S := by
    refine ⟨T, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : p + T • u ∈ segment ℝ p (p + t • u) := by
      refine ⟨1 - T / t, T / t,
        sub_nonneg.mpr (le_of_lt ((div_lt_one (lt_trans hTpos hlt)).mpr hlt)),
        div_nonneg (le_of_lt hTpos) (le_of_lt (lt_trans hTpos hlt)), by ring, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt (lt_trans hTpos hlt))]
      module
    exact hTout (h.1.segment_subset (intrinsicInterior_subset hp) ht.2 hmem)
  let t₀ := sSup S
  have ht₀_mem : p + t₀ • u ∈ K := by
    have hclosed : IsClosed S :=
      isClosed_Ici.inter
        (h.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hclosed.csSup_mem hSne hSbdd).2
  have ht₀_not_int : p + t₀ • u ∉ intrinsicInterior ℝ K := by
    intro hint
    obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hint hu_mem
    have hmem_δ : p + (t₀ + δ / 2) • u ∈ K := by
      have h1 : (p + t₀ • u) + (δ / 2) • u ∈ intrinsicInterior ℝ K :=
        hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith)
      have heq : p + (t₀ + δ / 2) • u = (p + t₀ • u) + (δ / 2) • u := by module
      rw [heq]
      exact intrinsicInterior_subset h1
    have ht₀_nn : 0 ≤ t₀ := le_csSup hSbdd ⟨le_rfl, by simpa using intrinsicInterior_subset hp⟩
    have hle : t₀ + δ / 2 ≤ t₀ := le_csSup hSbdd ⟨by linarith, hmem_δ⟩
    linarith
  refine ⟨p + t₀ • u, ?_⟩
  rw [intrinsicFrontier_eq_sdiff h.isClosed]
  exact ⟨ht₀_mem, ht₀_not_int⟩

/-- Every compact convex body has a finite illuminating set of directions. -/
theorem IsConvexBody.exists_finset_illuminates {K : Set E} (h : IsConvexBody K) :
    ∃ V : Finset E, Illuminates K (V : Set E) := by
  obtain ⟨p, hp⟩ := h.intrinsicInterior_nonempty
  rcases mem_intrinsicInterior.mp hp with ⟨⟨p', hp'_span⟩, hp'_int, rfl⟩
  let F : Set (affineSpan ℝ K) := frontier ((↑) ⁻¹' K : Set (affineSpan ℝ K))
  have hKpre_comp : IsCompact ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
    have hsub : ((↑) : affineSpan ℝ K → E) '' ((↑) ⁻¹' K) = K := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨subset_affineSpan ℝ K hx, hx⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hsub.symm ▸ h.2.1)
  have hFsub : F ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
    intro x hx
    exact (h.isClosed.preimage continuous_subtype_val).frontier_subset hx
  have hFcomp : IsCompact F := hKpre_comp.of_isClosed_subset isClosed_frontier hFsub
  let shift (x : affineSpan ℝ K) : affineSpan ℝ K → affineSpan ℝ K := fun y =>
    ⟨(y : E) + ((p' : E) - (x : E)),
      add_mem_affineSpan_of_mem_vectorSpan y.2
        (sub_mem_vectorSpan_of_mem_affineSpan hp'_span x.2)⟩
  let U (x : affineSpan ℝ K) : Set (affineSpan ℝ K) :=
    shift x ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))
  have hUopen : ∀ x, IsOpen (U x) := fun x =>
    isOpen_interior.preimage
      (Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _)
  have hUcov : F ⊆ ⋃ x ∈ F, U x := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    change shift x x ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))
    convert hp'_int using 1
    ext; simp [shift]
  obtain ⟨t, _, htfin, htcov⟩ := hFcomp.elim_finite_subcover_image (fun x _ => hUopen x) hUcov
  classical
  refine ⟨htfin.toFinset.image (fun x : affineSpan ℝ K => (p' : E) - (x : E)), ?_⟩
  intro y hy
  rcases mem_intrinsicFrontier.mp hy with ⟨y', hy'F, rfl⟩
  have hy'U := htcov hy'F
  simp only [Set.mem_iUnion, exists_prop] at hy'U
  rcases hy'U with ⟨x, hxt, hy'_int⟩
  refine ⟨(p' : E) - (x : E),
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, htfin.mem_toFinset.mpr hxt, rfl⟩),
    1, zero_lt_one, ?_⟩
  rw [one_smul]
  exact mem_intrinsicInterior.mpr ⟨shift x y', hy'_int, rfl⟩

theorem illuminationNumber_le_of_illuminates {K : Set E} (hne : (intrinsicFrontier ℝ K).Nonempty)
    {V : Finset E} (hV : Illuminates K (V : Set E)) :
    illuminationNumber K ≤ V.card := by
  classical
  simp only [illuminationNumber, if_pos hne]
  exact Nat.sInf_le ⟨V, le_rfl, hV⟩

theorem illuminationNumber_le_of_illuminates_body {K : Set E}
    {V : Finset E} (hV : Illuminates K (V : Set E)) (hVne : V.Nonempty) :
    illuminationNumber K ≤ V.card := by
  classical
  by_cases hne : (intrinsicFrontier ℝ K).Nonempty
  · exact illuminationNumber_le_of_illuminates hne hV
  · simp only [illuminationNumber, if_neg hne]
    exact hVne.card_pos

theorem exists_finset_illuminates_of_illuminationNumber {K : Set E} (h : IsConvexBody K)
    (hd : 1 ≤ affineDim K) :
    ∃ V : Finset E, V.card = illuminationNumber K ∧ Illuminates K (V : Set E) := by
  classical
  have hne := h.intrinsicFrontier_nonempty hd
  have hS : {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}.Nonempty := by
    obtain ⟨V, hV⟩ := h.exists_finset_illuminates
    exact ⟨V.card, V, le_rfl, hV⟩
  have hmem := Nat.sInf_mem hS
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨V, hVle, hVill⟩
  have hge : illuminationNumber K ≤ V.card := illuminationNumber_le_of_illuminates hne hVill
  have heq : illuminationNumber K =
      sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)} := by
    simp [illuminationNumber, if_pos hne]
  exact ⟨V, le_antisymm (heq ▸ hVle) hge, hVill⟩

theorem le_illuminationNumber_iff {K : Set E} (h : IsConvexBody K) (hd : 1 ≤ affineDim K)
    (n : ℕ) :
    n ≤ illuminationNumber K ↔ ∀ V : Finset E, Illuminates K (V : Set E) → n ≤ V.card := by
  constructor
  · intro hn V hV
    exact le_trans hn (illuminationNumber_le_of_illuminates (h.intrinsicFrontier_nonempty hd) hV)
  · intro hall
    obtain ⟨V, hVcard, hVill⟩ := exists_finset_illuminates_of_illuminationNumber h hd
    rw [← hVcard]
    exact hall V hVill

end BasicIntrinsic

section AffineInvariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An affine map injective on `affineSpan ℝ K` induces a linear equivalence between
`vectorSpan ℝ K` and `vectorSpan ℝ (e '' K)`. -/
noncomputable def linearEquivVectorSpanOfInjOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    vectorSpan ℝ K ≃ₗ[ℝ] vectorSpan ℝ (e '' K) := by
  have hdir : (vectorSpan ℝ K).map e.linear = vectorSpan ℝ (e '' K) := by
    rw [← AffineMap.map_vectorSpan]
  let f : vectorSpan ℝ K →ₗ[ℝ] vectorSpan ℝ (e '' K) :=
    e.linear.restrict (fun v hv => hdir ▸ Submodule.mem_map_of_mem hv)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    ext
    by_cases hK : K.Nonempty
    · obtain ⟨p, hp⟩ := hK
      have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
      have h1 : p + v₁ ∈ affineSpan ℝ K := add_mem_affineSpan_of_mem_vectorSpan hp_span hv₁
      have h2 : p + v₂ ∈ affineSpan ℝ K := add_mem_affineSpan_of_mem_vectorSpan hp_span hv₂
      have hlin : e.linear v₁ = e.linear v₂ := congrArg Subtype.val heq
      have hev1 : e (p + v₁) = e p + e.linear v₁ := by
        simpa [vadd_eq_add, add_comm] using e.map_vadd p v₁
      have hev2 : e (p + v₂) = e p + e.linear v₂ := by
        simpa [vadd_eq_add, add_comm] using e.map_vadd p v₂
      have hev : e (p + v₁) = e (p + v₂) := by rw [hev1, hev2, hlin]
      have := hinj h1 h2 hev
      exact add_left_cancel this
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      subst hK
      simp only [vectorSpan_empty, Submodule.mem_bot] at hv₁ hv₂
      exact hv₁.trans hv₂.symm
  · rintro ⟨w, hw⟩
    rw [← hdir] at hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

theorem affineDim_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    affineDim (e '' K) = affineDim K :=
  (linearEquivVectorSpanOfInjOn e hinj).finrank_eq.symm

/-- An affine map injective on `affineSpan ℝ K` induces a homeomorphism
`affineSpan ℝ K ≃ₜ affineSpan ℝ (e '' K)` agreeing with `e`. -/
private theorem homeomorph_affineSpan_of_injOn {K : Set E} (hK : K.Nonempty)
    (e : E →ᵃ[ℝ] F) (hinj : Set.InjOn e (affineSpan ℝ K)) :
    ∃ φ : affineSpan ℝ K ≃ₜ affineSpan ℝ (e '' K),
      ∀ x : affineSpan ℝ K, (φ x : F) = e (x : E) := by
  obtain ⟨p, hp⟩ := hK
  have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
  have hep_span : e p ∈ affineSpan ℝ (e '' K) := subset_affineSpan ℝ (e '' K) ⟨p, hp, rfl⟩
  let L := (linearEquivVectorSpanOfInjOn e hinj).toContinuousLinearEquiv
  let toFun : affineSpan ℝ K → affineSpan ℝ (e '' K) := fun x =>
    ⟨e (x : E), by
      have hv : (x : E) - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan x.2 hp_span
      have hev : e (x : E) = e p + e.linear ((x : E) - p) := by
        have := e.map_vadd p ((x : E) - p)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_comm]
      rw [hev]
      exact add_mem_affineSpan_of_mem_vectorSpan hep_span (L ⟨(x : E) - p, hv⟩).2⟩
  let invFun : affineSpan ℝ (e '' K) → affineSpan ℝ K := fun y =>
    ⟨p + (L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩ : E),
      add_mem_affineSpan_of_mem_vectorSpan hp_span
        (L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    ext
    simp only [invFun, toFun]
    have hv : (x : E) - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan x.2 hp_span
    have hsub : e (x : E) - e p = (L ⟨(x : E) - p, hv⟩ : F) := by
      have := e.map_vadd p ((x : E) - p)
      simp only [vadd_eq_add, sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
      rfl
    have harg : (⟨e (x : E) - e p,
        sub_mem_vectorSpan_of_mem_affineSpan (toFun x).2 hep_span⟩ :
        vectorSpan ℝ (e '' K)) = L ⟨(x : E) - p, hv⟩ := Subtype.ext hsub
    rw [harg, L.symm_apply_apply]
    simp
  have hright : Function.RightInverse invFun toFun := by
    intro y
    ext
    simp only [toFun, invFun]
    set v := L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩
    have h1 : e (p + (v : E)) = e p + e.linear (v : E) := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd p (v : E)
    rw [h1]
    have h2 : e.linear (v : E) = (L v : F) := rfl
    rw [h2, L.apply_symm_apply]
    simp
  have hcont_to : Continuous toFun :=
    Continuous.subtype_mk (e.continuous_of_finiteDimensional.comp continuous_subtype_val) _
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub_cont : Continuous (fun y : affineSpan ℝ (e '' K) =>
        (⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩ :
          vectorSpan ℝ (e '' K))) :=
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
    exact continuous_const.add (continuous_subtype_val.comp (L.symm.continuous.comp hsub_cont))
  exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩, fun _ => rfl⟩

theorem intrinsicInterior_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    intrinsicInterior ℝ (e '' K) = e '' intrinsicInterior ℝ K := by
  by_cases hK : K.Nonempty
  · obtain ⟨φ, hφ⟩ := homeomorph_affineSpan_of_injOn hK e hinj
    have hpre : φ '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) =
        ((↑) ⁻¹' (e '' K) : Set (affineSpan ℝ (e '' K))) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hφ x]
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        refine ⟨⟨x, subset_affineSpan ℝ K hx⟩, hx, ?_⟩
        ext; rw [hφ]; exact hxy
    ext y
    simp only [mem_intrinsicInterior, Set.mem_image]
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [← hpre, ← φ.image_interior] at hy'
      rcases hy' with ⟨x', hx', rfl⟩
      exact ⟨x', ⟨x', hx', rfl⟩, (hφ x').symm⟩
    · rintro ⟨x, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨φ x', ?_, hφ x'⟩
      rw [← hpre, ← φ.image_interior]
      exact ⟨x', hx', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    simp

theorem intrinsicFrontier_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    intrinsicFrontier ℝ (e '' K) = e '' intrinsicFrontier ℝ K := by
  by_cases hK : K.Nonempty
  · obtain ⟨φ, hφ⟩ := homeomorph_affineSpan_of_injOn hK e hinj
    have hpre : φ '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) =
        ((↑) ⁻¹' (e '' K) : Set (affineSpan ℝ (e '' K))) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hφ x]
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        refine ⟨⟨x, subset_affineSpan ℝ K hx⟩, hx, ?_⟩
        ext; rw [hφ]; exact hxy
    ext y
    simp only [mem_intrinsicFrontier, Set.mem_image]
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [← hpre, ← φ.image_frontier] at hy'
      rcases hy' with ⟨x', hx', rfl⟩
      exact ⟨x', ⟨x', hx', rfl⟩, (hφ x').symm⟩
    · rintro ⟨x, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨φ x', ?_, hφ x'⟩
      rw [← hpre, ← φ.image_frontier]
      exact ⟨x', hx', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    simp

theorem illuminatesBy_image_of_injOn_forward {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) {x v : E}
    (h : IlluminatesBy K v x) :
    IlluminatesBy (e '' K) (e.linear v) (e x) := by
  rcases h with ⟨s, hs, hmem⟩
  refine ⟨s, hs, ?_⟩
  rw [intrinsicInterior_image_of_injOn e hinj]
  refine ⟨x + s • v, hmem, ?_⟩
  have := e.map_vadd x (s • v)
  simp only [vadd_eq_add, map_smul] at this
  rw [add_comm, this, add_comm]

theorem illuminatesBy_image_of_injOn_backward {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) {x : E} {w : F}
    (hx : x ∈ affineSpan ℝ K) (h : IlluminatesBy (e '' K) w (e x)) :
    ∃ v ∈ vectorSpan ℝ K, e.linear v = w ∧ IlluminatesBy K v x := by
  rcases h with ⟨s, hs, hmem⟩
  rw [intrinsicInterior_image_of_injOn e hinj] at hmem
  rcases hmem with ⟨z, hz, hez⟩
  have hz_span : z ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hz)
  have hzx : z - x ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan hz_span hx
  refine ⟨s⁻¹ • (z - x), (vectorSpan ℝ K).smul_mem _ hzx, ?_, s, hs, ?_⟩
  · have hlin : e.linear (z - x) = e z - e x := by
      have := e.map_vadd x (z - x)
      simp only [vadd_eq_add, sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    rw [map_smul, hlin, hez, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hs),
      one_smul]
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul, add_sub_cancel]
    exact hz

theorem illuminationNumber_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  classical
  have hfront : (intrinsicFrontier ℝ (e '' K)).Nonempty ↔ (intrinsicFrontier ℝ K).Nonempty := by
    rw [intrinsicFrontier_image_of_injOn e hinj, Set.image_nonempty]
  simp only [illuminationNumber]
  by_cases hne : (intrinsicFrontier ℝ K).Nonempty
  · rw [if_pos (hfront.mpr hne), if_pos hne]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W, hWcard, hWill⟩
      let L := linearEquivVectorSpanOfInjOn e hinj
      let lift : F → E := fun w =>
        if hw : w ∈ vectorSpan ℝ (e '' K) then (L.symm ⟨w, hw⟩ : E) else 0
      refine ⟨W.image lift, le_trans Finset.card_image_le hWcard, ?_⟩
      intro x hx
      have hx_span : x ∈ affineSpan ℝ K := by
        rcases mem_intrinsicFrontier.mp hx with ⟨x', _, rfl⟩
        exact x'.2
      have hex : e x ∈ intrinsicFrontier ℝ (e '' K) := by
        rw [intrinsicFrontier_image_of_injOn e hinj]
        exact ⟨x, hx, rfl⟩
      obtain ⟨w, hwW, hwx⟩ := hWill (e x) hex
      obtain ⟨v, hv_span, hv_eq, hv_ill⟩ :=
        illuminatesBy_image_of_injOn_backward e hinj hx_span hwx
      have hw_mem : w ∈ vectorSpan ℝ (e '' K) := by
        rw [← hv_eq]
        exact (L ⟨v, hv_span⟩).2
      have hlift : lift w = v := by
        simp only [lift, dif_pos hw_mem]
        have : (⟨w, hw_mem⟩ : vectorSpan ℝ (e '' K)) = L ⟨v, hv_span⟩ := Subtype.ext hv_eq.symm
        rw [this, L.symm_apply_apply]
      refine ⟨v, ?_, hv_ill⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_coe.mp hwW, hlift⟩)
    · rintro ⟨V, hVcard, hVill⟩
      refine ⟨V.image e.linear, le_trans Finset.card_image_le hVcard, ?_⟩
      intro y hy
      rw [intrinsicFrontier_image_of_injOn e hinj] at hy
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨v, hvV, hvx⟩ := hVill x hx
      exact ⟨e.linear v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp hvV, rfl⟩),
        illuminatesBy_image_of_injOn_forward e hinj hvx⟩
  · rw [if_neg (mt hfront.mp hne), if_neg hne]

theorem affineSpan_unitCube (d : ℕ) : affineSpan ℝ (unitCube d) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h0 : (0 : Fin d → ℝ) ∈ unitCube d := fun _ => ⟨le_rfl, zero_le_one⟩
  have hmem0 : (0 : Fin d → ℝ) ∈ affineSpan ℝ (unitCube d) := subset_affineSpan _ _ h0
  have hx_vec : x ∈ vectorSpan ℝ (unitCube d) := by
    have hbasis : ∀ i : Fin d, Pi.single i (1 : ℝ) ∈ vectorSpan ℝ (unitCube d) := by
      intro i
      have hi : Pi.single i (1 : ℝ) ∈ unitCube d := by
        intro j; by_cases hij : j = i
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      simpa using vsub_mem_vectorSpan ℝ hi h0
    have hx_eq : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
  simpa using add_mem_affineSpan_of_mem_vectorSpan hmem0 hx_vec

theorem isParallelotope_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    IsParallelotope (e '' K) ↔ IsParallelotope K := by
  have hdim : affineDim (e '' K) = affineDim K := affineDim_image_of_injOn e hinj
  constructor
  · rintro ⟨f, hfinj, hfim⟩
    by_cases hK : K.Nonempty
    · let castL : (Fin (affineDim K) → ℝ) ≃ₗ[ℝ] (Fin (affineDim (e '' K)) → ℝ) :=
        { toFun := fun x i => x (finCongr hdim i)
          invFun := fun y i => y (finCongr hdim.symm i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun x => by ext i; simp
          right_inv := fun y => by ext i; simp }
      let f' : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] F := f.comp castL.toLinearMap.toAffineMap
      have hf'inj : Function.Injective f' := hfinj.comp castL.injective
      have hf'im : f' '' unitCube (affineDim K) = e '' K := by
        rw [AffineMap.coe_comp, Set.image_comp]
        have hcube : (castL.toLinearMap.toAffineMap :
            (Fin (affineDim K) → ℝ) → (Fin (affineDim (e '' K)) → ℝ)) ''
            unitCube (affineDim K) = unitCube (affineDim (e '' K)) := by
          ext y
          simp only [Set.mem_image, unitCube, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, hx, rfl⟩ i
            exact hx (finCongr hdim i)
          · intro hy
            refine ⟨castL.symm y, fun i => hy (finCongr hdim.symm i), castL.apply_symm_apply y⟩
        rw [hcube, hfim]
      have hf'_span : ∀ u : Fin (affineDim K) → ℝ, f' u ∈ affineSpan ℝ (e '' K) := by
        intro u
        have hu : u ∈ affineSpan ℝ (unitCube (affineDim K)) :=
          (affineSpan_unitCube (affineDim K)) ▸ Set.mem_univ u
        have : f' u ∈ (affineSpan ℝ (unitCube (affineDim K))).map f' := ⟨u, hu, rfl⟩
        rw [AffineSubspace.map_span, hf'im] at this
        exact this
      have hf'_lin_mem : ∀ v : Fin (affineDim K) → ℝ, f'.linear v ∈ vectorSpan ℝ (e '' K) := by
        intro v
        have hv : f' v - f' 0 = f'.linear v := by
          have := f'.map_vadd 0 v
          simp only [vadd_eq_add, add_zero] at this
          rw [this, add_sub_cancel_right]
        rw [← hv]
        exact sub_mem_vectorSpan_of_mem_affineSpan (hf'_span v) (hf'_span 0)
      obtain ⟨p, hp⟩ := hK
      have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
      have hep_span : e p ∈ affineSpan ℝ (e '' K) := subset_affineSpan ℝ (e '' K) ⟨p, hp, rfl⟩
      let L := linearEquivVectorSpanOfInjOn e hinj
      let invMap : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E :=
        { toFun := fun u =>
            p + (L.symm ⟨f' u - e p,
              sub_mem_vectorSpan_of_mem_affineSpan (hf'_span u) hep_span⟩ : E)
          linear := (Submodule.subtype _).comp (L.symm.toLinearMap.comp
            (f'.linear.codRestrict (vectorSpan ℝ (e '' K)) hf'_lin_mem))
          map_vadd' := fun u v => by
            simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
              LinearEquiv.coe_toLinearMap]
            have hfv : f' (v + u) - e p = f'.linear v + (f' u - e p) := by
              have := f'.map_vadd u v
              simp only [vadd_eq_add] at this
              rw [this]; abel
            have hsub : (⟨f' (v + u) - e p,
                sub_mem_vectorSpan_of_mem_affineSpan (hf'_span (v + u)) hep_span⟩ :
                vectorSpan ℝ (e '' K)) =
                (f'.linear.codRestrict (vectorSpan ℝ (e '' K)) hf'_lin_mem) v +
                ⟨f' u - e p, sub_mem_vectorSpan_of_mem_affineSpan (hf'_span u) hep_span⟩ := by
              ext; exact hfv
            rw [hsub, map_add, Submodule.coe_add]
            abel }
      have he_inv : ∀ u, e (invMap u) = f' u := by
        intro u
        simp only [invMap, AffineMap.coe_mk]
        set v := L.symm ⟨f' u - e p, sub_mem_vectorSpan_of_mem_affineSpan (hf'_span u) hep_span⟩
        have h1 : e (p + (v : E)) = e p + e.linear (v : E) := by
          simpa [vadd_eq_add, add_comm] using e.map_vadd p (v : E)
        rw [h1]
        have h2 : e.linear (v : E) = (L v : F) := rfl
        rw [h2, L.apply_symm_apply]
        simp
      have hinv_span : ∀ u, invMap u ∈ affineSpan ℝ K := fun u =>
        add_mem_affineSpan_of_mem_vectorSpan hp_span
          (L.symm ⟨f' u - e p, sub_mem_vectorSpan_of_mem_affineSpan (hf'_span u) hep_span⟩).2
      refine ⟨invMap, fun u₁ u₂ hEq => hf'inj (by rw [← he_inv u₁, ← he_inv u₂, hEq]), ?_⟩
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem : e (invMap u) ∈ e '' K := by
          rw [he_inv u, ← hf'im]; exact ⟨u, hu, rfl⟩
        rcases hmem with ⟨y, hy, hey⟩
        rw [hinj (hinv_span u) (subset_affineSpan ℝ K hy) hey.symm]
        exact hy
      · intro hx
        have : e x ∈ f' '' unitCube (affineDim K) := hf'im.symm ▸ ⟨x, hx, rfl⟩
        rcases this with ⟨u, hu, hfu⟩
        exact ⟨u, hu, hinj (hinv_span u) (subset_affineSpan ℝ K hx) (by rw [he_inv u, hfu])⟩
    · exfalso
      have h0 : f 0 ∈ f '' unitCube (affineDim (e '' K)) :=
        ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [hfim] at h0
      rcases h0 with ⟨x, hx, _⟩
      exact hK ⟨x, hx⟩
  · rintro ⟨f, hfinj, hfim⟩
    let castL : (Fin (affineDim (e '' K)) → ℝ) ≃ₗ[ℝ] (Fin (affineDim K) → ℝ) :=
      { toFun := fun x i => x (finCongr hdim.symm i)
        invFun := fun y i => y (finCongr hdim i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by ext i; simp
        right_inv := fun y => by ext i; simp }
    refine ⟨(e.comp f).comp castL.toLinearMap.toAffineMap, ?_, ?_⟩
    · intro u₁ u₂ hEq
      have hf_span : ∀ u, f u ∈ affineSpan ℝ K := by
        intro u
        have hu : u ∈ affineSpan ℝ (unitCube (affineDim K)) :=
          (affineSpan_unitCube (affineDim K)) ▸ Set.mem_univ u
        have : f u ∈ (affineSpan ℝ (unitCube (affineDim K))).map f := ⟨u, hu, rfl⟩
        rw [AffineSubspace.map_span, hfim] at this
        exact this
      exact castL.injective (hfinj (hinj (hf_span (castL u₁)) (hf_span (castL u₂)) hEq))
    · rw [AffineMap.coe_comp, Set.image_comp]
      have hcube : (castL.toLinearMap.toAffineMap :
          (Fin (affineDim (e '' K)) → ℝ) → (Fin (affineDim K) → ℝ)) ''
          unitCube (affineDim (e '' K)) = unitCube (affineDim K) := by
        ext y
        simp only [Set.mem_image, unitCube, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, rfl⟩ i
          exact hx (finCongr hdim.symm i)
        · intro hy
          refine ⟨castL.symm y, fun i => hy (finCongr hdim i), castL.apply_symm_apply y⟩
      rw [hcube, AffineMap.coe_comp, Set.image_comp, hfim]

theorem areAntipodal_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    AreAntipodal (e '' K) (e x) (e y) ↔ AreAntipodal K x y := by
  constructor
  · rintro ⟨_, _, ℓ, hℓ, hlt⟩
    refine ⟨hx, hy, ℓ.comp e.linear, ?_, ?_⟩
    · intro z hz
      have h1 := hℓ (e z) ⟨z, hz, rfl⟩
      have hex : e z - e x = e.linear (z - x) := by
        have := e.map_vadd x (z - x)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      have hey : e y - e z = e.linear (y - z) := by
        have := e.map_vadd z (y - z)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      constructor
      · have : 0 ≤ ℓ (e z - e x) := by rw [map_sub]; linarith [h1.1]
        rw [hex, map_sub, map_sub] at this
        simpa using sub_nonneg.mp this
      · have : 0 ≤ ℓ (e y - e z) := by rw [map_sub]; linarith [h1.2]
        rw [hey, map_sub, map_sub] at this
        simpa using sub_nonneg.mp this
    · have hexy : e y - e x = e.linear (y - x) := by
        have := e.map_vadd x (y - x)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      have : 0 < ℓ (e y - e x) := by rw [map_sub]; linarith
      rw [hexy, map_sub, map_sub] at this
      simpa using sub_pos.mp this
  · rintro ⟨_, _, ℓ, hℓ, hlt⟩
    let L := linearEquivVectorSpanOfInjOn e hinj
    let ℓ₀ : vectorSpan ℝ (e '' K) →ₗ[ℝ] ℝ := (ℓ.comp (Submodule.subtype _)).comp L.symm.toLinearMap
    obtain ⟨ℓF, hℓF_ext⟩ := ℓ₀.exists_extend
    have hℓF_on : ∀ v ∈ vectorSpan ℝ K, ℓF (e.linear v) = ℓ v := by
      intro v hv
      have h1 := LinearMap.congr_fun hℓF_ext (L ⟨v, hv⟩)
      have hL : (L ⟨v, hv⟩ : F) = e.linear v := rfl
      rw [← hL]
      simpa [ℓ₀, L] using h1
    refine ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ℓF, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hzx : z - x ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hz hx
      have hyz : y - z ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hz
      have h1 : e z - e x = e.linear (z - x) := by
        have := e.map_vadd x (z - x)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      have h2 : e y - e z = e.linear (y - z) := by
        have := e.map_vadd z (y - z)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      constructor
      · have : ℓF (e z) - ℓF (e x) = ℓ z - ℓ x := by
          rw [← map_sub, h1, hℓF_on _ hzx, map_sub]
        linarith [(hℓ z hz).1]
      · have : ℓF (e y) - ℓF (e z) = ℓ y - ℓ z := by
          rw [← map_sub, h2, hℓF_on _ hyz, map_sub]
        linarith [(hℓ z hz).2]
    · have hyx : y - x ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hx
      have h1 : e y - e x = e.linear (y - x) := by
        have := e.map_vadd x (y - x)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      have : ℓF (e y) - ℓF (e x) = ℓ y - ℓ x := by
        rw [← map_sub, h1, hℓF_on _ hyx, map_sub]
      linarith

end AffineInvariance

section AntipodalAndVertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonconstant linear functional on `K` cannot attain its minimum or maximum at any
point of `intrinsicInterior ℝ K`. -/
theorem linear_strict_on_intrinsicInterior {K : Set E} {ℓ : E →ₗ[ℝ] ℝ} {x y z : E}
    (hx : x ∈ K) (hy : y ∈ K) (hlt : ℓ x < ℓ y)
    (hmin : ∀ w ∈ K, ℓ x ≤ ℓ w) (hmax : ∀ w ∈ K, ℓ w ≤ ℓ y)
    (hz : z ∈ intrinsicInterior ℝ K) :
    ℓ x < ℓ z ∧ ℓ z < ℓ y := by
  have hv_mem : y - x ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hx
  obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv_mem
  have hpos : z + (δ / 2) • (y - x) ∈ K :=
    intrinsicInterior_subset (hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))
  have hneg : z + (-(δ / 2)) • (y - x) ∈ K :=
    intrinsicInterior_subset (hball (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))
  have h1 := hmin _ hneg
  have h2 := hmax _ hpos
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1 h2
  have hdiff : 0 < (δ / 2) * (ℓ y - ℓ x) := mul_pos (half_pos hδpos) (sub_pos.mpr hlt)
  constructor <;> linarith

/-- No single direction `v` can illuminate two antipodal points of `K`. -/
theorem not_illuminatesBy_both_of_areAntipodal {K : Set E} {x y v : E}
    (hant : AreAntipodal K x y) (hx : IlluminatesBy K v x) (hy : IlluminatesBy K v y) :
    False := by
  rcases hant with ⟨hxK, hyK, ℓ, hℓ, hlt⟩
  rcases hx with ⟨s₁, hs₁, hmem₁⟩
  rcases hy with ⟨s₂, hs₂, hmem₂⟩
  have h1 := (linear_strict_on_intrinsicInterior hxK hyK hlt (fun w hw => (hℓ w hw).1)
    (fun w hw => (hℓ w hw).2) hmem₁).1
  have h2 := (linear_strict_on_intrinsicInterior hxK hyK hlt (fun w hw => (hℓ w hw).1)
    (fun w hw => (hℓ w hw).2) hmem₂).2
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2
  have hvpos : 0 < ℓ v := by nlinarith
  have hvneg : ℓ v < 0 := by nlinarith
  linarith

theorem mem_intrinsicFrontier_of_areAntipodal {K : Set E} (hclosed : IsClosed K) {x y : E}
    (hant : AreAntipodal K x y) :
    x ∈ intrinsicFrontier ℝ K ∧ y ∈ intrinsicFrontier ℝ K := by
  rcases hant with ⟨hxK, hyK, ℓ, hℓ, hlt⟩
  rw [intrinsicFrontier_eq_sdiff hclosed]
  refine ⟨⟨hxK, fun hint => ?_⟩, ⟨hyK, fun hint => ?_⟩⟩
  · have := (linear_strict_on_intrinsicInterior hxK hyK hlt (fun w hw => (hℓ w hw).1)
      (fun w hw => (hℓ w hw).2) hint).1
    linarith
  · have := (linear_strict_on_intrinsicInterior hxK hyK hlt (fun w hw => (hℓ w hw).1)
      (fun w hw => (hℓ w hw).2) hint).2
    linarith

/-- Antipodal lower bound: if `A` is a finite set of pairwise antipodal points of a convex body
`K` of dimension `≥ 1`, then `A.card ≤ illuminationNumber K`. -/
theorem card_le_illuminationNumber_of_pairwise_antipodal {K : Set E} (h : IsConvexBody K)
    (hd : 1 ≤ affineDim K) (A : Finset E)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal K x y) :
    A.card ≤ illuminationNumber K := by
  classical
  by_cases hA1 : A.card ≤ 1
  · have hpos : 1 ≤ illuminationNumber K := by
      obtain ⟨V, hVcard, hVill⟩ := exists_finset_illuminates_of_illuminationNumber h hd
      obtain ⟨x, hx⟩ := h.intrinsicFrontier_nonempty hd
      obtain ⟨v, hv, _⟩ := hVill x hx
      rw [← hVcard]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_coe.mp hv⟩
    omega
  · rw [le_illuminationNumber_iff h hd]
    intro V hVill
    have hfront : ∀ x ∈ A, x ∈ intrinsicFrontier ℝ K := by
      intro x hx
      have hne : (A.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy⟩ := hne
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      exact (mem_intrinsicFrontier_of_areAntipodal h.isClosed (hA x hx y hyA hxy)).1
    choose f hfV hfill using fun x (hx : x ∈ A) => hVill x (hfront x hx)
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ A then f x hx else 0)
      (fun x hx => by
        have hx' : x ∈ A := Finset.mem_coe.mp hx
        change (if hx : x ∈ A then f x hx else 0) ∈ (V : Set E)
        simp only [hx', ↓reduceDIte]
        exact hfV x hx')
      (fun x hx y hy hEq => ?_)
    by_contra hxy
    have hx' : x ∈ A := Finset.mem_coe.mp hx
    have hy' : y ∈ A := Finset.mem_coe.mp hy
    have hEq' : f x hx' = f y hy' := by simpa [dif_pos hx', dif_pos hy'] using hEq
    have h1 := hfill x hx'
    have h2 := hfill y hy'
    rw [hEq'] at h1
    exact not_illuminatesBy_both_of_areAntipodal (hA x hx' y hy' hxy) h1 h2

/-- Any extreme point of `convexHull ℝ S` lies in `S`. -/
theorem extremePoints_convexHull_subset {S : Set E} :
    Set.extremePoints ℝ (convexHull ℝ S) ⊆ S := by
  classical
  intro x hx
  have hx_mem : x ∈ convexHull ℝ S := hx.1
  rw [convexHull_eq] at hx_mem
  rcases hx_mem with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  have hex : ∃ i ∈ t, 0 < w i := by
    by_contra hall
    push Not at hall
    have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw0 i hi)
    linarith
  obtain ⟨i₀, hi₀t, hwi₀⟩ := hex
  rcases eq_or_lt_of_le (show w i₀ ≤ 1 from by
      have := Finset.single_le_sum (fun i hi => hw0 i hi) hi₀t
      linarith) with hwi₀_one | hwi₀_lt
  · have hrest : ∀ i ∈ t, i ≠ i₀ → w i = 0 := by
      intro i hi hne
      by_contra hne0
      have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hne0)
      have hsum : w i₀ + w i ≤ ∑ j ∈ t, w j := by
        rw [← Finset.sum_pair hne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption)
          (fun j hj _ => hw0 j hj)
      linarith
    have hEq : t.centerMass w z = z i₀ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      rw [Finset.sum_eq_single i₀ (fun i hi hne => by simp [hrest i hi hne])
        (fun h => absurd hi₀t h), hwi₀_one, one_smul]
    rw [hEq]
    exact hzS i₀ hi₀t
  · let w' : ι → ℝ := fun i => if i = i₀ then 0 else w i / (1 - w i₀)
    have hdenom : 0 < 1 - w i₀ := sub_pos.mpr hwi₀_lt
    have hw'0 : ∀ i ∈ t, 0 ≤ w' i := by
      intro i hi; by_cases h : i = i₀
      · simp [w', h]
      · simp only [w', h, ↓reduceIte]
        exact div_nonneg (hw0 i hi) (le_of_lt hdenom)
    have hw'1 : ∑ i ∈ t, w' i = 1 := by
      have h1 : ∑ i ∈ t, w' i = (∑ i ∈ t.erase i₀, w i) / (1 - w i₀) := by
        rw [← Finset.add_sum_erase _ _ hi₀t]
        simp only [w', if_pos rfl, zero_add]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi), div_eq_mul_inv]
      have h2 : ∑ i ∈ t.erase i₀, w i = 1 - w i₀ := by
        have := Finset.add_sum_erase t w hi₀t
        linarith
      rw [h1, h2, div_self (ne_of_gt hdenom)]
    let y : E := t.centerMass w' z
    have hyK : y ∈ convexHull ℝ S := by
      rw [convexHull_eq]
      exact ⟨ι, t, w', z, hw'0, hw'1, hzS, rfl⟩
    have hzK : z i₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (hzS i₀ hi₀t)
    have hseg : t.centerMass w z ∈ openSegment ℝ (z i₀) y := by
      refine ⟨w i₀, 1 - w i₀, hwi₀, hdenom, by ring, ?_⟩
      dsimp only [y]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw'1]
      rw [← Finset.add_sum_erase t (fun i => w' i • z i) hi₀t]
      simp only [w', ↓reduceIte, zero_smul, zero_add]
      rw [Finset.smul_sum, ← Finset.add_sum_erase t (fun i => w i • z i) hi₀t]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      simp only [w', hne, ↓reduceIte, smul_smul, mul_div_cancel₀ _ (ne_of_gt hdenom)]
    have hEq := hx.2 hzK hyK hseg
    exact hEq.symm ▸ hzS i₀ hi₀t

/-- Every polytope is the convex hull of its finite set of vertices. -/
theorem IsPolytope.eq_convexHull_extremePoints {K : Set E} (h : IsPolytope K) :
    K = convexHull ℝ (Set.extremePoints ℝ K) := by
  rcases h with ⟨S, rfl⟩
  have hsub : Set.extremePoints ℝ (convexHull ℝ (S : Set E)) ⊆ (S : Set E) :=
    extremePoints_convexHull_subset
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E))).Finite :=
    S.finite_toSet.subset hsub
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (convexHull ℝ (S : Set E)))) :=
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hkm := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (S : Set E))
  rw [hclosed.closure_eq] at hkm
  exact hkm.symm

/-- Vertex sufficiency (Paper §2, first paragraph): if `K` is closed and equals `convexHull ℝ S`,
and every point of `S` is illuminated by some direction in `V`, then `V` illuminates `K`. -/
theorem illuminates_of_convexHull {K S V : Set E} (hclosed : IsClosed K)
    (hK : K = convexHull ℝ S)
    (hV : ∀ x ∈ S, ∃ v ∈ V, IlluminatesBy K v x) :
    Illuminates K V := by
  classical
  have hconv : Convex ℝ K := hK ▸ convex_convexHull ℝ S
  intro x hx
  have hxK : x ∈ K := (intrinsicFrontier_eq_sdiff hclosed ▸ hx).1
  rw [hK, convexHull_eq] at hxK
  rcases hxK with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  have hex : ∃ i ∈ t, 0 < w i := by
    by_contra hall
    push Not at hall
    have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw0 i hi)
    linarith
  obtain ⟨i₀, hi₀t, hwi₀⟩ := hex
  obtain ⟨v, hvV, s, hspos, hmem⟩ := hV (z i₀) (hzS i₀ hi₀t)
  refine ⟨v, hvV, w i₀ * s, mul_pos hwi₀ hspos, ?_⟩
  rcases eq_or_lt_of_le (show w i₀ ≤ 1 from by
      have := Finset.single_le_sum (fun i hi => hw0 i hi) hi₀t
      linarith) with hwi₀_one | hwi₀_lt
  · have hrest : ∀ i ∈ t, i ≠ i₀ → w i = 0 := by
      intro i hi hne
      by_contra hne0
      have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hne0)
      have hsum : w i₀ + w i ≤ ∑ j ∈ t, w j := by
        rw [← Finset.sum_pair hne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption)
          (fun j hj _ => hw0 j hj)
      linarith
    have hEq : t.centerMass w z = z i₀ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      rw [Finset.sum_eq_single i₀ (fun i hi hne => by simp [hrest i hi hne])
        (fun h => absurd hi₀t h), hwi₀_one, one_smul]
    rw [hEq, hwi₀_one, one_mul]
    exact hmem
  · let w' : ι → ℝ := fun i => if i = i₀ then 0 else w i / (1 - w i₀)
    have hdenom : 0 < 1 - w i₀ := sub_pos.mpr hwi₀_lt
    have hw'0 : ∀ i ∈ t, 0 ≤ w' i := by
      intro i hi; by_cases h : i = i₀
      · simp [w', h]
      · simp only [w', if_neg h]; exact div_nonneg (hw0 i hi) (le_of_lt hdenom)
    have hw'1 : ∑ i ∈ t, w' i = 1 := by
      have h1 : ∑ i ∈ t, w' i = (∑ i ∈ t.erase i₀, w i) / (1 - w i₀) := by
        rw [← Finset.add_sum_erase _ _ hi₀t]
        simp only [w', if_pos rfl, zero_add]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi), div_eq_mul_inv]
      have h2 : ∑ i ∈ t.erase i₀, w i = 1 - w i₀ := by
        have := Finset.add_sum_erase t w hi₀t
        linarith
      rw [h1, h2, div_self (ne_of_gt hdenom)]
    let y : E := t.centerMass w' z
    have hyK : y ∈ K := by
      rw [hK, convexHull_eq]
      exact ⟨ι, t, w', z, hw'0, hw'1, hzS, rfl⟩
    have hseg : t.centerMass w z + (w i₀ * s) • v ∈ openSegment ℝ (z i₀ + s • v) y := by
      refine ⟨w i₀, 1 - w i₀, hwi₀, hdenom, by ring, ?_⟩
      dsimp only [y]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw'1,
        smul_add, smul_smul, add_assoc, add_comm ((w i₀ * s) • v), ← add_assoc]
      congr 1
      rw [← Finset.add_sum_erase t (fun i => w' i • z i) hi₀t]
      simp only [w', ↓reduceIte, zero_smul, zero_add]
      rw [Finset.smul_sum, ← Finset.add_sum_erase t (fun i => w i • z i) hi₀t]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      simp only [w', hne, ↓reduceIte, smul_smul, mul_div_cancel₀ _ (ne_of_gt hdenom)]
    exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hmem (subset_intrinsicClosure hyK) hseg

theorem illuminates_of_vertices {K V : Set E} (hPoly : IsPolytope K)
    (hV : ∀ v, IsVertex K v → ∃ w ∈ V, IlluminatesBy K w v) :
    Illuminates K V :=
  illuminates_of_convexHull hPoly.isClosed hPoly.eq_convexHull_extremePoints hV

end AntipodalAndVertices

section UnitCubeAndParallelotopes

theorem unitCube_eq_pi (d : ℕ) :
    unitCube d = Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
  ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem isConvexBody_unitCube (d : ℕ) : IsConvexBody (unitCube d) := by
  rw [unitCube_eq_pi]
  exact ⟨convex_pi fun _ _ => convex_Icc 0 1, isCompact_univ_pi fun _ => isCompact_Icc,
    ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩

theorem vectorSpan_unitCube (d : ℕ) : vectorSpan ℝ (unitCube d) = ⊤ := by
  rw [← direction_affineSpan, affineSpan_unitCube, AffineSubspace.direction_top]

theorem affineDim_unitCube (d : ℕ) : affineDim (unitCube d) = d := by
  rw [affineDim, vectorSpan_unitCube, finrank_top, Module.finrank_fin_fun]

theorem intrinsicInterior_eq_interior_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (htop : affineSpan ℝ K = ⊤) :
    intrinsicInterior ℝ K = interior K := by
  let e : affineSpan ℝ K ≃ₜ E :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, htop.symm ▸ Set.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have hpre : e '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, htop.symm ▸ Set.mem_univ x⟩, hx, rfl⟩
  have hint_im : e '' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) = interior K := by
    rw [e.image_interior, hpre]
  exact hint_im

theorem intrinsicInterior_unitCube (d : ℕ) :
    intrinsicInterior ℝ (unitCube d) = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [intrinsicInterior_eq_interior_of_top (affineSpan_unitCube d), unitCube_eq_pi,
    interior_pi_set Set.finite_univ]
  ext x
  simp [interior_Icc]

theorem isParallelotope_unitCube (d : ℕ) : IsParallelotope (unitCube d) := by
  rw [IsParallelotope, affineDim_unitCube]
  exact ⟨AffineMap.id ℝ _, Function.injective_id, by simp⟩

theorem cornerVec_mem_unitCube {d : ℕ} (v : Fin d → Bool) : cornerVec v ∈ unitCube d := by
  intro i; by_cases hv : v i <;> simp [cornerVec, hv]

theorem cornerVec_injective {d : ℕ} : Function.Injective (@cornerVec d) := by
  intro u v hEq
  ext i
  have hi := congrFun hEq i
  cases hu : u i <;> cases hv : v i <;> simp [cornerVec, hu, hv] at hi ⊢

theorem areAntipodal_unitCube_corners {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    AreAntipodal (unitCube d) (cornerVec u) (cornerVec v) := by
  have hex : ∃ i, u i ≠ v i := by
    by_contra hall; push Not at hall; exact huv (funext hall)
  obtain ⟨i, hi⟩ := hex
  cases hu : u i <;> cases hv : v i
  · exact absurd (hu.trans hv.symm) hi
  · refine ⟨cornerVec_mem_unitCube u, cornerVec_mem_unitCube v, LinearMap.proj i, ?_, ?_⟩
    · intro z hz
      simp only [LinearMap.proj_apply, cornerVec, hu, hv, Bool.false_eq_true, ↓reduceIte]
      exact hz i
    · simp [cornerVec, hu, hv]
  · refine ⟨cornerVec_mem_unitCube u, cornerVec_mem_unitCube v, -(LinearMap.proj i), ?_, ?_⟩
    · intro z hz
      simp only [LinearMap.neg_apply, LinearMap.proj_apply, cornerVec, hu, hv, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨by linarith [(hz i).2], by linarith [(hz i).1]⟩
    · simp [cornerVec, hu, hv]
  · exact absurd (hu.trans hv.symm) hi

/-- Exact illumination number of `[0, 1]^d` is `2^d` (including `d = 0`). -/
theorem illuminationNumber_unitCube (d : ℕ) : illuminationNumber (unitCube d) = 2 ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsing : unitCube 0 = {0} := by
      ext x; simp [unitCube, Subsingleton.elim x 0]
    rw [hsing, illuminationNumber]
    simp [intrinsicFrontier_singleton]
  · have hbody := isConvexBody_unitCube d
    have hdim : 1 ≤ affineDim (unitCube d) := by rw [affineDim_unitCube]; exact hd
    let light : (Fin d → Bool) → (Fin d → ℝ) := fun v i => if v i then -1 else 1
    have hupper : illuminationNumber (unitCube d) ≤ 2 ^ d := by
      have hcard : (Finset.univ.image light).card ≤ 2 ^ d := by
        calc (Finset.univ.image light).card
            ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
          _ = 2 ^ d := by simp
      refine le_trans (illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty hdim) ?_) hcard
      intro x hx
      have hxK : x ∈ unitCube d := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx).1
      let v : Fin d → Bool := fun i => decide (x i = 1)
      let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun i : Fin d => if x i = 1 then (1 : ℝ) else 1 - x i)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro i _
        by_cases h1 : x i = 1
        · simp [h1]
        · simp only [if_neg h1]
          exact sub_pos.mpr (lt_of_le_of_ne (hxK i).2 h1)
      refine ⟨light v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩),
        m / 2, half_pos hm_pos, ?_⟩
      rw [intrinsicInterior_unitCube]
      intro i
      have hm_le : m ≤ if x i = 1 then (1 : ℝ) else 1 - x i :=
        Finset.inf'_le _ (Finset.mem_univ i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, light, v, Set.mem_Ioo]
      by_cases h1 : x i = 1
      · simp only [h1, decide_true, ↓reduceIte] at hm_le ⊢
        constructor <;> linarith
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hm_le ⊢
        have hx0 := (hxK i).1
        constructor <;> linarith
    have hlower : 2 ^ d ≤ illuminationNumber (unitCube d) := by
      let A : Finset (Fin d → ℝ) := Finset.univ.image cornerVec
      have hAcard : A.card = 2 ^ d := by
        rw [Finset.card_image_of_injective _ cornerVec_injective]
        simp
      rw [← hAcard]
      refine card_le_illuminationNumber_of_pairwise_antipodal hbody hdim A ?_
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact areAntipodal_unitCube_corners (fun h => hxy (congrArg cornerVec h))
    exact le_antisymm hupper hlower

theorem illuminationNumber_of_isParallelotope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (h : IsParallelotope K) :
    illuminationNumber K = 2 ^ (affineDim K) := by
  rcases h with ⟨e, heinj, heim⟩
  rw [← heim, illuminationNumber_image_of_injOn e heinj.injOn,
    affineDim_image_of_injOn e heinj.injOn, affineDim_unitCube, illuminationNumber_unitCube]

end UnitCubeAndParallelotopes

end FewLevelIllumination
