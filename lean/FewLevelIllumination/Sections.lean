-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.OrthantBases
public import FewLevelIllumination.PrelimFirst
public import Mathlib.Tactic.Module

/-!
# Section 3.4: Three-Section Illumination and Three-Level Triangle-Free Polytopes

Proves:
- `theorem_1_12_proof` (`\label{thm:sections}`): Three-section illumination bound and
  parallelotope equality under universal orthant illumination on `B` and `M`,
- `proposition_3_6_proof` (`\label{prop:three-level-tf}`): Hadwiger's illumination conjecture
  with equality for three-level polytopes without triangular two-faces.
-/

@[expose] public section

namespace FewLevelIllumination

section SectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def levelAt (K : Set E) (φ : E →ᵃ[ℝ] ℝ) (a : ℝ) : Set E :=
  {x ∈ K | φ x = a}

private def reverseHeight (φ : E →ᵃ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (1 : ℝ) - φ

private lemma reverseHeight_apply (φ : E →ᵃ[ℝ] ℝ) (x : E) :
    reverseHeight φ x = 1 - φ x := by
  rfl

private lemma reverseHeight_range {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    reverseHeight φ '' K = Set.Icc (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : φ x ∈ Set.Icc (0 : ℝ) 1 := hφ ▸ Set.mem_image_of_mem φ hx
    rw [reverseHeight_apply]
    exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  · intro ht
    have h : 1 - t ∈ φ '' K := by
      rw [hφ]
      exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    obtain ⟨x, hx, he⟩ := h
    exact ⟨x, hx, by rw [reverseHeight_apply, he]; ring⟩

private lemma reverseHeight_zero (K : Set E) (φ : E →ᵃ[ℝ] ℝ) :
    levelAt K (reverseHeight φ) 0 = levelAt K φ 1 := by
  ext x
  simp only [levelAt, Set.mem_setOf_eq, reverseHeight_apply, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

private lemma reverseHeight_one (K : Set E) (φ : E →ᵃ[ℝ] ℝ) :
    levelAt K (reverseHeight φ) 1 = levelAt K φ 0 := by
  ext x
  simp only [levelAt, Set.mem_setOf_eq, reverseHeight_apply, sub_eq_self]

private lemma height_bounds {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) {x : E} (hx : x ∈ K) :
    0 ≤ φ x ∧ φ x ≤ 1 := by
  have h : φ x ∈ φ '' K := ⟨x, hx, rfl⟩
  rw [hφ] at h
  exact h

private lemma level_nonempty {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (levelAt K φ a).Nonempty := by
  rw [← hφ] at ha
  obtain ⟨x, hx, he⟩ := ha
  exact ⟨x, hx, he⟩

private lemma affine_shift (φ : E →ᵃ[ℝ] ℝ) (x v : E) :
    φ (x + v) = φ x + φ.linear v := by
  simpa [vadd_eq_add, add_comm] using φ.map_vadd x v

private lemma affine_linear_apply (φ : E →ᵃ[ℝ] ℝ) (x : E) :
    φ.linear x = φ x - φ 0 := by
  have h := affine_shift φ 0 x
  rw [zero_add] at h
  linarith

private lemma affine_segment (φ : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    φ (x + t • (y - x)) = φ x + t * (φ y - φ x) := by
  rw [affine_shift, map_smul, map_sub, smul_eq_mul,
    affine_linear_apply φ y, affine_linear_apply φ x]
  ring

private lemma affine_mix (φ : E →ᵃ[ℝ] ℝ) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    φ (a • x + b • y) = a * φ x + b * φ y := by
  have he : a • x + b • y = x + b • (y - x) := by
    rw [show a = 1 - b by linarith]
    module
  rw [he, affine_segment]
  rw [show a = 1 - b by linarith]
  ring

private lemma height_continuous (φ : E →ᵃ[ℝ] ℝ) : Continuous φ := by
  have he : (φ : E → ℝ) = fun x => φ 0 + φ.linear x := by
    funext x
    rw [affine_linear_apply]
    ring
  rw [he]
  exact continuous_const.add φ.linear.continuous_of_finiteDimensional

private lemma level_body {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsConvexBody (levelAt K φ a) := by
  refine ⟨?_, ?_, level_nonempty hφ ha⟩
  · intro x hx y hy u v hu hv huv
    refine ⟨hK.1 hx.1 hy.1 hu hv huv, ?_⟩
    rw [affine_mix φ x y huv, hx.2, hy.2, ← add_mul, huv, one_mul]
  · change IsCompact (K ∩ {x | φ x = a})
    exact hK.2.1.inter_right (isClosed_eq (height_continuous φ) continuous_const)

private lemma zero_exposed {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    IsExposedFace K (levelAt K φ 0) := by
  exact ⟨fun _ hx => hx.1, level_nonempty hφ ⟨le_rfl, zero_le_one⟩,
    φ, fun _ hx => (height_bounds hφ hx).1, rfl⟩

private lemma one_exposed {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    IsExposedFace K (levelAt K φ 1) := by
  rw [← reverseHeight_zero]
  exact zero_exposed (reverseHeight_range hφ)

private lemma zero_frontier {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    levelAt K φ 0 ⊆ intrinsicFrontier ℝ K := by
  obtain ⟨y, hy, hey⟩ := level_nonempty hφ (a := 1) ⟨zero_le_one, le_rfl⟩
  intro x hx
  have hant : AreAntipodal K x y := by
    refine ⟨hx.1, hy, φ.linear, ?_, ?_⟩
    · intro z hz
      have hb := height_bounds hφ hz
      rw [affine_linear_apply, affine_linear_apply, affine_linear_apply, hx.2, hey]
      constructor <;> linarith
    · rw [affine_linear_apply, affine_linear_apply, hx.2, hey]
      linarith
  exact (mem_intrinsicFrontier_of_areAntipodal hK.isClosed hant).1

private lemma one_frontier {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    levelAt K φ 1 ⊆ intrinsicFrontier ℝ K := by
  rw [← reverseHeight_zero]
  exact zero_frontier hK (reverseHeight_range hφ)

private lemma horizontal_lt {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    vectorSpan ℝ K ⊓ LinearMap.ker φ.linear < vectorSpan ℝ K := by
  obtain ⟨x, hx, hex⟩ := level_nonempty hφ (a := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy, hey⟩ := level_nonempty hφ (a := 1) ⟨zero_le_one, le_rfl⟩
  apply lt_of_le_of_ne inf_le_left
  intro he
  have hv : y - x ∈ vectorSpan ℝ K :=
    sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hy) (subset_affineSpan ℝ K hx)
  have hw : y - x ∈ vectorSpan ℝ K ⊓ LinearMap.ker φ.linear := he.symm ▸ hv
  have hz : φ.linear (y - x) = 0 := hw.2
  rw [map_sub, affine_linear_apply, affine_linear_apply, hex, hey] at hz
  norm_num at hz

private lemma level_span_le (K : Set E) (φ : E →ᵃ[ℝ] ℝ) (a : ℝ) :
    vectorSpan ℝ (levelAt K φ a) ≤ vectorSpan ℝ K ⊓ LinearMap.ker φ.linear := by
  apply le_inf
  · exact vectorSpan_mono ℝ (show levelAt K φ a ⊆ K from fun _ hx => hx.1)
  · intro v hv
    exact affineMap_linear_eq_zero_of_const_on
      (F := levelAt K φ a) (φ := φ) (c := a) (fun _ hx => hx.2) v hv

private lemma level_dim_lt {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) (a : ℝ) :
    affineDim (levelAt K φ a) < affineDim K := by
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_lt (level_span_le K φ a) (horizontal_lt hφ))

private lemma level_span_eq {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) {a : ℝ}
    (hd : affineDim (levelAt K φ a) + 1 = affineDim K) :
    vectorSpan ℝ (levelAt K φ a) = vectorSpan ℝ K ⊓ LinearMap.ker φ.linear := by
  apply Submodule.eq_of_le_of_finrank_le (level_span_le K φ a)
  have ht := Submodule.finrank_lt_finrank_of_lt (horizontal_lt hφ)
  unfold affineDim at hd
  omega

private lemma zero_facet {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    (hd : affineDim (levelAt K φ 0) + 1 = affineDim K) :
    IsFacet K (levelAt K φ 0) := by
  obtain ⟨hs, hn, he⟩ := zero_exposed hφ
  refine ⟨hs, hn, ?_, he, hd⟩
  intro h
  rw [h] at hd
  omega

private lemma minFace_zero {K : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    minFace K φ = levelAt K φ 0 := by
  obtain ⟨z, hz, he⟩ := level_nonempty hφ (a := 0) ⟨le_rfl, zero_le_one⟩
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, le_antisymm ((hx.2 z hz).trans_eq he) (height_bounds hφ hx.1).1⟩
  · intro hx
    exact ⟨hx.1, fun y hy => hx.2 ▸ (height_bounds hφ hy).1⟩

private lemma relint_mem {K : Set E} {x : E} (hx : x ∈ intrinsicInterior ℝ K) :
    x ∈ K := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' : z ∈ (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) :=
    interior_subset hz
  exact hz'

private lemma light_in_span {K : Set E} {x v : E} (hx : x ∈ K)
    (hv : IlluminatesBy K v x) : v ∈ vectorSpan ℝ K := by
  obtain ⟨s, hs, h⟩ := hv
  have hw := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ K (relint_mem h)) (subset_affineSpan ℝ K hx)
  rw [add_sub_cancel_left] at hw
  have hh := (vectorSpan ℝ K).smul_mem s⁻¹ hw
  rwa [inv_smul_smul₀ hs.ne'] at hh

private lemma light_at_relint {K : Set E} {x v : E}
    (hx : x ∈ intrinsicInterior ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    IlluminatesBy K v x := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hx hv
  refine ⟨δ / 2, by positivity, h _ ?_⟩
  rw [abs_of_pos (by positivity : 0 < δ / 2)]
  linarith

private lemma cover_all_of_boundary {K : Set E} (hK : IsConvexBody K)
    (hd : 1 ≤ affineDim K) {V : Set E} (hV : Illuminates K V) :
    IlluminatesSet K V K := by
  obtain ⟨y, hy⟩ := hK.intrinsicFrontier_nonempty hd
  obtain ⟨v, hv, hvy⟩ := hV y hy
  rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hy
  intro x hx
  by_cases hi : x ∈ intrinsicInterior ℝ K
  · exact ⟨v, hv, light_at_relint hi (light_in_span hy.1 hvy)⟩
  · apply hV
    rw [intrinsicFrontier_eq_sdiff hK.isClosed]
    exact ⟨hx, hi⟩

private def AmbientCover (K A : Set E) (n : ℕ) : Prop :=
  ∃ V : Finset E, V.card ≤ n ∧ IlluminatesSet K (V : Set E) A

private lemma tilt_cover {K A S : Set E} (hK : IsConvexBody K)
    (hA : IsExposedFace K A) (hAf : A ⊆ intrinsicFrontier ℝ K)
    (hS : S ⊆ K) (hc : IsCompact (S ∩ intrinsicFrontier ℝ K))
    {V : Finset E} {n : ℕ} (hn : V.card ≤ n)
    (hdimA : 1 ≤ affineDim A)
    (hVA : Illuminates A (V : Set E))
    (hVS : IlluminatesSet K (V : Set E) (S ∩ intrinsicFrontier ℝ K)) :
    AmbientCover K (A ∪ S) n := by
  obtain ⟨W, hw, ha, hs⟩ := lemma_2_2 hK hA hAf hc Set.inter_subset_right
    (Or.inl ⟨hdimA, hVA⟩) hVS
  refine ⟨W, hw.trans hn, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact ha x hx
  by_cases hi : x ∈ intrinsicInterior ℝ K
  · obtain ⟨a, hax⟩ := hA.2.1
    obtain ⟨v, hv, hvx⟩ := ha a hax
    exact ⟨v, hv, light_at_relint hi (light_in_span (hA.1 hax) hvx)⟩
  · apply hs
    refine ⟨hx, ?_⟩
    rw [intrinsicFrontier_eq_sdiff hK.isClosed]
    exact ⟨hS hx, hi⟩

private lemma tilt_end {K A : Set E} (hK : IsConvexBody K)
    (hA : IsExposedFace K A) (hAf : A ⊆ intrinsicFrontier ℝ K)
    {V : Finset E}
    (hV : (1 ≤ affineDim A ∧ Illuminates A (V : Set E)) ∨ (affineDim A = 0 ∧ (0 : E) ∈ V)) :
    AmbientCover K A V.card := by
  obtain ⟨W, hw, ha, _⟩ := lemma_2_2 hK hA hAf
    (S := ∅) isCompact_empty (Set.empty_subset _) hV
    (by intro x hx; exact False.elim hx)
  exact ⟨W, hw, ha⟩

private lemma add_covers {K A B : Set E} (hK : IsConvexBody K)
    (hd : 1 ≤ affineDim K) (hh : K = convexHull ℝ (A ∪ B))
    {n m : ℕ} (ha : AmbientCover K A n) (hb : AmbientCover K B m) :
    illuminationNumber K ≤ n + m := by
  classical
  obtain ⟨V, hv, hva⟩ := ha
  obtain ⟨W, hw, hwb⟩ := hb
  have hcov : Illuminates K ((↑(V ∪ W : Finset E)) : Set E) := by
    apply illuminates_of_convexHull hK.isClosed hh
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨v, hmem, hl⟩ := hva x hx
      exact ⟨v, Finset.mem_union.mpr (Or.inl hmem), hl⟩
    · obtain ⟨v, hmem, hl⟩ := hwb x hx
      exact ⟨v, Finset.mem_union.mpr (Or.inr hmem), hl⟩
  exact (illuminationNumber_le_of_illuminates (hK.intrinsicFrontier_nonempty hd) hcov).trans
    ((Finset.card_union_le V W).trans (Nat.add_le_add hv hw))

private lemma cube_hull_corners (d : ℕ) :
    unitCube d = convexHull ℝ (Set.range (@cornerVec d)) := by
  classical
  have hi : ∀ s : Finset (Fin d), ∀ x ∈ unitCube d,
      (∀ i, i ∉ s → x i = 0 ∨ x i = 1) →
      x ∈ convexHull ℝ (Set.range (@cornerVec d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx h
      apply subset_convexHull ℝ _
      let v : Fin d → Bool := fun i => decide (x i = 1)
      refine ⟨v, ?_⟩
      funext i
      rcases h i (by simp) with he | he <;> simp [cornerVec, v, he]
    | @insert i s his ih =>
      intro x hx h
      let y : Fin d → ℝ := fun j => if j = i then 0 else x j
      let z : Fin d → ℝ := fun j => if j = i then 1 else x j
      have hy : y ∈ unitCube d := by
        intro j
        by_cases hj : j = i
        · simp [y, hj]
        · simpa [y, hj] using hx j
      have hz : z ∈ unitCube d := by
        intro j
        by_cases hj : j = i
        · simp [z, hj]
        · simpa [z, hj] using hx j
      have hy' := ih y hy (by
        intro j hj
        by_cases he : j = i
        · simp [y, he]
        · simpa [y, he] using h j (by simp [he, hj]))
      have hz' := ih z hz (by
        intro j hj
        by_cases he : j = i
        · simp [z, he]
        · simpa [z, he] using h j (by simp [he, hj]))
      have hm := (convex_convexHull ℝ (Set.range (@cornerVec d))) hy' hz'
        (sub_nonneg.mpr (hx i).2) (hx i).1 (sub_add_cancel 1 (x i))
      have he : (1 - x i) • y + x i • z = x := by
        funext j
        by_cases hj : j = i
        · simp [y, z, hj]
        · simp [y, z, hj]
          ring
      rwa [he] at hm
  apply Set.Subset.antisymm
  · intro x hx
    exact hi Finset.univ x hx (by simp)
  · apply convexHull_min _ (isConvexBody_unitCube d).1
    rintro _ ⟨v, rfl⟩
    exact cornerVec_mem_unitCube v

private lemma parallelotope_generators {A : Set E} (hA : IsParallelotope A) :
    ∃ X : Finset E, X.card ≤ 2 ^ affineDim A ∧ A = convexHull ℝ (X : Set E) := by
  classical
  obtain ⟨e, _, he⟩ := hA
  let X := (Finset.univ : Finset (Fin (affineDim A) → Bool)).image
    (fun v => e (cornerVec v))
  refine ⟨X, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Fintype.card_fun])
  · have hx : (X : Set E) = e '' Set.range (@cornerVec (affineDim A)) := by
      ext x
      simp [X]
    rw [hx, ← AffineMap.image_convexHull, ← cube_hull_corners, he]

private lemma save_one {K A : Set E} (hK : IsConvexBody K)
    (hA : IsParallelotope A) (hf : A ⊆ intrinsicFrontier ℝ K)
    {x y : E} (hx : IsVertex A x) (hy : IsVertex A y) (hne : x ≠ y)
    (hn : ¬ AreAntipodal K x y) :
    ∃ X : Finset E, A = convexHull ℝ (X : Set E) ∧
      ∃ m < 2 ^ affineDim A, AmbientCover K (X : Set E) m := by
  classical
  obtain ⟨X, hcard, he⟩ := parallelotope_generators hA
  have hx' : x ∈ X := by
    apply extremePoints_convexHull_subset (S := (X : Set E))
    rwa [← he]
  have hy' : y ∈ X := by
    apply extremePoints_convexHull_subset (S := (X : Set E))
    rwa [← he]
  obtain ⟨_, v, hvx, hvy⟩ :=
    (areCompatible_iff_not_areAntipodal hK (hf hx.1) (hf hy.1)).mpr ⟨hne, hn⟩
  obtain ⟨z, hz⟩ := hK.intrinsicInterior_nonempty
  let f : E → E := fun w => if w = x then v else z - w
  let V := (X.erase y).image f
  have hv : v ∈ V := by
    apply Finset.mem_image.mpr
    exact ⟨x, Finset.mem_erase.mpr ⟨hne, hx'⟩, by simp [f]⟩
  refine ⟨X, he, V.card, ?_, V, le_rfl, ?_⟩
  · have hle : V.card ≤ (X.erase y).card := Finset.card_image_le
    have he' := Finset.card_erase_of_mem hy'
    have hp : 0 < X.card := Finset.card_pos.mpr ⟨y, hy'⟩
    omega
  · intro w hw
    by_cases hwy : w = y
    · subst w
      exact ⟨v, hv, hvy⟩
    by_cases hwx : w = x
    · subst w
      exact ⟨v, hv, hvx⟩
    refine ⟨f w, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwy, hw⟩, rfl⟩, ?_⟩
    simpa [f, hwx] using (illuminatesBy_of_mem_intrinsicInterior (x := w) hz)

private lemma replace_generators {K A B X : Set E}
    (hh : K = convexHull ℝ (A ∪ B)) (he : B = convexHull ℝ X) :
    K = convexHull ℝ (A ∪ X) := by
  rw [hh, he]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    apply Set.union_subset
    · exact Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)
    · exact convexHull_mono Set.subset_union_right
  · exact convexHull_mono
      (Set.union_subset_union (Set.Subset.refl _) (subset_convexHull ℝ _))

private def EndBound (A : Set E) : Prop :=
  illuminationNumber A ≤ 2 ^ affineDim A ∧
    (illuminationNumber A = 2 ^ affineDim A → IsParallelotope A)

private lemma bound_with_end {K A B : Set E} {p : ℕ} (hp : 1 ≤ p)
    (hK : IsConvexBody K) (hd : affineDim K = p + 1)
    (hh : K = convexHull ℝ (A ∪ B))
    (hcover : AmbientCover K A (2 ^ p))
    (hB : IsConvexBody B) (he : IsExposedFace K B)
    (hf : B ⊆ intrinsicFrontier ℝ K) (hbd : affineDim B ≤ p)
    (hb : 1 ≤ affineDim B → EndBound B) :
    illuminationNumber K ≤ 2 ^ (p + 1) ∧
      (illuminationNumber K = 2 ^ (p + 1) →
        affineDim B = p ∧ IsParallelotope B ∧
        ∀ x y, IsVertex B x → IsVertex B y → x ≠ y → AreAntipodal K x y) := by
  classical
  have hd' : 1 ≤ affineDim K := by omega
  have hpow : (2 : ℕ) ^ (p + 1) = 2 ^ p + 2 ^ p := by
    rw [pow_succ, Nat.mul_two]
  by_cases hz : affineDim B = 0
  · have hcov : AmbientCover K B ({(0 : E)} : Finset E).card :=
      tilt_end hK he hf (Or.inr ⟨hz, Finset.mem_singleton_self 0⟩)
    have hle := add_covers hK hd' hh hcover hcov
    rw [Finset.card_singleton] at hle
    have hgt : 1 < (2 : ℕ) ^ p := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hp
      rw [pow_one] at h
      omega
    rw [hpow]
    exact ⟨by omega, fun h => by omega⟩
  have hpos : 1 ≤ affineDim B := by omega
  obtain ⟨hbound, hpar⟩ := hb hpos
  obtain ⟨V, hv, hV⟩ := exists_finset_illuminates_of_illuminationNumber hB hpos
  have hle := add_covers hK hd' hh hcover (tilt_end hK he hf (Or.inl ⟨hpos, hV⟩))
  rw [hv] at hle
  have hpowle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbd
  refine ⟨by omega, ?_⟩
  intro heq
  have heqB : illuminationNumber B = 2 ^ affineDim B := by omega
  have hdB : affineDim B = p := by
    by_contra hne
    have hlt : affineDim B < p := by omega
    have ht := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hlt
    omega
  have hparB := hpar heqB
  refine ⟨hdB, hparB, ?_⟩
  intro x y hx hy hxy
  by_contra hn
  obtain ⟨X, hX, m, hm, hcov⟩ := save_one hK hparB hf hx hy hxy hn
  have hs := add_covers hK hd' (replace_generators hh hX) hcover hcov
  rw [hdB] at hm
  omega

private lemma three_part_bound {K S : Set E} {p : ℕ} (hp : 1 ≤ p)
    (hK : IsConvexBody K) (hd : affineDim K = p + 1)
    (φ : E →ᵃ[ℝ] ℝ) (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    (hBdim : affineDim (levelAt K φ 0) = p)
    (hh : K = convexHull ℝ (levelAt K φ 0 ∪ S ∪ levelAt K φ 1))
    (hB : 1 ≤ affineDim (levelAt K φ 0) → EndBound (levelAt K φ 0))
    (hC : 1 ≤ affineDim (levelAt K φ 1) → EndBound (levelAt K φ 1))
    (hleft : AmbientCover K (levelAt K φ 0 ∪ S) (2 ^ p))
    (hright : affineDim (levelAt K φ 1) = p → IsParallelotope (levelAt K φ 1) →
      AmbientCover K (levelAt K φ 1 ∪ S) (2 ^ p)) :
    illuminationNumber K ≤ 2 ^ (p + 1) ∧
      (illuminationNumber K = 2 ^ (p + 1) ↔ IsParallelotope K) := by
  have hcd := level_dim_lt hφ 1
  obtain ⟨hle, heq⟩ := bound_with_end hp hK hd hh hleft
    (level_body hK hφ ⟨zero_le_one, le_rfl⟩) (one_exposed hφ)
    (one_frontier hK hφ) (by omega) hC
  refine ⟨hle, ?_, ?_⟩
  · intro hi
    obtain ⟨hc, hcp, hca⟩ := heq hi
    have hhr : K = convexHull ℝ (levelAt K φ 1 ∪ S ∪ levelAt K φ 0) := by
      rw [show levelAt K φ 1 ∪ S ∪ levelAt K φ 0 =
        levelAt K φ 0 ∪ S ∪ levelAt K φ 1 by
          ext x
          simp only [Set.mem_union]
          tauto]
      exact hh
    obtain ⟨_, hbp, hba⟩ := (bound_with_end hp hK hd hhr (hright hc hcp)
      (level_body hK hφ ⟨le_rfl, zero_le_one⟩) (zero_exposed hφ)
      (zero_frontier hK hφ) hBdim.le hB).2 hi
    exact lemma_2_4 hK (by omega) φ hφ
      (show affineDim (levelAt K φ 0) + 1 = affineDim K by omega)
      (show affineDim (levelAt K φ 1) + 1 = affineDim K by omega)
      hbp hcp hba hca
  · intro h
    rw [illuminationNumber_of_isParallelotope h, hd]

end SectionHelpers

section CompactSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma weighted_point {A : Set E} (hA : Convex ℝ A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ z ∈ A, (u + v) • z = u • x + v • y := by
  by_cases h : u + v = 0
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    exact ⟨x, hx, by simp [hu', hv']⟩
  have hp : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
  refine ⟨(u / (u + v)) • x + (v / (u + v)) • y,
    hA hx hy (div_nonneg hu hp.le) (div_nonneg hv hp.le) ?_, ?_⟩
  · rw [← add_div, div_self h]
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]

private lemma compact_hull_union {A B : Set E} (hA : IsConvexBody A)
    (hB : IsConvexBody B) :
    IsConvexBody (convexHull ℝ (A ∪ B)) := by
  let f : ℝ × E × E → E := fun q => q.1 • q.2.1 + (1 - q.1) • q.2.2
  let T := Set.Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B)
  have hconv : Convex ℝ (f '' T) := by
    rintro _ ⟨⟨s, x, y⟩, ⟨hs, hx, hy⟩, rfl⟩ _ ⟨⟨t, z, w⟩, ⟨ht, hz, hw⟩, rfl⟩
      a b ha hb hab
    obtain ⟨u, hu, heu⟩ := weighted_point hA.1 hx hz
      (mul_nonneg ha hs.1) (mul_nonneg hb ht.1)
    obtain ⟨v, hv, hev⟩ := weighted_point hB.1 hy hw
      (mul_nonneg ha (sub_nonneg.mpr hs.2)) (mul_nonneg hb (sub_nonneg.mpr ht.2))
    have h₀ : 0 ≤ a * s + b * t := add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1)
    have h₁ : a * s + b * t ≤ 1 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hs.2),
        mul_nonneg hb (sub_nonneg.mpr ht.2)]
    refine ⟨⟨a * s + b * t, u, v⟩, ⟨⟨h₀, h₁⟩, hu, hv⟩, ?_⟩
    change (a * s + b * t) • u + (1 - (a * s + b * t)) • v =
      a • (s • x + (1 - s) • y) + b • (t • z + (1 - t) • w)
    rw [show 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) by
      nlinarith, heu, hev]
    module
  have he : convexHull ℝ (A ∪ B) = f '' T := by
    apply Set.Subset.antisymm
    · apply convexHull_min _ hconv
      intro x hx
      rcases hx with hx | hx
      · obtain ⟨y, hy⟩ := hB.2.2
        exact ⟨⟨1, x, y⟩, ⟨⟨zero_le_one, le_rfl⟩, hx, hy⟩, by simp [f]⟩
      · obtain ⟨y, hy⟩ := hA.2.2
        exact ⟨⟨0, y, x⟩, ⟨⟨le_rfl, zero_le_one⟩, hy, hx⟩, by simp [f]⟩
    · rintro _ ⟨⟨t, x, y⟩, ⟨ht, hx, hy⟩, rfl⟩
      exact (convex_convexHull ℝ (A ∪ B))
        (subset_convexHull ℝ _ (Or.inl hx)) (subset_convexHull ℝ _ (Or.inr hy))
        ht.1 (sub_nonneg.mpr ht.2) (by ring)
  refine ⟨convex_convexHull ℝ _, ?_, ?_⟩
  · rw [he]
    have hc : Continuous f :=
      (continuous_fst.smul continuous_snd.fst).add
        ((continuous_const.sub continuous_fst).smul continuous_snd.snd)
    exact (isCompact_Icc.prod (hA.2.1.prod hB.2.1)).image hc
  · obtain ⟨x, hx⟩ := hA.2.2
    exact ⟨x, subset_convexHull ℝ _ (Or.inl hx)⟩

open Set in
private lemma hull_of_three_sections {K A M C : Set E} (hK : IsConvexBody K)
    (hA : IsConvexBody A) (hM : IsConvexBody M) (hC : IsConvexBody C)
    (hs : A ∪ M ∪ C ⊆ K) (he : Set.extremePoints ℝ K ⊆ A ∪ M ∪ C) :
    K = convexHull ℝ (A ∪ M ∪ C) := by
  have hc : IsCompact (convexHull ℝ (A ∪ M ∪ C)) := by
    have hh : convexHull ℝ (A ∪ M ∪ C) =
        convexHull ℝ (convexHull ℝ (A ∪ M) ∪ C) := by
      apply Set.Subset.antisymm
      · exact convexHull_mono
          (Set.union_subset_union (subset_convexHull ℝ _) (Set.Subset.refl _))
      · apply convexHull_min _ (convex_convexHull ℝ _)
        exact Set.union_subset (convexHull_mono Set.subset_union_left)
          (Set.Subset.trans Set.subset_union_right (subset_convexHull ℝ _))
    rw [hh]
    exact (compact_hull_union (compact_hull_union hA hM) hC).2.1
  apply Set.Subset.antisymm
  · have hh := closure_convexHull_extremePoints hK.2.1 hK.1
    have hsub : closure (convexHull ℝ (Set.extremePoints ℝ K)) ⊆
        convexHull ℝ (A ∪ M ∪ C) :=
      closure_minimal (convexHull_mono he) hc.isClosed
    rwa [hh] at hsub
  · exact convexHull_min hs hK.1

private lemma interior_level_point {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∃ z ∈ intrinsicInterior ℝ K, φ z = h := by
  obtain ⟨z, hz⟩ := hK.intrinsicInterior_nonempty
  have hstep : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t ≤ 1 →
      x + t • (z - x) ∈ intrinsicInterior ℝ K := by
    intro x hx t ht ht'
    apply illuminatesBy_mono hK.1 hx (s := 1) one_pos _ ht ht'
    simpa using hz
  rcases lt_trichotomy (φ z) h with hlt | he | hgt
  · obtain ⟨x, hx, hex⟩ := level_nonempty hφ (a := 1) ⟨zero_le_one, le_rfl⟩
    have hd : 0 < 1 - φ z := by linarith
    let t := (1 - h) / (1 - φ z)
    refine ⟨x + t • (z - x), hstep x hx t (div_pos (by linarith) hd)
      ((div_le_one hd).mpr (by linarith)), ?_⟩
    rw [affine_segment, hex]
    dsimp [t]
    field_simp
    ring
  · exact ⟨z, hz, he⟩
  · obtain ⟨x, hx, hex⟩ := level_nonempty hφ (a := 0) ⟨le_rfl, zero_le_one⟩
    have hd : 0 < φ z := by linarith
    let t := h / φ z
    refine ⟨x + t • (z - x), hstep x hx t (div_pos hh0 hd)
      ((div_le_one hd).mpr hgt.le), ?_⟩
    rw [affine_segment, hex, zero_add, sub_zero]
    exact div_mul_cancel₀ _ hd.ne'

private lemma middle_span {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    vectorSpan ℝ (levelAt K φ h) = vectorSpan ℝ K ⊓ LinearMap.ker φ.linear := by
  obtain ⟨z, hz, he⟩ := interior_level_point hK hφ hh0 hh1
  apply le_antisymm (level_span_le K φ h)
  intro v hv
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv.1
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htz : z + t • v ∈ intrinsicInterior ℝ K := by
    apply hstep
    rw [abs_of_pos ht]
    dsimp [t]
    linarith
  have hz' : z ∈ levelAt K φ h := ⟨relint_mem hz, he⟩
  have hw : z + t • v ∈ levelAt K φ h := by
    refine ⟨relint_mem htz, ?_⟩
    have hzero : φ.linear v = 0 := hv.2
    rw [affine_shift, map_smul, hzero, smul_zero, add_zero, he]
  have hs := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ _ hw) (subset_affineSpan ℝ _ hz')
  rw [add_sub_cancel_left] at hs
  have hh := (vectorSpan ℝ (levelAt K φ h)).smul_mem t⁻¹ hs
  rwa [inv_smul_smul₀ ht.ne'] at hh

private lemma middle_relint {K : Set E} (hK : IsConvexBody K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    intrinsicInterior ℝ (levelAt K φ h) ⊆ intrinsicInterior ℝ K := by
  obtain ⟨y, hy, hey⟩ := interior_level_point hK hφ hh0 hh1
  have hy' : y ∈ levelAt K φ h := ⟨relint_mem hy, hey⟩
  intro z hz
  have hv := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ _ (relint_mem hz)) (subset_affineSpan ℝ _ hy')
  obtain ⟨δ, hδ, hs⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let x := z + t • (z - y)
  have hx : x ∈ levelAt K φ h := by
    apply relint_mem
    apply hs
    rw [abs_of_pos ht]
    dsimp [t]
    linarith
  have hden : 0 < 1 + t := by linarith
  have hm : x + (t / (1 + t)) • (y - x) ∈ intrinsicInterior ℝ K := by
    apply illuminatesBy_mono hK.1 hx.1 (s := 1) one_pos _ (div_pos ht hden)
      ((div_le_one hden).mpr (by linarith))
    simpa using hy
  have he : y - x = (1 + t) • (y - z) := by
    dsimp [x]
    module
  rw [he, smul_smul, div_mul_cancel₀ _ hden.ne'] at hm
  have hid : x + t • (y - z) = z := by
    dsimp [x]
    module
  rwa [hid] at hm

end CompactSections

section OrthantTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private def OrthogonalCoverData (K : Set E) (W : Submodule ℝ E) (p : ℕ) : Prop :=
  ∃ A : Module.Basis (Fin p) ℝ (Module.Dual ℝ W),
    ∀ f : (Fin p → Bool) → W,
      (∀ s i, if s i then 0 < A i (f s) else A i (f s) < 0) →
      Illuminates K (Set.range (fun s => (f s : E)))

private lemma orthogonalCoverData_iff {K : Set E} {W : Submodule ℝ E} {p : ℕ}
    (hw : vectorSpan ℝ K = W) (hd : affineDim K = p) :
    HasUniversalOrthantIllum K ↔ OrthogonalCoverData K W p := by
  subst W
  subst p
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro f hf
    apply hA
    intro s
    exact ⟨(f s).property, hf s⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro f hf
    choose hv hs using hf
    exact hA (fun s => ⟨f s, hv s⟩) hs

private noncomputable def pullDual {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (e : U ≃ₗ[ℝ] V) :
    Module.Dual ℝ V ≃ₗ[ℝ] Module.Dual ℝ U where
  toFun l := l.comp e.toLinearMap
  invFun l := l.comp e.symm.toLinearMap
  left_inv l := LinearMap.ext fun x => congrArg l (e.apply_symm_apply x)
  right_inv l := LinearMap.ext fun x => congrArg l (e.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma transport_orthogonal {K : Set E} {L : Set F}
    {W : Submodule ℝ E} {U : Submodule ℝ F} {p : ℕ}
    (e : U ≃ₗ[ℝ] W) (hK : OrthogonalCoverData K W p)
    (ht : ∀ f : (Fin p → Bool) → U,
      Illuminates K (Set.range fun s => (e (f s) : E)) →
      Illuminates L (Set.range fun s => (f s : F))) :
    OrthogonalCoverData L U p := by
  obtain ⟨A, hA⟩ := hK
  refine ⟨A.map (pullDual e), ?_⟩
  intro f hf
  apply ht
  apply hA
  intro s i
  have h := hf s i
  rw [Module.Basis.map_apply] at h
  exact h

private lemma orthogonal_image_iff {K : Set E} (e : E →ᵃ[ℝ] F)
    (hi : Set.InjOn e (affineSpan ℝ K)) :
    HasUniversalOrthantIllum (e '' K) ↔ HasUniversalOrthantIllum K := by
  let a := linearEquivVectorSpanOfInjOn e hi
  have ha : ∀ v : vectorSpan ℝ K, (a v : F) = e.linear (v : E) := fun _ => rfl
  rw [orthogonalCoverData_iff (K := e '' K) rfl (affineDim_image_of_injOn e hi),
    orthogonalCoverData_iff (K := K) rfl rfl]
  constructor
  · intro h
    apply transport_orthogonal a h
    intro f hf x hx
    have hx' : e x ∈ intrinsicFrontier ℝ (e '' K) := by
      rw [intrinsicFrontier_image_of_injOn e hi]
      exact ⟨x, hx, rfl⟩
    obtain ⟨w, ⟨s, rfl⟩, hw⟩ := hf (e x) hx'
    have hxs : x ∈ affineSpan ℝ K := by
      obtain ⟨z, _, rfl⟩ := hx
      exact z.property
    obtain ⟨v, hv, hev, hl⟩ := illuminatesBy_image_of_injOn_backward e hi hxs hw
    have heq : (⟨v, hv⟩ : vectorSpan ℝ K) = f s := by
      apply a.injective
      apply Subtype.ext
      rw [ha]
      exact hev
    refine ⟨(f s : E), ⟨s, rfl⟩, ?_⟩
    rwa [← heq]
  · intro h
    apply transport_orthogonal a.symm h
    intro f hf y hy
    rw [intrinsicFrontier_image_of_injOn e hi] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨v, ⟨s, rfl⟩, hv⟩ := hf x hx
    refine ⟨(f s : F), ⟨s, rfl⟩, ?_⟩
    have ht := illuminatesBy_image_of_injOn_forward e hi hv
    rw [← ha, a.apply_symm_apply] at ht
    exact ht

private lemma simultaneous_orthogonal {A M : Set E} {W : Submodule ℝ E}
    {p : ℕ} (hp : 1 ≤ p) (hw : Module.finrank ℝ W = p)
    (hA : OrthogonalCoverData A W p) (hM : OrthogonalCoverData M W p) :
    ∃ V : Finset E, V.card ≤ 2 ^ p ∧ Illuminates A (V : Set E) ∧
      Illuminates M (V : Set E) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hM
  let e : (Fin p → ℝ) ≃ₗ[ℝ] W :=
    (Module.finBasisOfFinrankEq ℝ W hw).equivFun.symm
  obtain ⟨σ, hσ, _⟩ := (theorem_1_10_proof hp).1
    (a.map (pullDual e)) (b.map (pullDual e))
  choose f hf using hσ
  let g : (Fin p → Bool) → W := fun s => e (f s)
  have hga : Illuminates A (Set.range fun s => (g s : E)) := by
    apply ha
    intro s i
    have h := (hf s).1 i
    rw [Module.Basis.map_apply] at h
    exact h
  have hgb : Illuminates M (Set.range fun s => (g (σ.symm s) : E)) := by
    apply hb
    intro s i
    have h := (hf (σ.symm s)).2 i
    rw [σ.apply_symm_apply, Module.Basis.map_apply] at h
    exact h
  let V := Finset.univ.image (fun s => (g s : E))
  refine ⟨V, Finset.card_image_le.trans (by simp [Fintype.card_fun]), ?_, ?_⟩
  · intro x hx
    obtain ⟨v, ⟨s, rfl⟩, hv⟩ := hga x hx
    exact ⟨_, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, hv⟩
  · intro x hx
    obtain ⟨v, ⟨s, rfl⟩, hv⟩ := hgb x hx
    exact ⟨_, Finset.mem_image.mpr ⟨σ.symm s, Finset.mem_univ _, rfl⟩, hv⟩

private lemma section_coordinates {A : Set E} {p : ℕ} (hd : affineDim A = p) :
    ∃ e : E →ᵃ[ℝ] (Fin p → ℝ), Set.InjOn e (affineSpan ℝ A) := by
  let W := vectorSpan ℝ A
  let b : W ≃ₗ[ℝ] (Fin p → ℝ) := (Module.finBasisOfFinrankEq ℝ W hd).equivFun
  obtain ⟨U, hU⟩ := exists_isCompl W
  have hsplit : ∀ x : E, ∃ w : W, x - (w : E) ∈ U := by
    intro x
    have hx : x ∈ W ⊔ U := by simp [hU.sup_eq_top]
    obtain ⟨w, hw, u, hu, he⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨w, hw⟩, ?_⟩
    change x - w ∈ U
    rwa [← he, add_sub_cancel_left]
  choose g hg using hsplit
  have huniq (x : E) (w : W) (hw : x - (w : E) ∈ U) : g x = w := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hu : (g x : E) - (w : E) ∈ U := by
      rw [show (g x : E) - (w : E) = (x - (w : E)) - (x - (g x : E)) by
        module]
      exact U.sub_mem hw (hg x)
    have hv : (g x : E) - (w : E) ∈ W ⊓ U :=
      ⟨W.sub_mem (g x).property w.property, hu⟩
    rwa [hU.inf_eq_bot, Submodule.mem_bot] at hv
  let r : E →ₗ[ℝ] W :=
    { toFun := g
      map_add' := by
        intro x y
        apply huniq
        change x + y - ((g x : E) + (g y : E)) ∈ U
        rw [add_sub_add_comm]
        exact U.add_mem (hg x) (hg y)
      map_smul' := by
        intro t x
        apply huniq
        change t • x - t • (g x : E) ∈ U
        rw [← smul_sub]
        exact U.smul_mem t (hg x) }
  let e := (b.toLinearMap.comp r).toAffineMap
  refine ⟨e, ?_⟩
  intro x hx y hy he
  have he' : r x = r y := b.injective he
  have hv : x - y ∈ W := sub_mem_vectorSpan_of_mem_affineSpan hx hy
  have hr : r (x - y) = (⟨x - y, hv⟩ : W) := by
    exact huniq (x - y) ⟨x - y, hv⟩ (by simp)
  rw [map_sub, he', sub_self] at hr
  have hzero := congrArg Subtype.val hr.symm
  exact sub_eq_zero.mp hzero

private lemma coordinates_body {A : Set E} (hA : IsConvexBody A)
    {p : ℕ} (e : E →ᵃ[ℝ] (Fin p → ℝ)) :
    IsConvexBody (e '' A) := by
  refine ⟨hA.1.affine_image e, hA.2.1.image ?_, hA.2.2.image e⟩
  have he : (e : E → (Fin p → ℝ)) = fun x => e 0 + e.linear x := by
    funext x
    simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : E) x
  rw [he]
  exact continuous_const.add e.linear.continuous_of_finiteDimensional

private lemma orthogonal_end_bound {A : Set E} {p : ℕ} (hp : 1 ≤ p)
    (hA : IsConvexBody A) (hd : affineDim A = p)
    (ho : HasUniversalOrthantIllum A) : EndBound A := by
  by_cases hpar : IsParallelotope A
  · exact ⟨(illuminationNumber_of_isParallelotope hpar).le, fun _ => hpar⟩
  obtain ⟨e, hi⟩ := section_coordinates hd
  have he : affineDim (e '' A) = p := (affineDim_image_of_injOn e hi).trans hd
  have hle := lemma_2_3 hp (coordinates_body hA e) he
    ((orthogonal_image_iff e hi).mpr ho)
    (fun h => hpar ((isParallelotope_image_of_injOn e hi).mp h))
  rw [illuminationNumber_image_of_injOn e hi] at hle
  have hpos : 0 < (2 : ℕ) ^ p := by positivity
  unfold EndBound
  rw [hd]
  exact ⟨by omega, fun h => by omega⟩

private lemma orthogonal_of_parallelotope {A : Set E} {p : ℕ} (hp : 1 ≤ p)
    (hd : affineDim A = p) (hA : IsParallelotope A) :
    HasUniversalOrthantIllum A := by
  obtain ⟨e, hi⟩ := section_coordinates hd
  have hpar := (isParallelotope_image_of_injOn e hi).mpr hA
  have he : affineDim (e '' A) = p := (affineDim_image_of_injOn e hi).trans hd
  have hzero : IsConvexBody ({0} : Set (Fin p → ℝ)) :=
    ⟨convex_singleton _, isCompact_singleton, Set.singleton_nonempty _⟩
  have ho := lemma_2_3_minkowski_sum hp hpar he hzero
  have hid : (fun xy : (Fin p → ℝ) × (Fin p → ℝ) => xy.1 + xy.2) ''
      ((e '' A) ×ˢ ({0} : Set (Fin p → ℝ))) = e '' A := by
    ext x
    constructor
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      have : z = 0 := hz
      simpa [this] using hy
    · intro hx
      exact ⟨(x, 0), ⟨hx, rfl⟩, add_zero _⟩
  rw [hid] at ho
  exact (orthogonal_image_iff e hi).mp ho

private lemma orthogonal_tilt {p : ℕ} (hp : 1 ≤ p)
    {K : Set (Fin (p + 1) → ℝ)} (hK : IsConvexBody K)
    (hd : affineDim K = p + 1)
    {φ : (Fin (p + 1) → ℝ) →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {a : ℝ} (ha : affineDim (levelAt K φ a) = p)
    (he : IsExposedFace K (levelAt K φ a))
    (hf : levelAt K φ a ⊆ intrinsicFrontier ℝ K)
    (ho : HasUniversalOrthantIllum (levelAt K φ a))
    (hm : HasUniversalOrthantIllum (levelAt K φ h)) :
    AmbientCover K (levelAt K φ a ∪ levelAt K φ h) (2 ^ p) := by
  let W := vectorSpan ℝ K ⊓ LinearMap.ker φ.linear
  have hwa : vectorSpan ℝ (levelAt K φ a) = W :=
    level_span_eq hφ (by omega)
  have hwm : vectorSpan ℝ (levelAt K φ h) = W := middle_span hK hφ hh0 hh1
  have hw : Module.finrank ℝ W = p := by
    rw [← hwa]
    exact ha
  have hmd : affineDim (levelAt K φ h) = p := by
    unfold affineDim
    rw [hwm, hw]
  obtain ⟨V, hv, hva, hvm⟩ := simultaneous_orthogonal hp hw
    ((orthogonalCoverData_iff hwa ha).mp ho)
    ((orthogonalCoverData_iff hwm hmd).mp hm)
  have hM := level_body hK hφ (a := h) ⟨hh0.le, hh1.le⟩
  have hc : IsCompact (levelAt K φ h ∩ intrinsicFrontier ℝ K) := by
    rw [intrinsicFrontier_eq_frontier_of_affineDim_eq hK.2.2 hd]
    exact hM.2.1.inter_right isClosed_frontier
  apply tilt_cover (S := levelAt K φ h) hK he hf (fun _ hx => hx.1) hc hv (by omega) hva
  intro x hx
  have hx' : x ∈ intrinsicFrontier ℝ (levelAt K φ h) := by
    rw [intrinsicFrontier_eq_sdiff hM.isClosed]
    refine ⟨hx.1, ?_⟩
    intro hi
    have hk := hx.2
    rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hk
    exact hk.2 (middle_relint hK hφ hh0 hh1 hi)
  obtain ⟨v, hv', t, ht, hl⟩ := hvm x hx'
  exact ⟨v, hv', t, ht, middle_relint hK hφ hh0 hh1 hl⟩

end OrthantTransport

/-- **Theorem 1.12 (`\label{thm:sections}`):** Three-section illumination theorem. -/
theorem theorem_1_12_proof {p : ℕ} (hp : 1 ≤ p) {K : Set (Fin (p + 1) → ℝ)}
    (hK : IsConvexBody K) (hdim : affineDim K = p + 1)
    (φ : (Fin (p + 1) → ℝ) →ᵃ[ℝ] ℝ) (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hBdim : affineDim {x ∈ K | φ x = 0} = p)
    (hext : Set.extremePoints ℝ K ⊆
      {x ∈ K | φ x = 0} ∪ {x ∈ K | φ x = h} ∪ {x ∈ K | φ x = 1})
    (hBorth : HasUniversalOrthantIllum {x ∈ K | φ x = 0})
    (hMorth : HasUniversalOrthantIllum {x ∈ K | φ x = h})
    (hC : illuminationNumber {x ∈ K | φ x = 1} ≤ 2 ^ (affineDim {x ∈ K | φ x = 1}) ∧
      (illuminationNumber {x ∈ K | φ x = 1} = 2 ^ (affineDim {x ∈ K | φ x = 1}) →
        IsParallelotope {x ∈ K | φ x = 1})) :
    illuminationNumber K ≤ 2 ^ (p + 1) ∧
      (illuminationNumber K = 2 ^ (p + 1) ↔ IsParallelotope K) := by
  have hB := level_body hK hφ (a := 0) ⟨le_rfl, zero_le_one⟩
  have hM := level_body hK hφ (a := h) ⟨hh0.le, hh1.le⟩
  have hC' := level_body hK hφ (a := 1) ⟨zero_le_one, le_rfl⟩
  have hs : levelAt K φ 0 ∪ levelAt K φ h ∪ levelAt K φ 1 ⊆ K := by
    rintro x ((hx | hx) | hx) <;> exact hx.1
  have hh := hull_of_three_sections hK hB hM hC' hs hext
  apply three_part_bound hp hK hdim φ hφ hBdim hh
  · exact fun _ => orthogonal_end_bound hp hB hBdim hBorth
  · exact fun _ => hC
  · exact orthogonal_tilt hp hK hdim hφ hh0 hh1 (a := 0) hBdim
      (zero_exposed hφ) (zero_frontier hK hφ) hBorth hMorth
  · intro hdC hpC
    exact orthogonal_tilt hp hK hdim hφ hh0 hh1 hdC
      (one_exposed hφ) (one_frontier hK hφ)
      (orthogonal_of_parallelotope hp hdC hpC) hMorth

section ThreeLevelHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma polytope_vertices_finite {K : Set E} (hK : IsPolytope K) :
    {x | IsVertex K x}.Finite := by
  obtain ⟨S, rfl⟩ := hK
  exact S.finite_toSet.subset extremePoints_convexHull_subset

private lemma polytope_vertex_exists {K : Set E} (hK : IsPolytope K)
    (hne : K.Nonempty) : ∃ x, IsVertex K x := by
  by_contra h
  have he : Set.extremePoints ℝ K = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h ⟨x, hx⟩
  have hh := hK.eq_convexHull_extremePoints
  rw [he, convexHull_empty] at hh
  exact hne.ne_empty hh

private lemma facet_exists {K : Set E} (hK : IsPolytope K) (hd : 1 ≤ affineDim K) :
    ∃ F, IsFacet K F := by
  by_contra hn
  have hsub : facetDirections K ⊆ Set.range (Fin.elim0 : Fin 0 → Submodule ℝ E) := by
    rintro W ⟨F, hf, _⟩
    exact False.elim (hn ⟨F, hf⟩)
  have he := polytope_eq_inter_directionHeights hK hd
    (Fin.elim0 : Fin 0 → Submodule ℝ E) hsub
    (Fin.elim0 : Fin 0 → E →ᵃ[ℝ] ℝ) (fun j => Fin.elim0 j)
  have hall : ∀ x ∈ affineSpan ℝ K, x ∈ K := by
    intro x hx
    exact he.symm ▸ (show x ∈ {x ∈ affineSpan ℝ K |
      ∀ j : Fin 0, (Fin.elim0 j : E →ᵃ[ℝ] ℝ) x ∈ Set.Icc (0 : ℝ) 1} from
      ⟨hx, fun j => Fin.elim0 j⟩)
  have hb := hK.isConvexBody (nonempty_of_one_le_affineDim hd)
  obtain ⟨x, hx⟩ := hb.intrinsicFrontier_nonempty hd
  rw [intrinsicFrontier_eq_sdiff hb.isClosed] at hx
  apply hx.2
  have hpre : (Subtype.val ⁻¹' K : Set (affineSpan ℝ K)) = Set.univ := by
    ext z
    exact iff_of_true (hall z z.property) (Set.mem_univ _)
  unfold intrinsicInterior
  rw [hpre, interior_univ]
  exact ⟨⟨x, subset_affineSpan ℝ K hx.1⟩, Set.mem_univ _, rfl⟩

private lemma normalized_facet {K : Set E} (hK : IsPolytope K) (hd : 1 ≤ affineDim K) :
    ∃ φ : E →ᵃ[ℝ] ℝ, φ '' K = Set.Icc (0 : ℝ) 1 ∧
      affineDim (levelAt K φ 0) + 1 = affineDim K := by
  obtain ⟨F, hF⟩ := facet_exists hK hd
  obtain ⟨hsub, hne, hneK, ⟨f, hnn, he⟩, hdim⟩ := hF
  obtain ⟨x, hx⟩ := hne
  have hxK := hsub hx
  have hfx : f x = 0 := (show x ∈ {z ∈ K | f z = 0} from he ▸ hx).2
  obtain ⟨y, hy, hmax⟩ := hK.isCompact.exists_isMaxOn
    ⟨x, hxK⟩ (height_continuous f).continuousOn
  have hfy : 0 < f y := by
    by_contra hn
    apply hneK
    apply Set.Subset.antisymm hsub
    intro z hz
    rw [he]
    exact ⟨hz, le_antisymm ((hmax hz).trans (le_of_not_gt hn)) (hnn z hz)⟩
  let φ : E →ᵃ[ℝ] ℝ := (f y)⁻¹ • f
  have happ : ∀ z, φ z = (f y)⁻¹ * f z := fun _ => rfl
  have hφx : φ x = 0 := by rw [happ, hfx, mul_zero]
  have hφy : φ y = 1 := by rw [happ, inv_mul_cancel₀ hfy.ne']
  refine ⟨φ, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [happ]
      exact ⟨mul_nonneg (inv_nonneg.mpr hfy.le) (hnn z hz),
        (mul_le_mul_of_nonneg_left (hmax hz) (inv_nonneg.mpr hfy.le)).trans_eq
          (inv_mul_cancel₀ hfy.ne')⟩
    · intro ht
      have hsum : 1 - t + t = 1 := by ring
      refine ⟨(1 - t) • x + t • y,
        hK.convex hxK hy (sub_nonneg.mpr ht.2) ht.1 hsum, ?_⟩
      rw [affine_mix φ x y hsum, hφx, hφy]
      ring
  · have hzero : levelAt K φ 0 = F := by
      rw [he]
      ext z
      simp [levelAt, happ, hfy.ne']
    rw [hzero, hdim]

private lemma parallelotope_dimension_one {K : Set E} (hK : IsPolytope K)
    (hd : affineDim K = 1) : IsParallelotope K := by
  obtain ⟨φ, hφ, _⟩ := normalized_facet hK hd.ge
  have hdim := Submodule.finrank_lt_finrank_of_lt (horizontal_lt hφ)
  change Module.finrank ℝ (vectorSpan ℝ K ⊓ LinearMap.ker φ.linear : Submodule ℝ E) <
    affineDim K at hdim
  have hzero : vectorSpan ℝ K ⊓ LinearMap.ker φ.linear = ⊥ := by
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    omega
  have hi : Set.InjOn φ (affineSpan ℝ K) := by
    intro x hx y hy he
    have hv : x - y ∈ vectorSpan ℝ K ⊓ LinearMap.ker φ.linear := by
      refine ⟨sub_mem_vectorSpan_of_mem_affineSpan hx hy, ?_⟩
      change φ.linear (x - y) = 0
      rw [map_sub, affine_linear_apply, affine_linear_apply, he, sub_self]
    rw [hzero, Submodule.mem_bot] at hv
    exact sub_eq_zero.mp hv
  let e : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (0 : Fin 1)).toAffineMap
  have hei : Set.InjOn e (affineSpan ℝ (unitCube 1)) := by
    intro x _ y _ he
    funext i
    have hi' : i = 0 := Subsingleton.elim _ _
    subst i
    exact he
  have he : e '' unitCube 1 = Set.Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx 0
    · intro ht
      exact ⟨fun _ => t, fun _ => ht, rfl⟩
  apply (isParallelotope_image_of_injOn φ hi).mp
  rw [hφ, ← he]
  exact (isParallelotope_image_of_injOn e hei).mpr (isParallelotope_unitCube 1)

private def middleVertices (K : Set E) (φ : E →ᵃ[ℝ] ℝ) : Set E :=
  {x | IsVertex K x ∧ 0 < φ x ∧ φ x < 1}

private lemma reverse_middleVertices (K : Set E) (φ : E →ᵃ[ℝ] ℝ) :
    middleVertices K (reverseHeight φ) = middleVertices K φ := by
  ext x
  simp only [middleVertices, Set.mem_setOf_eq, reverseHeight_apply]
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨hx, by linarith, by linarith⟩

private lemma three_level_first {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) {φ : E →ᵃ[ℝ] ℝ}
    (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    (hfacet : IsFacet K (levelAt K φ 0))
    {x : E} (hx : x ∈ middleVertices K φ) :
    ∀ w, IsVertex K w → 0 < φ w → φ x ≤ φ w := by
  classical
  have he0 := zero_exposed hφ
  have he1 := one_exposed hφ
  obtain ⟨u, hu⟩ := polytope_vertex_exists (he0.isPolytope hK) he0.2.1
  obtain ⟨v, hv⟩ := polytope_vertex_exists (he1.isPolytope hK) he1.2.1
  let H := φ '' {z | IsVertex K z}
  have hfin : H.Finite := (polytope_vertices_finite hK).image φ
  have hcard : H.ncard ≤ 3 :=
    h3 _ hfacet φ (fun _ hz => (height_bounds hφ hz).1) rfl
  have h₀ : (0 : ℝ) ∈ H := ⟨u, he0.isVertex_of_isVertex hu, hu.1.2⟩
  have h₁ : (1 : ℝ) ∈ H := ⟨v, he1.isVertex_of_isVertex hv, hv.1.2⟩
  have hxx : φ x ∈ H := ⟨x, hx.1, rfl⟩
  intro w hw hwpos
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hxpos := hx.2.1
  have hxlt := hx.2.2
  have hwlt : φ w < 1 := hlt.trans hxlt
  let T : Finset ℝ := {0, 1, φ x, φ w}
  have hT : T.card = 4 := by
    have hn₁ : (0 : ℝ) ≠ φ x := ne_of_lt hxpos
    have hn₂ : (0 : ℝ) ≠ φ w := ne_of_lt hwpos
    have hn₃ : (1 : ℝ) ≠ φ x := ne_of_gt hxlt
    have hn₄ : (1 : ℝ) ≠ φ w := ne_of_gt hwlt
    have hn₅ : φ x ≠ φ w := ne_of_gt hlt
    simp [T, hn₁, hn₂, hn₃, hn₄, hn₅]
  have hs : (T : Set ℝ) ⊆ H := by
    intro t ht
    change t ∈ T at ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact hxx
    · exact ⟨w, hw, rfl⟩
  have hle := Set.ncard_le_ncard hs hfin
  rw [Set.ncard_coe_finset, hT] at hle
  omega

private lemma three_level_tilt {K : Set E} (hPoly : IsPolytope K)
    (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hNoTri : HasNoTriangularTwoFace K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1)
    (hbd : affineDim (levelAt K φ 0) + 1 = affineDim K)
    {n : ℕ} (hn : illuminationNumber (levelAt K φ 0) ≤ n) :
    AmbientCover K (levelAt K φ 0 ∪ middleVertices K φ) n := by
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  have hB := level_body hK hφ (a := 0) ⟨le_rfl, zero_le_one⟩
  have hpos : 1 ≤ affineDim (levelAt K φ 0) := by omega
  have hf := zero_facet hφ hbd
  have hmin := minFace_zero hφ
  have hmf : IsFacet K (minFace K φ) := by rwa [hmin]
  have hm0 : ∀ z ∈ minFace K φ, φ z = 0 := by
    rw [hmin]
    exact fun _ hz => hz.2
  obtain ⟨V, hcard, hv⟩ := exists_finset_illuminates_of_illuminationNumber hB hpos
  have hS : middleVertices K φ ⊆ K := fun _ hx => hx.1.1
  have hfin : (middleVertices K φ).Finite :=
    (polytope_vertices_finite hPoly).subset (fun _ hx => hx.1)
  have hc : IsCompact (middleVertices K φ ∩ intrinsicFrontier ℝ K) :=
    (hfin.subset Set.inter_subset_left).isCompact
  apply tilt_cover hK (zero_exposed hφ) (zero_frontier hK hφ) hS hc
    (hcard.le.trans hn) hpos hv
  intro x hx
  obtain ⟨y, hy, hey⟩ := level_nonempty hφ (a := 1) ⟨zero_le_one, le_rfl⟩
  have hxmax : ∃ y ∈ K, φ x < φ y := ⟨y, hy, by rw [hey]; exact hx.1.2.2⟩
  obtain ⟨u, hu, _, htransfer⟩ := first_layer_transfer_of_no_triangle
    hPoly hd hNoTri φ (fun _ hz => (height_bounds hφ hz).1)
    hm0 hmf hx.1.1 hx.1.2.1 hxmax (three_level_first hPoly h3 hφ hf hx.1)
  rw [hmin] at hu htransfer
  obtain ⟨v, hv', hl⟩ := cover_all_of_boundary hB hpos hv u hu.1
  exact ⟨v, hv', htransfer v hl⟩

private lemma three_level_hull {K : Set E} (hPoly : IsPolytope K)
    {φ : E →ᵃ[ℝ] ℝ} (hφ : φ '' K = Set.Icc (0 : ℝ) 1) :
    K = convexHull ℝ (levelAt K φ 0 ∪ middleVertices K φ ∪ levelAt K φ 1) := by
  apply Set.Subset.antisymm
  · have hs : Set.extremePoints ℝ K ⊆
        levelAt K φ 0 ∪ middleVertices K φ ∪ levelAt K φ 1 := by
      intro x hx
      have hb := height_bounds hφ hx.1
      rcases eq_or_lt_of_le hb.1 with he | hpos
      · exact Or.inl (Or.inl ⟨hx.1, he.symm⟩)
      rcases eq_or_lt_of_le hb.2 with he | hlt
      · exact Or.inr ⟨hx.1, he⟩
      · exact Or.inl (Or.inr ⟨hx, hpos, hlt⟩)
    exact Set.Subset.trans hPoly.eq_convexHull_extremePoints.subset (convexHull_mono hs)
  · apply convexHull_min _ hPoly.convex
    rintro x ((hx | hx) | hx)
    · exact hx.1
    · exact hx.1.1
    · exact hx.1

private lemma three_level_induction (d : ℕ) :
    ∀ K : Set E, affineDim K = d → IsPolytope K → 1 ≤ affineDim K →
      IsThreeLevel K → HasNoTriangularTwoFace K →
      illuminationNumber K ≤ 2 ^ affineDim K ∧
        (illuminationNumber K = 2 ^ affineDim K ↔ IsParallelotope K) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K hdim hPoly hd h3 hNoTri
    by_cases hone : affineDim K = 1
    · have hp := parallelotope_dimension_one hPoly hone
      have he := illuminationNumber_of_isParallelotope hp
      exact ⟨he.le, fun _ => hp, fun _ => he⟩
    have hd2 : 2 ≤ affineDim K := by omega
    obtain ⟨φ, hφ, hbd⟩ := normalized_facet hPoly hd
    let p := affineDim (levelAt K φ 0)
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hkdim : affineDim K = p + 1 := hbd.symm
    have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim hd)
    have hend : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
        1 ≤ affineDim A → EndBound A := by
      intro A he ha hpos
      have hlt : affineDim A < d := by omega
      have hr := ih (affineDim A) hlt A rfl (he.isPolytope hPoly) hpos
        (he.isKLevel hPoly h3) (he.hasNoTriangularTwoFace hPoly hNoTri)
      exact ⟨hr.1, hr.2.mp⟩
    have hb := hend _ (zero_exposed hφ) (level_dim_lt hφ 0)
    have hc := hend _ (one_exposed hφ) (level_dim_lt hφ 1)
    have hleft : AmbientCover K (levelAt K φ 0 ∪ middleVertices K φ) (2 ^ p) :=
      three_level_tilt hPoly hd2 h3 hNoTri hφ hbd (hb hp).1
    have hright : affineDim (levelAt K φ 1) = p → IsParallelotope (levelAt K φ 1) →
        AmbientCover K (levelAt K φ 1 ∪ middleVertices K φ) (2 ^ p) := by
      intro hcd hcp
      have hr := reverseHeight_range hφ
      have hrd : affineDim (levelAt K (reverseHeight φ) 0) + 1 = affineDim K := by
        rw [reverseHeight_zero, hcd, hkdim]
      have hrn : illuminationNumber (levelAt K (reverseHeight φ) 0) ≤ 2 ^ p := by
        rw [reverseHeight_zero, illuminationNumber_of_isParallelotope hcp, hcd]
      have ht := three_level_tilt hPoly hd2 h3 hNoTri hr hrd hrn
      rw [reverseHeight_zero, reverse_middleVertices] at ht
      exact ht
    have hr := three_part_bound hp hK hkdim φ hφ rfl
      (three_level_hull hPoly hφ) hb hc hleft hright
    rwa [hkdim]

end ThreeLevelHelpers

/-- **Proposition 3.6 (`\label{prop:three-level-tf}`):** Every three-level polytope of dimension
`d ≥ 1` with no triangular two-face satisfies `I(K) ≤ 2^d`, with equality iff parallelotope. -/
theorem proposition_3_6_proof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  exact three_level_induction (affineDim K) K rfl hPoly hd h3 hNoTri

end FewLevelIllumination
