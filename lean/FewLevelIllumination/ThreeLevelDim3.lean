-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.ThreeLevelBudget
public import Mathlib.Tactic.Module

/-!
# Section 6.4: Seven Lights in Dimension Three and Corollary 1.5

Intermediate 3-dimensional lemmas and complete compared theorem proofs:
- Intermediate lemmas (`grid_obstruction3` and surrounding three-level `3`-polytope lemmas):
  unconditionally rule out `11` or more vertices on any three-level non-parallelotope `3`-polytope
  requiring at least `8` lights (library lemmas only, not among the 18 compared declarations),
- Complete theorem `theorem_1_4_proof` (`\label{thm:three}`): Every three-level non-parallelotope
  `3`-polytope can be illuminated by at most `7` directions, given the explicit published input
  `[6, Corollary 1.4]` (`TenPointIllumination3D`),
- Complete theorem `corollary_1_5_budget_proof` (`\label{cor:budget-hadwiger}`, triangle-budget
  branch): Unconditionally (zero external inputs), every three-level `d`-polytope (`d ≥ 2`) with
  `T_K ≤ 2^{d-1}` satisfies `I(K) ≤ 2^d` with equality iff `K` is a parallelotope,
- Complete theorem `corollary_1_5_proof` (`\label{cor:budget-hadwiger}`, combined): Every
  three-level `d`-polytope (`d ≥ 2`) with `T_K ≤ 2^{d-1}` or `d = 3` satisfies `I(K) ≤ 2^d` with
  equality iff `K` is a parallelotope, taking `TenPointIllumination3D` as an explicit premise for
  the `d = 3` branch.
-/

@[expose] public section

namespace FewLevelIllumination

section ThreeDimensionalHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def verts3 (K : Set E) : Set E := {x | IsVertex K x}

private def row3 (K : Set E) (t : E →ᵃ[ℝ] ℝ) (a : ℝ) : Set E :=
  {x | IsVertex K x ∧ t x = a}

private def opposite3 (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ K | t x = 1}

private def base3 (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ K | t x = 0}

private structure TriangleHeight3 (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Prop where
  image : t '' K = Set.Icc (0 : ℝ) 1
  facet : IsFacet K (base3 K t)
  triangle : IsTriangle (base3 K t)

private lemma finite_verts3 {K : Set E} (hPoly : IsPolytope K) :
    (verts3 K).Finite := by
  obtain ⟨S, rfl⟩ := hPoly
  exact S.finite_toSet.subset extremePoints_convexHull_subset

private lemma finite_row3 {K : Set E} (hPoly : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (a : ℝ) : (row3 K t a).Finite :=
  (finite_verts3 hPoly).subset (fun _ hx => hx.1)

private lemma vertex_frontier3 {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K) {x : E} (hx : IsVertex K x) :
    x ∈ intrinsicFrontier ℝ K := by
  rw [intrinsicFrontier_eq_sdiff hPoly.isClosed]
  refine ⟨hx.1, ?_⟩
  intro hi
  have hnt : Nontrivial (vectorSpan ℝ K) :=
    Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ (vectorSpan ℝ K) from hd)
  obtain ⟨v, hv⟩ := exists_ne (0 : vectorSpan ℝ K)
  have hv' : (v : E) ≠ 0 := by
    intro h
    apply hv
    exact Subtype.ext h
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_forall_add_smul_mem_intrinsicInterior hi v.property
  let r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrd : r < δ := by dsimp [r]; linarith
  have hp : x + r • (v : E) ∈ K :=
    intrinsicInterior_subset (hsmall r (by rw [abs_of_pos hr]; exact hrd))
  have hm : x + (-r) • (v : E) ∈ K :=
    intrinsicInterior_subset (hsmall (-r) (by rw [abs_neg, abs_of_pos hr]; exact hrd))
  have hs : x ∈ openSegment ℝ (x + r • (v : E)) (x + (-r) • (v : E)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he : x + r • (v : E) = x := hx.2 hp hm hs
  have hz : r • (v : E) = 0 := by
    exact add_left_cancel (he.trans (add_zero x).symm)
  exact hv' ((smul_eq_zero.mp hz).resolve_left hr.ne')

private lemma vertex_face3 {K F : Set E} (hF : F ⊆ K)
    {x : E} (hx : IsVertex K x) (hxF : x ∈ F) : IsVertex F x := by
  exact ⟨hxF, fun _ hy _ hz hseg => hx.2 (hF hy) (hF hz) hseg⟩

private lemma base_vertices3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : TriangleHeight3 K t) :
    verts3 (base3 K t) = row3 K t 0 := by
  have hF : IsExposedFace K (base3 K t) :=
    ⟨ht.facet.1, ht.facet.2.1, ht.facet.2.2.2.1⟩
  ext x
  constructor
  · intro hx
    exact ⟨hF.isVertex_of_isVertex hx, hx.1.2⟩
  · intro hx
    exact vertex_face3 hF.1 hx.1 ⟨hx.1.1, hx.2⟩

private lemma base_card3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : TriangleHeight3 K t) : (row3 K t 0).ncard = 3 := by
  rw [← base_vertices3 ht]
  exact ht.triangle.2.2

private lemma height_bounds3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : t '' K = Set.Icc (0 : ℝ) 1) {x : E} (hx : x ∈ K) :
    0 ≤ t x ∧ t x ≤ 1 := by
  have h : t x ∈ t '' K := ⟨x, hx, rfl⟩
  rwa [ht] at h

private lemma height_ends3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    (∃ x ∈ K, t x = 0) ∧ (∃ x ∈ K, t x = 1) := by
  constructor
  · have h : (0 : ℝ) ∈ t '' K := by rw [ht]; simp
    exact h
  · have h : (1 : ℝ) ∈ t '' K := by rw [ht]; simp
    exact h

private lemma opposite_exposed3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    IsExposedFace K (opposite3 K t) := by
  obtain ⟨x, hx, htx⟩ := (height_ends3 ht).2
  refine ⟨fun _ hy => hy.1, ⟨x, hx, htx⟩, AffineMap.const ℝ E (1 : ℝ) - t, ?_, ?_⟩
  · intro y hy
    change 0 ≤ 1 - t y
    exact sub_nonneg.mpr (height_bounds3 ht hy).2
  · ext y
    change (y ∈ K ∧ t y = 1) ↔ (y ∈ K ∧ 1 - t y = 0)
    rw [sub_eq_zero]
    exact and_congr_right fun _ => eq_comm

private lemma ends_frontier3 {K : Set E} (hPoly : IsPolytope K)
    {t : E →ᵃ[ℝ] ℝ} (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    base3 K t ⊆ intrinsicFrontier ℝ K ∧
      opposite3 K t ⊆ intrinsicFrontier ℝ K := by
  obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := height_ends3 ht
  have diff : ∀ x : E, t x = t.linear x + t 0 := by
    intro x
    simpa [vadd_eq_add] using t.map_vadd (0 : E) x
  have hant : ∀ x ∈ K, ∀ y ∈ K, t x = 0 → t y = 1 → AreAntipodal K x y := by
    intro x hx y hy htx hty
    refine ⟨hx, hy, t.linear, ?_, ?_⟩
    · intro z hz
      obtain ⟨hl, hu⟩ := height_bounds3 ht hz
      constructor <;> linarith [diff x, diff y, diff z]
    · linarith [diff x, diff y]
  constructor
  · intro x hx
    exact (mem_intrinsicFrontier_of_areAntipodal hPoly.isClosed
      (hant x hx.1 b hb hx.2 htb)).1
  · intro y hy
    exact (mem_intrinsicFrontier_of_areAntipodal hPoly.isClosed
      (hant a ha y hy.1 hta hy.2)).2

private lemma vertex_nonempty3 {K : Set E} (hPoly : IsPolytope K)
    (hne : K.Nonempty) : (verts3 K).Nonempty := by
  by_contra h
  have he : verts3 K = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hh : K = convexHull ℝ (verts3 K) := hPoly.eq_convexHull_extremePoints
  rw [he, convexHull_empty] at hh
  exact hne.ne_empty hh

private lemma opposite_vertex3 {K : Set E} (hPoly : IsPolytope K)
    {t : E →ᵃ[ℝ] ℝ} (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    (row3 K t 1).Nonempty := by
  have hF := opposite_exposed3 ht
  obtain ⟨x, hx⟩ := vertex_nonempty3 (hF.isPolytope hPoly) hF.2.1
  exact ⟨x, hF.isVertex_of_isVertex hx, hx.1.2⟩

private lemma affine_bound_vertices3 {K : Set E} (hPoly : IsPolytope K)
    (f : E →ᵃ[ℝ] ℝ) {c : ℝ} (h : ∀ x, IsVertex K x → f x ≤ c) :
    ∀ x ∈ K, f x ≤ c := by
  have hs : f '' verts3 K ⊆ Set.Iic c := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have hc : convexHull ℝ (f '' verts3 K) ⊆ Set.Iic c :=
    convexHull_min hs (convex_Iic c)
  rw [← AffineMap.image_convexHull] at hc
  have he : K = convexHull ℝ (verts3 K) := hPoly.eq_convexHull_extremePoints
  intro x hx
  exact hc ⟨x, he ▸ hx, rfl⟩

private lemma affine_nonneg_vertices3 {K : Set E} (hPoly : IsPolytope K)
    (f : E →ᵃ[ℝ] ℝ) (h : ∀ x, IsVertex K x → 0 ≤ f x) :
    ∀ x ∈ K, 0 ≤ f x := by
  have hs : f '' verts3 K ⊆ Set.Ici (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have hc : convexHull ℝ (f '' verts3 K) ⊆ Set.Ici (0 : ℝ) :=
    convexHull_min hs (convex_Ici (0 : ℝ))
  rw [← AffineMap.image_convexHull] at hc
  have he : K = convexHull ℝ (verts3 K) := hPoly.eq_convexHull_extremePoints
  intro x hx
  exact hc ⟨x, he ▸ hx, rfl⟩

private lemma normalize_triangle3 {K F : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (hF : IsTwoFace K F) (htri : IsTriangle F) :
    ∃ t : E →ᵃ[ℝ] ℝ, TriangleHeight3 K t ∧ base3 K t = F := by
  classical
  obtain ⟨hsub, hne, φ, hφ, he⟩ := hF.1
  have hproper : F ≠ K := by
    intro h
    have hdim := hF.2
    rw [h, hd] at hdim
    omega
  have hv := finite_verts3 hPoly
  have hvne := vertex_nonempty3 hPoly (hne.mono hsub)
  have hfinne : hv.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hvne
    exact ⟨x, by simpa using hx⟩
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image hv.toFinset φ hfinne
  have hbV : b ∈ verts3 K := by simpa using hb
  have hmax : ∀ x ∈ K, φ x ≤ φ b := by
    apply affine_bound_vertices3 hPoly
    intro x hx
    exact hbmax x (by simpa [verts3] using hx)
  have hpos : 0 < φ b := by
    by_contra! h
    apply hproper
    rw [he]
    exact Set.Subset.antisymm (fun _ hx => hx.1)
      (fun x hx => ⟨hx, le_antisymm ((hmax x hx).trans h) (hφ x hx)⟩)
  let t : E →ᵃ[ℝ] ℝ := (φ b)⁻¹ • φ
  have ht : ∀ x, t x = (φ b)⁻¹ * φ x := fun _ => rfl
  have hbase : base3 K t = F := by
    rw [he]
    ext x
    change (x ∈ K ∧ t x = 0) ↔ (x ∈ K ∧ φ x = 0)
    rw [ht]
    simp [hpos.ne']
  have hrange : t '' K = Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [ht]
      refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hφ x hx), ?_⟩
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hpos).mpr (by simpa using hmax x hx)
    · obtain ⟨a, ha⟩ := hne
      have ha' : a ∈ base3 K t := by rwa [hbase]
      have hzero : (0 : ℝ) ∈ t '' K := ⟨a, ha'.1, ha'.2⟩
      have hone : (1 : ℝ) ∈ t '' K :=
        ⟨b, hbV.1, by rw [ht, inv_mul_cancel₀ hpos.ne']⟩
      have hc : Convex ℝ (t '' K) := hPoly.convex.affine_image t
      intro r hr
      have hm := hc hzero hone (sub_nonneg.mpr hr.2) hr.1
        (show 1 - r + r = 1 by ring)
      simpa [smul_eq_mul] using hm
  refine ⟨t, ⟨hrange, ?_, ?_⟩, hbase⟩
  · rw [hbase]
    exact ⟨hsub, hne, hproper, ⟨φ, hφ, he⟩, by rw [hF.2, hd]⟩
  · rwa [hbase]

private lemma triangle_of_eight3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K) (hNotPar : ¬ IsParallelotope K)
    (h8 : 8 ≤ illuminationNumber K) :
    ∃ t : E →ᵃ[ℝ] ℝ, TriangleHeight3 K t := by
  have hbud := theorem_1_3_proof.1 hPoly (by omega) h3 hNotPar
  have h8R : (8 : ℝ) ≤ illuminationNumber K := by exact_mod_cast h8
  have hT : 4 < triangularTwoFaceCount K := by
    by_contra! hle
    by_cases hz : triangularTwoFaceCount K = 0
    · have h := hbud.1
      rw [hd, hz] at h
      norm_num at h
      linarith
    · have h := hbud.2 (Nat.pos_of_ne_zero hz)
      have hleR : (triangularTwoFaceCount K : ℝ) ≤ 4 := by exact_mod_cast hle
      rw [hd] at h
      norm_num at h
      linarith
  have hne : {F : Set E | IsTwoFace K F ∧ IsTriangle F}.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    unfold triangularTwoFaceCount at hT
    rw [he, Set.ncard_empty] at hT
    omega
  obtain ⟨F, hF, htri⟩ := hne
  obtain ⟨t, ht, _⟩ := normalize_triangle3 hPoly hd hF htri
  exact ⟨t, ht⟩

private lemma ten_points_full3 (hD : TenPointIllumination3D)
    {K : Set (Fin 3 → ℝ)} (hPoly : IsPolytope K) (hd : affineDim K = 3)
    (hNotPar : ¬ IsParallelotope K) (hcard : (verts3 K).ncard ≤ 10) :
    illuminationNumber K ≤ 7 := by
  classical
  have hd1 : 1 ≤ affineDim K := by omega
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim hd1)
  have hfin := finite_verts3 hPoly
  let X := hfin.toFinset
  have hX : (X : Set (Fin 3 → ℝ)) = verts3 K := by
    simp [X]
  have hsub : (X : Set (Fin 3 → ℝ)) ⊆ intrinsicFrontier ℝ K := by
    rw [hX]
    exact fun _ hx => vertex_frontier3 hPoly hd1 hx
  have hXcard : X.card ≤ 10 := by
    simpa [← hX] using hcard
  have hm := hD K hK hd hNotPar X hsub hXcard
  have hne : (X : Set (Fin 3 → ℝ)).Nonempty := by
    rw [hX]
    exact vertex_nonempty3 hPoly hK.2.2
  let A : Set ℕ := {n | ∃ V : Finset (Fin 3 → ℝ), V.card ≤ n ∧
    IlluminatesSet K (V : Set (Fin 3 → ℝ)) (X : Set (Fin 3 → ℝ))}
  have hA : A.Nonempty := by
    obtain ⟨V, hV⟩ := hK.exists_finset_illuminates
    exact ⟨V.card, V, le_rfl, fun x hx => hV x (hsub hx)⟩
  have hmin : sInf A ≤ 7 := by
    unfold minLights at hm
    rw [if_pos hne] at hm
    exact hm
  obtain ⟨V, hVc, hV⟩ := (show sInf A ∈ A from Nat.sInf_mem hA)
  have hill : Illuminates K (V : Set (Fin 3 → ℝ)) := by
    apply illuminates_of_vertices hPoly
    intro x hx
    apply hV x
    rw [hX]
    exact hx
  exact (illuminationNumber_le_of_illuminates
    (hK.intrinsicFrontier_nonempty hd1) hill).trans (hVc.trans hmin)

private lemma coordinate_embedding3 {K : Set E} (hd : affineDim K = 3) :
    ∃ e : E →ᵃ[ℝ] (Fin 3 → ℝ), Set.InjOn e (affineSpan ℝ K) := by
  let W := vectorSpan ℝ K
  obtain ⟨U, hU⟩ := W.exists_isCompl
  have hdec : ∀ x : E, ∃ w : W, x - (w : E) ∈ U := by
    intro x
    have hx : x ∈ W ⊔ U := by rw [hU.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨y, hy⟩, ?_⟩
    change x - y ∈ U
    rwa [← he, add_sub_cancel_left]
  let p₀ : E → W := fun x => Classical.choose (hdec x)
  have hp₀ : ∀ x : E, x - (p₀ x : E) ∈ U :=
    fun x => Classical.choose_spec (hdec x)
  have huniq : ∀ (x : E) (w : W), x - (w : E) ∈ U → p₀ x = w := by
    intro x w hw
    have hu : (p₀ x : E) - (w : E) ∈ U := by
      have h := U.sub_mem hw (hp₀ x)
      rwa [sub_sub_sub_cancel_left] at h
    have hi : (p₀ x : E) - (w : E) ∈ W ⊓ U :=
      ⟨W.sub_mem (p₀ x).property w.property, hu⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hi
    exact Subtype.ext (sub_eq_zero.mp hi)
  let p : E →ₗ[ℝ] W :=
    { toFun := p₀
      map_add' := by
        intro x y
        apply huniq
        change x + y - ((p₀ x : E) + (p₀ y : E)) ∈ U
        rw [add_sub_add_comm]
        exact U.add_mem (hp₀ x) (hp₀ y)
      map_smul' := by
        intro r x
        apply huniq
        change r • x - r • (p₀ x : E) ∈ U
        rw [← smul_sub]
        exact U.smul_mem r (hp₀ x) }
  let b := Module.finBasisOfFinrankEq ℝ W
    (show Module.finrank ℝ W = 3 from hd)
  let L : E →ₗ[ℝ] (Fin 3 → ℝ) := b.equivFun.toLinearMap.comp p
  refine ⟨L.toAffineMap, ?_⟩
  intro x hx y hy hxy
  have hL : L x = L y := hxy
  have hp : p (x - y) = 0 := by
    apply b.equivFun.injective
    change L (x - y) = b.equivFun 0
    rw [map_sub, hL, sub_self, map_zero]
  have hw : x - y ∈ W := sub_mem_vectorSpan_of_mem_affineSpan hx hy
  have he : p (x - y) = (⟨x - y, hw⟩ : W) := by
    apply huniq
    change x - y - (x - y) ∈ U
    rw [sub_self]
    exact U.zero_mem
  rw [he] at hp
  exact sub_eq_zero.mp (congrArg Subtype.val hp)

private lemma eleven_vertices3 (hD : TenPointIllumination3D)
    {K : Set E} (hPoly : IsPolytope K) (hd : affineDim K = 3)
    (hNotPar : ¬ IsParallelotope K) (h8 : 8 ≤ illuminationNumber K) :
    11 ≤ (verts3 K).ncard := by
  classical
  by_contra! hsmall
  obtain ⟨e, he⟩ := coordinate_embedding3 hd
  let S := (finite_verts3 hPoly).toFinset
  have hS : (S : Set E) = verts3 K := by simp [S]
  have heq : e '' K = convexHull ℝ ((S.image e : Finset (Fin 3 → ℝ)) :
      Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_image, hS, ← AffineMap.image_convexHull]
    exact congrArg (fun A : Set E => e '' A) hPoly.eq_convexHull_extremePoints
  have hP : IsPolytope (e '' K) := ⟨S.image e, heq⟩
  have hcard : (verts3 (e '' K)).ncard ≤ 10 := by
    have hsub : verts3 (e '' K) ⊆
        ((S.image e : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
      rw [heq]
      exact extremePoints_convexHull_subset
    have hc := Set.ncard_le_ncard hsub (S.image e).finite_toSet
    have hSc : S.card ≤ 10 := by
      have h : (S : Set E).ncard < 11 := by rwa [hS]
      rw [Set.ncard_coe_finset] at h
      omega
    rw [Set.ncard_coe_finset] at hc
    exact hc.trans (Finset.card_image_le.trans hSc)
  have hdim := (affineDim_image_of_injOn e he).trans hd
  have hnp : ¬ IsParallelotope (e '' K) :=
    fun h => hNotPar ((isParallelotope_image_of_injOn e he).mp h)
  have h7 := ten_points_full3 hD hP hdim hnp hcard
  rw [illuminationNumber_image_of_injOn e he] at h7
  omega

private lemma dim_lt_of_height3 {A B : Set E} (hsub : A ⊆ B)
    (hne : B.Nonempty) (f : E →ᵃ[ℝ] ℝ) {c : ℝ}
    (hc : ∀ x ∈ A, f x = c)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) (hxy : f x ≠ f y) :
    affineDim A < affineDim B := by
  by_contra! hle
  have hw : vectorSpan ℝ A ≤ vectorSpan ℝ B := vectorSpan_mono ℝ hsub
  have he : vectorSpan ℝ A = vectorSpan ℝ B :=
    Submodule.eq_of_le_of_finrank_le hw hle
  have hz := affineMap_linear_eq_zero_of_const_on hc
  rw [he] at hz
  obtain ⟨d, hd⟩ := affineMap_const_on_of_linear_eq_zero hne hz
  exact hxy ((hd x hx).trans (hd y hy).symm)

private lemma dim_pos_pair3 {A : Set E} {x y : E}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    1 ≤ affineDim A := by
  have hv : x - y ∈ vectorSpan ℝ A :=
    sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ A hx) (subset_affineSpan ℝ A hy)
  have hn : (⟨x - y, hv⟩ : vectorSpan ℝ A) ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp (congrArg Subtype.val h))
  letI : Nontrivial (vectorSpan ℝ A) := ⟨⟨_, _, hn⟩⟩
  exact Module.finrank_pos

private lemma levels_of_three_zeros3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (φ t : E →ᵃ[ℝ] ℝ) (hnn : ∀ x, IsVertex K x → 0 ≤ φ x)
    {a b c d : E} (ha : IsVertex K a) (hb : IsVertex K b)
    (hc : IsVertex K c) (hdv : IsVertex K d)
    (hab : a ≠ b) (htab : t a = t b) (htac : t a ≠ t c)
    (hφa : φ a = 0) (hφb : φ b = 0) (hφc : φ c = 0) (hφd : 0 < φ d) :
    (φ '' verts3 K).ncard ≤ 3 := by
  let F := {x ∈ K | φ x = 0}
  have hFa : a ∈ F := ⟨ha.1, hφa⟩
  have hFb : b ∈ F := ⟨hb.1, hφb⟩
  have hFc : c ∈ F := ⟨hc.1, hφc⟩
  have hsub : F ⊆ K := fun _ hx => hx.1
  have hp : 1 ≤ affineDim ({a, b} : Set E) :=
    dim_pos_pair3 (by simp) (by simp) hab
  have hlt : affineDim ({a, b} : Set E) < affineDim F := by
    apply dim_lt_of_height3 (f := t) (c := t a) (x := a) (y := c)
      _ ⟨a, hFa⟩ _ hFa hFc htac
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hFa
      · exact hFb
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact htab.symm
  have hupper : affineDim F < affineDim K :=
    dim_lt_of_height3 hsub ⟨a, ha.1⟩ φ (c := 0) (fun _ hx => hx.2)
      ha.1 hdv.1 (by linarith)
  have hproper : F ≠ K := by
    intro h
    rw [h] at hupper
    exact lt_irrefl _ hupper
  have hnn' := affine_nonneg_vertices3 hPoly φ hnn
  have hfacet : IsFacet K F :=
    ⟨hsub, ⟨a, hFa⟩, hproper, ⟨φ, hnn', rfl⟩, by omega⟩
  exact h3 F hfacet φ hnn' rfl

private lemma four_values3 {S : Set ℝ} (hfin : S.Finite) (hcard : S.ncard ≤ 3)
    {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  classical
  let T : Finset ℝ := {a, b, c, d}
  have hsub : (T : Set ℝ) ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle := (Set.ncard_le_ncard hsub hfin).trans hcard
  rw [Set.ncard_coe_finset] at hle
  have hT : T.card = 4 := by
    simp [T, hab, hac, had, hbc, hbd, hcd]
  omega

private lemma three_values3 {K : Set E} (hPoly : IsPolytope K)
    (φ : E →ᵃ[ℝ] ℝ) (hcard : (φ '' verts3 K).ncard ≤ 3)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hz : (0 : ℝ) ∈ φ '' verts3 K) (hs : s ∈ φ '' verts3 K)
    (ho : (1 : ℝ) ∈ φ '' verts3 K) :
    ∀ x, IsVertex K x → φ x = 0 ∨ φ x = s ∨ φ x = 1 := by
  intro x hx
  by_cases h0 : φ x = 0
  · exact Or.inl h0
  by_cases hmid : φ x = s
  · exact Or.inr (Or.inl hmid)
  by_cases h1 : φ x = 1
  · exact Or.inr (Or.inr h1)
  exact (four_values3 ((finite_verts3 hPoly).image φ) hcard
    hz hs ho ⟨x, hx, rfl⟩ hs0.ne (by norm_num) (Ne.symm h0)
    hs1.ne (Ne.symm hmid) (Ne.symm h1)).elim

private lemma height_levels3 {K : Set E} (hPoly : IsPolytope K)
    (h3 : IsThreeLevel K) {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ x, IsVertex K x → t x = 0 ∨ t x = s ∨ t x = 1 := by
  have hnn : ∀ x ∈ K, 0 ≤ t x :=
    fun _ hx => (height_bounds3 ht.image hx).1
  have hcard : (t '' verts3 K).ncard ≤ 3 :=
    h3 _ ht.facet t hnn rfl
  obtain ⟨a, ha⟩ := vertex_nonempty3 ht.triangle.1 ht.facet.2.1
  have ha' : a ∈ row3 K t 0 := by
    rw [← base_vertices3 ht]
    exact ha
  obtain ⟨b, hb⟩ := opposite_vertex3 hPoly ht.image
  by_cases hmid : ∃ x, IsVertex K x ∧ 0 < t x ∧ t x < 1
  · obtain ⟨x, hx, h0, h1⟩ := hmid
    exact ⟨t x, h0, h1, three_values3 hPoly t hcard h0 h1
      ⟨a, ha'.1, ha'.2⟩ ⟨x, hx, rfl⟩ ⟨b, hb.1, hb.2⟩⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro x hx
    obtain ⟨hl, hu⟩ := height_bounds3 ht.image hx.1
    by_cases h0 : t x = 0
    · exact Or.inl h0
    by_cases h1 : t x = 1
    · exact Or.inr (Or.inr h1)
    exact (hmid ⟨x, hx, lt_of_le_of_ne hl (Ne.symm h0),
      lt_of_le_of_ne hu h1⟩).elim

private lemma cover_card3 {α : Type*} {A B C D : Set α}
    (hB : B.Finite) (hC : C.Finite) (hD : D.Finite)
    (hsub : A ⊆ B ∪ C ∪ D) :
    A.ncard ≤ B.ncard + C.ncard + D.ncard := by
  exact (Set.ncard_le_ncard hsub ((hB.union hC).union hD)).trans
    ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _))

private lemma cover_card_two3 {α : Type*} {A B C : Set α}
    (hB : B.Finite) (hC : C.Finite) (hsub : A ⊆ B ∪ C) :
    A.ncard ≤ B.ncard + C.ncard :=
  (Set.ncard_le_ncard hsub (hB.union hC)).trans (Set.ncard_union_le _ _)

private lemma two_members3 {α : Type*} {A : Set α} (h : 2 ≤ A.ncard) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨x, hx⟩ := hne
    by_contra! hn
    have hs : A ⊆ {x} := by
      intro y hy
      exact Set.mem_singleton_iff.mpr (hn y hy x hx)
    have hc := Set.ncard_le_ncard hs (Set.finite_singleton x)
    rw [Set.ncard_singleton] at hc
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty] at h
    omega

private lemma card_pos_member3 {α : Type*} {A : Set α} (h : 1 ≤ A.ncard) :
    A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty] at h
  omega

private lemma four_members3 {α : Type*} {A : Set α} (hfin : A.Finite)
    {a b c d : α} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ A.ncard := by
  classical
  let T : Finset α := {a, b, c, d}
  have hsub : (T : Set α) ⊆ A := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hle
  have hT : T.card = 4 := by simp [T, hab, hac, had, hbc, hbd, hcd]
  omega

private def exceptional3 (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x | IsVertex K x ∧ 0 < t x ∧ t x < 1 ∧
    ∃ F : Set E, IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
      ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 0 ∧ t v = 0}

private lemma descending_endpoint3 {K : Set E} {t : E →ᵃ[ℝ] ℝ}
    (hnn : ∀ z ∈ K, 0 ≤ t z) {y w : E}
    (hy : t y = 0) (hp : DescendingEdgePath K t y w) : w = y := by
  cases hp with
  | refl => rfl
  | @step x z w hxz hlt hp =>
    have h := hnn z hxz.2.1.1
    linarith

private lemma nonexception_transfer3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x : E} (hx : IsVertex K x) (hx0 : 0 < t x) (hx1 : t x < 1)
    (hgood : x ∉ exceptional3 K t) :
    ∃ u, IsVertex (base3 K t) u ∧
      ∀ v, IlluminatesBy (base3 K t) v u → IlluminatesBy K v x := by
  classical
  let N := {u : E | IsEdgeNeighbor K x u ∧ t u = 0}
  let T := {F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
    ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 0 ∧ t v = 0}
  have hT : T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro F hF
    exact hgood ⟨hx, hx0, hx1, F, hF⟩
  have hN : N.ncard ≤ 1 := by
    have h := (lemma_6_1_vertex_charges hPoly (by omega) h3 t ht.image
      ht.facet hx hx0 hx1).1
    change N.ncard ≤ T.ncard + 1 at h
    simpa [hT] using h
  have hNfin : N.Finite :=
    (finite_verts3 hPoly).subset (fun _ hu => hu.1.2.1)
  have huniq : ∀ u ∈ N, ∀ v ∈ N, u = v := by
    intro u hu v hv
    by_contra hne
    have hs : ({u, v} : Set E) ⊆ N := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hs hNfin
    have hc : ({u, v} : Set E).ncard = 2 := by simp [hne]
    omega
  have hnn : ∀ z ∈ K, 0 ≤ t z := fun _ hz => (height_bounds3 ht.image hz).1
  have hmin : minFace K t = base3 K t := by
    obtain ⟨a, ha, hta⟩ := (height_ends3 ht.image).1
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, le_antisymm ((hz.2 a ha).trans_eq hta) (hnn z hz.1)⟩
    · intro hz
      exact ⟨hz.1, fun y hy => hz.2.symm ▸ hnn y hy⟩
  obtain ⟨s, hs0, hs1, hs⟩ := height_levels3 hPoly h3 ht
  have hxs : t x = s := by
    rcases hs x hx with h | h | h
    · linarith
    · exact h
    · linarith
  have hpath : ∀ w, IsVertex (base3 K t) w →
      DescendingEdgePath K t x w → w ∈ N := by
    intro w hw hp
    cases hp with
    | refl =>
      have h := hw.1.2
      linarith
    | @step x y w hxy hlt hp =>
      have hy0 : t y = 0 := by
        rcases hs y hxy.2.1 with h | h | h
        · exact h
        · linarith
        · linarith
      have he := descending_endpoint3 hnn hy0 hp
      subst w
      exact ⟨hxy, hy0⟩
  have hex : ∃ u, IsVertex (base3 K t) u ∧
      ∀ w, IsVertex (base3 K t) w → DescendingEdgePath K t x w → w = u := by
    by_cases hne : N.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have huV : IsVertex (base3 K t) u :=
        vertex_face3 ht.facet.1 hu.1.2.1 ⟨hu.1.2.1.1, hu.2⟩
      exact ⟨u, huV, fun w hw hp => huniq w (hpath w hw hp) u hu⟩
    · obtain ⟨u, hu⟩ := vertex_nonempty3 ht.triangle.1 ht.facet.2.1
      exact ⟨u, hu, fun w hw hp => (hne ⟨w, hpath w hw hp⟩).elim⟩
  obtain ⟨u, hu, huuniq⟩ := hex
  obtain ⟨b, hb, htb⟩ := (height_ends3 ht.image).2
  have hmax : ∃ y ∈ K, t x < t y := ⟨b, hb, by linarith⟩
  have hA0 : ∀ z ∈ minFace K t, t z = 0 := by
    rw [hmin]
    exact fun _ hz => hz.2
  have hu' : IsVertex (minFace K t) u := by rwa [hmin]
  have huuniq' : ∀ w, IsVertex (minFace K t) w →
      DescendingEdgePath K t x w → w = u := by
    rw [hmin]
    exact huuniq
  have htransfer := (lemma_2_5_part1 hPoly (by omega) t hnn hA0
    hx hx0 hmax hu' huuniq').2
  rw [hmin] at htransfer
  exact ⟨u, hu, htransfer ht.facet⟩

private lemma finite_lights3 {K : Set E} (hK : IsConvexBody K)
    (S : Set E) (hfin : S.Finite) :
    ∃ V : Finset E, V.card ≤ S.ncard ∧ IlluminatesSet K (V : Set E) S := by
  classical
  obtain ⟨z, hz⟩ := hK.intrinsicInterior_nonempty
  let V := hfin.toFinset.image (fun x => z - x)
  refine ⟨V, ?_, ?_⟩
  · have h := Finset.card_image_le (s := hfin.toFinset) (f := fun x => z - x)
    have he : hfin.toFinset.card = S.ncard := by
      rw [← Set.ncard_coe_finset, show (hfin.toFinset : Set E) = S by simp]
    exact h.trans he.le
  · intro x hx
    exact ⟨z - x, Finset.mem_image.mpr
      ⟨x, by simpa using hx, rfl⟩, illuminatesBy_of_mem_intrinsicInterior hz⟩

private lemma base_lights3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) :
    ∃ W : Finset E, W.card ≤ 3 ∧
      ∀ x, IsVertex K x → t x ≠ 1 → x ∉ exceptional3 K t →
        ∃ v ∈ W, IlluminatesBy K v x := by
  classical
  let B := base3 K t
  let S := {x | IsVertex K x ∧ 0 < t x ∧ t x < 1 ∧ x ∉ exceptional3 K t}
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  have hB : IsConvexBody B := ht.triangle.1.isConvexBody ht.facet.2.1
  obtain ⟨V, hVc, hV⟩ := finite_lights3 hB (verts3 B) (finite_verts3 ht.triangle.1)
  have hVc' : V.card ≤ 3 := by
    exact hVc.trans (le_of_eq ht.triangle.2.2)
  have hVB : Illuminates B (V : Set E) :=
    illuminates_of_vertices ht.triangle.1 (fun x hx => hV x hx)
  have hSfin : S.Finite := (finite_verts3 hPoly).subset (fun _ hx => hx.1)
  have hSfront : S ⊆ intrinsicFrontier ℝ K :=
    fun _ hx => vertex_frontier3 hPoly (by omega) hx.1
  have hVS : IlluminatesSet K (V : Set E) S := by
    intro x hx
    obtain ⟨u, hu, htransfer⟩ :=
      nonexception_transfer3 hPoly hd h3 ht hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    obtain ⟨v, hv, hvu⟩ := hV u hu
    exact ⟨v, hv, htransfer v hvu⟩
  have hExpo : IsExposedFace K B :=
    ⟨ht.facet.1, ht.facet.2.1, ht.facet.2.2.2.1⟩
  obtain ⟨W, hWc, hWB, hWS⟩ := lemma_2_2 hK hExpo
    (ends_frontier3 hPoly ht.image).1 hSfin.isCompact hSfront
    (Or.inl ⟨by have hB2 : affineDim B = 2 := ht.triangle.2.1; omega, hVB⟩) hVS
  refine ⟨W, hWc.trans hVc', ?_⟩
  intro x hx hx1 hgood
  obtain ⟨hl, hu⟩ := height_bounds3 ht.image hx.1
  by_cases h0 : t x = 0
  · exact hWB x ⟨hx.1, h0⟩
  · exact hWS x ⟨hx, lt_of_le_of_ne hl (Ne.symm h0),
      lt_of_le_of_ne hu hx1, hgood⟩

private lemma affine_diff3 (f : E →ᵃ[ℝ] ℝ) (x y : E) :
    f.linear (x - y) = f x - f y := by
  apply eq_sub_iff_add_eq.mpr
  simpa [vadd_eq_add] using (f.map_vadd y (x - y)).symm

private noncomputable def cut3 (W : Submodule ℝ E) (f : E →ᵃ[ℝ] ℝ) :
    Submodule ℝ E :=
  W ⊓ LinearMap.ker f.linear

private lemma cut_drop3 {W : Submodule ℝ E} (f : E →ᵃ[ℝ] ℝ)
    {v : E} (hv : v ∈ W) (hne : f.linear v ≠ 0) :
    Module.finrank ℝ (cut3 W f) < Module.finrank ℝ W := by
  by_contra! hle
  have he : cut3 W f = W :=
    Submodule.eq_of_le_of_finrank_le (show cut3 W f ≤ W from inf_le_left) hle
  have hmem : v ∈ cut3 W f := by rwa [he]
  exact hne hmem.2

private lemma span_cut3 {A : Set E} {W : Submodule ℝ E}
    (hsub : vectorSpan ℝ A ≤ W) (f : E →ᵃ[ℝ] ℝ)
    {c : ℝ} (hc : ∀ x ∈ A, f x = c) :
    vectorSpan ℝ A ≤ cut3 W f := by
  intro v hv
  exact ⟨hsub hv, affineMap_linear_eq_zero_of_const_on hc v hv⟩

private lemma first_cut3 {K : Set E} (hd : affineDim K = 3)
    {t : E →ᵃ[ℝ] ℝ} (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    Module.finrank ℝ (cut3 (vectorSpan ℝ K) t) ≤ 2 := by
  obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := height_ends3 ht
  have hv : b - a ∈ vectorSpan ℝ K :=
    sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hb) (subset_affineSpan ℝ K ha)
  have hlt := cut_drop3 t hv (by rw [affine_diff3, hta, htb]; norm_num)
  change Module.finrank ℝ (vectorSpan ℝ K) = 3 at hd
  omega

private lemma no_between3 {K : Set E} {a b c : E}
    (ha : IsVertex K a) (hb : IsVertex K b) (hc : IsVertex K c)
    (hba : b ≠ a) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : r • b + s • c = (r + s) • a) : False := by
  have hpos : 0 < r + s := add_pos hr hs
  have hseg : a ∈ openSegment ℝ b c := by
    refine ⟨r / (r + s), s / (r + s), div_pos hr hpos, div_pos hs hpos,
      ?_, ?_⟩
    · rw [← add_div, div_self hpos.ne']
    · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul,
        ← smul_add, he, inv_smul_smul₀ hpos.ne']
  exact hba (ha.2 hb.1 hc.1 hseg)

private lemma line_card3 {K A : Set E}
    (hvert : ∀ x ∈ A, IsVertex K x) (hd : affineDim A ≤ 1) :
    A.ncard ≤ 2 := by
  classical
  by_contra! hlarge
  obtain ⟨a, ha, b, hb, hab⟩ := two_members3 (A := A) (by omega)
  have hv : b - a ∈ vectorSpan ℝ A :=
    sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ A hb) (subset_affineSpan ℝ A ha)
  let W := Submodule.span ℝ ({b - a} : Set E)
  have hw : b - a ∈ W := Submodule.subset_span (by simp)
  have hn : (⟨b - a, hw⟩ : W) ≠ 0 := by
    intro he
    exact hab (sub_eq_zero.mp (congrArg Subtype.val he)).symm
  letI : Nontrivial W := ⟨⟨_, _, hn⟩⟩
  have hwpos : 1 ≤ Module.finrank ℝ W := Module.finrank_pos
  have hle : W ≤ vectorSpan ℝ A := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rwa [hx]
  have heq : W = vectorSpan ℝ A :=
    Submodule.eq_of_le_of_finrank_le hle (hd.trans hwpos)
  have hsub : A ⊆ ({a, b} : Set E) := by
    intro c hc
    by_cases hca : c = a
    · simp [hca]
    by_cases hcb : c = b
    · simp [hcb]
    have hv' : c - a ∈ W := by
      rw [heq]
      exact sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ A hc) (subset_affineSpan ℝ A ha)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
    have he : c = r • (b - a) + a := sub_eq_iff_eq_add.mp hr.symm
    have ha' := hvert a ha
    have hb' := hvert b hb
    have hc' := hvert c hc
    exfalso
    rcases lt_trichotomy r 0 with hneg | hz | hpos
    · apply no_between3 ha' hc' hb' hca (r := 1) (s := -r)
        (by norm_num) (by linarith)
      rw [he]
      module
    · rw [hz, zero_smul, zero_add] at he
      exact hca he
    · rcases lt_trichotomy r 1 with hlt | hone | hgt
      · apply no_between3 hc' hb' ha' (Ne.symm hcb)
          (r := r) (s := 1 - r) hpos (by linarith)
        rw [he]
        module
      · rw [hone, one_smul, sub_add_cancel] at he
        exact hcb he
      · apply no_between3 hb' hc' ha' hcb
          (r := 1) (s := r - 1) (by norm_num) (by linarith)
        rw [he]
        module
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_singleton b).insert a)
  have hp : ({a, b} : Set E).ncard = 2 := by simp [hab]
  omega

private lemma horizontal_interior3 {K : Set E} (hK : IsConvexBody K)
    {t : E →ᵃ[ℝ] ℝ} (ht : t '' K = Set.Icc (0 : ℝ) 1)
    {x : E} (hx0 : 0 < t x) (hx1 : t x < 1) :
    ∃ z ∈ intrinsicInterior ℝ K, t z = t x := by
  obtain ⟨z, hz⟩ := hK.intrinsicInterior_nonempty
  obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := height_ends3 ht
  have hmove : ∀ y ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      r * (t z - t y) + t y = t x →
      ∃ w ∈ intrinsicInterior ℝ K, t w = t x := by
    intro y hy r hr hr1 he
    have hz' : y + (1 : ℝ) • (z - y) ∈ intrinsicInterior ℝ K := by
      simpa using hz
    refine ⟨y + r • (z - y),
      illuminatesBy_mono hK.1 hy zero_lt_one hz' hr hr1, ?_⟩
    have hm : t (y + r • (z - y)) = t.linear (r • (z - y)) + t y := by
      simpa [vadd_eq_add, add_comm] using t.map_vadd y (r • (z - y))
    rw [hm, map_smul, smul_eq_mul, affine_diff3]
    exact he
  rcases lt_trichotomy (t z) (t x) with hlt | he | hgt
  · have hden : 0 < 1 - t z := by linarith
    apply hmove b hb ((1 - t x) / (1 - t z))
      (div_pos (by linarith) hden) ((div_le_iff₀ hden).mpr (by linarith))
    rw [htb]
    have he' := div_mul_cancel₀ (1 - t x) hden.ne'
    linarith
  · exact ⟨z, hz, he⟩
  · have hden : 0 < t z := hx0.trans hgt
    apply hmove a ha (t x / t z) (div_pos hx0 hden)
      ((div_le_iff₀ hden).mpr (by linarith))
    rw [hta, sub_zero, add_zero, div_mul_cancel₀ _ hden.ne']

private lemma square_lights3 {C : Set E} (hC : IsPolytope C)
    (e : (Fin 2 → ℝ) →ᵃ[ℝ] E) (he : Function.Injective e)
    (heC : e '' unitCube 2 = C)
    (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) :
    ∃ V : Finset E, V.card ≤ 4 ∧ Illuminates C (V : Set E) ∧ e.linear w ∈ V := by
  classical
  let d : (Fin 2 → Bool) → Fin 2 → ℝ :=
    fun s i => if s i then |w i| else -|w i|
  let V := Finset.univ.image (fun s : Fin 2 → Bool => e.linear (d s))
  refine ⟨V, ?_, ?_, ?_⟩
  · have hc := Finset.card_image_le
      (s := (Finset.univ : Finset (Fin 2 → Bool)))
      (f := fun s => e.linear (d s))
    simpa [V, Fintype.card_fun] using hc
  · intro x hx
    rw [intrinsicFrontier_eq_sdiff hC.isClosed] at hx
    have hxC := hx.1
    rw [← heC] at hxC
    obtain ⟨u, hu, rfl⟩ := hxC
    let s : Fin 2 → Bool := fun i => decide (u i ≤ 1 / 2)
    refine ⟨e.linear (d s), Finset.mem_image.mpr
      ⟨s, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [← heC]
    apply illuminatesBy_image_of_injOn_forward e he.injOn
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin 2)) (fun i => |w i|) Finset.univ_nonempty
    let r : ℝ := 1 / (2 * (|w j| + 1))
    have hden : 0 < 2 * (|w j| + 1) := by positivity
    have hr : 0 < r := div_pos zero_lt_one hden
    refine ⟨r, hr, ?_⟩
    rw [intrinsicInterior_unitCube]
    intro i
    have hi : |w i| ≤ |w j| := hj i (Finset.mem_univ _)
    have hpos : 0 < r * |w i| := mul_pos hr (abs_pos.mpr (hw i))
    have hsmall : r * |w i| < 1 / 2 := by
      dsimp [r]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      linarith
    have hui : 0 ≤ u i ∧ u i ≤ 1 := hu i
    change 0 < u i + r * d s i ∧ u i + r * d s i < 1
    by_cases h : u i ≤ 1 / 2
    · have hdi : d s i = |w i| := by
        simp only [d, s, decide_eq_true_eq, if_pos h]
      rw [hdi]
      constructor <;> linarith
    · have hdi : d s i = -|w i| := by
        simp only [d, s, decide_eq_true_eq, if_neg h]
      rw [hdi, mul_neg]
      constructor <;> linarith
  · let s : Fin 2 → Bool := fun i => decide (0 < w i)
    have hd : d s = w := by
      funext i
      rcases lt_or_gt_of_ne (hw i) with hn | hp
      · simp [d, s, hn.not_gt, abs_of_neg hn]
      · simp [d, s, hp, abs_of_pos hp]
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, by rw [hd]⟩

private lemma square_horizontal3 {K : Set E} (hK : IsConvexBody K)
    (hd : affineDim K = 3)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    (hdC : affineDim (opposite3 K t) = 2)
    (e : (Fin 2 → ℝ) →ᵃ[ℝ] E)
    (heC : e '' unitCube 2 = opposite3 K t)
    {x : E} (hx : x ∈ exceptional3 K t) :
    ∃ w : Fin 2 → ℝ, (∀ i, w i ≠ 0) ∧ IlluminatesBy K (e.linear w) x := by
  classical
  let C := opposite3 K t
  obtain ⟨z, hz, htz⟩ := horizontal_interior3 hK ht.image hx.2.1 hx.2.2.1
  have hsub : vectorSpan ℝ C ≤ cut3 (vectorSpan ℝ K) t :=
    span_cut3 (vectorSpan_mono ℝ (show C ⊆ K from fun _ hy => hy.1))
      t (c := 1) (fun _ hy => hy.2)
  have heq : vectorSpan ℝ C = cut3 (vectorSpan ℝ K) t := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    have hle := first_cut3 hd ht.image
    exact hle.trans (le_of_eq hdC.symm)
  have hdir : z - x ∈ vectorSpan ℝ C := by
    rw [heq]
    refine ⟨sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K (intrinsicInterior_subset hz))
      (subset_affineSpan ℝ K hx.1.1), ?_⟩
    change t.linear (z - x) = 0
    rw [affine_diff3, htz, sub_self]
  have hrange : vectorSpan ℝ C = LinearMap.range e.linear := by
    change vectorSpan ℝ (opposite3 K t) = _
    rw [← heC, ← AffineMap.map_vectorSpan]
    ext v
    constructor
    · intro hv
      obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp hv
      exact ⟨w, hw⟩
    · rintro ⟨w, rfl⟩
      exact Submodule.mem_map.mpr ⟨w, by rw [vectorSpan_unitCube]; trivial, rfl⟩
  rw [hrange] at hdir
  obtain ⟨u, hu⟩ := hdir
  let v : Fin 2 → ℝ := fun i => if u i = 0 then 1 else 0
  have hv : e.linear v ∈ vectorSpan ℝ K := by
    apply (show vectorSpan ℝ C ≤ vectorSpan ℝ K from
      vectorSpan_mono ℝ (fun _ hy => hy.1))
    rw [hrange]
    exact ⟨v, rfl⟩
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_forall_add_smul_mem_intrinsicInterior hz hv
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrd : |r| < δ := by rw [abs_of_pos hr]; dsimp [r]; linarith
  refine ⟨u + r • v, ?_, ?_⟩
  · intro i
    change u i + r * v i ≠ 0
    by_cases hi : u i = 0
    · simp [v, hi, hr.ne']
    · simp [v, hi]
  · have he : e.linear (u + r • v) = z + r • e.linear v - x := by
      rw [map_add, map_smul, hu]
      module
    rw [he]
    exact illuminatesBy_of_mem_intrinsicInterior (hsmall r hrd)

private lemma opposite_lights_box3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    (hcase : affineDim (opposite3 K t) < 2 ∨ IsParallelotope (opposite3 K t))
    (hexc : (exceptional3 K t).ncard ≤ 1) :
    ∃ V : Finset E, V.card ≤ 4 ∧
      IlluminatesSet K (V : Set E) (opposite3 K t ∪ exceptional3 K t) := by
  classical
  let C := opposite3 K t
  let X := exceptional3 K t
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  have hC : IsExposedFace K C := opposite_exposed3 ht.image
  have hCP : IsPolytope C := hC.isPolytope hPoly
  have hCB := hCP.isConvexBody hC.2.1
  have hfin : X.Finite := (finite_verts3 hPoly).subset (fun _ hx => hx.1)
  have hfront : X ⊆ intrinsicFrontier ℝ K :=
    fun _ hx => vertex_frontier3 hPoly (by omega) hx.1
  have hex : ∃ V : Finset E, V.card ≤ 4 ∧ Illuminates C (V : Set E) ∧
      IlluminatesSet K (V : Set E) X := by
    by_cases hlow : affineDim C < 2
    · have hdim : affineDim (verts3 C) ≤ 1 := by
        have hle : affineDim (verts3 C) ≤ affineDim C :=
          Submodule.finrank_mono
            (vectorSpan_mono ℝ (show verts3 C ⊆ C from fun _ hx => hx.1))
        omega
      have hc := line_card3 (K := C) (A := verts3 C) (fun _ hx => hx) hdim
      obtain ⟨V, hVc, hV⟩ := finite_lights3 hCB _ (finite_verts3 hCP)
      obtain ⟨U, hUc, hU⟩ := finite_lights3 hK X hfin
      change X.ncard ≤ 1 at hexc
      refine ⟨V ∪ U, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
      · apply illuminates_of_vertices hCP
        intro y hy
        obtain ⟨v, hv, hvy⟩ := hV y hy
        exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvy⟩
      · intro y hy
        obtain ⟨v, hv, hvy⟩ := hU y hy
        exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvy⟩
    · obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := height_ends3 ht.image
      have hlt : affineDim C < affineDim K :=
        dim_lt_of_height3 hC.1 hK.2.2 t (c := 1) (fun _ hy => hy.2)
          ha hb (by linarith)
      have hdC : affineDim C = 2 := by omega
      have hpar : IsParallelotope C := hcase.resolve_left hlow
      unfold IsParallelotope at hpar
      rw [hdC] at hpar
      obtain ⟨e, he, heC⟩ := hpar
      by_cases hne : X.Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨w, hw, hwx⟩ := square_horizontal3 hK hd ht hdC e heC hx
        obtain ⟨V, hVc, hV, hwV⟩ := square_lights3 hCP e he heC w hw
        refine ⟨V, hVc, hV, ?_⟩
        intro y hy
        have hyx : y = x := by
          by_contra hn
          have hs : ({y, x} : Set E) ⊆ X := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl <;> assumption
          have hle := Set.ncard_le_ncard hs hfin
          have hc : ({y, x} : Set E).ncard = 2 := by simp [hn]
          change X.ncard ≤ 1 at hexc
          omega
        subst y
        exact ⟨e.linear w, hwV, hwx⟩
      · obtain ⟨V, hVc, hV, _⟩ :=
          square_lights3 hCP e he heC (fun _ => 1) (fun _ => one_ne_zero)
        exact ⟨V, hVc, hV, fun y hy => (hne ⟨y, hy⟩).elim⟩
  by_cases hC0 : affineDim C = 0
  · obtain ⟨c0, hc0⟩ := hC.2.1
    have hCsub : C ⊆ ({c0} : Set E) := fun z hz => by
      by_contra hne
      have h1 : 1 ≤ affineDim C := by
        have hle := Submodule.finrank_mono (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (show z - c0 ∈ vectorSpan ℝ C from vsub_mem_vectorSpan ℝ hz hc0)))
        rw [finrank_span_singleton (sub_ne_zero.mpr hne)] at hle
        exact hle
      omega
    have hCfin : C.Finite := (Set.finite_singleton c0).subset hCsub
    have hCcard : C.ncard ≤ 1 := (Set.ncard_le_ncard hCsub (Set.finite_singleton c0)).trans (by simp)
    obtain ⟨W, hWc, hW⟩ := finite_lights3 hK (C ∪ X) (hCfin.union hfin)
    have hUcard : (C ∪ X).ncard ≤ C.ncard + X.ncard := Set.ncard_union_le C X
    change X.ncard ≤ 1 at hexc
    exact ⟨W, by omega, hW⟩
  obtain ⟨V, hVc, hV, hVX⟩ := hex
  obtain ⟨W, hWc, hWC, hWX⟩ := lemma_2_2 hK hC
    (ends_frontier3 hPoly ht.image).2 hfin.isCompact hfront
    (Or.inl ⟨by change 1 ≤ affineDim C; omega, hV⟩) hVX
  refine ⟨W, hWc.trans hVc, ?_⟩
  intro y hy
  rcases hy with hy | hy
  · exact hWC y hy
  · exact hWX y hy

private lemma opposite_lights3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    (hexc : (exceptional3 K t).ncard ≤ 1) :
    ∃ V : Finset E, V.card ≤ 4 ∧
      IlluminatesSet K (V : Set E) (opposite3 K t ∪ exceptional3 K t) := by
  classical
  let C := opposite3 K t
  have hC := opposite_exposed3 ht.image
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := height_ends3 ht.image
  have hdim : affineDim C < affineDim K :=
    dim_lt_of_height3 hC.1 hK.2.2 t (c := 1) (fun _ hx => hx.2)
      ha hb (by linarith)
  by_cases hsmall : affineDim C < 2
  · exact opposite_lights_box3 hPoly hd ht (Or.inl hsmall) hexc
  by_cases hpar : IsParallelotope C
  · exact opposite_lights_box3 hPoly hd ht (Or.inr hpar) hexc
  have hdC : affineDim C = 2 := by omega
  have hCP : IsPolytope C := hC.isPolytope hPoly
  have hCB := hCP.isConvexBody hC.2.1
  have hle := lemma_2_1 hCP hdC hpar
  obtain ⟨V, hVc, hV⟩ :=
    exists_finset_illuminates_of_illuminationNumber hCB (by omega)
  have hS : IlluminatesSet K (V : Set E) (∅ : Set E) := by
    intro x hx
    exact hx.elim
  obtain ⟨W, hWc, hW, _⟩ := lemma_2_2 hK hC
    (ends_frontier3 hPoly ht.image).2 isCompact_empty (Set.empty_subset _)
    (Or.inl ⟨by change 1 ≤ affineDim C; omega, hV⟩) hS
  have hfin : (exceptional3 K t).Finite :=
    (finite_verts3 hPoly).subset (fun _ hx => hx.1)
  obtain ⟨U, hUc, hU⟩ := finite_lights3 hK _ hfin
  refine ⟨W ∪ U, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by omega)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨v, hv, hvx⟩ := hW x hx
      exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvx⟩
    · obtain ⟨v, hv, hvx⟩ := hU x hx
      exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvx⟩

private lemma two_exceptions3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (h8 : 8 ≤ illuminationNumber K)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) :
    2 ≤ (exceptional3 K t).ncard := by
  classical
  by_contra! h
  obtain ⟨V, hVc, hV⟩ := base_lights3 hPoly hd h3 ht
  obtain ⟨W, hWc, hW⟩ := opposite_lights3 hPoly hd ht (by omega)
  have hill : Illuminates K ((V ∪ W : Finset E) : Set E) := by
    apply illuminates_of_vertices hPoly
    intro x hx
    by_cases hcase : x ∈ opposite3 K t ∪ exceptional3 K t
    · obtain ⟨v, hv, hvx⟩ := hW x hcase
      exact ⟨v, Finset.mem_union.mpr (Or.inr hv), hvx⟩
    · have hx1 : t x ≠ 1 := fun he => hcase (Or.inl ⟨hx.1, he⟩)
      have hxg : x ∉ exceptional3 K t := fun he => hcase (Or.inr he)
      obtain ⟨v, hv, hvx⟩ := hV x hx hx1 hxg
      exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvx⟩
  have hK := hPoly.isConvexBody (nonempty_of_one_le_affineDim (by omega))
  have hle := illuminationNumber_le_of_illuminates
    (hK.intrinsicFrontier_nonempty (by omega)) hill
  have hc := Finset.card_union_le V W
  omega

private def cell3 (K : Set E) (t f : E →ᵃ[ℝ] ℝ) (a b : ℝ) : Set E :=
  {x ∈ row3 K t a | f x = b}

private lemma finite_cell3 {K : Set E} (hPoly : IsPolytope K)
    (t f : E →ᵃ[ℝ] ℝ) (a b : ℝ) : (cell3 K t f a b).Finite :=
  (finite_row3 hPoly t a).subset (fun _ hx => hx.1)

private structure Adjacent3 (K : Set E) (t f : E →ᵃ[ℝ] ℝ) : Prop where
  triangle : TriangleHeight3 K f
  middle_zero : ∃ x, IsVertex K x ∧ 0 < t x ∧ t x < 1 ∧ f x = 0
  positive : ∀ x ∈ row3 K t 1, 0 < f x
  single_zero : ∀ a : ℝ, 0 < a → (cell3 K t f a 0).ncard ≤ 1
  line_bound : ∀ a b : ℝ, (cell3 K t f a b).ncard ≤ 2

private structure Grid3 (K : Set E) (t f g : E →ᵃ[ℝ] ℝ) : Prop where
  first : Adjacent3 K t f
  second : Adjacent3 K t g
  origin : ∃ x ∈ row3 K t 0, f x = 0 ∧ g x = 0
  first_axis : ∃ x ∈ row3 K t 0, 0 < f x ∧ g x = 0
  second_axis : ∃ x ∈ row3 K t 0, f x = 0 ∧ 0 < g x
  injective : ∀ x y, IsVertex K x → IsVertex K y →
    t x = t y → f x = f y → g x = g y → x = y

private structure Side3 (K : Set E) (t f : E →ᵃ[ℝ] ℝ) (x : E) : Prop where
  triangle : TriangleHeight3 K f
  vertex : IsVertex K x
  middle : 0 < t x ∧ t x < 1
  zero : f x = 0
  edge : ∃ a ∈ row3 K t 0, ∃ b ∈ row3 K t 0,
    a ≠ b ∧ f a = 0 ∧ f b = 0
  axis : ∃ p ∈ row3 K t 0, 0 < f p
  only : ∀ z, IsVertex K z → 0 < t z → f z = 0 → z = x

private lemma side_of_exception3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x : E} (hx : x ∈ exceptional3 K t) :
    ∃ f : E →ᵃ[ℝ] ℝ, Side3 K t f x := by
  classical
  obtain ⟨hxV, hx0, hx1, F, hF, htri, hxF, u, v, huv, hu, hv, htu, htv⟩ := hx
  obtain ⟨f, hf, he⟩ := normalize_triangle3 hPoly hd hF htri
  have hx' : x ∈ base3 K f := by rwa [he]
  have hu' : u ∈ base3 K f := by rwa [he]
  have hv' : v ∈ base3 K f := by rwa [he]
  let G := {z ∈ base3 K f | t z = 0}
  have huG : u ∈ G := ⟨hu', htu⟩
  have hvG : v ∈ G := ⟨hv', htv⟩
  have hG : IsExposedFace (base3 K f) G :=
    ⟨fun _ hz => hz.1, ⟨u, huG⟩, t,
      fun _ hz => (height_bounds3 ht.image hz.1).1, rfl⟩
  have hGP : IsPolytope G := hG.isPolytope hf.triangle.1
  have hFK : IsExposedFace K (base3 K f) :=
    ⟨hf.facet.1, hf.facet.2.1, hf.facet.2.2.2.1⟩
  have hGK := IsExposedFace.trans hPoly hFK hG
  obtain ⟨a, ha⟩ := vertex_nonempty3 hGP hG.2.1
  have hbex : ∃ b ∈ verts3 G, a ≠ b := by
    by_contra! hall
    have hsub : verts3 G ⊆ ({a} : Set E) := by
      intro z hz
      exact Set.mem_singleton_iff.mpr (hall z hz).symm
    have hsg : G ⊆ ({a} : Set E) := by
      have heG : G = convexHull ℝ (verts3 G) := hGP.eq_convexHull_extremePoints
      rw [heG]
      exact convexHull_min hsub (convex_singleton a)
    exact huv ((Set.mem_singleton_iff.mp (hsg huG)).trans
      (Set.mem_singleton_iff.mp (hsg hvG)).symm)
  obtain ⟨b, hb, hab⟩ := hbex
  have haV : IsVertex K a := hGK.isVertex_of_isVertex ha
  have hbV : IsVertex K b := hGK.isVertex_of_isVertex hb
  have hta : t a = 0 := ha.1.2
  have htb : t b = 0 := hb.1.2
  have hfa : f a = 0 := ha.1.1.2
  have hfb : f b = 0 := hb.1.1.2
  have hfx : f x = 0 := hx'.2
  have haxis : ∃ p ∈ row3 K t 0, 0 < f p := by
    by_contra! hall
    have hbound : ∀ z ∈ base3 K t, f z ≤ 0 := by
      apply affine_bound_vertices3 ht.triangle.1
      intro z hz
      apply hall z
      rw [← base_vertices3 ht]
      exact hz
    have hsub : base3 K t ⊆ base3 K f := by
      intro z hz
      exact ⟨hz.1, le_antisymm (hbound z hz) (height_bounds3 hf.image hz.1).1⟩
    have hlt : affineDim (base3 K t) < affineDim (base3 K f) :=
      dim_lt_of_height3 hsub hf.facet.2.1 t (c := 0) (fun _ hz => hz.2)
        hu' hx' (by linarith)
    rw [ht.triangle.2.1, hf.triangle.2.1] at hlt
    omega
  have honly : ∀ z, IsVertex K z → 0 < t z → f z = 0 → z = x := by
    intro z hz htz hfz
    by_contra hzx
    have hax : a ≠ x := by
      intro h
      have := congrArg t h
      linarith
    have hbx : b ≠ x := by
      intro h
      have := congrArg t h
      linarith
    have haz : a ≠ z := by
      intro h
      have := congrArg t h
      linarith
    have hbz : b ≠ z := by
      intro h
      have := congrArg t h
      linarith
    have hfour := four_members3 (finite_row3 hPoly f 0)
      (show a ∈ row3 K f 0 from ⟨haV, hfa⟩)
      (show b ∈ row3 K f 0 from ⟨hbV, hfb⟩)
      (show x ∈ row3 K f 0 from ⟨hxV, hfx⟩)
      (show z ∈ row3 K f 0 from ⟨hz, hfz⟩)
      hab hax haz hbx hbz (Ne.symm hzx)
    have hc := base_card3 hf
    omega
  exact ⟨f, hf, hxV, ⟨hx0, hx1⟩, hfx,
    ⟨a, ⟨haV, hta⟩, b, ⟨hbV, htb⟩, hab, hfa, hfb⟩, haxis, honly⟩

private lemma two_cut3 {K : Set E} (hd : affineDim K = 3)
    {t f : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x : E} (H : Side3 K t f x) :
    Module.finrank ℝ (cut3 (cut3 (vectorSpan ℝ K) t) f) ≤ 1 := by
  obtain ⟨a, ha, _, _, _, hfa, _⟩ := H.edge
  obtain ⟨p, hp, hfp⟩ := H.axis
  have hv : p - a ∈ cut3 (vectorSpan ℝ K) t := by
    refine ⟨sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hp.1.1) (subset_affineSpan ℝ K ha.1.1), ?_⟩
    change t.linear (p - a) = 0
    rw [affine_diff3, hp.2, ha.2, sub_self]
  have hlt := cut_drop3 f hv (by rw [affine_diff3, hfa]; linarith)
  have hle := first_cut3 hd ht.image
  omega

private lemma adjacent_of_side3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t f : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x : E} (H : Side3 K t f x) : Adjacent3 K t f := by
  refine ⟨H.triangle, ⟨x, H.vertex, H.middle.1, H.middle.2, H.zero⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hnn := (height_bounds3 H.triangle.image hz.1.1).1
    apply lt_of_le_of_ne hnn
    intro he
    have hzx := H.only z hz.1 (by rw [hz.2]; norm_num) he.symm
    have htx := H.middle.2
    have ht' := congrArg t hzx
    have hz' := hz.2
    linarith
  · intro a ha
    have hsub : cell3 K t f a 0 ⊆ ({x} : Set E) := by
      intro z hz
      exact Set.mem_singleton_iff.mpr
        (H.only z hz.1.1 (by rw [hz.1.2]; exact ha) hz.2)
    have hc := Set.ncard_le_ncard hsub (Set.finite_singleton x)
    simpa using hc
  · intro a b
    let A := cell3 K t f a b
    have hsub : A ⊆ K := fun _ hz => hz.1.1.1
    have h₁ : vectorSpan ℝ A ≤ cut3 (vectorSpan ℝ K) t :=
      span_cut3 (vectorSpan_mono ℝ hsub) t (c := a) (fun _ hz => hz.1.2)
    have h₂ : vectorSpan ℝ A ≤ cut3 (cut3 (vectorSpan ℝ K) t) f :=
      span_cut3 h₁ f (c := b) (fun _ hz => hz.2)
    have hdim : affineDim A ≤ 1 :=
      (Submodule.finrank_mono h₂).trans (two_cut3 hd ht H)
    exact line_card3 (K := K) (A := A) (fun _ hz => hz.1.1) hdim

private lemma side_unique_axis3 {K : Set E} (hPoly : IsPolytope K)
    {t f : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x : E} (H : Side3 K t f x) {p z : E}
    (hp : p ∈ row3 K t 0) (hfp : f p ≠ 0)
    (hz : z ∈ row3 K t 0) (hzp : z ≠ p) : f z = 0 := by
  obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ := H.edge
  by_contra hfz
  have hap : a ≠ p := fun e => hfp ((congrArg f e).symm.trans hfa)
  have hbp : b ≠ p := fun e => hfp ((congrArg f e).symm.trans hfb)
  have haz : a ≠ z := fun e => hfz ((congrArg f e).symm.trans hfa)
  have hbz : b ≠ z := fun e => hfz ((congrArg f e).symm.trans hfb)
  have hfour := four_members3 (finite_row3 hPoly t 0)
    ha hb hp hz hab hap haz hbp hbz (Ne.symm hzp)
  have hc := base_card3 ht
  omega

private lemma vanish_base_apex3 {K : Set E} (hd : affineDim K = 3)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    (φ : E →ᵃ[ℝ] ℝ) {x : E} (hx : IsVertex K x) (htx : 0 < t x)
    (hbase : ∀ z ∈ row3 K t 0, φ z = 0) (hφx : φ x = 0) :
    ∀ y ∈ K, φ y = 0 := by
  have hverts : ∀ z, IsVertex (base3 K t) z → φ z = 0 := by
    intro z hz
    apply hbase z
    rw [← base_vertices3 ht]
    exact hz
  have hle := affine_bound_vertices3 ht.triangle.1 φ
    (c := 0) (fun z hz => (hverts z hz).le)
  have hge := affine_nonneg_vertices3 ht.triangle.1 φ
    (fun z hz => (hverts z hz).ge)
  let D := {z ∈ K | φ z = 0}
  have hsub : base3 K t ⊆ D :=
    fun z hz => ⟨hz.1, le_antisymm (hle z hz) (hge z hz)⟩
  obtain ⟨a, ha⟩ := ht.facet.2.1
  have hxD : x ∈ D := ⟨hx.1, hφx⟩
  have hlt : affineDim (base3 K t) < affineDim D :=
    dim_lt_of_height3 hsub ⟨x, hxD⟩ t (c := 0) (fun _ hz => hz.2)
      (hsub ha) hxD (by rw [ha.2]; exact htx.ne)
  intro y hy
  by_contra hφy
  have hlt' : affineDim D < affineDim K :=
    dim_lt_of_height3 (fun _ hz => hz.1) ⟨x, hx.1⟩ φ (c := 0)
      (fun _ hz => hz.2) hx.1 hy (by rw [hφx]; exact Ne.symm hφy)
  have hdim := ht.triangle.2.1
  omega

private lemma side_axis3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t f g : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x y : E} (F : Side3 K t f x) (G : Side3 K t g y) (hne : x ≠ y) :
    ∃ p ∈ row3 K t 0, 0 < f p ∧ g p = 0 := by
  obtain ⟨p, hp, hfp⟩ := F.axis
  refine ⟨p, hp, hfp, ?_⟩
  by_contra hgp
  have hgx : 0 < g x := by
    apply lt_of_le_of_ne (height_bounds3 G.triangle.image F.vertex.1).1
    intro he
    exact hne (G.only x F.vertex F.middle.1 he.symm)
  let k := f p * g x / t x
  have hk : 0 < k := div_pos (mul_pos hfp hgx) F.middle.1
  have hkx : k * t x = f p * g x := div_mul_cancel₀ _ F.middle.1.ne'
  let φ : E →ᵃ[ℝ] ℝ := f p • g - g p • f - k • t
  have hφ : ∀ z, φ z = f p * g z - g p * f z - k * t z := fun _ => rfl
  have hbase : ∀ z ∈ row3 K t 0, φ z = 0 := by
    intro z hz
    rw [hφ, hz.2]
    by_cases hzp : z = p
    · rw [hzp]
      ring
    · rw [side_unique_axis3 hPoly ht F hp hfp.ne' hz hzp,
        side_unique_axis3 hPoly ht G hp hgp hz hzp]
      ring
  have hφx : φ x = 0 := by
    rw [hφ, F.zero, hkx]
    ring
  have hφy := vanish_base_apex3 hd ht φ F.vertex F.middle.1 hbase hφx
    y G.vertex.1
  have hgp0 := (height_bounds3 G.triangle.image hp.1.1).1
  have hfy0 := (height_bounds3 F.triangle.image G.vertex.1).1
  have hprod := mul_nonneg hgp0 hfy0
  have hpos := mul_pos hk G.middle.1
  rw [hφ, G.zero, mul_zero] at hφy
  linarith

private lemma adjacent_grid3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t)
    {x y : E} (hx : x ∈ exceptional3 K t) (hy : y ∈ exceptional3 K t)
    (hne : x ≠ y) :
    ∃ f g : E →ᵃ[ℝ] ℝ, Grid3 K t f g := by
  classical
  obtain ⟨f, F⟩ := side_of_exception3 hPoly hd ht hx
  obtain ⟨g, G⟩ := side_of_exception3 hPoly hd ht hy
  obtain ⟨p, hp, hfp, hgp⟩ := side_axis3 hPoly hd ht F G hne
  obtain ⟨q, hq, hgq, hfq⟩ := side_axis3 hPoly hd ht G F (Ne.symm hne)
  have horigin : ∃ o ∈ row3 K t 0, f o = 0 ∧ g o = 0 := by
    obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ := F.edge
    by_cases haq : a = q
    · have hbq : b ≠ q := fun he => hab (haq.trans he.symm)
      exact ⟨b, hb, hfb, side_unique_axis3 hPoly ht G hq hgq.ne' hb hbq⟩
    · exact ⟨a, ha, hfa, side_unique_axis3 hPoly ht G hq hgq.ne' ha haq⟩
  refine ⟨f, g, adjacent_of_side3 hPoly hd ht F,
    adjacent_of_side3 hPoly hd ht G, horigin,
    ⟨p, hp, hfp, hgp⟩, ⟨q, hq, hfq, hgq⟩, ?_⟩
  obtain ⟨o, ho, hfo, hgo⟩ := horigin
  let W := cut3 (cut3 (vectorSpan ℝ K) t) f
  have hW : Module.finrank ℝ W ≤ 1 := two_cut3 hd ht F
  have hqo : q - o ∈ W := by
    refine ⟨⟨sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hq.1.1) (subset_affineSpan ℝ K ho.1.1), ?_⟩, ?_⟩
    · change t.linear (q - o) = 0
      rw [affine_diff3, hq.2, ho.2, sub_self]
    · change f.linear (q - o) = 0
      rw [affine_diff3, hfq, hfo, sub_self]
  have hlt := cut_drop3 g hqo (by rw [affine_diff3, hgo]; linarith)
  intro a b ha hb htab hfab hgab
  have hv : a - b ∈ cut3 W g := by
    refine ⟨⟨⟨sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K ha.1) (subset_affineSpan ℝ K hb.1), ?_⟩, ?_⟩, ?_⟩
    · change t.linear (a - b) = 0
      rw [affine_diff3, htab, sub_self]
    · change f.linear (a - b) = 0
      rw [affine_diff3, hfab, sub_self]
    · change g.linear (a - b) = 0
      rw [affine_diff3, hgab, sub_self]
  by_contra hab
  have hn : (⟨a - b, hv⟩ : cut3 W g) ≠ 0 := by
    intro he
    exact hab (sub_eq_zero.mp (congrArg Subtype.val he))
  letI : Nontrivial (cut3 W g) := ⟨⟨_, _, hn⟩⟩
  have hpos : 1 ≤ Module.finrank ℝ (cut3 W g) := Module.finrank_pos
  omega

private lemma row_count3 {K : Set E} (hPoly : IsPolytope K)
    {t f : E →ᵃ[ℝ] ℝ} {a s : ℝ}
    (hlev : ∀ x, IsVertex K x → f x = 0 ∨ f x = s ∨ f x = 1) :
    (row3 K t a).ncard ≤ (cell3 K t f a 0).ncard +
      (cell3 K t f a s).ncard + (cell3 K t f a 1).ncard := by
  apply cover_card3 (finite_cell3 hPoly _ _ _ _)
    (finite_cell3 hPoly _ _ _ _) (finite_cell3 hPoly _ _ _ _)
  intro x hx
  rcases hlev x hx.1 with h | h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · exact Or.inl (Or.inr ⟨hx, h⟩)
  · exact Or.inr ⟨hx, h⟩

private lemma layer_count3 {K : Set E} (hPoly : IsPolytope K)
    {t : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) {h : ℝ}
    (hlev : ∀ x, IsVertex K x → t x = 0 ∨ t x = h ∨ t x = 1) :
    (verts3 K).ncard ≤ 3 + (row3 K t h).ncard + (row3 K t 1).ncard := by
  rw [← base_card3 ht]
  apply cover_card3 (finite_row3 hPoly _ _) (finite_row3 hPoly _ _)
    (finite_row3 hPoly _ _)
  intro x hx
  rcases hlev x hx with h | h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · exact Or.inl (Or.inr ⟨hx, h⟩)
  · exact Or.inr ⟨hx, h⟩

private lemma opposite_count3 {K : Set E} (hPoly : IsPolytope K)
    {t f : E →ᵃ[ℝ] ℝ} (hf : Adjacent3 K t f) {s : ℝ}
    (hlev : ∀ x, IsVertex K x → f x = 0 ∨ f x = s ∨ f x = 1) :
    (row3 K t 1).ncard ≤ (cell3 K t f 1 s).ncard +
      (cell3 K t f 1 1).ncard := by
  apply cover_card_two3 (finite_cell3 hPoly _ _ _ _) (finite_cell3 hPoly _ _ _ _)
  intro x hx
  rcases hlev x hx.1 with h | h | h
  · exact ((hf.positive x hx).ne' h).elim
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

private lemma grid_counts3 {K : Set E} (hPoly : IsPolytope K)
    (h11 : 11 ≤ (verts3 K).ncard)
    {t f : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) (hf : Adjacent3 K t f)
    {h s : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (htlev : ∀ x, IsVertex K x → t x = 0 ∨ t x = h ∨ t x = 1)
    (hflev : ∀ x, IsVertex K x → f x = 0 ∨ f x = s ∨ f x = 1)
    (hmax : (row3 K t 1).ncard ≤ 3 → (row3 K f 1).ncard ≤ 3) :
    4 ≤ (row3 K t h).ncard ∧
    3 ≤ (row3 K t 1).ncard ∧
    1 ≤ (cell3 K t f h s).ncard ∧
    1 ≤ (cell3 K t f h 1).ncard ∧
    2 ≤ (cell3 K t f 1 s).ncard ∧
    1 ≤ (cell3 K t f 1 1).ncard := by
  have htotal := layer_count3 hPoly ht htlev
  have hm := row_count3 (t := t) (a := h) hPoly hflev
  have hc := opposite_count3 hPoly hf hflev
  have hm0 := hf.single_zero h hh0
  have hms := hf.line_bound h s
  have hm1 := hf.line_bound h 1
  have hcs := hf.line_bound 1 s
  have hc1 := hf.line_bound 1 1
  have htwo : 2 ≤ (cell3 K t f 1 s).ncard := by
    by_contra! hsmall
    have htop := hmax (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ :=
      two_members3 (A := cell3 K t f h 1) (by omega)
    obtain ⟨c, hc', d, hd', hcd⟩ :=
      two_members3 (A := cell3 K t f 1 1) (by omega)
    have hdis : ∀ u ∈ cell3 K t f h 1, ∀ v ∈ cell3 K t f 1 1, u ≠ v := by
      intro u hu v hv he
      subst v
      have hu' := hu.1.2
      have hv' := hv.1.2
      linarith
    have hfour := four_members3 (finite_row3 hPoly f 1)
      (show a ∈ row3 K f 1 from ⟨ha.1.1, ha.2⟩)
      (show b ∈ row3 K f 1 from ⟨hb.1.1, hb.2⟩)
      (show c ∈ row3 K f 1 from ⟨hc'.1.1, hc'.2⟩)
      (show d ∈ row3 K f 1 from ⟨hd'.1.1, hd'.2⟩)
      hab (hdis a ha c hc') (hdis a ha d hd')
      (hdis b hb c hc') (hdis b hb d hd') hcd
    omega
  exact ⟨by omega, by omega, by omega, by omega, htwo, by omega⟩

private lemma half_levels3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (h11 : 11 ≤ (verts3 K).ncard)
    {t f : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) (hf : Adjacent3 K t f)
    {h s : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (htlev : ∀ x, IsVertex K x → t x = 0 ∨ t x = h ∨ t x = 1)
    (hflev : ∀ x, IsVertex K x → f x = 0 ∨ f x = s ∨ f x = 1)
    (hmax : (row3 K t 1).ncard ≤ 3 → (row3 K f 1).ncard ≤ 3)
    (haxis : ∃ x ∈ row3 K t 0, 0 < f x)
    (horigin : ∃ x ∈ row3 K t 0, f x = 0) :
    h = 1 / 2 ∧ s = 1 / 2 ∧ ∀ x ∈ row3 K t 0, f x ≤ 1 / 2 := by
  obtain ⟨_, _, hms, hm1, hcs, hc1⟩ :=
    grid_counts3 hPoly h11 ht hf hh0 hh1 htlev hflev hmax
  obtain ⟨a, ha, b, hb, hab⟩ := two_members3 hcs
  obtain ⟨c, hc, hc0, hc1', hfc⟩ := hf.middle_zero
  have htc : t c = h := by
    rcases htlev c hc with he | he | he
    · linarith
    · exact he
    · linarith
  obtain ⟨d, hd'⟩ := card_pos_member3 hm1
  obtain ⟨e, he⟩ := card_pos_member3 hms
  obtain ⟨u, hu⟩ := card_pos_member3 hc1
  obtain ⟨p, hp, hfp⟩ := haxis
  obtain ⟨q, hq, hfq⟩ := horigin
  let k : ℝ := s / (1 - h)
  have hk : 0 < k := div_pos hs0 (by linarith)
  have hke : k * (1 - h) = s := by
    dsimp [k]
    exact div_mul_cancel₀ _ (by linarith)
  let φ : E →ᵃ[ℝ] ℝ := f - k • (t - AffineMap.const ℝ E h)
  have hφ : ∀ x, φ x = f x - k * (t x - h) := fun _ => rfl
  have hφM : ∀ x, t x = h → φ x = f x := by
    intro x hx
    rw [hφ, hx]
    ring
  have hφC : ∀ x, t x = 1 → φ x = f x - s := by
    intro x hx
    rw [hφ, hx, hke]
  have hφB : ∀ x, t x = 0 → φ x = f x + k * h := by
    intro x hx
    rw [hφ, hx]
    ring
  have hkh : 0 < k * h := mul_pos hk hh0
  have hnn : ∀ x, IsVertex K x → 0 ≤ φ x := by
    intro x hx
    have hfx := (height_bounds3 hf.triangle.image hx.1).1
    rcases htlev x hx with htx | htx | htx
    · rw [hφB x htx]
      linarith
    · rwa [hφM x htx]
    · rw [hφC x htx]
      have hpos := hf.positive x ⟨hx, htx⟩
      rcases hflev x hx with hh | hh | hh <;> linarith
  have hφa : φ a = 0 := by rw [hφC a ha.1.2, ha.2, sub_self]
  have hφb : φ b = 0 := by rw [hφC b hb.1.2, hb.2, sub_self]
  have hφc : φ c = 0 := (hφM c htc).trans hfc
  have hφd : φ d = 1 := (hφM d hd'.1.2).trans hd'.2
  have hφe : φ e = s := (hφM e he.1.2).trans he.2
  have hcard := levels_of_three_zeros3 hPoly hd h3 φ t hnn
    ha.1.1 hb.1.1 hc hd'.1.1 hab
    (ha.1.2.trans hb.1.2.symm) (by rw [ha.1.2, htc]; linarith)
    hφa hφb hφc (by linarith)
  have hvals := three_values3 hPoly φ hcard hs0 hs1
    ⟨a, ha.1.1, hφa⟩ ⟨e, he.1.1, hφe⟩ ⟨d, hd'.1.1, hφd⟩
  have hφu : φ u = 1 - s := by rw [hφC u hu.1.2, hu.2]
  have hs : s = 1 / 2 := by
    rcases hvals u hu.1.1 with h' | h' | h' <;> linarith
  have hbnd : ∀ x ∈ row3 K t 0, f x + k * h ≤ 1 := by
    intro x hx
    have hx' := hφB x hx.2
    rcases hvals x hx.1 with h' | h' | h' <;> linarith
  have hq' := hφB q hq.2
  have hkh' : k * h = 1 / 2 := by
    have hp' := hbnd p hp
    rcases hvals q hq.1 with h' | h' | h' <;> linarith
  have hk' : k = 1 := by linarith
  have hh : h = 1 / 2 := by rw [hk', one_mul] at hkh'; exact hkh'
  refine ⟨hh, hs, ?_⟩
  intro x hx
  linarith [hbnd x hx]

private lemma middle_max3 {K : Set E} (hPoly : IsPolytope K)
    {t f g : E →ᵃ[ℝ] ℝ} (H : Grid3 K t f g)
    (hm : 4 ≤ (row3 K t (1 / 2)).ncard)
    (hf : ∀ x, IsVertex K x → f x = 0 ∨ f x = 1 / 2 ∨ f x = 1)
    (hg : ∀ x, IsVertex K x → g x = 0 ∨ g x = 1 / 2 ∨ g x = 1) :
    ∃ m ∈ row3 K t (1 / 2), 3 / 2 ≤ f m + g m ∧
      ∀ x ∈ row3 K t (1 / 2), f x + g x ≤ f m + g m := by
  classical
  let M := row3 K t (1 / 2)
  let D := {x ∈ M | f x ≠ 0 ∧ g x ≠ 0}
  have hDfin : D.Finite :=
    (finite_row3 hPoly t (1 / 2)).subset (fun _ hx => hx.1)
  have hcover : M ⊆ cell3 K t f (1 / 2) 0 ∪ cell3 K t g (1 / 2) 0 ∪ D := by
    intro x hx
    by_cases hf0 : f x = 0
    · exact Or.inl (Or.inl ⟨hx, hf0⟩)
    by_cases hg0 : g x = 0
    · exact Or.inl (Or.inr ⟨hx, hg0⟩)
    exact Or.inr ⟨hx, hf0, hg0⟩
  have hsum := cover_card3 (finite_cell3 hPoly _ _ _ _)
    (finite_cell3 hPoly _ _ _ _) hDfin hcover
  have hf0 := H.first.single_zero (1 / 2) (by norm_num)
  have hg0 := H.second.single_zero (1 / 2) (by norm_num)
  have hD : 2 ≤ D.ncard := by
    change 4 ≤ M.ncard at hm
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := two_members3 hD
  have hex : ∃ x ∈ M, 3 / 2 ≤ f x + g x := by
    by_contra! hn
    have small : ∀ x ∈ D, f x = 1 / 2 ∧ g x = 1 / 2 := by
      intro x hx
      have hlt := hn x hx.1
      have hxf := (hf x hx.1.1).resolve_left hx.2.1
      have hxg := (hg x hx.1.1).resolve_left hx.2.2
      rcases hxf with h' | h' <;> rcases hxg with h'' | h'' <;>
        constructor <;> linarith
    obtain ⟨hfa, hga⟩ := small a ha
    obtain ⟨hfb, hgb⟩ := small b hb
    exact hab (H.injective a b ha.1.1 hb.1.1 (ha.1.2.trans hb.1.2.symm)
      (hfa.trans hfb.symm) (hga.trans hgb.symm))
  obtain ⟨x, hx, hxsum⟩ := hex
  have hfin : M.Finite := finite_row3 hPoly _ _
  have hne : hfin.toFinset.Nonempty := ⟨x, by simpa using hx⟩
  obtain ⟨m, hm', hmax⟩ :=
    Finset.exists_max_image hfin.toFinset (fun y => f y + g y) hne
  have hmM : m ∈ M := by simpa using hm'
  exact ⟨m, hmM, hxsum.trans (hmax x (by simpa using hx)),
    fun y hy => hmax y (by simpa [M] using hy)⟩

private lemma grid_obstruction3 {K : Set E} (hPoly : IsPolytope K)
    (hd : affineDim K = 3) (h3 : IsThreeLevel K)
    (h11 : 11 ≤ (verts3 K).ncard)
    {t f g : E →ᵃ[ℝ] ℝ} (ht : TriangleHeight3 K t) (H : Grid3 K t f g)
    (hmax : ∀ u : E →ᵃ[ℝ] ℝ, TriangleHeight3 K u →
      (row3 K t 1).ncard ≤ 3 → (row3 K u 1).ncard ≤ 3) : False := by
  classical
  obtain ⟨h, hh0, hh1, htlev⟩ := height_levels3 hPoly h3 ht
  obtain ⟨s, hs0, hs1, hflev⟩ := height_levels3 hPoly h3 H.first.triangle
  obtain ⟨r, hr0, hr1, hglev⟩ := height_levels3 hPoly h3 H.second.triangle
  obtain ⟨o, ho, hfo, hgo⟩ := H.origin
  obtain ⟨p, hp, hfp, hgp⟩ := H.first_axis
  obtain ⟨q, hq, hfq, hgq⟩ := H.second_axis
  obtain ⟨hh, hs, hfB⟩ := half_levels3 hPoly hd h3 h11 ht H.first
    hh0 hh1 hs0 hs1 htlev hflev (hmax f H.first.triangle)
    ⟨p, hp, hfp⟩ ⟨o, ho, hfo⟩
  obtain ⟨_, hr, hgB⟩ := half_levels3 hPoly hd h3 h11 ht H.second
    hh0 hh1 hr0 hr1 htlev hglev (hmax g H.second.triangle)
    ⟨q, hq, hgq⟩ ⟨o, ho, hgo⟩
  obtain ⟨hm, _, _, _, hcs, _⟩ := grid_counts3 hPoly h11 ht H.first
    hh0 hh1 htlev hflev (hmax f H.first.triangle)
  subst h
  subst s
  subst r
  have hfp' : f p = 1 / 2 := by
    have hb := hfB p hp
    rcases hflev p hp.1 with he | he | he <;> linarith
  have hgq' : g q = 1 / 2 := by
    have hb := hgB q hq
    rcases hglev q hq.1 with he | he | he <;> linarith
  have hpq : p ≠ q := by
    intro he
    subst q
    linarith
  have hop : o ≠ p := by
    intro he
    subst p
    linarith
  have hoq : o ≠ q := by
    intro he
    subst q
    linarith
  have hBlist : ∀ x ∈ row3 K t 0, x = o ∨ x = p ∨ x = q := by
    intro x hx
    by_cases hxo : x = o
    · exact Or.inl hxo
    by_cases hxp : x = p
    · exact Or.inr (Or.inl hxp)
    by_cases hxq : x = q
    · exact Or.inr (Or.inr hxq)
    have hfour := four_members3 (finite_row3 hPoly t 0)
      ho hp hq hx hop hoq (Ne.symm hxo) hpq (Ne.symm hxp) (Ne.symm hxq)
    have hc := base_card3 ht
    omega
  obtain ⟨m, hmM, hmlo, hmmax⟩ := middle_max3 hPoly H hm hflev hglev
  let L := f m + g m
  have hL : 3 / 2 ≤ L := hmlo
  let φ : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E (1 : ℝ) + (4 * L - 2) • t - (2 : ℝ) • f - (2 : ℝ) • g
  have hφ : ∀ x, φ x = 1 + (4 * L - 2) * t x - 2 * f x - 2 * g x :=
    fun _ => rfl
  have hφo : φ o = 1 := by rw [hφ, ho.2, hfo, hgo]; ring
  have hφp : φ p = 0 := by rw [hφ, hp.2, hfp', hgp]; ring
  have hφq : φ q = 0 := by rw [hφ, hq.2, hfq, hgq']; ring
  have hφm : φ m = 0 := by
    rw [hφ, hmM.2]
    dsimp [L]
    ring
  have hnn : ∀ x, IsVertex K x → 0 ≤ φ x := by
    intro x hx
    rcases htlev x hx with htx | htx | htx
    · rcases hBlist x ⟨hx, htx⟩ with rfl | rfl | rfl <;> linarith
    · have hbound : f x + g x ≤ L := hmmax x ⟨hx, htx⟩
      rw [hφ, htx]
      linarith
    · have hfx := (height_bounds3 H.first.triangle.image hx.1).2
      have hgx := (height_bounds3 H.second.triangle.image hx.1).2
      rw [hφ, htx]
      linarith
  have hlevels := levels_of_three_zeros3 hPoly hd h3 φ t hnn
    hp.1 hq.1 hmM.1 ho.1 hpq (hp.2.trans hq.2.symm)
    (by rw [hp.2, hmM.2]; norm_num) hφp hφq hφm (by linarith)
  obtain ⟨a, ha, b, hb, hab⟩ := two_members3 hcs
  have hgab : g a ≠ g b := by
    intro he
    exact hab (H.injective a b ha.1.1 hb.1.1
      (ha.1.2.trans hb.1.2.symm) (ha.2.trans hb.2.symm) he)
  have hφa : 1 < φ a := by
    have hg := (height_bounds3 H.second.triangle.image ha.1.1.1).2
    rw [hφ, ha.1.2, ha.2]
    linarith
  have hφb : 1 < φ b := by
    have hg := (height_bounds3 H.second.triangle.image hb.1.1.1).2
    rw [hφ, hb.1.2, hb.2]
    linarith
  have hφab : φ a ≠ φ b := by
    intro he
    apply hgab
    rw [hφ, hφ, ha.1.2, hb.1.2, ha.2, hb.2] at he
    linarith
  exact four_values3 ((finite_verts3 hPoly).image φ) hlevels
    (show (0 : ℝ) ∈ φ '' verts3 K from ⟨p, hp.1, hφp⟩)
    (show (1 : ℝ) ∈ φ '' verts3 K from ⟨o, ho.1, hφo⟩)
    (show φ a ∈ φ '' verts3 K from ⟨a, ha.1.1, rfl⟩)
    (show φ b ∈ φ '' verts3 K from ⟨b, hb.1.1, rfl⟩)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) hφab

private lemma choose_triangle3 {K : Set E}
    (hne : ∃ t : E →ᵃ[ℝ] ℝ, TriangleHeight3 K t) :
    ∃ t : E →ᵃ[ℝ] ℝ, TriangleHeight3 K t ∧
      ∀ u : E →ᵃ[ℝ] ℝ, TriangleHeight3 K u →
        (row3 K t 1).ncard ≤ 3 → (row3 K u 1).ncard ≤ 3 := by
  by_cases hlarge : ∃ t : E →ᵃ[ℝ] ℝ, TriangleHeight3 K t ∧
      4 ≤ (row3 K t 1).ncard
  · obtain ⟨t, ht, hc⟩ := hlarge
    exact ⟨t, ht, fun _ _ h => by omega⟩
  · obtain ⟨t, ht⟩ := hne
    refine ⟨t, ht, ?_⟩
    intro u hu _
    by_contra! hc
    exact hlarge ⟨u, hu, by omega⟩

end ThreeDimensionalHelpers

/-- **Theorem 1.4 (`\label{thm:three}`):** Seven lights suffice for every three-level
non-parallelotope `3`-polytope (given `TenPointIllumination3D`). -/
theorem theorem_1_4_proof (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : affineDim K = 3)
    (h3 : IsThreeLevel K) (hNotPar : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 7 := by
  by_contra! h
  have h8 : 8 ≤ illuminationNumber K := by omega
  have h11 := eleven_vertices3 hD hPoly hd hNotPar h8
  obtain ⟨t, ht, hmax⟩ :=
    choose_triangle3 (triangle_of_eight3 hPoly hd h3 hNotPar h8)
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    two_members3 (two_exceptions3 hPoly hd h3 h8 ht)
  obtain ⟨f, g, H⟩ := adjacent_grid3 hPoly hd ht hx hy hxy
  exact grid_obstruction3 hPoly hd h3 h11 ht H hmax

/-- **Corollary 1.5, unconditional triangle-budget branch (`T_K ≤ 2^{d-1}`):** Requires ZERO
external inputs. -/
theorem corollary_1_5_budget_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hT : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1)) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  by_cases hPar : IsParallelotope K
  · have hEq : illuminationNumber K = 2 ^ (affineDim K) := illuminationNumber_of_isParallelotope hPar
    exact ⟨le_of_eq hEq, ⟨fun _ => hPar, fun _ => hEq⟩⟩
  · have hlt : illuminationNumber K < 2 ^ (affineDim K) := by
      have hbud := theorem_1_3_proof.1 hPoly hd h3 hPar
      by_cases hT0 : triangularTwoFaceCount K = 0
      · have hle : (illuminationNumber K : ℝ) ≤ 3 * (2 : ℝ) ^ (affineDim K - 2) := by
          simpa [hT0] using hbud.1
        have hpow : (2 : ℝ) ^ (affineDim K) = 4 * (2 : ℝ) ^ (affineDim K - 2) := by
          have h2 : affineDim K = (affineDim K - 2) + 2 := by omega
          conv_lhs => rw [h2, pow_add]
          ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (affineDim K - 2) := by positivity
        have hltR : (illuminationNumber K : ℝ) < (2 : ℝ) ^ (affineDim K) := by linarith
        exact_mod_cast hltR
      · have hTpos : 0 < triangularTwoFaceCount K := Nat.pos_of_ne_zero hT0
        have hlt1 := hbud.2 hTpos
        have hTR : (triangularTwoFaceCount K : ℝ) ≤ (2 : ℝ) ^ (affineDim K - 1) := by
          exact_mod_cast hT
        have hpow1 : (2 : ℝ) ^ (affineDim K - 1) = 2 * (2 : ℝ) ^ (affineDim K - 2) := by
          have h1 : affineDim K - 1 = (affineDim K - 2) + 1 := by omega
          conv_lhs => rw [h1, pow_add]
          ring
        have hpow2 : (2 : ℝ) ^ (affineDim K) = 4 * (2 : ℝ) ^ (affineDim K - 2) := by
          have h2 : affineDim K = (affineDim K - 2) + 2 := by omega
          conv_lhs => rw [h2, pow_add]
          ring
        have hltR : (illuminationNumber K : ℝ) < (2 : ℝ) ^ (affineDim K) := by linarith
        exact_mod_cast hltR
    exact ⟨le_of_lt hlt, ⟨fun hEq => absurd hEq (ne_of_lt hlt), fun hP => absurd hP hPar⟩⟩

/-- **Corollary 1.5 (`\label{cor:budget-hadwiger}`):** Combined statement (`T_K ≤ 2^{d-1}` or
`d = 3`); conditional on published input `TenPointIllumination3D` for the `d = 3` branch. -/
theorem corollary_1_5_proof (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hcase : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1) ∨ affineDim K = 3) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  rcases hcase with hT | hd3
  · exact corollary_1_5_budget_proof hPoly hd h3 hT
  · by_cases hPar : IsParallelotope K
    · have hEq : illuminationNumber K = 2 ^ (affineDim K) := illuminationNumber_of_isParallelotope hPar
      exact ⟨le_of_eq hEq, ⟨fun _ => hPar, fun _ => hEq⟩⟩
    · have h7 := theorem_1_4_proof hD hPoly hd3 h3 hPar
      have hlt : illuminationNumber K < 2 ^ (affineDim K) := by rw [hd3]; omega
      exact ⟨le_of_lt hlt, ⟨fun hEq => absurd hEq (ne_of_lt hlt), fun hP => absurd hP hPar⟩⟩

end FewLevelIllumination
