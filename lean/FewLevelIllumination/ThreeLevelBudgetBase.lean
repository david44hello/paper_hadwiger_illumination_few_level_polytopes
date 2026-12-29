-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PrelimFirst
public import FewLevelIllumination.OrthantBases
public import FewLevelIllumination.VertexGenerated
public import Mathlib.Tactic

/-!
# Section 6.1–6.2: Base Helpers, Triangle Charges, and Sharp Example for Three-Level Polytopes

Intermediate geometric lemmas and base definitions for Section 6 (helper lemmas only; the
complete inductive proof of `theorem_1_3_proof` is assembled in `ThreeLevelBudget.lean`):
- `lemma_6_1_vertex_charges` (`\label{lem:charges}`, vertex-charge clauses): At every middle
  vertex `x` between facet `B` and opposite face `C`, there are at least `l(x) - 1` triangles
  with apex `x` and base edge on `B`, and at least `a(x) - 1` triangles with apex `x` and base
  edge on `C`,
- `lemma_6_1` (`\label{lem:charges}`, horizontal-edge clause): Given the vertex-charge bounds
  `hmid` (supplied by `lemma_6_1_vertex_charges`), every middle edge `xy` with
  `y - x ∉ vectorSpan ℝ C` lies in a triangle with third vertex on `C`,
- `BudgetBound` and `budget_sharp_example`: Defines the target bound for Theorem 1.3 and proves
  its sharpness at `T_K = 0` via `Z_3 × [0, 1]^{d-2}`.
-/

@[expose] public section

namespace FewLevelIllumination

section ThreeLevelBudget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Module

theorem budget_finite_vertices {K : Set E} (hK : IsPolytope K) :
    {v | IsVertex K v}.Finite := by
  obtain ⟨S, rfl⟩ := hK
  exact S.finite_toSet.subset extremePoints_convexHull_subset

theorem budget_finite_faces {K : Set E} (hK : IsPolytope K) :
    {F | IsExposedFace K F}.Finite := by
  classical
  have hV := budget_finite_vertices hK
  refine (hV.powerset.image (fun S : Set E => convexHull ℝ S)).subset ?_
  intro F hF
  change IsExposedFace K F at hF
  refine ⟨{v | IsVertex F v}, ?_, ?_⟩
  · exact fun _ hv => IsExposedFace.isVertex_of_isVertex hF hv
  · exact (IsPolytope.eq_convexHull_extremePoints
      (IsExposedFace.isPolytope hK hF)).symm

theorem budget_vertex_restrict {K F : Set E} (hFK : F ⊆ K)
    {x : E} (hx : IsVertex K x) (hxF : x ∈ F) : IsVertex F x := by
  refine ⟨hxF, ?_⟩
  intro y hy z hz hseg
  exact hx.2 (hFK hy) (hFK hz) hseg

theorem budget_hull_range {S : Set E} (p : E →ᵃ[ℝ] ℝ)
    {I : Set ℝ} (hI : Convex ℝ I) (hp : ∀ z ∈ S, p z ∈ I) :
    ∀ z ∈ convexHull ℝ S, p z ∈ I := by
  intro z hz
  have hm : p z ∈ p '' convexHull ℝ S := ⟨z, hz, rfl⟩
  rw [AffineMap.image_convexHull] at hm
  exact convexHull_min (Set.image_subset_iff.mpr hp) hI hm

theorem budget_vertex_range {K : Set E} (hK : IsPolytope K)
    (p : E →ᵃ[ℝ] ℝ) {I : Set ℝ} (hI : Convex ℝ I)
    (hp : ∀ z, IsVertex K z → p z ∈ I) :
    ∀ z ∈ K, p z ∈ I := by
  intro z hz
  have hz' : z ∈ convexHull ℝ (Set.extremePoints ℝ K) := by
    rwa [← hK.eq_convexHull_extremePoints]
  exact budget_hull_range p hI hp z hz'

theorem budget_height_levels {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : IsVertex K x) (hx0 : 0 < t x) (hx1 : t x < 1) :
    (∃ u, IsVertex K u ∧ t u = 0) ∧
    (∃ u, IsVertex K u ∧ t u = 1) ∧
    ∀ z, IsVertex K z → t z = 0 ∨ t z = t x ∨ t z = 1 := by
  classical
  have hbounds : ∀ z ∈ K, t z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    rw [← ht]
    exact ⟨z, hz, rfl⟩
  have hzero : ∃ u, IsVertex K u ∧ t u = 0 := by
    by_contra! hn
    have hall : ∀ z ∈ K, t z ∈ Set.Ioi (0 : ℝ) :=
      budget_vertex_range hK t (convex_Ioi _) (fun z hz =>
        lt_of_le_of_ne (hbounds z hz.1).1 (Ne.symm (hn z hz)))
    obtain ⟨u, hu, hut⟩ := hB.2.1
    exact (ne_of_gt (hall u hu)) hut
  have hone : ∃ u, IsVertex K u ∧ t u = 1 := by
    by_contra! hn
    have hall : ∀ z ∈ K, t z ∈ Set.Iio (1 : ℝ) :=
      budget_vertex_range hK t (convex_Iio _) (fun z hz =>
        lt_of_le_of_ne (hbounds z hz.1).2 (hn z hz))
    have hm : (1 : ℝ) ∈ t '' K := by
      rw [ht]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨u, hu, hut⟩ := hm
    exact (ne_of_lt (hall u hu)) hut
  refine ⟨hzero, hone, ?_⟩
  intro z hz
  by_contra! hn
  let V := {v | IsVertex K v}
  have hcard : (t '' V).ncard ≤ 3 :=
    h3 _ hB t (fun w hw => (hbounds w hw).1) rfl
  have hfin : (t '' V).Finite := (budget_finite_vertices hK).image t
  have hm0 : (0 : ℝ) ∈ t '' V := hzero
  have hm1 : (1 : ℝ) ∈ t '' V := hone
  have hmx : t x ∈ t '' V := ⟨x, hx, rfl⟩
  have hmz : t z ∈ t '' V := ⟨z, hz, rfl⟩
  let A : Finset ℝ := {0, t x, 1, t z}
  have hsub : (A : Set ℝ) ⊆ t '' V := by
    intro a ha
    simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hm0
    · exact hmx
    · exact hm1
    · exact hmz
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hle
  have hA : A.card = 4 := by
    simp [A, ne_of_lt hx0, ne_of_lt hx1, hn.1.symm, hn.2.1.symm, hn.2.2.symm]
  omega

theorem budget_no_open_segment {K : Set E} {x y z : E}
    (hx : IsVertex K x) (hy : y ∈ K) (hz : z ∈ K)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    x ∉ openSegment ℝ y z := by
  intro h
  have he := hx.2 hy hz h
  grind

theorem budget_between {x y z : E} {c : ℝ}
    (hc : 1 < c) (he : c • (z - x) = y - x) :
    z ∈ openSegment ℝ x y := by
  have hc0 : 0 < c := by linarith
  have hh : z - x = c⁻¹ • (y - x) := by
    rw [← he, inv_smul_smul₀ hc0.ne']
  refine ⟨1 - c⁻¹, c⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hc),
    inv_pos.mpr hc0, by ring, ?_⟩
  calc
    (1 - c⁻¹) • x + c⁻¹ • y = x + c⁻¹ • (y - x) := by module
    _ = z := by rw [← hh]; abel

theorem budget_noncollinear {K : Set E} {x y z : E}
    (hx : IsVertex K x) (hy : IsVertex K y) (hz : IsVertex K z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    z - x ∉ Submodule.span ℝ ({y - x} : Set E) := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · have he : (1 - a) • (x - y) = z - y := by
      calc
        _ = a • (y - x) - (y - x) := by module
        _ = z - y := by rw [ha]; abel
    exact budget_no_open_segment hx hy.1 hz.1 hxy hxz
      (budget_between (by linarith : 1 < 1 - a) he)
  · rw [hzero, zero_smul] at ha
    exact hxz (sub_eq_zero.mp ha.symm).symm
  · rcases lt_trichotomy a 1 with hlt | heq | hgt
    · apply budget_no_open_segment hz hx.1 hy.1 hxz.symm hyz.symm
      refine ⟨1 - a, a, sub_pos.mpr hlt, hpos, by ring, ?_⟩
      calc
        (1 - a) • x + a • y = x + a • (y - x) := by module
        _ = z := by rw [ha]; abel
    · rw [heq, one_smul] at ha
      apply hyz
      simpa only [sub_add_cancel] using congrArg (fun w : E => w + x) ha
    · exact budget_no_open_segment hy hx.1 hz.1 hxy.symm hyz
        (budget_between hgt ha)

theorem budget_difference_mem {F : Set E} {x y : E}
    (hx : x ∈ F) (hy : y ∈ F) : y - x ∈ vectorSpan ℝ F :=
  sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hx)

theorem budget_line_span {F : Set E} {x y : E}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y) (hd : affineDim F ≤ 1) :
    vectorSpan ℝ F = Submodule.span ℝ ({y - x} : Set E) := by
  have hle : Submodule.span ℝ ({y - x} : Set E) ≤ vectorSpan ℝ F :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (budget_difference_mem hx hy))
  have hr : Module.finrank ℝ (Submodule.span ℝ ({y - x} : Set E)) = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hxy.symm)
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hr]; exact hd)).symm

theorem budget_edge_slack {K : Set E} {x y : E}
    (hxy : IsEdgeNeighbor K x y) :
    ∃ f : E →ᵃ[ℝ] ℝ, f x = 0 ∧ f y = 0 ∧
      (∀ z ∈ K, 0 ≤ f z) ∧
      ∀ z, IsVertex K z → z ≠ x → z ≠ y → 0 < f z := by
  obtain ⟨hx, hy, hne, e, he, hxe, hye⟩ := hxy
  obtain ⟨_, _, ⟨f, hf, hef⟩, hed⟩ := he
  have hfx : f x = 0 := (show x ∈ {z ∈ K | f z = 0} by rwa [← hef]).2
  have hfy : f y = 0 := (show y ∈ {z ∈ K | f z = 0} by rwa [← hef]).2
  refine ⟨f, hfx, hfy, hf, ?_⟩
  intro z hz hzx hzy
  refine lt_of_le_of_ne (hf z hz.1) ?_
  intro hzero
  have hze : z ∈ e := by
    rw [hef]
    exact ⟨hz.1, hzero.symm⟩
  have hm := budget_difference_mem hxe hze
  rw [budget_line_span hxe hye hne hed.le] at hm
  exact budget_noncollinear hx hy hz hne hzx.symm hzy.symm hm

theorem budget_separate_submodule (W : Submodule ℝ E) (w : E)
    (hw : w ∉ W) :
    ∃ l : E →ₗ[ℝ] ℝ, (∀ d ∈ W, l d = 0) ∧ l w < 0 := by
  classical
  let B := Module.finBasis ℝ (E ⧸ W)
  have hq : ∀ z : E, W.mkQ z = 0 ↔ z ∈ W := by
    intro z
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hne : W.mkQ w ≠ 0 := fun h => hw ((hq w).mp h)
  have hex : ∃ i, B.repr (W.mkQ w) i ≠ 0 := by
    by_contra! hn
    apply hne
    apply B.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using hn i
  obtain ⟨i, hi⟩ := hex
  let l : E →ₗ[ℝ] ℝ := (B.coord i).comp W.mkQ
  have hld : ∀ d ∈ W, l d = 0 := by
    intro d hd
    change B.coord i (W.mkQ d) = 0
    rw [(hq d).mpr hd, map_zero]
  have hlw : l w ≠ 0 := hi
  rcases lt_or_gt_of_ne hlw with h | h
  · exact ⟨l, hld, h⟩
  · exact ⟨-l, fun d hd => by simp [hld d hd], by simpa using neg_neg_of_pos h⟩

theorem budget_linear_separate (d w : E)
    (hw : w ∉ Submodule.span ℝ ({d} : Set E)) :
    ∃ l : E →ₗ[ℝ] ℝ, l d = 0 ∧ l w < 0 := by
  obtain ⟨l, hl, hw'⟩ := budget_separate_submodule _ w hw
  exact ⟨l, hl d (Submodule.subset_span (by simp)), hw'⟩

theorem budget_adjust_height (l : E →ₗ[ℝ] ℝ)
    (t : E →ᵃ[ℝ] ℝ) (x u : E) (hxu : t x ≠ t u) :
    ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧
      (∀ z, t z = t u → r z = l (z - u)) ∧
      (∀ z, t z = t x → r z = l (z - x)) := by
  let c := (l x - l u) / (t x - t u)
  have hc : c * (t x - t u) = l x - l u :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hxu)
  let r : E →ᵃ[ℝ] ℝ :=
    l.toAffineMap - AffineMap.const ℝ E (l u) -
      c • (t - AffineMap.const ℝ E (t u))
  have hr : ∀ z, r z = l z - l u - c * (t z - t u) := fun _ => rfl
  refine ⟨r, by rw [hr, hc, sub_self], ?_, ?_⟩
  · intro z hz
    rw [hr, hz, map_sub]
    ring
  · intro z hz
    rw [hr, hz, hc, map_sub]
    ring

theorem budget_min_ratio (S : Set E) (hS : S.Finite) (hne : S.Nonempty)
    (f r : E →ᵃ[ℝ] ℝ) (hf : ∀ z ∈ S, 0 < f z) :
    ∃ m : ℝ, (∀ z ∈ S, 0 ≤ r z - m * f z) ∧
      ∃ u ∈ S, r u - m * f u = 0 := by
  classical
  have hne' : hS.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, by simpa using hz⟩
  obtain ⟨u, hu, hmin⟩ :=
    Finset.exists_min_image hS.toFinset (fun z => r z / f z) hne'
  have hu' : u ∈ S := by simpa using hu
  refine ⟨r u / f u, ?_, u, hu', ?_⟩
  · intro z hz
    have he := hmin z (by simpa using hz)
    exact sub_nonneg.mpr ((le_div_iff₀ (hf z hz)).mp he)
  · rw [div_mul_cancel₀ _ (hf u hu').ne', sub_self]

theorem budget_refine_slack
    (W : Set E) (hW : W.Finite) (x y : E)
    (f : E →ᵃ[ℝ] ℝ) (hfx : f x = 0) (hfy : f y = 0)
    (hf : ∀ z ∈ W, 0 < f z)
    (n : ℕ) (S : Set E) (hSW : S ⊆ W) (hne : S.Nonempty)
    (hcard : S.ncard ≤ n)
    (g : E →ᵃ[ℝ] ℝ) (hgx : g x = 0) (hgy : g y = 0)
    (hg : ∀ z ∈ S, g z = 0)
    (hpos : ∀ z ∈ W, z ∉ S → 0 < g z)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r y = 0 ∧ r u = 0 ∧ r v < 0) :
    ∃ u ∈ S, ∃ q : E →ᵃ[ℝ] ℝ, q x = 0 ∧ q y = 0 ∧ q u = 0 ∧
      ∀ z ∈ W, z ≠ u → 0 < q z := by
  classical
  induction n generalizing S g with
  | zero =>
    have hs : S.ncard ≠ 0 := (Set.ncard_pos (hW.subset hSW)).mpr hne |>.ne'
    omega
  | succ n ih =>
    obtain ⟨u, hu⟩ := hne
    by_cases hsingle : ∀ v ∈ S, v = u
    · refine ⟨u, hu, g, hgx, hgy, hg u hu, ?_⟩
      intro z hz hzu
      exact hpos z hz (fun h => hzu (hsingle z h))
    push_neg at hsingle
    obtain ⟨v, hv, hvu⟩ := hsingle
    obtain ⟨r, hrx, hry, hru, hrv⟩ := hsep u hu v hv hvu.symm
    have hSfin := hW.subset hSW
    obtain ⟨m, hm, w, hw, hmw⟩ :=
      budget_min_ratio S hSfin ⟨u, hu⟩ f r (fun z hz => hf z (hSW hz))
    have hmneg : m < 0 := by
      by_contra! hm0
      have hmul := mul_nonneg hm0 (hf v (hSW hv)).le
      have := hm v hv
      linarith
    let p : E →ᵃ[ℝ] ℝ := r - m • f
    have hp : ∀ z, p z = r z - m * f z := fun _ => rfl
    have hpu : 0 < p u := by
      rw [hp, hru]
      exact sub_pos.mpr (mul_neg_of_neg_of_pos hmneg (hf u (hSW hu)))
    let T := {z ∈ S | p z = 0}
    have hTS : T ⊆ S := fun _ hz => hz.1
    have hTne : T.Nonempty := ⟨w, hw, hmw⟩
    have hstrict : T ⊂ S := by
      refine ⟨hTS, ?_⟩
      intro h
      exact hpu.ne' (h hu).2
    have hlt := Set.ncard_lt_ncard hstrict hSfin
    have hTcard : T.ncard ≤ n := by omega
    obtain ⟨M, hM⟩ := (hW.image (fun z => -p z / g z)).bddAbove
    let q : E →ᵃ[ℝ] ℝ := p + (M + 1) • g
    have hq : ∀ z, q z = p z + (M + 1) * g z := fun _ => rfl
    have hqx : q x = 0 := by
      rw [hq, hp, hrx, hfx, hgx]
      ring
    have hqy : q y = 0 := by
      rw [hq, hp, hry, hfy, hgy]
      ring
    have hqT : ∀ z ∈ T, q z = 0 := by
      intro z hz
      rw [hq, hz.2, hg z hz.1]
      ring
    have hqpos : ∀ z ∈ W, z ∉ T → 0 < q z := by
      intro z hz hzt
      rw [hq]
      by_cases hzs : z ∈ S
      · have hpn : p z ≠ 0 := fun he => hzt ⟨hzs, he⟩
        have hpp : 0 < p z := lt_of_le_of_ne (hm z hzs) hpn.symm
        rw [hg z hzs, mul_zero, add_zero]
        exact hpp
      · have hgz := hpos z hz hzs
        have hb : -p z / g z ≤ M := hM ⟨z, hz, rfl⟩
        have hb' := (div_le_iff₀ hgz).mp hb
        linarith
    obtain ⟨a, ha, q', hq'x, hq'y, hq'a, hq'pos⟩ :=
      ih T (hTS.trans hSW) hTne hTcard q hqx hqy hqT hqpos
        (fun a ha b hb hab => hsep a (hTS ha) b (hTS hb) hab)
    exact ⟨a, hTS ha, q', hq'x, hq'y, hq'a, hq'pos⟩

theorem budget_three_dim {F : Set E} (hF : IsPolytope F)
    {x y u : E} (hx : IsVertex F x) (hy : IsVertex F y) (hu : IsVertex F u)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hV : {z | IsVertex F z} = {x, y, u}) : affineDim F = 2 := by
  have hlo : 2 ≤ affineDim F := by
    by_contra! h
    have hm := budget_difference_mem hx.1 hu.1
    rw [budget_line_span hx.1 hy.1 hxy (by omega)] at hm
    exact budget_noncollinear hx hy hu hxy hxu hyu hm
  let A := Submodule.span ℝ ({y - x} : Set E)
  let B := Submodule.span ℝ ({u - x} : Set E)
  let U := A ⊔ B
  have hA : Module.finrank ℝ A = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hxy.symm)
  have hB : Module.finrank ℝ B = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hxu.symm)
  have hU : Module.finrank ℝ U ≤ 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hA, hB] at h
    exact (Nat.le_add_right _ _).trans h.le
  have hyU : y - x ∈ U :=
    (show A ≤ U from le_sup_left) (Submodule.subset_span (by simp))
  have huU : u - x ∈ U :=
    (show B ≤ U from le_sup_right) (Submodule.subset_span (by simp))
  have hc : Convex ℝ {z : E | z - x ∈ U} := by
    intro a ha b hb r s hr hs hrs
    change a - x ∈ U at ha
    change b - x ∈ U at hb
    change r • a + s • b - x ∈ U
    have he : r • a + s • b - x = r • (a - x) + s • (b - x) := by
      calc
        _ = r • a + s • b - (r + s) • x := by rw [hrs, one_smul]
        _ = _ := by module
    rw [he]
    exact U.add_mem (U.smul_mem r ha) (U.smul_mem s hb)
  have hsub : F ⊆ {z : E | z - x ∈ U} := by
    have he : F = convexHull ℝ {z | IsVertex F z} :=
      hF.eq_convexHull_extremePoints
    rw [he, hV]
    apply convexHull_min _ hc
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz <;> subst z
    · change x - x ∈ U
      simp
    · exact hyU
    · exact huU
  have hle : vectorSpan ℝ F ≤ U := by
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ U
    have ha' : a - x ∈ U := hsub ha
    have hb' : b - x ∈ U := hsub hb
    simpa only [sub_sub_sub_cancel_right] using U.sub_mem ha' hb'
  have hhi : affineDim F ≤ 2 := (Submodule.finrank_mono hle).trans hU
  omega

theorem budget_triangle_of_slack {K : Set E} (hK : IsPolytope K)
    {x y u : E} (hx : IsVertex K x) (hy : IsVertex K y) (hu : IsVertex K u)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (q : E →ᵃ[ℝ] ℝ) (hqx : q x = 0) (hqy : q y = 0) (hqu : q u = 0)
    (hq : ∀ z, IsVertex K z → z ≠ x → z ≠ y → z ≠ u → 0 < q z) :
    ∃ F : Set E, IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧ y ∈ F ∧ u ∈ F ∧
      {z | IsVertex F z} = {x, y, u} := by
  classical
  let F := {z ∈ K | q z = 0}
  have hnn : ∀ z ∈ K, 0 ≤ q z := by
    apply budget_vertex_range hK q (convex_Ici (0 : ℝ))
    intro z hz
    change 0 ≤ q z
    by_cases hzx : z = x
    · rw [hzx, hqx]
    by_cases hzy : z = y
    · rw [hzy, hqy]
    by_cases hzu : z = u
    · rw [hzu, hqu]
    exact (hq z hz hzx hzy hzu).le
  have hxF : x ∈ F := ⟨hx.1, hqx⟩
  have hyF : y ∈ F := ⟨hy.1, hqy⟩
  have huF : u ∈ F := ⟨hu.1, hqu⟩
  have he : IsExposedFace K F :=
    ⟨fun _ h => h.1, ⟨x, hxF⟩, q, hnn, rfl⟩
  have hp := IsExposedFace.isPolytope hK he
  have hx' := budget_vertex_restrict he.1 hx hxF
  have hy' := budget_vertex_restrict he.1 hy hyF
  have hu' := budget_vertex_restrict he.1 hu huF
  have hV : {z | IsVertex F z} = {x, y, u} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra! hn
      have hpz := hq z (IsExposedFace.isVertex_of_isVertex he hz)
        hn.1 hn.2.1 hn.2.2
      have hzero : q z = 0 := hz.1.2
      exact hpz.ne' hzero
    · rintro (rfl | rfl | rfl)
      · exact hx'
      · exact hy'
      · exact hu'
  have hd := budget_three_dim hp hx' hy' hu' hxy hxu hyu hV
  have hcard : {z | IsVertex F z}.ncard = 3 := by
    rw [hV]
    have hset : ({x, y, u} : Set E) = ↑({x, y, u} : Finset E) := by simp
    rw [hset, Set.ncard_coe_finset]
    simp [hxy, hxu, hyu]
  exact ⟨F, ⟨he, hd⟩, ⟨hp, hd, hcard⟩, hxF, hyF, huF, hV⟩

/-- Rotate an exposing functional of an edge until it first meets another vertex.
Further perturbations within the resulting supporting face resolve ties. -/
theorem budget_edge_triangle {K : Set E} (hK : IsPolytope K)
    {x y : E} (hxy : IsEdgeNeighbor K x y)
    (g : E →ᵃ[ℝ] ℝ) (hgx : g x = 0) (hgy : g y = 0)
    (hneg : ∃ z, IsVertex K z ∧ g z < 0)
    (hsep : ∀ u, IsVertex K u → g u < 0 →
      ∀ v, IsVertex K v → g v < 0 → u ≠ v →
      ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r y = 0 ∧ r u = 0 ∧ r v < 0) :
    ∃ u, IsVertex K u ∧ g u < 0 ∧
      ∃ F : Set E, IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧ y ∈ F ∧ u ∈ F ∧
        {z | IsVertex F z} = {x, y, u} := by
  classical
  obtain ⟨f, hfx, hfy, _, hf⟩ := budget_edge_slack hxy
  let W := {z | IsVertex K z ∧ z ≠ x ∧ z ≠ y}
  have hW : W.Finite :=
    (budget_finite_vertices hK).subset (fun _ hz => hz.1)
  have hfW : ∀ z ∈ W, 0 < f z := fun z hz => hf z hz.1 hz.2.1 hz.2.2
  obtain ⟨a, ha, hga⟩ := hneg
  have hax : a ≠ x := by
    intro h
    rw [h, hgx] at hga
    exact lt_irrefl _ hga
  have hay : a ≠ y := by
    intro h
    rw [h, hgy] at hga
    exact lt_irrefl _ hga
  have haW : a ∈ W := ⟨ha, hax, hay⟩
  obtain ⟨m, hm, w, hw, hmw⟩ :=
    budget_min_ratio W hW ⟨a, haW⟩ f g hfW
  have hmneg : m < 0 := by
    by_contra! hm0
    have hmul := mul_nonneg hm0 (hfW a haW).le
    have := hm a haW
    linarith
  let p : E →ᵃ[ℝ] ℝ := g - m • f
  have hp : ∀ z, p z = g z - m * f z := fun _ => rfl
  let S := {z ∈ W | p z = 0}
  have hSW : S ⊆ W := fun _ hz => hz.1
  have hSneg : ∀ z ∈ S, g z < 0 := by
    intro z hz
    have he : g z - m * f z = 0 := hz.2
    have hlt := mul_neg_of_neg_of_pos hmneg (hfW z hz.1)
    linarith
  have hpx : p x = 0 := by rw [hp, hgx, hfx]; ring
  have hpy : p y = 0 := by rw [hp, hgy, hfy]; ring
  have hppos : ∀ z ∈ W, z ∉ S → 0 < p z := by
    intro z hz hn
    have hne : p z ≠ 0 := fun h => hn ⟨hz, h⟩
    exact lt_of_le_of_ne (hm z hz) hne.symm
  obtain ⟨u, hu, q, hqx, hqy, hqu, hq⟩ :=
    budget_refine_slack W hW x y f hfx hfy hfW S.ncard S hSW
      ⟨w, hw, hmw⟩ le_rfl p hpx hpy (fun _ hz => hz.2) hppos
      (fun a ha b hb hab =>
        hsep a ha.1.1 (hSneg a ha) b hb.1.1 (hSneg b hb) hab)
  have huW := hSW hu
  refine ⟨u, huW.1, hSneg u hu, ?_⟩
  exact budget_triangle_of_slack hK hxy.1 hxy.2.1 huW.1 hxy.2.2.1
    huW.2.1.symm huW.2.2.symm q hqx hqy hqu
    (fun z hz hzx hzy hzu => hq z ⟨hz, hzx, hzy⟩ hzu)

theorem budget_horizontal_separation {K : Set E}
    (t : E →ᵃ[ℝ] ℝ) {x y u v : E}
    (htxy : t y = t x) (htx : t x < 1)
    (hdir : y - x ∉ vectorSpan ℝ {z ∈ K | t z = 1})
    (hu : u ∈ K) (htu : t u = 1)
    (hv : v ∈ K) (htv : t v = 1) (huv : u ≠ v) :
    ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r y = 0 ∧ r u = 0 ∧ r v < 0 := by
  let C := {z ∈ K | t z = 1}
  have hdiff : v - u ∈ vectorSpan ℝ C :=
    budget_difference_mem (F := C) ⟨hu, htu⟩ ⟨hv, htv⟩
  have hnot : v - u ∉ Submodule.span ℝ ({y - x} : Set E) := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have ha0 : a ≠ 0 := by
      intro he
      rw [he, zero_smul] at ha
      exact huv (sub_eq_zero.mp ha.symm).symm
    apply hdir
    have hm := (vectorSpan ℝ C).smul_mem a⁻¹ hdiff
    rw [← ha, inv_smul_smul₀ ha0] at hm
    exact hm
  obtain ⟨l, hld, hlv⟩ := budget_linear_separate (y - x) (v - u) hnot
  obtain ⟨r, hrx, hru, hrx'⟩ :=
    budget_adjust_height l t x u (by rw [htu]; exact htx.ne)
  refine ⟨r, hrx, ?_, ?_, ?_⟩
  · rw [hrx' y htxy, hld]
  · rw [hru u rfl, sub_self, map_zero]
  · rw [hru v (htv.trans htu.symm)]
    exact hlv

/-- **Lemma 6.1 (`\label{lem:charges}`):** Lower bounds on external triangular two-faces incident
to middle vertices and horizontal middle edges not parallel to `vectorSpan ℝ C`. -/
theorem lemma_6_1 {K : Set E} (hPoly : IsPolytope K) (hd : 3 ≤ affineDim K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {x ∈ K | t x = 0})
    (hmid : ∀ x, IsVertex K x → 0 < t x → t x < 1 →
      ({F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
        ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 0 ∧ t v = 0}.ncard + 1 ≥
        {u : E | IsEdgeNeighbor K x u ∧ t u = 0}.ncard) ∧
      ({F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
        ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 1 ∧ t v = 1}.ncard + 1 ≥
        {u : E | IsEdgeNeighbor K x u ∧ t u = 1}.ncard)) :
    ∀ x y : E, IsEdgeNeighbor K x y → 0 < t x → t x < 1 → 0 < t y → t y < 1 →
      (y - x) ∉ vectorSpan ℝ {z ∈ K | t z = 1} →
      ∃ F : Set E, IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧ y ∈ F ∧
        ∃ u ∈ F, IsVertex K u ∧ t u = 1 := by
  intro x y hxy hx0 hx1 hy0 hy1 hdir
  obtain ⟨_, ⟨a, ha, hta⟩, hlevels⟩ :=
    budget_height_levels hPoly h3 t ht hB hxy.1 hx0 hx1
  have htxy : t y = t x := by
    rcases hlevels y hxy.2.1 with h | h | h
    · linarith
    · exact h
    · linarith
  let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (t x) - t
  have hg : ∀ z, g z = t x - t z := fun _ => rfl
  have htop : ∀ z, IsVertex K z → g z < 0 → t z = 1 := by
    intro z hz hgz
    rw [hg] at hgz
    rcases hlevels z hz with h | h | h
    · linarith
    · linarith
    · exact h
  have hgx : g x = 0 := by rw [hg, sub_self]
  have hgy : g y = 0 := by rw [hg, htxy, sub_self]
  have hga : g a < 0 := by rw [hg, hta]; linarith
  obtain ⟨u, hu, hgu, F, hF, htri, hxF, hyF, huF, _⟩ :=
    budget_edge_triangle hPoly hxy g hgx hgy ⟨a, ha, hga⟩
      (fun u hu hgu v hv hgv huv =>
        budget_horizontal_separation t htxy hx1 hdir hu.1 (htop u hu hgu)
          hv.1 (htop v hv hgv) huv)
  exact ⟨F, hF, htri, hxF, hyF, u, huF, hu, htop u hu hgu⟩

theorem budget_end_separation {K : Set E}
    (t : E →ᵃ[ℝ] ℝ) {x y u v : E}
    (hy : IsVertex K y) (hu : IsVertex K u) (hv : IsVertex K v)
    (hxy : t x ≠ t y) (huy : t u = t y) (hvy : t v = t y)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) :
    ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r y = 0 ∧ r u = 0 ∧ r v < 0 := by
  have hnc := budget_noncollinear hu hy hv hyu.symm huv hyv
  obtain ⟨l, hly, hlv⟩ := budget_linear_separate (y - u) (v - u) hnc
  obtain ⟨r, hrx, hru, _⟩ :=
    budget_adjust_height l t x u (by rw [huy]; exact hxy)
  refine ⟨r, hrx, ?_, ?_, ?_⟩
  · rw [hru y huy.symm, hly]
  · rw [hru u rfl, sub_self, map_zero]
  · rw [hru v (hvy.trans huy.symm)]
    exact hlv

/-- A lower-valued neighbor in a triangular face can be found by rotating a slack
of the current edge toward the slack of a fixed root edge. -/
theorem budget_descending_triangle {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x a y : E} {b : ℝ}
    (ha : IsEdgeNeighbor K x a) (hta : t a = b)
    (hy : IsEdgeNeighbor K x y) (hty : t y = b) (hya : y ≠ a)
    (hxb : t x ≠ b)
    (hside : ∀ z, IsVertex K z →
      t z = b ∨ (t x - t z) / (t x - b) ≤ 0)
    (f : E →ᵃ[ℝ] ℝ) (hfx : f x = 0) (hfa : f a = 0)
    (hfn : ∀ z ∈ K, 0 ≤ f z)
    (hfp : ∀ z, IsVertex K z → z ≠ x → z ≠ a → 0 < f z) :
    ∃ F : Set E, IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧ y ∈ F ∧
      (∃ u ∈ F, IsVertex K u ∧ t u = b ∧ u ≠ y ∧ f u < f y) ∧
      (∀ z, IsVertex F z → z ≠ y → f z < f y) := by
  have hfy := hfp y hy.2.1 hy.2.2.1.symm hya
  let c := f y / (t x - b)
  let g : E →ᵃ[ℝ] ℝ :=
    f - c • (AffineMap.const ℝ E (t x) - t)
  have hg : ∀ z, g z = f z - c * (t x - t z) := fun _ => rfl
  have hc : c * (t x - b) = f y :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hxb)
  have hgx : g x = 0 := by rw [hg, hfx]; ring
  have hgy : g y = 0 := by rw [hg, hty, hc, sub_self]
  have hga : g a < 0 := by rw [hg, hta, hc, hfa]; linarith
  have hneg : ∀ z, IsVertex K z → g z < 0 → t z = b ∧ f z < f y := by
    intro z hz hgz
    rw [hg] at hgz
    rcases hside z hz with he | he
    · rw [he, hc] at hgz
      exact ⟨he, by linarith⟩
    · have hmul := mul_nonpos_of_nonneg_of_nonpos hfy.le he
      have heq : c * (t x - t z) = f y * ((t x - t z) / (t x - b)) := by
        dsimp [c]
        ring
      rw [heq] at hgz
      have := hfn z hz.1
      linarith
  have hne : ∀ z, g z < 0 → y ≠ z := by
    intro z hz he
    rw [← he, hgy] at hz
    exact lt_irrefl _ hz
  have hsep : ∀ u, IsVertex K u → g u < 0 →
      ∀ v, IsVertex K v → g v < 0 → u ≠ v →
      ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r y = 0 ∧ r u = 0 ∧ r v < 0 := by
    intro u hu hgu v hv hgv huv
    exact budget_end_separation t hy.2.1 hu hv
      (by rw [hty]; exact hxb)
      ((hneg u hu hgu).1.trans hty.symm)
      ((hneg v hv hgv).1.trans hty.symm)
      (hne u hgu) (hne v hgv) huv
  obtain ⟨u, hu, hgu, F, hF, htri, hxF, hyF, huF, hV⟩ :=
    budget_edge_triangle hK hy g hgx hgy ⟨a, ha.2.1, hga⟩ hsep
  obtain ⟨htu, hfu⟩ := hneg u hu hgu
  refine ⟨F, hF, htri, hxF, hyF, ⟨u, huF, hu, htu, (hne u hgu).symm, hfu⟩, ?_⟩
  intro z hz hzy
  have hm : z ∈ ({x, y, u} : Set E) := by
    rw [← hV]
    exact hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | he | rfl
  · rwa [hfx]
  · exact (hzy he).elim
  · exact hfu

theorem budget_one_end_charges {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (x : E) (b : ℝ) (hxb : t x ≠ b)
    (hside : ∀ z, IsVertex K z →
      t z = b ∨ (t x - t z) / (t x - b) ≤ 0) :
    {u : E | IsEdgeNeighbor K x u ∧ t u = b}.ncard ≤
      {F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
        ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = b ∧ t v = b}.ncard + 1 := by
  classical
  let S := {u : E | IsEdgeNeighbor K x u ∧ t u = b}
  let T := {F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
    ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = b ∧ t v = b}
  change S.ncard ≤ T.ncard + 1
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨f, hfx, hfa, hfn, hfp⟩ := budget_edge_slack ha.1
    let R := S \ {a}
    have hRfin : R.Finite :=
      (budget_finite_vertices hK).subset (fun _ hz => hz.1.1.2.1)
    have hTfin : T.Finite :=
      (budget_finite_faces hK).subset (fun _ hF => hF.1.1)
    have hex : ∀ y ∈ R, ∃ F ∈ T, IsVertex F y ∧
        ∀ z, IsVertex F z → z ≠ y → f z < f y := by
      intro y hy
      have hya : y ≠ a := hy.2
      obtain ⟨F, hF, htri, hxF, hyF, ⟨u, huF, _, htu, huy, _⟩, hmax⟩ :=
        budget_descending_triangle hK t ha.1 ha.2 hy.1.1 hy.1.2 hya hxb
          hside f hfx hfa hfn hfp
      refine ⟨F, ⟨hF, htri, hxF, u, y, huy, huF, hyF, htu, hy.1.2⟩, ?_, hmax⟩
      exact budget_vertex_restrict hF.1.1 hy.1.1.2.1 hyF
    choose! F hFT hFV hmax using hex
    have hinj : Set.InjOn F R := by
      intro y hy z hz he
      by_contra hne'
      have hz' : IsVertex (F y) z := by rw [he]; exact hFV z hz
      have hy' : IsVertex (F z) y := by rw [← he]; exact hFV y hy
      exact (hmax y hy z hz' (Ne.symm hne')).not_ge (hmax z hz y hy' hne').le
    have hsub : F '' R ⊆ T := by
      rintro _ ⟨y, hy, rfl⟩
      exact hFT y hy
    have hRT : R.ncard ≤ T.ncard := by
      have hinj' : Set.InjOn F (↑hRfin.toFinset : Set E) := by
        rw [hRfin.coe_toFinset]
        exact hinj
      have he : (F '' R).ncard = R.ncard := by
        rw [← hRfin.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset,
          Set.ncard_coe_finset, Finset.card_image_of_injOn hinj']
      exact he.symm.le.trans (Set.ncard_le_ncard hsub hTfin)
    have hSR : S ⊆ insert a R := by
      intro y hy
      by_cases he : y = a
      · exact Or.inl he
      · exact Or.inr ⟨hy, he⟩
    calc
      S.ncard ≤ (insert a R).ncard := Set.ncard_le_ncard hSR (hRfin.insert a)
      _ ≤ R.ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ T.ncard + 1 := Nat.add_le_add_right hRT 1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **Lemma 6.1 (vertex charges part):** At every middle vertex `x`, at least `l(x) - 1`
triangles have apex `x` and base edge on `B`, and at least `a(x) - 1` have apex `x` and base
edge on `C`. -/
theorem lemma_6_1_vertex_charges {K : Set E} (hPoly : IsPolytope K) (hd : 3 ≤ affineDim K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {x ∈ K | t x = 0})
    {x : E} (hx : IsVertex K x) (hx0 : 0 < t x) (hx1 : t x < 1) :
    ({u : E | IsEdgeNeighbor K x u ∧ t u = 0}.ncard ≤
      {F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
        ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 0 ∧ t v = 0}.ncard + 1) ∧
    ({u : E | IsEdgeNeighbor K x u ∧ t u = 1}.ncard ≤
      {F : Set E | IsTwoFace K F ∧ IsTriangle F ∧ x ∈ F ∧
        ∃ u v, u ≠ v ∧ u ∈ F ∧ v ∈ F ∧ t u = 1 ∧ t v = 1}.ncard + 1) := by
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hPoly h3 t ht hB hx hx0 hx1
  constructor
  · apply budget_one_end_charges hPoly t x 0 hx0.ne'
    intro z hz
    rcases hlevels z hz with h | h | h
    · exact Or.inl h
    · right
      rw [h, sub_self, zero_div]
    · right
      rw [h, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1.le) hx0.le
  · apply budget_one_end_charges hPoly t x 1 hx1.ne
    intro z hz
    rcases hlevels z hz with h | h | h
    · right
      rw [h, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos hx0.le (sub_nonpos.mpr hx1.le)
    · right
      rw [h, sub_self, zero_div]
    · exact Or.inl h

def BudgetBound (K : Set E) : Prop :=
  ((illuminationNumber K : ℝ) ≤
    3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2) ∧
  (0 < triangularTwoFaceCount K →
    (illuminationNumber K : ℝ) <
      3 * (2 : ℝ) ^ (affineDim K - 2) + (triangularTwoFaceCount K : ℝ) / 2)

theorem budget_of_strong_bound {K : Set E}
    (h : illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2)) :
    BudgetBound K := by
  have hr : (illuminationNumber K : ℝ) ≤ 3 * (2 : ℝ) ^ (affineDim K - 2) := by
    exact_mod_cast h
  constructor
  · exact hr.trans (le_add_of_nonneg_right (by positivity))
  · intro hT
    have ht : (0 : ℝ) < triangularTwoFaceCount K := by exact_mod_cast hT
    exact lt_of_le_of_lt hr (lt_add_of_pos_right _ (half_pos ht))

theorem budget_planar {K : Set E} (hK : IsPolytope K)
    (hd : affineDim K = 2) (hnot : ¬ IsParallelotope K) :
    BudgetBound K := by
  apply budget_of_strong_bound
  simpa [hd] using lemma_2_1 hK hd hnot

theorem budget_vertex_generated {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hnot : ¬ IsParallelotope K) (hvg : IsVertexGenerated K) :
    BudgetBound K := by
  have ht := theorem_1_6_proof.1 hK hd h3
  obtain ⟨a, b, ks, hne, hks, he⟩ := (ht.out 1 4).mp hvg
  have hc := theorem_1_7_proof hne hks he
  exact budget_of_strong_bound (hc.2.2.2 hnot).1

theorem budget_triangle_not_generated {F : Set E} (ht : IsTriangle F) :
    ¬ IsVertexGenerated F := by
  classical
  intro hvg
  obtain ⟨hp, _, hcard⟩ := ht
  have hfin := budget_finite_vertices hp
  have hc : hfin.toFinset.card = 3 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := Finset.card_eq_three.mp hc
  have hV : {v | IsVertex F v} = {x, y, z} := by
    rw [← hfin.coe_toFinset, he]
    simp
  have hx : IsVertex F x := by
    change x ∈ {v | IsVertex F v}
    rw [hV]
    simp
  have hy : IsVertex F y := by
    change y ∈ {v | IsVertex F v}
    rw [hV]
    simp
  have hz : IsVertex F z := by
    change z ∈ {v | IsVertex F v}
    rw [hV]
    simp
  let p := (1 / 3 : ℝ) • x + (2 / 3 : ℝ) •
    ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ F :=
    hp.convex hy.1 hz.1 (by norm_num) (by norm_num) (by norm_num)
  have hpF : p ∈ F :=
    hp.convex hx.1 hmid (by norm_num) (by norm_num) (by norm_num)
  have hm : (2 : ℝ) • p ∈
      ⋃ v ∈ {v : E | IsVertex F v}, (fun w => w + v) '' F := by
    rw [hvg]
    exact ⟨p, hpF, rfl⟩
  obtain ⟨v, hmv⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hv, w, hw, hwe⟩ := Set.mem_iUnion.mp hmv
  have hsum : ∀ l : E →ₗ[ℝ] ℝ,
      3 * l w + 3 * l v = 2 * (l x + l y + l z) := by
    intro l
    have h := congrArg l hwe
    change l (w + v) = l ((2 : ℝ) • p) at h
    simp only [p, map_add, map_smul, smul_eq_mul] at h
    linarith
  have hcontra : ∀ a b c : E, IsVertex F a → IsVertex F b → IsVertex F c →
      a ≠ b → a ≠ c → b ≠ c →
      {u | IsVertex F u} = {a, b, c} →
      (∀ l : E →ₗ[ℝ] ℝ, 3 * l w + 3 * l c = 2 * (l a + l b + l c)) →
      False := by
    intro a b c ha hb hc hab hac hbc hverts heq
    obtain ⟨l, hlb, hlc⟩ :=
      budget_linear_separate (b - a) (c - a)
        (budget_noncollinear ha hb hc hab hac hbc)
    rw [map_sub] at hlb hlc
    have hb' : l b = l a := sub_eq_zero.mp hlb
    have hl : ∀ u, IsVertex F u → l.toAffineMap u ∈ Set.Iic (l a) := by
      intro u hu
      have hu' : u ∈ ({a, b, c} : Set E) := by
        rw [← hverts]
        exact hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
      change l u ≤ l a
      rcases hu' with rfl | rfl | rfl
      · exact le_rfl
      · exact hb'.le
      · linarith
    have hw' : l w ≤ l a :=
      budget_vertex_range hp l.toAffineMap (convex_Iic _) hl w hw
    have := heq l
    linarith
  rw [hV] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hv | hv | hv <;> subst v
  · apply hcontra y z x hy hz hx hyz hxy.symm hxz.symm
    · rw [hV]
      ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · intro l
      linarith [hsum l]
  · apply hcontra x z y hx hz hy hxz hxy hyz.symm
    · rw [hV]
      ext a
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · intro l
      linarith [hsum l]
  · exact hcontra x y z hx hy hz hxy hxz hyz hV hsum

theorem budget_zero_of_generated {K : Set E}
    (hK : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K) (hvg : IsVertexGenerated K) :
    triangularTwoFaceCount K = 0 := by
  have hfaces : ∀ F, IsTwoFace K F → IsVertexGenerated F :=
    ((theorem_1_6_proof.1 hK hd h3).out 1 2).mp hvg
  have hempty : {F : Set E | IsTwoFace K F ∧ IsTriangle F} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro F hF
    exact budget_triangle_not_generated hF.2 (hfaces F hF.1)
  unfold triangularTwoFaceCount
  rw [hempty]
  simp

theorem budget_equiv_image
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set E} (e : E ≃ₗ[ℝ] G) (hK : IsPolytope K) (h3 : IsThreeLevel K) :
    IsPolytope (e '' K) ∧ IsThreeLevel (e '' K) := by
  classical
  let a := e.toLinearMap.toAffineMap
  let b := e.symm.toLinearMap.toAffineMap
  have hab : ∀ z, a (b z) = z := fun z => e.apply_symm_apply z
  have hba : ∀ z, b (a z) = z := fun z => e.symm_apply_apply z
  have ha : Function.Injective a := e.injective
  have hb : Function.Injective b := e.symm.injective
  change IsPolytope (a '' K) ∧ IsThreeLevel (a '' K)
  constructor
  · obtain ⟨S, hS⟩ := hK
    refine ⟨S.image a, ?_⟩
    rw [hS, AffineMap.image_convexHull, Finset.coe_image]
  · intro F hF p hp hFp
    let B := b '' F
    have hBK : B ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hF.1 hz
      rwa [hba]
    have hFB : a '' B = F := by
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rwa [hab]
      · intro hz
        exact ⟨b z, ⟨z, hz, rfl⟩, hab z⟩
    have hBdef : B = {z ∈ K | (p.comp a) z = 0} := by
      ext z
      constructor
      · intro hz
        have hm : a z ∈ F := by
          rw [← hFB]
          exact ⟨z, hz, rfl⟩
        rw [hFp] at hm
        exact ⟨hBK hz, hm.2⟩
      · intro hz
        have hm : a z ∈ F := by
          rw [hFp]
          exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
        exact ⟨a z, hm, hba z⟩
    have hpn : ∀ z ∈ K, 0 ≤ (p.comp a) z :=
      fun z hz => hp (a z) ⟨z, hz, rfl⟩
    have hBdim : affineDim B + 1 = affineDim K := by
      have h1 : affineDim B = affineDim F :=
        affineDim_image_of_injOn b hb.injOn
      have h2 : affineDim (a '' K) = affineDim K :=
        affineDim_image_of_injOn a ha.injOn
      rw [h1, hF.2.2.2.2, h2]
    have hB : IsFacet K B := by
      refine ⟨hBK, hF.2.1.image b, ?_, ⟨p.comp a, hpn, hBdef⟩, hBdim⟩
      intro he
      rw [he] at hBdim
      omega
    have hcount := h3 B hB (p.comp a) hpn hBdef
    have hvertices : {v | IsVertex (a '' K) v} ⊆ a '' {v | IsVertex K v} := by
      change Set.extremePoints ℝ (a '' K) ⊆ a '' Set.extremePoints ℝ K
      have he : a '' K = convexHull ℝ (a '' Set.extremePoints ℝ K) := by
        rw [← AffineMap.image_convexHull, ← hK.eq_convexHull_extremePoints]
      rw [he]
      exact extremePoints_convexHull_subset
    have hsub : p '' {v | IsVertex (a '' K) v} ⊆
        (p.comp a) '' {v | IsVertex K v} := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hvertices hv
      exact ⟨u, hu, rfl⟩
    exact (Set.ncard_le_ncard hsub
      ((budget_finite_vertices hK).image (p.comp a))).trans hcount

theorem budget_product_rank (a : ℕ) :
    Module.finrank ℝ (VGProductSpace a 0 [3]) = a + 2 := by
  have hline : Module.finrank ℝ (diagLine 3) = 1 := by
    unfold diagLine
    apply finrank_span_singleton
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num at h0
  have hquot : Module.finrank ℝ (diagCubeQuotientSpace 3) = 2 := by
    have he := Submodule.finrank_quotient_add_finrank (diagLine 3)
    rw [hline] at he
    have hr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hr] at he
    change Module.finrank ℝ ((Fin 3 → ℝ) ⧸ diagLine 3) = 2
    omega
  have hlast :
      Module.finrank ℝ
        ((i : Fin ([3] : List ℕ).length) →
          diagCubeQuotientSpace (([3] : List ℕ).get i)) = 2 := by
    rw [Module.finrank_pi_fintype]
    simp [hquot]
  have hempty : Module.finrank ℝ (Fin 0 → Fin 2 → ℝ) = 0 := by
    rw [Module.finrank_pi_fintype]
    simp
  unfold VGProductSpace
  rw [Module.finrank_prod, Module.finrank_prod, hlast, hempty]
  simp

theorem budget_sharp_example (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : Set (Fin d → ℝ),
      IsPolytope K ∧ affineDim K = d ∧ IsThreeLevel K ∧ ¬ IsParallelotope K ∧
      triangularTwoFaceCount K = 0 ∧ illuminationNumber K = 3 * 2 ^ (d - 2) := by
  classical
  let a := d - 2
  have had : a + 2 = d := Nat.sub_add_cancel hd
  have hne : 1 ≤ a + 0 + ([3] : List ℕ).length := by simp
  have hks : ∀ k ∈ ([3] : List ℕ), 3 ≤ k := by simp
  let P := vgProduct a 0 [3]
  obtain ⟨hp, h3p⟩ := theorem_1_6_proof.{0}.2 a 0 [3] hne hks
  have hr : Module.finrank ℝ (VGProductSpace a 0 [3]) = d :=
    (budget_product_rank a).trans had
  let e : VGProductSpace a 0 [3] ≃ₗ[ℝ] (Fin d → ℝ) :=
    (Module.finBasisOfFinrankEq ℝ (VGProductSpace a 0 [3]) hr).equivFun
  let K := e '' P
  obtain ⟨hK, h3⟩ := budget_equiv_image e hp h3p
  have he : IsAffineEquivSet K (vgProduct a 0 [3]) := by
    refine ⟨e.symm.toLinearMap.toAffineMap, e.symm.injective.injOn, ?_⟩
    change e.symm '' (e '' P) = P
    ext v
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [e.symm_apply_apply]
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  obtain ⟨hdim, _, hcount, _⟩ := theorem_1_7_proof hne hks he
  have hdim' : affineDim K = d := by
    simpa [had] using hdim
  have hcount' : illuminationNumber K = 3 * 2 ^ (d - 2) := by
    have hc : Nat.choose 3 (3 / 2) = 3 := by decide
    simpa [a, hc, mul_comm] using hcount
  have hnot : ¬ IsParallelotope K := by
    intro hpar
    have hi := illuminationNumber_of_isParallelotope hpar
    rw [hdim', hcount'] at hi
    have hpow : (2 : ℕ) ^ d = 2 ^ (d - 2) * 4 := by
      calc
        (2 : ℕ) ^ d = 2 ^ (d - 2 + 2) := by rw [Nat.sub_add_cancel hd]
        _ = _ := by rw [pow_add]; norm_num
    rw [hpow] at hi
    have hp2 : 0 < (2 : ℕ) ^ (d - 2) := by positivity
    omega
  have hd1 : 1 ≤ affineDim K := by omega
  have hvg : IsVertexGenerated K := by
    apply ((theorem_1_6_proof.1 hK hd1 h3).out 4 1).mp
    exact ⟨a, 0, [3], hne, hks, he⟩
  exact ⟨K, hK, hdim', h3, hnot, budget_zero_of_generated hK hd1 h3 hvg, hcount'⟩

theorem budget_vertex_frontier {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) {x : E} (hx : IsVertex K x) :
    x ∈ intrinsicFrontier ℝ K := by
  rw [intrinsicFrontier_eq_sdiff hK.isClosed]
  refine ⟨hx.1, ?_⟩
  intro hi
  obtain ⟨y, hy⟩ :=
    (hK.isConvexBody ⟨x, hx.1⟩).intrinsicFrontier_nonempty hd
  rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hy
  have hxy : x ≠ y := by
    intro he
    exact hy.2 (he ▸ hi)
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_pos_forall_add_smul_mem_intrinsicInterior hi
      (budget_difference_mem hy.1 hx.1)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let z := x + r • (x - y)
  have hz : z ∈ intrinsicInterior ℝ K :=
    hstep r (by rw [abs_of_pos hr]; exact half_lt_self hδ)
  have hzK : z ∈ K := by
    obtain ⟨w, hw, hwz⟩ := hz
    have hw' := interior_subset hw
    rw [← hwz]
    exact hw'
  have hxz : x ≠ z := by
    intro he
    have hh : x + r • (x - y) = x + 0 := by
      rw [add_zero]
      exact he.symm
    exact (smul_ne_zero hr.ne' (sub_ne_zero.mpr hxy)) (add_left_cancel hh)
  apply budget_no_open_segment hx hy.1 hzK hxy hxz
  apply budget_between (by linarith : 1 < 1 + r)
  dsimp [z]
  module

theorem budget_end_frontiers {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    {z ∈ K | t z = 0} ⊆ intrinsicFrontier ℝ K ∧
    {z ∈ K | t z = 1} ⊆ intrinsicFrontier ℝ K := by
  have hbounds : ∀ z ∈ K, t z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    rw [← ht]
    exact ⟨z, hz, rfl⟩
  have h0 : (0 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, hta⟩ := h0
  obtain ⟨b, hb, htb⟩ := h1
  have hdiff : ∀ u v, t.linear u - t.linear v = t u - t v := by
    intro u v
    have he := t.map_vadd v (u - v)
    simp only [vadd_eq_add, sub_add_cancel, map_sub] at he
    linarith
  have hant : ∀ x ∈ K, t x = 0 → ∀ y ∈ K, t y = 1 → AreAntipodal K x y := by
    intro x hx htx y hy hty
    refine ⟨hx, hy, t.linear, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz0, hz1⟩ := hbounds z hz
      constructor
      · linarith [hdiff z x]
      · linarith [hdiff y z]
    · linarith [hdiff y x]
  constructor
  · intro x hx
    exact (mem_intrinsicFrontier_of_areAntipodal hK.isClosed
      (hant x hx.1 hx.2 b hb htb)).1
  · intro y hy
    exact (mem_intrinsicFrontier_of_areAntipodal hK.isClosed
      (hant a ha hta y hy.1 hy.2)).2

def BudgetCharge (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) (F : Set E) : Prop :=
  IsTwoFace K F ∧ IsTriangle F ∧ IsVertex F x ∧ 0 < t x ∧ t x < 1 ∧
    (∃ y, IsVertex F y ∧ y ≠ x) ∧
    ∀ y, IsVertex F y → y ≠ x → t y = 0

def budgetExceptions (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x | ∃ F, BudgetCharge K t x F}

def budgetTriangles (K : Set E) : Set (Set E) :=
  {F | IsTwoFace K F ∧ IsTriangle F}

theorem budget_finite_triangles {K : Set E} (hK : IsPolytope K) :
    (budgetTriangles K).Finite :=
  (budget_finite_faces hK).subset (fun _ h => h.1.1)

theorem budget_finite_exceptions {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) : (budgetExceptions K t).Finite := by
  apply (budget_finite_vertices hK).subset
  rintro x ⟨F, hF⟩
  exact IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1

theorem budget_triangle_vertices {F : Set E} (hF : IsTriangle F)
    {x y z : E} (hx : IsVertex F x) (hy : IsVertex F y) (hz : IsVertex F z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ w, IsVertex F w → w = x ∨ w = y ∨ w = z := by
  classical
  let S : Finset E := {x, y, z}
  have hcard : S.card = 3 := by simp [S, hxy, hxz, hyz]
  have hsub : (S : Set E) ⊆ {v | IsVertex F v} := by
    intro w hw
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have he : (S : Set E) = {v | IsVertex F v} := by
    by_contra hn
    have hlt := Set.ncard_lt_ncard
      (show (S : Set E) ⊂ {v | IsVertex F v} from
        ⟨hsub, fun h => hn (Set.Subset.antisymm hsub h)⟩)
      (budget_finite_vertices hF.1)
    rw [Set.ncard_coe_finset, hcard, hF.2.2] at hlt
    omega
  intro w hw
  have hm : w ∈ (S : Set E) := by
    rw [he]
    exact hw
  simpa only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hm

theorem budget_exception_of_two {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x a y : E}
    (hx0 : 0 < t x) (hx1 : t x < 1)
    (ha : IsEdgeNeighbor K x a) (hta : t a = 0)
    (hy : IsEdgeNeighbor K x y) (hty : t y = 0) (hya : y ≠ a)
    (hlevels : ∀ z, IsVertex K z → t z = 0 ∨ t z = t x ∨ t z = 1) :
    x ∈ budgetExceptions K t := by
  have hside : ∀ z, IsVertex K z →
      t z = 0 ∨ (t x - t z) / (t x - 0) ≤ 0 := by
    intro z hz
    rcases hlevels z hz with h | h | h
    · exact Or.inl h
    · right
      rw [h, sub_self, zero_div]
    · right
      rw [h, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1.le) hx0.le
  obtain ⟨f, hfx, hfa, hfn, hfp⟩ := budget_edge_slack ha
  obtain ⟨F, hF, htri, hxF, hyF, ⟨u, huF, hu, htu, huy, _⟩, _⟩ :=
    budget_descending_triangle hK t ha hta hy hty hya hx0.ne'
      hside f hfx hfa hfn hfp
  have hx' := budget_vertex_restrict hF.1.1 hy.1 hxF
  have hy' := budget_vertex_restrict hF.1.1 hy.2.1 hyF
  have hu' := budget_vertex_restrict hF.1.1 hu huF
  have hxu : x ≠ u := by
    intro he
    rw [he, htu] at hx0
    exact lt_irrefl _ hx0
  refine ⟨F, hF, htri, hx', hx0, hx1, ⟨y, hy', hy.2.2.1.symm⟩, ?_⟩
  intro z hz hzx
  rcases budget_triangle_vertices htri hx' hy' hu'
      hy.2.2.1 hxu huy.symm z hz with he | he | he
  · exact (hzx he).elim
  · exact he ▸ hty
  · exact he ▸ htu

theorem budget_regular_endpoint {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hmin : minFace K t = {z ∈ K | t z = 0})
    {x : E} (hx : IsVertex K x) (hx0 : 0 < t x) (hx1 : t x < 1)
    (hreg : x ∉ budgetExceptions K t) :
    ∃ u, IsVertex (minFace K t) u ∧
      ∀ w, IsVertex (minFace K t) w → DescendingEdgePath K t x w → w = u := by
  obtain ⟨⟨a, ha, hta⟩, _, hlevels⟩ :=
    budget_height_levels hK h3 t ht hB hx hx0 hx1
  have hnn : ∀ z ∈ K, 0 ≤ t z := by
    intro z hz
    have hm : t z ∈ t '' K := ⟨z, hz, rfl⟩
    rw [ht] at hm
    exact hm.1
  have hzero : ∀ z, IsVertex (minFace K t) z → t z = 0 := by
    intro z hz
    have hm := hz.1
    rw [hmin] at hm
    exact hm.2
  have hdesc : ∀ y, IsVertex K y → t y < t x → t y = 0 := by
    intro y hy hlt
    rcases hlevels y hy with h | h | h
    · exact h
    · linarith
    · linarith
  have hstep : ∀ w, IsVertex (minFace K t) w →
      DescendingEdgePath K t x w → IsEdgeNeighbor K x w := by
    intro w hw hp
    have htw := hzero w hw
    cases hp with
    | refl => linarith
    | step hxy hlt htail =>
      have hty := hdesc _ hxy.2.1 hlt
      cases htail with
      | refl => exact hxy
      | step hyz hylt _ =>
        have hz0 := hnn _ hyz.2.1.1
        linarith
  by_cases hex : ∃ u, IsVertex (minFace K t) u ∧ DescendingEdgePath K t x u
  · obtain ⟨u, hu, hp⟩ := hex
    refine ⟨u, hu, ?_⟩
    intro w hw hpw
    by_contra hwu
    exact hreg (budget_exception_of_two hK t hx0 hx1
      (hstep u hu hp) (hzero u hu) (hstep w hw hpw) (hzero w hw) hwu hlevels)
  · have ham : a ∈ minFace K t := by
      rw [hmin]
      exact ⟨ha.1, hta⟩
    have ham' := budget_vertex_restrict
      (show minFace K t ⊆ K from fun _ hz => hz.1) ha ham
    exact ⟨a, ham', fun w hw hp => (hex ⟨w, hw, hp⟩).elim⟩

theorem budget_transfer_regular {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0}) :
    ∃ V : Finset E, V.card ≤ illuminationNumber {z ∈ K | t z = 0} ∧
      ∀ x, IsVertex K x → t x < 1 → x ∉ budgetExceptions K t →
        ∃ v ∈ V, IlluminatesBy K v x := by
  classical
  let B := {z ∈ K | t z = 0}
  have hBe : IsExposedFace K B :=
    ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBp := IsExposedFace.isPolytope hK hBe
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hBd1 : 1 ≤ affineDim B := by omega
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K))
  have hbounds : ∀ z ∈ K, t z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    rw [← ht]
    exact ⟨z, hz, rfl⟩
  obtain ⟨a, ha, hta⟩ := hB.2.1
  have htop : (1 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨b, hb, htb⟩ := htop
  have hmin : minFace K t = B := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, ?_⟩
      exact le_antisymm ((hz.2 a ha).trans hta.le) (hbounds z hz.1).1
    · intro hz
      exact ⟨hz.1, fun w hw => hz.2.le.trans (hbounds w hw).1⟩
  have hmin0 : ∀ z ∈ minFace K t, t z = 0 := by
    rw [hmin]
    exact fun _ hz => hz.2
  have hminfacet : IsFacet K (minFace K t) := by
    rw [hmin]
    exact hB
  obtain ⟨V, hcard, hV⟩ :=
    exists_finset_illuminates_of_illuminationNumber
      (hBp.isConvexBody hBe.2.1) hBd1
  let S := {x | IsVertex K x ∧ 0 < t x ∧ t x < 1 ∧ x ∉ budgetExceptions K t}
  have hSfin : S.Finite :=
    (budget_finite_vertices hK).subset (fun _ hx => hx.1)
  have hSfront : S ⊆ intrinsicFrontier ℝ K := by
    intro x hx
    exact budget_vertex_frontier hK (by omega) hx.1
  have hVS : IlluminatesSet K (V : Set E) S := by
    intro x hx
    obtain ⟨hxv, hx0, hx1, hreg⟩ := hx
    obtain ⟨u, hu, huniq⟩ :=
      budget_regular_endpoint hK h3 t ht hB hmin hxv hx0 hx1 hreg
    have htr := (lemma_2_5_part1 hK (by omega) t
      (fun z hz => (hbounds z hz).1) hmin0 hxv hx0
      ⟨b, hb, by linarith⟩ hu huniq).2 hminfacet
    rw [hmin] at hu htr
    obtain ⟨v, hv, hvu⟩ := hV u (budget_vertex_frontier hBp hBd1 hu)
    exact ⟨v, hv, htr v hvu⟩
  obtain ⟨W, hW, hWB, hWS⟩ := lemma_2_2 hbody hBe
    (budget_end_frontiers hK t ht).1 hSfin.isCompact hSfront (Or.inl ⟨hBd1, hV⟩) hVS
  refine ⟨W, hW.trans hcard.le, ?_⟩
  intro x hx hx1 hreg
  rcases (hbounds x hx.1).1.eq_or_lt with hx0 | hx0
  · exact hWB x ⟨hx.1, hx0.symm⟩
  · exact hWS x ⟨hx, hx0, hx1, hreg⟩

theorem budget_transfer_no_triangle {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hfree : HasNoTriangularTwoFace K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0}) :
    ∃ V : Finset E, V.card ≤ illuminationNumber {z ∈ K | t z = 0} ∧
      ∀ x, IsVertex K x → t x < 1 → ∃ v ∈ V, IlluminatesBy K v x := by
  obtain ⟨V, hcard, hV⟩ := budget_transfer_regular hK hd h3 t ht hB
  refine ⟨V, hcard, ?_⟩
  intro x hx hx1
  apply hV x hx hx1
  rintro ⟨F, hF⟩
  exact hfree F hF.1 hF.2.1

theorem budget_transfer_cost {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (W : Finset E)
    (hW : ∀ z, IsVertex K z → t z = 1 → ∃ w ∈ W, IlluminatesBy K w z) :
    illuminationNumber K ≤ illuminationNumber {z ∈ K | t z = 0} +
      W.card + (budgetExceptions K t).ncard := by
  classical
  obtain ⟨V, hcard, hV⟩ := budget_transfer_regular hK hd h3 t ht hB
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K))
  obtain ⟨c, hc⟩ := hbody.intrinsicInterior_nonempty
  have hfin := budget_finite_exceptions hK t
  let U := hfin.toFinset.image (fun z => c - z)
  have hU : U.card ≤ (budgetExceptions K t).ncard := by
    have he : hfin.toFinset.card = (budgetExceptions K t).ncard := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact Finset.card_image_le.trans he.le
  have hcover : Illuminates K (((V ∪ W) ∪ U : Finset E) : Set E) := by
    apply illuminates_of_vertices hK
    intro z hz
    by_cases he : z ∈ budgetExceptions K t
    · refine ⟨c - z, Finset.mem_union.mpr (Or.inr ?_),
        illuminatesBy_of_mem_intrinsicInterior hc⟩
      exact Finset.mem_image.mpr ⟨z, by simpa using he, rfl⟩
    have hm : t z ∈ t '' K := ⟨z, hz.1, rfl⟩
    rw [ht] at hm
    rcases hm.2.eq_or_lt with htz | htz
    · obtain ⟨w, hw, hwz⟩ := hW z hz htz
      exact ⟨w, Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr hw))), hwz⟩
    · obtain ⟨v, hv, hvz⟩ := hV z hz htz he
      exact ⟨v, Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl hv))), hvz⟩
  have hi := illuminationNumber_le_of_illuminates
    (hbody.intrinsicFrontier_nonempty (by omega)) hcover
  have h1 := Finset.card_union_le V W
  have h2 := Finset.card_union_le (V ∪ W) U
  omega

theorem budget_small_face_cover {K A : Set E} (hK : IsConvexBody K)
    (hd : affineDim A ≤ 1) :
    ∃ W : Finset E, W.card ≤ 2 ∧
      ∀ z, IsVertex K z → z ∈ A → ∃ w ∈ W, IlluminatesBy K w z := by
  classical
  obtain ⟨c, hc⟩ := hK.intrinsicInterior_nonempty
  have hpair : ∃ x y : E, ∀ z, IsVertex K z → z ∈ A → z = x ∨ z = y := by
    by_cases hne : ∃ x, IsVertex K x ∧ x ∈ A
    · obtain ⟨x, hx, hxA⟩ := hne
      by_cases htwo : ∃ y, IsVertex K y ∧ y ∈ A ∧ x ≠ y
      · obtain ⟨y, hy, hyA, hxy⟩ := htwo
        refine ⟨x, y, ?_⟩
        intro z hz hzA
        by_contra! hn
        have hm := budget_difference_mem hxA hzA
        rw [budget_line_span hxA hyA hxy hd] at hm
        exact budget_noncollinear hx hy hz hxy hn.1.symm hn.2.symm hm
      · refine ⟨x, x, ?_⟩
        intro z hz hzA
        left
        by_contra hzx
        exact htwo ⟨z, hz, hzA, Ne.symm hzx⟩
    · exact ⟨0, 0, fun z hz hzA => (hne ⟨z, hz, hzA⟩).elim⟩
  obtain ⟨x, y, hxy⟩ := hpair
  refine ⟨{c - x, c - y}, ?_, ?_⟩
  · by_cases he : c - x = c - y <;> simp [he]
  · intro z hz hzA
    refine ⟨c - z, ?_, illuminatesBy_of_mem_intrinsicInterior hc⟩
    rcases hxy z hz hzA with he | he <;> simp [he]

theorem budget_no_triangle_cost {K : Set E}
    (hfree : HasNoTriangularTwoFace K) (h : BudgetBound K) :
    illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2) := by
  have he : {F : Set E | IsTwoFace K F ∧ IsTriangle F} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro F hF
    exact hfree F hF.1 hF.2
  have hT : triangularTwoFaceCount K = 0 := by
    unfold triangularTwoFaceCount
    rw [he]
    simp
  have hh := h.1
  rw [hT, Nat.cast_zero, zero_div, add_zero] at hh
  exact_mod_cast hh

def BudgetEasySplit (K : Set E) : Prop :=
  HasNoTriangularTwoFace K ∧
    ∃ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 ∧
      IsFacet K {z ∈ K | t z = 0} ∧
      (affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K ∨
        (affineDim {z ∈ K | t z = 1} + 1 = affineDim K ∧
          ¬ IsParallelotope {z ∈ K | t z = 0} ∧
          ¬ IsParallelotope {z ∈ K | t z = 1}))

theorem budget_easy_split {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hsplit : BudgetEasySplit K)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  classical
  obtain ⟨hfree, t, ht, hB, hgood⟩ := hsplit
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  let p : ℕ := 2 ^ (affineDim K - 2)
  have hp : 2 ≤ p := by
    calc
      2 = (2 : ℕ) ^ 1 := by norm_num
      _ ≤ 2 ^ (affineDim K - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K))
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hbounds : ∀ z ∈ K, t z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    rw [← ht]
    exact ⟨z, hz, rfl⟩
  have htop : (1 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨b, hb, htb⟩ := htop
  have hCe : IsExposedFace K C := by
    let q : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - t
    refine ⟨fun _ hz => hz.1, ⟨b, hb, htb⟩, q, ?_, ?_⟩
    · intro z hz
      exact sub_nonneg.mpr (hbounds z hz).2
    · ext z
      change (z ∈ K ∧ t z = 1) ↔ (z ∈ K ∧ 1 - t z = 0)
      rw [sub_eq_zero, eq_comm (a := (1 : ℝ))]
  change affineDim C + 2 ≤ affineDim K ∨
    (affineDim C + 1 = affineDim K ∧ ¬ IsParallelotope B ∧ ¬ IsParallelotope C) at hgood
  have hCd : affineDim C < affineDim K := by
    rcases hgood with h | ⟨h, _, _⟩ <;> omega
  have hcost : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A →
      illuminationNumber A ≤ 2 ^ affineDim A ∧
      (¬ IsParallelotope A → illuminationNumber A ≤ 3 * 2 ^ (affineDim A - 2)) := by
    intro A hA hlt hdA
    have hstrong : ¬ IsParallelotope A →
        illuminationNumber A ≤ 3 * 2 ^ (affineDim A - 2) := by
      intro hnot
      exact budget_no_triangle_cost
        (IsExposedFace.hasNoTriangularTwoFace hK hfree hA) (ih A hA hlt hdA hnot)
    refine ⟨?_, hstrong⟩
    by_cases hpar : IsParallelotope A
    · exact (illuminationNumber_of_isParallelotope hpar).le
    · have hi := hstrong hpar
      have he : (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2) * 4 := by
        calc
          (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2 + 2) := by
            rw [Nat.sub_add_cancel hdA]
          _ = _ := by rw [pow_add]; norm_num
      omega
  have hBc := hcost B hBe (by omega) (by omega)
  have hBp : (2 : ℕ) ^ affineDim B = 2 * p := by
    have he : affineDim B = affineDim K - 2 + 1 := by omega
    rw [he, pow_succ, Nat.mul_comm]
  have hBi : illuminationNumber B ≤ 2 * p := hBc.1.trans hBp.le
  obtain ⟨V, hVcard, hV⟩ := budget_transfer_no_triangle hK hd h3 hfree t ht hB
  change V.card ≤ illuminationNumber B at hVcard
  have hWex : ∃ W : Finset E, illuminationNumber B + W.card ≤ 3 * p ∧
      ∀ z, IsVertex K z → z ∈ C → ∃ w ∈ W, IlluminatesBy K w z := by
    by_cases hlow : affineDim C ≤ 1
    · obtain ⟨W, hWcard, hW⟩ := budget_small_face_cover hbody hlow
      exact ⟨W, by omega, hW⟩
    have hCc := hcost C hCe hCd (by omega)
    have hsum : illuminationNumber B + illuminationNumber C ≤ 3 * p := by
      rcases hgood with hgap | ⟨hpair, hBn, hCn⟩
      · have hpow : (2 : ℕ) ^ affineDim C ≤ p :=
          Nat.pow_le_pow_right (by decide) (by omega : affineDim C ≤ affineDim K - 2)
        have hCi := hCc.1.trans hpow
        omega
      · have hiB := hBc.2 hBn
        have hiC := hCc.2 hCn
        have he : affineDim C = affineDim B := by omega
        rw [he] at hiC
        have hscale : p = 2 ^ (affineDim B - 2) * 2 := by
          have he' : affineDim K - 2 = affineDim B - 2 + 1 := by omega
          dsimp [p]
          rw [he', pow_succ]
        omega
    have hCp := IsExposedFace.isPolytope hK hCe
    obtain ⟨U, hUcard, hU⟩ := exists_finset_illuminates_of_illuminationNumber
      (hCp.isConvexBody hCe.2.1) (by omega)
    have hempty : IlluminatesSet K (U : Set E) ∅ := by
      intro z hz
      exact hz.elim
    obtain ⟨W, hWcard, hWC, _⟩ := lemma_2_2 hbody hCe
      (budget_end_frontiers hK t ht).2 isCompact_empty (Set.empty_subset _)
      (Or.inl ⟨by omega, hU⟩) hempty
    exact ⟨W, by omega, fun z _ hz => hWC z hz⟩
  obtain ⟨W, hWcard, hW⟩ := hWex
  have hcover : Illuminates K ((V ∪ W : Finset E) : Set E) := by
    apply illuminates_of_vertices hK
    intro z hz
    rcases (hbounds z hz.1).2.eq_or_lt with he | he
    · obtain ⟨w, hw, hwz⟩ := hW z hz ⟨hz.1, he⟩
      exact ⟨w, Finset.mem_union.mpr (Or.inr hw), hwz⟩
    · obtain ⟨v, hv, hvz⟩ := hV z hz he
      exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvz⟩
  have hi := illuminationNumber_le_of_illuminates
    (hbody.intrinsicFrontier_nonempty (by omega)) hcover
  apply budget_of_strong_bound
  change illuminationNumber K ≤ 3 * p
  exact hi.trans ((Finset.card_union_le V W).trans (by omega))

noncomputable def budgetReverse (t : E →ᵃ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E 1 - t

theorem budget_reverse_apply (t : E →ᵃ[ℝ] ℝ) (z : E) :
    budgetReverse t z = 1 - t z := rfl

theorem budget_reverse_range {K : Set E} (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    budgetReverse t '' K = Set.Icc (0 : ℝ) 1 := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hm : t z ∈ t '' K := ⟨z, hz, rfl⟩
    rw [ht] at hm
    obtain ⟨h0, h1⟩ := hm
    rw [budget_reverse_apply]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    have hm : 1 - a ∈ t '' K := by
      rw [ht]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, he⟩ := hm
    exact ⟨z, hz, by rw [budget_reverse_apply, he]; ring⟩

theorem budget_reverse_zero (K : Set E) (t : E →ᵃ[ℝ] ℝ) :
    {z ∈ K | budgetReverse t z = 0} = {z ∈ K | t z = 1} := by
  ext z
  change (z ∈ K ∧ 1 - t z = 0) ↔ (z ∈ K ∧ t z = 1)
  rw [sub_eq_zero, eq_comm (a := (1 : ℝ))]

theorem budget_reverse_reverse (t : E →ᵃ[ℝ] ℝ) :
    budgetReverse (budgetReverse t) = t := by
  ext z
  rw [budget_reverse_apply, budget_reverse_apply]
  ring

theorem budget_nat_iff (K : Set E) :
    BudgetBound K ↔
      2 * illuminationNumber K ≤
        6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K ∧
      (0 < triangularTwoFaceCount K →
        2 * illuminationNumber K <
          6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K) := by
  constructor
  · intro h
    constructor
    · have hh : (2 : ℝ) * illuminationNumber K ≤
          6 * (2 : ℝ) ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        linarith [h.1]
      exact_mod_cast hh
    · intro ht
      have hh : (2 : ℝ) * illuminationNumber K <
          6 * (2 : ℝ) ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        linarith [h.2 ht]
      exact_mod_cast hh
  · rintro ⟨h, hstrict⟩
    constructor
    · have hh : (2 : ℝ) * illuminationNumber K ≤
          6 * (2 : ℝ) ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        exact_mod_cast h
      linarith
    · intro ht
      have hh : (2 : ℝ) * illuminationNumber K <
          6 * (2 : ℝ) ^ (affineDim K - 2) + triangularTwoFaceCount K := by
        exact_mod_cast hstrict ht
      linarith

def budgetChargedFaces (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  {F | ∃ x, BudgetCharge K t x F}

def budgetSide (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  budgetTriangles {z ∈ K | t z = 0} ∪ budgetChargedFaces K t

theorem budget_charge_unique {K F : Set E} {t : E →ᵃ[ℝ] ℝ}
    {x y : E} (hx : BudgetCharge K t x F) (hy : BudgetCharge K t y F) :
    x = y := by
  by_contra hne
  have hzero := hy.2.2.2.2.2.2 x hx.2.2.1 hne
  exact hx.2.2.2.1.ne' hzero

theorem budget_charge_card {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) :
    (budgetExceptions K t).ncard ≤ (budgetChargedFaces K t).ncard := by
  classical
  have hex : ∀ x ∈ budgetExceptions K t, ∃ F, BudgetCharge K t x F :=
    fun _ hx => hx
  choose! f hf using hex
  have hinj : Set.InjOn f (budgetExceptions K t) := by
    intro x hx y hy he
    have hy' := hf y hy
    rw [← he] at hy'
    exact budget_charge_unique (hf x hx) hy'
  have hsub : f '' budgetExceptions K t ⊆ budgetChargedFaces K t := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hf x hx⟩
  have hfin : (budgetChargedFaces K t).Finite := by
    apply (budget_finite_triangles hK).subset
    rintro F ⟨x, hx⟩
    exact ⟨hx.1, hx.2.1⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_le_ncard hsub hfin

theorem budget_side_data {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (hB : IsFacet K {z ∈ K | t z = 0}) :
    budgetSide K t ⊆ budgetTriangles K ∧
    triangularTwoFaceCount {z ∈ K | t z = 0} + (budgetExceptions K t).ncard ≤
      (budgetSide K t).ncard ∧
    ∀ F ∈ budgetSide K t, (∃ z ∈ F, t z = 0) ∧ ∀ z ∈ F, t z < 1 := by
  let B := {z ∈ K | t z = 0}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBp := IsExposedFace.isPolytope hK hBe
  have hsub : budgetSide K t ⊆ budgetTriangles K := by
    rintro F (hF | ⟨x, hx⟩)
    · exact ⟨⟨IsExposedFace.trans hK hBe hF.1.1, hF.1.2⟩, hF.2⟩
    · exact ⟨hx.1, hx.2.1⟩
  have hdis : Disjoint (budgetTriangles B) (budgetChargedFaces K t) := by
    apply Set.disjoint_left.mpr
    rintro F hF ⟨x, hx⟩
    have hm : x ∈ B := hF.1.1.1 hx.2.2.1.1
    exact hx.2.2.2.1.ne' hm.2
  have hfin : (budgetChargedFaces K t).Finite :=
    (budget_finite_triangles hK).subset
      (fun _ h => hsub (Or.inr h))
  refine ⟨hsub, ?_, ?_⟩
  · change (budgetTriangles B).ncard + (budgetExceptions K t).ncard ≤
      (budgetTriangles B ∪ budgetChargedFaces K t).ncard
    rw [Set.ncard_union_eq hdis (budget_finite_triangles hBp) hfin]
    exact Nat.add_le_add_left (budget_charge_card hK t) _
  · rintro F (hF | ⟨x, hx⟩)
    · obtain ⟨z, hz⟩ := hF.1.1.2.1
      refine ⟨⟨z, hz, (hF.1.1.1 hz).2⟩, ?_⟩
      intro w hw
      have he : t w = 0 := (hF.1.1.1 hw).2
      rw [he]
      exact zero_lt_one
    · obtain ⟨hface, htri, hxv, hx0, hx1, ⟨y, hyv, hyx⟩, hzero⟩ := hx
      refine ⟨⟨y, hyv.1, hzero y hyv hyx⟩, ?_⟩
      apply budget_vertex_range htri.1 t (convex_Iio (1 : ℝ))
      intro z hz
      change t z < 1
      by_cases he : z = x
      · rwa [he]
      · rw [hzero z hz he]
        exact zero_lt_one

theorem budget_paired_count {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hC : IsFacet K {z ∈ K | budgetReverse t z = 0}) :
    triangularTwoFaceCount {z ∈ K | t z = 0} +
      triangularTwoFaceCount {z ∈ K | budgetReverse t z = 0} +
      (budgetExceptions K t).ncard + (budgetExceptions K (budgetReverse t)).ncard ≤
        triangularTwoFaceCount K ∧
    (triangularTwoFaceCount {z ∈ K | t z = 0} +
      triangularTwoFaceCount {z ∈ K | budgetReverse t z = 0} +
      (budgetExceptions K t).ncard + (budgetExceptions K (budgetReverse t)).ncard =
        triangularTwoFaceCount K →
      budgetTriangles K ⊆ budgetSide K t ∪ budgetSide K (budgetReverse t)) := by
  obtain ⟨hsB, hcB, hpB⟩ := budget_side_data hK t hB
  obtain ⟨hsC, hcC, hpC⟩ := budget_side_data hK (budgetReverse t) hC
  have hfin := budget_finite_triangles hK
  have hdis : Disjoint (budgetSide K t) (budgetSide K (budgetReverse t)) := by
    apply Set.disjoint_left.mpr
    intro F hFB hFC
    obtain ⟨z, hz, he⟩ := (hpB F hFB).1
    have hlt := (hpC F hFC).2 z hz
    rw [budget_reverse_apply, he] at hlt
    linarith
  have he := Set.ncard_union_eq hdis (hfin.subset hsB) (hfin.subset hsC)
  have hsub : budgetSide K t ∪ budgetSide K (budgetReverse t) ⊆ budgetTriangles K :=
    Set.union_subset hsB hsC
  have hle := Set.ncard_le_ncard hsub hfin
  have htotal : (budgetTriangles K).ncard = triangularTwoFaceCount K := rfl
  constructor
  · omega
  · intro hsum
    by_contra hn
    have hlt := Set.ncard_lt_ncard
      (show budgetSide K t ∪ budgetSide K (budgetReverse t) ⊂ budgetTriangles K from
        ⟨hsub, hn⟩) hfin
    omega

def BudgetCheapEnd (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Prop :=
  ∃ W : Finset E, W.card ≤ 2 ^ (affineDim K - 2) ∧
    ∀ z, IsVertex K z → t z = 0 → ∃ w ∈ W, IlluminatesBy K w z

theorem budget_end_cost {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hcheap : IsParallelotope {z ∈ K | t z = 0} → BudgetCheapEnd K t)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    ∃ W : Finset E,
      (∀ z, IsVertex K z → t z = 0 → ∃ w ∈ W, IlluminatesBy K w z) ∧
      illuminationNumber {z ∈ K | t z = 0} + W.card ≤
        3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount {z ∈ K | t z = 0} ∧
      (0 < triangularTwoFaceCount {z ∈ K | t z = 0} →
        illuminationNumber {z ∈ K | t z = 0} + W.card <
          3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount {z ∈ K | t z = 0}) := by
  let B := {z ∈ K | t z = 0}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hBp := IsExposedFace.isPolytope hK hBe
  change ∃ W : Finset E,
      (∀ z, IsVertex K z → t z = 0 → ∃ w ∈ W, IlluminatesBy K w z) ∧
      illuminationNumber B + W.card ≤
        3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount B ∧
      (0 < triangularTwoFaceCount B →
        illuminationNumber B + W.card <
          3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount B)
  by_cases hbox : IsParallelotope B
  · obtain ⟨W, hw, hW⟩ := hcheap hbox
    have he := illuminationNumber_of_isParallelotope hbox
    have hp : (2 : ℕ) ^ affineDim B = 2 ^ (affineDim K - 2) * 2 := by
      have hd' : affineDim B = affineDim K - 2 + 1 := by omega
      rw [hd', pow_succ]
    exact ⟨W, hW, by omega, by intro h; omega⟩
  have hbound := (budget_nat_iff B).mp (ih B hBe (by omega) (by omega) hbox)
  have hp : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ (affineDim B - 2) * 2 := by
    have hd' : affineDim K - 2 = affineDim B - 2 + 1 := by omega
    rw [hd', pow_succ]
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K))
  obtain ⟨V, hcard, hV⟩ := exists_finset_illuminates_of_illuminationNumber
    (hBp.isConvexBody hBe.2.1) (by omega)
  have hempty : IlluminatesSet K (V : Set E) ∅ := by
    intro z hz
    exact hz.elim
  obtain ⟨W, hw, hW, _⟩ := lemma_2_2 hbody hBe
    (budget_end_frontiers hK t ht).1 isCompact_empty (Set.empty_subset _)
    (Or.inl ⟨by omega, hV⟩) hempty
  refine ⟨W, fun z hz he => hW z ⟨hz.1, he⟩, ?_, ?_⟩
  · have := hbound.1
    omega
  · intro hpos
    have := hbound.2 hpos
    omega

def BudgetPairedCondition (K : Set E) : Prop :=
  ∀ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 →
    IsFacet K {z ∈ K | t z = 0} →
    IsFacet K {z ∈ K | budgetReverse t z = 0} →
    ∀ F, IsTwoFace K F → IsTriangle F →
      (∃ x, BudgetCharge K t x F) ∨ (∃ x, BudgetCharge K (budgetReverse t) x F)

/-- Averaging the two orientations forces every triangle to be charged
at a middle vertex whenever the strict budget fails. -/
theorem budget_paired_equality {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hC : IsFacet K {z ∈ K | budgetReverse t z = 0})
    (hcB : IsParallelotope {z ∈ K | t z = 0} → BudgetCheapEnd K t)
    (hcC : IsParallelotope {z ∈ K | budgetReverse t z = 0} →
      BudgetCheapEnd K (budgetReverse t))
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (hfail : ¬ BudgetBound K) :
    0 < triangularTwoFaceCount K ∧
    ∀ F, IsTwoFace K F → IsTriangle F →
      (∃ x, BudgetCharge K t x F) ∨ (∃ x, BudgetCharge K (budgetReverse t) x F) := by
  classical
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | budgetReverse t z = 0}
  let r := (budgetExceptions K t).ncard
  let s := (budgetExceptions K (budgetReverse t)).ncard
  have ht' := budget_reverse_range t ht
  obtain ⟨V, hV, hv, hv'⟩ := budget_end_cost hK hd t ht hB hcB ih
  obtain ⟨W, hW, hw, hw'⟩ :=
    budget_end_cost hK hd (budgetReverse t) ht' hC hcC ih
  have h1 := budget_transfer_cost hK hd h3 t ht hB W (by
    intro z hz he
    exact hW z hz (by rw [budget_reverse_apply, he, sub_self]))
  have h2 := budget_transfer_cost hK hd h3 (budgetReverse t) ht' hC V (by
    intro z hz he
    rw [budget_reverse_apply] at he
    exact hV z hz (by linarith))
  obtain ⟨hcount, hfull⟩ := budget_paired_count hK t hB hC
  change illuminationNumber K ≤ illuminationNumber B + W.card + r at h1
  change illuminationNumber K ≤ illuminationNumber C + V.card + s at h2
  change illuminationNumber B + V.card ≤
    3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount B at hv
  change illuminationNumber C + W.card ≤
    3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount C at hw
  change triangularTwoFaceCount B + triangularTwoFaceCount C + r + s ≤
    triangularTwoFaceCount K at hcount
  have hle : 2 * illuminationNumber K ≤
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
  have hpos : 0 < triangularTwoFaceCount K := by
    by_contra hn
    exact hfail ((budget_nat_iff K).mpr ⟨hle, fun h => (hn h).elim⟩)
  have hge : 6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K ≤
      2 * illuminationNumber K := by
    by_contra! hlt
    exact hfail ((budget_nat_iff K).mpr ⟨hle, fun _ => hlt⟩)
  have hBzero : triangularTwoFaceCount B = 0 := by
    by_contra hn
    have hstrict : illuminationNumber B + V.card <
        3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount B :=
      hv' (Nat.pos_of_ne_zero hn)
    omega
  have hCzero : triangularTwoFaceCount C = 0 := by
    by_contra hn
    have hstrict : illuminationNumber C + W.card <
        3 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount C :=
      hw' (Nat.pos_of_ne_zero hn)
    omega
  have heq : triangularTwoFaceCount B + triangularTwoFaceCount C + r + s =
      triangularTwoFaceCount K := by omega
  have hBp : IsPolytope B := IsFacet.isPolytope hK hB
  have hCp : IsPolytope C := IsFacet.isPolytope hK hC
  have hnoB : ∀ F, F ∈ budgetTriangles B → False := by
    intro F hF
    have hpositive : 0 < triangularTwoFaceCount B :=
      (Set.ncard_pos (budget_finite_triangles hBp)).mpr ⟨F, hF⟩
    omega
  have hnoC : ∀ F, F ∈ budgetTriangles C → False := by
    intro F hF
    have hpositive : 0 < triangularTwoFaceCount C :=
      (Set.ncard_pos (budget_finite_triangles hCp)).mpr ⟨F, hF⟩
    omega
  refine ⟨hpos, ?_⟩
  intro F hF htri
  have hm := hfull heq (show F ∈ budgetTriangles K from ⟨hF, htri⟩)
  rcases hm with (h | h) | (h | h)
  · exact (hnoB F h).elim
  · exact Or.inl h
  · exact (hnoC F h).elim
  · exact Or.inr h

theorem budget_face_dim_lt {K A : Set E}
    (hA : IsExposedFace K A) (hne : A ≠ K) :
    affineDim A < affineDim K := by
  have hle : vectorSpan ℝ A ≤ vectorSpan ℝ K := by
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact budget_difference_mem (hA.1 hy) (hA.1 hx)
  by_contra! hd
  have he := Submodule.eq_of_le_of_finrank_le hle hd
  obtain ⟨f, hf, hAf⟩ := hA.2.2
  have hzero : ∀ z ∈ A, f z = 0 := by
    intro z hz
    rw [hAf] at hz
    exact hz.2
  have hlin := affineMap_linear_eq_zero_of_const_on hzero
  rw [he] at hlin
  obtain ⟨a, ha⟩ := hA.2.1
  obtain ⟨c, hc⟩ := affineMap_const_on_of_linear_eq_zero
    (show K.Nonempty from ⟨a, hA.1 ha⟩) hlin
  have hc0 : c = 0 := (hc a (hA.1 ha)).symm.trans (hzero a ha)
  apply hne
  apply Set.Subset.antisymm hA.1
  intro z hz
  rw [hAf]
  exact ⟨hz, (hc z hz).trans hc0⟩

theorem budget_extend_face {K A : Set E} (hK : IsPolytope K)
    (hA : IsExposedFace K A) (hne : A ≠ K)
    (hd : affineDim A + 1 < affineDim K) :
    ∃ G, IsExposedFace K G ∧ G ≠ K ∧ A ⊆ G ∧
      {z | IsVertex A z}.ncard < {z | IsVertex G z}.ncard := by
  classical
  obtain ⟨x, hx⟩ := hA.2.1
  have hex : ∃ y ∈ K, y ∉ A := by
    by_contra! hn
    exact hne (Set.Subset.antisymm hA.1 hn)
  obtain ⟨y, hy, hya⟩ := hex
  obtain ⟨f, hf, hAf⟩ := hA.2.2
  have hfA : ∀ z ∈ A, f z = 0 := by
    intro z hz
    rw [hAf] at hz
    exact hz.2
  have hfpos : ∀ z ∈ K, z ∉ A → 0 < f z := by
    intro z hz hn
    refine lt_of_le_of_ne (hf z hz) ?_
    intro he
    apply hn
    rw [hAf]
    exact ⟨hz, he.symm⟩
  let L := Submodule.span ℝ ({y - x} : Set E)
  let U := vectorSpan ℝ A ⊔ L
  have hyx : y ≠ x := by
    intro he
    exact hya (he ▸ hx)
  have hL : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (sub_ne_zero.mpr hyx)
  have hU : Module.finrank ℝ U ≤ affineDim A + 1 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ A) L
    rw [hL] at he
    exact (Nat.le_add_right _ _).trans he.le
  have hout : ∃ w ∈ K, w - x ∉ U := by
    by_contra! hn
    have hle : vectorSpan ℝ K ≤ U := by
      unfold vectorSpan
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a - b ∈ U
      simpa only [sub_sub_sub_cancel_right] using U.sub_mem (hn a ha) (hn b hb)
    have hdim : affineDim K ≤ Module.finrank ℝ U := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hw, hwu⟩ := hout
  obtain ⟨l, hl, hlw⟩ := budget_separate_submodule U (w - x) hwu
  let g : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l x)
  have hg : ∀ z, g z = l (z - x) := by
    intro z
    change l z - l x = l (z - x)
    rw [map_sub]
  have hgA : ∀ z ∈ A, g z = 0 := by
    intro z hz
    rw [hg]
    exact hl _ ((show vectorSpan ℝ A ≤ U from le_sup_left)
      (budget_difference_mem hx hz))
  have hgy : g y = 0 := by
    rw [hg]
    exact hl _ ((show L ≤ U from le_sup_right) (Submodule.subset_span (by simp)))
  have hneg : ∃ z, IsVertex K z ∧ g z < 0 := by
    by_contra! hn
    have hnonneg : ∀ z ∈ K, g z ∈ Set.Ici (0 : ℝ) :=
      budget_vertex_range hK g (convex_Ici _) hn
    have hw' : 0 ≤ g w := hnonneg w hw
    rw [hg] at hw'
    exact hlw.not_ge hw'
  obtain ⟨a, ha, hga⟩ := hneg
  let S := {z | IsVertex K z ∧ z ∉ A}
  have hSfin : S.Finite :=
    (budget_finite_vertices hK).subset (fun _ hz => hz.1)
  have haS : a ∈ S := ⟨ha, fun h => hga.ne (hgA a h)⟩
  obtain ⟨m, hm, u, hu, hmu⟩ := budget_min_ratio S hSfin ⟨a, haS⟩ f g
    (fun z hz => hfpos z hz.1.1 hz.2)
  have hmneg : m < 0 := by
    by_contra! hm0
    have hmul := mul_nonneg hm0 (hf a ha.1)
    have := hm a haS
    linarith
  let p : E →ᵃ[ℝ] ℝ := g - m • f
  have hp : ∀ z, p z = g z - m * f z := fun _ => rfl
  have hpA : ∀ z ∈ A, p z = 0 := by
    intro z hz
    rw [hp, hgA z hz, hfA z hz]
    ring
  have hpn : ∀ z ∈ K, 0 ≤ p z := by
    apply budget_vertex_range hK p (convex_Ici (0 : ℝ))
    intro z hz
    change 0 ≤ p z
    by_cases hza : z ∈ A
    · rw [hpA z hza]
    · exact hm z ⟨hz, hza⟩
  let G := {z ∈ K | p z = 0}
  have hAG : A ⊆ G := fun z hz => ⟨hA.1 hz, hpA z hz⟩
  have hG : IsExposedFace K G :=
    ⟨fun _ hz => hz.1, ⟨x, hAG hx⟩, p, hpn, rfl⟩
  have hneG : G ≠ K := by
    intro he
    have hyG : y ∈ G := by rwa [he]
    have hpy : p y = 0 := hyG.2
    rw [hp, hgy] at hpy
    have hlt := mul_neg_of_neg_of_pos hmneg (hfpos y hy hya)
    linarith
  have hsub : {z | IsVertex A z} ⊆ {z | IsVertex G z} := by
    intro z hz
    exact budget_vertex_restrict hG.1
      (IsExposedFace.isVertex_of_isVertex hA hz) (hAG hz.1)
  have huG : IsVertex G u :=
    budget_vertex_restrict hG.1 hu.1 ⟨hu.1.1, hmu⟩
  have hstrict : {z | IsVertex A z} ⊂ {z | IsVertex G z} := by
    refine ⟨hsub, ?_⟩
    intro h
    have huA : IsVertex A u := h huG
    exact hu.2 huA.1
  exact ⟨G, hG, hneG, hAG, Set.ncard_lt_ncard hstrict
    (budget_finite_vertices (IsExposedFace.isPolytope hK hG))⟩

theorem budget_facet_containing {K F : Set E} (hK : IsPolytope K)
    (hF : IsExposedFace K F) (hne : F ≠ K) :
    ∃ B, IsFacet K B ∧ F ⊆ B := by
  classical
  let S := {A | IsExposedFace K A ∧ A ≠ K ∧ F ⊆ A}
  have hfin : S.Finite := (budget_finite_faces hK).subset (fun _ h => h.1)
  have hFmem : F ∈ S := ⟨hF, hne, Set.Subset.rfl⟩
  have hne' : hfin.toFinset.Nonempty := ⟨F, by simpa using hFmem⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun A => {z | IsVertex A z}.ncard) hne'
  have hBm : B ∈ S := by simpa using hB
  obtain ⟨hBe, hBn, hFB⟩ := hBm
  have hlt := budget_face_dim_lt hBe hBn
  have he : affineDim B + 1 = affineDim K := by
    by_contra hn
    obtain ⟨G, hG, hGn, hBG, hcard⟩ :=
      budget_extend_face hK hBe hBn (by omega)
    have hGm : G ∈ S := ⟨hG, hGn, hFB.trans hBG⟩
    exact hcard.not_ge (hmax G (by simpa using hGm))
  exact ⟨B, ⟨hBe.1, hBe.2.1, hBn, hBe.2.2, he⟩, hFB⟩

theorem budget_normalize_facet {K B : Set E}
    (hK : IsPolytope K) (hB : IsFacet K B) :
    ∃ t : E →ᵃ[ℝ] ℝ, t '' K = Set.Icc (0 : ℝ) 1 ∧
      B = {z ∈ K | t z = 0} := by
  classical
  obtain ⟨f, hf, hBf⟩ := hB.2.2.2.1
  obtain ⟨x, hx⟩ := hB.2.1
  have hfx : f x = 0 := (show x ∈ {z ∈ K | f z = 0} by rwa [← hBf]).2
  have hpos : ∃ y, IsVertex K y ∧ 0 < f y := by
    by_contra! hn
    have hle : ∀ z ∈ K, f z ∈ Set.Iic (0 : ℝ) :=
      budget_vertex_range hK f (convex_Iic _) hn
    apply hB.2.2.1
    apply Set.Subset.antisymm hB.1
    intro z hz
    rw [hBf]
    exact ⟨hz, le_antisymm (hle z hz) (hf z hz)⟩
  obtain ⟨y, hy, hfy⟩ := hpos
  have hfin := budget_finite_vertices hK
  have hy' : y ∈ hfin.toFinset := by simpa using hy
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image hfin.toFinset f ⟨y, hy'⟩
  have ha' : IsVertex K a := by simpa using ha
  have hfa : 0 < f a := hfy.trans_le (hmax y hy')
  have hupper : ∀ z ∈ K, f z ∈ Set.Iic (f a) := by
    apply budget_vertex_range hK f (convex_Iic _)
    intro z hz
    exact hmax z (by simpa using hz)
  let t : E →ᵃ[ℝ] ℝ := (f a)⁻¹ • f
  have ht : ∀ z, t z = (f a)⁻¹ * f z := fun _ => rfl
  have htx : t x = 0 := by rw [ht, hfx, mul_zero]
  have hta : t a = 1 := by rw [ht, inv_mul_cancel₀ hfa.ne']
  refine ⟨t, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [ht]
      refine ⟨mul_nonneg (inv_pos.mpr hfa).le (hf z hz), ?_⟩
      calc
        (f a)⁻¹ * f z ≤ (f a)⁻¹ * f a :=
          mul_le_mul_of_nonneg_left (hupper z hz) (inv_pos.mpr hfa).le
        _ = 1 := inv_mul_cancel₀ hfa.ne'
    · have hconv : Convex ℝ (t '' K) := by
        rw [hK.eq_convexHull_extremePoints, AffineMap.image_convexHull]
        exact convex_convexHull ℝ _
      have h0 : (0 : ℝ) ∈ t '' K := ⟨x, hB.1 hx, htx⟩
      have h1 : (1 : ℝ) ∈ t '' K := ⟨a, ha'.1, hta⟩
      intro r hr
      have hm := hconv h0 h1 (sub_nonneg.mpr hr.2) hr.1
        (by ring : 1 - r + r = 1)
      simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using hm
  · rw [hBf]
    ext z
    simp only [Set.mem_setOf_eq, ht, mul_eq_zero, inv_eq_zero, hfa.ne', false_or]

theorem budget_opposite_face {K : Set E} (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1) :
    IsExposedFace K {z ∈ K | t z = 1} ∧ {z ∈ K | t z = 1} ≠ K := by
  have h0 : (0 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ t '' K := by
    rw [ht]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, hta⟩ := h0
  obtain ⟨b, hb, htb⟩ := h1
  constructor
  · refine ⟨fun _ hz => hz.1, ⟨b, hb, htb⟩, budgetReverse t, ?_,
      (budget_reverse_zero K t).symm⟩
    intro z hz
    have hm : t z ∈ t '' K := ⟨z, hz, rfl⟩
    rw [ht] at hm
    exact sub_nonneg.mpr hm.2
  · intro he
    have hm : a ∈ {z ∈ K | t z = 1} := by rwa [he]
    have := hm.2
    linarith

theorem budget_triangle_in_facet {K B F : Set E} (hK : IsPolytope K)
    (hB : IsFacet K B) (hF : IsTwoFace K F) (htri : IsTriangle F)
    (hFB : F ⊆ B) : 0 < triangularTwoFaceCount B := by
  obtain ⟨f, hf, hFf⟩ := hF.1.2.2
  have he : F = {z ∈ B | f z = 0} := by
    ext z
    constructor
    · intro hz
      refine ⟨hFB hz, ?_⟩
      rw [hFf] at hz
      exact hz.2
    · intro hz
      rw [hFf]
      exact ⟨hB.1 hz.1, hz.2⟩
  have hFe : IsExposedFace B F :=
    ⟨hFB, hF.1.2.1, f, fun z hz => hf z (hB.1 hz), he⟩
  exact (Set.ncard_pos (budget_finite_triangles (IsFacet.isPolytope hK hB))).mpr
    ⟨F, ⟨hFe, hF.2⟩, htri⟩

theorem budget_cube_image_generated {d : ℕ}
    (e : (Fin d → ℝ) →ᵃ[ℝ] E) (hinj : Function.Injective e) :
    IsVertexGenerated (e '' unitCube d) := by
  classical
  have he : ∀ u, e u = e.linear u + e 0 := by
    intro u
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 u
  have hcomb : ∀ (u v : Fin d → ℝ) (a b : ℝ), a + b = 1 →
      e (a • u + b • v) = a • e u + b • e v := by
    intro u v a b hab
    rw [he (a • u + b • v), map_add, map_smul, map_smul, he u, he v]
    calc
      _ = a • e.linear u + b • e.linear v + (a + b) • e 0 := by
        rw [hab, one_smul]
      _ = _ := by module
  have hcorner : ∀ v ∈ unitCube d, (∀ i, v i = 0 ∨ v i = 1) →
      IsVertex (e '' unitCube d) (e v) := by
    intro v hv hv01
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ ⟨a, b, ha, hb, hab, hm⟩
    have heq : a • u + b • w = v := by
      apply hinj
      rw [hcomb u w a b hab]
      exact hm
    have hc : ∀ i, u i = v i ∧ w i = v i := by
      intro i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      obtain ⟨hu0, hu1⟩ := hu i
      obtain ⟨hw0, hw1⟩ := hw i
      rcases hv01 i with h | h
      · rw [h] at hi ⊢
        have hau := mul_nonneg ha.le hu0
        have hbw := mul_nonneg hb.le hw0
        have hau0 : a * u i = 0 := by linarith
        have hbw0 : b * w i = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hau0).resolve_left ha.ne',
          (mul_eq_zero.mp hbw0).resolve_left hb.ne'⟩
      · rw [h] at hi ⊢
        have hau := mul_nonneg ha.le (sub_nonneg.mpr hu1)
        have hbw := mul_nonneg hb.le (sub_nonneg.mpr hw1)
        have hau0 : a * (1 - u i) = 0 := by linarith
        have hbw0 : b * (1 - w i) = 0 := by linarith
        have hu' := (mul_eq_zero.mp hau0).resolve_left ha.ne'
        have hw' := (mul_eq_zero.mp hbw0).resolve_left hb.ne'
        constructor <;> linarith
    have huv : u = v := funext fun i => (hc i).1
    have hwv : w = v := funext fun i => (hc i).2
    subst u
    subst w
    simp
  unfold IsVertexGenerated
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hv', w, hw, rfl⟩ := Set.mem_iUnion.mp hv
    have hv'' : v ∈ e '' unitCube d := (show IsVertex (e '' unitCube d) v from hv').1
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨v, hvCube, rfl⟩ := hv''
    have hm := (isConvexBody_unitCube d).1 hu hvCube
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    refine ⟨e ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v), ⟨_, hm, rfl⟩, ?_⟩
    rw [hcomb u v _ _ (by norm_num)]
    module
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let v : Fin d → ℝ := fun i => if p i ≤ 1 / 2 then 0 else 1
    let w : Fin d → ℝ := (2 : ℝ) • p - v
    have hv01 : ∀ i, v i = 0 ∨ v i = 1 := by
      intro i
      simp only [v]
      split <;> simp
    have hv : v ∈ unitCube d := by
      intro i
      rcases hv01 i with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
    have hw : w ∈ unitCube d := by
      intro i
      obtain ⟨h0, h1⟩ := hp i
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v]
      split <;> constructor <;> linarith
    refine Set.mem_iUnion.mpr ⟨e v, Set.mem_iUnion.mpr
      ⟨hcorner v hv hv01, e w, ⟨w, hw, rfl⟩, ?_⟩⟩
    rw [he w, he v, he p]
    dsimp only [w]
    rw [map_sub, map_smul]
    module

theorem budget_box_generated {B : Set E} (hbox : IsParallelotope B) :
    IsVertexGenerated B := by
  obtain ⟨e, hinj, he⟩ := hbox
  exact he ▸ budget_cube_image_generated e hinj

theorem budget_box_triangle_free {B : Set E} (hB : IsPolytope B)
    (hd : 1 ≤ affineDim B) (h3 : IsThreeLevel B) (hbox : IsParallelotope B) :
    triangularTwoFaceCount B = 0 :=
  budget_zero_of_generated hB hd h3 (budget_box_generated hbox)

theorem budget_zero_dim_cover {K A : Set E} (hK : IsConvexBody K)
    (hne : A.Nonempty) (hd : affineDim A = 0) :
    ∃ W : Finset E, W.card ≤ 1 ∧
      ∀ z, IsVertex K z → z ∈ A → ∃ w ∈ W, IlluminatesBy K w z := by
  classical
  obtain ⟨c, hc⟩ := hK.intrinsicInterior_nonempty
  obtain ⟨a, ha⟩ := hne
  refine ⟨{c - a}, by simp, ?_⟩
  intro z hz hza
  have he : z = a := by
    by_contra hn
    have hspan := budget_line_span ha hza (Ne.symm hn) (by omega)
    have hr : Module.finrank ℝ (Submodule.span ℝ ({z - a} : Set E)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hn)
    unfold affineDim at hd
    rw [hspan, hr] at hd
    omega
  subst z
  exact ⟨c - a, by simp, illuminatesBy_of_mem_intrinsicInterior hc⟩

theorem budget_general_face_cover {K A : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (hA : IsExposedFace K A)
    (hfront : A ⊆ intrinsicFrontier ℝ K) (hlt : affineDim A < affineDim K)
    (ih : ∀ D : Set E, IsExposedFace K D → affineDim D < affineDim K →
      2 ≤ affineDim D → ¬ IsParallelotope D → BudgetBound D) :
    ∃ W : Finset E, 2 * W.card ≤ 2 * 2 ^ affineDim A + triangularTwoFaceCount A ∧
      ∀ z, IsVertex K z → z ∈ A → ∃ w ∈ W, IlluminatesBy K w z := by
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim hd)
  by_cases hzero : affineDim A = 0
  · obtain ⟨W, hw, hW⟩ := budget_zero_dim_cover hbody hA.2.1 hzero
    refine ⟨W, ?_, hW⟩
    rw [hzero, pow_zero]
    omega
  by_cases hone : affineDim A = 1
  · obtain ⟨W, hw, hW⟩ := budget_small_face_cover hbody hone.le
    refine ⟨W, ?_, hW⟩
    rw [hone, pow_one]
    omega
  have hdA : 2 ≤ affineDim A := by omega
  have hcost : 2 * illuminationNumber A ≤
      2 * 2 ^ affineDim A + triangularTwoFaceCount A := by
    by_cases hbox : IsParallelotope A
    · rw [illuminationNumber_of_isParallelotope hbox]
      omega
    have hbound := ((budget_nat_iff A).mp (ih A hA hlt hdA hbox)).1
    have he : (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2) * 4 := by
      calc
        (2 : ℕ) ^ affineDim A = 2 ^ (affineDim A - 2 + 2) := by
          rw [Nat.sub_add_cancel hdA]
        _ = _ := by rw [pow_add]; norm_num
    omega
  have hAp := IsExposedFace.isPolytope hK hA
  obtain ⟨V, hcard, hV⟩ := exists_finset_illuminates_of_illuminationNumber
    (hAp.isConvexBody hA.2.1) (by omega)
  have hempty : IlluminatesSet K (V : Set E) ∅ := by
    intro z hz
    exact hz.elim
  obtain ⟨W, hw, hW, _⟩ := lemma_2_2 hbody hA hfront
    isCompact_empty (Set.empty_subset _) (Or.inl ⟨by omega, hV⟩) hempty
  exact ⟨W, by omega, fun z _ hz => hW z hz⟩

def budgetExternal (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  budgetTriangles K \
    (budgetTriangles {z ∈ K | t z = 0} ∪ budgetTriangles {z ∈ K | t z = 1})

theorem budget_external_finite {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) : (budgetExternal K t).Finite :=
  (budget_finite_triangles hK).subset (fun _ h => h.1)

theorem budget_external_count {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0}) :
    triangularTwoFaceCount {z ∈ K | t z = 0} +
      triangularTwoFaceCount {z ∈ K | t z = 1} +
      (budgetExternal K t).ncard ≤ triangularTwoFaceCount K := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  have hsub : ∀ A, IsExposedFace K A → budgetTriangles A ⊆ budgetTriangles K := by
    intro A hA F hF
    exact ⟨⟨IsExposedFace.trans hK hA hF.1.1, hF.1.2⟩, hF.2⟩
  have hdis : Disjoint (budgetTriangles B) (budgetTriangles C) := by
    apply Set.disjoint_left.mpr
    intro F hF hG
    obtain ⟨x, hx⟩ := hF.1.1.2.1
    have h0 : t x = 0 := (hF.1.1.1 hx).2
    have h1 : t x = 1 := (hG.1.1.1 hx).2
    linarith
  let S := budgetTriangles B ∪ budgetTriangles C
  have hS : S ⊆ budgetTriangles K := Set.union_subset (hsub B hBe) (hsub C hCe)
  have hfin := budget_finite_triangles hK
  have hdis' : Disjoint S (budgetExternal K t) := by
    apply Set.disjoint_left.mpr
    exact fun _ h h' => h'.2 h
  have hu : S ∪ budgetExternal K t ⊆ budgetTriangles K :=
    Set.union_subset hS (fun _ h => h.1)
  have hn := Set.ncard_le_ncard hu hfin
  rw [Set.ncard_union_eq hdis' (hfin.subset hS) (budget_external_finite hK t)] at hn
  have he : S.ncard = (budgetTriangles B).ncard + (budgetTriangles C).ncard :=
    Set.ncard_union_eq hdis (hfin.subset (hsub B hBe)) (hfin.subset (hsub C hCe))
  rw [he] at hn
  exact hn

def budgetMiddle (t : E →ᵃ[ℝ] ℝ) (F : Set E) : Set E :=
  {x | IsVertex F x ∧ 0 < t x ∧ t x < 1}

open scoped Classical in
noncomputable def budgetWeight (t : E →ᵃ[ℝ] ℝ) (x : E) (F : Set E) : ℕ :=
  if x ∈ budgetMiddle t F then
    if (budgetMiddle t F).ncard = 1 then 2
    else if (budgetMiddle t F).ncard = 2 then 1 else 0
  else 0

def BudgetSparse (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) : Prop :=
  ∀ U : Finset (Set E), (U : Set (Set E)) ⊆ budgetExternal K t →
    ∑ F ∈ U, budgetWeight t x F < 4

def budgetSparseSet (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ budgetExceptions K t | BudgetSparse K t x}

theorem budget_external_of_middle {K F : Set E}
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hF : IsTwoFace K F) (htri : IsTriangle F)
    (hx : x ∈ F) (hx0 : 0 < t x) (hx1 : t x < 1) :
    F ∈ budgetExternal K t := by
  refine ⟨⟨hF, htri⟩, ?_⟩
  rintro (h | h)
  · exact hx0.ne' (h.1.1.1 hx).2
  · exact hx1.ne (h.1.1.1 hx).2

theorem budget_weight_single (t : E →ᵃ[ℝ] ℝ) {x : E} {F : Set E}
    (hm : budgetMiddle t F = {x}) : budgetWeight t x F = 2 := by
  classical
  simp [budgetWeight, hm]

theorem budget_charge_middle {K F : Set E} {t : E →ᵃ[ℝ] ℝ} {x : E}
    (h : BudgetCharge K t x F) : budgetMiddle t F = {x} := by
  ext z
  constructor
  · intro hz
    change z = x
    by_contra hn
    exact hz.2.1.ne' (h.2.2.2.2.2.2 z hz.1 hn)
  · intro hz
    have he : z = x := hz
    subst z
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem budget_weight_sum (t : E →ᵃ[ℝ] ℝ) {F : Set E}
    (hF : IsTriangle F) (S : Finset E) :
    ∑ x ∈ S, budgetWeight t x F ≤ 2 := by
  classical
  let M := budgetMiddle t F
  let A := S.filter fun x => x ∈ M
  have hfin : M.Finite := (budget_finite_vertices hF.1).subset (fun _ hz => hz.1)
  have hsub : (A : Set E) ⊆ M := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hle
  let n : ℕ := if M.ncard = 1 then 2 else if M.ncard = 2 then 1 else 0
  have he : ∑ x ∈ S, budgetWeight t x F = A.card * n := by
    calc
      _ = ∑ _x ∈ A, n := by
        rw [show A = S.filter (fun x => x ∈ M) from rfl, Finset.sum_filter]
        rfl
      _ = _ := by simp
  rw [he]
  unfold n
  split_ifs <;> omega

theorem budget_sparse_count {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) :
    2 * (budgetExceptions K t).ncard ≤
      (budgetExternal K t).ncard + (budgetSparseSet K t).ncard := by
  classical
  let X := budgetExceptions K t
  let T := budgetExternal K t
  let R := budgetSparseSet K t
  have hX : X.Finite := budget_finite_exceptions hK t
  have hT : T.Finite := budget_external_finite hK t
  have hR : R.Finite := hX.subset (fun _ hx => hx.1)
  let S := hX.toFinset
  let U := hT.toFinset
  have hS : (S : Set E) = X := hX.coe_toFinset
  have hU : (U : Set (Set E)) = T := hT.coe_toFinset
  have hlow : ∀ x ∈ S, 4 ≤ (∑ F ∈ U, budgetWeight t x F) +
      (if x ∈ R then 2 else 0) := by
    intro x hx
    have hx' : x ∈ X := by rw [← hS]; exact hx
    by_cases hr : x ∈ R
    · obtain ⟨F, hF⟩ := hx'
      have hFT : F ∈ T := budget_external_of_middle t hF.1 hF.2.1
        hF.2.2.1.1 hF.2.2.2.1 hF.2.2.2.2.1
      have hFU : F ∈ U := by
        change F ∈ (U : Set (Set E))
        rwa [hU]
      have hle := Finset.single_le_sum
        (f := fun G => budgetWeight t x G) (fun _ _ => Nat.zero_le _) hFU
      rw [budget_weight_single t (budget_charge_middle hF)] at hle
      rw [if_pos hr]
      omega
    · have hn : ¬ BudgetSparse K t x := fun h => hr ⟨hx', h⟩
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
  have hhigh : (∑ F ∈ U, ∑ x ∈ S, budgetWeight t x F) ≤ ∑ _F ∈ U, 2 := by
    apply Finset.sum_le_sum
    intro F hF
    have hFT : F ∈ T := by rw [← hU]; exact hF
    exact budget_weight_sum t hFT.1.2 S
  have hfilter : S.filter (fun x => x ∈ R) = hR.toFinset := by
    ext x
    have hx : x ∈ S ↔ x ∈ X := by
      change x ∈ (S : Set E) ↔ _
      rw [hS]
    simp only [Finset.mem_filter, hx, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hrSum : (∑ x ∈ S, if x ∈ R then (2 : ℕ) else 0) =
      hR.toFinset.card * 2 := by
    rw [← Finset.sum_filter, hfilter]
    simp
  rw [hrSum] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hhigh hsum
  have hcS : S.card = X.ncard := by rw [← Set.ncard_coe_finset, hS]
  have hcU : U.card = T.ncard := by rw [← Set.ncard_coe_finset, hU]
  have hcR : hR.toFinset.card = R.ncard := by
    rw [← Set.ncard_coe_finset, hR.coe_toFinset]
  change 2 * X.ncard ≤ T.ncard + R.ncard
  omega

theorem budget_sparse_unique {K : Set E} {t : E →ᵃ[ℝ] ℝ} {x : E}
    (hs : BudgetSparse K t x) {F G : Set E}
    (hF : F ∈ budgetExternal K t) (hG : G ∈ budgetExternal K t)
    (hmF : budgetMiddle t F = {x}) (hmG : budgetMiddle t G = {x}) :
    F = G := by
  classical
  by_contra hn
  have hsub : (↑({F, G} : Finset (Set E)) : Set (Set E)) ⊆ budgetExternal K t := by
    intro A hA
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact hF
    · exact hG
  have h := hs _ hsub
  simp [hn, budget_weight_single t hmF, budget_weight_single t hmG] at h

theorem budget_sparse_end_triangle {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x a y : E} {b : ℝ}
    (hx0 : 0 < t x) (hx1 : t x < 1) (hb : b = 0 ∨ b = 1)
    (ha : IsEdgeNeighbor K x a) (hta : t a = b)
    (hy : IsEdgeNeighbor K x y) (hty : t y = b) (hya : y ≠ a)
    (hside : ∀ z, IsVertex K z →
      t z = b ∨ (t x - t z) / (t x - b) ≤ 0)
    (f : E →ᵃ[ℝ] ℝ) (hfx : f x = 0) (hfa : f a = 0)
    (hfn : ∀ z ∈ K, 0 ≤ f z)
    (hfp : ∀ z, IsVertex K z → z ≠ x → z ≠ a → 0 < f z) :
    ∃ F ∈ budgetExternal K t, budgetMiddle t F = {x} ∧
      IsVertex F y ∧ (∀ z, IsVertex F z → z ≠ x → t z = b) ∧
      ∀ z, IsVertex F z → z ≠ y → f z < f y := by
  have hxb : t x ≠ b := by rcases hb with h | h <;> linarith
  obtain ⟨F, hF, htri, hxF, hyF, ⟨u, huF, hu, htu, huy, _⟩, hmax⟩ :=
    budget_descending_triangle hK t ha hta hy hty hya hxb hside f hfx hfa hfn hfp
  have hx' := budget_vertex_restrict hF.1.1 hy.1 hxF
  have hy' := budget_vertex_restrict hF.1.1 hy.2.1 hyF
  have hu' := budget_vertex_restrict hF.1.1 hu huF
  have hxu : x ≠ u := fun he => hxb (he ▸ htu)
  have hother : ∀ z, IsVertex F z → z ≠ x → t z = b := by
    intro z hz hzx
    rcases budget_triangle_vertices htri hx' hy' hu'
        hy.2.2.1 hxu huy.symm z hz with he | he | he
    · exact (hzx he).elim
    · rwa [he]
    · rwa [he]
  refine ⟨F, budget_external_of_middle t hF htri hxF hx0 hx1,
    ?_, hy', hother, hmax⟩
  ext z
  constructor
  · intro hz
    change z = x
    by_contra hn
    have he := hother z hz.1 hn
    obtain ⟨_, hz0, hz1⟩ := hz
    rcases hb with h | h <;> linarith
  · intro hz
    have he : z = x := hz
    subst z
    exact ⟨hx', hx0, hx1⟩

theorem budget_sparse_ends {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1) (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    (∃ a b : E, ∀ y, IsEdgeNeighbor K x y → t y = 0 → y = a ∨ y = b) ∧
    (∃ c : E, ∀ y, IsEdgeNeighbor K x y → t y = 1 → y = c) := by
  classical
  obtain ⟨⟨F, hF⟩, hs⟩ := hx
  have hxv := IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hFe := budget_external_of_middle t hF.1 hF.2.1 hF.2.2.1.1 hx0 hx1
  have hmF := budget_charge_middle hF
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv hx0 hx1
  constructor
  · have hside : ∀ z, IsVertex K z →
        t z = 0 ∨ (t x - t z) / (t x - 0) ≤ 0 := by
      intro z hz
      rcases hlevels z hz with h | h | h
      · exact Or.inl h
      · right
        rw [h, sub_self, zero_div]
      · right
        rw [h, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1.le) hx0.le
    by_cases hex : ∃ a, IsEdgeNeighbor K x a ∧ t a = 0
    · obtain ⟨a, ha, hta⟩ := hex
      obtain ⟨f, hfx, hfa, hfn, hfp⟩ := budget_edge_slack ha
      have hmax : ∀ y, IsEdgeNeighbor K x y → t y = 0 → y ≠ a →
          IsVertex F y ∧ ∀ z, IsVertex F z → z ≠ y → f z < f y := by
        intro y hy hty hya
        obtain ⟨G, hG, hmG, hyG, _, hmax⟩ :=
          budget_sparse_end_triangle hK t hx0 hx1 (Or.inl rfl)
            ha hta hy hty hya hside f hfx hfa hfn hfp
        have he := budget_sparse_unique hs hFe hG hmF hmG
        rw [he]
        exact ⟨hyG, hmax⟩
      by_cases hex' : ∃ b, IsEdgeNeighbor K x b ∧ t b = 0 ∧ b ≠ a
      · obtain ⟨b, hb, htb, hba⟩ := hex'
        obtain ⟨hbF, hmb⟩ := hmax b hb htb hba
        refine ⟨a, b, ?_⟩
        intro y hy hty
        by_cases hya : y = a
        · exact Or.inl hya
        right
        obtain ⟨hyF, hmy⟩ := hmax y hy hty hya
        by_contra hyb
        exact (hmb y hyF hyb).not_ge (hmy b hbF (Ne.symm hyb)).le
      · refine ⟨a, a, ?_⟩
        intro y hy hty
        left
        by_contra hn
        exact hex' ⟨y, hy, hty, hn⟩
    · exact ⟨x, x, fun y hy hty => (hex ⟨y, hy, hty⟩).elim⟩
  · have hside : ∀ z, IsVertex K z →
        t z = 1 ∨ (t x - t z) / (t x - 1) ≤ 0 := by
      intro z hz
      rcases hlevels z hz with h | h | h
      · right
        rw [h, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos hx0.le (sub_nonpos.mpr hx1.le)
      · right
        rw [h, sub_self, zero_div]
      · exact Or.inl h
    by_cases hex : ∃ a, IsEdgeNeighbor K x a ∧ t a = 1
    · obtain ⟨a, ha, hta⟩ := hex
      obtain ⟨f, hfx, hfa, hfn, hfp⟩ := budget_edge_slack ha
      refine ⟨a, ?_⟩
      intro y hy hty
      by_contra hya
      obtain ⟨G, hG, hmG, _, hother, _⟩ :=
        budget_sparse_end_triangle hK t hx0 hx1 (Or.inr rfl)
          ha hta hy hty hya hside f hfx hfa hfn hfp
      have he := budget_sparse_unique hs hFe hG hmF hmG
      obtain ⟨z, hz, hzx⟩ := hF.2.2.2.2.2.1
      have hzero := hF.2.2.2.2.2.2 z hz hzx
      rw [he] at hz
      have hone := hother z hz hzx
      linarith
    · exact ⟨x, fun y hy hty => (hex ⟨y, hy, hty⟩).elim⟩

theorem budget_horizontal_middle {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1) (hB : IsFacet K {z ∈ K | t z = 0})
    {x y : E} (hxy : IsEdgeNeighbor K x y)
    (hx0 : 0 < t x) (hx1 : t x < 1) (hty : t y = t x)
    (hdir : y - x ∉ vectorSpan ℝ {z ∈ K | t z = 1}) :
    ∃ G ∈ budgetExternal K t, budgetMiddle t G = {x, y} ∧
      budgetWeight t x G = 1 := by
  classical
  have hy0 : 0 < t y := by rwa [hty]
  have hy1 : t y < 1 := by rwa [hty]
  obtain ⟨G, hG, htri, hxG, hyG, u, huG, hu, htu⟩ :=
    lemma_6_1 hK hd h3 t ht hB
      (fun _ hv h0 h1 => lemma_6_1_vertex_charges hK hd h3 t ht hB hv h0 h1)
      x y hxy hx0 hx1 hy0 hy1 hdir
  have hx' := budget_vertex_restrict hG.1.1 hxy.1 hxG
  have hy' := budget_vertex_restrict hG.1.1 hxy.2.1 hyG
  have hu' := budget_vertex_restrict hG.1.1 hu huG
  have hxu : x ≠ u := by
    intro he
    rw [he, htu] at hx1
    exact lt_irrefl _ hx1
  have hyu : y ≠ u := by
    intro he
    rw [he, htu] at hy1
    exact lt_irrefl _ hy1
  have hm : budgetMiddle t G = {x, y} := by
    ext z
    constructor
    · intro hz
      rcases budget_triangle_vertices htri hx' hy' hu' hxy.2.2.1 hxu hyu
          z hz.1 with he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · have hlt := hz.2.2
        rw [he, htu] at hlt
        exact (lt_irrefl _ hlt).elim
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨hx', hx0, hx1⟩
      · exact ⟨hy', hy0, hy1⟩
  refine ⟨G, budget_external_of_middle t hG htri hxG hx0 hx1, hm, ?_⟩
  have hcard : (budgetMiddle t G).ncard = 2 := by
    rw [hm]
    have he : ({x, y} : Set E) = ↑({x, y} : Finset E) := by simp
    rw [he, Set.ncard_coe_finset]
    simp [hxy.2.2.1]
  have hxM : x ∈ budgetMiddle t G := ⟨hx', hx0, hx1⟩
  simp [budgetWeight, hxM, hcard]

theorem budget_sparse_horizontal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1) (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    ∃ w : E, ∀ y, IsEdgeNeighbor K x y → t y = t x →
      y - x ∉ vectorSpan ℝ {z ∈ K | t z = 1} → y = w := by
  classical
  obtain ⟨⟨F, hF⟩, hs⟩ := hx
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hFe := budget_external_of_middle t hF.1 hF.2.1 hF.2.2.1.1 hx0 hx1
  have hwF := budget_weight_single t (budget_charge_middle hF)
  by_cases hex : ∃ w, IsEdgeNeighbor K x w ∧ t w = t x ∧
      w - x ∉ vectorSpan ℝ {z ∈ K | t z = 1}
  · obtain ⟨w, hw, htw, hdw⟩ := hex
    obtain ⟨G, hG, hmG, hwG⟩ :=
      budget_horizontal_middle hK hd h3 t ht hB hw hx0 hx1 htw hdw
    refine ⟨w, ?_⟩
    intro y hy hty hdy
    by_contra hyw
    obtain ⟨H, hH, hmH, hwH⟩ :=
      budget_horizontal_middle hK hd h3 t ht hB hy hx0 hx1 hty hdy
    have hFG : F ≠ G := by
      intro he
      rw [he, hwG] at hwF
      omega
    have hFH : F ≠ H := by
      intro he
      rw [he, hwH] at hwF
      omega
    have hGH : G ≠ H := by
      intro he
      have hm : y ∈ budgetMiddle t G := by rw [he, hmH]; simp
      rw [hmG] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hyw (hm.resolve_left hy.2.2.1.symm)
    have hsub : (↑({F, G, H} : Finset (Set E)) : Set (Set E)) ⊆
        budgetExternal K t := by
      intro A hA
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact hFe
      · exact hG
      · exact hH
    have h := hs _ hsub
    simp [hFG, hFH, hGH, hwF, hwG, hwH] at h
  · exact ⟨x, fun y hy hty hdy => (hex ⟨y, hy, hty, hdy⟩).elim⟩

theorem budget_span_of_vertices {K : Set E} (hK : IsPolytope K)
    (x : E) (W : Submodule ℝ E)
    (hW : ∀ z, IsVertex K z → z - x ∈ W) :
    vectorSpan ℝ K ≤ W := by
  have hc : Convex ℝ {z : E | z - x ∈ W} := by
    intro a ha b hb r s hr hs hrs
    change a - x ∈ W at ha
    change b - x ∈ W at hb
    change r • a + s • b - x ∈ W
    have he : r • a + s • b - x = r • (a - x) + s • (b - x) := by
      calc
        _ = r • a + s • b - (r + s) • x := by rw [hrs, one_smul]
        _ = _ := by module
    rw [he]
    exact W.add_mem (W.smul_mem r ha) (W.smul_mem s hb)
  have hsub : K ⊆ {z : E | z - x ∈ W} := by
    have he : K = convexHull ℝ {z | IsVertex K z} :=
      hK.eq_convexHull_extremePoints
    rw [he]
    exact convexHull_min (fun z hz => hW z hz) hc
  unfold vectorSpan
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change a - b ∈ W
  have ha' : a - x ∈ W := hsub ha
  have hb' : b - x ∈ W := hsub hb
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem ha' hb'

theorem budget_edge_of_slack {K : Set E} (hK : IsPolytope K)
    {x y : E} (hx : IsVertex K x) (hy : IsVertex K y) (hxy : x ≠ y)
    (q : E →ᵃ[ℝ] ℝ) (hqx : q x = 0) (hqy : q y = 0)
    (hq : ∀ z, IsVertex K z → z ≠ x → z ≠ y → 0 < q z) :
    IsEdgeNeighbor K x y := by
  let F := {z ∈ K | q z = 0}
  have hnn : ∀ z ∈ K, 0 ≤ q z := by
    apply budget_vertex_range hK q (convex_Ici (0 : ℝ))
    intro z hz
    change 0 ≤ q z
    by_cases hzx : z = x
    · rw [hzx, hqx]
    by_cases hzy : z = y
    · rw [hzy, hqy]
    exact (hq z hz hzx hzy).le
  have hxF : x ∈ F := ⟨hx.1, hqx⟩
  have hyF : y ∈ F := ⟨hy.1, hqy⟩
  have hFe : IsExposedFace K F :=
    ⟨fun _ h => h.1, ⟨x, hxF⟩, q, hnn, rfl⟩
  have hp := IsExposedFace.isPolytope hK hFe
  let L := Submodule.span ℝ ({y - x} : Set E)
  have hle : vectorSpan ℝ F ≤ L := by
    apply budget_span_of_vertices hp x L
    intro z hz
    by_cases hzx : z = x
    · rw [hzx, sub_self]
      exact L.zero_mem
    by_cases hzy : z = y
    · rw [hzy]
      exact Submodule.subset_span (by simp)
    have hpos := hq z (IsExposedFace.isVertex_of_isVertex hFe hz) hzx hzy
    exact (hpos.ne' hz.1.2).elim
  have hge : L ≤ vectorSpan ℝ F :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (budget_difference_mem hxF hyF))
  have hd : affineDim F = 1 := by
    unfold affineDim
    rw [le_antisymm hle hge]
    exact finrank_span_singleton (sub_ne_zero.mpr hxy.symm)
  exact ⟨hx, hy, hxy, F, ⟨hFe.1, hFe.2.1, hFe.2.2, hd⟩, hxF, hyF⟩

/-- The charged triangle exposes its apex after a sufficiently small tilt
toward the middle layer. -/
theorem budget_exception_slack {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetExceptions K t) :
    IsVertex K x ∧ ∃ f : E →ᵃ[ℝ] ℝ, f x = 0 ∧
      ∀ z, IsVertex K z → z ≠ x → 0 < f z := by
  classical
  obtain ⟨F, hF⟩ := hx
  obtain ⟨hface, htri, hxF, hx0, hx1, _, hzero⟩ := hF
  have hxv := IsExposedFace.isVertex_of_isVertex hface.1 hxF
  obtain ⟨p, hp, hFp⟩ := hface.1.2.2
  have hpx : p x = 0 := by
    have hm := hxF.1
    rw [hFp] at hm
    exact hm.2
  let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (t x) - t
  have hg : ∀ z, g z = t x - t z := fun _ => rfl
  obtain ⟨M, hM⟩ :=
    ((budget_finite_vertices hK).image (fun z => -g z / p z)).bddAbove
  let f : E →ᵃ[ℝ] ℝ := g + (M + 1) • p
  have hf : ∀ z, f z = g z + (M + 1) * p z := fun _ => rfl
  refine ⟨hxv, f, ?_, ?_⟩
  · rw [hf, hg, hpx]
    ring
  · intro z hz hzx
    rw [hf]
    by_cases hzF : z ∈ F
    · have hz' := budget_vertex_restrict hface.1.1 hz hzF
      have htz := hzero z hz' hzx
      have hpz : p z = 0 := by
        rw [hFp] at hzF
        exact hzF.2
      rw [hg, htz, hpz]
      linarith
    · have hpz : 0 < p z := by
        refine lt_of_le_of_ne (hp z hz.1) ?_
        intro he
        apply hzF
        rw [hFp]
        exact ⟨hz.1, he.symm⟩
      have hbound : -g z / p z ≤ M := hM ⟨z, hz, rfl⟩
      have hbound' := (div_le_iff₀ hpz).mp hbound
      linarith

/-- A functional decreasing somewhere from an exposed vertex decreases
along an incident edge. -/
theorem budget_vertex_descent {K : Set E} (hK : IsPolytope K)
    {x : E} (hx : IsVertex K x)
    (f : E →ᵃ[ℝ] ℝ) (hfx : f x = 0)
    (hf : ∀ z, IsVertex K z → z ≠ x → 0 < f z)
    (g : E →ᵃ[ℝ] ℝ) (hgx : g x = 0)
    (hneg : ∃ z ∈ K, g z < 0) :
    ∃ y, IsEdgeNeighbor K x y ∧ g y < 0 := by
  classical
  have hneg' : ∃ z, IsVertex K z ∧ g z < 0 := by
    by_contra! hn
    have hnn : ∀ z ∈ K, g z ∈ Set.Ici (0 : ℝ) :=
      budget_vertex_range hK g (convex_Ici _) hn
    obtain ⟨z, hz, hgz⟩ := hneg
    exact hgz.not_ge (hnn z hz)
  obtain ⟨a, ha, hga⟩ := hneg'
  let W := {z | IsVertex K z ∧ z ≠ x}
  have hW : W.Finite :=
    (budget_finite_vertices hK).subset (fun _ hz => hz.1)
  have hax : a ≠ x := by
    intro he
    rw [he, hgx] at hga
    exact lt_irrefl _ hga
  have haW : a ∈ W := ⟨ha, hax⟩
  have hfW : ∀ z ∈ W, 0 < f z := fun z hz => hf z hz.1 hz.2
  obtain ⟨m, hm, w, hw, hmw⟩ :=
    budget_min_ratio W hW ⟨a, haW⟩ f g hfW
  have hmneg : m < 0 := by
    by_contra! hm0
    have hmul := mul_nonneg hm0 (hfW a haW).le
    have := hm a haW
    linarith
  let p : E →ᵃ[ℝ] ℝ := g - m • f
  have hp : ∀ z, p z = g z - m * f z := fun _ => rfl
  let S := {z ∈ W | p z = 0}
  have hSW : S ⊆ W := fun _ hz => hz.1
  have hpx : p x = 0 := by rw [hp, hgx, hfx]; ring
  have hpos : ∀ z ∈ W, z ∉ S → 0 < p z := by
    intro z hz hn
    have hne : p z ≠ 0 := fun h => hn ⟨hz, h⟩
    exact lt_of_le_of_ne (hm z hz) hne.symm
  have hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ r : E →ᵃ[ℝ] ℝ, r x = 0 ∧ r x = 0 ∧ r u = 0 ∧ r v < 0 := by
    intro u hu v hv huv
    have hnc := budget_noncollinear hx hu.1.1 hv.1.1
      hu.1.2.symm hv.1.2.symm huv
    obtain ⟨l, hlu, hlv⟩ := budget_linear_separate (u - x) (v - x) hnc
    let r : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l x)
    have hr : ∀ z, r z = l (z - x) := by
      intro z
      change l z - l x = l (z - x)
      rw [map_sub]
    have hrx : r x = 0 := by rw [hr, sub_self, map_zero]
    exact ⟨r, hrx, hrx, by rw [hr, hlu], by rw [hr]; exact hlv⟩
  obtain ⟨y, hy, q, hqx, _, hqy, hq⟩ :=
    budget_refine_slack W hW x x f hfx hfx hfW S.ncard S hSW
      ⟨w, hw, hmw⟩ le_rfl p hpx hpx (fun _ hz => hz.2) hpos hsep
  have hyW := hSW hy
  have hgy : g y < 0 := by
    have he : g y - m * f y = 0 := hy.2
    have hlt := mul_neg_of_neg_of_pos hmneg (hfW y hyW)
    linarith
  refine ⟨y, ?_, hgy⟩
  exact budget_edge_of_slack hK hx hyW.1 hyW.2.symm q hqx hqy
    (fun z hz hzx hzy => hq z ⟨hz, hzx⟩ hzy)

theorem budget_sparse_test {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    (l : E →ₗ[ℝ] ℝ)
    (hedge : ∀ y, IsEdgeNeighbor K x y → 0 ≤ l (y - x)) :
    ∀ z ∈ K, 0 ≤ l (z - x) := by
  obtain ⟨hxv, f, hfx, hf⟩ := budget_exception_slack hK t hx.1
  let g : E →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ E (l x)
  have hg : ∀ z, g z = l (z - x) := by
    intro z
    change l z - l x = l (z - x)
    rw [map_sub]
  have hgx : g x = 0 := by rw [hg, sub_self, map_zero]
  intro z hz
  by_contra! hneg
  obtain ⟨y, hy, hgy⟩ := budget_vertex_descent hK hxv f hfx hf g hgx
    ⟨z, hz, by rw [hg]; exact hneg⟩
  rw [hg] at hgy
  exact hgy.not_ge (hedge y hy)

theorem budget_sparse_span {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    (U : Submodule ℝ E)
    (hedge : ∀ y, IsEdgeNeighbor K x y → y - x ∈ U) :
    vectorSpan ℝ K ≤ U := by
  apply budget_span_of_vertices hK x U
  intro z hz
  by_contra hn
  obtain ⟨l, hl, hlz⟩ := budget_separate_submodule U (z - x) hn
  have hnn := budget_sparse_test hK t hx l
    (fun y hy => (hl _ (hedge y hy)).ge) z hz.1
  exact hlz.not_ge hnn

noncomputable def budgetAdd (W : Submodule ℝ E) (v : E) :
    Submodule ℝ E :=
  W ⊔ Submodule.span ℝ ({v} : Set E)

theorem budget_add_le (W : Submodule ℝ E) (v : E) :
    W ≤ budgetAdd W v :=
  le_sup_left

theorem budget_add_self (W : Submodule ℝ E) (v : E) :
    v ∈ budgetAdd W v :=
  (show Submodule.span ℝ ({v} : Set E) ≤ budgetAdd W v from le_sup_right)
    (Submodule.subset_span (by simp))

theorem budget_add_rank (W : Submodule ℝ E) (v : E) :
    Module.finrank ℝ (budgetAdd W v) ≤ Module.finrank ℝ W + 1 := by
  by_cases hv : v = 0
  · subst v
    have he : budgetAdd W (0 : E) = W := by
      apply le_antisymm
      · apply sup_le le_rfl
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr W.zero_mem)
      · exact budget_add_le W 0
    rw [he]
    exact Nat.le_succ _
  · have hr : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
      finrank_span_singleton hv
    have he := Submodule.finrank_sup_add_finrank_inf_eq W
      (Submodule.span ℝ ({v} : Set E))
    rw [hr] at he
    exact (Nat.le_add_right _ _).trans he.le

theorem budget_add_cases {W : Submodule ℝ E} {v z : E}
    (hz : z ∈ budgetAdd W v) :
    ∃ r : ℝ, z - r • v ∈ W := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hz
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨r, ?_⟩
  rw [hr, ← he, add_sub_cancel_right]
  exact ha

theorem budget_three_directions (W : Submodule ℝ E) (a b c : E) :
    ∃ U : Submodule ℝ E, W ≤ U ∧ a ∈ U ∧ b ∈ U ∧ c ∈ U ∧
      Module.finrank ℝ U ≤ Module.finrank ℝ W + 3 := by
  let A := budgetAdd W a
  let B := budgetAdd A b
  let U := budgetAdd B c
  have hWA : W ≤ A := budget_add_le W a
  have hAB : A ≤ B := budget_add_le A b
  have hBU : B ≤ U := budget_add_le B c
  refine ⟨U, hWA.trans (hAB.trans hBU),
    hBU (hAB (budget_add_self W a)), hBU (budget_add_self A b),
    budget_add_self B c, ?_⟩
  have h1 : Module.finrank ℝ A ≤ Module.finrank ℝ W + 1 :=
    budget_add_rank W a
  have h2 : Module.finrank ℝ B ≤ Module.finrank ℝ A + 1 :=
    budget_add_rank A b
  have h3 : Module.finrank ℝ U ≤ Module.finrank ℝ B + 1 :=
    budget_add_rank B c
  omega

def budgetOut (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) : Set E :=
  {y | IsEdgeNeighbor K x y ∧
    y - x ∉ vectorSpan ℝ {z ∈ K | t z = 1}}

theorem budget_sparse_dimension {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    {a b c w : E}
    (hedges : ∀ y, IsEdgeNeighbor K x y →
      y = a ∨ y = b ∨ y = c ∨ y = w ∨
        y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1}) :
    affineDim K ≤ affineDim {z ∈ K | t z = 1} + 4 := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  obtain ⟨U, hWU, ha, hb, hc, hr⟩ :=
    budget_three_directions W (a - x) (b - x) (c - x)
  let V := budgetAdd U (w - x)
  have hUV : U ≤ V := budget_add_le U (w - x)
  have hspan : vectorSpan ℝ K ≤ V := by
    apply budget_sparse_span hK t hx V
    intro y hy
    rcases hedges y hy with he | he | he | he | hm
    · rw [he]
      exact hUV ha
    · rw [he]
      exact hUV hb
    · rw [he]
      exact hUV hc
    · rw [he]
      exact budget_add_self U (w - x)
    · exact hUV (hWU hm)
  have hlow : affineDim K ≤ Module.finrank ℝ V := Submodule.finrank_mono hspan
  have hhigh : Module.finrank ℝ V ≤ Module.finrank ℝ U + 1 :=
    budget_add_rank U (w - x)
  change affineDim K ≤ Module.finrank ℝ W + 4
  omega

theorem budget_sparse_fourth {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    (a b c : E) :
    ∃ y ∈ budgetOut K t x, y ≠ a ∧ y ≠ b ∧ y ≠ c := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  obtain ⟨U, hWU, ha, hb, hc, hr⟩ :=
    budget_three_directions W (a - x) (b - x) (c - x)
  by_contra hn
  have hspan : vectorSpan ℝ K ≤ U := by
    apply budget_sparse_span hK t hx U
    intro y hy
    by_cases hm : y - x ∈ W
    · exact hWU hm
    have hyout : y ∈ budgetOut K t x := ⟨hy, hm⟩
    by_cases hya : y = a
    · rwa [hya]
    by_cases hyb : y = b
    · rwa [hyb]
    by_cases hyc : y = c
    · rwa [hyc]
    exact (hn ⟨y, hyout, hya, hyb, hyc⟩).elim
  have hlow : affineDim K ≤ Module.finrank ℝ U := Submodule.finrank_mono hspan
  change affineDim K = Module.finrank ℝ W + 4 at hdim
  omega

theorem budget_height_difference (t : E →ᵃ[ℝ] ℝ) (u v : E) :
    t.linear (u - v) = t u - t v := by
  have he := t.map_vadd v (u - v)
  simp only [vadd_eq_add, sub_add_cancel] at he
  linarith

theorem budget_sparse_frame {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetSparseSet K t)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4) :
    ∃ a b c w : E,
      a ∈ budgetOut K t x ∧ b ∈ budgetOut K t x ∧
      c ∈ budgetOut K t x ∧ w ∈ budgetOut K t x ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ w ∧ b ≠ c ∧ b ≠ w ∧ c ≠ w ∧
      t a = 0 ∧ t b = 0 ∧ t c = 1 ∧ t w = t x ∧
      ∀ y ∈ budgetOut K t x, y = a ∨ y = b ∨ y = c ∨ y = w := by
  obtain ⟨⟨a, b, hab⟩, ⟨c, hc⟩⟩ := budget_sparse_ends hK h3 t ht hB hx
  obtain ⟨w, hw⟩ := budget_sparse_horizontal hK hd h3 t ht hB hx
  obtain ⟨F, hF⟩ := hx.1
  have hxv := IsExposedFace.isVertex_of_isVertex hF.1.1 hF.2.2.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB hxv hx0 hx1
  have hall : ∀ y ∈ budgetOut K t x,
      (y = a ∧ t y = 0) ∨ (y = b ∧ t y = 0) ∨
      (y = c ∧ t y = 1) ∨ (y = w ∧ t y = t x) := by
    intro y hy
    rcases hlevels y hy.1.2.1 with he | he | he
    · rcases hab y hy.1 he with ha | hb
      · exact Or.inl ⟨ha, he⟩
      · exact Or.inr (Or.inl ⟨hb, he⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hw y hy.1 he hy.2, he⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hc y hy.1 he, he⟩))
  have ha : a ∈ budgetOut K t x ∧ t a = 0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ w := by
    obtain ⟨y, hy, hyb, hyc, hyw⟩ := budget_sparse_fourth hK t hx hdim b c w
    rcases hall y hy with ⟨he, ht'⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · subst y
      exact ⟨hy, ht', hyb, hyc, hyw⟩
    · exact (hyb he).elim
    · exact (hyc he).elim
    · exact (hyw he).elim
  have hb : b ∈ budgetOut K t x ∧ t b = 0 ∧ b ≠ c ∧ b ≠ w := by
    obtain ⟨y, hy, hya, hyc, hyw⟩ := budget_sparse_fourth hK t hx hdim a c w
    rcases hall y hy with ⟨he, _⟩ | ⟨he, ht'⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · exact (hya he).elim
    · subst y
      exact ⟨hy, ht', hyc, hyw⟩
    · exact (hyc he).elim
    · exact (hyw he).elim
  have hc' : c ∈ budgetOut K t x ∧ t c = 1 ∧ c ≠ w := by
    obtain ⟨y, hy, hya, hyb, hyw⟩ := budget_sparse_fourth hK t hx hdim a b w
    rcases hall y hy with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, ht'⟩ | ⟨he, _⟩
    · exact (hya he).elim
    · exact (hyb he).elim
    · subst y
      exact ⟨hy, ht', hyw⟩
    · exact (hyw he).elim
  have hw' : w ∈ budgetOut K t x ∧ t w = t x := by
    obtain ⟨y, hy, hya, hyb, hyc⟩ := budget_sparse_fourth hK t hx hdim a b c
    rcases hall y hy with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, ht'⟩
    · exact (hya he).elim
    · exact (hyb he).elim
    · exact (hyc he).elim
    · subst y
      exact ⟨hy, ht'⟩
  refine ⟨a, b, c, w, ha.1, hb.1, hc'.1, hw'.1,
    ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hb.2.2.1, hb.2.2.2, hc'.2.2,
    ha.2.1, hb.2.1, hc'.2.1, hw'.2, ?_⟩
  intro y hy
  rcases hall y hy with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr he))

/-- In quotient dimension four, deleting any one of the four projected
edge directions leaves a supporting hyperplane of codimension one. -/
theorem budget_sparse_coordinate {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    {x : E} (hx : x ∈ budgetSparseSet K t)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    {a b c w : E} (ha : a ∈ budgetOut K t x)
    (hall : ∀ y ∈ budgetOut K t x, y = a ∨ y = b ∨ y = c ∨ y = w) :
    ∃ p : E →ᵃ[ℝ] ℝ,
      p x = 0 ∧ 0 < p.linear (a - x) ∧
      p.linear (b - x) = 0 ∧ p.linear (c - x) = 0 ∧
      p.linear (w - x) = 0 ∧
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, p.linear v = 0) ∧
      (∀ z ∈ K, 0 ≤ p z) ∧
      (p '' {z | IsVertex K z}).ncard ≤ 3 := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  obtain ⟨U, hWU, hb, hc, hw, hr⟩ :=
    budget_three_directions W (b - x) (c - x) (w - x)
  have hother : ∀ y, IsEdgeNeighbor K x y → y ≠ a → y - x ∈ U := by
    intro y hy hya
    by_cases hm : y - x ∈ W
    · exact hWU hm
    rcases hall y ⟨hy, hm⟩ with he | he | he | he
    · exact (hya he).elim
    · rwa [he]
    · rwa [he]
    · rwa [he]
  have hax : a - x ∉ U := by
    intro hm
    have hspan : vectorSpan ℝ K ≤ U := by
      apply budget_sparse_span hK t hx U
      intro y hy
      by_cases he : y = a
      · rwa [he]
      · exact hother y hy he
    have hle : affineDim K ≤ Module.finrank ℝ U :=
      Submodule.finrank_mono hspan
    change affineDim K = Module.finrank ℝ W + 4 at hdim
    omega
  obtain ⟨l, hl, hla⟩ := budget_separate_submodule U (a - x) hax
  let m : E →ₗ[ℝ] ℝ := -l
  have hm : ∀ v ∈ U, m v = 0 := by
    intro v hv
    change -l v = 0
    rw [hl v hv, neg_zero]
  have hma : 0 < m (a - x) := neg_pos.mpr hla
  have hnn : ∀ z ∈ K, 0 ≤ m (z - x) := by
    apply budget_sparse_test hK t hx m
    intro y hy
    by_cases he : y = a
    · rw [he]
      exact hma.le
    · exact (hm _ (hother y hy he)).ge
  let p : E →ᵃ[ℝ] ℝ := m.toAffineMap - AffineMap.const ℝ E (m x)
  have hp : ∀ z, p z = m (z - x) := by
    intro z
    change m z - m x = m (z - x)
    rw [map_sub]
  have hpx : p x = 0 := by rw [hp, sub_self, map_zero]
  have hlin : p.linear = m := by
    ext v
    have he := budget_height_difference p (v + x) x
    rw [add_sub_cancel_right, hpx, sub_zero, hp, add_sub_cancel_right] at he
    exact he
  have hpn : ∀ z ∈ K, 0 ≤ p z := by
    intro z hz
    rw [hp]
    exact hnn z hz
  let F := {z ∈ K | p z = 0}
  have hxF : x ∈ F := ⟨ha.1.1.1, hpx⟩
  have hFe : IsExposedFace K F :=
    ⟨fun _ hz => hz.1, ⟨x, hxF⟩, p, hpn, rfl⟩
  have hne : F ≠ K := by
    intro he
    have haF : a ∈ F := by
      rw [he]
      exact ha.1.2.1.1
    have he' : p a = 0 := haF.2
    rw [hp] at he'
    exact hma.ne' he'
  have hlt := budget_face_dim_lt hFe hne
  have hspan : vectorSpan ℝ K ≤ budgetAdd (vectorSpan ℝ F) (a - x) := by
    apply budget_sparse_span hK t hx
    intro y hy
    by_cases he : y = a
    · rw [he]
      exact budget_add_self _ _
    have hyF : y ∈ F := by
      refine ⟨hy.2.1.1, ?_⟩
      rw [hp, hm _ (hother y hy he)]
    exact budget_add_le _ _ (budget_difference_mem hxF hyF)
  have hle : affineDim K ≤ affineDim F + 1 :=
    (Submodule.finrank_mono hspan).trans (budget_add_rank _ _)
  have hfacet : IsFacet K F :=
    ⟨hFe.1, hFe.2.1, hne, hFe.2.2, by omega⟩
  refine ⟨p, hpx, ?_, ?_, ?_, ?_, ?_, hpn, h3 F hfacet p hpn rfl⟩
  · rw [hlin]
    exact hma
  · rw [hlin]
    exact hm _ hb
  · rw [hlin]
    exact hm _ hc
  · rw [hlin]
    exact hm _ hw
  · intro v hv
    rw [hlin]
    exact hm _ (hWU hv)

def budgetFiber (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) : Set E :=
  {z ∈ K | z - x ∈ vectorSpan ℝ {u ∈ K | t u = 1}}

theorem budget_fiber_eq {K : Set E} (t : E →ᵃ[ℝ] ℝ)
    {x y : E} (he : y - x ∈ vectorSpan ℝ {z ∈ K | t z = 1}) :
    budgetFiber K t x = budgetFiber K t y := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    have hm := W.sub_mem hz.2 he
    simpa only [sub_sub_sub_cancel_right] using hm
  · intro hz
    refine ⟨hz.1, ?_⟩
    have hm := W.add_mem hz.2 he
    simpa only [sub_add_sub_cancel] using hm

theorem budget_fiber_height {K : Set E} (t : E →ᵃ[ℝ] ℝ)
    {x z : E} (hz : z ∈ budgetFiber K t x) :
    t z = t x := by
  have hlin := affineMap_linear_eq_zero_of_const_on
    (F := {u ∈ K | t u = 1}) (φ := t) (c := 1) (fun _ h => h.2)
  have he := hlin _ hz.2
  rw [budget_height_difference] at he
  exact sub_eq_zero.mp he

theorem budget_fiber_dimension (K : Set E) (t : E →ᵃ[ℝ] ℝ) (x : E) :
    affineDim (budgetFiber K t x) ≤ affineDim {z ∈ K | t z = 1} := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  have hle : vectorSpan ℝ (budgetFiber K t x) ≤ W := by
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ W
    simpa only [sub_sub_sub_cancel_right] using W.sub_mem ha.2 hb.2
  exact Submodule.finrank_mono hle

theorem budget_sparse_decomposition {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    {a b c w : E}
    (hall : ∀ y ∈ budgetOut K t x, y = a ∨ y = b ∨ y = c ∨ y = w)
    {v : E} (hv : v ∈ vectorSpan ℝ K) :
    ∃ r s u m : ℝ,
      v - r • (a - x) - s • (b - x) - u • (c - x) - m • (w - x) ∈
        vectorSpan ℝ {z ∈ K | t z = 1} := by
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  let D := budgetAdd W (w - x)
  let C := budgetAdd D (c - x)
  let B := budgetAdd C (b - x)
  let A := budgetAdd B (a - x)
  have hWD : W ≤ D := budget_add_le _ _
  have hDC : D ≤ C := budget_add_le _ _
  have hCB : C ≤ B := budget_add_le _ _
  have hBA : B ≤ A := budget_add_le _ _
  have hspan : vectorSpan ℝ K ≤ A := by
    apply budget_sparse_span hK t hx A
    intro y hy
    by_cases hm : y - x ∈ W
    · exact hBA (hCB (hDC (hWD hm)))
    rcases hall y ⟨hy, hm⟩ with he | he | he | he
    · rw [he]
      exact budget_add_self B _
    · rw [he]
      exact hBA (budget_add_self C _)
    · rw [he]
      exact hBA (hCB (budget_add_self D _))
    · rw [he]
      exact hBA (hCB (hDC (budget_add_self W _)))
  obtain ⟨r, hr⟩ := budget_add_cases (W := B) (v := a - x) (hspan hv)
  obtain ⟨s, hs⟩ := budget_add_cases (W := C) (v := b - x) hr
  obtain ⟨u, hu⟩ := budget_add_cases (W := D) (v := c - x) hs
  obtain ⟨m, hm⟩ := budget_add_cases (W := W) (v := w - x) hu
  exact ⟨r, s, u, m, hm⟩

theorem budget_sparse_exposing_linear {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    ∃ l : E →ₗ[ℝ] ℝ,
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, l v = 0) ∧
      (∀ z ∈ K, 0 ≤ l (z - x)) ∧
      ∀ z ∈ K, l (z - x) = 0 → z ∈ budgetFiber K t x := by
  obtain ⟨a, b, c, w, ha, hb, hc, hw, _, _, _, _, _, _,
    _, _, _, _, hall⟩ := budget_sparse_frame hK hd h3 t ht hB hx hdim
  obtain ⟨p, hpx, hpa, hpb, hpc, hpw, hpW, hp, _⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim ha hall
  have hallb : ∀ y ∈ budgetOut K t x, y = b ∨ y = a ∨ y = c ∨ y = w := by
    intro y hy
    have := hall y hy
    tauto
  have hallc : ∀ y ∈ budgetOut K t x, y = c ∨ y = a ∨ y = b ∨ y = w := by
    intro y hy
    have := hall y hy
    tauto
  have hallw : ∀ y ∈ budgetOut K t x, y = w ∨ y = a ∨ y = b ∨ y = c := by
    intro y hy
    have := hall y hy
    tauto
  obtain ⟨q, hqx, hqb, hqa, hqc, hqw, hqW, hq, _⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim hb hallb
  obtain ⟨f, hfx, hfc, hfa, hfb, hfw, hfW, hf, _⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim hc hallc
  obtain ⟨g, hgx, hgw, hga, hgb, hgc, hgW, hg, _⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim hw hallw
  let l := p.linear + q.linear + f.linear + g.linear
  have hl : ∀ v, l v = p.linear v + q.linear v + f.linear v + g.linear v :=
    fun _ => rfl
  have hl' : ∀ z, l (z - x) = p z + q z + f z + g z := by
    intro z
    rw [hl, budget_height_difference, budget_height_difference,
      budget_height_difference, budget_height_difference, hpx, hqx, hfx, hgx]
    ring
  refine ⟨l, ?_, ?_, ?_⟩
  · intro v hv
    rw [hl, hpW v hv, hqW v hv, hfW v hv, hgW v hv]
    ring
  · intro z hz
    rw [hl']
    exact add_nonneg (add_nonneg (add_nonneg (hp z hz) (hq z hz))
      (hf z hz)) (hg z hz)
  · intro z hz he
    rw [hl'] at he
    have hpz : p z = 0 := by linarith [hp z hz, hq z hz, hf z hz, hg z hz]
    have hqz : q z = 0 := by linarith [hp z hz, hq z hz, hf z hz, hg z hz]
    have hfz : f z = 0 := by linarith [hp z hz, hq z hz, hf z hz, hg z hz]
    have hgz : g z = 0 := by linarith [hp z hz, hq z hz, hf z hz, hg z hz]
    obtain ⟨r, s, u, m, hm⟩ := budget_sparse_decomposition hK t hx hall
      (budget_difference_mem ha.1.1.1 hz)
    have hev : ∀ L : E →ₗ[ℝ] ℝ,
        (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, L v = 0) →
        L (z - x) = r * L (a - x) + s * L (b - x) +
          u * L (c - x) + m * L (w - x) := by
      intro L hL
      have h := hL _ hm
      simp only [map_sub, map_smul, smul_eq_mul] at h ⊢
      linarith
    have hr : r = 0 := by
      have h := hev p.linear hpW
      rw [hpb, hpc, hpw, budget_height_difference p z x, hpz, hpx] at h
      have he' : r * p.linear (a - x) = 0 := by linarith
      exact (mul_eq_zero.mp he').resolve_right hpa.ne'
    have hs : s = 0 := by
      have h := hev q.linear hqW
      rw [hqa, hqc, hqw, budget_height_difference q z x, hqz, hqx] at h
      have he' : s * q.linear (b - x) = 0 := by linarith
      exact (mul_eq_zero.mp he').resolve_right hqb.ne'
    have hu : u = 0 := by
      have h := hev f.linear hfW
      rw [hfa, hfb, hfw, budget_height_difference f z x, hfz, hfx] at h
      have he' : u * f.linear (c - x) = 0 := by linarith
      exact (mul_eq_zero.mp he').resolve_right hfc.ne'
    have hm0 : m = 0 := by
      have h := hev g.linear hgW
      rw [hga, hgb, hgc, budget_height_difference g z x, hgz, hgx] at h
      have he' : m * g.linear (w - x) = 0 := by linarith
      exact (mul_eq_zero.mp he').resolve_right hgw.ne'
    refine ⟨hz, ?_⟩
    simpa only [hr, hs, hu, hm0, zero_smul, sub_zero] using hm

theorem budget_sparse_fiber_face {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    IsExposedFace K (budgetFiber K t x) ∧
    budgetFiber K t x ⊆ intrinsicFrontier ℝ K ∧
    affineDim (budgetFiber K t x) ≤ affineDim {z ∈ K | t z = 1} := by
  obtain ⟨l, hl, hnn, hzero⟩ :=
    budget_sparse_exposing_linear hK hd h3 t ht hB hdim hx
  obtain ⟨hxv, _⟩ := budget_exception_slack hK t hx.1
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


theorem budget_sparse_positive {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ)
    (hgap : affineDim {z ∈ K | t z = 1} + 2 ≤ affineDim K)
    (hmany : 3 * 2 ^ (affineDim K - 2) <
      2 * 2 ^ affineDim {z ∈ K | t z = 1} + (budgetSparseSet K t).ncard) :
    (budgetSparseSet K t).Nonempty := by
  have hpow : (2 : ℕ) ^ affineDim {z ∈ K | t z = 1} ≤
      2 ^ (affineDim K - 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hfin : (budgetSparseSet K t).Finite :=
    (budget_finite_exceptions hK t).subset (fun _ hx => hx.1)
  exact (Set.ncard_pos hfin).mp (by omega)

theorem budget_sparse_horizontal_weight {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    ∃ F G : Set E, F ∈ budgetExternal K t ∧ G ∈ budgetExternal K t ∧
      F ≠ G ∧ budgetWeight t x F = 2 ∧ budgetWeight t x G = 1 := by
  obtain ⟨F, hF⟩ := hx.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hFe := budget_external_of_middle t hF.1 hF.2.1 hF.2.2.1.1 hx0 hx1
  have hwF := budget_weight_single t (budget_charge_middle hF)
  obtain ⟨a, b, c, w, _, _, _, hw, _, _, _, _, _, _,
    _, _, _, htw, _⟩ := budget_sparse_frame hK hd h3 t ht hB hx hdim
  obtain ⟨G, hG, _, hwG⟩ :=
    budget_horizontal_middle hK hd h3 t ht hB hw.1 hx0 hx1 htw hw.2
  have hne : F ≠ G := by
    intro he
    rw [he, hwG] at hwF
    omega
  exact ⟨F, G, hFe, hG, hne, hwF, hwG⟩

/-- The two descending coordinates leave only the horizontal direction
undetermined on the middle layer. -/
theorem budget_sparse_coordinate_line {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    ∃ (p q : E →ᵃ[ℝ] ℝ) (d : E),
      (p '' {z | IsVertex K z}).ncard ≤ 3 ∧
      (q '' {z | IsVertex K z}).ncard ≤ 3 ∧
      ∀ y ∈ budgetSparseSet K t, ∀ z ∈ budgetSparseSet K t,
        p y = p z → q y = q z →
        ∃ m : ℝ, y - z - m • d ∈ vectorSpan ℝ {u ∈ K | t u = 1} := by
  obtain ⟨a, b, c, w, ha, hb, hc, hw, _, _, _, _, _, _,
    hta, htb, htc, htw, hall⟩ := budget_sparse_frame hK hd h3 t ht hB hx hdim
  obtain ⟨p, _, hpa, hpb, hpc, hpw, hpW, _, hpcard⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim ha hall
  have hallb : ∀ y ∈ budgetOut K t x, y = b ∨ y = a ∨ y = c ∨ y = w := by
    intro y hy
    have := hall y hy
    tauto
  obtain ⟨q, _, hqb, hqa, hqc, hqw, hqW, _, hqcard⟩ :=
    budget_sparse_coordinate hK h3 t hx hdim hb hallb
  obtain ⟨F, hF⟩ := hx.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  obtain ⟨_, _, hlevels⟩ := budget_height_levels hK h3 t ht hB ha.1.1 hx0 hx1
  have hmid : ∀ y ∈ budgetSparseSet K t, IsVertex K y ∧ t y = t x := by
    intro y hy
    obtain ⟨G, hG⟩ := hy.1
    have hyv := IsExposedFace.isVertex_of_isVertex hG.1.1 hG.2.2.1
    refine ⟨hyv, ?_⟩
    rcases hlevels y hyv with he | he | he
    · exact (hG.2.2.2.1.ne' he).elim
    · exact he
    · exact (hG.2.2.2.2.1.ne he).elim
  refine ⟨p, q, w - x, hpcard, hqcard, ?_⟩
  intro y hy z hz hpy hqy
  obtain ⟨hyv, hty⟩ := hmid y hy
  obtain ⟨hzv, htz⟩ := hmid z hz
  obtain ⟨r, s, u, m, hm⟩ := budget_sparse_decomposition hK t hx hall
    (budget_difference_mem hzv.1 hyv.1)
  have hev : ∀ L : E →ₗ[ℝ] ℝ,
      (∀ v ∈ vectorSpan ℝ {z ∈ K | t z = 1}, L v = 0) →
      L (y - z) = r * L (a - x) + s * L (b - x) +
        u * L (c - x) + m * L (w - x) := by
    intro L hL
    have h := hL _ hm
    simp only [map_sub, map_smul, smul_eq_mul] at h ⊢
    linarith
  have hr : r = 0 := by
    have h := hev p.linear hpW
    rw [hpb, hpc, hpw, budget_height_difference p y z, hpy] at h
    have he : r * p.linear (a - x) = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_right hpa.ne'
  have hs : s = 0 := by
    have h := hev q.linear hqW
    rw [hqa, hqc, hqw, budget_height_difference q y z, hqy] at h
    have he : s * q.linear (b - x) = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_right hqb.ne'
  have htW := affineMap_linear_eq_zero_of_const_on
    (F := {z ∈ K | t z = 1}) (φ := t) (c := 1) (fun _ h => h.2)
  have hu : u = 0 := by
    have h := hev t.linear htW
    rw [hr, hs, budget_height_difference t y z, hty, htz,
      budget_height_difference t c x, htc,
      budget_height_difference t w x, htw] at h
    have he : u * (1 - t x) = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_right (sub_pos.mpr hx1).ne'
  refine ⟨m, ?_⟩
  simpa only [hr, hs, hu, zero_smul, sub_zero] using hm

def budgetSparseFibers (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  budgetFiber K t '' budgetSparseSet K t

theorem budget_sparse_fibers_finite {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) : (budgetSparseFibers K t).Finite := by
  have hfin : (budgetSparseSet K t).Finite :=
    (budget_finite_exceptions hK t).subset (fun _ hx => hx.1)
  exact hfin.image _

/-- On a line of fixed descending coordinates, an exposed fiber is
determined by which endpoint its exposing functional selects. -/
theorem budget_sparse_fiber_count {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    (hne : (budgetSparseSet K t).Nonempty) :
    (budgetSparseFibers K t).ncard ≤ 18 := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, q, d, hp, hq, hline⟩ :=
    budget_sparse_coordinate_line hK hd h3 t ht hB hdim hx
  let R := budgetSparseFibers K t
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  have hrep : ∀ F ∈ R, ∃ y ∈ budgetSparseSet K t, budgetFiber K t y = F :=
    fun _ h => h
  choose! y hy hyF using hrep
  have hv : ∀ F ∈ R, IsVertex K (y F) := by
    intro F hF
    exact (budget_exception_slack hK t (hy F hF).1).1
  have hex : ∀ F ∈ R, ∃ l : E →ₗ[ℝ] ℝ,
      (∀ v ∈ W, l v = 0) ∧ (∀ z ∈ K, 0 ≤ l (z - y F)) ∧
      ∀ z ∈ K, l (z - y F) = 0 → z ∈ budgetFiber K t (y F) := by
    intro F hF
    exact budget_sparse_exposing_linear hK hd h3 t ht hB hdim (hy F hF)
  choose! l hlW hln hlz using hex
  let sign : Set E → Bool := fun F => decide (0 < l F d)
  let code : Set E → ℝ × ℝ × Bool := fun F => (p (y F), q (y F), sign F)
  have hinj : Set.InjOn code R := by
    intro F hF G hG he
    have hep : p (y F) = p (y G) := congrArg Prod.fst he
    have heq : q (y F) = q (y G) :=
      congrArg (fun z : ℝ × ℝ × Bool => z.2.1) he
    have hes : sign F = sign G :=
      congrArg (fun z : ℝ × ℝ × Bool => z.2.2) he
    obtain ⟨m, hm⟩ := hline (y G) (hy G hG) (y F) (hy F hF)
      hep.symm heq.symm
    have hLF := hlW F hF _ hm
    have hLG := hlW G hG _ hm
    rw [map_sub, map_smul, smul_eq_mul] at hLF hLG
    have hFnn := hln F hF (y G) (hv G hG).1
    have hGnn := hln G hG (y F) (hv F hF).1
    have hrev : l G (y F - y G) = -l G (y G - y F) := by
      rw [← map_neg, neg_sub]
    rw [hrev] at hGnn
    have hzero : l F (y G - y F) = 0 ∨ l G (y F - y G) = 0 := by
      by_contra! hn
      have hposF : 0 < l F (y G - y F) := lt_of_le_of_ne hFnn hn.1.symm
      have hposG : 0 < l G (y F - y G) := by
        refine lt_of_le_of_ne ?_ hn.2.symm
        rwa [hrev]
      rw [hrev] at hposG
      have hprodF : 0 < m * l F d := by linarith
      have hprodG : m * l G d < 0 := by linarith
      have hiff : 0 < l F d ↔ 0 < l G d := by
        simpa only [sign, decide_eq_decide] using hes
      rcases lt_trichotomy m 0 with hneg | hzero | hpos
      · have hgd : 0 < l G d := by
          by_contra! hle
          exact hprodG.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le hle)
        exact hprodF.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le
          (hiff.mpr hgd).le)
      · rw [hzero, zero_mul] at hprodF
        exact lt_irrefl _ hprodF
      · have hfd : 0 < l F d := by
          by_contra! hle
          exact hprodF.not_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le hle)
        exact hprodG.not_ge (mul_nonneg hpos.le (hiff.mp hfd).le)
    rw [← hyF F hF, ← hyF G hG]
    rcases hzero with h | h
    · exact budget_fiber_eq t (hlz F hF (y G) (hv G hG).1 h).2
    · exact (budget_fiber_eq t (hlz G hG (y F) (hv F hF).1 h).2).symm
  have hpfin := (budget_finite_vertices hK).image p
  have hqfin := (budget_finite_vertices hK).image q
  let A := hpfin.toFinset
  let B := hqfin.toFinset
  let D := A ×ˢ (B ×ˢ (Finset.univ : Finset Bool))
  have hsub : code '' R ⊆ (D : Set (ℝ × ℝ × Bool)) := by
    rintro _ ⟨F, hF, rfl⟩
    have hpa : p (y F) ∈ A := by
      change p (y F) ∈ hpfin.toFinset
      exact hpfin.mem_toFinset.mpr ⟨y F, hv F hF, rfl⟩
    have hqb : q (y F) ∈ B := by
      change q (y F) ∈ hqfin.toFinset
      exact hqfin.mem_toFinset.mpr ⟨y F, hv F hF, rfl⟩
    exact Finset.mem_product.mpr ⟨hpa,
      Finset.mem_product.mpr ⟨hqb, Finset.mem_univ _⟩⟩
  have hA : A.card ≤ 3 := by
    change hpfin.toFinset.card ≤ 3
    rw [← Set.ncard_coe_finset, hpfin.coe_toFinset]
    exact hp
  have hB' : B.card ≤ 3 := by
    change hqfin.toFinset.card ≤ 3
    rw [← Set.ncard_coe_finset, hqfin.coe_toFinset]
    exact hq
  have hD : D.card ≤ 18 := by
    dsimp only [D]
    rw [Finset.card_product, Finset.card_product]
    have hbool : (Finset.univ : Finset Bool).card = 2 := by simp
    rw [hbool]
    exact (Nat.mul_le_mul hA (Nat.mul_le_mul_right 2 hB')).trans (by decide)
  change R.ncard ≤ 18
  rw [← hinj.ncard_image]
  have hle := Set.ncard_le_ncard hsub D.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans hD

theorem budget_sparse_fibers_disjoint {K : Set E}
    (t : E →ᵃ[ℝ] ℝ) {F G : Set E}
    (hF : F ∈ budgetSparseFibers K t) (hG : G ∈ budgetSparseFibers K t)
    (hne : F ≠ G) :
    Disjoint F G := by
  obtain ⟨x, hx, rfl⟩ := hF
  obtain ⟨y, hy, rfl⟩ := hG
  let W := vectorSpan ℝ {z ∈ K | t z = 1}
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have he : y - x ∈ W := by
    simpa only [sub_sub_sub_cancel_left] using W.sub_mem hz.2 hz'.2
  exact hne (budget_fiber_eq t he)

def budgetInternal (K : Set E) (t : E →ᵃ[ℝ] ℝ) : Set (Set E) :=
  {F ∈ budgetExternal K t | ∀ z ∈ F, 0 < t z ∧ t z < 1}

theorem budget_internal_weight {K : Set E} (t : E →ᵃ[ℝ] ℝ)
    {F : Set E} (hF : F ∈ budgetInternal K t) (x : E) :
    budgetWeight t x F = 0 := by
  classical
  have he : budgetMiddle t F = {z | IsVertex F z} := by
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hF.2 z hz.1⟩⟩
  have hc : (budgetMiddle t F).ncard = 3 := by
    rw [he]
    exact hF.1.1.2.2.2
  simp [budgetWeight, hc]

theorem budget_fiber_internal {K : Set E} (hK : IsPolytope K)
    (t : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ budgetSparseSet K t)
    (hface : IsExposedFace K (budgetFiber K t x)) :
    budgetTriangles (budgetFiber K t x) ⊆ budgetInternal K t := by
  obtain ⟨G, hG⟩ := hx.1
  have hx0 := hG.2.2.2.1
  have hx1 := hG.2.2.2.2.1
  intro F hF
  have htwo : IsTwoFace K F :=
    ⟨IsExposedFace.trans hK hface hF.1.1, hF.1.2⟩
  have hmid : ∀ z ∈ F, 0 < t z ∧ t z < 1 := by
    intro z hz
    rw [budget_fiber_height t (hF.1.1.1 hz)]
    exact ⟨hx0, hx1⟩
  obtain ⟨z, hz⟩ := hF.1.1.2.1
  exact ⟨budget_external_of_middle t htwo hF.2 hz
    (hmid z hz).1 (hmid z hz).2, hmid⟩

theorem budget_sparse_fiber_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A)
    (S : Finset (Set E)) (hS : (S : Set (Set E)) ⊆ budgetSparseFibers K t)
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
    have hSR : (S : Set (Set E)) ⊆ budgetSparseFibers K t := by
      intro G hG
      exact hS (Finset.mem_insert_of_mem hG)
    obtain ⟨x, hx, hxF⟩ := hFR
    have hdata := budget_sparse_fiber_face hK hd h3 t ht hB hdim hx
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
        (show F ∈ budgetSparseFibers K t from ⟨x, hx, hxF⟩) (hSR hG) hne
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

theorem budget_four_sparse_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    (hne : (budgetSparseSet K t).Nonempty)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    ∃ V : Finset E,
      2 * V.card ≤ 36 * 2 ^ affineDim {z ∈ K | t z = 1} +
        (budgetInternal K t).ncard ∧
      ∀ z ∈ budgetSparseSet K t, ∃ v ∈ V, IlluminatesBy K v z := by
  classical
  have hfin := budget_sparse_fibers_finite hK t
  let S := hfin.toFinset
  have hS : (S : Set (Set E)) = budgetSparseFibers K t := hfin.coe_toFinset
  have hcard : S.card ≤ 18 := by
    rw [← Set.ncard_coe_finset, hS]
    exact budget_sparse_fiber_count hK hd h3 t ht hB hdim hne
  have hT : (budgetInternal K t).Finite :=
    (budget_external_finite hK t).subset (fun _ h => h.1)
  have hST : ∀ F ∈ S, budgetTriangles F ⊆ budgetInternal K t := by
    intro F hF
    have hm : F ∈ budgetSparseFibers K t := by rw [← hS]; exact hF
    obtain ⟨x, hx, rfl⟩ := hm
    exact budget_fiber_internal hK t hx
      (budget_sparse_fiber_face hK hd h3 t ht hB hdim hx).1
  obtain ⟨V, hv, hV⟩ := budget_sparse_fiber_cover hK hd h3 t ht hB hdim ih
    S hS.subset (budgetInternal K t) hT hST
  refine ⟨V, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right
      (2 * 2 ^ affineDim {z ∈ K | t z = 1}) hcard
    omega
  · intro z hz
    have hm : budgetFiber K t z ∈ S := by
      change budgetFiber K t z ∈ (S : Set (Set E))
      rw [hS]
      exact ⟨z, hz, rfl⟩
    have hzv := (budget_exception_slack hK t hz.1).1
    exact hV _ hm z hzv ⟨hzv.1, by simp⟩

theorem budget_refined_weight_count {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (j : ℕ) (hj : 1 ≤ j)
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4 ∨ j = 2) :
    4 * (budgetExceptions K t).ncard + 2 * (budgetInternal K t).ncard ≤
      2 * (budgetExternal K t).ncard + (budgetSparseSet K t).ncard * j := by
  classical
  let X := budgetExceptions K t
  let R := budgetSparseSet K t
  let T := budgetExternal K t
  let A := budgetInternal K t
  have hX : X.Finite := budget_finite_exceptions hK t
  have hR : R.Finite := hX.subset (fun _ hx => hx.1)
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
      rcases hdim with hdim | hj2
      · obtain ⟨F, G, hF, hG, hne, hwF, hwG⟩ :=
          budget_sparse_horizontal_weight hK hd h3 t ht hB hdim hr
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
      · obtain ⟨F, hF⟩ := hx'
        have hFT : F ∈ T := budget_external_of_middle t hF.1 hF.2.1
          hF.2.2.1.1 hF.2.2.2.1 hF.2.2.2.2.1
        have hFU : F ∈ U := by
          change F ∈ (U : Set (Set E))
          rwa [hU]
        have hle := Finset.single_le_sum
          (f := fun G => budgetWeight t x G) (fun _ _ => Nat.zero_le _) hFU
        rw [budget_weight_single t (budget_charge_middle hF)] at hle
        omega
    · have hn : ¬ BudgetSparse K t x := fun h => hr ⟨hx', h⟩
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
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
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

theorem budget_four_weight_count {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4) :
    4 * (budgetExceptions K t).ncard + 2 * (budgetInternal K t).ncard ≤
      2 * (budgetExternal K t).ncard + (budgetSparseSet K t).ncard := by
  simpa only [mul_one] using
    budget_refined_weight_count hK hd h3 t ht hB 1 le_rfl (Or.inl hdim)

theorem budget_weight_count_internal {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0}) :
    2 * (budgetExceptions K t).ncard + (budgetInternal K t).ncard ≤
      (budgetExternal K t).ncard + (budgetSparseSet K t).ncard := by
  have h := budget_refined_weight_count hK hd h3 t ht hB 2 (by decide) (Or.inr rfl)
  omega

theorem budget_transfer_with_partial_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (W V : Finset E)
    (hW : ∀ z, IsVertex K z → t z = 1 → ∃ w ∈ W, IlluminatesBy K w z)
    (hV : ∀ z ∈ budgetSparseSet K t,
      (∃ v ∈ V, IlluminatesBy K v z) ∨ (∃ w ∈ W, IlluminatesBy K w z)) :
    illuminationNumber K + (budgetSparseSet K t).ncard ≤
      illuminationNumber {z ∈ K | t z = 0} + W.card +
        (budgetExceptions K t).ncard + V.card := by
  classical
  obtain ⟨U, hu, hU⟩ := budget_transfer_regular hK hd h3 t ht hB
  have hbody := hK.isConvexBody (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim K))
  obtain ⟨c, hc⟩ := hbody.intrinsicInterior_nonempty
  let X := budgetExceptions K t
  let R := budgetSparseSet K t
  let D := X \ R
  have hX : X.Finite := budget_finite_exceptions hK t
  have hR : R.Finite := hX.subset (fun _ hx => hx.1)
  have hD : D.Finite := hX.subset (fun _ hx => hx.1)
  have hdis : Disjoint R D := by
    apply Set.disjoint_left.mpr
    exact fun _ h h' => h'.2 h
  have he : R ∪ D = X := by
    ext z
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      by_cases hr : z ∈ R
      · exact Or.inl hr
      · exact Or.inr ⟨h, hr⟩
  have hcount := Set.ncard_union_eq hdis hR hD
  rw [he] at hcount
  let L := hD.toFinset.image (fun z => c - z)
  have hl : L.card ≤ D.ncard := by
    have hd' : hD.toFinset.card = D.ncard := by
      rw [← Set.ncard_coe_finset, hD.coe_toFinset]
    exact Finset.card_image_le.trans hd'.le
  have hcover : Illuminates K (((U ∪ W) ∪ (V ∪ L) : Finset E) : Set E) := by
    apply illuminates_of_vertices hK
    intro z hz
    by_cases hr : z ∈ R
    · rcases hV z hr with ⟨v, hv, hvz⟩ | ⟨w, hw, hwz⟩
      · exact ⟨v, Finset.mem_union.mpr
          (Or.inr (Finset.mem_union.mpr (Or.inl hv))), hvz⟩
      · exact ⟨w, Finset.mem_union.mpr
          (Or.inl (Finset.mem_union.mpr (Or.inr hw))), hwz⟩
    by_cases hx : z ∈ X
    · have hzD : z ∈ D := ⟨hx, hr⟩
      have hm : c - z ∈ L :=
        Finset.mem_image.mpr ⟨z, by simpa using hzD, rfl⟩
      exact ⟨c - z, Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inr hm))),
        illuminatesBy_of_mem_intrinsicInterior hc⟩
    have hm : t z ∈ t '' K := ⟨z, hz.1, rfl⟩
    rw [ht] at hm
    rcases hm.2.eq_or_lt with he' | he'
    · obtain ⟨w, hw, hwz⟩ := hW z hz he'
      exact ⟨w, Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr hw))), hwz⟩
    · obtain ⟨u, hum, huz⟩ := hU z hz he' hx
      exact ⟨u, Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl hum))), huz⟩
  have hi := illuminationNumber_le_of_illuminates
    (hbody.intrinsicFrontier_nonempty (by omega)) hcover
  have h1 := Finset.card_union_le U W
  have h2 := Finset.card_union_le V L
  have h3' := Finset.card_union_le (U ∪ W) (V ∪ L)
  change illuminationNumber K + R.ncard ≤
    illuminationNumber {z ∈ K | t z = 0} + W.card + X.ncard + V.card
  omega

theorem budget_transfer_with_sparse_cover {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (W V : Finset E)
    (hW : ∀ z, IsVertex K z → t z = 1 → ∃ w ∈ W, IlluminatesBy K w z)
    (hV : ∀ z ∈ budgetSparseSet K t, ∃ v ∈ V, IlluminatesBy K v z) :
    illuminationNumber K + (budgetSparseSet K t).ncard ≤
      illuminationNumber {z ∈ K | t z = 0} + W.card +
        (budgetExceptions K t).ncard + V.card :=
  budget_transfer_with_partial_cover hK hd h3 t ht hB W V hW
    (fun z hz => Or.inl (hV z hz))

theorem budget_four_quotient {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 4)
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hne : (budgetSparseSet K t).Nonempty)
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  change affineDim K = affineDim C + 4 at hdim
  have hBi := ((budget_nat_iff B).mp
    (ih B hBe (by omega) (by omega) hBn)).1
  have hpB : (2 : ℕ) ^ (affineDim B - 2) = 2 ^ affineDim C * 2 := by
    have he : affineDim B - 2 = affineDim C + 1 := by omega
    rw [he, pow_succ]
  have hpK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ affineDim C * 4 := by
    have he : affineDim K - 2 = affineDim C + 2 := by omega
    rw [he, pow_add]
    norm_num
  obtain ⟨W, hw, hW⟩ := budget_general_face_cover hK (by omega) hCe
    (budget_end_frontiers hK t ht).2 (by omega) ih
  obtain ⟨V, hv, hV⟩ := budget_four_sparse_cover hK hd h3 t ht hB hdim hne ih
  have hi := budget_transfer_cost hK hd h3 t ht hB W
    (fun z hz he => hW z hz ⟨hz.1, he⟩)
  have hi' := budget_transfer_with_sparse_cover hK hd h3 t ht hB W V
    (fun z hz he => hW z hz ⟨hz.1, he⟩) hV
  have hcount := budget_external_count hK t ht hB
  have hweight := budget_four_weight_count hK hd h3 t ht hB hdim
  change illuminationNumber K ≤ illuminationNumber B + W.card +
    (budgetExceptions K t).ncard at hi
  change illuminationNumber K + (budgetSparseSet K t).ncard ≤
    illuminationNumber B + W.card + (budgetExceptions K t).ncard + V.card at hi'
  change 2 * V.card ≤ 36 * 2 ^ affineDim C +
    (budgetInternal K t).ncard at hv
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hpos : 0 < (2 : ℕ) ^ affineDim C := by positivity
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by
    omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩

theorem budget_affine_step (p : E →ᵃ[ℝ] ℝ) (x v : E) (s : ℝ) :
    p (x + s • v) = p x + s * p.linear v := by
  simpa only [vadd_eq_add, map_smul, smul_eq_mul, add_comm] using
    p.map_vadd x (s • v)

theorem budget_span_subset {A B : Set E} (h : A ⊆ B) :
    vectorSpan ℝ A ≤ vectorSpan ℝ B := by
  unfold vectorSpan
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact budget_difference_mem (h hy) (h hx)

theorem budget_intrinsic_mem {A : Set E} {x : E}
    (hx : x ∈ intrinsicInterior ℝ A) : x ∈ A :=
  intrinsicInterior_subset hx

theorem budget_illuminating_span {A : Set E} {x v : E}
    (hx : x ∈ A) (hv : IlluminatesBy A v x) :
    v ∈ vectorSpan ℝ A := by
  obtain ⟨s, hs, hstep⟩ := hv
  have hm := budget_difference_mem hx (budget_intrinsic_mem hstep)
  have he : x + s • v - x = s • v := by abel
  rw [he] at hm
  have hm' := (vectorSpan ℝ A).smul_mem s⁻¹ hm
  rwa [inv_smul_smul₀ hs.ne'] at hm'

theorem budget_positive_slope {A : Set E} {x v : E}
    (hv : IlluminatesBy A v x) (p : E →ᵃ[ℝ] ℝ)
    (hmin : ∀ z ∈ A, p x ≤ p z)
    (hpos : ∃ z ∈ A, p x < p z) :
    0 < p.linear v := by
  obtain ⟨s, hs, hstep⟩ := hv
  obtain ⟨z, hz, hpz⟩ := hpos
  let y := x + s • v
  have hy : y ∈ A := budget_intrinsic_mem hstep
  have hpy : p x < p y := by
    refine lt_of_le_of_ne (hmin y hy) ?_
    intro he
    obtain ⟨δ, hδ, hsmall⟩ :=
      exists_pos_forall_add_smul_mem_intrinsicInterior hstep
        (budget_difference_mem hz hy)
    have hr : 0 < δ / 2 := half_pos hδ
    have hm : y + (δ / 2) • (y - z) ∈ A :=
      budget_intrinsic_mem
        (hsmall (δ / 2) (by rw [abs_of_pos hr]; exact half_lt_self hδ))
    have hle := hmin _ hm
    rw [budget_affine_step, budget_height_difference] at hle
    have hneg := mul_neg_of_pos_of_neg hr (show p y - p z < 0 by linarith)
    linarith
  change p x < p (x + s • v) at hpy
  rw [budget_affine_step] at hpy
  by_contra! hn
  have := mul_nonpos_of_nonneg_of_nonpos hs.le hn
  linarith

theorem budget_finite_tests {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) :
    ∃ P : Set (E →ᵃ[ℝ] ℝ), P.Finite ∧
      (∀ p ∈ P, p '' K = Set.Icc (0 : ℝ) 1) ∧
      ∀ z ∈ affineSpan ℝ K, (∀ p ∈ P, 0 ≤ p z) → z ∈ K := by
  classical
  let D := facetDirections K
  have hD : D.Finite := finite_facetDirections hK
  letI : Fintype ↥D := hD.fintype
  let k := Fintype.card ↥D
  let e : Fin k ≃ ↥D := (Fintype.equivFin ↥D).symm
  let W : Fin k → Submodule ℝ E := fun i => (e i).1
  have hW : facetDirections K ⊆ Set.range W := by
    intro U hU
    refine ⟨e.symm ⟨U, hU⟩, ?_⟩
    simp [W]
  have hex : ∀ i, ∃ p : E →ᵃ[ℝ] ℝ, IsDirectionHeight K (W i) p :=
    fun i => exists_directionHeight hK (e i).2
  choose p hp using hex
  let P := Set.range p ∪ Set.range (fun i => budgetReverse (p i))
  have hfin : P.Finite :=
    (Set.finite_range p).union (Set.finite_range _)
  refine ⟨P, hfin, ?_, ?_⟩
  · rintro q (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hp i).1
    · exact budget_reverse_range _ (hp i).1
  · intro z hz hnn
    have he := polytope_eq_inter_directionHeights hK hd W hW p hp
    rw [he]
    refine ⟨hz, ?_⟩
    intro i
    have h0 := hnn (p i) (Or.inl ⟨i, rfl⟩)
    have h1 := hnn (budgetReverse (p i)) (Or.inr ⟨i, rfl⟩)
    rw [budget_reverse_apply] at h1
    exact ⟨h0, by linarith⟩

theorem budget_tests_open {P : Set (E →ᵃ[ℝ] ℝ)} (hP : P.Finite) :
    IsOpen {z : E | ∀ p ∈ P, 0 < p z} := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    simp
  | @insert p P hp hP ih =>
    have hc : Continuous (fun z => p z) := by
      have he : (fun z => p z) = fun z => p.linear z + p 0 := by
        funext z
        simpa only [vadd_eq_add, add_zero] using p.map_vadd 0 z
      rw [he]
      exact p.linear.continuous_of_finiteDimensional.add continuous_const
    have he : {z : E | ∀ q ∈ insert p P, 0 < q z} =
        {z : E | 0 < p z} ∩ {z : E | ∀ q ∈ P, 0 < q z} := by
      ext z
      simp
    rw [he]
    exact (isOpen_lt continuous_const hc).inter ih

theorem budget_strict_tests_interior {K : Set E}
    {P : Set (E →ᵃ[ℝ] ℝ)} (hP : P.Finite)
    (hrep : ∀ z ∈ affineSpan ℝ K, (∀ p ∈ P, 0 ≤ p z) → z ∈ K)
    {y : E} (hy : y ∈ affineSpan ℝ K) (hstrict : ∀ p ∈ P, 0 < p y) :
    y ∈ intrinsicInterior ℝ K := by
  let i : affineSpan ℝ K → E := Subtype.val
  let U := {z : E | ∀ p ∈ P, 0 < p z}
  have hopen : IsOpen (i ⁻¹' U) :=
    (budget_tests_open hP).preimage continuous_subtype_val
  have hsub : i ⁻¹' U ⊆ i ⁻¹' K := by
    intro z hz
    exact hrep z z.2 (fun p hp => (hz p hp).le)
  have hm : (⟨y, hy⟩ : affineSpan ℝ K) ∈ i ⁻¹' U := hstrict
  exact ⟨⟨y, hy⟩, interior_maximal hsub hopen hm, rfl⟩

theorem budget_inward_of_tests {K : Set E}
    {P : Set (E →ᵃ[ℝ] ℝ)} (hP : P.Finite)
    (hrange : ∀ p ∈ P, p '' K = Set.Icc (0 : ℝ) 1)
    (hrep : ∀ z ∈ affineSpan ℝ K, (∀ p ∈ P, 0 ≤ p z) → z ∈ K)
    {x v : E} (hx : x ∈ K) (hv : v ∈ vectorSpan ℝ K)
    (hactive : ∀ p ∈ P, p x = 0 → 0 < p.linear v) :
    IlluminatesBy K v x := by
  obtain ⟨M, hM⟩ := (hP.image (fun p => -p.linear v / p x)).bddAbove
  let m := max M 0 + 1
  have hm : 0 < m := by
    dsimp [m]
    linarith [le_max_right M (0 : ℝ)]
  have hMm : M < m := by
    dsimp [m]
    linarith [le_max_left M (0 : ℝ)]
  refine ⟨m⁻¹, inv_pos.mpr hm, ?_⟩
  have hspan := add_mem_affineSpan_of_mem_vectorSpan
    (subset_affineSpan ℝ K hx) ((vectorSpan ℝ K).smul_mem m⁻¹ hv)
  apply budget_strict_tests_interior hP hrep hspan
  intro p hp
  rw [budget_affine_step]
  have hpx : 0 ≤ p x := by
    have hmem : p x ∈ p '' K := ⟨x, hx, rfl⟩
    rw [hrange p hp] at hmem
    exact hmem.1
  have hpos : 0 < m * p x + p.linear v := by
    rcases hpx.eq_or_lt with he | hlt
    · rw [← he, mul_zero, zero_add]
      exact hactive p hp he.symm
    · have hle : -p.linear v / p x ≤ M := hM ⟨p, hp, rfl⟩
      have hlt' := (div_lt_iff₀ hlt).mp (hle.trans_lt hMm)
      linarith
  have he : p x + m⁻¹ * p.linear v = m⁻¹ * (m * p x + p.linear v) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  rw [he]
  exact mul_pos (inv_pos.mpr hm) hpos

def BudgetRelative (A : Set E) (V : Finset E) : Prop :=
  ∀ x ∈ A, ∃ v ∈ V, v ∈ vectorSpan ℝ A ∧ IlluminatesBy A v x

theorem budget_relative_of_illuminates {A : Set E}
    (hA : IsPolytope A) {V : Finset E} (hV : Illuminates A (V : Set E))
    {n : ℕ} (hn : 1 ≤ n) (hcard : V.card ≤ n) :
    ∃ U : Finset E, U.card ≤ n ∧ BudgetRelative A U := by
  classical
  by_cases hne : (intrinsicFrontier ℝ A).Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw, hwy⟩ := hV y hy
    have hyA : y ∈ A := by
      rw [intrinsicFrontier_eq_sdiff hA.isClosed] at hy
      exact hy.1
    have hwspan := budget_illuminating_span hyA hwy
    refine ⟨V, hcard, ?_⟩
    intro x hx
    by_cases hi : x ∈ intrinsicInterior ℝ A
    · obtain ⟨δ, hδ, hs⟩ :=
        exists_pos_forall_add_smul_mem_intrinsicInterior hi hwspan
      have hr := half_pos hδ
      exact ⟨w, hw, hwspan, δ / 2, hr,
        hs _ (by rw [abs_of_pos hr]; exact half_lt_self hδ)⟩
    · have hf : x ∈ intrinsicFrontier ℝ A := by
        rw [intrinsicFrontier_eq_sdiff hA.isClosed]
        exact ⟨hx, hi⟩
      obtain ⟨v, hv, hvx⟩ := hV x hf
      exact ⟨v, hv, budget_illuminating_span hx hvx, hvx⟩
  · refine ⟨{0}, by simpa using hn, ?_⟩
    intro x hx
    have hi : x ∈ intrinsicInterior ℝ A := by
      by_contra hn'
      apply hne
      refine ⟨x, ?_⟩
      rw [intrinsicFrontier_eq_sdiff hA.isClosed]
      exact ⟨hx, hn'⟩
    exact ⟨0, by simp, (vectorSpan ℝ A).zero_mem,
      1, zero_lt_one, by simpa using hi⟩

theorem budget_relative_cover {A : Set E} (hA : IsPolytope A)
    (hne : A.Nonempty) (hcost : 2 ≤ affineDim A →
      illuminationNumber A ≤ 2 ^ affineDim A) :
    ∃ V : Finset E, V.card ≤ 2 ^ affineDim A ∧ BudgetRelative A V := by
  have hbody := hA.isConvexBody hne
  have hn : 1 ≤ (2 : ℕ) ^ affineDim A := by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  by_cases hzero : affineDim A = 0
  · obtain ⟨V, hv, hV⟩ := budget_zero_dim_cover hbody hne hzero
    have hcover : Illuminates A (V : Set E) :=
      illuminates_of_vertices hA (fun x hx => hV x hx hx.1)
    exact budget_relative_of_illuminates hA hcover hn (hv.trans hn)
  by_cases hone : affineDim A = 1
  · obtain ⟨V, hv, hV⟩ := budget_small_face_cover hbody hone.le
    have hcover : Illuminates A (V : Set E) :=
      illuminates_of_vertices hA (fun x hx => hV x hx hx.1)
    apply budget_relative_of_illuminates hA hcover hn
    rwa [hone, pow_one]
  obtain ⟨V, hv, hV⟩ :=
    exists_finset_illuminates_of_illuminationNumber hbody (by omega)
  exact budget_relative_of_illuminates hA hV hn
    (hv.le.trans (hcost (by omega)))

/-- A quotient direction must increase the active slacks that are constant
on the parallel subspace. -/
def BudgetQuotientInward (K : Set E) (W : Submodule ℝ E) (x w : E) : Prop :=
  w ∈ vectorSpan ℝ K ∧
  ∀ p : E →ᵃ[ℝ] ℝ, (∀ z ∈ K, 0 ≤ p z) → p x = 0 →
    (∃ z ∈ K, 0 < p z) → (∀ v ∈ W, p.linear v = 0) → 0 < p.linear w

theorem budget_lift_multiplier (V D : Finset E)
    {P : Set (E →ᵃ[ℝ] ℝ)} (hP : P.Finite) :
    ∃ M : ℝ, ∀ v ∈ V, ∀ w ∈ D, ∀ p ∈ P, 0 < p.linear v →
      0 < M * p.linear v + p.linear w := by
  let S := (V : Set E) ×ˢ ((D : Set E) ×ˢ P)
  have hS : S.Finite := V.finite_toSet.prod (D.finite_toSet.prod hP)
  let f : E × E × (E →ᵃ[ℝ] ℝ) → ℝ :=
    fun a => -(a.2.2.linear a.2.1) / a.2.2.linear a.1
  obtain ⟨M, hM⟩ := (hS.image f).bddAbove
  refine ⟨M + 1, ?_⟩
  intro v hv w hw p hp hpos
  have hle : -p.linear w / p.linear v ≤ M :=
    hM ⟨(v, w, p), ⟨hv, hw, hp⟩, rfl⟩
  have hle' := (div_le_iff₀ hpos).mp hle
  linarith

/-- Lift a finite quotient cover against a relative cover of a face.
The same multiplier works at every point served by the two covers. -/
theorem budget_lift_cover {K A S : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (hAK : A ⊆ K) (hSK : S ⊆ K)
    (V D : Finset E) (hV : BudgetRelative A V)
    (hD : ∀ x ∈ S, ∃ w ∈ D, BudgetQuotientInward K (vectorSpan ℝ A) x w)
    (hmin : ∀ x ∈ S, ∃ u ∈ A, ∀ p : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ p z) → p x = 0 → ∀ z ∈ A, p u ≤ p z) :
    ∃ L : Finset E, L.card ≤ V.card * D.card ∧
      ∀ x ∈ S, ∃ v ∈ L, IlluminatesBy K v x := by
  classical
  obtain ⟨P, hP, hrange, hrep⟩ := budget_finite_tests hK hd
  obtain ⟨M, hM⟩ := budget_lift_multiplier V D hP
  let L := (V ×ˢ D).image (fun a => M • a.1 + a.2)
  have hcard : L.card ≤ V.card * D.card := by
    rw [← Finset.card_product]
    exact Finset.card_image_le
  refine ⟨L, hcard, ?_⟩
  intro x hx
  obtain ⟨u, hu, hmu⟩ := hmin x hx
  obtain ⟨v, hv, hvA, hvu⟩ := hV u hu
  obtain ⟨w, hw, hwK, hwin⟩ := hD x hx
  have hvK := budget_span_subset hAK hvA
  have hspan := (vectorSpan ℝ K).add_mem
    ((vectorSpan ℝ K).smul_mem M hvK) hwK
  refine ⟨M • v + w, Finset.mem_image.mpr
    ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩, ?_⟩
  apply budget_inward_of_tests hP hrange hrep (hSK hx) hspan
  intro p hp hpx
  have hnn : ∀ z ∈ K, 0 ≤ p z := by
    intro z hz
    have hm : p z ∈ p '' K := ⟨z, hz, rfl⟩
    rw [hrange p hp] at hm
    exact hm.1
  have hpositive : ∃ z ∈ K, 0 < p z := by
    have hm : (1 : ℝ) ∈ p '' K := by
      rw [hrange p hp]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨z, hz, he⟩ := hm
    exact ⟨z, hz, by rw [he]; exact zero_lt_one⟩
  have hminimum := hmu p hnn hpx
  rw [map_add, map_smul, smul_eq_mul]
  by_cases hex : ∃ z ∈ A, p u < p z
  · exact hM v hv w hw p hp (budget_positive_slope hvu p hminimum hex)
  · push_neg at hex
    have hconst : ∀ z ∈ A, p z = p u :=
      fun z hz => le_antisymm (hex z hz) (hminimum z hz)
    have hlin := affineMap_linear_eq_zero_of_const_on hconst
    rw [hlin v hvA, mul_zero, zero_add]
    exact hwin p hnn hpx hpositive hlin

/-- At a sparse middle vertex the sole ascending edge selects a common
minimizer on the opposite face for all active slacks. -/
theorem budget_sparse_opposite_minimum {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    {x : E} (hx : x ∈ budgetSparseSet K t) :
    ∃ u ∈ {z ∈ K | t z = 1}, ∀ p : E →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, 0 ≤ p z) → p x = 0 →
      ∀ z ∈ {z ∈ K | t z = 1}, p u ≤ p z := by
  obtain ⟨F, hF⟩ := hx.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  obtain ⟨hxv, f, hfx, hf⟩ := budget_exception_slack hK t hx.1
  obtain ⟨_, ⟨b, hb, htb⟩, hlevels⟩ :=
    budget_height_levels hK h3 t ht hB hxv hx0 hx1
  obtain ⟨c, hc⟩ := (budget_sparse_ends hK h3 t ht hB hx).2
  let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (t x) - t
  have hg : ∀ z, g z = t x - t z := fun _ => rfl
  obtain ⟨u, hu, hgu⟩ :=
    budget_vertex_descent hK hxv f hfx hf g
      (by rw [hg, sub_self]) ⟨b, hb.1, by rw [hg, htb]; linarith⟩
  rw [hg] at hgu
  have htu : t u = 1 := by
    rcases hlevels u hu.2.1 with he | he | he
    · linarith
    · linarith
    · exact he
  have huc := hc u hu htu
  refine ⟨u, ⟨hu.2.1.1, htu⟩, ?_⟩
  intro p hnn hpx
  let r := p u / (1 - t x)
  have hr : 0 ≤ r := div_nonneg (hnn u hu.2.1.1) (sub_nonneg.mpr hx1.le)
  have hre : r * (1 - t x) = p u :=
    div_mul_cancel₀ _ (sub_pos.mpr hx1).ne'
  let l := p.linear - r • t.linear
  have hl : ∀ y, l (y - x) = p y - r * (t y - t x) := by
    intro y
    change p.linear (y - x) - r * t.linear (y - x) = _
    rw [budget_height_difference, budget_height_difference, hpx, sub_zero]
  have htest : ∀ y, IsEdgeNeighbor K x y → 0 ≤ l (y - x) := by
    intro y hy
    rw [hl]
    have hpy := hnn y hy.2.1.1
    rcases hlevels y hy.2.1 with he | he | he
    · have hmul := mul_nonpos_of_nonneg_of_nonpos hr
        (show t y - t x ≤ 0 by linarith)
      linarith
    · rw [he, sub_self, mul_zero, sub_zero]
      exact hpy
    · have hyu := (hc y hy he).trans huc.symm
      rw [hyu, htu, hre, sub_self]
  intro z hz
  have hle := budget_sparse_test hK t hx l htest z hz.1
  rw [hl, hz.2, hre] at hle
  exact sub_nonneg.mp hle

theorem budget_sparse_lift {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (V D : Finset E) (hV : BudgetRelative {z ∈ K | t z = 1} V)
    (hD : ∀ x ∈ budgetSparseSet K t, ∃ w ∈ D,
      BudgetQuotientInward K (vectorSpan ℝ {z ∈ K | t z = 1}) x w) :
    ∃ L : Finset E, L.card ≤ V.card * D.card ∧
      ∀ x ∈ budgetSparseSet K t, ∃ v ∈ L, IlluminatesBy K v x := by
  apply budget_lift_cover hK hd
    (show {z ∈ K | t z = 1} ⊆ K from fun _ h => h.1)
    _ V D hV hD
  · intro x hx
    exact budget_sparse_opposite_minimum hK h3 t ht hB hx
  · intro x hx
    exact (budget_exception_slack hK t hx.1).1.1

theorem budget_plane_relative {A : Set E} (hA : IsPolytope A)
    (hne : A.Nonempty) (hd : affineDim A ≤ 2) :
    ∃ D : Finset E, D.card ≤ 4 ∧ BudgetRelative A D := by
  have hcost : 2 ≤ affineDim A → illuminationNumber A ≤ 2 ^ affineDim A := by
    intro hd'
    have he : affineDim A = 2 := by omega
    by_cases hbox : IsParallelotope A
    · exact (illuminationNumber_of_isParallelotope hbox).le
    · have hle := lemma_2_1 hA he hbox
      rw [he]
      omega
  obtain ⟨D, hD, hrel⟩ := budget_relative_cover hA hne hcost
  have hpow : (2 : ℕ) ^ affineDim A ≤ 2 ^ 2 :=
    Nat.pow_le_pow_right (by decide) hd
  exact ⟨D, hD.trans (hpow.trans (by decide)), hrel⟩

theorem budget_complement_representatives (W : Submodule ℝ E) :
    ∃ (U : Submodule ℝ E) (r : E → E),
      Disjoint U W ∧ ∀ v, r v ∈ U ∧ v - r v ∈ W := by
  classical
  obtain ⟨U, hU⟩ := exists_isCompl W
  have hex : ∀ v : E, ∃ u ∈ U, v - u ∈ W := by
    intro v
    have hm : v ∈ W ⊔ U := by
      rw [hU.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨w, hw, u, hu, he⟩ := Submodule.mem_sup.mp hm
    exact ⟨u, hu, by rw [← he, add_sub_cancel_right]; exact hw⟩
  choose r hr hr' using hex
  exact ⟨U, r, hU.disjoint.symm, fun v => ⟨hr v, hr' v⟩⟩

theorem budget_section_rank {K R : Set E}
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (U : Submodule ℝ E)
    (hdis : Disjoint U (vectorSpan ℝ {z ∈ K | t z = 1}))
    (hRU : vectorSpan ℝ R ≤ U)
    (hRK : vectorSpan ℝ R ≤ vectorSpan ℝ K)
    (htR : ∀ v ∈ vectorSpan ℝ R, t.linear v = 0) :
    affineDim R + affineDim {z ∈ K | t z = 1} < affineDim K := by
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  let L := vectorSpan ℝ R
  have hWK : W ≤ vectorSpan ℝ K :=
    budget_span_subset (show C ⊆ K from fun _ h => h.1)
  have hle : L ⊔ W ≤ vectorSpan ℝ K := sup_le hRK hWK
  have hdis' : Disjoint L W := hdis.mono_left hRU
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L W
  rw [hdis'.eq_bot, finrank_bot, add_zero] at hsum
  have htW : ∀ v ∈ W, t.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on
      (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  have htL : ∀ v ∈ L ⊔ W, t.linear v = 0 := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, htR a ha, htW b hb, add_zero]
  have hlt : Module.finrank ℝ (L ⊔ W : Submodule ℝ E) < affineDim K := by
    by_contra! hn
    have he := Submodule.eq_of_le_of_finrank_le hle hn
    rw [he] at htL
    have h0 : (0 : ℝ) ∈ t '' K := by
      rw [ht]
      exact ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ t '' K := by
      rw [ht]
      exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨a, ha, hta⟩ := h0
    obtain ⟨b, hb, htb⟩ := h1
    have h := htL _ (budget_difference_mem ha hb)
    rw [budget_height_difference, hta, htb] at h
    norm_num at h
  change Module.finrank ℝ L + Module.finrank ℝ W < affineDim K
  rwa [← hsum]

/-- Normalize every projected ray from the opposite face at the common
middle height. Representatives are chosen in a linear complement. -/
theorem budget_polygon_directions {K : Set E} (hK : IsPolytope K)
    (h3 : IsThreeLevel K) (t : E →ᵃ[ℝ] ℝ)
    (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K ≤ affineDim {z ∈ K | t z = 1} + 3)
    (hne : (budgetSparseSet K t).Nonempty) :
    ∃ D : Finset E, D.card ≤ 4 ∧
      ∀ y ∈ budgetSparseSet K t, ∃ w ∈ D,
        BudgetQuotientInward K (vectorSpan ℝ {z ∈ K | t z = 1}) y w := by
  classical
  let C := {z ∈ K | t z = 1}
  let W := vectorSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  obtain ⟨F, hF⟩ := hx.1
  have hx0 := hF.2.2.2.1
  have hx1 := hF.2.2.2.2.1
  have hxv := (budget_exception_slack hK t hx.1).1
  obtain ⟨⟨b, hb, htb⟩, ⟨c, hc, htc⟩, hlevels⟩ :=
    budget_height_levels hK h3 t ht hB hxv hx0 hx1
  have hmid : ∀ y ∈ budgetSparseSet K t, IsVertex K y ∧ t y = t x := by
    intro y hy
    obtain ⟨G, hG⟩ := hy.1
    have hyv := IsExposedFace.isVertex_of_isVertex hG.1.1 hG.2.2.1
    refine ⟨hyv, ?_⟩
    rcases hlevels y hyv with h | h | h
    · exact (hG.2.2.2.1.ne' h).elim
    · exact h
    · exact (hG.2.2.2.2.1.ne h).elim
  have hWK : W ≤ vectorSpan ℝ K :=
    budget_span_subset (show C ⊆ K from fun _ h => h.1)
  have htW : ∀ v ∈ W, t.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on
      (F := C) (φ := t) (c := 1) (fun _ h => h.2)
  obtain ⟨U, r, hdis, hr⟩ := budget_complement_representatives W
  let a : E → ℝ := fun z => (t x - 1) / (t z - 1)
  let A : E → E := fun z => if t z = 1 then x else c + a z • (z - c)
  let N : E → E := fun z => x + r (A z - x)
  have hNA : ∀ z, N z - A z ∈ W := by
    intro z
    have hm := W.neg_mem (hr (A z - x)).2
    have he : N z - A z = -(A z - x - r (A z - x)) := by
      dsimp only [N]
      abel
    rwa [he]
  have hNU : ∀ z, N z - x ∈ U := by
    intro z
    dsimp only [N]
    rw [add_sub_cancel_left]
    exact (hr _).1
  have hAK : ∀ z ∈ K, A z - x ∈ vectorSpan ℝ K := by
    intro z hz
    dsimp only [A]
    split
    · simp
    · have he : c + a z • (z - c) - x = (c - x) + a z • (z - c) := by
        abel
      rw [he]
      exact (vectorSpan ℝ K).add_mem (budget_difference_mem hxv.1 hc.1)
        ((vectorSpan ℝ K).smul_mem _ (budget_difference_mem hc.1 hz))
  have hNK : ∀ z ∈ K, N z - x ∈ vectorSpan ℝ K := by
    intro z hz
    have hm := (vectorSpan ℝ K).add_mem (hWK (hNA z)) (hAK z hz)
    simpa only [sub_add_sub_cancel] using hm
  have htA : ∀ z, t (A z) = t x := by
    intro z
    dsimp only [A]
    split
    · rfl
    · rename_i hn
      rw [budget_affine_step, budget_height_difference, htc]
      have he : a z * (t z - 1) = t x - 1 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
      rw [he]
      ring
  have htN : ∀ z, t (N z) = t x := by
    intro z
    have he := htW _ (hNA z)
    rw [budget_height_difference, htA] at he
    exact sub_eq_zero.mp he
  let J := {z | IsVertex K z}
  have hJ : J.Finite := budget_finite_vertices hK
  let R := convexHull ℝ (N '' J)
  have hR : IsPolytope R := by
    refine ⟨(hJ.image N).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hNR : ∀ z, IsVertex K z → N z ∈ R :=
    fun z hz => subset_convexHull ℝ _ ⟨z, hz, rfl⟩
  have hRV : ∀ z, IsVertex R z → ∃ y, IsVertex K y ∧ N y = z := by
    intro z hz
    exact extremePoints_convexHull_subset hz
  have hRU : vectorSpan ℝ R ≤ U := by
    apply budget_span_of_vertices hR x U
    intro z hz
    obtain ⟨y, _, rfl⟩ := hRV z hz
    exact hNU y
  have hRK : vectorSpan ℝ R ≤ vectorSpan ℝ K := by
    apply budget_span_of_vertices hR x
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hRV z hz
    exact hNK y hy.1
  have htR : ∀ z ∈ R, t z = t x := by
    have he : ∀ z ∈ R, t z ∈ ({t x} : Set ℝ) := by
      apply budget_vertex_range hR t (convex_singleton _)
      intro z hz
      obtain ⟨y, _, rfl⟩ := hRV z hz
      exact htN y
    exact fun z hz => he z hz
  have hrank := budget_section_rank t ht U hdis hRU hRK
    (affineMap_linear_eq_zero_of_const_on htR)
  change affineDim R + affineDim C < affineDim K at hrank
  change affineDim K ≤ affineDim C + 3 at hdim
  obtain ⟨D, hcard, hD⟩ :=
    budget_plane_relative hR ⟨N x, hNR x hxv⟩ (by omega)
  refine ⟨D, hcard, ?_⟩
  intro y hy
  obtain ⟨hyv, hty⟩ := hmid y hy
  obtain ⟨w, hw, hwR, hwy⟩ := hD (N y) (hNR y hyv)
  refine ⟨w, hw, hRK hwR, ?_⟩
  intro p hnn hpy hpos hpW
  have hpNA : ∀ z, p (N z) = p (A z) := by
    intro z
    have he := hpW _ (hNA z)
    rw [budget_height_difference] at he
    exact sub_eq_zero.mp he
  have hAy : A y = y := by
    have hty1 : t y ≠ 1 := by rw [hty]; exact hx1.ne
    have hay : a y = 1 := by
      dsimp only [a]
      rw [hty, div_self (sub_ne_zero.mpr hx1.ne)]
    dsimp only [A]
    rw [if_neg hty1, hay, one_smul, add_sub_cancel]
  have hpNy : p (N y) = 0 := by rw [hpNA, hAy, hpy]
  have hpA : ∀ z, t z ≠ 1 →
      p (A z) = p c + a z * (p z - p c) := by
    intro z hn
    dsimp only [A]
    rw [if_neg hn, budget_affine_step, budget_height_difference]
  have ha0 : ∀ z, t z = 0 → a z = 1 - t x := by
    intro z hz
    dsimp only [a]
    rw [hz]
    ring
  have ham : ∀ z, t z = t x → a z = 1 := by
    intro z hz
    dsimp only [a]
    rw [hz, div_self (sub_ne_zero.mpr hx1.ne)]
  have hpc := hnn c hc.1
  have hpN : ∀ z, IsVertex K z → 0 ≤ p (N z) := by
    intro z hz
    rw [hpNA]
    rcases hlevels z hz with he | he | he
    · rw [hpA z (by linarith), ha0 z he]
      have h1 := mul_nonneg hx0.le hpc
      have h2 := mul_nonneg (sub_nonneg.mpr hx1.le) (hnn z hz.1)
      linarith
    · rw [hpA z (by linarith), ham z he]
      linarith [hnn z hz.1]
    · dsimp only [A]
      rw [if_pos he]
      exact hnn x hxv.1
  have hpR : ∀ z ∈ R, p (N y) ≤ p z := by
    rw [hpNy]
    apply budget_vertex_range hR p (convex_Ici (0 : ℝ))
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hRV z hz
    exact hpN v hv
  have hex : ∃ z ∈ R, p (N y) < p z := by
    rw [hpNy]
    by_cases hcpos : 0 < p c
    · refine ⟨N b, hNR b hb, ?_⟩
      rw [hpNA, hpA b (by linarith), ha0 b htb]
      have h1 := mul_pos hx0 hcpos
      have h2 := mul_nonneg (sub_nonneg.mpr hx1.le) (hnn b hb.1)
      linarith
    · have hpc0 : p c = 0 := le_antisymm (le_of_not_gt hcpos) hpc
      have hexv : ∃ z, IsVertex K z ∧ 0 < p z := by
        by_contra! hn
        have hle : ∀ z ∈ K, p z ∈ Set.Iic (0 : ℝ) :=
          budget_vertex_range hK p (convex_Iic _) hn
        obtain ⟨z, hz, hpz⟩ := hpos
        exact hpz.not_ge (hle z hz)
      obtain ⟨z, hz, hpz⟩ := hexv
      have htz : t z ≠ 1 := by
        intro he
        have hm : z - c ∈ W :=
          budget_difference_mem (F := C) ⟨hc.1, htc⟩ ⟨hz.1, he⟩
        have h := hpW _ hm
        rw [budget_height_difference, hpc0, sub_zero] at h
        exact hpz.ne' h
      have haz : 0 < a z := by
        rcases hlevels z hz with he | he | he
        · rw [ha0 z he]
          exact sub_pos.mpr hx1
        · rw [ham z he]
          exact zero_lt_one
        · exact (htz he).elim
      refine ⟨N z, hNR z hz, ?_⟩
      rw [hpNA, hpA z htz, hpc0, sub_zero, zero_add]
      exact mul_pos haz hpz
  exact budget_positive_slope hwy p hpR hex

theorem budget_polygon_cheap_opposite {K : Set E} (hK : IsPolytope K)
    (hd : 3 ≤ affineDim K) (h3 : IsThreeLevel K)
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {z ∈ K | t z = 0})
    (hdim : affineDim K = affineDim {z ∈ K | t z = 1} + 3)
    (htri : 0 < triangularTwoFaceCount {z ∈ K | t z = 0})
    (hBn : ¬ IsParallelotope {z ∈ K | t z = 0})
    (hne : (budgetSparseSet K t).Nonempty)
    (hcost : 2 ≤ affineDim {z ∈ K | t z = 1} →
      illuminationNumber {z ∈ K | t z = 1} ≤ 2 ^ affineDim {z ∈ K | t z = 1})
    (ih : ∀ A : Set E, IsExposedFace K A → affineDim A < affineDim K →
      2 ≤ affineDim A → ¬ IsParallelotope A → BudgetBound A) :
    BudgetBound K := by
  let B := {z ∈ K | t z = 0}
  let C := {z ∈ K | t z = 1}
  have hBe : IsExposedFace K B := ⟨hB.1, hB.2.1, hB.2.2.2.1⟩
  have hBd : affineDim B + 1 = affineDim K := hB.2.2.2.2
  have hCe : IsExposedFace K C := (budget_opposite_face t ht).1
  have hCp := IsExposedFace.isPolytope hK hCe
  change affineDim K = affineDim C + 3 at hdim
  have hBi := ((budget_nat_iff B).mp
    (ih B hBe (by omega) (by omega) hBn)).2 htri
  have hpB : affineDim B - 2 = affineDim C := by omega
  rw [hpB] at hBi
  have hpK : (2 : ℕ) ^ (affineDim K - 2) = 2 ^ affineDim C * 2 := by
    have he : affineDim K - 2 = affineDim C + 1 := by omega
    rw [he, pow_succ]
  obtain ⟨V, hv, hV⟩ := budget_relative_cover hCp hCe.2.1 hcost
  obtain ⟨D, hdD, hD⟩ :=
    budget_polygon_directions hK h3 t ht hB hdim.le hne
  obtain ⟨L, hl, hL⟩ :=
    budget_sparse_lift hK (by omega) h3 t ht hB V D hV hD
  have hl' : L.card ≤ 2 ^ affineDim C * 4 :=
    hl.trans (Nat.mul_le_mul hv hdD)
  obtain ⟨W, hw, hW⟩ := budget_general_face_cover hK (by omega) hCe
    (budget_end_frontiers hK t ht).2 (by omega) ih
  have hi := budget_transfer_cost hK hd h3 t ht hB W
    (fun z hz he => hW z hz ⟨hz.1, he⟩)
  have hi' := budget_transfer_with_sparse_cover hK hd h3 t ht hB W L
    (fun z hz he => hW z hz ⟨hz.1, he⟩) hL
  have hcount := budget_external_count hK t ht hB
  have hs := budget_sparse_count hK t
  change illuminationNumber K ≤ illuminationNumber B + W.card +
    (budgetExceptions K t).ncard at hi
  change illuminationNumber K + (budgetSparseSet K t).ncard ≤
    illuminationNumber B + W.card + (budgetExceptions K t).ncard + L.card at hi'
  change triangularTwoFaceCount B + triangularTwoFaceCount C +
    (budgetExternal K t).ncard ≤ triangularTwoFaceCount K at hcount
  have hstrict : 2 * illuminationNumber K <
      6 * 2 ^ (affineDim K - 2) + triangularTwoFaceCount K := by omega
  exact (budget_nat_iff K).mpr ⟨hstrict.le, fun _ => hstrict⟩


end ThreeLevelBudget

end FewLevelIllumination
