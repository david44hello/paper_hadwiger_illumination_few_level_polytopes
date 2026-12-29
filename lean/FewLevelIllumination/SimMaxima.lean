-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.OrthantBases
public import Mathlib

/-!
# Section 3.2: Parabola Lifting and Sharp Restricted Simultaneous Illumination Maxima

Intermediate lifting lemma and complete compared theorem proof:
- Intermediate lemma `lemma_3_2` (`\label{lem:lift}`): For every `d ≥ 2`, there exist `3 · 2^{d-2}` pairwise
  antipodal points in their full-dimensional convex hull in `ℝ^d`, all projecting onto distinct
  points of the parabola `(t, t^2)`,
- Complete theorem `theorem_1_11_proof` (`\label{thm:maxima}`): Sharp restricted simultaneous illumination maxima
  `max I(P_1, ..., P_m) = ∑ N_i` and `max I(Q, P_1, ..., P_m) = 2^d + ∑ N_i - (d + 1)` for
  `d ≥ 3`, `m ≥ 1`, and `d + 1 ≤ N_i ≤ 3 · 2^{d-2}`.
-/

@[expose] public section

namespace FewLevelIllumination

open Filter Topology

noncomputable section

private abbrev Ambient (d : ℕ) := Fin d → ℝ

private abbrev Word (n : ℕ) := Fin n → Bool

private def coord {d : ℕ} (j : Fin d) : Ambient d →ₗ[ℝ] ℝ :=
  LinearMap.proj j

private theorem coord_apply {d : ℕ} (j : Fin d) (x : Ambient d) :
    coord j x = x j := rfl

private theorem positive_parameter {P : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), P r) :
    ∃ r : ℝ, 0 < r ∧ P r := by
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r :=
    h.filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and h').exists

private theorem strict_near_zero {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), f r < g r :=
  (isOpen_lt hf hg).mem_nhds h

private theorem hull_bounds {d : ℕ} {S : Set (Ambient d)}
    (ℓ : Ambient d →ₗ[ℝ] ℝ) {a b : ℝ}
    (h : ∀ x ∈ S, a ≤ ℓ x ∧ ℓ x ≤ b) :
    ∀ x ∈ convexHull ℝ S, a ≤ ℓ x ∧ ℓ x ≤ b := by
  have hc : Convex ℝ {x : Ambient d | a ≤ ℓ x ∧ ℓ x ≤ b} := by
    intro x hx y hy u v hu hv huv
    change a ≤ ℓ x ∧ ℓ x ≤ b at hx
    change a ≤ ℓ y ∧ ℓ y ≤ b at hy
    change a ≤ ℓ (u • x + v • y) ∧ ℓ (u • x + v • y) ≤ b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    constructor
    · calc
        a = u * a + v * a := by rw [← add_mul, huv, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 hu)
          (mul_le_mul_of_nonneg_left hy.1 hv)
    · calc
        _ ≤ u * b + v * b := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
          (mul_le_mul_of_nonneg_left hy.2 hv)
        _ = b := by rw [← add_mul, huv, one_mul]
  exact fun _ hx => convexHull_min (fun x hx => h x hx) hc hx

private theorem antipodal_of_bounds {d : ℕ} {S : Set (Ambient d)}
    {x y : Ambient d} (hx : x ∈ S) (hy : y ∈ S)
    (ℓ : Ambient d →ₗ[ℝ] ℝ)
    (hb : ∀ z ∈ S, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y) (hlt : ℓ x < ℓ y) :
    AreAntipodal (convexHull ℝ S) x y :=
  ⟨subset_convexHull ℝ S hx, subset_convexHull ℝ S hy,
    ℓ, hull_bounds ℓ hb, hlt⟩

private theorem antipodal_symm_aux {d : ℕ} {K : Set (Ambient d)}
    {x y : Ambient d} (h : AreAntipodal K x y) :
    AreAntipodal K y x := by
  obtain ⟨hx, hy, ℓ, hb, hlt⟩ := h
  refine ⟨hy, hx, -ℓ, ?_, ?_⟩
  · intro z hz
    change -ℓ y ≤ -ℓ z ∧ -ℓ z ≤ -ℓ x
    exact ⟨neg_le_neg (hb z hz).2, neg_le_neg (hb z hz).1⟩
  · change -ℓ y < -ℓ x
    exact neg_lt_neg hlt

private theorem antipodal_restrict {d : ℕ} {S T : Set (Ambient d)}
    (hTS : T ⊆ S) {x y : Ambient d} (hx : x ∈ T) (hy : y ∈ T)
    (h : AreAntipodal (convexHull ℝ S) x y) :
    AreAntipodal (convexHull ℝ T) x y := by
  obtain ⟨_, _, ℓ, hb, hlt⟩ := h
  exact ⟨subset_convexHull ℝ T hx, subset_convexHull ℝ T hy,
    ℓ, fun z hz => hb z (convexHull_mono hTS hz), hlt⟩

section Lift

private def bit (b : Bool) : ℝ := if b then 1 else 0

private def tailWord {n : ℕ} (v : Word (n + 1)) : Word n :=
  fun j => v j.succ

private def DigitRealization {n : ℕ} (r : Word n → ℝ)
    (H : Word n → Word n → ℝ) : Prop :=
  ∀ (d : ℕ) (B : Fin n → Ambient d →ₗ[ℝ] ℝ),
    ∃ (R : Ambient d →ₗ[ℝ] ℝ) (L : Word n → Ambient d →ₗ[ℝ] ℝ),
      (∀ (v : Word n) (x : Ambient d),
        (∀ j, B j x = bit (v j)) → R x = r v) ∧
      (∀ (v w : Word n) (x y : Ambient d),
        (∀ j, B j x = bit (v j)) → (∀ j, B j y = bit (w j)) →
          L v y - L v x = H v w)

private theorem digit_estimate (n : ℕ) :
    ∃ (r : Word n → ℝ) (H : Word n → Word n → ℝ),
      Function.Injective r ∧
      (∀ v, H v v = 0) ∧
      (∀ v w, v ≠ w →
        (r w - r v) ^ 2 < 2 * H v w ∧ H v w < 2 * (r w - r v) ^ 2) ∧
      DigitRealization r H := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun _ => rfl, ?_, ?_⟩
    · intro v w _
      funext j
      exact Fin.elim0 j
    · intro v w h
      exact (h (by funext j; exact Fin.elim0 j)).elim
    · intro d B
      exact ⟨0, fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨r, H, hr, hdiag, hest, hreal⟩ := ih
    let R : ℝ → Word (n + 1) → ℝ :=
      fun e v => bit (v 0) + e * r (tailWord v)
    let D : ℝ → Word (n + 1) → Word (n + 1) → ℝ :=
      fun e v w => (bit (w 0) - bit (v 0)) ^ 2 +
        e ^ 2 * H (tailWord v) (tailWord w)
    have hsmall : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ v w : Word (n + 1),
        v 0 ≠ w 0 →
          (R e w - R e v) ^ 2 < 2 * D e v w ∧
          D e v w < 2 * (R e w - R e v) ^ 2 := by
      refine Filter.eventually_all.mpr fun v =>
        Filter.eventually_all.mpr fun w => ?_
      by_cases h : v 0 = w 0
      · exact Eventually.of_forall fun _ hne => (hne h).elim
      have hb : (bit (w 0) - bit (v 0)) ^ 2 = 1 := by
        cases hv : v 0 <;> cases hw : w 0 <;>
          norm_num [hv, hw] at h <;> norm_num [bit, hv, hw]
      have ha : ∀ᶠ e in 𝓝 (0 : ℝ), (R e w - R e v) ^ 2 < 2 * D e v w := by
        apply strict_near_zero (by unfold R; fun_prop) (by unfold D; fun_prop)
        norm_num [R, D, hb]
      have hc : ∀ᶠ e in 𝓝 (0 : ℝ), D e v w < 2 * (R e w - R e v) ^ 2 := by
        apply strict_near_zero (by unfold D; fun_prop) (by unfold R; fun_prop)
        norm_num [R, D, hb]
      filter_upwards [ha, hc] with e he he' _
      exact ⟨he, he'⟩
    obtain ⟨e, he, heall⟩ := positive_parameter hsmall
    have hall : ∀ v w : Word (n + 1), v ≠ w →
        (R e w - R e v) ^ 2 < 2 * D e v w ∧
        D e v w < 2 * (R e w - R e v) ^ 2 := by
      intro v w hne
      by_cases h : v 0 = w 0
      · have ht : tailWord v ≠ tailWord w := by
          intro ht
          apply hne
          funext j
          refine Fin.cases h (fun i => ?_) j
          exact congrFun ht i
        obtain ⟨h₁, h₂⟩ := hest _ _ ht
        have he2 : 0 < e ^ 2 := sq_pos_of_pos he
        have h₁' := mul_lt_mul_of_pos_left h₁ he2
        have h₂' := mul_lt_mul_of_pos_left h₂ he2
        simp only [R, D, h]
        constructor <;> nlinarith
      · exact heall v w h
    refine ⟨R e, D e, ?_, ?_, hall, ?_⟩
    · intro v w hvw
      by_contra hne
      obtain ⟨h₁, h₂⟩ := hall v w hne
      rw [hvw] at h₁ h₂
      nlinarith
    · intro v
      simp [D, hdiag]
    · intro d B
      obtain ⟨R₀, L₀, hR₀, hL₀⟩ := hreal d (fun j => B j.succ)
      let L : Word (n + 1) → Ambient d →ₗ[ℝ] ℝ :=
        fun v => (1 - 2 * bit (v 0)) • B 0 + (e ^ 2) • L₀ (tailWord v)
      refine ⟨B 0 + e • R₀, L, ?_, ?_⟩
      · intro v x hx
        have htail : R₀ x = r (tailWord v) :=
          hR₀ _ _ (fun j => hx j.succ)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hx, htail, R]
      · intro v w x y hx hy
        have htail := hL₀ (tailWord v) (tailWord w) x y
          (fun j => hx j.succ) (fun j => hy j.succ)
        simp only [L, D, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hx, hy]
        rw [← htail]
        cases hv : v 0 <;> cases hw : w 0 <;> norm_num [bit] <;> ring

private def offset : Fin 3 → ℝ := ![0, -1, 1]

private def speed : Fin 3 → ℝ := ![5, 1, 1 / 2]

private def parameter {n : ℕ} (r : Word n → ℝ) (e : ℝ)
    (k : Fin 3) (v : Word n) : ℝ :=
  offset k + speed k * (e * r v)

private def liftPoint {n : ℕ} (v : Word n) (t : ℝ) : Ambient (n + 2) :=
  fun j =>
    if h : j.val < n then bit (v ⟨j.val, h⟩)
    else if j.val = n then t else t ^ 2

private def firstCoord (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

private def secondCoord (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

private theorem liftPoint_first {n : ℕ} (v : Word n) (t : ℝ) :
    liftPoint v t (firstCoord n) = t := by
  simp [liftPoint, firstCoord]

private theorem liftPoint_second {n : ℕ} (v : Word n) (t : ℝ) :
    liftPoint v t (secondCoord n) = t ^ 2 := by
  simp [liftPoint, secondCoord]

private theorem liftPoint_bit {n : ℕ} (v : Word n) (t : ℝ) (j : Fin n) :
    liftPoint v t ⟨j.val, by omega⟩ = bit (v j) := by
  simp [liftPoint, j.isLt]

private def liftFamily {n : ℕ} (r : Word n → ℝ) (e : ℝ)
    (a : Fin 3 × Word n) : Ambient (n + 2) :=
  liftPoint a.2 (parameter r e a.1 a.2)

private def liftSet {n : ℕ} (r : Word n → ℝ) (e : ℝ) :
    Finset (Ambient (n + 2)) := by
  classical
  exact Finset.univ.image (liftFamily r e)

private theorem lift_mem {n : ℕ} (r : Word n → ℝ) (e : ℝ)
    (k : Fin 3) (v : Word n) :
    liftPoint v (parameter r e k v) ∈ liftSet r e := by
  classical
  exact Finset.mem_image.mpr ⟨(k, v), Finset.mem_univ _, rfl⟩

private theorem lift_cases {n : ℕ} {r : Word n → ℝ} {e : ℝ}
    {x : Ambient (n + 2)} (hx : x ∈ liftSet r e) :
    ∃ k v, x = liftPoint v (parameter r e k v) := by
  classical
  unfold liftSet at hx
  obtain ⟨⟨k, v⟩, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨k, v, rfl⟩

private theorem parameter_injective_near_zero {n : ℕ}
    (r : Word n → ℝ) (hr : Function.Injective r) :
    ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e →
      Function.Injective (fun a : Fin 3 × Word n => parameter r e a.1 a.2) := by
  have hsep : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ a b : Fin 3 × Word n,
      a.1 ≠ b.1 → parameter r e a.1 a.2 ≠ parameter r e b.1 b.2 := by
    refine Filter.eventually_all.mpr fun a =>
      Filter.eventually_all.mpr fun b => ?_
    by_cases h : a.1 = b.1
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    have h0 : parameter r 0 a.1 a.2 ≠ parameter r 0 b.1 b.2 := by
      simp only [parameter, zero_mul, mul_zero, add_zero]
      have hinj : Function.Injective offset := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> norm_num [offset] at hij <;> rfl
      exact fun heq => h (hinj heq)
    rcases lt_or_gt_of_ne h0 with hlt | hlt
    · have h' : ∀ᶠ e in 𝓝 (0 : ℝ),
          parameter r e a.1 a.2 < parameter r e b.1 b.2 :=
        strict_near_zero (by unfold parameter; fun_prop)
          (by unfold parameter; fun_prop) hlt
      exact h'.mono fun _ he _ => he.ne
    · have h' : ∀ᶠ e in 𝓝 (0 : ℝ),
          parameter r e b.1 b.2 < parameter r e a.1 a.2 :=
        strict_near_zero (by unfold parameter; fun_prop)
          (by unfold parameter; fun_prop) hlt
      exact h'.mono fun _ he _ => he.ne'
  filter_upwards [hsep] with e hs he
  rintro ⟨i, v⟩ ⟨j, w⟩ hij
  change parameter r e i v = parameter r e j w at hij
  have h : i = j := by
    by_contra hne
    exact hs (i, v) (j, w) hne hij
  subst j
  have hspeed : speed i ≠ 0 := by
    fin_cases i <;> norm_num [speed]
  have hrv : r v = r w := by
    unfold parameter at hij
    exact mul_left_cancel₀ he.ne'
      (mul_left_cancel₀ hspeed (add_left_cancel hij))
  rw [hr hrv]

private theorem different_word_antipodal {n : ℕ} (r : Word n → ℝ) (e : ℝ)
    (i j : Fin 3) (v w : Word n) (hne : v ≠ w) :
    AreAntipodal (convexHull ℝ (liftSet r e : Set (Ambient (n + 2))))
      (liftPoint v (parameter r e i v)) (liftPoint w (parameter r e j w)) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  let p : Fin (n + 2) := ⟨k.val, by omega⟩
  have hb : ∀ z ∈ (liftSet r e : Set (Ambient (n + 2))),
      0 ≤ coord p z ∧ coord p z ≤ 1 := by
    intro z hz
    obtain ⟨a, u, rfl⟩ := lift_cases hz
    rw [coord_apply, show p = (⟨k.val, by omega⟩ : Fin (n + 2)) from rfl,
      liftPoint_bit]
    cases hu : u k <;> norm_num [bit]
  have hv : coord p (liftPoint v (parameter r e i v)) = bit (v k) :=
    liftPoint_bit v _ k
  have hw : coord p (liftPoint w (parameter r e j w)) = bit (w k) :=
    liftPoint_bit w _ k
  cases hvk : v k <;> cases hwk : w k
  · exact (hk (hvk.trans hwk.symm)).elim
  · apply antipodal_of_bounds (lift_mem r e i v) (lift_mem r e j w) (coord p)
    · simpa [hv, hw, hvk, hwk, bit] using hb
    · norm_num [hv, hw, hvk, hwk, bit]
  · apply antipodal_symm_aux
    apply antipodal_of_bounds (lift_mem r e j w) (lift_mem r e i v) (coord p)
    · simpa [hv, hw, hvk, hwk, bit] using hb
    · norm_num [hv, hw, hvk, hwk, bit]
  · exact (hk (hvk.trans hwk.symm)).elim

private def RowData (i j : Fin 3) (q L : ℝ) : Prop :=
  speed i * (2 * offset i - q) = speed j * (2 * offset j - q) ∧
  0 < L ∧
  2 * speed i ^ 2 ≤ L ∧
  2 * L ≤ speed j ^ 2 ∧
  (∀ k, k ≠ i →
    offset k ^ 2 - q * offset k < offset i ^ 2 - q * offset i) ∧
  (∀ k, k ≠ j →
    offset j ^ 2 - q * offset j < offset k ^ 2 - q * offset k)

private theorem row_data {i j : Fin 3} (h : j < i) :
    ∃ q L : ℝ, RowData i j q L := by
  fin_cases i <;> fin_cases j <;> norm_num at h
  · refine ⟨1 / 2, 2, ?_⟩
    norm_num [RowData, speed, offset, Fin.forall_fin_succ]
  · refine ⟨-2 / 9, 1, ?_⟩
    norm_num [RowData, speed, offset, Fin.forall_fin_succ]
  · refine ⟨-6, 1 / 2, ?_⟩
    norm_num [RowData, speed, offset, Fin.forall_fin_succ]

private theorem quadratic_increment (a b q D u v : ℝ)
    (h : D = b * (2 * (a + b * u) - q)) :
    (a + b * v) ^ 2 - q * (a + b * v) - D * v -
      ((a + b * u) ^ 2 - q * (a + b * u) - D * u) =
      b ^ 2 * (v - u) ^ 2 := by
  rw [h]
  ring

set_option maxHeartbeats 1200000 in
private theorem same_word_row {n : ℕ}
    (r : Word n → ℝ) (H : Word n → Word n → ℝ)
    (hdiag : ∀ v, H v v = 0)
    (hest : ∀ v w, v ≠ w →
      (r w - r v) ^ 2 < 2 * H v w ∧ H v w < 2 * (r w - r v) ^ 2)
    (hreal : DigitRealization r H)
    (v : Word n) (i j : Fin 3) (hji : j < i) :
    ∀ᶠ e in 𝓝 (0 : ℝ),
      AreAntipodal (convexHull ℝ (liftSet r e : Set (Ambient (n + 2))))
        (liftPoint v (parameter r e j v)) (liftPoint v (parameter r e i v)) := by
  obtain ⟨q₀, L, heq, hL, hi, hj, hmax, hmin⟩ := row_data hji
  let B : Fin n → Ambient (n + 2) →ₗ[ℝ] ℝ :=
    fun k => coord ⟨k.val, by omega⟩
  obtain ⟨R, F, hR, hF⟩ := hreal (n + 2) B
  let q : ℝ → ℝ := fun e => q₀ + 2 * (speed i + speed j) * (e * r v)
  let D : ℝ → ℝ := fun e => speed i * (2 * parameter r e i v - q e)
  let G : ℝ → Fin 3 → Word n → ℝ :=
    fun e k w => parameter r e k w ^ 2 - q e * parameter r e k w -
      D e * (e * r w) - L * e ^ 2 * H v w
  have hDj (e : ℝ) : D e = speed j * (2 * parameter r e j v - q e) := by
    unfold D q parameter
    linear_combination heq
  have hdiff (e : ℝ) (k : Fin 3) (w : Word n)
      (hk : D e = speed k * (2 * parameter r e k v - q e)) :
      G e k w - G e k v =
        e ^ 2 * (speed k ^ 2 * (r w - r v) ^ 2 - L * H v w) := by
    have hinc := quadratic_increment (offset k) (speed k) (q e) (D e)
      (e * r v) (e * r w) hk
    simp only [G, parameter, hdiag]
    linear_combination hinc
  have hupper (e : ℝ) (w : Word n) : G e i w ≤ G e i v := by
    by_cases hw : v = w
    · subst w
      exact le_rfl
    have h₁ := (hest v w hw).1
    have hH : 0 ≤ H v w := by nlinarith [sq_nonneg (r w - r v)]
    have ha := mul_le_mul_of_nonneg_left h₁.le (sq_nonneg (speed i))
    have hb := mul_le_mul_of_nonneg_right hi hH
    have hc : speed i ^ 2 * (r w - r v) ^ 2 - L * H v w ≤ 0 := by
      nlinarith only [ha, hb]
    have hd := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg e) hc
    rw [← hdiff e i w rfl] at hd
    exact sub_nonpos.mp hd
  have hlower (e : ℝ) (w : Word n) : G e j v ≤ G e j w := by
    by_cases hw : v = w
    · subst w
      exact le_rfl
    have h₂ := (hest v w hw).2
    have ha := mul_le_mul_of_nonneg_left h₂.le hL.le
    have hb := mul_le_mul_of_nonneg_right hj (sq_nonneg (r w - r v))
    have hc : 0 ≤ speed j ^ 2 * (r w - r v) ^ 2 - L * H v w := by
      nlinarith only [ha, hb]
    have hd := mul_nonneg (sq_nonneg e) hc
    rw [← hdiff e j w (hDj e)] at hd
    exact sub_nonneg.mp hd
  have hcont (k : Fin 3) (w : Word n) : Continuous (fun e => G e k w) := by
    unfold G D q parameter
    fun_prop
  have hzero (k : Fin 3) (w : Word n) :
      G 0 k w = offset k ^ 2 - q₀ * offset k := by
    simp [G, q, parameter]
  have hcross : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ k w,
      G e j v ≤ G e k w ∧ G e k w ≤ G e i v := by
    refine Filter.eventually_all.mpr fun k =>
      Filter.eventually_all.mpr fun w => ?_
    have hlo : ∀ᶠ e in 𝓝 (0 : ℝ), G e j v ≤ G e k w := by
      by_cases hk : k = j
      · subst k
        exact Eventually.of_forall fun e => hlower e w
      · have hlt : G 0 j v < G 0 k w := by
          rw [hzero, hzero]
          exact hmin k hk
        exact (strict_near_zero (hcont j v) (hcont k w) hlt).mono
          fun _ h => h.le
    have hhi : ∀ᶠ e in 𝓝 (0 : ℝ), G e k w ≤ G e i v := by
      by_cases hk : k = i
      · subst k
        exact Eventually.of_forall fun e => hupper e w
      · have hlt : G 0 k w < G 0 i v := by
          rw [hzero, hzero]
          exact hmax k hk
        exact (strict_near_zero (hcont k w) (hcont i v) hlt).mono
          fun _ h => h.le
    exact hlo.and hhi
  have hstrict : ∀ᶠ e in 𝓝 (0 : ℝ), G e j v < G e i v := by
    apply strict_near_zero (hcont j v) (hcont i v)
    rw [hzero, hzero]
    exact hmax j hji.ne
  filter_upwards [hcross, hstrict] with e he hlt
  let ℓ : Ambient (n + 2) →ₗ[ℝ] ℝ :=
    coord (secondCoord n) - q e • coord (firstCoord n) -
      (D e * e) • R - (L * e ^ 2) • F v
  let C : ℝ := L * e ^ 2 * F v (liftPoint v (parameter r e i v))
  have hbits (w : Word n) (t : ℝ) (k : Fin n) :
      B k (liftPoint w t) = bit (w k) := liftPoint_bit w t k
  have heval (k : Fin 3) (w : Word n) :
      ℓ (liftPoint w (parameter r e k w)) = G e k w - C := by
    have h₁ := hR w (liftPoint w (parameter r e k w)) (hbits w _)
    have h₂ := hF v w (liftPoint v (parameter r e i v))
      (liftPoint w (parameter r e k w)) (hbits v _) (hbits w _)
    simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      coord_apply, liftPoint_first, liftPoint_second, h₁, G, C]
    rw [← h₂]
    ring
  apply antipodal_of_bounds (lift_mem r e j v) (lift_mem r e i v) ℓ
  · intro z hz
    obtain ⟨k, w, rfl⟩ := lift_cases hz
    rw [heval, heval, heval]
    exact ⟨sub_le_sub_right (he k w).1 C, sub_le_sub_right (he k w).2 C⟩
  · rw [heval, heval]
    exact sub_lt_sub_right hlt C

private theorem same_word_near_zero {n : ℕ}
    (r : Word n → ℝ) (H : Word n → Word n → ℝ)
    (hdiag : ∀ v, H v v = 0)
    (hest : ∀ v w, v ≠ w →
      (r w - r v) ^ 2 < 2 * H v w ∧ H v w < 2 * (r w - r v) ^ 2)
    (hreal : DigitRealization r H) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ (v : Word n) (i j : Fin 3), i ≠ j →
      AreAntipodal (convexHull ℝ (liftSet r e : Set (Ambient (n + 2))))
        (liftPoint v (parameter r e i v)) (liftPoint v (parameter r e j v)) := by
  refine Filter.eventually_all.mpr fun v =>
    Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => ?_
  rcases lt_trichotomy i j with h | h | h
  · exact (same_word_row r H hdiag hest hreal v j i h).mono
      fun _ he _ => he
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  · exact (same_word_row r H hdiag hest hreal v i j h).mono
      fun _ he _ => antipodal_symm_aux he

private theorem lift_full_dimension {n : ℕ}
    (r : Word n → ℝ) (e : ℝ)
    (hinj : Function.Injective
      (fun a : Fin 3 × Word n => parameter r e a.1 a.2)) :
    affineDim (convexHull ℝ (liftSet r e : Set (Ambient (n + 2)))) = n + 2 := by
  let K := convexHull ℝ (liftSet r e : Set (Ambient (n + 2)))
  let W := vectorSpan ℝ K
  let u : Word n := fun _ => false
  let a := parameter r e 0 u
  let b := parameter r e 1 u
  let c := parameter r e 2 u
  have hab : a ≠ b := by
    intro h
    have h' := hinj (a₁ := (0, u)) (a₂ := (1, u)) h
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h')
  have hac : a ≠ c := by
    intro h
    have h' := hinj (a₁ := (0, u)) (a₂ := (2, u)) h
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h')
  have hbc : b ≠ c := by
    intro h
    have h' := hinj (a₁ := (1, u)) (a₂ := (2, u)) h
    exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h')
  have hp (k : Fin 3) (v : Word n) :
      liftPoint v (parameter r e k v) ∈ affineSpan ℝ K :=
    subset_affineSpan ℝ K (subset_convexHull ℝ _ (lift_mem r e k v))
  have hvb : liftPoint u b - liftPoint u a ∈ W :=
    sub_mem_vectorSpan_of_mem_affineSpan (hp 1 u) (hp 0 u)
  have hvc : liftPoint u c - liftPoint u a ∈ W :=
    sub_mem_vectorSpan_of_mem_affineSpan (hp 2 u) (hp 0 u)
  let vertical : ℝ → ℝ → Ambient (n + 2) :=
    fun s t j => if j.val < n then 0 else if j.val = n then s else t
  have hline (z : ℝ) (hz : z ≠ a)
      (hmem : liftPoint u z - liftPoint u a ∈ W) :
      vertical 1 (z + a) ∈ W := by
    have h := W.smul_mem (z - a)⁻¹ hmem
    have heq : (z - a)⁻¹ • (liftPoint u z - liftPoint u a) =
        vertical 1 (z + a) := by
      funext j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, liftPoint, vertical]
      split_ifs <;> try ring
      all_goals
        field_simp [sub_ne_zero.mpr hz]
        <;> ring
    rw [heq] at h
    exact h
  have hb' := hline b hab.symm hvb
  have hc' := hline c hac.symm hvc
  have h01 : vertical 0 1 ∈ W := by
    have h := W.smul_mem (b - c)⁻¹ (W.sub_mem hb' hc')
    have heq : (b - c)⁻¹ • (vertical 1 (b + a) - vertical 1 (c + a)) =
        vertical 0 1 := by
      funext j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vertical]
      split_ifs <;> try ring
      all_goals
        field_simp [sub_ne_zero.mpr hbc]
        <;> ring
    rw [heq] at h
    exact h
  have hvert (s t : ℝ) : vertical s t ∈ W := by
    have h := W.add_mem (W.smul_mem s hb') (W.smul_mem (t - s * (b + a)) h01)
    have heq : s • vertical 1 (b + a) + (t - s * (b + a)) • vertical 0 1 =
        vertical s t := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vertical]
      split_ifs <;> ring
    rw [heq] at h
    exact h
  have hbits (v : Word n) : liftPoint v 0 ∈ W := by
    let z := parameter r e 0 v
    have hdiff : liftPoint v z - liftPoint u a ∈ W :=
      sub_mem_vectorSpan_of_mem_affineSpan (hp 0 v) (hp 0 u)
    have h := W.sub_mem hdiff (hvert (z - a) (z ^ 2 - a ^ 2))
    have heq : liftPoint v z - liftPoint u a - vertical (z - a) (z ^ 2 - a ^ 2) =
        liftPoint v 0 := by
      funext j
      by_cases hj : j.val < n
      · simp [Pi.sub_apply, liftPoint, vertical, u, bit, hj]
      · by_cases hj' : j.val = n <;>
          simp [Pi.sub_apply, liftPoint, vertical, hj, hj']
    rw [heq] at h
    exact h
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    let v : Fin n → Word n := fun i j => decide (i = j)
    let y : Ambient (n + 2) :=
      ∑ i : Fin n, x ⟨i.val, by omega⟩ • liftPoint (v i) 0
    have hy : y ∈ W := by
      apply Submodule.sum_mem
      intro i _
      exact W.smul_mem _ (hbits (v i))
    have hxy : x = y + vertical (x (firstCoord n)) (x (secondCoord n)) := by
      funext j
      by_cases hj : j.val < n
      · let k : Fin n := ⟨j.val, hj⟩
        have hj' : (⟨k.val, by omega⟩ : Fin (n + 2)) = j := Fin.ext rfl
        simp only [y, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, vertical, if_pos hj, add_zero]
        rw [Finset.sum_eq_single k]
        · rw [hj', show liftPoint (v k) 0 j = 1 from by
            rw [← hj', liftPoint_bit]
            simp [v, bit]]
          ring
        · intro i _ hik
          have hb : liftPoint (v i) 0 j = 0 := by
            rw [← hj', liftPoint_bit]
            simp [v, bit, hik]
          rw [hb, mul_zero]
        · simp
      · have hyj : y j = 0 := by
          simp [y, Finset.sum_apply, liftPoint, hj]
        rw [Pi.add_apply, hyj, zero_add]
        by_cases hjn : j.val = n
        · have he : j = firstCoord n := Fin.ext hjn
          simp [vertical, hj, hjn, he, firstCoord]
        · have he : j = secondCoord n := Fin.ext (by
            change j.val = n + 1
            omega)
          simp [vertical, hj, hjn, he, secondCoord]
    rw [hxy]
    exact W.add_mem hy (hvert _ _)
  change Module.finrank ℝ W = n + 2
  rw [htop]
  simp [Ambient]

private theorem lift_exists (n : ℕ) :
    ∃ (S : Finset (Ambient (n + 2))) (t : Ambient (n + 2) → ℝ),
      S.card = 3 * 2 ^ n ∧
      affineDim (convexHull ℝ (S : Set (Ambient (n + 2)))) = n + 2 ∧
      Set.InjOn t (S : Set (Ambient (n + 2))) ∧
      (∀ x ∈ S, x (firstCoord n) = t x ∧ x (secondCoord n) = (t x) ^ 2) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        AreAntipodal (convexHull ℝ (S : Set (Ambient (n + 2)))) x y) := by
  classical
  obtain ⟨r, H, hr, hdiag, hest, hreal⟩ := digit_estimate n
  obtain ⟨e, he, hinj', hsame⟩ := positive_parameter
    ((parameter_injective_near_zero r hr).and
      (same_word_near_zero r H hdiag hest hreal))
  have hinj := hinj' he
  have hfamily : Function.Injective (liftFamily r e) := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    apply hinj
    have h' := congrFun h (firstCoord n)
    simpa [liftFamily, liftPoint_first] using h'
  refine ⟨liftSet r e, fun x => x (firstCoord n), ?_,
    lift_full_dimension r e hinj, ?_, ?_, ?_⟩
  · unfold liftSet
    rw [Finset.card_image_of_injective _ hfamily, Finset.card_univ]
    simp [Word, Fintype.card_fun]
  · intro x hx y hy hxy
    obtain ⟨i, v, rfl⟩ := lift_cases hx
    obtain ⟨j, w, rfl⟩ := lift_cases hy
    simp only [liftPoint_first] at hxy
    have hpair : (i, v) = (j, w) := hinj hxy
    exact congrArg (liftFamily r e) hpair
  · intro x hx
    obtain ⟨i, v, rfl⟩ := lift_cases hx
    simp [liftPoint_first, liftPoint_second]
  · intro x hx y hy hne
    obtain ⟨i, v, rfl⟩ := lift_cases hx
    obtain ⟨j, w, rfl⟩ := lift_cases hy
    by_cases hvw : v = w
    · subst w
      exact hsame v i j (fun h => hne (by rw [h]))
    · exact different_word_antipodal r e i j v w hvw

end Lift

/-- **Lemma 3.2 (`\label{lem:lift}`):** `3 · 2^{d-2}` pairwise antipodal points in their
full-dimensional convex hull in `ℝ^d` (`d ≥ 2`), projecting onto distinct points of `(t, t^2)`. -/
theorem lemma_3_2 {d : ℕ} (hd : 2 ≤ d) :
    ∃ (S : Finset (Fin d → ℝ)) (t : (Fin d → ℝ) → ℝ),
      S.card = 3 * 2 ^ (d - 2) ∧
      affineDim (convexHull ℝ (S : Set (Fin d → ℝ))) = d ∧
      Set.InjOn t (S : Set (Fin d → ℝ)) ∧
      (∀ x ∈ S, x ⟨d - 2, by omega⟩ = t x ∧ x ⟨d - 1, by omega⟩ = (t x) ^ 2) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → AreAntipodal (convexHull ℝ (S : Set (Fin d → ℝ))) x y) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  simpa [firstCoord, secondCoord, Ambient] using lift_exists n

section SimultaneousBounds

private theorem sim_le_of_cover {d m : ℕ} {P : Fin m → Set (Ambient d)}
    {V : Finset (Ambient d)} {n : ℕ} (hcard : V.card ≤ n)
    (hV : IlluminatesSimultaneously P (V : Set (Ambient d))) :
    simIlluminationNumber P ≤ n := by
  unfold simIlluminationNumber
  exact csInf_le (OrderBot.bddBelow _) ⟨V, hcard, hV⟩

private theorem le_sim_of_covers {d m : ℕ} {P : Fin m → Set (Ambient d)}
    (hbody : ∀ i, IsConvexBody (P i)) {n : ℕ}
    (h : ∀ V : Finset (Ambient d),
      IlluminatesSimultaneously P (V : Set (Ambient d)) → n ≤ V.card) :
    n ≤ simIlluminationNumber P := by
  classical
  choose V hV using fun i => (hbody i).exists_finset_illuminates
  let W := Finset.univ.biUnion V
  have hW : IlluminatesSimultaneously P (W : Set (Ambient d)) := by
    intro i x hx
    obtain ⟨v, hv, hlight⟩ := hV i x hx
    exact ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, hlight⟩
  unfold simIlluminationNumber
  apply le_csInf
  · exact ⟨W.card, W, le_rfl, hW⟩
  · rintro k ⟨U, hU, hcover⟩
    exact (h U hcover).trans hU

private theorem vertex_finset {d : ℕ} {K : Set (Ambient d)}
    (hK : IsPolytope K) :
    ∃ A : Finset (Ambient d), (A : Set (Ambient d)) = {x | IsVertex K x} := by
  classical
  obtain ⟨S, hS⟩ := hK
  have hf : {x | IsVertex K x}.Finite := by
    rw [hS]
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  exact ⟨hf.toFinset, hf.coe_toFinset⟩

private theorem vertex_cover {d : ℕ} {K : Set (Ambient d)}
    (hK : IsPolytope K) (hne : K.Nonempty) :
    ∃ V : Finset (Ambient d), V.card ≤ {x | IsVertex K x}.ncard ∧
      Illuminates K (V : Set (Ambient d)) := by
  classical
  obtain ⟨A, hA⟩ := vertex_finset hK
  obtain ⟨y, hy⟩ := (hK.isConvexBody hne).intrinsicInterior_nonempty
  refine ⟨A.image (fun x => y - x), ?_, ?_⟩
  · rw [← hA, Set.ncard_coe_finset]
    exact Finset.card_image_le
  · apply illuminates_of_vertices hK
    intro x hx
    have hxA : x ∈ A := by
      change x ∈ (A : Set (Ambient d))
      rw [hA]
      exact hx
    exact ⟨y - x, Finset.mem_image.mpr ⟨x, hxA, rfl⟩,
      illuminatesBy_of_mem_intrinsicInterior hy⟩

private theorem family_upper {d m : ℕ} (hd : 1 ≤ d)
    (N : Fin m → ℕ) (P : Fin m → Set (Ambient d))
    (hP : ∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧
      {v | IsVertex (P i) v}.ncard = N i) :
    simIlluminationNumber P ≤ ∑ i : Fin m, N i := by
  classical
  have hcover (i : Fin m) :
      ∃ V : Finset (Ambient d), V.card ≤ N i ∧
        Illuminates (P i) (V : Set (Ambient d)) := by
    obtain ⟨hp, hdim, hcard⟩ := hP i
    rw [← hcard]
    exact vertex_cover hp (nonempty_of_one_le_affineDim (hdim.symm ▸ hd))
  choose V hcard hV using hcover
  refine sim_le_of_cover (V := Finset.univ.biUnion V) ?_ ?_
  · exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => hcard i)
  · intro i x hx
    obtain ⟨v, hv, hlight⟩ := hV i x hx
    exact ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, hlight⟩

private theorem full_simplex_subset {d : ℕ} (hd : 1 ≤ d)
    (A : Finset (Ambient d))
    (hA : affineDim (convexHull ℝ (A : Set (Ambient d))) = d) :
    ∃ X : Finset (Ambient d), X ⊆ A ∧ X.card = d + 1 ∧
      AffineIndependent ℝ (fun x : X => (x : Ambient d)) ∧
      affineDim (convexHull ℝ (X : Set (Ambient d))) = d := by
  classical
  have hne : (convexHull ℝ (A : Set (Ambient d))).Nonempty :=
    nonempty_of_one_le_affineDim (hd.trans hA.ge)
  have htop := affineSpan_eq_top_of_affineDim_eq hne hA
  rw [affineSpan_convexHull] at htop
  obtain ⟨T, hTA, hT, hInd⟩ :=
    exists_affineIndependent ℝ (Ambient d) (A : Set (Ambient d))
  rw [htop] at hT
  have hfin := A.finite_toSet.subset hTA
  let X := hfin.toFinset
  have hcoe : (X : Set (Ambient d)) = T := hfin.coe_toFinset
  rw [← hcoe] at hTA hInd hT
  have hind : AffineIndependent ℝ (fun x : ↥X => (x : Ambient d)) := hInd
  have hdim : affineDim (convexHull ℝ (X : Set (Ambient d))) = d := by
    unfold affineDim at hA ⊢
    rw [← direction_affineSpan, affineSpan_convexHull, htop] at hA
    rw [← direction_affineSpan, affineSpan_convexHull, hT]
    exact hA
  refine ⟨X, hTA, ?_, hind, hdim⟩
  have hpos : 0 < X.card := by
    by_contra! h
    have hzero : X = ∅ := Finset.card_eq_zero.mp (by omega)
    have hneX := nonempty_of_one_le_affineDim (hd.trans hdim.ge)
    simp [hzero] at hneX
  have hcnt : Fintype.card ↥X = X.card - 1 + 1 := by
    rw [Fintype.card_coe]
    omega
  have hrange : Set.range (fun x : ↥X => (x : Ambient d)) =
      (X : Set (Ambient d)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrank := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
    (fun x : ↥X => (x : Ambient d)) hcnt).mp hind
  rw [hrange] at hrank
  unfold affineDim at hdim
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at hdim
  have hcard : X.card - 1 = d := hrank.symm.trans hdim
  exact (Nat.sub_add_cancel hpos).symm.trans (congrArg (fun k => k + 1) hcard)

private theorem full_subset_of_card {d : ℕ} (hd : 1 ≤ d)
    (A : Finset (Ambient d))
    (hA : affineDim (convexHull ℝ (A : Set (Ambient d))) = d)
    (n : ℕ) (hn : d + 1 ≤ n) (hnA : n ≤ A.card) :
    ∃ T : Finset (Ambient d), T ⊆ A ∧ T.card = n ∧
      affineDim (convexHull ℝ (T : Set (Ambient d))) = d := by
  classical
  obtain ⟨X, hXA, hX, _, hXd⟩ := full_simplex_subset hd A hA
  have hsize : n - X.card ≤ (A \ X).card := by
    rw [Finset.card_sdiff_of_subset hXA]
    omega
  have hpow : 0 < ((A \ X).powersetCard (n - X.card)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hsize
  obtain ⟨U, hUm⟩ := Finset.card_pos.mp hpow
  obtain ⟨hU, hUc⟩ := Finset.mem_powersetCard.mp hUm
  have hdis : Disjoint X U := by
    rw [Finset.disjoint_left]
    intro x hx hu
    exact (Finset.mem_sdiff.mp (hU hu)).2 hx
  have hsub : X ∪ U ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hXA h
    · exact (Finset.mem_sdiff.mp (hU h)).1
  refine ⟨X ∪ U, hsub, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hUc]
    omega
  · have hXU : (X : Set (Ambient d)) ⊆ (↑(X ∪ U) : Set (Ambient d)) :=
      fun _ hx => Finset.mem_union.mpr (Or.inl hx)
    have hlow := Submodule.finrank_mono
      (vectorSpan_mono (k := ℝ) (convexHull_mono (𝕜 := ℝ) hXU))
    have hhigh := Submodule.finrank_mono
      (vectorSpan_mono (k := ℝ) (convexHull_mono (𝕜 := ℝ)
        (show (↑(X ∪ U) : Set (Ambient d)) ⊆ (A : Set (Ambient d)) from hsub)))
    exact le_antisymm (hhigh.trans hA.le) (hXd.ge.trans hlow)

private theorem cube_orthant_cover {d : ℕ}
    (g : (Fin d → Bool) → Ambient d)
    (hg : ∀ s i, if s i then 0 < g s i else g s i < 0) :
    Illuminates (unitCube d) (Set.range g) := by
  intro x hx
  have hclosed := (isConvexBody_unitCube d).isClosed
  rw [intrinsicFrontier_eq_sdiff hclosed] at hx
  have hxC : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := hx.1
  let s : Fin d → Bool := fun i => decide (x i = 0)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin d,
      0 < t → x i + t * g s i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => x i + t * g s i) := by fun_prop
    by_cases hzero : x i = 0
    · have hp : 0 < g s i := by simpa [s, hzero] using hg s i
      have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), x i + t * g s i < 1 :=
        strict_near_zero hc continuous_const (by simp [hzero])
      filter_upwards [hlt] with t ht hpos
      exact ⟨by simpa [hzero] using mul_pos hpos hp, ht⟩
    · have hn : g s i < 0 := by simpa [s, hzero] using hg s i
      have hp : 0 < x i := lt_of_le_of_ne (hxC i).1 (Ne.symm hzero)
      have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < x i + t * g s i :=
        strict_near_zero continuous_const hc (by simpa using hp)
      filter_upwards [hlt] with t ht hpos
      exact ⟨ht, by linarith [(hxC i).2, mul_neg_of_pos_of_neg hpos hn]⟩
  obtain ⟨t, ht, hti⟩ := positive_parameter hsmall
  refine ⟨g s, ⟨s, rfl⟩, t, ht, ?_⟩
  rw [intrinsicInterior_unitCube]
  intro i
  exact hti i ht

private theorem parallelotope_matching_cover {d : ℕ}
    {K Q : Set (Ambient d)} (hK : IsConvexBody K)
    (hKd : affineDim K = d) (hQ : IsParallelotope Q) (hQd : affineDim Q = d)
    (X : Finset (Ambient d)) (hX : (X : Set (Ambient d)) ⊆ K)
    (hind : AffineIndependent ℝ (fun x : X => (x : Ambient d))) :
    ∃ V : Finset (Ambient d), V.card ≤ 2 ^ d ∧
      Illuminates Q (V : Set (Ambient d)) ∧
      ∀ x ∈ X, ∃ v ∈ V, IlluminatesBy K v x := by
  classical
  unfold IsParallelotope at hQ
  rw [hQd] at hQ
  obtain ⟨e, he, heQ⟩ := hQ
  have hlin : Function.Injective e.linear := by
    intro x y hxy
    have h₁ : e x = e.linear x + e 0 := by
      simpa [vadd_eq_add] using e.map_vadd (0 : Ambient d) x
    have h₂ : e y = e.linear y + e 0 := by
      simpa [vadd_eq_add] using e.map_vadd (0 : Ambient d) y
    apply he
    rw [h₁, h₂, hxy]
  let E : Ambient d ≃ₗ[ℝ] Ambient d :=
    LinearEquiv.ofBijective e.linear
      ⟨hlin, (LinearMap.injective_iff_surjective).mp hlin⟩
  have htop : vectorSpan ℝ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [affineDim, Ambient] using hKd
  have hmatch := lemma_3_1 hK hX hind
  unfold AdmitsMatching at hmatch
  rw [hKd, htop] at hmatch
  let J : Ambient d ≃ₗ[ℝ] (⊤ : Submodule ℝ (Ambient d)) :=
    (Submodule.topEquiv : (⊤ : Submodule ℝ (Ambient d)) ≃ₗ[ℝ] Ambient d).symm
  let B := (Pi.basisFun ℝ (Fin d)).map (E.trans J)
  let A := B.dualBasis
  obtain ⟨φ, hφ, hlight⟩ := hmatch A
  have hrep (v : Ambient d) (hv : v ∈ (⊤ : Submodule ℝ (Ambient d)))
      (i : Fin d) : A i ⟨v, hv⟩ = E.symm v i := by
    simp [A, B, J, Module.Basis.dualBasis_apply]
  have hchoose (s : Fin d → Bool) :
      ∃ u : Ambient d, (∀ i, if s i then 0 < u i else u i < 0) ∧
        ∀ x ∈ X, φ x = s → IlluminatesBy K (e.linear u) x := by
    by_cases hs : ∃ x ∈ X, φ x = s
    · obtain ⟨x, hx, rfl⟩ := hs
      obtain ⟨v, ⟨hv, hsign⟩, hvK⟩ := hlight x hx
      refine ⟨E.symm v, ?_, ?_⟩
      · intro i
        simpa only [hrep v hv i] using hsign i
      · intro y hy hyx
        have hy' : y = x := hφ hy hx hyx
        subst y
        have hev : e.linear (E.symm v) = v := E.apply_symm_apply v
        rw [hev]
        exact hvK
    · refine ⟨fun i => if s i then 1 else -1, ?_, ?_⟩
      · intro i
        cases hsi : s i <;> norm_num [hsi]
      · intro x hx hxs
        exact (hs ⟨x, hx, hxs⟩).elim
  choose g hg hgX using hchoose
  let V := Finset.univ.image (fun s => e.linear (g s))
  refine ⟨V, ?_, ?_, ?_⟩
  · calc
      V.card ≤ Fintype.card (Fin d → Bool) :=
        Finset.card_image_le.trans (by simp)
      _ = 2 ^ d := by simp [Fintype.card_fun]
  · rw [← heQ]
    unfold Illuminates
    rw [intrinsicFrontier_image_of_injOn e he.injOn]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨u, ⟨s, rfl⟩, hu⟩ := cube_orthant_cover g hg x hx
    exact ⟨e.linear (g s), Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩,
      illuminatesBy_image_of_injOn_forward e he.injOn hu⟩
  · intro x hx
    exact ⟨e.linear (g (φ x)),
      Finset.mem_image.mpr ⟨φ x, Finset.mem_univ _, rfl⟩,
      hgX (φ x) x hx rfl⟩

private theorem family_parallelotope_upper {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → ℕ) (Q : Set (Ambient d)) (P : Fin m → Set (Ambient d))
    (hQ : IsParallelotope Q) (hQd : affineDim Q = d)
    (hP : ∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧
      {v | IsVertex (P i) v}.ncard = N i) :
    simIlluminationNumber (Fin.cons Q P) ≤ 2 ^ d + (∑ i : Fin m, N i) - (d + 1) := by
  classical
  let k : Fin m := ⟨0, by omega⟩
  choose A hA using fun i => vertex_finset (hP i).1
  have hAc (i : Fin m) : (A i).card = N i := by
    rw [← Set.ncard_coe_finset, hA, (hP i).2.2]
  have hbody (i : Fin m) : IsConvexBody (P i) :=
    (hP i).1.isConvexBody (nonempty_of_one_le_affineDim (by
      rw [(hP i).2.1]
      exact hd))
  have hHull : P k = convexHull ℝ (A k : Set (Ambient d)) := by
    rw [hA]
    exact (hP k).1.eq_convexHull_extremePoints
  have hdim : affineDim (convexHull ℝ (A k : Set (Ambient d))) = d := by
    rw [← hHull]
    exact (hP k).2.1
  obtain ⟨X, hXA, hXc, hind, _⟩ := full_simplex_subset hd (A k) hdim
  have hX : (X : Set (Ambient d)) ⊆ P k := by
    rw [hHull]
    exact fun x hx => subset_convexHull ℝ _ (hXA hx)
  obtain ⟨V, hVc, hVQ, hVX⟩ :=
    parallelotope_matching_cover (hbody k) (hP k).2.1 hQ hQd X hX hind
  choose y hy using fun i => (hbody i).intrinsicInterior_nonempty
  let R : Fin m → Finset (Ambient d) :=
    fun i => A i \ (if i = k then X else ∅)
  let W : Fin m → Finset (Ambient d) :=
    fun i => (R i).image (fun x => y i - x)
  let U := V ∪ Finset.univ.biUnion W
  have hR (i : Fin m) : (R i).card + (if i = k then d + 1 else 0) = N i := by
    by_cases hi : i = k
    · subst i
      simp only [R, if_pos rfl, if_true, Finset.card_sdiff_of_subset hXA]
      rw [← hAc k, ← hXc]
      exact Nat.sub_add_cancel (Finset.card_le_card hXA)
    · simp [R, hi, hAc]
  have hsum : (∑ i, (R i).card) + (d + 1) = ∑ i, N i := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
      rfl (fun i _ => hR i)
    simpa [Finset.sum_add_distrib] using hh
  have hUc : U.card ≤ 2 ^ d + (∑ i : Fin m, N i) - (d + 1) := by
    have hW : (Finset.univ.biUnion W).card ≤ ∑ i, (R i).card :=
      Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ => Finset.card_image_le)
    have hu : U.card ≤ V.card + (Finset.univ.biUnion W).card :=
      Finset.card_union_le _ _
    omega
  apply sim_le_of_cover hUc
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]
    intro x hx
    obtain ⟨v, hv, hvx⟩ := hVQ x hx
    exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvx⟩
  · simp only [Fin.cons_succ]
    apply illuminates_of_vertices (hP i).1
    intro x hx
    have hxi : x ∈ A i := by
      change x ∈ (A i : Set (Ambient d))
      rw [hA]
      exact hx
    by_cases hr : x ∈ R i
    · have hw : y i - x ∈ W i := Finset.mem_image.mpr ⟨x, hr, rfl⟩
      exact ⟨y i - x, Finset.mem_union.mpr
        (Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩)),
        illuminatesBy_of_mem_intrinsicInterior (hy i)⟩
    · have hik : i = k := by
        by_contra hne
        exact hr (by simpa [R, hne] using hxi)
      subst i
      have hxX : x ∈ X := by
        by_contra hne
        exact hr (by simp [R, hxi, hne])
      obtain ⟨v, hv, hvx⟩ := hVX x hxX
      exact ⟨v, Finset.mem_union.mpr (Or.inl hv), hvx⟩

end SimultaneousBounds

section Sharpness

private def PairwiseSupports {d : ℕ} (A : Finset (Ambient d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    AreAntipodal (convexHull ℝ (A : Set (Ambient d))) x y

private theorem exists_other_point {α : Type*} (A : Finset α) (hA : 1 < A.card)
    (x : α) : ∃ y ∈ A, y ≠ x := by
  classical
  by_contra! h
  have hs : A ⊆ {x} := by
    intro y hy
    exact Finset.mem_singleton.mpr (h y hy)
  have hc := Finset.card_le_card hs
  simp at hc
  omega

private theorem supported_frontier {d : ℕ} {A : Finset (Ambient d)}
    (hA : 1 < A.card) (hp : PairwiseSupports A) {x : Ambient d} (hx : x ∈ A) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (A : Set (Ambient d))) := by
  obtain ⟨y, hy, hne⟩ := exists_other_point A hA x
  have hpoly : IsPolytope (convexHull ℝ (A : Set (Ambient d))) := ⟨A, rfl⟩
  exact (mem_intrinsicFrontier_of_areAntipodal hpoly.isClosed
    (hp x hx y hy hne.symm)).1

private theorem supported_vertex_count {d : ℕ} {A : Finset (Ambient d)}
    (hA : 1 < A.card)
    (hdim : 1 ≤ affineDim (convexHull ℝ (A : Set (Ambient d))))
    (hp : PairwiseSupports A) :
    {x | IsVertex (convexHull ℝ (A : Set (Ambient d))) x}.ncard = A.card := by
  let K := convexHull ℝ (A : Set (Ambient d))
  have hpoly : IsPolytope K := ⟨A, rfl⟩
  have hne : K.Nonempty := nonempty_of_one_le_affineDim hdim
  have hbody := hpoly.isConvexBody hne
  have hlow := card_le_illuminationNumber_of_pairwise_antipodal hbody hdim A hp
  obtain ⟨V, hVc, hV⟩ := vertex_cover hpoly hne
  have hupper := illuminationNumber_le_of_illuminates
    (hbody.intrinsicFrontier_nonempty hdim) hV
  apply le_antisymm
  · have hs : {x | IsVertex K x} ⊆ (A : Set (Ambient d)) :=
      extremePoints_convexHull_subset
    simpa using Set.ncard_le_ncard hs A.finite_toSet
  · exact hlow.trans (hupper.trans hVc)

private theorem inward_of_strict_min {d : ℕ} {A : Finset (Ambient d)}
    (hA : 1 < A.card) {x v : Ambient d} (hx : x ∈ A)
    (ℓ : Ambient d →ₗ[ℝ] ℝ)
    (hmin : ∀ y ∈ A, y ≠ x → ℓ x < ℓ y)
    (hv : IlluminatesBy (convexHull ℝ (A : Set (Ambient d))) v x) :
    0 < ℓ v := by
  classical
  obtain ⟨y, hy, hyx⟩ := exists_other_point A hA x
  obtain ⟨z, hz, hmax⟩ := A.exists_max_image ℓ ⟨x, hx⟩
  have hxz : ℓ x < ℓ z := (hmin y hy hyx).trans_le (hmax y hy)
  have hb : ∀ w ∈ (A : Set (Ambient d)), ℓ x ≤ ℓ w ∧ ℓ w ≤ ℓ z := by
    intro w hw
    refine ⟨?_, hmax w hw⟩
    by_cases h : w = x
    · rw [h]
    · exact (hmin w hw h).le
  have hb' := hull_bounds ℓ hb
  obtain ⟨s, hs, hsv⟩ := hv
  have hlt := (linear_strict_on_intrinsicInterior
    (subset_convexHull ℝ (A : Set (Ambient d)) hx)
    (subset_convexHull ℝ (A : Set (Ambient d)) hz) hxz
    (fun w hw => (hb' w hw).1) (fun w hw => (hb' w hw).2) hsv).1
  rw [map_add, map_smul, smul_eq_mul] at hlt
  exact pos_of_mul_pos_right (by linarith : 0 < s * ℓ v) hs.le

private def SeparatedCopies {d m : ℕ} (A : Fin m → Finset (Ambient d)) : Prop :=
  ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j,
    ∃ ℓ : Ambient d →ₗ[ℝ] ℝ,
      (∀ z ∈ A i, z ≠ x → ℓ z < ℓ x) ∧
      (∀ z ∈ A j, z ≠ y → ℓ y < ℓ z)

private def IncreasingChains {d m : ℕ} (A : Fin m → Finset (Ambient d)) : Prop :=
  ∀ i, ∀ x ∈ A i, ∀ k l : Fin d, k < l →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ z ∈ A i, z ≠ x → a * x l - b * x k < a * z l - b * z k

private theorem no_shared_light {d m : ℕ} {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hsep : SeparatedCopies A)
    {i j : Fin m} (hij : i < j)
    {x y v : Ambient d} (hx : x ∈ A i) (hy : y ∈ A j)
    (hvx : IlluminatesBy (convexHull ℝ (A i : Set (Ambient d))) v x)
    (hvy : IlluminatesBy (convexHull ℝ (A j : Set (Ambient d))) v y) :
    False := by
  obtain ⟨ℓ, hmax, hmin⟩ := hsep i j hij x hx y hy
  have h₁ := inward_of_strict_min (hc i) hx (-ℓ)
    (fun z hz hne => neg_lt_neg (hmax z hz hne)) hvx
  have h₂ := inward_of_strict_min (hc j) hy ℓ hmin hvy
  change 0 < -ℓ v at h₁
  linarith

private theorem no_sign_inversion {d m : ℕ} {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hchain : IncreasingChains A)
    {i : Fin m} {x v : Ambient d} (hx : x ∈ A i)
    (hv : IlluminatesBy (convexHull ℝ (A i : Set (Ambient d))) v x)
    {k l : Fin d} (hkl : k < l) (hk : 0 < v k) (hl : v l < 0) :
    False := by
  obtain ⟨a, b, ha, hb, hmin⟩ := hchain i x hx k l hkl
  let ℓ : Ambient d →ₗ[ℝ] ℝ := a • coord l - b • coord k
  have hpos := inward_of_strict_min (hc i) hx ℓ
    (fun z hz hne => by
      simpa [ℓ, coord_apply] using hmin z hz hne) hv
  change 0 < a * v l - b * v k at hpos
  linarith [mul_neg_of_pos_of_neg ha hl, mul_pos hb hk]

private def cutPattern {d : ℕ} (k : Fin (d + 1)) : Fin d → Bool :=
  fun i => decide (i.val < k.val)

private def cutPatterns (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.image cutPattern

private theorem cutPatterns_card (d : ℕ) : (cutPatterns d).card ≤ d + 1 := by
  unfold cutPatterns
  exact Finset.card_image_le.trans (by simp)

private theorem cutPattern_of_no_inversion {d : ℕ} (s : Fin d → Bool)
    (h : ∀ i j : Fin d, i < j → s i = false → s j = true → False) :
    s ∈ cutPatterns d := by
  classical
  let p : ℕ → Prop := fun k => ∀ hk : k < d, s ⟨k, hk⟩ = false
  have hex : ∃ k, p k := ⟨d, fun hk => (Nat.lt_irrefl _ hk).elim⟩
  let k := Nat.find hex
  have hkd : k ≤ d := Nat.find_min' hex (show p d from
    fun hk => (Nat.lt_irrefl _ hk).elim)
  let c : Fin (d + 1) := ⟨k, by omega⟩
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
  funext i
  by_cases hi : i.val < k
  · have hsi : s i = true := by
      cases he : s i with
      | true => rfl
      | false =>
        have hp : p i.val := by
          intro _
          exact he
        have hle : k ≤ i.val := Nat.find_min' hex hp
        omega
    simp [cutPattern, c, hi, hsi]
  · have hsi : s i = false := by
      have hki : k ≤ i.val := le_of_not_gt hi
      have hkt : k < d := lt_of_le_of_lt hki i.isLt
      have hkfalse : s ⟨k, hkt⟩ = false := Nat.find_spec hex hkt
      rcases hki.eq_or_lt with he | hlt
      · have hei : (⟨k, hkt⟩ : Fin d) = i := Fin.ext he
        rwa [hei] at hkfalse
      · cases he : s i with
        | false => rfl
        | true => exact (h ⟨k, hkt⟩ i hlt hkfalse he).elim
    simp [cutPattern, c, hi, hsi]

private theorem corner_frontier {d : ℕ} (hd : 1 ≤ d) (s : Fin d → Bool) :
    cornerVec s ∈ intrinsicFrontier ℝ (unitCube d) := by
  rw [intrinsicFrontier_eq_sdiff (isConvexBody_unitCube d).isClosed]
  refine ⟨cornerVec_mem_unitCube s, ?_⟩
  rw [intrinsicInterior_unitCube]
  intro h
  let i : Fin d := ⟨0, by omega⟩
  have hi := h i
  cases hs : s i <;> norm_num [cornerVec, hs] at hi

private theorem corner_sign {d : ℕ} {s : Fin d → Bool} {v : Ambient d}
    (hv : IlluminatesBy (unitCube d) v (cornerVec s)) (i : Fin d) :
    if s i then v i < 0 else 0 < v i := by
  obtain ⟨t, ht, htv⟩ := hv
  rw [intrinsicInterior_unitCube] at htv
  have hi := htv i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at hi
  cases hs : s i
  · simp only [cornerVec, hs, Bool.false_eq_true, if_false, zero_add] at hi
    simp only [Bool.false_eq_true, if_false]
    exact pos_of_mul_pos_right hi.1 ht.le
  · simp only [cornerVec, hs, if_true] at hi
    simp only [if_true]
    by_contra! h
    linarith [mul_nonneg ht.le h]

private theorem corner_pattern_of_shared_light {d m : ℕ}
    {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hchain : IncreasingChains A)
    {i : Fin m} {x v : Ambient d} {s : Fin d → Bool} (hx : x ∈ A i)
    (hv : IlluminatesBy (convexHull ℝ (A i : Set (Ambient d))) v x)
    (hs : IlluminatesBy (unitCube d) v (cornerVec s)) :
    s ∈ cutPatterns d := by
  apply cutPattern_of_no_inversion
  intro k l hkl hk hl
  have hk' : 0 < v k := by simpa [hk] using corner_sign hs k
  have hl' : v l < 0 := by simpa [hl] using corner_sign hs l
  exact no_sign_inversion hc hchain hx hv hkl hk' hl'

private theorem vertex_lights_injective {d m : ℕ}
    {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hp : ∀ i, PairwiseSupports (A i))
    (hsep : SeparatedCopies A)
    {V : Finset (Ambient d)}
    (hV : ∀ i, Illuminates (convexHull ℝ (A i : Set (Ambient d)))
      (V : Set (Ambient d))) :
    ∃ f : (Σ i : Fin m, ↥(A i)) → ↥V, Function.Injective f ∧
      ∀ a, IlluminatesBy (convexHull ℝ (A a.1 : Set (Ambient d)))
        (f a : Ambient d) (a.2 : Ambient d) := by
  classical
  have hchoose (a : Σ i : Fin m, ↥(A i)) :
      ∃ v : ↥V, IlluminatesBy (convexHull ℝ (A a.1 : Set (Ambient d)))
        (v : Ambient d) (a.2 : Ambient d) := by
    obtain ⟨v, hv, hlight⟩ := hV a.1 a.2
      (supported_frontier (hc a.1) (hp a.1) a.2.property)
    exact ⟨⟨v, hv⟩, hlight⟩
  choose f hf using hchoose
  refine ⟨f, ?_, hf⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ heq
  have hx := hf ⟨i, x⟩
  have hy := hf ⟨j, y⟩
  rw [heq] at hx
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (no_shared_light hc hsep hij x.property y.property hx hy).elim
  · subst j
    have hxy : (x : Ambient d) = (y : Ambient d) := by
      by_contra hne
      exact not_illuminatesBy_both_of_areAntipodal
        (hp i x x.property y y.property hne) hx hy
    have hxy' : x = y := Subtype.ext hxy
    subst y
    rfl
  · exact (no_shared_light hc hsep hij y.property x.property hy hx).elim

private theorem sharp_family_lower {d m : ℕ} {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hp : ∀ i, PairwiseSupports (A i))
    (hsep : SeparatedCopies A) :
    (∑ i, (A i).card) ≤ simIlluminationNumber
      (fun i => convexHull ℝ (A i : Set (Ambient d))) := by
  classical
  apply le_sim_of_covers
  · intro i
    have hpoly : IsPolytope (convexHull ℝ (A i : Set (Ambient d))) :=
      ⟨A i, rfl⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hc i; omega : 0 < (A i).card)
    exact hpoly.isConvexBody ⟨x, subset_convexHull ℝ _ hx⟩
  · intro V hV
    obtain ⟨f, hf, _⟩ := vertex_lights_injective hc hp hsep hV
    simpa [Fintype.card_sigma] using Fintype.card_le_of_injective f hf

private theorem sharp_parallelotope_lower {d m : ℕ} (hd : 1 ≤ d)
    {A : Fin m → Finset (Ambient d)}
    (hc : ∀ i, 1 < (A i).card) (hp : ∀ i, PairwiseSupports (A i))
    (hsep : SeparatedCopies A) (hchain : IncreasingChains A) :
    2 ^ d + (∑ i, (A i).card) - (d + 1) ≤
      simIlluminationNumber (Fin.cons (unitCube d)
        (fun i => convexHull ℝ (A i : Set (Ambient d)))) := by
  classical
  apply le_sim_of_covers
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using isConvexBody_unitCube d
    · simp only [Fin.cons_succ]
      have hpoly : IsPolytope (convexHull ℝ (A i : Set (Ambient d))) :=
        ⟨A i, rfl⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hc i; omega : 0 < (A i).card)
      exact hpoly.isConvexBody ⟨x, subset_convexHull ℝ _ hx⟩
  · intro V hV
    have hcube : Illuminates (unitCube d) (V : Set (Ambient d)) := by
      simpa using hV 0
    have hfamily : ∀ i, Illuminates (convexHull ℝ (A i : Set (Ambient d)))
        (V : Set (Ambient d)) := by
      intro i
      simpa using hV i.succ
    obtain ⟨f, hf, hfl⟩ := vertex_lights_injective hc hp hsep hfamily
    let B : Finset (Fin d → Bool) := Finset.univ \ cutPatterns d
    have hchoose (s : ↥B) :
        ∃ v : ↥V, IlluminatesBy (unitCube d) (v : Ambient d) (cornerVec s) := by
      obtain ⟨v, hv, hl⟩ := hcube (cornerVec s) (corner_frontier hd s)
      exact ⟨⟨v, hv⟩, hl⟩
    choose g hg using hchoose
    have hginj : Function.Injective g := by
      intro s t heq
      by_contra hne
      have hst : (s : Fin d → Bool) ≠ (t : Fin d → Bool) :=
        fun h => hne (Subtype.ext h)
      have hs := hg s
      rw [heq] at hs
      exact not_illuminatesBy_both_of_areAntipodal
        (areAntipodal_unitCube_corners hst) hs (hg t)
    have hdis (a : Σ i : Fin m, ↥(A i)) (s : ↥B) : f a ≠ g s := by
      intro heq
      have ha := hfl a
      rw [heq] at ha
      have hcut := corner_pattern_of_shared_light hc hchain a.2.property ha (hg s)
      exact (Finset.mem_sdiff.mp s.property).2 hcut
    let F : ((Σ i : Fin m, ↥(A i)) ⊕ ↥B) → ↥V := Sum.elim f g
    have hF : Function.Injective F := by
      rintro (a | s) (b | t) h
      · exact congrArg Sum.inl (hf h)
      · exact (hdis a t h).elim
      · exact (hdis b s h.symm).elim
      · exact congrArg Sum.inr (hginj h)
    have hcard : (∑ i, (A i).card) + B.card ≤ V.card := by
      simpa [Fintype.card_sum, Fintype.card_sigma] using
        Fintype.card_le_of_injective F hF
    have hB : B.card = 2 ^ d - (cutPatterns d).card := by
      unfold B
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [Fintype.card_fun]
    have hcut := cutPatterns_card d
    omega

end Sharpness

section Shears

private def timeIndex {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨d - 2, by omega⟩

private def squareIndex {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨d - 1, by omega⟩

private def shearTime {d : ℕ} (hd : 3 ≤ d) (a : ℝ) (x : Ambient d) : ℝ :=
  a * x (timeIndex hd)

private def shearHeight {d : ℕ} (hd : 3 ≤ d) (a c : ℝ) (x : Ambient d) : ℝ :=
  2 * c * shearTime hd a x + a ^ 2 * x (squareIndex hd)

private def copyCenter {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) + 1

private def shearAux {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ)
    (x : Ambient d) (k : Fin d) : ℝ :=
  if h : 2 ≤ k.val then
    r * (c * shearHeight hd a c x - c ^ 2 * shearTime hd a x +
      r * x ⟨k.val - 2, by omega⟩)
  else 0

private def shearMap {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ) :
    Ambient d →ₗ[ℝ] Ambient d where
  toFun x k := shearTime hd a x + (k.val : ℝ) * shearHeight hd a c x +
    shearAux hd a c r x k
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, shearAux, shearHeight, shearTime]
    split_ifs <;> ring
  map_smul' b x := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      shearAux, shearHeight, shearTime]
    split_ifs <;> ring

private theorem shearMap_apply {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ)
    (x : Ambient d) (k : Fin d) :
    shearMap hd a c r x k =
      shearTime hd a x + (k.val : ℝ) * shearHeight hd a c x +
        shearAux hd a c r x k := rfl

private theorem shearMap_zero {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ) (x : Ambient d) :
    shearMap hd a c r x ⟨0, by omega⟩ = shearTime hd a x := by
  simp [shearMap_apply, shearAux]

private theorem shearMap_one {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ) (x : Ambient d) :
    shearMap hd a c r x ⟨1, by omega⟩ =
      shearTime hd a x + shearHeight hd a c x := by
  simp [shearMap_apply, shearAux]

private theorem shearMap_two {d : ℕ} (hd : 3 ≤ d) (a c r : ℝ) (x : Ambient d) :
    shearMap hd a c r x ⟨2, by omega⟩ =
      shearTime hd a x + 2 * shearHeight hd a c x +
      r * (c * shearHeight hd a c x - c ^ 2 * shearTime hd a x +
        r * x ⟨0, by omega⟩) := by
  norm_num [shearMap_apply, shearAux]

private theorem shear_injective {d : ℕ} (hd : 3 ≤ d) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (c : ℝ) :
    Function.Injective (shearMap hd a c r) := by
  intro x y hxy
  have ht : shearTime hd a x = shearTime hd a y := by
    simpa only [shearMap_zero] using congrFun hxy (⟨0, by omega⟩ : Fin d)
  have hh : shearHeight hd a c x = shearHeight hd a c y := by
    have h := congrFun hxy (⟨1, by omega⟩ : Fin d)
    rw [shearMap_one, shearMap_one, ht] at h
    exact add_left_cancel h
  have htime : x (timeIndex hd) = y (timeIndex hd) :=
    mul_left_cancel₀ ha.ne' ht
  have hsquare : x (squareIndex hd) = y (squareIndex hd) := by
    unfold shearHeight at hh
    rw [ht] at hh
    exact mul_left_cancel₀ (pow_ne_zero 2 ha.ne') (add_left_cancel hh)
  funext k
  by_cases hk : k.val < d - 2
  · let j : Fin d := ⟨k.val + 2, by omega⟩
    have hj : 2 ≤ j.val := by simp [j]
    have he : (⟨j.val - 2, by omega⟩ : Fin d) = k := by
      apply Fin.ext
      simp [j]
    have h := congrFun hxy j
    simp only [shearMap_apply, shearAux, dif_pos hj, he, ht, hh] at h
    exact mul_left_cancel₀ hr.ne'
      (add_left_cancel (mul_left_cancel₀ hr.ne' (add_left_cancel h)))
  · by_cases hkt : k.val = d - 2
    · have h : k = timeIndex hd := Fin.ext hkt
      rwa [h]
    · have h : k = squareIndex hd := Fin.ext (by
        change k.val = d - 1
        omega)
      rwa [h]

private theorem choose_time_scale {d : ℕ} (hd : 3 ≤ d) (S : Finset (Ambient d)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, |shearTime hd a x| < 1 / 4 := by
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x : ↥S, |shearTime hd a x| < 1 / 4 := by
    refine Filter.eventually_all.mpr fun x => ?_
    apply strict_near_zero (by unfold shearTime; fun_prop) continuous_const
    norm_num [shearTime]
  obtain ⟨a, ha, hs⟩ := positive_parameter hsmall
  exact ⟨a, ha, fun x hx => hs ⟨x, hx⟩⟩

private theorem shear_height_parabola {d : ℕ} (hd : 3 ≤ d) (a c : ℝ)
    (x : Ambient d) (hx : x (squareIndex hd) = x (timeIndex hd) ^ 2) :
    shearHeight hd a c x =
      2 * c * shearTime hd a x + shearTime hd a x ^ 2 := by
  unfold shearHeight shearTime
  rw [hx]
  ring

private theorem shear_continuous {d : ℕ} (hd : 3 ≤ d) (a c : ℝ)
    (x : Ambient d) (k : Fin d) :
    Continuous (fun r => shearMap hd a c r x k) := by
  simp only [shearMap_apply, shearAux]
  split_ifs <;> fun_prop

private theorem shear_at_zero {d : ℕ} (hd : 3 ≤ d) (a c : ℝ)
    (x : Ambient d) (k : Fin d) :
    shearMap hd a c 0 x k =
      shearTime hd a x + (k.val : ℝ) * shearHeight hd a c x := by
  simp [shearMap_apply, shearAux]

private theorem shear_chord_identity {d : ℕ} (hd : 3 ≤ d) (a c : ℝ)
    (x z : Ambient d)
    (hx : x (squareIndex hd) = x (timeIndex hd) ^ 2)
    (hz : z (squareIndex hd) = z (timeIndex hd) ^ 2)
    (k l : Fin d) :
    let q := 2 * c + 2 * shearTime hd a x
    (1 + (k.val : ℝ) * q) * shearMap hd a c 0 z l -
      (1 + (l.val : ℝ) * q) * shearMap hd a c 0 z k -
      ((1 + (k.val : ℝ) * q) * shearMap hd a c 0 x l -
        (1 + (l.val : ℝ) * q) * shearMap hd a c 0 x k) =
      ((l.val : ℝ) - (k.val : ℝ)) * (shearTime hd a z - shearTime hd a x) ^ 2 := by
  dsimp only
  rw [shear_at_zero, shear_at_zero, shear_at_zero, shear_at_zero,
    shear_height_parabola hd a c x hx, shear_height_parabola hd a c z hz]
  ring

private theorem shear_chains_near_zero {d m : ℕ} (hd : 3 ≤ d)
    (S : Finset (Ambient d)) (a : ℝ)
    (hsmall : ∀ x ∈ S, |shearTime hd a x| < 1 / 4)
    (hinj : Set.InjOn (shearTime hd a) (S : Set (Ambient d)))
    (hpar : ∀ x ∈ S, x (squareIndex hd) = x (timeIndex hd) ^ 2) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (i : Fin m) (x : ↥S) (k l : Fin d), k < l →
      ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
        ∀ z : ↥S, z ≠ x →
          b * shearMap hd a (copyCenter i) r x l -
              c * shearMap hd a (copyCenter i) r x k <
            b * shearMap hd a (copyCenter i) r z l -
              c * shearMap hd a (copyCenter i) r z k := by
  refine Filter.eventually_all.mpr fun i =>
    Filter.eventually_all.mpr fun x =>
      Filter.eventually_all.mpr fun k =>
        Filter.eventually_all.mpr fun l => ?_
  by_cases hkl : k < l
  · let q := 2 * copyCenter i + 2 * shearTime hd a x
    let b := 1 + (k.val : ℝ) * q
    let c := 1 + (l.val : ℝ) * q
    have hq : 0 < q := by
      have hx := (abs_lt.mp (hsmall x x.property)).1
      have hi : 0 ≤ (i.val : ℝ) := by positivity
      unfold q copyCenter
      linarith
    have hb : 0 < b := by unfold b; positivity
    have hc : 0 < c := by unfold c; positivity
    let F : ℝ → ↥S → ℝ := fun r z =>
      b * shearMap hd a (copyCenter i) r z l -
        c * shearMap hd a (copyCenter i) r z k
    have hcont (z : ↥S) : Continuous (fun r => F r z) :=
      (continuous_const.mul (shear_continuous hd a (copyCenter i) z l)).sub
        (continuous_const.mul (shear_continuous hd a (copyCenter i) z k))
    have hstrict : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : ↥S, z ≠ x → F r x < F r z := by
      refine Filter.eventually_all.mpr fun z => ?_
      by_cases hzx : z = x
      · exact Eventually.of_forall fun _ hne => (hne hzx).elim
      have ht : shearTime hd a z ≠ shearTime hd a x :=
        fun h => hzx (Subtype.ext (hinj z.property x.property h))
      have hkl' : (k.val : ℝ) < (l.val : ℝ) := by
        exact_mod_cast (show k.val < l.val from hkl)
      have hpos := mul_pos (sub_pos.mpr hkl') (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
      have hid : F 0 z - F 0 x =
          ((l.val : ℝ) - (k.val : ℝ)) * (shearTime hd a z - shearTime hd a x) ^ 2 :=
        shear_chord_identity hd a (copyCenter i) x z
          (hpar x x.property) (hpar z z.property) k l
      have h0 : F 0 x < F 0 z := sub_pos.mp (hid.symm ▸ hpos)
      exact (strict_near_zero (hcont x) (hcont z) h0).mono fun _ hr _ => hr
    filter_upwards [hstrict] with r hr _
    exact ⟨b, c, hb, hc, hr⟩
  · exact Eventually.of_forall fun _ h => (hkl h).elim

private theorem eventually_pos_all {ι : Type*} [Finite ι]
    {P : ℝ → ι → Prop}
    (h : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → P r i) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∀ i, P r i := by
  have h' : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, 0 < r → P r i :=
    Filter.eventually_all.mpr h
  filter_upwards [h'] with r hr hpos i
  exact hr i hpos

private def shearValue {d : ℕ} (hd : 3 ≤ d)
    (a c D A B r : ℝ) (z : Ambient d) : ℝ :=
  D * (c * shearHeight hd a c z - c ^ 2 * shearTime hd a z +
    r * z ⟨0, by omega⟩) -
    A * shearHeight hd a c z - B * shearTime hd a z

private def shearSeparator {d : ℕ} (hd : 3 ≤ d)
    (D A B r : ℝ) : Ambient d →ₗ[ℝ] ℝ :=
  let T : Ambient d →ₗ[ℝ] ℝ := coord ⟨0, by omega⟩
  let Y : Ambient d →ₗ[ℝ] ℝ := coord ⟨1, by omega⟩ - T
  let Z : Ambient d →ₗ[ℝ] ℝ := coord ⟨2, by omega⟩ - T - (2 : ℝ) • Y
  D • Z - (r * A) • Y - (r * B) • T

private theorem shearSeparator_apply {d : ℕ} (hd : 3 ≤ d)
    (a c D A B r : ℝ) (z : Ambient d) :
    shearSeparator hd D A B r (shearMap hd a c r z) =
      r * shearValue hd a c D A B r z := by
  simp only [shearSeparator, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, coord_apply, shearMap_zero, shearMap_one, shearMap_two,
    shearValue]
  ring

private theorem shearValue_increment {d : ℕ} (hd : 3 ≤ d)
    (a c D A B : ℝ) (x z : Ambient d)
    (hx : x (squareIndex hd) = x (timeIndex hd) ^ 2)
    (hz : z (squareIndex hd) = z (timeIndex hd) ^ 2)
    (hB : B = D * (c * (2 * c + 2 * shearTime hd a x) - c ^ 2) -
      A * (2 * c + 2 * shearTime hd a x)) :
    shearValue hd a c D A B 0 z - shearValue hd a c D A B 0 x =
      (D * c - A) * (shearTime hd a z - shearTime hd a x) ^ 2 := by
  unfold shearValue
  rw [shear_height_parabola hd a c z hz,
    shear_height_parabola hd a c x hx, hB]
  ring

set_option maxHeartbeats 800000 in
private theorem shear_separation_near_zero {d m : ℕ} (hd : 3 ≤ d)
    (S : Finset (Ambient d)) (a : ℝ)
    (hsmall : ∀ x ∈ S, |shearTime hd a x| < 1 / 4)
    (hinj : Set.InjOn (shearTime hd a) (S : Set (Ambient d)))
    (hpar : ∀ x ∈ S, x (squareIndex hd) = x (timeIndex hd) ^ 2) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r →
      ∀ (i j : Fin m), i < j → ∀ (x y : ↥S),
        ∃ ℓ : Ambient d →ₗ[ℝ] ℝ,
          (∀ z : ↥S, z ≠ x →
            ℓ (shearMap hd a (copyCenter i) r z) <
              ℓ (shearMap hd a (copyCenter i) r x)) ∧
          (∀ z : ↥S, z ≠ y →
            ℓ (shearMap hd a (copyCenter j) r y) <
              ℓ (shearMap hd a (copyCenter j) r z)) := by
  refine eventually_pos_all fun i => eventually_pos_all fun j => ?_
  by_cases hij : i < j
  case neg =>
    exact Eventually.of_forall fun _ _ h => (hij h).elim
  simp only [hij, true_implies]
  refine eventually_pos_all fun x => eventually_pos_all fun y => ?_
  let c := copyCenter i
  let f := copyCenter j
  let p := 2 * c + 2 * shearTime hd a x
  let q := 2 * f + 2 * shearTime hd a y
  let D := q - p
  let A := (f * q - f ^ 2) - (c * p - c ^ 2)
  let B := D * (c * p - c ^ 2) - A * p
  have hgap : c + 1 ≤ f := by
    have hv : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold c f copyCenter
    linarith
  have hcf : 0 < f - c := by linarith
  have hp : 0 < c + f - p := by
    have hx := (abs_lt.mp (hsmall x x.property)).2
    unfold p
    linarith
  have hq : c + f - q < 0 := by
    have hy := (abs_lt.mp (hsmall y y.property)).1
    unfold q
    linarith
  have hneg : D * c - A < 0 := by
    have heq : D * c - A = (f - c) * (c + f - q) := by
      unfold D A
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hcf hq
  have hpos : 0 < D * f - A := by
    have heq : D * f - A = (f - c) * (c + f - p) := by
      unfold D A
      ring
    rw [heq]
    exact mul_pos hcf hp
  have hBf : B = D * (f * q - f ^ 2) - A * q := by
    unfold B D A
    ring
  have hsq (z w : ↥S) (hne : z ≠ w) :
      0 < (shearTime hd a z - shearTime hd a w) ^ 2 := by
    apply sq_pos_of_ne_zero
    apply sub_ne_zero.mpr
    intro heq
    exact hne (Subtype.ext (hinj z.property w.property heq))
  have hcont (b : ℝ) (z : ↥S) :
      Continuous (fun r => shearValue hd a b D A B r z) := by
    unfold shearValue
    fun_prop
  have hleft : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : ↥S, z ≠ x →
      shearValue hd a c D A B r z < shearValue hd a c D A B r x := by
    refine Filter.eventually_all.mpr fun z => ?_
    by_cases hzx : z = x
    · exact Eventually.of_forall fun _ hne => (hne hzx).elim
    have hid := shearValue_increment hd a c D A B x z
      (hpar x x.property) (hpar z z.property) rfl
    have hlt := mul_neg_of_neg_of_pos hneg (hsq z x hzx)
    rw [← hid] at hlt
    exact (strict_near_zero (hcont c z) (hcont c x) (sub_neg.mp hlt)).mono
      fun _ h _ => h
  have hright : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : ↥S, z ≠ y →
      shearValue hd a f D A B r y < shearValue hd a f D A B r z := by
    refine Filter.eventually_all.mpr fun z => ?_
    by_cases hzy : z = y
    · exact Eventually.of_forall fun _ hne => (hne hzy).elim
    have hid := shearValue_increment hd a f D A B y z
      (hpar y y.property) (hpar z z.property) hBf
    have hlt := mul_pos hpos (hsq z y hzy)
    rw [← hid] at hlt
    exact (strict_near_zero (hcont f y) (hcont f z) (sub_pos.mp hlt)).mono
      fun _ h _ => h
  filter_upwards [hleft, hright] with r hl hr hrpos
  refine ⟨shearSeparator hd D A B r, ?_, ?_⟩
  · intro z hz
    rw [shearSeparator_apply, shearSeparator_apply]
    exact mul_lt_mul_of_pos_left (hl z hz) hrpos
  · intro z hz
    rw [shearSeparator_apply, shearSeparator_apply]
    exact mul_lt_mul_of_pos_left (hr z hz) hrpos

private theorem sharp_configuration {d m : ℕ} (hd : 3 ≤ d)
    (N : Fin m → ℕ) (hN : ∀ i, d + 1 ≤ N i ∧ N i ≤ 3 * 2 ^ (d - 2)) :
    ∃ A : Fin m → Finset (Ambient d),
      (∀ i, (A i).card = N i ∧
        affineDim (convexHull ℝ (A i : Set (Ambient d))) = d ∧
        PairwiseSupports (A i)) ∧
      SeparatedCopies A ∧ IncreasingChains A := by
  classical
  obtain ⟨S, t, hSc, hSd, ht, hcoord, hanti⟩ := lemma_3_2 (d := d) (by omega)
  have hpar : ∀ x ∈ S, x (squareIndex hd) = x (timeIndex hd) ^ 2 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := hcoord x hx
    change x (timeIndex hd) = t x at h₁
    change x (squareIndex hd) = t x ^ 2 at h₂
    rw [h₁, h₂]
  obtain ⟨a, ha, hsmall⟩ := choose_time_scale hd S
  have hinj : Set.InjOn (shearTime hd a) (S : Set (Ambient d)) := by
    intro x hx y hy hxy
    apply ht hx hy
    have htime : x (timeIndex hd) = y (timeIndex hd) :=
      mul_left_cancel₀ ha.ne' hxy
    exact (hcoord x hx).1.symm.trans (htime.trans (hcoord y hy).1)
  have hsep := shear_separation_near_zero (m := m) hd S a hsmall hinj hpar
  have hchain := shear_chains_near_zero (m := m) hd S a hsmall hinj hpar
  obtain ⟨r, hr, hsep', hchain'⟩ := positive_parameter (hsep.and hchain)
  have hsub (i : Fin m) :
      ∃ T : Finset (Ambient d), T ⊆ S ∧ T.card = N i ∧
        affineDim (convexHull ℝ (T : Set (Ambient d))) = d :=
    full_subset_of_card (by omega) S hSd (N i) (hN i).1 (by rw [hSc]; exact (hN i).2)
  choose T hTS hTc hTd using hsub
  let M : Fin m → Ambient d →ₗ[ℝ] Ambient d :=
    fun i => shearMap hd a (copyCenter i) r
  let A : Fin m → Finset (Ambient d) := fun i => (T i).image (M i)
  have hM (i : Fin m) : Function.Injective (M i) :=
    shear_injective hd ha hr (copyCenter i)
  have hHull (i : Fin m) :
      convexHull ℝ (A i : Set (Ambient d)) =
        (M i).toAffineMap '' convexHull ℝ (T i : Set (Ambient d)) := by
    rw [AffineMap.image_convexHull]
    simp only [A, Finset.coe_image]
    rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · unfold A
      rw [Finset.card_image_of_injective _ (hM i), hTc]
    · rw [hHull, affineDim_image_of_injOn (M i).toAffineMap (hM i).injOn, hTd]
    · intro x hx y hy hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h => hne (congrArg (M i) h)
      have hant := antipodal_restrict
        (show (T i : Set (Ambient d)) ⊆ (S : Set (Ambient d)) from hTS i)
        hu hv (hanti u (hTS i hu) v (hTS i hv) huv)
      rw [hHull]
      exact (areAntipodal_image_of_injOn (M i).toAffineMap (hM i).injOn
        (subset_convexHull ℝ (T i : Set (Ambient d)) hu)
        (subset_convexHull ℝ (T i : Set (Ambient d)) hv)).mpr hant
  · intro i j hij x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ℓ, h₁, h₂⟩ := hsep' hr i j hij ⟨u, hTS i hu⟩ ⟨v, hTS j hv⟩
    refine ⟨ℓ, ?_, ?_⟩
    · intro z hz hne
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      apply h₁ ⟨w, hTS i hw⟩
      intro h
      exact hne (congrArg (M i) (congrArg Subtype.val h))
    · intro z hz hne
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      apply h₂ ⟨w, hTS j hw⟩
      intro h
      exact hne (congrArg (M j) (congrArg Subtype.val h))
  · intro i x hx k l hkl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, c, hb, hc, hs⟩ := hchain' i ⟨u, hTS i hu⟩ k l hkl
    refine ⟨b, c, hb, hc, ?_⟩
    intro z hz hne
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    apply hs ⟨w, hTS i hw⟩
    intro h
    exact hne (congrArg (M i) (congrArg Subtype.val h))

end Shears

/-- **Theorem 1.11 (`\label{thm:maxima}`):** Two sharp restricted simultaneous illumination maxima
attained by the same polytopes `P_1, ..., P_m` with a suitable parallelotope `Q`. -/
theorem theorem_1_11_proof {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → ℕ) (hN : ∀ i, d + 1 ≤ N i ∧ N i ≤ 3 * 2 ^ (d - 2)) :
    (∀ P : Fin m → Set (Fin d → ℝ),
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) →
      simIlluminationNumber P ≤ ∑ i : Fin m, N i) ∧
    (∀ (Q : Set (Fin d → ℝ)) (P : Fin m → Set (Fin d → ℝ)),
      IsParallelotope Q → affineDim Q = d →
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) →
      simIlluminationNumber (Fin.cons Q P) ≤ 2 ^ d + (∑ i : Fin m, N i) - (d + 1)) ∧
    (∃ (P : Fin m → Set (Fin d → ℝ)) (Q : Set (Fin d → ℝ)),
      IsParallelotope Q ∧ affineDim Q = d ∧
      (∀ i, IsPolytope (P i) ∧ affineDim (P i) = d ∧ {v | IsVertex (P i) v}.ncard = N i) ∧
      simIlluminationNumber P = ∑ i : Fin m, N i ∧
      simIlluminationNumber (Fin.cons Q P) = 2 ^ d + (∑ i : Fin m, N i) - (d + 1)) := by
  have hd' : 1 ≤ d := by omega
  refine ⟨family_upper hd' N, family_parallelotope_upper hd' hm N, ?_⟩
  obtain ⟨A, hA, hsep, hchain⟩ := sharp_configuration hd N hN
  let P : Fin m → Set (Ambient d) :=
    fun i => convexHull ℝ (A i : Set (Ambient d))
  have hc (i : Fin m) : 1 < (A i).card := by
    rw [(hA i).1]
    have := (hN i).1
    omega
  have hp (i : Fin m) : PairwiseSupports (A i) := (hA i).2.2
  have hP (i : Fin m) :
      IsPolytope (P i) ∧ affineDim (P i) = d ∧
        {v | IsVertex (P i) v}.ncard = N i := by
    refine ⟨⟨A i, rfl⟩, (hA i).2.1, ?_⟩
    have hdim : 1 ≤ affineDim (convexHull ℝ (A i : Set (Ambient d))) := by
      rw [(hA i).2.1]
      exact hd'
    exact (supported_vertex_count (hc i) hdim (hp i)).trans (hA i).1
  have hsum : (∑ i, (A i).card) = ∑ i, N i :=
    Finset.sum_congr rfl fun i _ => (hA i).1
  refine ⟨P, unitCube d, isParallelotope_unitCube d, affineDim_unitCube d, hP, ?_, ?_⟩
  · apply le_antisymm (family_upper hd' N P hP)
    rw [← hsum]
    exact sharp_family_lower hc hp hsep
  · apply le_antisymm (family_parallelotope_upper hd' hm N (unitCube d) P
      (isParallelotope_unitCube d) (affineDim_unitCube d) hP)
    rw [← hsum]
    exact sharp_parallelotope_lower hd' hc hp hsep hchain

end

end FewLevelIllumination
