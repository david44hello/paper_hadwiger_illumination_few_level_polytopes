-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FewLevelIllumination.PrelimBasic
public import Mathlib

/-!
# Section 3.1 & 3.3: Orthant Matching, Affinely Independent Sets, Joins, Prisms, and Planar Bodies

Proves:
- `theorem_1_10_proof` (`\label{thm:bases}`): Opposite-respecting bijection between open orthants
  of any two linear bases in `ℝ^d` (`d ≥ 1`), and simultaneous illumination of two parallelotopes
  by `2^d` opposite-paired lights,
- `AdmitsMatching`: availability of distinct open orthants for a finite subset `X ⊆ K`,
- `lemma_3_1` (`\label{lem:tree}`): every affinely independent subset of a convex body admits a
  matching,
- `lemma_3_3` (`\label{lem:join}`): free joins preserve matching,
- `lemma_3_4` (`\label{lem:q-prism}`): products with `[0, 1]` preserve matching,
- `corollary_3_5_proof` (`\label{cor:plane}`): a planar convex body times `k` segments is
  illuminated by one light in each open orthant of any given linear coordinates.
-/

@[expose] public section

namespace FewLevelIllumination

section OrthantMatching

open Filter
open scoped Topology

/-- A finite set `X ⊆ K` admits a matching in `K` if for every dual basis `A` of `vectorSpan ℝ K`,
there is an injective assignment `φ : X → (Fin (affineDim K) → Bool)` whose open orthant meets
the open light cone `L_K(x)` at each `x ∈ X`. -/
def AdmitsMatching {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (X : Finset E) : Prop :=
  ∀ A : Module.Basis (Fin (affineDim K)) ℝ (Module.Dual ℝ (vectorSpan ℝ K)),
    ∃ φ : E → (Fin (affineDim K) → Bool),
      Set.InjOn φ (X : Set E) ∧
      ∀ x ∈ X, ∃ v ∈ openOrthantSub A (φ x), IlluminatesBy K v x

private def Pol (b : Bool) (a : ℝ) : Prop :=
  if b then 0 < a else a < 0

private def Signed {ι : Type*} (s : ι → Bool) (v : ι → ℝ) : Prop :=
  ∀ i, Pol (s i) (v i)

private theorem pol_unique {a : ℝ} {b c : Bool} (hb : Pol b a) (hc : Pol c a) :
    b = c := by
  cases b <;> cases c <;> simp [Pol] at * <;> linarith

private theorem pol_ne {a : ℝ} {b : Bool} (h : Pol b a) : a ≠ 0 := by
  cases b <;> simp [Pol] at h <;> linarith

private theorem pol_exists {a : ℝ} (ha : a ≠ 0) : ∃ b : Bool, Pol b a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem pol_neg {a : ℝ} {b : Bool} (h : Pol b a) : Pol (!b) (-a) := by
  cases b <;> simp [Pol] at * <;> linarith

private theorem signed_unique {ι : Type*} {s t : ι → Bool} {v : ι → ℝ}
    (hs : Signed s v) (ht : Signed t v) : s = t := by
  funext i
  exact pol_unique (hs i) (ht i)

private theorem negSign_involutive {d : ℕ} (s : Fin d → Bool) :
    negSign (negSign s) = s := by
  funext i
  simp [negSign]

private theorem negSign_injective {d : ℕ} : Function.Injective (@negSign d) :=
  Function.LeftInverse.injective negSign_involutive

private theorem eventually_pos_real : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
  self_mem_nhdsWithin

private theorem pol_eventually {a b : ℝ} {c : Bool}
    (h : Pol c a ∨ (a = 0 ∧ Pol c b)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Pol c (a + t * b) := by
  rcases h with h | ⟨rfl, h⟩
  · have hc : Tendsto (fun t : ℝ => a + t * b) (𝓝[>] 0) (𝓝 a) := by
      have hc : Continuous (fun t : ℝ => a + t * b) := by fun_prop
      simpa [ContinuousWithinAt] using
        (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    cases c
    · exact hc.eventually (isOpen_Iio.mem_nhds (show a < 0 from h))
    · exact hc.eventually (isOpen_Ioi.mem_nhds (show 0 < a from h))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    cases c
    · simp only [Pol, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [zero_add]
      exact mul_neg_of_pos_of_neg ht' h
    · simp only [Pol, ↓reduceIte] at h ⊢
      rw [zero_add]
      exact mul_pos ht' h

private theorem signed_eventually {ι : Type*} [Finite ι]
    {s : ι → Bool} {v w : ι → ℝ}
    (h : ∀ i, Pol (s i) (v i) ∨ (v i = 0 ∧ Pol (s i) (w i))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Signed s (v + t • w) := by
  change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, Pol (s i) (v i + t * w i)
  exact eventually_all.mpr fun i => pol_eventually (h i)

private theorem hall_selection {α β : Type*} [Finite α] [Fintype β]
    (R : α → β → Prop)
    (h : ∀ S : Finset α, ∀ W : Finset β,
      (∀ x ∈ S, ∀ y, R x y → y ∈ W) → S.card ≤ W.card) :
    ∃ f : α → β, Function.Injective f ∧ ∀ x, R x (f x) := by
  classical
  let t : α → Finset β := fun x => Finset.univ.filter (R x)
  have hc : ∀ S : Finset α, S.card ≤ (S.biUnion t).card := by
    intro S
    apply h S (S.biUnion t)
    intro x hx y hy
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  obtain ⟨f, hf, hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hc
  exact ⟨f, hf, fun x => (Finset.mem_filter.mp (hm x)).2⟩

private theorem two_fiber_count {Y Z : Type*} [DecidableEq Z]
    (p : Y → Z) (b : Y → Bool)
    (hinj : ∀ x y, p x = p y → b x = b y → x = y)
    (W : Finset Y) :
    W.card = (W.image p).card +
      ((W.image p).filter (fun z => ∀ c : Bool, ∃ y ∈ W, p y = z ∧ b y = c)).card := by
  classical
  let U := W.filter (fun y => b y = false)
  let V := W.filter (fun y => b y = true)
  have hu : Set.InjOn p (U : Set Y) := by
    intro x hx y hy h
    exact hinj x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hv : Set.InjOn p (V : Set Y) := by
    intro x hx y hy h
    exact hinj x y h ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have huv : U ∪ V = W := by
    ext y
    cases h : b y <;> simp [U, V, h]
  have hd : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h₁ := (Finset.mem_filter.mp hy).2
    have h₂ := (Finset.mem_filter.mp hz).2
    simp_all
  have h₁ : U.image p ∪ V.image p = W.image p := by
    rw [← Finset.image_union, huv]
  have h₂ : U.image p ∩ V.image p =
      (W.image p).filter (fun z => ∀ c : Bool, ∃ y ∈ W, p y = z ∧ b y = c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu', hv'⟩ := Finset.mem_inter.mp hz
      obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hu'
      obtain ⟨y, hy, hpy⟩ := Finset.mem_image.mp hv'
      obtain ⟨hxW, hbx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyW, hby⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxW, hpx⟩, ?_⟩
      intro c
      cases c
      · exact ⟨x, hxW, hpx, hbx⟩
      · exact ⟨y, hyW, hpy, hby⟩
    · intro hz
      have hh := (Finset.mem_filter.mp hz).2
      obtain ⟨x, hx, hpx, hbx⟩ := hh false
      obtain ⟨y, hy, hpy, hby⟩ := hh true
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hbx⟩, hpx⟩,
          Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hby⟩, hpy⟩⟩
  have hc := Finset.card_union_add_card_inter (U.image p) (V.image p)
  rw [h₁, h₂, Finset.card_image_iff.mpr hu, Finset.card_image_iff.mpr hv] at hc
  rw [hc, ← Finset.card_union_of_disjoint hd, huv]

private theorem prism_selection {X Y Z : Type*} [Finite X] [Fintype Y] [DecidableEq Z]
    (R : X × Bool → Y → Prop) (p : Y → Z) (b : Y → Bool)
    (hinj : ∀ x y, p x = p y → b x = b y → x = y)
    (r q : X → Z) (hr : Function.Injective r) (hq : Function.Injective q)
    (h₁ : ∀ x c, ∃ y, R (x, c) y ∧ p y = r x)
    (h₂ : ∀ x c, ∃ a y, R (x, a) y ∧ p y = q x ∧ b y = c) :
    ∃ f : X × Bool → Y, Function.Injective f ∧ ∀ x, R x (f x) := by
  classical
  apply hall_selection R
  intro S W hW
  let T := S.image Prod.fst
  let D := T.filter (fun x => ∀ c : Bool, ∃ y ∈ S, y.1 = x ∧ y.2 = c)
  let U := W.image p
  let V := U.filter (fun z => ∀ c : Bool, ∃ y ∈ W, p y = z ∧ b y = c)
  have hs : S.card = T.card + D.card :=
    two_fiber_count Prod.fst Prod.snd (fun _ _ h k => Prod.ext h k) S
  have hw : W.card = U.card + V.card := two_fiber_count p b hinj W
  have ht : T.image r ⊆ U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨x', c⟩, hc, he⟩ := Finset.mem_image.mp hx
    change x' = x at he
    subst x'
    obtain ⟨y, hy, hpy⟩ := h₁ x c
    exact Finset.mem_image.mpr ⟨y, hW _ hc _ hy, hpy⟩
  have hd : D.image q ⊆ V := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' := (Finset.mem_filter.mp hx).2
    have hh : ∀ c : Bool, ∃ y ∈ W, p y = q x ∧ b y = c := by
      intro c
      obtain ⟨a, y, hy, hpy, hby⟩ := h₂ x c
      obtain ⟨w, hw', hw₁, hw₂⟩ := hx' a
      have he : w = (x, a) := Prod.ext hw₁ hw₂
      rw [he] at hw'
      exact ⟨y, hW _ hw' _ hy, hpy, hby⟩
    obtain ⟨y, hy, hpy, _⟩ := hh false
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy, hpy⟩, hh⟩
  have ht' := Finset.card_le_card ht
  have hd' := Finset.card_le_card hd
  rw [Finset.card_image_of_injective _ hr] at ht'
  rw [Finset.card_image_of_injective _ hq] at hd'
  rw [hs, hw]
  exact Nat.add_le_add ht' hd'

private def Fits {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (C : X → Set E) : Prop :=
  ∀ L : E ≃ₗ[ℝ] (Fin n → ℝ),
    ∃ f : X → (Fin n → Bool), Function.Injective f ∧
      ∀ x, ∃ v ∈ C x, Signed (f x) (L v)

private theorem fits_transport {X Y E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {C : X → Set E} {D : Y → Set F}
    (hC : Fits n C) (e : E ≃ₗ[ℝ] F)
    (g : Y → X) (hg : Function.Injective g)
    (he : ∀ y v, v ∈ C (g y) → e v ∈ D y) :
    Fits n D := by
  intro L
  obtain ⟨f, hf, hm⟩ := hC (e.trans L)
  refine ⟨f ∘ g, hf.comp hg, ?_⟩
  intro y
  obtain ⟨v, hv, hs⟩ := hm (g y)
  exact ⟨e v, he y v hv, hs⟩

private theorem dual_coordinates {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (A : Module.Basis (Fin n) ℝ (Module.Dual ℝ E)) :
    ∃ L : E ≃ₗ[ℝ] (Fin n → ℝ), ∀ v i, L v i = A i v := by
  let F : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => A i
  have hi : Function.Injective F := by
    intro x y hxy
    have ha : ∀ i, A i x = A i y := fun i => congrFun hxy i
    have hall : ∀ l : Module.Dual ℝ E, l x = l y := by
      intro l
      rw [← A.sum_repr l, LinearMap.sum_apply, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [LinearMap.smul_apply, ha i]
    let B := Module.finBasis ℝ E
    apply B.repr.injective
    ext i
    exact hall (B.coord i)
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℝ) := by
    simpa using hn
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨LinearEquiv.ofBijective F ⟨hi, hs⟩, fun _ _ => rfl⟩

private theorem coordinates_dual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ A : Module.Basis (Fin n) ℝ (Module.Dual ℝ E), ∀ i v, A i v = L v i := by
  let B := Pi.basisFun ℝ (Fin n)
  let A := B.dualBasis.map L.dualMap
  refine ⟨A, ?_⟩
  intro i v
  change B.dualBasis i (L v) = L v i
  simp [B, Module.Basis.dualBasis_apply]

private theorem pivot_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (L : (E × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    ∃ i : Fin (n + 1), L (0, 1) i ≠ 0 ∧
      (L.symm (fun j => if j = i then 1 else 0)).2 ≠ 0 := by
  classical
  let u : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun i j => if j = i then 1 else 0
  let a := L (0, 1)
  let t : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ E ℝ).comp L.symm.toLinearMap
  have hsum : ∑ i, a i • u i = a := by
    ext j
    simp [Finset.sum_apply, u]
  by_contra h
  have hz : ∀ i, a i * t (u i) = 0 := by
    intro i
    by_cases hi : a i = 0
    · exact mul_eq_zero.mpr (Or.inl hi)
    · exact mul_eq_zero.mpr (Or.inr (by
        by_contra ht
        exact h ⟨i, hi, ht⟩))
  have hta : t a = 0 := by
    calc
      t a = t (∑ i, a i • u i) := congrArg t hsum.symm
      _ = ∑ i, a i * t (u i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = 0 := Finset.sum_eq_zero fun i _ => hz i
  change (L.symm (L (0, 1))).2 = 0 at hta
  rw [L.symm_apply_apply] at hta
  exact one_ne_zero hta

private theorem pivot_coordinates {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (L : (E × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (i : Fin (n + 1)) (hi : L (0, 1) i ≠ 0)
    (hi' : (L.symm (fun j => if j = i then 1 else 0)).2 ≠ 0) :
    ∃ (H G : E ≃ₗ[ℝ] (Fin n → ℝ)) (g : E →ₗ[ℝ] ℝ),
      (∀ x j, H x j = L (x, 0) (i.succAbove j)) ∧
      (∀ x j, G x j = L (x, g x) (i.succAbove j)) ∧
      ∀ x, L (x, g x) i = 0 := by
  classical
  let u : Fin (n + 1) → ℝ := fun j => if j = i then 1 else 0
  let R : (E × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j => (LinearMap.proj (i.succAbove j)).comp L.toLinearMap
  let a := L (0, 1) i
  let g : E →ₗ[ℝ] ℝ :=
    (-a⁻¹) • ((LinearMap.proj i).comp (L.toLinearMap.comp (LinearMap.inl ℝ E ℝ)))
  have hg : ∀ x, L (x, g x) i = 0 := by
    intro x
    have he : (x, g x) = (x, (0 : ℝ)) + g x • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [he, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change L (x, 0) i + (-a⁻¹ * L (x, 0) i) * a = 0
    have ha : a ≠ 0 := hi
    field_simp
    <;> ring
  have hker : ∀ w, R w = 0 → w = L w i • L.symm u := by
    intro w hw
    apply L.injective
    rw [map_smul, L.apply_symm_apply]
    funext k
    induction k using Fin.succAboveCases i with
    | x => simp [u]
    | p j =>
      have hj : L w (i.succAbove j) = 0 := congrFun hw j
      simp [u, Fin.succAbove_ne, hj]
  let H₀ : E →ₗ[ℝ] (Fin n → ℝ) := R.comp (LinearMap.inl ℝ E ℝ)
  let G₀ : E →ₗ[ℝ] (Fin n → ℝ) := R.comp ((LinearMap.id : E →ₗ[ℝ] E).prod g)
  have hH : Function.Injective H₀ := by
    intro x y hxy
    have hz : R (x - y, 0) = 0 := by
      change H₀ (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have he := hker (x - y, 0) hz
    have hh := congrArg Prod.snd he
    change (0 : ℝ) = L (x - y, 0) i * (L.symm u).2 at hh
    have hc : L (x - y, 0) i = 0 :=
      (mul_eq_zero.mp hh.symm).resolve_right hi'
    rw [hc, zero_smul] at he
    exact sub_eq_zero.mp (congrArg Prod.fst he)
  have hG : Function.Injective G₀ := by
    intro x y hxy
    have hz : R (x - y, g (x - y)) = 0 := by
      change G₀ (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have he := hker (x - y, g (x - y)) hz
    rw [hg, zero_smul] at he
    exact sub_eq_zero.mp (congrArg Prod.fst he)
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℝ) := by
    simpa using hn
  let H := LinearEquiv.ofBijective H₀
    ⟨hH, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hH⟩
  let G := LinearEquiv.ofBijective G₀
    ⟨hG, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hG⟩
  exact ⟨H, G, g, fun _ _ => rfl, fun _ _ => rfl, hg⟩

private theorem pivot_perturb {n : ℕ} (i : Fin (n + 1))
    (v w : Fin (n + 1) → ℝ) (r : Fin n → Bool)
    (hr : ∀ j, Pol (r j) (v (i.succAbove j)))
    (c : Bool) (hc : Pol c (v i) ∨ (v i = 0 ∧ Pol c (w i)))
    (z a : ℝ) (d : Bool) (hd : Pol d z ∨ (z = 0 ∧ Pol d a)) :
    ∃ (t : ℝ) (s : Fin (n + 1) → Bool),
      0 < t ∧ Signed s (v + t • w) ∧ Pol d (z + t * a) ∧
      (fun j => s (i.succAbove j)) = r ∧ s i = c := by
  classical
  let s : Fin (n + 1) → Bool :=
    fun k => if k = i then c else decide (0 < v k)
  have hs : ∀ j, s (i.succAbove j) = r j := by
    intro j
    have hj := hr j
    have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
    cases h : r j
    · rw [h] at hj
      have hl : v (i.succAbove j) < 0 := hj
      simp [s, hne, not_lt.mpr hl.le]
    · rw [h] at hj
      have hl : 0 < v (i.succAbove j) := hj
      simp [s, hne, hl]
  have hh : ∀ k, Pol (s k) (v k) ∨ (v k = 0 ∧ Pol (s k) (w k)) := by
    intro k
    induction k using Fin.succAboveCases i with
    | x => simpa [s] using hc
    | p j =>
      rw [hs]
      exact Or.inl (hr j)
  have he := (signed_eventually hh).and (pol_eventually hd)
  obtain ⟨t, ht, h₁, h₂⟩ := (eventually_pos_real.and he).exists
  exact ⟨t, s, ht, h₁, h₂, funext hs, by simp [s]⟩

private def prismCones {X E : Type*} (C : X → Set E) :
    X × Bool → Set (E × ℝ) :=
  fun x => {v | v.1 ∈ C x.1 ∧ Pol x.2 v.2}

set_option maxHeartbeats 800000 in
private theorem fits_prism {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {C : X → Set E}
    (hC : Fits n C) : Fits (n + 1) (prismCones C) := by
  classical
  intro L
  obtain ⟨i, hi, hi'⟩ := pivot_exists L
  obtain ⟨H, G, g, hH, hG, hg⟩ := pivot_coordinates hn L i hi hi'
  obtain ⟨r, hr, hr'⟩ := hC H
  obtain ⟨q, hq, hq'⟩ := hC G
  letI : Finite X := Finite.of_injective r hr
  let p : (Fin (n + 1) → Bool) → (Fin n → Bool) :=
    fun s j => s (i.succAbove j)
  let b : (Fin (n + 1) → Bool) → Bool := fun s => s i
  let R : X × Bool → (Fin (n + 1) → Bool) → Prop :=
    fun x s => ∃ v ∈ prismCones C x, Signed s (L v)
  have hp : ∀ x y, p x = p y → b x = b y → x = y := by
    intro x y h₁ h₂
    funext k
    induction k using Fin.succAboveCases i with
    | x => exact h₂
    | p j => exact congrFun h₁ j
  have ha : ∀ x d, ∃ s, R (x, d) s ∧ p s = r x := by
    intro x d
    obtain ⟨v, hv, hs⟩ := hr' x
    let a : ℝ := if d then 1 else -1
    have had : Pol d a := by cases d <;> norm_num [a, Pol]
    have hane : a ≠ 0 := pol_ne had
    have hwa : L (0, a) i ≠ 0 := by
      have he : ((0 : E), a) = a • ((0 : E), (1 : ℝ)) := by ext <;> simp
      rw [he, map_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hane hi
    have hc : ∃ c, Pol c (L (v, 0) i) ∨
        (L (v, 0) i = 0 ∧ Pol c (L (0, a) i)) := by
      by_cases hz : L (v, 0) i = 0
      · obtain ⟨c, hc⟩ := pol_exists hwa
        exact ⟨c, Or.inr ⟨hz, hc⟩⟩
      · obtain ⟨c, hc⟩ := pol_exists hz
        exact ⟨c, Or.inl hc⟩
    obtain ⟨c, hc⟩ := hc
    have hs' : ∀ j, Pol (r x j) (L (v, 0) (i.succAbove j)) := by
      intro j
      rw [← hH]
      exact hs j
    obtain ⟨t, s, _, ht, hd, hp', _⟩ :=
      pivot_perturb i (L (v, 0)) (L (0, a)) (r x) hs' c hc 0 a d
        (Or.inr ⟨rfl, had⟩)
    refine ⟨s, ⟨(v, 0) + t • ((0 : E), a), ?_, ?_⟩, hp'⟩
    · change v + t • (0 : E) ∈ C x ∧ Pol d (0 + t * a)
      exact ⟨by simpa using hv, hd⟩
    · rw [map_add, map_smul]
      exact ht
  have hb : ∀ x c, ∃ d s, R (x, d) s ∧ p s = q x ∧ b s = c := by
    intro x c
    obtain ⟨v, hv, hs⟩ := hq' x
    let a : ℝ := (if c then 1 else -1) / L (0, 1) i
    have ha' : a ≠ 0 := by
      apply div_ne_zero _ hi
      cases c <;> norm_num
    have hc : Pol c (L (0, a) i) := by
      have he : ((0 : E), a) = a • ((0 : E), (1 : ℝ)) := by ext <;> simp
      rw [he, map_smul, Pi.smul_apply, smul_eq_mul]
      change Pol c (((if c then (1 : ℝ) else -1) / L (0, 1) i) * L (0, 1) i)
      rw [div_mul_cancel₀ _ hi]
      cases c <;> norm_num [Pol]
    have hd : ∃ d, Pol d (g v) ∨ (g v = 0 ∧ Pol d a) := by
      by_cases hz : g v = 0
      · obtain ⟨d, hd⟩ := pol_exists ha'
        exact ⟨d, Or.inr ⟨hz, hd⟩⟩
      · obtain ⟨d, hd⟩ := pol_exists hz
        exact ⟨d, Or.inl hd⟩
    obtain ⟨d, hd⟩ := hd
    have hs' : ∀ j, Pol (q x j) (L (v, g v) (i.succAbove j)) := by
      intro j
      rw [← hG]
      exact hs j
    obtain ⟨t, s, _, ht, hd', hp', hb'⟩ :=
      pivot_perturb i (L (v, g v)) (L (0, a)) (q x) hs' c
        (Or.inr ⟨hg v, hc⟩) (g v) a d hd
    refine ⟨d, s, ⟨(v, g v) + t • ((0 : E), a), ?_, ?_⟩, hp', hb'⟩
    · change v + t • (0 : E) ∈ C x ∧ Pol d (g v + t * a)
      exact ⟨by simpa using hv, hd'⟩
    · rw [map_add, map_smul]
      exact ht
  exact prism_selection R p b hp r q hr hq ha hb

private noncomputable def appendCoordinate (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ((E × (Fin n → ℝ)) × ℝ) ≃ₗ[ℝ] (E × (Fin (n + 1) → ℝ)) where
  toFun x := (x.1.1, Fin.cons x.2 x.1.2)
  invFun y := ((y.1, fun i => y.2 i.succ), y.2 0)
  left_inv x := by
    rcases x with ⟨⟨v, w⟩, t⟩
    simp
  right_inv y := by
    rcases y with ⟨v, w⟩
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      cases i using Fin.cases <;> simp
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      cases i using Fin.cases <;> simp
  map_smul' a x := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      cases i using Fin.cases <;> simp

private def cubeCones {X E : Type*} (C : X → Set E) (k : ℕ) :
    X × (Fin k → Bool) → Set (E × (Fin k → ℝ)) :=
  fun x => {v | v.1 ∈ C x.1 ∧ Signed x.2 v.2}

private theorem fits_cube_product {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {C : X → Set E}
    (hC : Fits n C) (k : ℕ) : Fits (n + k) (cubeCones C k) := by
  induction k with
  | zero =>
    let e : E ≃ₗ[ℝ] E × (Fin 0 → ℝ) :=
      { toFun := fun v => (v, 0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun y => Prod.ext rfl (Subsingleton.elim _ _)
        map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
        map_smul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _) }
    apply fits_transport hC e Prod.fst
    · intro x y h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro y v hv
      exact ⟨hv, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hd : Module.finrank ℝ (E × (Fin k → ℝ)) = n + k := by
      simp [Module.finrank_prod, hn]
    let g : X × (Fin (k + 1) → Bool) → (X × (Fin k → Bool)) × Bool :=
      fun x => ((x.1, fun i => x.2 i.succ), x.2 0)
    have hg : Function.Injective g := by
      intro x y h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · have he := congrArg Prod.fst h₁
        exact he
      funext i
      cases i using Fin.cases with
      | zero => exact h₂
      | succ j =>
        have he := congrArg Prod.snd h₁
        exact congrFun he j
    apply fits_transport (fits_prism hd ih) (appendCoordinate E k) g hg
    intro y v hv
    refine ⟨hv.1.1, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa [appendCoordinate, g] using hv.2
    | succ j =>
      simpa [appendCoordinate, g] using hv.1.2 j

private theorem signed_fits (n : ℕ) :
    Fits n (fun s : Fin n → Bool => {v : Fin n → ℝ | Signed s v}) := by
  let C : Unit → Set (Fin 0 → ℝ) := fun _ => Set.univ
  have hC : Fits 0 C := by
    intro L
    refine ⟨fun _ => fun _ => false, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro x
    exact ⟨0, Set.mem_univ _, fun i => Fin.elim0 i⟩
  have hd : Module.finrank ℝ (Fin 0 → ℝ) = 0 := by simp
  have hh := fits_cube_product hd hC n
  rw [zero_add] at hh
  let e : ((Fin 0 → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := Prod.snd
      invFun := fun v => (0, v)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact fits_transport hh e (fun s => ((), s))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ hv => hv.2)

private theorem ordinary_orthant_matching {d : ℕ}
    (A B : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ))) :
    ∃ f : (Fin d → Bool) → (Fin d → Bool), Function.Injective f ∧
      ∀ s, (openOrthant A s ∩ openOrthant B (f s)).Nonempty := by
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  obtain ⟨L, hL⟩ := dual_coordinates hd A
  obtain ⟨M, hM⟩ := dual_coordinates hd B
  obtain ⟨f, hf, hm⟩ := signed_fits d (L.symm.trans M)
  refine ⟨f, hf, ?_⟩
  intro s
  obtain ⟨v, hv, hw⟩ := hm s
  refine ⟨L.symm v, ?_, ?_⟩
  · intro i
    change Pol (s i) (A i (L.symm v))
    rw [← hL, L.apply_symm_apply]
    exact hv i
  · intro i
    change Pol (f s i) (B i (L.symm v))
    rw [← hM]
    exact hw i

private theorem opposite_selection {d : ℕ} (hd : 1 ≤ d)
    (R : (Fin d → Bool) → (Fin d → Bool) → Prop)
    (hneg : ∀ s t, R s t → R (negSign s) (negSign t))
    (hmatch : ∃ f : (Fin d → Bool) → (Fin d → Bool),
      Function.Injective f ∧ ∀ s, R s (f s)) :
    ∃ e : (Fin d → Bool) ≃ (Fin d → Bool),
      (∀ s, R s (e s)) ∧ ∀ s, e (negSign s) = negSign (e s) := by
  classical
  obtain ⟨f, hf, hfm⟩ := hmatch
  let i : Fin d := ⟨0, hd⟩
  let H := {s : Fin d → Bool // s i = true}
  let rep : (Fin d → Bool) → H := fun s =>
    if h : s i = true then ⟨s, h⟩ else ⟨negSign s, by simp [negSign, h]⟩
  have rep_pos (s : Fin d → Bool) (h : s i = true) : (rep s).val = s := by
    simp [rep, h]
  have rep_neg (s : Fin d → Bool) (h : s i ≠ true) :
      (rep s).val = negSign s := by
    simp [rep, h]
  have rep_flip (s : Fin d → Bool) : rep (negSign s) = rep s := by
    apply Subtype.ext
    by_cases hs : s i = true
    · rw [rep_neg _ (by simp [negSign, hs]), rep_pos _ hs, negSign_involutive]
    · rw [rep_pos _ (by simp [negSign, hs]), rep_neg _ hs]
  let Q : H → H → Prop := fun s t => R s.val t.val ∨ R s.val (negSign t.val)
  have hQ : ∀ S : Finset H, ∀ W : Finset H,
      (∀ x ∈ S, ∀ y, Q x y → y ∈ W) → S.card ≤ W.card := by
    intro S W hW
    let U := S.image (fun x : H => x.val)
    let V := W.image (fun x : H => x.val)
    have hs : U.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hw : V.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hdis (T : Finset H) :
        Disjoint (T.image (fun x : H => x.val))
          ((T.image (fun x : H => x.val)).image negSign) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      have h := congrFun he i
      simp [negSign, x.property, w.property] at h
    have hsub : (U ∪ U.image negSign).image f ⊆ V ∪ V.image negSign := by
      intro z hz
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hz
      have hx : rep s ∈ S := by
        rcases Finset.mem_union.mp hs' with h | h
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
          have he : rep x.val = x := Subtype.ext (rep_pos _ x.property)
          rwa [he]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have he : rep x.val = x := Subtype.ext (rep_pos _ x.property)
          rwa [rep_flip, he]
      have hq : Q (rep s) (rep (f s)) := by
        unfold Q
        by_cases h₁ : s i = true
        · rw [rep_pos _ h₁]
          by_cases h₂ : f s i = true
          · rw [rep_pos _ h₂]
            exact Or.inl (hfm s)
          · rw [rep_neg _ h₂, negSign_involutive]
            exact Or.inr (hfm s)
        · rw [rep_neg _ h₁]
          by_cases h₂ : f s i = true
          · rw [rep_pos _ h₂]
            exact Or.inr (hneg _ _ (hfm s))
          · rw [rep_neg _ h₂]
            exact Or.inl (hneg _ _ (hfm s))
      have hy := hW _ hx _ hq
      have hv : (rep (f s)).val ∈ V := Finset.mem_image.mpr ⟨_, hy, rfl⟩
      by_cases h₂ : f s i = true
      · rw [rep_pos _ h₂] at hv
        exact Finset.mem_union_left _ hv
      · rw [rep_neg _ h₂] at hv
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_, hv, negSign_involutive _⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf,
      Finset.card_union_of_disjoint (hdis S),
      Finset.card_union_of_disjoint (hdis W),
      Finset.card_image_of_injective _ negSign_injective,
      Finset.card_image_of_injective _ negSign_injective, hs, hw] at hc
    omega
  obtain ⟨p, hp, hpQ⟩ := hall_selection Q hQ
  have hg : ∀ s : H, ∃ t, R s.val t ∧ rep t = p s := by
    intro s
    have he : rep (p s).val = p s := Subtype.ext (rep_pos _ (p s).property)
    rcases hpQ s with h | h
    · exact ⟨_, h, he⟩
    · exact ⟨_, h, (rep_flip _).trans he⟩
  choose g hgR hgrep using hg
  let F : (Fin d → Bool) → (Fin d → Bool) :=
    fun s => if s i then g (rep s) else negSign (g (rep s))
  have hF (s : Fin d → Bool) : R s (F s) := by
    by_cases hs : s i = true
    · have h := hgR (rep s)
      rw [rep_pos _ hs] at h
      simpa [F, hs] using h
    · have h := hneg _ _ (hgR (rep s))
      rw [rep_neg _ hs, negSign_involutive] at h
      simpa [F, hs] using h
  have hFp (s : Fin d → Bool) : rep (F s) = p (rep s) := by
    by_cases hs : s i = true
    · simp [F, hs, hgrep]
    · simp [F, hs, rep_flip, hgrep]
  have hFn (s : Fin d → Bool) : F (negSign s) = negSign (F s) := by
    by_cases hs : s i = true
    · simp [F, rep_flip, negSign, hs]
    · simp only [F, rep_flip]
      simp [negSign, hs, negSign_involutive]
  have hFi : Function.Injective F := by
    intro s t he
    have hr : rep s = rep t := hp (by rw [← hFp, ← hFp, he])
    by_cases hs : s i = true
    · by_cases ht : t i = true
      · exact (rep_pos _ hs).symm.trans
          ((congrArg Subtype.val hr).trans (rep_pos _ ht))
      · have hh : g (rep t) = negSign (g (rep t)) := by
          simpa [F, hs, ht, hr] using he
        have hh' := congrFun hh i
        cases h : g (rep t) i <;> simp [negSign, h] at hh'
    · by_cases ht : t i = true
      · have hh : negSign (g (rep t)) = g (rep t) := by
          simpa [F, hs, ht, hr] using he
        have hh' := congrFun hh i
        cases h : g (rep t) i <;> simp [negSign, h] at hh'
      · apply negSign_injective
        exact (rep_neg _ hs).symm.trans
          ((congrArg Subtype.val hr).trans (rep_neg _ ht))
  exact ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hFi), hF, hFn⟩

private theorem mem_openOrthant_neg {d : ℕ}
    {A : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ))}
    {s : Fin d → Bool} {v : Fin d → ℝ} (hv : v ∈ openOrthant A s) :
    -v ∈ openOrthant A (negSign s) := by
  intro i
  change Pol (!(s i)) (A i (-v))
  rw [map_neg]
  exact pol_neg (hv i)

private theorem orthant_matching {d : ℕ} (hd : 1 ≤ d)
    (A B : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ))) :
    ∃ e : (Fin d → Bool) ≃ (Fin d → Bool),
      (∀ s, (openOrthant A s ∩ openOrthant B (e s)).Nonempty) ∧
      (∀ s, e (negSign s) = negSign (e s)) := by
  apply opposite_selection hd
    (fun s t => (openOrthant A s ∩ openOrthant B t).Nonempty)
  · rintro s t ⟨v, hv, hw⟩
    exact ⟨-v, mem_openOrthant_neg hv, mem_openOrthant_neg hw⟩
  · exact ordinary_orthant_matching A B

private theorem cube_light {d : ℕ} {x v : Fin d → ℝ} (hx : x ∈ unitCube d)
    (hv : Signed (fun i => decide (x i = 0)) v) :
    IlluminatesBy (unitCube d) v x := by
  classical
  have he : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, x i + t * v i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hl : 0 ≤ x i := (hx i).1
    have hu : x i ≤ 1 := (hx i).2
    have hi := hv i
    have hc : Tendsto (fun t : ℝ => x i + t * v i) (𝓝[>] 0) (𝓝 (x i)) := by
      have hc : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
      simpa [ContinuousWithinAt] using
        (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    by_cases hz : x i = 0
    · have hv' : 0 < v i := by simpa [Pol, hz] using hi
      have hlt : x i < 1 := by linarith
      filter_upwards [self_mem_nhdsWithin, hc.eventually (isOpen_Iio.mem_nhds hlt)]
        with t ht ht'
      exact ⟨by rw [hz, zero_add]; exact mul_pos ht hv', ht'⟩
    · have hv' : v i < 0 := by simpa [Pol, hz] using hi
      have hgt : 0 < x i := lt_of_le_of_ne hl (Ne.symm hz)
      filter_upwards [self_mem_nhdsWithin, hc.eventually (isOpen_Ioi.mem_nhds hgt)]
        with t ht ht'
      exact ⟨ht', lt_of_lt_of_le (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hv')) hu⟩
  obtain ⟨t, ht, ht'⟩ := (eventually_pos_real.and (eventually_all.mpr he)).exists
  refine ⟨t, ht, ?_⟩
  rw [intrinsicInterior_unitCube]
  exact ht'

private theorem parallelotope_coordinates {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsParallelotope K) (hdim : affineDim K = d) :
    ∃ A : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ)),
      ∀ V : Set (Fin d → ℝ), (∀ s, ∃ v ∈ V, v ∈ openOrthant A s) → Illuminates K V := by
  classical
  unfold IsParallelotope at hK
  rw [hdim] at hK
  obtain ⟨e, he, hK⟩ := hK
  have hi : Function.Injective e.linear := by
    intro x y h
    have hx : e x = e 0 + e.linear x := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
    have hy : e y = e 0 + e.linear y := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd 0 y
    apply he
    rw [hx, hy, h]
  let L := LinearEquiv.ofBijective e.linear
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨A, hA⟩ := coordinates_dual L.symm
  refine ⟨A, ?_⟩
  intro V hV
  rw [← hK]
  intro x hx
  rw [intrinsicFrontier_image_of_injOn e he.injOn] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [intrinsicFrontier_eq_sdiff (isConvexBody_unitCube d).isClosed] at hy
  let s : Fin d → Bool := fun i => decide (y i = 0)
  obtain ⟨v, hv, hv'⟩ := hV s
  have hs : Signed s (L.symm v) := by
    intro i
    rw [← hA]
    exact hv' i
  have hlight := illuminatesBy_image_of_injOn_forward e he.injOn
    (cube_light hy.1 hs)
  have heq : e.linear (L.symm v) = v := L.apply_symm_apply v
  rw [heq] at hlight
  exact ⟨v, hv, hlight⟩

private theorem paired_directions {d : ℕ} (hd : 1 ≤ d)
    (A B : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ)))
    (e : (Fin d → Bool) ≃ (Fin d → Bool))
    (he : ∀ s, (openOrthant A s ∩ openOrthant B (e s)).Nonempty)
    (hne : ∀ s, e (negSign s) = negSign (e s)) :
    ∃ V : Finset (Fin d → ℝ), V.card = 2 ^ d ∧ (∀ v ∈ V, -v ∈ V) ∧
      (∀ s, ∃ v ∈ V, v ∈ openOrthant A s) ∧
      (∀ s, ∃ v ∈ V, v ∈ openOrthant B s) := by
  classical
  choose g hg using he
  let i : Fin d := ⟨0, hd⟩
  let f : (Fin d → Bool) → (Fin d → ℝ) :=
    fun s => if s i then g s else -g (negSign s)
  have hf : ∀ s, f s ∈ openOrthant A s ∩ openOrthant B (e s) := by
    intro s
    by_cases h : s i = true
    · simpa [f, h] using hg s
    · have h₁ := mem_openOrthant_neg (hg (negSign s)).1
      have h₂ := mem_openOrthant_neg (hg (negSign s)).2
      rw [negSign_involutive] at h₁
      rw [hne, negSign_involutive] at h₂
      simpa [f, h] using And.intro h₁ h₂
  have hfneg : ∀ s, f (negSign s) = -f s := by
    intro s
    by_cases h : s i = true
    · simp only [f, negSign_involutive]
      simp [negSign, h]
    · simp only [f, negSign_involutive]
      simp [negSign, h]
  have hinj : Function.Injective f := by
    intro s t h
    have hs := (hf s).1
    have ht := (hf t).1
    rw [h] at hs
    funext j
    exact pol_unique (hs j) (ht j)
  let V := Finset.univ.image f
  have hm : ∀ s, f s ∈ V := fun s =>
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rw [show V = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_fun]
  · intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    rw [← hfneg]
    exact hm _
  · exact fun s => ⟨f s, hm s, (hf s).1⟩
  · intro s
    obtain ⟨t, rfl⟩ := e.surjective s
    exact ⟨f t, hm t, (hf t).2⟩

/-- **Theorem 1.10 (`\label{thm:bases}`):** Opposite-respecting orthant matching of two bases
and simultaneous illumination of two parallelotopes by `2^d` opposite-paired directions. -/
theorem theorem_1_10_proof {d : ℕ} (hd : 1 ≤ d) :
    (∀ A B : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ)),
      ∃ e : (Fin d → Bool) ≃ (Fin d → Bool),
        (∀ s, (openOrthant A s ∩ openOrthant B (e s)).Nonempty) ∧
        (∀ s, e (negSign s) = negSign (e s))) ∧
    (∀ K₁ K₂ : Set (Fin d → ℝ),
      IsParallelotope K₁ → affineDim K₁ = d →
      IsParallelotope K₂ → affineDim K₂ = d →
      ∃ V : Finset (Fin d → ℝ),
        V.card = 2 ^ d ∧ (∀ v ∈ V, -v ∈ V) ∧
        Illuminates K₁ (V : Set (Fin d → ℝ)) ∧
        Illuminates K₂ (V : Set (Fin d → ℝ))) := by
  refine ⟨orthant_matching hd, ?_⟩
  intro K₁ K₂ h₁ hd₁ h₂ hd₂
  obtain ⟨A, hA⟩ := parallelotope_coordinates h₁ hd₁
  obtain ⟨B, hB⟩ := parallelotope_coordinates h₂ hd₂
  obtain ⟨e, he, hne⟩ := orthant_matching hd A B
  obtain ⟨V, hc, hn, hVA, hVB⟩ := paired_directions hd A B e he hne
  exact ⟨V, hc, hn, hA V hVA, hB V hVB⟩

private def lightCones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (X : Finset E) : X → Set (vectorSpan ℝ K) :=
  fun x => {v | IlluminatesBy K (v : E) (x : E)}

private theorem matching_iff_fits {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {X : Finset E} :
    AdmitsMatching K X ↔ Fits (affineDim K) (lightCones K X) := by
  classical
  constructor
  · intro h L
    obtain ⟨A, hA⟩ := coordinates_dual L
    obtain ⟨f, hf, hm⟩ := h A
    refine ⟨fun x => f x, ?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hf x.property y.property hxy)
    · intro x
      obtain ⟨v, ⟨hv, hs⟩, hi⟩ := hm x x.property
      refine ⟨⟨v, hv⟩, hi, ?_⟩
      intro i
      rw [← hA]
      exact hs i
  · intro h A
    obtain ⟨L, hL⟩ := dual_coordinates (E := vectorSpan ℝ K)
      (n := affineDim K) rfl A
    obtain ⟨f, hf, hm⟩ := h L
    let g : E → (Fin (affineDim K) → Bool) :=
      fun x => if hx : x ∈ X then f ⟨x, hx⟩ else fun _ => false
    refine ⟨g, ?_, ?_⟩
    · intro x hx y hy he
      have hx' : x ∈ X := hx
      have hy' : y ∈ X := hy
      have he' : f ⟨x, hx'⟩ = f ⟨y, hy'⟩ := by simpa [g, hx', hy'] using he
      exact congrArg Subtype.val (hf he')
    · intro x hx
      obtain ⟨v, hv, hs⟩ := hm ⟨x, hx⟩
      refine ⟨v, ⟨v.property, ?_⟩, hv⟩
      intro i
      change Pol (g x i) (A i v)
      rw [← hL]
      simpa [g, hx] using hs i

private theorem coordinate_edge_count {n : ℕ} (I : Finset (Fin n))
    (W : Finset (Fin n → Bool)) (hne : W.Nonempty)
    (hedge : ∀ i ∈ I, ∃ s ∈ W, ∃ t ∈ W,
      s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j) :
    I.card < W.card := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty => simpa using Finset.card_pos.mpr hne
  | @insert i I hi ih =>
    let f : (Fin n → Bool) → (Fin n → Bool) :=
      fun s j => if j = i then false else s j
    obtain ⟨s, hs, t, ht, hst, he⟩ := hedge i (Finset.mem_insert_self _ _)
    have hft : f s = f t := by
      funext j
      by_cases hj : j = i
      · simp [f, hj]
      · simp [f, hj, he j hj]
    have hlt : (W.image f).card < W.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro h
      have hinj := Finset.card_image_iff.mp h
      exact hst (congrFun (hinj hs ht hft) i)
    have hne' : (W.image f).Nonempty :=
      ⟨f s, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
    have he' : ∀ j ∈ I, ∃ s ∈ W.image f, ∃ t ∈ W.image f,
        s j ≠ t j ∧ ∀ k, k ≠ j → s k = t k := by
      intro j hj
      have hji : j ≠ i := by
        intro h
        exact hi (h ▸ hj)
      obtain ⟨a, ha, b, hb, hab, hk⟩ := hedge j (Finset.mem_insert_of_mem hj)
      refine ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        f b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
      · simpa [f, hji] using hab
      · intro k hkj
        by_cases hki : k = i
        · simp [f, hki]
        · simp [f, hki, hk k hkj]
    have hcard := ih (W.image f) hne' he'
    rw [Finset.card_insert_of_notMem hi]
    omega

private def WeakPattern {n : ℕ} (x y : Fin n → ℝ) (s : Fin n → Bool) : Prop :=
  ∀ i, y i = x i ∨ Pol (s i) (y i - x i)

private theorem weak_pattern_exists {n : ℕ} (x y : Fin n → ℝ) :
    ∃ s, WeakPattern x y s := by
  classical
  refine ⟨fun i => decide (x i < y i), ?_⟩
  intro i
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · right
    simp [Pol, h, sub_pos.mpr h]
  · exact Or.inl h.symm
  · right
    simp [Pol, not_lt.mpr h.le, sub_neg.mpr h]

private theorem weak_pattern_edge {n : ℕ} {x y : Fin n → ℝ} {i : Fin n}
    (hi : y i = x i) :
    ∃ s t, WeakPattern x y s ∧ WeakPattern x y t ∧
      s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j := by
  classical
  obtain ⟨r, hr⟩ := weak_pattern_exists x y
  let s := Function.update r i false
  let t := Function.update r i true
  refine ⟨s, t, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · exact Or.inl (h.symm ▸ hi)
    · simpa [s, h] using hr j
  · intro j
    by_cases h : j = i
    · exact Or.inl (h.symm ▸ hi)
    · simpa [t, h] using hr j
  · simp [s, t]
  · intro j h
    simp [s, t, h]

private theorem weak_pattern_realized {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {n : ℕ} (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ))
    {x y : E} (hx : x ∈ K) (hy : y ∈ intrinsicInterior ℝ K)
    (hxy : y - x ∈ vectorSpan ℝ K) {s : Fin n → Bool}
    (hs : ∀ i, L ⟨y - x, hxy⟩ i = 0 ∨ Pol (s i) (L ⟨y - x, hxy⟩ i)) :
    ∃ v : vectorSpan ℝ K, IlluminatesBy K (v : E) x ∧ Signed s (L v) := by
  let u : vectorSpan ℝ K := ⟨y - x, hxy⟩
  let a : Fin n → ℝ := fun i => if s i then 1 else -1
  let w := L.symm a
  have hw : ∀ i, Pol (s i) (L w i) := by
    intro i
    rw [show L w = a from L.apply_symm_apply a]
    cases h : s i <;> norm_num [a, h, Pol]
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, Signed s (L u + t • L w) := by
    apply signed_eventually
    intro i
    rcases hs i with h | h
    · exact Or.inr ⟨h, hw i⟩
    · exact Or.inl h
  obtain ⟨δ, hδ, hmem⟩ :=
    exists_pos_forall_add_smul_mem_intrinsicInterior hy w.property
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hδ)
  obtain ⟨t, ht, ht', hs'⟩ :=
    (eventually_pos_real.and (hsmall.and he)).exists
  have ht0 : 0 < t := ht
  have hy' := hmem t (by rwa [abs_of_pos ht0])
  refine ⟨u + t • w, ?_, ?_⟩
  · have heq : ((u + t • w : vectorSpan ℝ K) : E) = (y + t • (w : E)) - x := by
      change (y - x) + t • (w : E) = _
      abel
    rw [heq]
    exact illuminatesBy_of_mem_intrinsicInterior hy'
  · rw [map_add, map_smul]
    exact hs'

private noncomputable def varyingCoords {α : Type*} {n : ℕ}
    (u : α → Fin n → ℝ) (S : Finset α) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter (fun i => ∃ x ∈ S, ∃ y ∈ S, u x i ≠ u y i)

private theorem weak_pattern_hall {α : Type*} {n : ℕ}
    (u : α → Fin n → ℝ) (T : Set (Fin n → ℝ)) (hne : T.Nonempty)
    (hbetween : ∀ x y : α, ∀ i, u x i < u y i →
      ∃ z ∈ T, u x i < z i ∧ z i < u y i)
    (hcross : ∀ x : α, ∀ i, ∀ p ∈ T, ∀ q ∈ T, p i < u x i → u x i < q i →
      ∃ z ∈ T, z i = u x i)
    (hdim : ∀ S : Finset α, S.card ≤ (varyingCoords u S).card + 1)
    (S : Finset α) (W : Finset (Fin n → Bool))
    (hW : ∀ x ∈ S, ∀ s, (∃ y ∈ T, WeakPattern (u x) y s) → s ∈ W) :
    S.card ≤ W.card := by
  classical
  induction S using Finset.strongInductionOn generalizing W
  · rename_i S ih
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      obtain ⟨p, hp⟩ := hne
      obtain ⟨s, hsp⟩ := weak_pattern_exists (u a) p
      have hw : W.Nonempty := ⟨s, hW a ha s ⟨p, hp, hsp⟩⟩
      by_cases hedge : ∀ i ∈ varyingCoords u S, ∃ s ∈ W, ∃ t ∈ W,
          s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j
      · have hcard := coordinate_edge_count _ W hw hedge
        exact le_trans (hdim S) hcard
      · obtain ⟨i, hi'⟩ := not_forall.mp hedge
        obtain ⟨hi, hno⟩ := not_imp.mp hi'
        have hz : ∀ x ∈ S, ∀ z ∈ T, z i ≠ u x i := by
          intro x hx z hz he
          obtain ⟨s, t, hs', ht', hst, he'⟩ := weak_pattern_edge he
          exact hno ⟨s, hW x hx s ⟨z, hz, hs'⟩, t,
            hW x hx t ⟨z, hz, ht'⟩, hst, he'⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hi).2
        have hsep : ∃ z ∈ T, (∃ x ∈ S, u x i < z i) ∧
            (∃ y ∈ S, z i < u y i) := by
          rcases lt_or_gt_of_ne hxy with h | h
          · obtain ⟨z, hz', h₁, h₂⟩ := hbetween x y i h
            exact ⟨z, hz', ⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩
          · obtain ⟨z, hz', h₁, h₂⟩ := hbetween y x i h
            exact ⟨z, hz', ⟨y, hy, h₁⟩, ⟨x, hx, h₂⟩⟩
        obtain ⟨z, hz', ⟨x₀, hx₀, h₀⟩, ⟨x₁, hx₁, h₁⟩⟩ := hsep
        let S₀ := S.filter (fun x => u x i < z i)
        let S₁ := S.filter (fun x => ¬u x i < z i)
        let W₀ := W.filter (fun s => s i = true)
        let W₁ := W.filter (fun s => ¬s i = true)
        have hss₀ : S₀ ⊂ S := by
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro h
          exact (not_lt.mpr h₁.le) (Finset.mem_filter.mp (h hx₁)).2
        have hss₁ : S₁ ⊂ S := by
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro h
          exact (Finset.mem_filter.mp (h hx₀)).2 h₀
        have hc₀ : S₀.card ≤ W₀.card := by
          apply ih S₀ hss₀ W₀
          rintro x hx s ⟨q, hq, hqs⟩
          obtain ⟨hx, hxz⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hW x hx s ⟨q, hq, hqs⟩, ?_⟩
          have hlt : u x i < q i := by
            rcases lt_or_gt_of_ne (hz x hx q hq) with h | h
            · obtain ⟨w, hw', he⟩ := hcross x i q hq z hz' h hxz
              exact False.elim (hz x hx w hw' he)
            · exact h
          have hpol := (hqs i).resolve_left (hz x hx q hq)
          exact pol_unique hpol (show Pol true (q i - u x i) from sub_pos.mpr hlt)
        have hc₁ : S₁.card ≤ W₁.card := by
          apply ih S₁ hss₁ W₁
          rintro x hx s ⟨q, hq, hqs⟩
          obtain ⟨hx, hxz⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hW x hx s ⟨q, hq, hqs⟩, ?_⟩
          have hzx : z i < u x i :=
            lt_of_le_of_ne (not_lt.mp hxz) (hz x hx z hz')
          have hlt : q i < u x i := by
            rcases lt_or_gt_of_ne (hz x hx q hq) with h | h
            · exact h
            · obtain ⟨w, hw', he⟩ := hcross x i z hz' q hq hzx h
              exact False.elim (hz x hx w hw' he)
          have hpol := (hqs i).resolve_left (hz x hx q hq)
          have hh := pol_unique hpol (show Pol false (q i - u x i) from sub_neg.mpr hlt)
          simp [hh]
        have hS : S₀.card + S₁.card = S.card :=
          Finset.card_filter_add_card_filter_not (fun x => u x i < z i)
        have hWW : W₀.card + W₁.card = W.card :=
          Finset.card_filter_add_card_filter_not (fun s : Fin n → Bool => s i = true)
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

private theorem independent_coordinate_rank {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {X : Finset E}
    (hind : AffineIndependent ℝ (fun x : X => (x : E)))
    {n : ℕ} (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ))
    (u : X → Fin n → ℝ)
    (hu : ∀ x y : X, ((L.symm (u x - u y) : vectorSpan ℝ K) : E) =
      (x : E) - (y : E))
    (S : Finset X) :
    S.card ≤ (varyingCoords u S).card + 1 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    let T := S.erase a
    let I := varyingCoords u S
    let g : T → {x : X // x ≠ a} :=
      fun x => ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
    have hg : Function.Injective g := by
      intro x y h
      have he := congrArg Subtype.val h
      exact Subtype.ext he
    have hlin :=
      (affineIndependent_iff_linearIndependent_vsub (k := ℝ)
        (fun x : X => (x : E)) a).mp hind
    let D : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v i => if hi : i ∈ I then v ⟨i, hi⟩ else 0
        map_add' := by
          intro v w
          funext i
          by_cases hi : i ∈ I <;> simp [hi]
        map_smul' := by
          intro c v
          funext i
          by_cases hi : i ∈ I <;> simp [hi] }
    let F : (I → ℝ) →ₗ[ℝ] E :=
      (vectorSpan ℝ K).subtype.comp (L.symm.toLinearMap.comp D)
    let v : T → I → ℝ := fun x i => u x.val i.val - u a i.val
    have hD : ∀ x : T, D (v x) = u x.val - u a := by
      intro x
      funext i
      by_cases hi : i ∈ I
      · simp [D, v, hi]
      · have he : u x.val i = u a i := by
          by_contra h
          exact hi (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x.val, (Finset.mem_erase.mp x.property).2,
              a, ha, h⟩)
        simp [D, hi, he]
    have hF : F ∘ v = fun x : T => (x.val : E) - (a : E) := by
      funext x
      change ((L.symm (D (v x)) : vectorSpan ℝ K) : E) = _
      rw [hD, hu]
    have hli : LinearIndependent ℝ (F ∘ v) := by
      rw [hF]
      exact hlin.comp g hg
    have hv : LinearIndependent ℝ v := hli.of_comp F
    have hc : T.card ≤ I.card := by
      simpa using hv.fintype_card_le_finrank
    have hT : T.card = S.card - 1 := Finset.card_erase_of_mem ha
    change S.card ≤ I.card + 1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private theorem interior_coordinate_interpolation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K)
    {n : ℕ} (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ))
    (p : E → Fin n → ℝ)
    (hp : ∀ x ∈ K, ∀ y ∈ K,
      ((L.symm (p y - p x) : vectorSpan ℝ K) : E) = y - x)
    (i : Fin n) {x y : E} (hx : x ∈ K) (hy : y ∈ intrinsicInterior ℝ K)
    (a : ℝ) (ha : (p x i < a ∧ a < p y i) ∨ (p y i < a ∧ a < p x i)) :
    ∃ z ∈ intrinsicInterior ℝ K, p z i = a := by
  have hyK : y ∈ K := intrinsicInterior_subset hy
  let t := (a - p x i) / (p y i - p x i)
  have ht : 0 < t := by
    unfold t
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have ht' : t ≤ 1 := by
    unfold t
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (div_le_iff₀ (by linarith : 0 < p y i - p x i)).mpr (by linarith)
    · exact (div_le_iff_of_neg (by linarith : p y i - p x i < 0)).mpr (by linarith)
  let z := x + t • (y - x)
  have hz : z ∈ intrinsicInterior ℝ K := by
    apply illuminatesBy_mono hK.1 hx (s := 1) (by norm_num) _ ht ht'
    simpa using hy
  have hzK : z ∈ K := intrinsicInterior_subset hz
  have he : p z - p x = t • (p y - p x) := by
    apply L.symm.injective
    rw [map_smul]
    apply Subtype.ext
    change ((L.symm (p z - p x) : vectorSpan ℝ K) : E) =
      t • ((L.symm (p y - p x) : vectorSpan ℝ K) : E)
    rw [hp x hx z hzK, hp x hx y hyK]
    simp [z]
  have he' := congrFun he i
  change p z i - p x i = t * (p y i - p x i) at he'
  have hne : p y i - p x i ≠ 0 := by
    rcases ha with h | h <;> linarith
  have ht'' : t * (p y i - p x i) = a - p x i := div_mul_cancel₀ _ hne
  exact ⟨z, hz, by linarith⟩

/-- **Lemma 3.1 (`\label{lem:tree}`):** Any affinely independent finite subset `X` of a convex
body `K` admits a matching in `K`. -/
theorem lemma_3_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {X : Finset E} (hXK : (X : Set E) ⊆ K)
    (hind : AffineIndependent ℝ (fun x : X => (x : E))) :
    AdmitsMatching K X := by
  classical
  rw [matching_iff_fits]
  intro L
  obtain ⟨o, ho⟩ := hK.2.2
  have hsub : ∀ x ∈ K, ∀ y ∈ K, y - x ∈ vectorSpan ℝ K := by
    intro x hx y hy
    exact sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hy) (subset_affineSpan ℝ K hx)
  let p : E → Fin (affineDim K) → ℝ :=
    fun x => if hx : x ∈ K then L ⟨x - o, hsub o ho x hx⟩ else 0
  have hp : ∀ x ∈ K, ∀ y ∈ K,
      ((L.symm (p y - p x) : vectorSpan ℝ K) : E) = y - x := by
    intro x hx y hy
    simp only [p, dif_pos hx, dif_pos hy, map_sub, L.symm_apply_apply,
      Submodule.coe_sub]
    abel
  let u : X → Fin (affineDim K) → ℝ := fun x => p x
  let T := p '' intrinsicInterior ℝ K
  have hT : T.Nonempty := hK.intrinsicInterior_nonempty.image p
  have hbetween : ∀ x y : X, ∀ i, u x i < u y i →
      ∃ z ∈ T, u x i < z i ∧ z i < u y i := by
    intro x y i hxy
    let a := (u x i + u y i) / 2
    have hxa : p x i < a := by
      change u x i < (u x i + u y i) / 2
      linarith
    have hay : a < p y i := by
      change (u x i + u y i) / 2 < u y i
      linarith
    obtain ⟨z, hz⟩ := hK.intrinsicInterior_nonempty
    have hex : ∃ w ∈ intrinsicInterior ℝ K, p w i = a := by
      rcases lt_trichotomy (p z i) a with h | h | h
      · exact interior_coordinate_interpolation hK L p hp i
          (hXK y.property) hz a (Or.inr ⟨h, hay⟩)
      · exact ⟨z, hz, h⟩
      · exact interior_coordinate_interpolation hK L p hp i
          (hXK x.property) hz a (Or.inl ⟨hxa, h⟩)
    obtain ⟨w, hw, he⟩ := hex
    refine ⟨p w, ⟨w, hw, rfl⟩, ?_⟩
    rw [he]
    exact ⟨hxa, hay⟩
  have hcross : ∀ x : X, ∀ i, ∀ a ∈ T, ∀ b ∈ T,
      a i < u x i → u x i < b i → ∃ z ∈ T, z i = u x i := by
    rintro x i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h₁ h₂
    obtain ⟨z, hz, he⟩ := interior_coordinate_interpolation hK L p hp i
      (intrinsicInterior_subset ha) hb (u x i) (Or.inl ⟨h₁, h₂⟩)
    exact ⟨p z, ⟨z, hz, rfl⟩, he⟩
  have hdim := independent_coordinate_rank hind L u
    (fun x y => hp y (hXK y.property) x (hXK x.property))
  let R : X → (Fin (affineDim K) → Bool) → Prop :=
    fun x s => ∃ y ∈ T, WeakPattern (u x) y s
  obtain ⟨f, hf, hm⟩ := hall_selection R
    (fun S W hW => weak_pattern_hall u T hT hbetween hcross hdim S W hW)
  refine ⟨f, hf, ?_⟩
  intro x
  obtain ⟨_, ⟨y, hy, rfl⟩, hs⟩ := hm x
  have hx := hXK x.property
  have hyK : y ∈ K := intrinsicInterior_subset hy
  have hxy := hsub x hx y hyK
  have he : L ⟨y - (x : E), hxy⟩ = p y - p x := by
    apply L.symm.injective
    rw [L.symm_apply_apply]
    exact Subtype.ext (hp x hx y hyK).symm
  apply weak_pattern_realized L hx hy hxy
  intro i
  rw [he, Pi.sub_apply]
  rcases hs i with h | h
  · exact Or.inl (sub_eq_zero.mpr h)
  · exact Or.inr h

private def CubeNeighbors {n : ℕ} (s t : Fin n → Bool) : Prop :=
  ∃ i, ∀ j, j ≠ i → s j = t j

private def ProjectionBound {n : ℕ} (a b : ℕ)
    (W : Finset (Fin n → Bool)) : Prop :=
  ∀ (p : (Fin n → Bool) → (Fin a → Bool))
    (q : (Fin n → Bool) → (Fin b → Bool))
    (r : (Fin n → Bool) → Bool),
    (∀ s t, CubeNeighbors s t →
      (p s = p t ∧ q s = q t) ∨
      (p s = p t ∧ r s = r t) ∨
      (q s = q t ∧ r s = r t)) →
    (W.image p).card + (W.image q).card + (W.image r).card ≤ W.card + 2

private theorem projectionBound_insert {n a b : ℕ}
    {U : Finset (Fin n → Bool)} (hU : ProjectionBound a b U)
    {s t : Fin n → Bool} (hs : s ∈ U) (ht : t ∉ U)
    (hst : CubeNeighbors s t) :
    ProjectionBound a b (insert t U) := by
  classical
  intro p q r h
  have hc := hU p q r h
  have hstep := h s t hst
  have hp := Finset.card_insert_le (p t) (U.image p)
  have hq := Finset.card_insert_le (q t) (U.image q)
  have hr := Finset.card_insert_le (r t) (U.image r)
  have ep (he : p s = p t) : insert (p t) (U.image p) = U.image p :=
    Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨s, hs, he⟩)
  have eq (he : q s = q t) : insert (q t) (U.image q) = U.image q :=
    Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨s, hs, he⟩)
  have er (he : r s = r t) : insert (r t) (U.image r) = U.image r :=
    Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨s, hs, he⟩)
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.card_insert_of_notMem ht]
  rcases hstep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [ep h₁, eq h₂]
    omega
  · rw [ep h₁, er h₂]
    omega
  · rw [eq h₁, er h₂]
    omega

private theorem projection_component {n : ℕ} (a b : ℕ)
    (W : Finset (Fin n → Bool)) (hW : W.Nonempty) :
    ∃ U ⊆ W, U.Nonempty ∧ ProjectionBound a b U ∧
      ∀ s ∈ U, ∀ t ∈ W, CubeNeighbors s t → t ∈ U := by
  classical
  let M := W.powerset.filter (fun U => U.Nonempty ∧ ProjectionBound a b U)
  have hm : M.Nonempty := by
    obtain ⟨s, hs⟩ := hW
    refine ⟨{s}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hs),
        Finset.singleton_nonempty _, ?_⟩⟩
    intro p q r _
    simp
  obtain ⟨U, hu, hmax⟩ := Finset.exists_max_image M Finset.card hm
  obtain ⟨huW, hu', hbound⟩ := Finset.mem_filter.mp hu
  have hsub := Finset.mem_powerset.mp huW
  refine ⟨U, hsub, hu', hbound, ?_⟩
  intro s hs t ht hst
  by_contra hnot
  have hi : insert t U ∈ M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.insert_nonempty _ _, projectionBound_insert hbound hs hnot hst⟩
    exact Finset.insert_subset ht hsub
  have hc := hmax _ hi
  rw [Finset.card_insert_of_notMem hnot] at hc
  omega

private theorem component_constant {n : ℕ}
    (R : (Fin n → Bool) → Prop)
    (hbridge : ∀ s t, R s → R t → ∀ i, s i ≠ t i →
      ∃ u v, R u ∧ R v ∧ CubeNeighbors u v ∧ u i = s i ∧ v i = t i ∧
        ∀ j, s j = t j → u j = s j ∧ v j = t j)
    (U : Finset (Fin n → Bool))
    (hU : ∀ s ∈ U, ∀ t, R t → CubeNeighbors s t → t ∈ U)
    (s t : Fin n → Bool) (hs : R s) (ht : R t) (hsU : s ∈ U) :
    t ∈ U := by
  classical
  have aux : ∀ D : Finset (Fin n), ∀ s t, R s → R t → s ∈ U →
      (∀ j, j ∉ D → s j = t j) → t ∈ U := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro s t _ _ hsU he
      have h : s = t := funext fun j => he j (by simp)
      rwa [← h]
    | @insert i D hi ih =>
      intro s t hs ht hsU he
      by_cases h : s i = t i
      · apply ih s t hs ht hsU
        intro j hj
        by_cases hji : j = i
        · rwa [hji]
        · exact he j (by simp [hji, hj])
      · obtain ⟨u, v, hu, hv, huv, hui, hvi, hkeep⟩ :=
          hbridge s t hs ht i h
        have huU : u ∈ U := by
          apply ih s u hs hu hsU
          intro j hj
          by_cases hji : j = i
          · rw [hji, hui]
          · exact (hkeep j (he j (by simp [hji, hj]))).1.symm
        have hvU := hU u huU v hv huv
        apply ih v t hv ht hvU
        intro j hj
        by_cases hji : j = i
        · rw [hji, hvi]
        · exact (hkeep j (he j (by simp [hji, hj]))).2
  exact aux Finset.univ s t hs ht hsU (by simp)

private theorem projection_hall {α : Type*} {n : ℕ} (a b : ℕ)
    (R : α → (Fin n → Bool) → Prop)
    (hbridge : ∀ x s t, R x s → R x t → ∀ i, s i ≠ t i →
      ∃ u v, R x u ∧ R x v ∧ CubeNeighbors u v ∧ u i = s i ∧ v i = t i ∧
        ∀ j, s j = t j → u j = s j ∧ v j = t j)
    (hbound : ∀ (S : Finset α) (W : Finset (Fin n → Bool)),
      (∀ x ∈ S, ∀ s, R x s → s ∈ W) →
      ProjectionBound a b W → S.card ≤ W.card)
    (S : Finset α) (W : Finset (Fin n → Bool))
    (hW : ∀ x ∈ S, ∀ s, R x s → s ∈ W) :
    S.card ≤ W.card := by
  classical
  induction W using Finset.strongInductionOn generalizing S
  · rename_i W ih
    by_cases hw : W.Nonempty
    · obtain ⟨U, hsub, hu, hb, hclosed⟩ := projection_component a b W hw
      let T := S.filter (fun x => ∃ s ∈ U, R x s)
      let T' := S.filter (fun x => ¬∃ s ∈ U, R x s)
      have hT : T.card ≤ U.card := by
        apply hbound T U _ hb
        intro x hx t ht
        obtain ⟨hxS, s, hs, hrs⟩ := Finset.mem_filter.mp hx
        exact component_constant (R x) (hbridge x) U
          (fun u hu v hv => hclosed u hu v (hW x hxS v hv))
          s t hrs ht hs
      have hss : W \ U ⊂ W := by
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro h
        obtain ⟨s, hs⟩ := hu
        exact (Finset.mem_sdiff.mp (h (hsub hs))).2 hs
      have hT' : T'.card ≤ (W \ U).card := by
        apply ih (W \ U) hss T'
        intro x hx s hs
        obtain ⟨hxS, hxU⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_sdiff.mpr ⟨hW x hxS s hs, fun h => hxU ⟨s, h, hs⟩⟩
      have he : T.card + T'.card = S.card :=
        Finset.card_filter_add_card_filter_not (fun x => ∃ s ∈ U, R x s)
      have hu' := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hsub] at hT'
      omega
    · apply hbound S W hW
      rw [Finset.not_nonempty_iff_eq_empty.mp hw]
      intro p q r _
      simp

private def LightPattern {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {n : ℕ}
    (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ)) (x : E) (s : Fin n → Bool) : Prop :=
  ∃ v : vectorSpan ℝ K, IlluminatesBy K (v : E) x ∧ Signed s (L v)

private theorem lightPattern_of_endpoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {n : ℕ}
    (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ)) {x : E} (hx : x ∈ K)
    (u : vectorSpan ℝ K) (hu : x + (u : E) ∈ intrinsicInterior ℝ K)
    (s : Fin n → Bool) (hs : ∀ i, L u i = 0 ∨ Pol (s i) (L u i)) :
    LightPattern L x s := by
  have he : x + (u : E) - x = (u : E) := by abel
  have hm : x + (u : E) - x ∈ vectorSpan ℝ K := he.symm ▸ u.property
  have he' : (⟨x + (u : E) - x, hm⟩ : vectorSpan ℝ K) = u :=
    Subtype.ext he
  apply weak_pattern_realized L hx hu hm
  rw [he']
  exact hs

private theorem pol_smul_pos {c : Bool} {a t : ℝ}
    (ha : Pol c a) (ht : 0 < t) : Pol c (t * a) := by
  cases c
  · exact mul_neg_of_pos_of_neg ht ha
  · exact mul_pos ht ha

private theorem pol_segment {c : Bool} {a b t : ℝ}
    (ha : Pol c a) (hb : Pol c b) (ht : 0 < t) (ht' : t ≤ 1) :
    Pol c (a + t * (b - a)) := by
  rw [show a + t * (b - a) = (1 - t) * a + t * b by ring]
  cases c
  · exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (show a < 0 from ha).le)
      (mul_neg_of_pos_of_neg ht hb)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (show 0 < a from ha).le)
      (mul_pos ht hb)

set_option maxHeartbeats 800000 in
private theorem lightPattern_bridge {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {n : ℕ}
    (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ)) {x : E} (hx : x ∈ K)
    (s t : Fin n → Bool) (hs : LightPattern L x s) (ht : LightPattern L x t)
    (i : Fin n) (hi : s i ≠ t i) :
    ∃ u v, LightPattern L x u ∧ LightPattern L x v ∧ CubeNeighbors u v ∧
      u i = s i ∧ v i = t i ∧ ∀ j, s j = t j → u j = s j ∧ v j = t j := by
  classical
  obtain ⟨v, ⟨a, ha, hva⟩, hvs⟩ := hs
  obtain ⟨w, ⟨b, hb, hwb⟩, hwt⟩ := ht
  let V := a • v
  let W := b • w
  have hV : x + (V : E) ∈ intrinsicInterior ℝ K := hva
  have hW : x + (W : E) ∈ intrinsicInterior ℝ K := hwb
  have hVs : Signed s (L V) := by
    intro j
    simp only [V, map_smul, Pi.smul_apply, smul_eq_mul]
    exact pol_smul_pos (hvs j) ha
  have hWt : Signed t (L W) := by
    intro j
    simp only [W, map_smul, Pi.smul_apply, smul_eq_mul]
    exact pol_smul_pos (hwt j) hb
  let f : ℝ → ℝ := fun r => L V i + r * (L W i - L V i)
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = L V i := by simp [f]
  have hf₁ : f 1 = L W i := by unfold f; ring
  have hcross : (f 0 ≤ 0 ∧ 0 ≤ f 1) ∨ (f 1 ≤ 0 ∧ 0 ≤ f 0) := by
    rw [hf₀, hf₁]
    have hv := hVs i
    have hw := hWt i
    cases h₁ : s i <;> cases h₂ : t i <;>
      simp [h₁, h₂, Pol] at hi hv hw <;> first
        | exact Or.inl ⟨hv.le, hw.le⟩
        | exact Or.inr ⟨hw.le, hv.le⟩
  have hzero : ∃ r ∈ Set.Icc (0 : ℝ) 1, f r = 0 := by
    rcases hcross with h | h
    · exact intermediate_value_Icc zero_le_one hf.continuousOn h
    · exact intermediate_value_Icc' zero_le_one hf.continuousOn h
  obtain ⟨r, hr, hr₀⟩ := hzero
  have hrpos : 0 < r := by
    apply lt_of_le_of_ne hr.1
    intro he
    exact pol_ne (hVs i) (hf₀.symm.trans (he.symm ▸ hr₀))
  let z := V + r • (W - V)
  have hz : x + (z : E) ∈ intrinsicInterior ℝ K := by
    have he : x + (z : E) =
        (x + (V : E)) + r • ((x + (W : E)) - (x + (V : E))) := by
      change x + ((V : E) + r • ((W : E) - (V : E))) = _
      rw [add_sub_add_left_eq_sub, add_assoc]
    rw [he]
    apply illuminatesBy_mono hK.1 (intrinsicInterior_subset hV)
      (s := 1) (by norm_num) _ hrpos hr.2
    simpa using hW
  have hzcoord : ∀ j, L z j = L V j + r * (L W j - L V j) := by
    intro j
    simp [z]
  have hzi : L z i = 0 := by rw [hzcoord]; exact hr₀
  obtain ⟨p, hp⟩ := weak_pattern_exists 0 (L z)
  have hp' : ∀ j, L z j = 0 ∨ Pol (p j) (L z j) := by
    intro j
    simpa using hp j
  have hkeep : ∀ j, s j = t j → p j = s j := by
    intro j he
    have hw := hWt j
    rw [← he] at hw
    have hpol : Pol (s j) (L z j) := by
      rw [hzcoord]
      exact pol_segment (hVs j) hw hrpos hr.2
    exact pol_unique ((hp' j).resolve_left (pol_ne hpol)) hpol
  have hu : ∀ c : Bool, LightPattern L x (Function.update p i c) := by
    intro c
    apply lightPattern_of_endpoint L hx z hz
    intro j
    by_cases hji : j = i
    · subst j
      exact Or.inl hzi
    · simpa [hji] using hp' j
  refine ⟨Function.update p i (s i), Function.update p i (t i),
    hu _, hu _, ⟨i, ?_⟩, by simp, by simp, ?_⟩
  · intro j hj
    simp [hj]
  · intro j he
    have hj : j ≠ i := by
      intro h
      subst j
      exact hi he
    simp [hj, hkeep j he, he]

private theorem lift_endpoint_pattern {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {n : ℕ}
    (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ)) {x : E} (hx : x ∈ K)
    (u : vectorSpan ℝ K) (hu : x + (u : E) ∈ K) :
    ∃ s, LightPattern L x s ∧ ∀ i c, Pol c (L u i) → s i = c := by
  classical
  obtain ⟨y, hy⟩ := hK.intrinsicInterior_nonempty
  have hyK : y ∈ K := intrinsicInterior_subset hy
  have hw : y - (x + (u : E)) ∈ vectorSpan ℝ K :=
    sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hyK) (subset_affineSpan ℝ K hu)
  let w : vectorSpan ℝ K := ⟨y - (x + (u : E)), hw⟩
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i c,
      Pol c (L u i) → Pol c (L (u + t • w) i) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro c
    by_cases hc : Pol c (L u i)
    · have h := pol_eventually (b := L w i) (Or.inl hc)
      filter_upwards [h] with t ht
      intro _
      simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht
    · exact Eventually.of_forall fun _ h => False.elim (hc h)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one)
  obtain ⟨t, ht, ht', hsign⟩ :=
    (eventually_pos_real.and (hsmall.and he)).exists
  let v := u + t • w
  have hv : x + (v : E) ∈ intrinsicInterior ℝ K := by
    change x + ((u : E) + t • (y - (x + (u : E)))) ∈ intrinsicInterior ℝ K
    rw [← add_assoc]
    apply illuminatesBy_mono hK.1 hu (s := 1) (by norm_num) _ ht ht'.le
    simpa using hy
  obtain ⟨s, hs⟩ := weak_pattern_exists 0 (L v)
  have hs' : ∀ i, L v i = 0 ∨ Pol (s i) (L v i) := by
    intro i
    simpa using hs i
  refine ⟨s, lightPattern_of_endpoint L hx v hv s hs', ?_⟩
  intro i c hc
  have hp : Pol c (L v i) := hsign i c hc
  exact pol_unique ((hs' i).resolve_left (pol_ne hp)) hp

private def spanInclusion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A K : Set E} (hAK : A ⊆ K) (v : vectorSpan ℝ A) : vectorSpan ℝ K :=
  ⟨v.val, (show vectorSpan ℝ A ≤ vectorSpan ℝ K by
    apply vectorSpan_mono
    exact hAK) v.property⟩

private theorem projected_matching_card {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K A : Set E} (hK : IsConvexBody K) (hAK : A ⊆ K)
    {X : Finset E} (hXA : (X : Set E) ⊆ A)
    (hMX : Fits (affineDim A) (lightCones A X))
    {n : ℕ} (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ))
    (σ : Fin (affineDim A) → Fin n)
    (H : vectorSpan ℝ A ≃ₗ[ℝ] (Fin (affineDim A) → ℝ))
    (hH : ∀ v j, H v j = L (spanInclusion hAK v) (σ j))
    (M : Finset E) (hM : M ⊆ X) (W : Finset (Fin n → Bool))
    (hW : ∀ x ∈ M, ∀ s, LightPattern L x s → s ∈ W) :
    M.card ≤ (W.image (fun s j => s (σ j))).card := by
  classical
  obtain ⟨f, hf, hm⟩ := hMX H
  let g : M → X := fun x => ⟨x.val, hM x.property⟩
  have hg : Function.Injective g := by
    intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  have hsub : Finset.univ.image (f ∘ g) ⊆ W.image (fun s j => s (σ j)) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, ⟨a, ha, hv⟩, hs⟩ := hm (g x)
    have hx : (x : E) ∈ K := hAK (hXA (hM x.property))
    let u := a • spanInclusion hAK v
    have hu : (x : E) + (u : E) ∈ K :=
      hAK (intrinsicInterior_subset hv)
    obtain ⟨s, hsl, hsp⟩ := lift_endpoint_pattern hK L hx u hu
    refine Finset.mem_image.mpr ⟨s, hW x x.property s hsl, ?_⟩
    funext j
    apply hsp
    simp only [u, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hH]
    exact pol_smul_pos (hs j) ha
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (hf.comp hg)] at hc
  simpa using hc

private theorem separate_coordinate_rows {D : Type*}
    [AddCommGroup D] [Module ℝ D] {n : ℕ}
    (F : Fin n → D →ₗ[ℝ] ℝ)
    (hF : ∀ v, (∀ i, F i v = 0) → v = 0)
    (P : Fin n → (D →ₗ[ℝ] ℝ) → Prop)
    (hP : ∀ i v, F i v ≠ 0 → ∃ g, P i g ∧ g v ≠ 0) :
    ∃ G : Fin n → D →ₗ[ℝ] ℝ,
      (∀ i, P i (G i) ∨ G i = 0) ∧
      ∀ v, (∀ i, G i v = 0) → v = 0 := by
  classical
  have aux : ∀ S : Finset (Fin n), ∃ G : Fin n → D →ₗ[ℝ] ℝ,
      (∀ i ∈ S, P i (G i) ∨ G i = 0) ∧
      (∀ i, i ∉ S → G i = F i) ∧
      ∀ v, (∀ i, G i v = 0) → v = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨F, by simp, fun _ _ => rfl, hF⟩
    | @insert i S hi ih =>
      obtain ⟨G, hg, he, hsep⟩ := ih
      have hnew : ∃ g : D →ₗ[ℝ] ℝ, (P i g ∨ g = 0) ∧
          ∀ w, (∀ j, j ≠ i → G j w = 0) → g w = 0 → w = 0 := by
        by_cases h : ∃ v, (∀ j, j ≠ i → G j v = 0) ∧ G i v ≠ 0
        · obtain ⟨v, hv, hvi⟩ := h
          have hfi : F i v ≠ 0 := by rwa [← he i hi]
          obtain ⟨g, hgi, hgv⟩ := hP i v hfi
          refine ⟨g, Or.inl hgi, ?_⟩
          intro w hw hgw
          have hz : G i v • w - G i w • v = 0 := by
            apply hsep
            intro j
            simp only [map_sub, map_smul, smul_eq_mul]
            by_cases hj : j = i
            · subst j
              ring
            · rw [hw j hj, hv j hj]
              ring
          have hh := congrArg g hz
          simp only [map_sub, map_smul, smul_eq_mul, hgw, map_zero,
            mul_zero, zero_sub, neg_eq_zero] at hh
          have hiw := (mul_eq_zero.mp hh).resolve_right hgv
          apply hsep w
          intro j
          by_cases hj : j = i
          · rwa [hj]
          · exact hw j hj
        · refine ⟨0, Or.inr rfl, ?_⟩
          intro w hw _
          apply hsep w
          intro j
          by_cases hj : j = i
          · subst j
            by_contra hn
            exact h ⟨w, hw, hn⟩
          · exact hw j hj
      obtain ⟨g, hgi, hgs⟩ := hnew
      refine ⟨Function.update G i g, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hgi
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa [hji] using hg j hj
      · intro j hj
        have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
        have hjS : j ∉ S := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
        simpa [hji] using he j hjS
      · intro w hw
        apply hgs w
        · intro j hj
          simpa [hj] using hw j
        · simpa using hw i
  obtain ⟨G, hg, _, hs⟩ := aux Finset.univ
  exact ⟨G, fun i => hg i (Finset.mem_univ _), hs⟩

set_option maxHeartbeats 800000 in
private theorem separating_coordinate_sublist {D : Type*}
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {n : ℕ} (F : D →ₗ[ℝ] (Fin n → ℝ)) (P : Fin n → Prop)
    (hF : ∀ v, (∀ i, P i → F v i = 0) → v = 0) :
    ∃ (σ : Fin (Module.finrank ℝ D) → Fin n)
      (H : D ≃ₗ[ℝ] (Fin (Module.finrank ℝ D) → ℝ)),
      (∀ j, P (σ j)) ∧ ∀ v j, H v j = F v (σ j) := by
  classical
  let I := Finset.univ.filter P
  let good : Finset (Fin n) → Prop :=
    fun S => ∀ v, (∀ i ∈ S, F v i = 0) → v = 0
  let M := I.powerset.filter good
  have hM : M.Nonempty := by
    refine ⟨I, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    intro v hv
    exact hF v fun i hi => hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image M Finset.card hM
  obtain ⟨hSI, hs⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hSI
  let G : D →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp F
  have hGi : Function.Injective G := by
    intro x y h
    apply sub_eq_zero.mp
    apply hs
    intro i hi
    have he : F x i = F y i := congrFun h ⟨i, hi⟩
    rw [map_sub, Pi.sub_apply, he, sub_self]
  have hunit : ∀ i : S, ∃ v, G v = fun j => if j = i then 1 else 0 := by
    intro i
    have hn : ¬good (S.erase i.val) := by
      intro h
      have hm : S.erase i.val ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans (Finset.erase_subset _ _) hsub), h⟩
      have hc := hmin _ hm
      exact (not_le.mpr (Finset.card_erase_lt_of_mem i.property)) hc
    unfold good at hn
    push_neg at hn
    obtain ⟨v, hv, hvne⟩ := hn
    have hvi : F v i.val ≠ 0 := by
      intro h
      apply hvne
      apply hs
      intro j hj
      by_cases he : j = i.val
      · rwa [he]
      · exact hv j (Finset.mem_erase.mpr ⟨he, hj⟩)
    refine ⟨(F v i.val)⁻¹ • v, ?_⟩
    funext j
    change F ((F v i.val)⁻¹ • v) j.val = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases he : j = i
    · subst j
      simp [hvi]
    · have hji : j.val ≠ i.val := fun h => he (Subtype.ext h)
      rw [hv _ (Finset.mem_erase.mpr ⟨hji, j.property⟩)]
      simp [he]
  have hGs : Function.Surjective G := by
    choose v hv using hunit
    intro y
    refine ⟨∑ i : S, y i • v i, ?_⟩
    funext j
    simp [map_sum, map_smul, Finset.sum_apply, hv]
  let e := LinearEquiv.ofBijective G ⟨hGi, hGs⟩
  have hc : Fintype.card S = Module.finrank ℝ D := by
    simpa using e.finrank_eq.symm
  let f := (Fintype.equivFinOfCardEq hc).symm
  let σ : Fin (Module.finrank ℝ D) → Fin n := fun j => (f j).val
  let H₀ : D →ₗ[ℝ] (Fin (Module.finrank ℝ D) → ℝ) :=
    LinearMap.pi fun j => (LinearMap.proj (σ j)).comp F
  have hHi : Function.Injective H₀ := by
    intro x y h
    apply hGi
    funext i
    obtain ⟨j, rfl⟩ := f.surjective i
    exact congrFun h j
  have hd : Module.finrank ℝ D =
      Module.finrank ℝ (Fin (Module.finrank ℝ D) → ℝ) := by simp
  let H := LinearEquiv.ofBijective H₀
    ⟨hHi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hHi⟩
  refine ⟨σ, H, ?_, fun _ _ => rfl⟩
  intro j
  exact (Finset.mem_filter.mp (hsub (f j).property)).2

private theorem join_sum_injective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E}
    (hdim : affineDim (convexHull ℝ (A ∪ B)) = affineDim A + affineDim B + 1)
    {x y : E} (hx : x ∈ A) (hy : y ∈ B) :
    ∀ (a : vectorSpan ℝ A) (b : vectorSpan ℝ B) (t : ℝ),
      (a : E) + (b : E) + t • (y - x) = 0 → a = 0 ∧ b = 0 ∧ t = 0 := by
  let D := (vectorSpan ℝ A × vectorSpan ℝ B) × ℝ
  let f : D →ₗ[ℝ] E :=
    { toFun := fun z => (z.1.1 : E) + (z.1.2 : E) + z.2 • (y - x)
      map_add' := by
        intro u v
        change ((u.1.1 : E) + (v.1.1 : E)) + ((u.1.2 : E) + (v.1.2 : E)) +
          (u.2 + v.2) • (y - x) =
          ((u.1.1 : E) + (u.1.2 : E) + u.2 • (y - x)) +
          ((v.1.1 : E) + (v.1.2 : E) + v.2 • (y - x))
        rw [add_smul]
        abel
      map_smul' := by
        intro c u
        change c • (u.1.1 : E) + c • (u.1.2 : E) + (c * u.2) • (y - x) =
          c • ((u.1.1 : E) + (u.1.2 : E) + u.2 • (y - x))
        rw [smul_add, smul_add, smul_smul] }
  let R := LinearMap.range f
  have hconv : Convex ℝ {z : E | z - x ∈ R} := by
    intro u hu v hv a b ha hb hab
    change a • u + b • v - x ∈ R
    have he : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      rw [smul_sub, smul_sub]
      have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      calc
        a • u + b • v - x = a • u + b • v - (a • x + b • x) := by rw [hxx]
        _ = _ := by abel
    rw [he]
    exact R.add_mem (R.smul_mem _ hu) (R.smul_mem _ hv)
  have hsub : A ∪ B ⊆ {z : E | z - x ∈ R} := by
    intro z hz
    change z - x ∈ LinearMap.range f
    rcases hz with hz | hz
    · have hz' : z - x ∈ vectorSpan ℝ A :=
        sub_mem_vectorSpan_of_mem_affineSpan
          (subset_affineSpan ℝ A hz) (subset_affineSpan ℝ A hx)
      refine ⟨((⟨z - x, hz'⟩, 0), 0), ?_⟩
      change z - x + (0 : E) + (0 : ℝ) • (y - x) = _
      simp
    · have hz' : z - y ∈ vectorSpan ℝ B :=
        sub_mem_vectorSpan_of_mem_affineSpan
          (subset_affineSpan ℝ B hz) (subset_affineSpan ℝ B hy)
      refine ⟨((0, ⟨z - y, hz'⟩), 1), ?_⟩
      change (0 : E) + (z - y) + (1 : ℝ) • (y - x) = _
      rw [zero_add, one_smul]
      abel
  have hh := convexHull_min hsub hconv
  have hle : vectorSpan ℝ (convexHull ℝ (A ∪ B)) ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change u - v ∈ R
    rw [show u - v = (u - x) - (v - x) by abel]
    exact R.sub_mem (hh hu) (hh hv)
  have hc := Submodule.finrank_mono hle
  change affineDim (convexHull ℝ (A ∪ B)) ≤ Module.finrank ℝ (LinearMap.range f) at hc
  rw [hdim] at hc
  have hd : Module.finrank ℝ D = affineDim A + affineDim B + 1 := by
    simp [D, affineDim, Module.finrank_prod]
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have hk : Module.finrank ℝ (LinearMap.ker f) = 0 := by omega
  have hi : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  intro a b t h
  have he : (((a, b), t) : D) = 0 := hi (h.trans (map_zero f).symm)
  have he₁ := congrArg Prod.fst he
  exact ⟨congrArg Prod.fst he₁, congrArg Prod.snd he₁, congrArg Prod.snd he⟩

set_option maxHeartbeats 1200000 in
private theorem split_three_blocks {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (F : U →ₗ[ℝ] (Fin n → ℝ)) (G : V →ₗ[ℝ] (Fin n → ℝ))
    (w : Fin n → ℝ)
    (h : ∀ u v (t : ℝ), F u + G v + t • w = 0 → u = 0 ∧ v = 0 ∧ t = 0) :
    ∃ (σ : Fin (Module.finrank ℝ U) → Fin n)
      (τ : Fin (Module.finrank ℝ V) → Fin n) (i : Fin n)
      (H : U ≃ₗ[ℝ] (Fin (Module.finrank ℝ U) → ℝ))
      (J : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)),
      (∀ u j, H u j = F u (σ j)) ∧
      (∀ v j, J v j = G v (τ j)) ∧
      (∀ j k, σ j ≠ τ k) ∧ (∀ j, σ j ≠ i) ∧ (∀ k, τ k ≠ i) ∧
      w i ≠ 0 := by
  classical
  let D := (U × V) × ℝ
  let a : Fin n → D →ₗ[ℝ] ℝ := fun i =>
    ((LinearMap.proj i).comp F).comp
      ((LinearMap.fst ℝ U V).comp (LinearMap.fst ℝ (U × V) ℝ))
  let b : Fin n → D →ₗ[ℝ] ℝ := fun i =>
    ((LinearMap.proj i).comp G).comp
      ((LinearMap.snd ℝ U V).comp (LinearMap.fst ℝ (U × V) ℝ))
  let c : Fin n → D →ₗ[ℝ] ℝ := fun i =>
    w i • (LinearMap.snd ℝ (U × V) ℝ)
  let m : Fin n → D →ₗ[ℝ] ℝ := fun i => a i + b i + c i
  have hm : ∀ z, (∀ i, m i z = 0) → z = 0 := by
    rintro ⟨⟨u, v⟩, t⟩ hz
    have he : F u + G v + t • w = 0 := by
      funext i
      have hi := hz i
      change F u i + G v i + w i * t = 0 at hi
      change F u i + G v i + t * w i = 0
      rwa [mul_comm]
    obtain ⟨hu, hv, ht⟩ := h u v t he
    subst u
    subst v
    subst t
    rfl
  let P : Fin n → (D →ₗ[ℝ] ℝ) → Prop :=
    fun i l => l = a i ∨ l = b i ∨ l = c i
  have hp : ∀ i z, m i z ≠ 0 → ∃ l, P i l ∧ l z ≠ 0 := by
    intro i z hz
    by_cases ha : a i z = 0
    · by_cases hb : b i z = 0
      · refine ⟨c i, Or.inr (Or.inr rfl), ?_⟩
        intro hc
        exact hz (by simp [m, ha, hb, hc])
      · exact ⟨b i, Or.inr (Or.inl rfl), hb⟩
    · exact ⟨a i, Or.inl rfl, ha⟩
  obtain ⟨M, hM, hsep⟩ := separate_coordinate_rows m hm P hp
  let A : Fin n → Prop := fun i => M i = a i
  let B : Fin n → Prop := fun i => ¬A i ∧ M i = b i
  have ha : ∀ u, (∀ i, A i → F u i = 0) → u = 0 := by
    intro u hu
    have he : (((u, (0 : V)), (0 : ℝ)) : D) = 0 := by
      apply hsep
      intro i
      rcases hM i with (h₁ | h₂ | h₃) | h₄
      · rw [h₁]
        exact hu i h₁
      · rw [h₂]
        change G 0 i = 0
        simp
      · rw [h₃]
        change w i * 0 = 0
        simp
      · rw [h₄]
        rfl
    have h₁ := congrArg Prod.fst he
    exact congrArg Prod.fst h₁
  have hb : ∀ v, (∀ i, B i → G v i = 0) → v = 0 := by
    intro v hv
    have he : ((((0 : U), v), (0 : ℝ)) : D) = 0 := by
      apply hsep
      intro i
      by_cases hi : A i
      · rw [show M i = a i from hi]
        change F 0 i = 0
        simp
      rcases hM i with (h₁ | h₂ | h₃) | h₄
      · exact False.elim (hi h₁)
      · rw [h₂]
        exact hv i ⟨hi, h₂⟩
      · rw [h₃]
        change w i * 0 = 0
        simp
      · rw [h₄]
        rfl
    have h₁ := congrArg Prod.fst he
    exact congrArg Prod.snd h₁
  obtain ⟨σ, H, hσ, hH⟩ := separating_coordinate_sublist F A ha
  obtain ⟨τ, J, hτ, hJ⟩ := separating_coordinate_sublist G B hb
  let z : D := ((0, 0), 1)
  have hex : ∃ i, M i z ≠ 0 := by
    by_contra! hn
    have he := hsep z hn
    have he' := congrArg Prod.snd he
    exact one_ne_zero (show (1 : ℝ) = 0 from he')
  obtain ⟨i, hi⟩ := hex
  have hia : ¬A i := by
    intro he
    apply hi
    rw [show M i = a i from he]
    change F 0 i = 0
    simp
  have hib : M i ≠ b i := by
    intro he
    apply hi
    rw [he]
    change G 0 i = 0
    simp
  have hwi : w i ≠ 0 := by
    intro hw
    apply hi
    rcases hM i with (h₁ | h₂ | h₃) | h₄
    · exact False.elim (hia h₁)
    · exact False.elim (hib h₂)
    · rw [h₃]
      change w i * 1 = 0
      simp [hw]
    · rw [h₄]
      rfl
  refine ⟨σ, τ, i, H, J, hH, hJ, ?_, ?_, ?_, hwi⟩
  · intro j k he
    exact (hτ k).1 (he ▸ hσ j)
  · intro j he
    exact hia (he ▸ hσ j)
  · intro k he
    have hk : B i := he ▸ hτ k
    exact hib hk.2

private theorem join_coordinate_blocks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K A B : Set E} (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hdim : affineDim (convexHull ℝ (A ∪ B)) = affineDim A + affineDim B + 1)
    {n : ℕ} (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin n → ℝ))
    {x y : E} (hx : x ∈ A) (hy : y ∈ B) (hw : y - x ∈ vectorSpan ℝ K) :
    ∃ (σ : Fin (affineDim A) → Fin n) (τ : Fin (affineDim B) → Fin n)
      (i : Fin n)
      (H : vectorSpan ℝ A ≃ₗ[ℝ] (Fin (affineDim A) → ℝ))
      (G : vectorSpan ℝ B ≃ₗ[ℝ] (Fin (affineDim B) → ℝ)),
      (∀ v j, H v j = L (spanInclusion hAK v) (σ j)) ∧
      (∀ v j, G v j = L (spanInclusion hBK v) (τ j)) ∧
      (∀ j k, σ j ≠ τ k) ∧ (∀ j, σ j ≠ i) ∧ (∀ k, τ k ≠ i) ∧
      L ⟨y - x, hw⟩ i ≠ 0 := by
  let f : vectorSpan ℝ A →ₗ[ℝ] vectorSpan ℝ K :=
    { toFun := spanInclusion hAK
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : vectorSpan ℝ B →ₗ[ℝ] vectorSpan ℝ K :=
    { toFun := spanInclusion hBK
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let w : vectorSpan ℝ K := ⟨y - x, hw⟩
  let F := L.toLinearMap.comp f
  let G := L.toLinearMap.comp g
  have hsep : ∀ a b (t : ℝ), F a + G b + t • L w = 0 →
      a = 0 ∧ b = 0 ∧ t = 0 := by
    intro a b t he
    have he' : f a + g b + t • w = 0 := by
      apply L.injective
      rw [map_add, map_add, map_smul, map_zero]
      exact he
    apply join_sum_injective hdim hx hy a b t
    exact congrArg Subtype.val he'
  exact split_three_blocks F G (L w) hsep

set_option maxHeartbeats 800000 in
private theorem join_hall_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    {K A B : Set E} (hK : IsConvexBody K) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hdim : affineDim (convexHull ℝ (A ∪ B)) = affineDim A + affineDim B + 1)
    {X Y : Finset E} (hXA : (X : Set E) ⊆ A) (hYB : (Y : Set E) ⊆ B)
    (hMX : Fits (affineDim A) (lightCones A X))
    (hMY : Fits (affineDim B) (lightCones B Y))
    (L : vectorSpan ℝ K ≃ₗ[ℝ] (Fin (affineDim K) → ℝ))
    (S : Finset ↥(X ∪ Y)) (W : Finset (Fin (affineDim K) → Bool))
    (hW : ∀ x ∈ S, ∀ s, (∃ v ∈ lightCones K (X ∪ Y) x, Signed s (L v)) → s ∈ W) :
    S.card ≤ W.card := by
  classical
  let R : ↥(X ∪ Y) → (Fin (affineDim K) → Bool) → Prop :=
    fun x s => LightPattern L (x : E) s
  have hxK : ∀ x : ↥(X ∪ Y), (x : E) ∈ K := by
    intro x
    rcases Finset.mem_union.mp x.property with h | h
    · exact hAK (hXA h)
    · exact hBK (hYB h)
  refine projection_hall (affineDim A) (affineDim B) R
    (fun x => lightPattern_bridge hK L (hxK x)) ?_ S W hW
  intro T V hV hbound
  let U := T.image (fun x : ↥(X ∪ Y) => (x : E))
  have hcard : U.card = T.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hU : U ⊆ X ∪ Y := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact x.property
  have hUV : ∀ z ∈ U, ∀ s, LightPattern L z s → s ∈ V := by
    intro z hz s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hV x hx s hs
  by_cases hne : T.Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hvne : V.Nonempty := by
      obtain ⟨s, hs, _⟩ := lift_endpoint_pattern hK L (hxK z)
        (0 : vectorSpan ℝ K) (by simpa using hxK z)
      exact ⟨s, hV z hz s hs⟩
    let M := U ∩ X
    let N := U ∩ Y
    have hMU : M ⊆ U := Finset.inter_subset_left
    have hNU : N ⊆ U := Finset.inter_subset_left
    have hMX' : M ⊆ X := Finset.inter_subset_right
    have hNY' : N ⊆ Y := Finset.inter_subset_right
    have hMN : U ⊆ M ∪ N := by
      intro u hu
      rcases Finset.mem_union.mp (hU hu) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, h⟩)
    have hsum : T.card ≤ M.card + N.card := by
      rw [← hcard]
      exact le_trans (Finset.card_le_card hMN) (Finset.card_union_le _ _)
    have hpickA : ∃ x ∈ A, M.Nonempty → x ∈ U := by
      by_cases hm : M.Nonempty
      · obtain ⟨x, hx⟩ := hm
        exact ⟨x, hXA (hMX' hx), fun _ => hMU hx⟩
      · obtain ⟨x, hx⟩ := hA.2.2
        exact ⟨x, hx, fun h => False.elim (hm h)⟩
    have hpickB : ∃ y ∈ B, N.Nonempty → y ∈ U := by
      by_cases hn : N.Nonempty
      · obtain ⟨y, hy⟩ := hn
        exact ⟨y, hYB (hNY' hy), fun _ => hNU hy⟩
      · obtain ⟨y, hy⟩ := hB.2.2
        exact ⟨y, hy, fun h => False.elim (hn h)⟩
    obtain ⟨x, hx, hxU⟩ := hpickA
    obtain ⟨y, hy, hyU⟩ := hpickB
    have hw : y - x ∈ vectorSpan ℝ K :=
      sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ K (hBK hy)) (subset_affineSpan ℝ K (hAK hx))
    obtain ⟨σ, τ, i, H, G, hH, hG, hστ, hσ, hτ, hi⟩ :=
      join_coordinate_blocks hAK hBK hdim L hx hy hw
    let p : (Fin (affineDim K) → Bool) → Fin (affineDim A) → Bool :=
      fun s j => s (σ j)
    let q : (Fin (affineDim K) → Bool) → Fin (affineDim B) → Bool :=
      fun s j => s (τ j)
    let r : (Fin (affineDim K) → Bool) → Bool := fun s => s i
    have hp : M.card ≤ (V.image p).card :=
      projected_matching_card hK hAK hXA hMX L σ H hH M hMX' V
        (fun x hx => hUV x (hMU hx))
    have hq : N.card ≤ (V.image q).card :=
      projected_matching_card hK hBK hYB hMY L τ G hG N hNY' V
        (fun y hy => hUV y (hNU hy))
    have hstep : ∀ s t, CubeNeighbors s t →
        (p s = p t ∧ q s = q t) ∨
        (p s = p t ∧ r s = r t) ∨
        (q s = q t ∧ r s = r t) := by
      rintro s t ⟨j, hj⟩
      by_cases hji : j = i
      · subst j
        exact Or.inl ⟨funext fun k => hj _ (hσ k), funext fun k => hj _ (hτ k)⟩
      have hr : r s = r t := hj _ (Ne.symm hji)
      by_cases hσj : ∃ k, σ k = j
      · obtain ⟨k, rfl⟩ := hσj
        exact Or.inr (Or.inr ⟨funext fun l => hj _ (Ne.symm (hστ k l)), hr⟩)
      · exact Or.inr (Or.inl ⟨funext fun k => hj _ (fun he => hσj ⟨k, he⟩), hr⟩)
    have hc := hbound p q r hstep
    have hp' : 0 < (V.image p).card :=
      Finset.card_pos.mpr (hvne.image p)
    have hq' : 0 < (V.image q).card :=
      Finset.card_pos.mpr (hvne.image q)
    have hr' : 0 < (V.image r).card :=
      Finset.card_pos.mpr (hvne.image r)
    by_cases hm : M.Nonempty
    · by_cases hn : N.Nonempty
      · let w : vectorSpan ℝ K := ⟨y - x, hw⟩
        have hxw : x + (w : E) ∈ K := by
          change x + (y - x) ∈ K
          rw [show x + (y - x) = y by abel]
          exact hBK hy
        have hyw : y + ((-w : vectorSpan ℝ K) : E) ∈ K := by
          change y + -(y - x) ∈ K
          rw [show y + -(y - x) = x by abel]
          exact hAK hx
        obtain ⟨s, hs, hsp⟩ := lift_endpoint_pattern hK L (hAK hx) w hxw
        obtain ⟨t, ht, htp⟩ := lift_endpoint_pattern hK L (hBK hy) (-w) hyw
        obtain ⟨c, hcw⟩ := pol_exists hi
        have hsi : r s = c := hsp i c hcw
        have hti : r t = !c := by
          apply htp
          rw [map_neg, Pi.neg_apply]
          exact pol_neg hcw
        have hsV : r s ∈ V.image r :=
          Finset.mem_image.mpr ⟨s, hUV x (hxU hm) s hs, rfl⟩
        have htV : r t ∈ V.image r :=
          Finset.mem_image.mpr ⟨t, hUV y (hyU hn) t ht, rfl⟩
        have hne' : r s ≠ r t := by
          rw [hsi, hti]
          cases c <;> decide
        have hr₂ : 2 ≤ (V.image r).card := by
          have hsub : ({r s, r t} : Finset Bool) ⊆ V.image r := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact hsV
            · exact htV
          have h := Finset.card_le_card hsub
          simpa [hne'] using h
        omega
      · have hn' : N.card = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simp
        omega
    · have hm' : M.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hm]
        simp
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **Lemma 3.3 (`\label{lem:join}`):** Free joins preserve matching. -/
theorem lemma_3_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    {K A B : Set E} (hK : IsConvexBody K) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hdim : affineDim (convexHull ℝ (A ∪ B)) = affineDim A + affineDim B + 1)
    {X Y : Finset E} (hXA : (X : Set E) ⊆ A) (hYB : (Y : Set E) ⊆ B)
    (hMX : AdmitsMatching A X) (hMY : AdmitsMatching B Y) :
    AdmitsMatching K (X ∪ Y) := by
  rw [matching_iff_fits] at hMX hMY ⊢
  intro L
  exact hall_selection
    (fun x s => ∃ v ∈ lightCones K (X ∪ Y) x, Signed s (L v))
    (join_hall_bound hK hA hB hAK hBK hdim hXA hYB hMX hMY L)

private theorem product_span_fst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} {P : Set F} {v : E × F}
    (hv : v ∈ vectorSpan ℝ (K ×ˢ P)) :
    v.1 ∈ vectorSpan ℝ K := by
  let e := (LinearMap.fst ℝ E F).toAffineMap
  have hsub : e '' (K ×ˢ P) ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have hle : vectorSpan ℝ (e '' (K ×ˢ P)) ≤ vectorSpan ℝ K := by
    apply vectorSpan_mono
    exact hsub
  rw [← AffineMap.map_vectorSpan] at hle
  exact hle (Submodule.mem_map_of_mem hv)

private theorem prism_span_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hne : K.Nonempty)
    (v : vectorSpan ℝ K) (t : ℝ) :
    ((v : E), t) ∈ vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1) := by
  let e := (LinearMap.inl ℝ E ℝ).toAffineMap
  have hsub : e '' K ⊆ K ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, le_rfl, zero_le_one⟩
  have hle : vectorSpan ℝ (e '' K) ≤
      vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1) := by
    apply vectorSpan_mono
    exact hsub
  rw [← AffineMap.map_vectorSpan] at hle
  have hv : ((v : E), (0 : ℝ)) ∈ vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    hle (Submodule.mem_map_of_mem v.property)
  obtain ⟨x, hx⟩ := hne
  have h₁ : (x, (1 : ℝ)) ∈ K ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨hx, zero_le_one, le_rfl⟩
  have h₀ : (x, (0 : ℝ)) ∈ K ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨hx, le_rfl, zero_le_one⟩
  have hw := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ _ h₁) (subset_affineSpan ℝ _ h₀)
  have hw' : ((0 : E), (1 : ℝ)) ∈ vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [show ((0 : E), (1 : ℝ)) = (x, (1 : ℝ)) - (x, (0 : ℝ)) by
      ext <;> simp]
    exact hw
  have hsum := (vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1)).add_mem hv
    ((vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1)).smul_mem t hw')
  rw [show ((v : E), t) =
    ((v : E), (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by ext <;> simp]
  exact hsum

private noncomputable def prismSpanEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) :
    (vectorSpan ℝ K × ℝ) ≃ₗ[ℝ] vectorSpan ℝ (K ×ˢ Set.Icc (0 : ℝ) 1) where
  toFun v := ⟨(v.1, v.2), prism_span_mem hne v.1 v.2⟩
  invFun w := (⟨w.val.1, product_span_fst w.property⟩, w.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem intrinsicInterior_prod_mem {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} {P : Set F} {x : E} {y : F}
    (hx : x ∈ intrinsicInterior ℝ K) (hy : y ∈ interior P) :
    (x, y) ∈ intrinsicInterior ℝ (K ×ˢ P) := by
  have hK : x ∈ K := intrinsicInterior_subset hx
  have hP : y ∈ P := interior_subset hy
  let e := (LinearMap.fst ℝ E F).toAffineMap
  have hle : affineSpan ℝ (K ×ˢ P) ≤ (affineSpan ℝ K).comap e := by
    apply affineSpan_le.mpr
    intro z hz
    exact subset_affineSpan ℝ K hz.1
  let f : affineSpan ℝ (K ×ˢ P) → affineSpan ℝ K :=
    fun z => ⟨z.val.1, hle z.property⟩
  have hf : Continuous f := by
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let g : affineSpan ℝ (K ×ˢ P) → F := fun z => z.val.2
  have hg : Continuous g := continuous_snd.comp continuous_subtype_val
  let z : affineSpan ℝ (K ×ˢ P) :=
    ⟨(x, y), subset_affineSpan ℝ _ (show (x, y) ∈ K ×ˢ P from ⟨hK, hP⟩)⟩
  change x ∈ ((↑) : affineSpan ℝ K → E) ''
    interior (((↑) : affineSpan ℝ K → E) ⁻¹' K) at hx
  obtain ⟨x', hx', hx'e⟩ := hx
  have he : f z = x' := Subtype.ext hx'e.symm
  have hfx : f z ∈ interior (((↑) : affineSpan ℝ K → E) ⁻¹' K) := he.symm ▸ hx'
  have hgy : g z ∈ interior P := hy
  change (x, y) ∈ ((↑) : affineSpan ℝ (K ×ˢ P) → E × F) ''
    interior (((↑) : affineSpan ℝ (K ×ˢ P) → E × F) ⁻¹' (K ×ˢ P))
  refine ⟨z, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
  have h₁ := hf.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hfx)
  have h₂ := hg.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hgy)
  exact inter_mem h₁ h₂

private theorem prism_light {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x v : E} (hx : x ∈ K)
    (hv : IlluminatesBy K v x) {a t : ℝ} (ha : a = 0 ∨ a = 1)
    (ht : Pol (decide (a = 0)) t) :
    IlluminatesBy (K ×ˢ Set.Icc (0 : ℝ) 1) (v, t) (x, a) := by
  obtain ⟨s, hs, hs'⟩ := hv
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < s :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hs)
  have hc : Tendsto (fun r : ℝ => a + r * t) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun r : ℝ => a + r * t) := by fun_prop
    simpa [ContinuousWithinAt] using
      (h.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, a + r * t ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases ha with rfl | rfl
    · have ht' : 0 < t := by simpa [Pol] using ht
      filter_upwards [self_mem_nhdsWithin,
        hc.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with r hr hr'
      exact ⟨by simpa using mul_pos (show 0 < r from hr) ht', hr'⟩
    · have ht' : t < 0 := by simpa [Pol] using ht
      filter_upwards [self_mem_nhdsWithin,
        hc.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with r hr hr'
      exact ⟨hr', add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr ht')⟩
  obtain ⟨r, hr, hrs, hra⟩ :=
    (eventually_pos_real.and (hsmall.and he)).exists
  have hr' : 0 < r := hr
  have hx' := illuminatesBy_mono hK.1 hx hs hs' hr' hrs.le
  have ha' : a + r * t ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
    exact hra
  exact ⟨r, hr', intrinsicInterior_prod_mem hx' ha'⟩

/-- **Lemma 3.4 (`\label{lem:q-prism}`):** Products with `[0, 1]` preserve matching. -/
theorem lemma_3_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {X : Finset E} (hXK : (X : Set E) ⊆ K)
    (hMX : AdmitsMatching K X) :
    AdmitsMatching (K ×ˢ Set.Icc (0 : ℝ) 1) (X ×ˢ ({(0 : ℝ), 1} : Finset ℝ)) := by
  classical
  rw [matching_iff_fits] at hMX ⊢
  let e := prismSpanEquiv hK.2.2
  have hd : affineDim (K ×ˢ Set.Icc (0 : ℝ) 1) = affineDim K + 1 := by
    unfold affineDim
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [hd]
  let Y := X ×ˢ ({(0 : ℝ), 1} : Finset ℝ)
  let g : Y → X × Bool := fun y =>
    (⟨y.val.1, (Finset.mem_product.mp y.property).1⟩, decide (y.val.2 = 0))
  have hy : ∀ y : Y, y.val.2 = 0 ∨ y.val.2 = 1 := by
    intro y
    simpa using (Finset.mem_product.mp y.property).2
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (congrArg Prod.fst h)
    · have hb := congrArg Prod.snd h
      change decide (x.val.2 = 0) = decide (y.val.2 = 0) at hb
      rcases hy x with hx | hx <;> rcases hy y with hy' | hy' <;>
        simp_all
  apply fits_transport (fits_prism (n := affineDim K) rfl hMX) e g hg
  intro y v hv
  have hx : y.val.1 ∈ K := hXK (Finset.mem_product.mp y.property).1
  exact prism_light hK hx hv.1 (hy y) hv.2

private abbrev PlaneVec := Fin 2 → ℝ
private abbrev PlaneForm := PlaneVec →ₗ[ℝ] ℝ

private def PlaneSupports (P : Set PlaneVec) (x : PlaneVec) (u : PlaneForm) : Prop :=
  ∀ z ∈ P, 0 ≤ u (z - x)

private def PlaneRegular (P : Set PlaneVec) (a : PlaneForm) : Prop :=
  ∀ x ∈ P, ∀ u v : PlaneForm, PlaneSupports P x u → PlaneSupports P x v →
    u + v = a → ∀ w, a w = 0 → u w = 0

private theorem plane_support_pos {P : Set PlaneVec} {p x : PlaneVec}
    (hp : p ∈ interior P) {u : PlaneForm}
    (hu : PlaneSupports P x u) (hne : u ≠ 0) :
    0 < u (p - x) := by
  have hpu := hu p (interior_subset hp)
  apply lt_of_le_of_ne hpu
  intro he
  have hz : ∀ z : PlaneVec, 0 ≤ u z := by
    intro z
    have hc : Continuous (fun t : ℝ => p + t • z) := by fun_prop
    have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • z ∈ interior P := by
      have h₀ : p + (0 : ℝ) • z ∈ interior P := by simpa using hp
      exact hc.continuousWithinAt (isOpen_interior.mem_nhds h₀)
    obtain ⟨t, ht, ht'⟩ := (eventually_pos_real.and hm).exists
    have h := hu _ (interior_subset ht')
    rw [show p + t • z - x = p - x + t • z by abel,
      map_add, map_smul, smul_eq_mul, ← he, zero_add] at h
    exact nonneg_of_mul_nonneg_right h ht
  apply hne
  apply LinearMap.ext
  intro z
  have h := hz (-z)
  rw [map_neg] at h
  change u z = 0
  exact le_antisymm (by linarith) (hz z)

private theorem plane_form_ext {d w : PlaneVec} {a b : PlaneForm}
    (had : a d ≠ 0) (haw : a w = 0) (hbw : b w ≠ 0)
    {u v : PlaneForm} (hd : u d = v d) (hw : u w = v w) :
    u = v := by
  let M : PlaneVec →ₗ[ℝ] PlaneVec :=
    { toFun := fun z => z 0 • d + z 1 • w
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro c z
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] }
  have hi : Function.Injective M := by
    intro x y he
    have ha := congrArg a he
    change a (x 0 • d + x 1 • w) = a (y 0 • d + y 1 • w) at ha
    simp only [map_add, map_smul, smul_eq_mul, haw, mul_zero, add_zero] at ha
    have h₀ := mul_right_cancel₀ had ha
    have hb := congrArg b he
    change b (x 0 • d + x 1 • w) = b (y 0 • d + y 1 • w) at hb
    simp only [map_add, map_smul, smul_eq_mul, h₀] at hb
    have h₁ := mul_right_cancel₀ hbw (add_left_cancel hb)
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  have hs : Function.Surjective M := LinearMap.injective_iff_surjective.mp hi
  apply LinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := hs z
  change u (t 0 • d + t 1 • w) = v (t 0 • d + t 1 • w)
  simp only [map_add, map_smul, hd, hw]

private theorem plane_regular_smul {P : Set PlaneVec} {a : PlaneForm}
    (ha : PlaneRegular P a) {c : ℝ} (hc : 0 < c) :
    PlaneRegular P (c • a) := by
  intro x hx u v hu hv he w hw
  have h₁ : PlaneSupports P x (c⁻¹ • u) := by
    intro z hz
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hu z hz)
  have h₂ : PlaneSupports P x (c⁻¹ • v) := by
    intro z hz
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv z hz)
  have hsum : c⁻¹ • u + c⁻¹ • v = a := by
    rw [← smul_add, he, inv_smul_smul₀ hc.ne']
  change c * a w = 0 at hw
  have h := ha x hx _ _ h₁ h₂ hsum w ((mul_eq_zero.mp hw).resolve_left hc.ne')
  change c⁻¹ * u w = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc.ne')

private theorem plane_support_transfer {P : Set PlaneVec} {x y : PlaneVec}
    (hx : x ∈ P) (hy : y ∈ P) {u v : PlaneForm}
    (hu : PlaneSupports P y u) (hv : PlaneSupports P y v)
    (hs : PlaneSupports P x (u + v)) :
    PlaneSupports P x u ∧ PlaneSupports P x v := by
  have h₁ := hu x hx
  have h₂ := hv x hx
  have h₃ := hs y hy
  rw [show y - x = -(x - y) by abel, map_neg, LinearMap.add_apply] at h₃
  constructor
  · intro z hz
    have h := hu z hz
    rw [show z - x = (z - y) - (x - y) by abel, map_sub]
    linarith
  · intro z hz
    have h := hv z hz
    rw [show z - x = (z - y) - (x - y) by abel, map_sub]
    linarith

set_option maxHeartbeats 800000 in
private theorem plane_support_interval_step {P : Set PlaneVec} {x : PlaneVec}
    (hx : x ∈ P) {a b : PlaneForm} {d w : PlaneVec}
    (had : 0 < a d) (haw : a w = 0) (hbd : b d = 0) (hbw : b w ≠ 0)
    (hxd : x + d ∈ P)
    {t : ℝ} (ht : PlaneSupports P x (a + t • b))
    (hbad : ¬PlaneRegular P (a + t • b)) :
    ∃ δ : ℝ, δ ≠ 0 ∧ PlaneSupports P x (a + (t + δ) • b) ∧
      PlaneSupports P x (a + (t - δ) • b) := by
  classical
  let g := a + t • b
  unfold PlaneRegular at hbad
  push_neg at hbad
  obtain ⟨y, hy, u, v, hu, hv, he, z, hz, huz⟩ := hbad
  have he' : u + v = g := he
  have hgu : PlaneSupports P x (u + v) := by rw [he']; exact ht
  obtain ⟨hu', hv'⟩ := plane_support_transfer hx hy hu hv hgu
  have hud : 0 ≤ u d := by simpa using hu' _ hxd
  have hvd : 0 ≤ v d := by simpa using hv' _ hxd
  have hgd : g d = a d := by simp [g, hbd]
  have hsum : u d + v d = a d := by
    rw [← LinearMap.add_apply, he', hgd]
  let c := u d / a d
  have hc : 0 ≤ c := div_nonneg hud had.le
  have hc' : c ≤ 1 := (div_le_iff₀ had).mpr (by linarith)
  let δ := (u w - c * g w) / b w
  have huform : u = c • g + δ • b := by
    apply plane_form_ext had.ne' haw hbw
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hgd, hbd, mul_zero, add_zero]
      exact (div_mul_cancel₀ _ had.ne').symm
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [show δ * b w = u w - c * g w from div_mul_cancel₀ _ hbw]
      ring
  have hδ : δ ≠ 0 := by
    intro h
    apply huz
    rw [huform, h, zero_smul, add_zero]
    change c * g z = 0
    exact mul_eq_zero.mpr (Or.inr hz)
  have hplus : a + (t + δ) • b = (1 - c) • g + u := by
    rw [huform, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    simp only [g, add_smul, add_assoc]
  have hminus : a + (t - δ) • b = c • g + v := by
    have hvform : v = g - u := by rw [← he']; abel
    rw [hvform, huform]
    have hh : c • g + (g - (c • g + δ • b)) = g - δ • b := by abel
    rw [hh]
    simp only [g, sub_smul]
    abel
  refine ⟨δ, hδ, ?_, ?_⟩
  · rw [hplus]
    intro q hq
    change 0 ≤ (1 - c) * g (q - x) + u (q - x)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc') (ht q hq)) (hu' q hq)
  · rw [hminus]
    intro q hq
    change 0 ≤ c * g (q - x) + v (q - x)
    exact add_nonneg (mul_nonneg hc (ht q hq)) (hv' q hq)

private theorem plane_support_interval_compact {P : Set PlaneVec} {x p : PlaneVec}
    (hp : p ∈ interior P) {a b : PlaneForm} {w : PlaneVec}
    (haw : a w = 0) (hbd : b (p - x) = 0) (hbw : 0 < b w) :
    IsCompact {t : ℝ | PlaneSupports P x (a + t • b)} := by
  let T := {t : ℝ | PlaneSupports P x (a + t • b)}
  have hclosed : IsClosed T := by
    change IsClosed {t : ℝ | ∀ z ∈ P, 0 ≤ (a + t • b) (z - x)}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_iInter
    intro hz
    change IsClosed {t : ℝ | 0 ≤ a (z - x) + t * b (z - x)}
    exact isClosed_le continuous_const (by fun_prop)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • w ∈ interior P := by
    have hc : Continuous (fun r : ℝ => p + r • w) := by fun_prop
    exact hc.continuousWithinAt (isOpen_interior.mem_nhds (by simpa using hp))
  have hneg : ∀ᶠ r : ℝ in 𝓝[>] 0, p - r • w ∈ interior P := by
    have hc : Continuous (fun r : ℝ => p - r • w) := by fun_prop
    exact hc.continuousWithinAt (isOpen_interior.mem_nhds (by simpa using hp))
  obtain ⟨r, hr, hp₁, hp₂⟩ := (eventually_pos_real.and (hpos.and hneg)).exists
  let R := a (p - x) / (r * b w)
  have hden : 0 < r * b w := mul_pos hr hbw
  have hsub : T ⊆ Set.Icc (-R) R := by
    intro t ht
    have h₁ := ht _ (interior_subset hp₁)
    have h₂ := ht _ (interior_subset hp₂)
    rw [show p + r • w - x = (p - x) + r • w by abel] at h₁
    rw [show p - r • w - x = (p - x) - r • w by abel] at h₂
    have hp₀ : (a + t • b) (p - x) = a (p - x) := by
      change a (p - x) + t * b (p - x) = a (p - x)
      rw [hbd, mul_zero, add_zero]
    have hw₀ : (a + t • b) w = t * b w := by
      change a w + t * b w = t * b w
      rw [haw, zero_add]
    rw [map_add, map_smul, smul_eq_mul, hp₀, hw₀, mul_left_comm r t] at h₁
    rw [map_sub, map_smul, smul_eq_mul, hp₀, hw₀, mul_left_comm r t] at h₂
    constructor
    · rw [neg_le]
      apply (le_div_iff₀ hden).mpr
      rw [neg_mul]
      linarith only [h₁]
    · apply (le_div_iff₀ hden).mpr
      linarith only [h₂]
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

set_option maxHeartbeats 1000000 in
private theorem plane_split_regular {P : Set PlaneVec} {p : PlaneVec}
    (hp : p ∈ interior P) {a : PlaneForm} (ha : ¬PlaneRegular P a) :
    ∃ (u v : PlaneForm) (L : PlaneVec ≃ₗ[ℝ] PlaneVec),
      PlaneRegular P u ∧ PlaneRegular P v ∧ u + v = a ∧
      (∀ z, L z 0 = u z) ∧ ∀ z, L z 1 = v z := by
  classical
  have hbad := ha
  unfold PlaneRegular at hbad
  push_neg at hbad
  obtain ⟨x, hx, u, v, hu, hv, he, w₀, haw₀, huw₀⟩ := hbad
  let d := p - x
  have hs : PlaneSupports P x a := by
    rw [← he]
    intro z hz
    exact add_nonneg (hu z hz) (hv z hz)
  have hune : u ≠ 0 := by
    intro h
    apply huw₀
    rw [h]
    rfl
  have had : 0 < a d := by
    rw [← he, LinearMap.add_apply]
    exact add_pos_of_pos_of_nonneg (plane_support_pos hp hu hune)
      (hv p (interior_subset hp))
  obtain ⟨w, haw, huw⟩ : ∃ w, a w = 0 ∧ 0 < u w := by
    rcases lt_or_gt_of_ne huw₀ with h | h
    · exact ⟨-w₀, by simp [haw₀], by simpa using h⟩
    · exact ⟨w₀, haw₀, h⟩
  let b := u - (u d / a d) • a
  have hbd : b d = 0 := by
    change u d - (u d / a d) * a d = 0
    rw [div_mul_cancel₀ _ had.ne', sub_self]
  have hbw : 0 < b w := by
    change 0 < u w - (u d / a d) * a w
    simpa [haw] using huw
  let T := {t : ℝ | PlaneSupports P x (a + t • b)}
  have hcompact : IsCompact T :=
    plane_support_interval_compact hp haw hbd hbw
  have h₀ : (0 : ℝ) ∈ T := by
    change PlaneSupports P x (a + (0 : ℝ) • b)
    simpa using hs
  have hxd : x + d ∈ P := by
    rw [show x + d = p by unfold d; abel]
    exact interior_subset hp
  have hstep : ∀ t ∈ T, ¬PlaneRegular P (a + t • b) →
      ∃ δ : ℝ, δ ≠ 0 ∧ t + δ ∈ T ∧ t - δ ∈ T :=
    fun _ ht hn => plane_support_interval_step hx had haw hbd hbw.ne' hxd ht hn
  obtain ⟨l, hl, hmin⟩ := hcompact.exists_isMinOn ⟨0, h₀⟩ continuousOn_id
  obtain ⟨r, hr, hmax⟩ := hcompact.exists_isMaxOn ⟨0, h₀⟩ continuousOn_id
  have hle : ∀ t ∈ T, l ≤ t := fun _ ht => hmin ht
  have hge : ∀ t ∈ T, t ≤ r := fun _ ht => hmax ht
  have hregl : PlaneRegular P (a + l • b) := by
    by_contra h
    obtain ⟨δ, hδ, h₁, h₂⟩ := hstep l hl h
    exact hδ (by linarith [hle _ h₁, hle _ h₂])
  have hregr : PlaneRegular P (a + r • b) := by
    by_contra h
    obtain ⟨δ, hδ, h₁, h₂⟩ := hstep r hr h
    exact hδ (by linarith [hge _ h₁, hge _ h₂])
  have hl₀ : l < 0 := by
    apply lt_of_le_of_ne (hle _ h₀)
    intro h
    subst l
    exact ha (by simpa using hregl)
  have hr₀ : 0 < r := by
    apply lt_of_le_of_ne (hge _ h₀)
    intro h
    subst r
    exact ha (by simpa using hregr)
  have hrl : 0 < r - l := by linarith
  let c := r / (r - l)
  let e := -l / (r - l)
  have hc : 0 < c := div_pos hr₀ hrl
  have he' : 0 < e := div_pos (neg_pos.mpr hl₀) hrl
  let U := c • (a + l • b)
  let V := e • (a + r • b)
  have hsum : U + V = a := by
    apply LinearMap.ext
    intro z
    change c * (a z + l * b z) + e * (a z + r * b z) = a z
    unfold c e
    field_simp
    <;> ring
  let F : PlaneVec →ₗ[ℝ] PlaneVec :=
    LinearMap.pi fun i : Fin 2 => if i = 0 then U else V
  have hF₀ : ∀ z, F z 0 = U z := by
    intro z
    simp [F]
  have hF₁ : ∀ z, F z 1 = V z := by
    intro z
    simp [F]
  have hFi : Function.Injective F := by
    intro z z' h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    rw [hF₀, hF₀] at h₁
    rw [hF₁, hF₁] at h₂
    change c * (a z + l * b z) = c * (a z' + l * b z') at h₁
    change e * (a z + r * b z) = e * (a z' + r * b z') at h₂
    have h₃ := mul_left_cancel₀ hc.ne' h₁
    have h₄ := mul_left_cancel₀ he'.ne' h₂
    have hbe : b z = b z' := by
      apply mul_left_cancel₀ hrl.ne'
      linarith
    have hae : a z = a z' := by rw [hbe] at h₃; linarith
    let M : PlaneVec →ₗ[ℝ] PlaneVec :=
      { toFun := fun q => q 0 • d + q 1 • w
        map_add' := by
          intro q q'
          simp only [Pi.add_apply, add_smul]
          abel
        map_smul' := by
          intro t q
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] }
    have hMi : Function.Injective M := by
      intro q q' hq
      have hqa := congrArg a hq
      have hqb := congrArg b hq
      change a (q 0 • d + q 1 • w) = a (q' 0 • d + q' 1 • w) at hqa
      change b (q 0 • d + q 1 • w) = b (q' 0 • d + q' 1 • w) at hqb
      simp only [map_add, map_smul, smul_eq_mul, haw, hbd, mul_zero,
        add_zero, zero_add] at hqa hqb
      funext i
      fin_cases i
      · exact mul_right_cancel₀ had.ne' hqa
      · exact mul_right_cancel₀ hbw.ne' hqb
    have hMs : Function.Surjective M := LinearMap.injective_iff_surjective.mp hMi
    obtain ⟨q, rfl⟩ := hMs z
    obtain ⟨q', rfl⟩ := hMs z'
    change a (q 0 • d + q 1 • w) = a (q' 0 • d + q' 1 • w) at hae
    change b (q 0 • d + q 1 • w) = b (q' 0 • d + q' 1 • w) at hbe
    simp only [map_add, map_smul, smul_eq_mul, haw, hbd, mul_zero,
      add_zero, zero_add] at hae hbe
    have hq : q = q' := by
      funext i
      fin_cases i
      · exact mul_right_cancel₀ had.ne' hae
      · exact mul_right_cancel₀ hbw.ne' hbe
    rw [hq]
  let L := LinearEquiv.ofBijective F
    ⟨hFi, LinearMap.injective_iff_surjective.mp hFi⟩
  exact ⟨U, V, L, plane_regular_smul hregl hc,
    plane_regular_smul hregr he', hsum, hF₀, hF₁⟩

private theorem plane_regular_coordinates {P : Set PlaneVec} {p : PlaneVec}
    (hp : p ∈ interior P) :
    ∃ (a b : PlaneForm) (L : PlaneVec ≃ₗ[ℝ] PlaneVec),
      (∀ z, L z 0 = a z) ∧ (∀ z, L z 1 = b z) ∧
      PlaneRegular P a ∧ PlaneRegular P b ∧
      (PlaneRegular P (-(a + b)) ∨ (PlaneRegular P (-a) ∧ PlaneRegular P (-b))) := by
  classical
  by_cases h : ∃ a : PlaneForm, PlaneRegular P (-a) ∧ ¬PlaneRegular P a
  · obtain ⟨a, hneg, ha⟩ := h
    obtain ⟨u, v, L, hu, hv, he, h₀, h₁⟩ := plane_split_regular hp ha
    exact ⟨u, v, L, h₀, h₁, hu, hv, Or.inl (by rwa [he])⟩
  have hneg : ∀ a : PlaneForm, PlaneRegular P a → PlaneRegular P (-a) := by
    intro a ha
    by_contra hn
    exact h ⟨-a, by simpa using ha, hn⟩
  by_cases hbad : ∃ a : PlaneForm, ¬PlaneRegular P a
  · obtain ⟨a, ha⟩ := hbad
    obtain ⟨u, v, L, hu, hv, _, h₀, h₁⟩ := plane_split_regular hp ha
    exact ⟨u, v, L, h₀, h₁, hu, hv, Or.inr ⟨hneg u hu, hneg v hv⟩⟩
  · have hall : ∀ a : PlaneForm, PlaneRegular P a := by
      intro a
      by_contra ha
      exact hbad ⟨a, ha⟩
    exact ⟨LinearMap.proj 0, LinearMap.proj 1, LinearEquiv.refl ℝ PlaneVec,
      fun _ => rfl, fun _ => rfl, hall _, hall _, Or.inr ⟨hall _, hall _⟩⟩

private def PlaneSide {ι : Type*} (f : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∨ ∀ i, f i ≤ 0

private theorem plane_regular_side {P : Set PlaneVec} {p x : PlaneVec}
    (hp : p ∈ interior P) (hx : x ∈ P)
    {a : PlaneForm} (ha : PlaneRegular P a)
    (had : 0 < a (p - x)) {w : PlaneVec} (haw : a w = 0) :
    PlaneSide (fun u : {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0} => u.val w) := by
  classical
  let I := {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0}
  by_cases h : ∀ u : I, 0 ≤ u.val w
  · exact Or.inl h
  right
  obtain ⟨u, hu⟩ := not_forall.mp h
  have hu' : u.val w < 0 := lt_of_not_ge hu
  intro v
  by_contra hv
  have hv' : 0 < v.val w := lt_of_not_ge hv
  let d := p - x
  let m := v.val w • u.val + (-u.val w) • v.val
  have hmd : 0 < m d := by
    change 0 < v.val w * u.val d + -u.val w * v.val d
    exact add_pos (mul_pos hv' (plane_support_pos hp u.property.1 u.property.2))
      (mul_pos (neg_pos.mpr hu') (plane_support_pos hp v.property.1 v.property.2))
  have hmw : m w = 0 := by
    change v.val w * u.val w + -u.val w * v.val w = 0
    ring
  let c := a d / m d
  have hc : 0 < c := div_pos had hmd
  have hme : c • m = a := by
    apply plane_form_ext had.ne' haw hu'.ne
    · change c * m d = a d
      exact div_mul_cancel₀ _ hmd.ne'
    · change c * m w = a w
      rw [hmw, haw, mul_zero]
  let U := (c * v.val w) • u.val
  let V := (c * -u.val w) • v.val
  have hU : PlaneSupports P x U := by
    intro z hz
    exact mul_nonneg (mul_pos hc hv').le (u.property.1 z hz)
  have hV : PlaneSupports P x V := by
    intro z hz
    exact mul_nonneg (mul_pos hc (neg_pos.mpr hu')).le (v.property.1 z hz)
  have he : U + V = a := by
    simpa only [U, V, m, smul_add, smul_smul] using hme
  have hz := ha x hx U V hU hV he w haw
  change (c * v.val w) * u.val w = 0 at hz
  exact (mul_ne_zero (mul_ne_zero hc.ne' hv'.ne') hu'.ne) hz

private theorem plane_light_of_support_pos {P : Set PlaneVec}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    {x v : PlaneVec} (hx : x ∈ P)
    (hpos : ∀ u : PlaneForm, PlaneSupports P x u → u ≠ 0 → 0 < u v) :
    IlluminatesBy P v x := by
  classical
  have htop := intrinsicInterior_eq_interior_of_affineDim_eq hP.2.2 hPdim
  have hne : (interior P).Nonempty := by
    rw [← htop]
    exact hP.intrinsicInterior_nonempty
  let T := (fun t : ℝ => x + t • v) '' Set.Ioi 0
  have hT : Convex ℝ T := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    have hst : 0 < a * s + b * t := by
      exact convex_Ioi (0 : ℝ) hs ht ha hb hab
    refine ⟨a * s + b * t, hst, ?_⟩
    have hxx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    change x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v)
    rw [add_smul, mul_smul, mul_smul, smul_add, smul_add]
    calc
      x + (a • s • v + b • t • v) =
          (a • x + b • x) + (a • s • v + b • t • v) := by rw [hxx]
      _ = _ := by abel
  by_contra hn
  have hdis : Disjoint (interior P) T := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨t, ht, rfl⟩
    exact hn ⟨t, ht, by rwa [htop]⟩
  obtain ⟨f, c, hf, hc⟩ :=
    geometric_hahn_banach_open hP.1.interior isOpen_interior hT hdis
  have hle : ∀ z ∈ P, f z ≤ c := by
    have hsub : closure (interior P) ⊆ {z | f z ≤ c} :=
      closure_minimal (fun z hz => (hf z hz).le)
        (isClosed_le f.continuous continuous_const)
    rw [hP.1.closure_interior_eq_closure_of_nonempty_interior hne,
      hP.isClosed.closure_eq] at hsub
    exact fun z hz => hsub hz
  have hcx : c ≤ f x := by
    have hclosed : IsClosed {t : ℝ | c ≤ f (x + t • v)} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : closure (Set.Ioi (0 : ℝ)) ⊆ {t : ℝ | c ≤ f (x + t • v)} :=
      closure_minimal (fun t ht => hc _ ⟨t, ht, rfl⟩) hclosed
    have h₀ := hsub (show (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) by
      rw [closure_Ioi]; exact le_rfl)
    simpa using h₀
  have hfx : f x = c := le_antisymm (hle x hx) hcx
  let u := -f.toLinearMap
  have hu : PlaneSupports P x u := by
    intro z hz
    change 0 ≤ -f (z - x)
    rw [map_sub, hfx]
    linarith [hle z hz]
  have hune : u ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := hne
    have he : u (z - x) = 0 := by rw [h]; rfl
    change -f (z - x) = 0 at he
    rw [map_sub, hfx] at he
    linarith [hf z hz]
  have hp := hpos u hu hune
  change 0 < -f v at hp
  have hv := hc _ (show x + (1 : ℝ) • v ∈ T from ⟨1, zero_lt_one, rfl⟩)
  rw [one_smul, map_add, hfx] at hv
  linarith

private theorem plane_side_neg {ι : Type*} {f : ι → ℝ} (h : PlaneSide f) :
    PlaneSide (fun i => -f i) := by
  rcases h with h | h
  · exact Or.inr fun i => neg_nonpos.mpr (h i)
  · exact Or.inl fun i => neg_nonneg.mpr (h i)

private def PlaneMinThree {ι : Type*} (e f : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ e i ∧ 0 ≤ f i) ∨
  (∀ i, e i ≤ 0 ∧ e i ≤ f i) ∨
  (∀ i, f i ≤ 0 ∧ f i ≤ e i)

private theorem plane_min_three_pos {ι : Type*} (e f : ι → ℝ) (a b : ℝ)
    (ha : 0 < a)
    (hpos : ∀ i, 0 < a * e i + b * f i)
    (hf : PlaneSide f) (he : 0 < b → PlaneSide e)
    (hd : 0 < -(a + b) → PlaneSide (fun i => e i - f i)) :
    PlaneMinThree e f := by
  rcases hf with hf | hf
  · by_cases hb : 0 < b
    · rcases he hb with h | h
      · exact Or.inl fun i => ⟨h i, hf i⟩
      · exact Or.inr (Or.inl fun i => ⟨h i, le_trans (h i) (hf i)⟩)
    · left
      intro i
      have hbf := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (hf i)
      have hae : 0 < a * e i := by linarith [hpos i]
      exact ⟨(pos_of_mul_pos_right hae ha.le).le, hf i⟩
  · by_cases hb : 0 < b
    · right
      right
      intro i
      have hbf := mul_nonpos_of_nonneg_of_nonpos hb.le (hf i)
      have hae : 0 < a * e i := by linarith [hpos i]
      exact ⟨hf i, le_trans (hf i) (pos_of_mul_pos_right hae ha.le).le⟩
    · by_cases hc : 0 < -(a + b)
      · rcases hd hc with h | h
        · exact Or.inr (Or.inr fun i => ⟨hf i, sub_nonneg.mp (h i)⟩)
        · exact Or.inr (Or.inl fun i =>
            ⟨le_trans (sub_nonpos.mp (h i)) (hf i), sub_nonpos.mp (h i)⟩)
      · right
        right
        intro i
        have hab : 0 ≤ a + b := by linarith
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hab (hf i)
        have h₂ : 0 < a * (e i - f i) := by
          linarith [hpos i]
        exact ⟨hf i, sub_nonneg.mp (pos_of_mul_pos_right h₂ ha.le).le⟩

private theorem plane_min_three_rotate {ι : Type*} {e f : ι → ℝ}
    (h : PlaneMinThree (fun i => f i - e i) (fun i => -e i)) :
    PlaneMinThree e f := by
  rcases h with h | h | h
  · right
    left
    intro i
    have hi := h i
    constructor <;> linarith
  · right
    right
    intro i
    have hi := h i
    constructor <;> linarith
  · left
    intro i
    have hi := h i
    constructor <;> linarith

private theorem plane_min_three {ι : Type*} (e f : ι → ℝ) (a b : ℝ)
    (hpos : ∀ i, 0 < a * e i + b * f i)
    (hf : 0 < a → PlaneSide f) (he : 0 < b → PlaneSide e)
    (hd : 0 < -(a + b) → PlaneSide (fun i => e i - f i)) :
    PlaneMinThree e f := by
  by_cases ha : 0 < a
  · exact plane_min_three_pos e f a b ha hpos (hf ha) he hd
  by_cases hb : 0 < b
  · apply plane_min_three_rotate
    apply plane_min_three_pos _ _ b (-(a + b)) hb
    · intro i
      linarith [hpos i]
    · exact plane_side_neg (he hb)
    · intro h
      have hh := plane_side_neg (hd h)
      simpa only [neg_sub] using hh
    · intro h
      exact False.elim (ha (by linarith))
  by_cases hc : 0 < -(a + b)
  · have h : PlaneMinThree (fun i => -f i) (fun i => e i - f i) := by
      apply plane_min_three_pos _ _ (-(a + b)) a hc
      · intro i
        linarith [hpos i]
      · exact hd hc
      · intro h
        exact False.elim (ha h)
      · intro h
        exact False.elim (hb (by linarith))
    rcases h with h | h | h
    · right
      right
      intro i
      have hi := h i
      constructor <;> linarith
    · left
      intro i
      have hi := h i
      constructor <;> linarith
    · right
      left
      intro i
      have hi := h i
      constructor <;> linarith
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    left
    intro i
    have hi := hpos i
    simp [ha₀, hb₀] at hi

private noncomputable def planeE : PlaneVec := ![1, 0]
private noncomputable def planeF : PlaneVec := ![0, 1]

private theorem plane_eval (L : PlaneVec ≃ₗ[ℝ] PlaneVec)
    (u : PlaneForm) (z : PlaneVec) :
    u z = L z 0 * u (L.symm planeE) + L z 1 * u (L.symm planeF) := by
  have he : z = L z 0 • L.symm planeE + L z 1 • L.symm planeF := by
    apply L.injective
    rw [map_add, map_smul, map_smul, L.apply_symm_apply, L.apply_symm_apply]
    funext i
    fin_cases i <;> simp [planeE, planeF]
  calc
    u z = u (L z 0 • L.symm planeE + L z 1 • L.symm planeF) := congrArg u he
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

private theorem plane_opposite_side {P : Set PlaneVec} {p x : PlaneVec}
    (hp : p ∈ interior P) (hx : x ∈ P)
    {a : PlaneForm} (ha : PlaneRegular P a) (hna : PlaneRegular P (-a))
    {w : PlaneVec} (haw : a w = 0)
    (hzero : a (p - x) = 0 →
      PlaneSide (fun u : {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0} => u.val w)) :
    PlaneSide (fun u : {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0} => u.val w) := by
  rcases lt_trichotomy (a (p - x)) 0 with h | h | h
  · apply plane_regular_side hp hx hna
    · exact neg_pos.mpr h
    · change -a w = 0
      simp [haw]
  · exact hzero h
  · exact plane_regular_side hp hx ha h haw

private theorem plane_rectangular_cover {P : Set PlaneVec}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    {p : PlaneVec} (hp : p ∈ interior P)
    (a b : PlaneForm) (L : PlaneVec ≃ₗ[ℝ] PlaneVec)
    (h₀ : ∀ z, L z 0 = a z) (h₁ : ∀ z, L z 1 = b z)
    (ha : PlaneRegular P a) (hb : PlaneRegular P b)
    (hna : PlaneRegular P (-a)) (hnb : PlaneRegular P (-b)) :
    ∃ (X : Type) (C : X → Set PlaneVec),
      Fits 2 C ∧ ∀ x ∈ P, ∃ j, ∀ v ∈ C j, IlluminatesBy P v x := by
  classical
  let C : (Fin 2 → Bool) → Set PlaneVec := fun s => {v | Signed s (L v)}
  have hfit : Fits 2 C := by
    apply fits_transport (signed_fits 2) L.symm id Function.injective_id
    intro s v hv
    change Signed s (L (L.symm v))
    rwa [L.apply_symm_apply]
  refine ⟨Fin 2 → Bool, C, hfit, ?_⟩
  intro x hx
  let I := {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0}
  let e : I → ℝ := fun u => u.val (L.symm planeE)
  let f : I → ℝ := fun u => u.val (L.symm planeF)
  let d := p - x
  have hpos : ∀ u : I, 0 < a d * e u + b d * f u := by
    intro u
    rw [← h₀, ← h₁]
    exact (plane_eval L u.val d) ▸
      (show 0 < u.val d from plane_support_pos hp u.property.1 u.property.2)
  have he : PlaneSide e := by
    apply plane_opposite_side hp hx hb hnb
    · rw [← h₁, L.apply_symm_apply]
      simp [planeE]
    · intro h
      have hz : b d = 0 := h
      by_cases had : 0 < a d
      · left
        intro u
        have h' := hpos u
        rw [hz, zero_mul, add_zero] at h'
        exact (pos_of_mul_pos_right h' had.le).le
      · right
        intro u
        have h' := hpos u
        rw [hz, zero_mul, add_zero] at h'
        by_contra hn
        exact (not_le.mpr h')
          (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp had) (not_le.mp hn).le)
  have hf : PlaneSide f := by
    apply plane_opposite_side hp hx ha hna
    · rw [← h₀, L.apply_symm_apply]
      simp [planeF]
    · intro h
      have hz : a d = 0 := h
      by_cases hbd : 0 < b d
      · left
        intro u
        have h' := hpos u
        rw [hz, zero_mul, zero_add] at h'
        exact (pos_of_mul_pos_right h' hbd.le).le
      · right
        intro u
        have h' := hpos u
        rw [hz, zero_mul, zero_add] at h'
        by_contra hn
        exact (not_le.mpr h')
          (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hbd) (not_le.mp hn).le)
  have pick : ∀ g : I → ℝ, PlaneSide g →
      ∃ c : Bool, ∀ u t, Pol c t → 0 ≤ t * g u := by
    intro g hg
    rcases hg with hg | hg
    · exact ⟨true, fun u t ht => mul_nonneg (show 0 < t from ht).le (hg u)⟩
    · exact ⟨false, fun u t ht => mul_nonneg_of_nonpos_of_nonpos
        (show t < 0 from ht).le (hg u)⟩
  obtain ⟨c, hc⟩ := pick e he
  obtain ⟨k, hk⟩ := pick f hf
  let s : Fin 2 → Bool := ![c, k]
  refine ⟨s, ?_⟩
  intro v hv
  apply plane_light_of_support_pos hP hPdim hx
  intro u hu hne
  let i : I := ⟨u, hu, hne⟩
  have hv₀ : Pol c (L v 0) := hv 0
  have hv₁ : Pol k (L v 1) := hv 1
  have h₁' := hc i _ hv₀
  have h₂' := hk i _ hv₁
  rw [plane_eval L u v]
  change 0 < L v 0 * e i + L v 1 * f i
  apply lt_of_le_of_ne (add_nonneg h₁' h₂')
  intro hz
  have h₃ : L v 0 * e i = 0 := by linarith
  have h₄ : L v 1 * f i = 0 := by linarith
  have he₀ := (mul_eq_zero.mp h₃).resolve_left (pol_ne hv₀)
  have hf₀ := (mul_eq_zero.mp h₄).resolve_left (pol_ne hv₁)
  have hh := hpos i
  simp [he₀, hf₀] at hh

private noncomputable def planeTriangle : Finset PlaneVec := {0, planeE, planeF}

private theorem plane_triangle_independent :
    AffineIndependent ℝ (fun x : planeTriangle => (x : PlaneVec)) := by
  classical
  let o : planeTriangle := ⟨0, by simp [planeTriangle]⟩
  let T := {x : planeTriangle // x ≠ o}
  let g : T → Fin 2 := fun x => if (x.val : PlaneVec) = planeE then 0 else 1
  have hne : planeF ≠ planeE := by
    intro h
    have h' := congrFun h 0
    norm_num [planeE, planeF] at h'
  have hcases : ∀ x : T, (x.val : PlaneVec) = planeE ∨ (x.val : PlaneVec) = planeF := by
    intro x
    have hx := x.val.property
    simp only [planeTriangle, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact False.elim (x.property (Subtype.ext hx))
    · exact hx
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    rcases hcases x with hx | hx <;> rcases hcases y with hy | hy <;>
      simp [g, hx, hy, hne] at h ⊢
  let B := Pi.basisFun ℝ (Fin 2)
  have he : (fun x : T => (x.val : PlaneVec) -ᵥ (o : PlaneVec)) = B ∘ g := by
    funext x
    change (x.val : PlaneVec) - 0 = B (g x)
    rw [sub_zero]
    rcases hcases x with hx | hx
    · have h₀ : g x = 0 := by simp [g, hx]
      rw [h₀, hx]
      funext i
      fin_cases i <;> simp [B, Pi.basisFun_apply, planeE]
    · have h₁ : g x = 1 := by simp [g, hx, hne]
      rw [h₁, hx]
      funext i
      fin_cases i <;> simp [B, Pi.basisFun_apply, planeF]
  rw [affineIndependent_iff_linearIndependent_vsub (k := ℝ)
    (fun x : planeTriangle => (x : PlaneVec)) o]
  change LinearIndependent ℝ (fun x : T => (x.val : PlaneVec) -ᵥ (o : PlaneVec))
  rw [he]
  exact B.linearIndependent.comp g hg

private theorem plane_triangle_span :
    vectorSpan ℝ (convexHull ℝ (planeTriangle : Set PlaneVec)) = ⊤ := by
  let K := convexHull ℝ (planeTriangle : Set PlaneVec)
  have hmem : ∀ z ∈ planeTriangle, z ∈ K :=
    fun z hz => subset_convexHull ℝ (planeTriangle : Set PlaneVec) hz
  have h₀ : (0 : PlaneVec) ∈ K := hmem _ (by simp [planeTriangle])
  have hdir : ∀ z ∈ planeTriangle, z ∈ vectorSpan ℝ K := by
    intro z hz
    have h := sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K (hmem z hz)) (subset_affineSpan ℝ K h₀)
    simpa using h
  have he := hdir planeE (by simp [planeTriangle])
  have hf := hdir planeF (by simp [planeTriangle])
  apply top_unique
  intro z _
  have hz : z = z 0 • planeE + z 1 • planeF := by
    funext i
    fin_cases i <;> simp [planeE, planeF]
  rw [hz]
  exact (vectorSpan ℝ K).add_mem
    ((vectorSpan ℝ K).smul_mem _ he) ((vectorSpan ℝ K).smul_mem _ hf)

private theorem plane_triangle_cover {P : Set PlaneVec}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    {p : PlaneVec} (hp : p ∈ interior P)
    (a b : PlaneForm) (L : PlaneVec ≃ₗ[ℝ] PlaneVec)
    (h₀ : ∀ z, L z 0 = a z) (h₁ : ∀ z, L z 1 = b z)
    (ha : PlaneRegular P a) (hb : PlaneRegular P b)
    (hc : PlaneRegular P (-(a + b))) :
    ∃ (X : Type) (C : X → Set PlaneVec),
      Fits 2 C ∧ ∀ x ∈ P, ∃ j, ∀ v ∈ C j, IlluminatesBy P v x := by
  classical
  let K := convexHull ℝ (planeTriangle : Set PlaneVec)
  have hX : (planeTriangle : Set PlaneVec) ⊆ K :=
    subset_convexHull ℝ (planeTriangle : Set PlaneVec)
  have hpoly : IsPolytope K := ⟨planeTriangle, rfl⟩
  have hK : IsConvexBody K :=
    hpoly.isConvexBody ⟨0, hX (by simp [planeTriangle])⟩
  have hspan : vectorSpan ℝ K = ⊤ := plane_triangle_span
  have hdim : affineDim K = 2 := by
    unfold affineDim
    rw [hspan]
    simp [PlaneVec]
  have hfit := matching_iff_fits.mp (lemma_3_1 hK hX plane_triangle_independent)
  rw [hdim] at hfit
  let e : vectorSpan ℝ K ≃ₗ[ℝ] PlaneVec :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, by rw [hspan]; exact Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C : planeTriangle → Set PlaneVec :=
    fun j => {v | IlluminatesBy K (L v) (j : PlaneVec)}
  have hC : Fits 2 C := by
    apply fits_transport hfit (e.trans L.symm) id Function.injective_id
    intro j v hv
    change IlluminatesBy K (L (L.symm (e v))) (j : PlaneVec)
    rw [L.apply_symm_apply]
    exact hv
  refine ⟨planeTriangle, C, hC, ?_⟩
  intro x hx
  let I := {u : PlaneForm // PlaneSupports P x u ∧ u ≠ 0}
  let E : I → ℝ := fun u => u.val (L.symm planeE)
  let F : I → ℝ := fun u => u.val (L.symm planeF)
  let d := p - x
  have hpos : ∀ u : I, 0 < a d * E u + b d * F u := by
    intro u
    have h : 0 < u.val d := plane_support_pos hp u.property.1 u.property.2
    rw [plane_eval L u.val d, h₀, h₁] at h
    exact h
  have hF : 0 < a d → PlaneSide F := by
    intro had
    apply plane_regular_side hp hx ha had
    rw [← h₀, L.apply_symm_apply]
    simp [planeF]
  have hE : 0 < b d → PlaneSide E := by
    intro hbd
    apply plane_regular_side hp hx hb hbd
    rw [← h₁, L.apply_symm_apply]
    simp [planeE]
  have hD : 0 < -(a d + b d) → PlaneSide (fun u => E u - F u) := by
    intro hcd
    let w := L.symm planeE - L.symm planeF
    have hw : (-(a + b)) w = 0 := by
      change -(a w + b w) = 0
      rw [← h₀, ← h₁]
      simp [w, planeE, planeF]
    have h := plane_regular_side hp hx hc hcd hw
    simpa only [w, map_sub, E, F] using h
  have hmin := plane_min_three E F (a d) (b d) hpos hF hE hD
  have hex : ∃ j : planeTriangle, ∀ u : I, ∀ z ∈ planeTriangle,
      u.val (L.symm (j : PlaneVec)) ≤ u.val (L.symm z) := by
    rcases hmin with h | h | h
    · refine ⟨⟨0, by simp [planeTriangle]⟩, ?_⟩
      intro u z hz
      change u.val (L.symm 0) ≤ _
      rw [map_zero, map_zero]
      simp only [planeTriangle, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp
      · exact (h u).1
      · exact (h u).2
    · refine ⟨⟨planeE, by simp [planeTriangle]⟩, ?_⟩
      intro u z hz
      change E u ≤ _
      simp only [planeTriangle, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rw [map_zero, map_zero]
        exact (h u).1
      · exact le_rfl
      · exact (h u).2
    · refine ⟨⟨planeF, by simp [planeTriangle]⟩, ?_⟩
      intro u z hz
      change F u ≤ _
      simp only [planeTriangle, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rw [map_zero, map_zero]
        exact (h u).1
      · exact (h u).2
      · exact le_rfl
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  intro v hv
  obtain ⟨t, ht, ht'⟩ := hv
  apply plane_light_of_support_pos hP hPdim hx
  intro u hu hne
  let i : I := ⟨u, hu, hne⟩
  let l : PlaneForm := u.comp L.symm.toLinearMap
  have hne' : l ≠ 0 := by
    intro he
    apply hne
    apply LinearMap.ext
    intro z
    have hz : l (L z) = 0 := by rw [he]; rfl
    change u (L.symm (L z)) = 0 at hz
    rwa [L.symm_apply_apply] at hz
  have hconv : Convex ℝ {z : PlaneVec | l (j : PlaneVec) ≤ l z} := by
    intro z hz z' hz' r s hr hs hrs
    change l (j : PlaneVec) ≤ l (r • z + s • z')
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h₁' := mul_le_mul_of_nonneg_left
      (show l (j : PlaneVec) ≤ l z from hz) hr
    have h₂' := mul_le_mul_of_nonneg_left
      (show l (j : PlaneVec) ≤ l z' from hz') hs
    calc
      l (j : PlaneVec) = r * l (j : PlaneVec) + s * l (j : PlaneVec) := by
        rw [← add_mul, hrs, one_mul]
      _ ≤ _ := add_le_add h₁' h₂'
  have hsub : (planeTriangle : Set PlaneVec) ⊆
      {z : PlaneVec | l (j : PlaneVec) ≤ l z} := by
    intro z hz
    exact hj i z hz
  have hsup : PlaneSupports K (j : PlaneVec) l := by
    intro z hz
    rw [map_sub]
    exact sub_nonneg.mpr (convexHull_min hsub hconv hz)
  rw [intrinsicInterior_eq_interior_of_affineDim_eq hK.2.2 hdim] at ht'
  have h := plane_support_pos ht' hsup hne'
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
  have hl : l (L v) = u v := congrArg u (L.symm_apply_apply v)
  rw [hl] at h
  exact pos_of_mul_pos_right h ht.le

private theorem planar_cone_family {P : Set (Fin 2 → ℝ)}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2) :
    ∃ (X : Type) (C : X → Set (Fin 2 → ℝ)),
      Fits 2 C ∧ ∀ x ∈ P, ∃ j, ∀ v ∈ C j, IlluminatesBy P v x := by
  have hne := hP.intrinsicInterior_nonempty
  rw [intrinsicInterior_eq_interior_of_affineDim_eq hP.2.2 hPdim] at hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, b, L, h₀, h₁, ha, hb, hc⟩ := plane_regular_coordinates hp
  rcases hc with hc | ⟨hna, hnb⟩
  · exact plane_triangle_cover hP hPdim hp a b L h₀ h₁ ha hb hc
  · exact plane_rectangular_cover hP hPdim hp a b L h₀ h₁ ha hb hna hnb

private theorem product_cube_light {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsConvexBody P) {x v : E} (hx : x ∈ P)
    (hv : IlluminatesBy P v x) {k : ℕ} {y w : Fin k → ℝ}
    (hy : y ∈ unitCube k) (hw : Signed (fun i => decide (y i = 0)) w) :
    IlluminatesBy (P ×ˢ unitCube k) (v, w) (x, y) := by
  obtain ⟨s, hs, hs'⟩ := hv
  obtain ⟨t, ht, ht'⟩ := cube_light hy hw
  let r := min s t
  have hr : 0 < r := lt_min hs ht
  have hx' := illuminatesBy_mono hP.1 hx hs hs' hr (min_le_left _ _)
  have hy' := illuminatesBy_mono (isConvexBody_unitCube k).1 hy ht ht' hr (min_le_right _ _)
  rw [intrinsicInterior_eq_interior_of_top (affineSpan_unitCube k)] at hy'
  exact ⟨r, hr, intrinsicInterior_prod_mem hx' hy'⟩

private theorem full_product_span {k : ℕ} {P : Set (Fin 2 → ℝ)}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2) :
    vectorSpan ℝ (P ×ˢ unitCube k) = ⊤ := by
  let E := Fin 2 → ℝ
  let F := Fin k → ℝ
  have h₁ : vectorSpan ℝ P = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [affineDim] using hPdim
  obtain ⟨p, hp⟩ := hP.2.2
  obtain ⟨q, hq⟩ := (isConvexBody_unitCube k).2.2
  let e : E →ᵃ[ℝ] E × F :=
    { toFun := fun x => (x, q)
      linear := LinearMap.inl ℝ E F
      map_vadd' := by
        intro x v
        change (v + x, q) = (v, (0 : F)) + (x, q)
        exact Prod.ext rfl (zero_add q).symm }
  let f : F →ᵃ[ℝ] E × F :=
    { toFun := fun y => (p, y)
      linear := LinearMap.inr ℝ E F
      map_vadd' := by
        intro x v
        change (p, v + x) = ((0 : E), v) + (p, x)
        exact Prod.ext (zero_add p).symm rfl }
  have he : vectorSpan ℝ (e '' P) ≤ vectorSpan ℝ (P ×ˢ unitCube k) := by
    apply vectorSpan_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, hq⟩
  have hf : vectorSpan ℝ (f '' unitCube k) ≤ vectorSpan ℝ (P ×ˢ unitCube k) := by
    apply vectorSpan_mono
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hp, hy⟩
  rw [← AffineMap.map_vectorSpan, h₁] at he
  rw [← AffineMap.map_vectorSpan, vectorSpan_unitCube] at hf
  apply top_unique
  rintro ⟨x, y⟩ _
  have hx : (x, (0 : F)) ∈ vectorSpan ℝ (P ×ˢ unitCube k) :=
    he (Submodule.mem_map_of_mem (show x ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top))
  have hy : ((0 : E), y) ∈ vectorSpan ℝ (P ×ˢ unitCube k) :=
    hf (Submodule.mem_map_of_mem (show y ∈ (⊤ : Submodule ℝ F) from Submodule.mem_top))
  rw [show (x, y) = (x, (0 : F)) + ((0 : E), y) by ext <;> simp]
  exact (vectorSpan ℝ (P ×ˢ unitCube k)).add_mem hx hy

private theorem fits_fill_orthants {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hspan : vectorSpan ℝ K = ⊤)
    {C : X → Set E} (hC : Fits (affineDim K) C)
    (hcover : ∀ x ∈ intrinsicFrontier ℝ K, ∃ j, ∀ v ∈ C j, IlluminatesBy K v x)
    (A : Module.Basis (Fin (affineDim K)) ℝ (Module.Dual ℝ (vectorSpan ℝ K))) :
    ∃ f : (Fin (affineDim K) → Bool) → E,
      (∀ s, f s ∈ openOrthantSub A s) ∧ Illuminates K (Set.range f) := by
  classical
  let e : E ≃ₗ[ℝ] vectorSpan ℝ K :=
    { toFun := fun v => ⟨v, by rw [hspan]; exact Submodule.mem_top⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨L, hL⟩ := dual_coordinates (E := vectorSpan ℝ K)
    (n := affineDim K) rfl A
  obtain ⟨g, hg, hm⟩ := hC (e.trans L)
  choose v hv hs using hm
  have hsign : ∀ j, v j ∈ openOrthantSub A (g j) := by
    intro j
    refine ⟨(e (v j)).property, ?_⟩
    intro i
    change Pol (g j i) (A i (e (v j)))
    rw [← hL]
    exact hs j i
  have hfill : ∀ s : Fin (affineDim K) → Bool, ∃ w ∈ openOrthantSub A s,
      ∀ j, g j = s → w = v j := by
    intro s
    by_cases h : ∃ j, g j = s
    · obtain ⟨j, rfl⟩ := h
      refine ⟨v j, hsign j, ?_⟩
      intro j' hj'
      rw [hg hj']
    · let a : Fin (affineDim K) → ℝ := fun i => if s i then 1 else -1
      let w := L.symm a
      refine ⟨w, ⟨w.property, ?_⟩, ?_⟩
      · intro i
        change Pol (s i) (A i w)
        rw [← hL, show L w = a from L.apply_symm_apply a]
        cases hi : s i <;> norm_num [a, hi, Pol]
      · intro j hj
        exact False.elim (h ⟨j, hj⟩)
  choose f hf hfv using hfill
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := hcover x hx
  exact ⟨v j, ⟨g j, hfv (g j) j rfl⟩, hj _ (hv j)⟩

/-- **Corollary 3.5 (`\label{cor:plane}`):** A planar convex body times `k` segments is
illuminated by one light in each open orthant of any given linear coordinates. -/
theorem corollary_3_5_proof {k : ℕ} {P : Set (Fin 2 → ℝ)}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    (A : Module.Basis (Fin (affineDim (P ×ˢ unitCube k))) ℝ
      (Module.Dual ℝ (vectorSpan ℝ (P ×ˢ unitCube k)))) :
    ∃ f : (Fin (affineDim (P ×ˢ unitCube k)) → Bool) → ((Fin 2 → ℝ) × (Fin k → ℝ)),
      (∀ s, f s ∈ openOrthantSub A s) ∧
      Illuminates (P ×ˢ unitCube k) (Set.range f) := by
  classical
  obtain ⟨X, C, hC, hcover⟩ := planar_cone_family hP hPdim
  have hspan := full_product_span (k := k) hP hPdim
  have hd : affineDim (P ×ˢ unitCube k) = 2 + k := by
    unfold affineDim
    rw [hspan]
    simp [Module.finrank_prod]
  have hfit : Fits (affineDim (P ×ˢ unitCube k)) (cubeCones C k) := by
    rw [hd]
    exact fits_cube_product (by simp) hC k
  apply fits_fill_orthants hspan hfit _ A
  intro z hz
  have hclosed : IsClosed (P ×ˢ unitCube k) :=
    hP.isClosed.prod (isConvexBody_unitCube k).isClosed
  rw [intrinsicFrontier_eq_sdiff hclosed] at hz
  obtain ⟨j, hj⟩ := hcover z.1 hz.1.1
  let s : Fin k → Bool := fun i => decide (z.2 i = 0)
  refine ⟨(j, s), ?_⟩
  intro v hv
  exact product_cube_light hP hz.1.1 (hj _ hv.1) hz.1.2 hv.2

end OrthantMatching

end FewLevelIllumination
